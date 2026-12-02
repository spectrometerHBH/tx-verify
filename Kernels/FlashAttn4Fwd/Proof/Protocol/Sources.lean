-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Handoffs
public import Kernels.FlashAttn4Fwd.Proof.Safety.Kernel
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Kernels.FlashAttn4Fwd.Spec
public import Lemmas.Kernel.Goals
public import Lemmas.Exec.Order.ElectOrdinal
public import Lemmas.Exec.Order.ReadLast
public import Lemmas.Protocol.BarTable
public import Lemmas.Protocol.MultiObs
public import Lemmas.Protocol.NamedBarMember
public import Lemmas.Protocol.ObjectSource
public import Lemmas.Protocol.PairTmaRing.Hyp
public import Lemmas.Protocol.RegionOrder
public import Lemmas.Hw.Tcgen05.TcFence
public import Lemmas.Hw.Tcgen05.TcMmaACell
public import Lemmas.Hw.Tcgen05.TcMmaIdealEval
public import Lemmas.Hw.Tcgen05.TcMmaIdealSum
public import Lemmas.Hw.Tcgen05.TcMmaPairLayout
public import Lemmas.Hw.Tmem.Alloc512
public import Lemmas.V5.Frame

public section

/-! # The second P-ready objects are unit objects

Stage `st`'s second P-ready object of the pair led by CTA `c` (`pReady2Bar`, count 8) is arrived
on once per tile by one lane of each of the stage's 4 softmax warps of each CTA of the pair: the
lane each of the warp's elections of all lanes returned. Elections of one warp with one mask
return one leader (DEP-WARP-ELECT, `selected_elect_thread_unique`), so the threads of a warp that
arrive on the object are one thread. Producer `a` of the 8 (`p2Prod`) is that thread of warp
`a` (CTA `c + a / 4`, warp `4 st + a % 4`), when the warp arrived; any thread of the warp else.

So the object is a unit object (`MbarRing.Unit.Obj`, offset 0) of the 8 producers (`p2Obj`), from
the thread layer's facts (`P2Facts`) and its only initialization (`P2Init`, a premise as
`PReadyInit`). **The handoff** (`p2Handoff`): the MMA warp's poll with `u` earlier successful
polls synchronizes with each producer's arrival with `u` earlier ones, when the MMA warp's polls
enable the producers' later arrivals (`P2Reach`, a premise as `PReadyReach`, whose enabling paths
cross the S-full objects). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- Thread `g` is of warp `a` (of 8) of stage `st`'s softmax in the pair led by `c`. -/
@[expose] def InP2Warp (L : Launch) (c st : Nat) (a : Fin 8) (g : Nat) : Prop :=
  g < L.threads ∧ ctaOf L g = c + a.val / 4 ∧ warpOf L g = 4 * st + a.val % 4

/-- Thread `g` arrives on stage `st`'s second P-ready object of CTA `c`. -/
@[expose] def P2Arrives (L : Launch) (X : Execution) (c st g : Nat) : Prop :=
  ∃ k pc tx cnt rel sc, X.get (g, k) = some ⟨pc, .arrive (pReady2Bar L c st) tx cnt rel sc⟩

open Classical in
/-- Producer `a` of stage `st`'s second P-ready object of the pair led by `c`: the thread of warp
`a` that arrives on it, or the warp's first thread when none does. -/
@[expose] def p2Prod (L : Launch) (X : Execution) (c st : Nat) (a : Fin 8) : Nat :=
  if h : ∃ g, InP2Warp L c st a g ∧ P2Arrives L X c st g then Classical.choose h
  else (c + a.val / 4) * L.block + 32 * (4 * st + a.val % 4)

/-- **The initialization premise** of the second P-ready objects: each history starts with its
only initialization, without fault, with count 8. -/
@[expose] def P2Init (L : Launch) (X : Execution) : Prop :=
  ∀ c st, leadCta c = c → st < 2 → PairTmaRing.InitFirst X (pReady2Bar L c st) 8

/-- **The reuse premise** of the second P-ready objects: each MMA lane's polls of the object for
the uses before `t` enable each producer's arrival of use `t`. -/
@[expose] def P2Reach (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ c st, leadCta c = c → st < 2 → ∀ h, mmaIn L c h →
    MbarRing.Unit.Reach L K A X (pReady2Bar L c st) 8 (p2Prod L X c st) 0 h

/-- **The handoff** of every stage's second P-ready object of every pair. -/
@[expose] def P2Handoff (L : Launch) (X : Execution) : Prop :=
  ∀ c st, leadCta c = c → st < 2 →
    MbarRing.UnitHandoff L X (pReady2Bar L c st) (fun g => ∃ a, g = p2Prod L X c st a)
      (mmaIn L c) 0

/-- A producer is of its warp. -/
theorem p2Prod_spec (hpre : Pre P L mem0) {c st : Nat} (hst : st < 2) (a : Fin 8) :
    ctaOf L (p2Prod L X c st a) = c + a.val / 4 ∧
      warpOf L (p2Prod L X c st a) = 4 * st + a.val % 4 := by
  unfold p2Prod
  split
  · next h => exact ⟨(Classical.choose_spec h).1.2.1, (Classical.choose_spec h).1.2.2⟩
  · have ha := a.isLt
    unfold ctaOf warpOf
    rw [hpre.block]
    omega

theorem p2Prod_inj (hpre : Pre P L mem0) (c : Nat) {st : Nat} (hst : st < 2) :
    Function.Injective (p2Prod L X c st) := by
  intro a b h
  have ha := p2Prod_spec (X := X) hpre (c := c) hst a
  have hb := p2Prod_spec (X := X) hpre (c := c) hst b
  rw [h] at ha
  have := a.isLt
  have := b.isLt
  apply Fin.ext
  omega

/-- Two threads of one CTA and warp position are of one warp. -/
theorem sameWarp_of {g h : Nat} (hg : g < L.threads) (hh : h < L.threads)
    (hc : ctaOf L g = ctaOf L h) (hw : warpOf L g = warpOf L h) : SameWarp L g h :=
  ⟨⟨hg, hh, hc⟩, hw⟩

/-- **The threads of a warp that arrive on a second P-ready object are one thread.** -/
theorem p2_arrive_unique (hX : Consistent L K A mem0 X) (hF : P2Facts L X) {g g' c st : Nat}
    (hst : st < 2) (hw : SameWarp L g g') (hg : P2Arrives L X c st g)
    (hg' : P2Arrives L X c st g') : g = g' := by
  obtain ⟨k, pc, tx, cnt, rel, sc, hk⟩ := hg
  obtain ⟨k', pc', tx', cnt', rel', sc', hk'⟩ := hg'
  obtain ⟨-, -, -, -, -, -, -, -, -, e, pce, inst, -, he⟩ := hF.p2_arrive hw.1.1 hst hk
  obtain ⟨-, -, -, -, -, -, -, -, -, e', pce', inst', -, he'⟩ :=
    hF.p2_arrive hw.1.2.1 hst hk'
  exact selected_elect_thread_unique (e := (g, e)) (f := (g', e')) hX.elect he he' hw rfl rfl

/-- An arriving thread of warp `a` is producer `a`. -/
theorem p2Prod_eq (hX : Consistent L K A mem0 X) (hF : P2Facts L X) {g c st : Nat} {a : Fin 8}
    (hst : st < 2) (hin : InP2Warp L c st a g) (ha : P2Arrives L X c st g) :
    g = p2Prod L X c st a := by
  have hex : ∃ g, InP2Warp L c st a g ∧ P2Arrives L X c st g := ⟨g, hin, ha⟩
  unfold p2Prod
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨⟨hg', hc', hw'⟩, harr⟩ := Classical.choose_spec hex
  exact p2_arrive_unique hX hF hst (sameWarp_of hin.1 hg' (hin.2.1.trans hc'.symm)
    (hin.2.2.trans hw'.symm)) ha harr

/-- **An arriving thread is a producer.** -/
theorem p2Prod_of (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (hF : P2Facts L X)
    {g c st : Nat} (hc : leadCta c = c) (hst : st < 2) (hg : g < L.threads)
    (ha : P2Arrives L X c st g) : ∃ a, g = p2Prod L X c st a := by
  obtain ⟨k, pc, tx, cnt, rel, sc, hk⟩ := ha
  obtain ⟨hl, hw8, hws, -⟩ := hF.p2_arrive hg hst hk
  have hb := hpre.block
  have hlt : 4 * (ctaOf L g - c) + warpOf L g % 4 < 8 := by
    unfold leadCta at hl hc
    omega
  refine ⟨⟨_, hlt⟩, p2Prod_eq hX hF hst ⟨hg, ?_, ?_⟩ ⟨k, pc, tx, cnt, rel, sc, hk⟩⟩ <;>
    simp only <;> unfold leadCta at hl hc <;> omega

/-- **Stage `st`'s second P-ready object of the pair led by `c` is a unit object** of its 8
producers. -/
theorem p2Obj (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (hF : P2Facts L X)
    (htm : TmemFacts L X) (hinit : P2Init L X) {c st : Nat} (hc : leadCta c = c)
    (hst : st < 2) : MbarRing.Unit.Obj X (pReady2Bar L c st) 8 (p2Prod L X c st) 0 where
  pos := by decide
  inj := p2Prod_inj hpre c hst
  src r hr := by
    cases record_source hX.tma.2.2.1 hr with
    | init _ _ ha => exact .init ha
    | inval _ he _ => exact (htm.no_inval he).elim
    | @arrive g j pc tx cnt rel sc hid he ha =>
      have hg := event_thread_lt hX he
      obtain ⟨-, -, -, rfl, rfl, rfl, -⟩ := hF.p2_arrive hg hst he
      exact .arrive hid (p2Prod_of hpre hX hF hc hst hg ⟨j, pc, 0, 1, true, sc, he⟩) he ha
    | wait hid he ha => exact .poll hid he ha
    | tensor _ he hm _ => exact (hF.p2_tensor hst he hm).elim
    | increment _ he _ => exact (htm.no_arriveOn he).elim
    | arriveOn _ he _ _ _ => exact (htm.no_arriveOn he).elim
    | bulk _ he _ _ _ => exact (htm.no_bulk he).elim
    | commit _ he htg _ => exact (hF.p2_commit hst he htg).elim
    | clc _ he _ _ _ => exact (htm.no_clc he).elim
  init := hinit c st hc hst
  noInval := objects_noInval hX.tma.2.2.1 (fun _ _ ⟨_, he⟩ => htm.no_inval he) _
  parity he := by simpa using (hF.p2_poll (event_thread_lt hX he) hst he).2.2.1
  δ_le := Nat.zero_le _

/-- **The handoff** of every stage's second P-ready object of every pair, given the reuse
premise. -/
theorem p2Handoff (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (hF : P2Facts L X)
    (htm : TmemFacts L X) (hinit : P2Init L X) (hR : P2Reach L K A X) : P2Handoff L X := by
  intro c st hc hst
  have hsc : ∀ {a : Fin 8} {h i j pc pc' p : Nat} {acq : Bool} {sc sc' : MbarScope},
      mmaIn L c h →
      X.get (p2Prod L X c st a, i) = some ⟨pc, .arrive (pReady2Bar L c st) 0 1 true sc⟩ →
      X.get (h, j) = some ⟨pc', .wait (pReady2Bar L c st) p true acq sc'⟩ →
      ScopesMeet L sc (p2Prod L X c st a) sc' h := by
    intro a h i j pc pc' p acq sc sc' hh ha hw
    have hga := event_thread_lt hX ha
    obtain ⟨hl, -, -, -, -, -, rfl, -⟩ := hF.p2_arrive hga hst ha
    obtain ⟨-, -, -, hok⟩ := hF.p2_poll hh.1 hst hw
    obtain ⟨-, rfl⟩ := hok rfl
    have hcl : leadCta (ctaOf L (p2Prod L X c st a)) = leadCta (ctaOf L h) := by
      rw [hl, hh.2.1, hc]
    exact ⟨sameCluster_of_pair hpre hga hh.1 hcl, sameCluster_of_pair hpre hh.1 hga hcl.symm⟩
  exact (p2Obj hpre hX hF htm hinit hc hst).handoff hX (hR c st hc hst)
    (fun hh he => ((hF.p2_poll hh.1 hst he).2.2.2 rfl).1) hsc

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The edges of the routes through the Tensor Memory objects

The dependency paths (`DepStep`, DEP-ORDER) of the reuse of the P-ready, second P-ready, S-full
and O-full objects (`TmemReach`) and the routes of the correction's loads (`ORoute`) are made of
these edges, under the premises gathered in `RouteCtx`:

* **lane to commit** (`lane_to_commit`): a lane of the MMA warp takes part in the full-mask
  election before a commit of the warp's committing lane (DEP-WARP-ELECT), at the election of the
  same ordinal (`ElectOrdinal`), where it has polled the P-ready objects as often (`mma_elect`); its
  election precedes the commit (`elect_depStep`);
* **commit to notification** (`commit_notify`): the issue of a commit precedes its recorded
  notification;
* **statistics partner** (`soft_partner`, `stats_rendezvous`): a correction thread's passed
  `bar.sync` on its statistics barrier has a softmax lane of the partner warp with its arrival of
  the same ordinal (`Stats.SoftArrives`), counted by the release the `bar.sync` waits for, so a
  witness of its return (`Witness.of_ctaBarCounted`);
* **commit records** (`notify_rec`): a record of a notification is a commit's, present. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof CtaBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain
open AsyncCopy

noncomputable section

namespace Score

/-- The premises of the routes through the Tensor Memory objects. -/
structure RouteCtx (P : Params) (L : Launch) (mem0 : Mem0) (K : Kernel) (A : List Assumption)
    (X : Execution) : Prop where
  pre : Pre P L mem0
  cons : Consistent L K A mem0 X
  rt : RouteFacts L X
  pf : PReadyFacts L X
  p2 : P2Facts L X
  sf : SFullFacts L X
  ofa : OFullFacts L X
  stf : StatsFacts L X
  tm : TmemFacts L X
  ini : InitFacts L X
  pinit : PReadyInit L X
  p2init : P2Init L X
  sinit : SFullInit L X
  oinit : OFullInit L X
  scom : FullCommit L X (sFullBar L)
  ocom : FullCommit L X (oFullBar L)
  soft : Stats.SoftArrives L X
  spin : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
    ∃ exit, K.CanonicalSpin pc exit
  /-- Every election uses the full mask (each `elect.sync` of the kernel names `-1`). -/
  efull : ∀ {e : EvId} {pc mask inst l : Nat}, X.Elect e pc mask inst l → mask = fullMask

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- The elections of one instance in one warp have one ordinal (`electOrdinal`). -/
theorem RouteCtx.eord (H : RouteCtx P L mem0 K A X) : ElectOrdinal L X :=
  electOrdinal H.cons (ElectMutual.of_full H.efull)

/-- A spinning successful poll resumes each later event with more successful polls before it. -/
theorem poll_guard (H : RouteCtx P L mem0 K A X) {g k n : Nat} {m : Loc}
    (hk : k < (X.tr g).length) (h : n + 1 ≤ okPolls m ((X.tr g).take k)) :
    DepStep L K X (.thread (g, MbarRing.Poll.nth X m g n), true) (.thread (g, k), false) :=
  DepStep.of_resumes L (MbarRing.Poll.guard H.spin hk h)

/-- A thread with more than `n` successful polls of `m` before an event made the poll with `n`
earlier ones. -/
theorem poll_lt {g k n : Nat} {m : Loc} (hk : k ≤ (X.tr g).length)
    (h : n + 1 ≤ okPolls m ((X.tr g).take k)) : n < okPolls m (X.tr g) := by
  have := MbarRing.Poll.okPolls_mono m (X.tr g) hk
  rw [List.take_of_length_le (le_refl _)] at this
  omega

/-- **The issue of a commit precedes its notification.** -/
theorem commit_notify {y : EvId} {pc : Nat} {sp : TcCommit.Spec} {rank : Fin 16}
    (hy : X.get y = some ⟨pc, .tc (.commit sp)⟩) (hr : rank ∈ X.tcNotified y) :
    DepStep L K X (.thread y, false) (.async y (.tcNotify rank), false) :=
  DepStep.issue ⟨_, hy⟩ hr (fun _ h => by cases h) (fun h => by cases h) (fun h => by cases h)
    (fun h => by cases h)

/-- **A record of a notification is a present commit's** targeting the object. -/
theorem notify_rec (hX : Consistent L K A mem0 X) {m : Loc} {r : MBarrier.Record Ref}
    {y : EvId} {rank : Fin 16} (hr : r ∈ X.objects m) (hid : r.id = .async y (.tcNotify rank)) :
    ∃ pc sp, X.get y = some ⟨pc, .tc (.commit sp)⟩ ∧ TcCommit.target sp rank = some m ∧
      rank ∈ X.tcNotified y := by
  have hp := object_record_present hX.tma hr
  rw [hid] at hp
  cases record_source hX.tma.2.2.1 hr with
  | init hid' => rw [hid] at hid'; cases hid'
  | inval hid' => rw [hid] at hid'; cases hid'
  | arrive hid' => rw [hid] at hid'; cases hid'
  | wait hid' => rw [hid] at hid'; cases hid'
  | tensor hid' => rw [hid] at hid'; cases hid'
  | increment hid' => rw [hid] at hid'; cases hid'
  | arriveOn hid' => rw [hid] at hid'; cases hid'
  | bulk hid' => rw [hid] at hid'; cases hid'
  | clc hid' => rw [hid] at hid'; cases hid'
  | commit hid' he ht =>
    rw [hid] at hid'
    cases hid'
    exact ⟨_, _, he, ht, hp⟩

/-- A commit notifying a stage's object of a pair's CTA is of a thread of the pair. -/
theorem commit_lead (H : RouteCtx P L mem0 K A X) {y : EvId} {pc st c : Nat}
    {sp : TcCommit.Spec} {rank : Fin 16} (hy : X.get y = some ⟨pc, .tc (.commit sp)⟩)
    (hb : TcCommit.target sp rank = some (sFullBar L c st) ∨
      TcCommit.target sp rank = some (oFullBar L c st)) :
    leadCta (ctaOf L y.1) = leadCta c := by
  rcases hb with ht | ht
  · have hcl := H.ini.commit_cluster hy ht
    simp only [sFullBar] at hcl
    unfold leadCta
    omega
  · have hcl := H.ini.commit_cluster hy ht
    simp only [oFullBar] at hcl
    unfold leadCta
    omega

/-- **Lane to commit**: a lane of the committing lane's warp has an election, with as many
P-ready polls before it as the committing lane's election, that precedes each later event of the
committing lane in the dependency order. -/
theorem lane_to_commit (H : RouteCtx P L mem0 K A X) {Y k pc inst l f h st : Nat}
    (hY : Y < L.threads) (hY12 : warpOf L Y = 12)
    (hel : X.Elect (Y, k) pc fullMask inst l) (hkf : k < f) (hf : f < (X.tr Y).length)
    (hh : h < L.threads) (hh12 : warpOf L h = 12) (hc : ctaOf L h = ctaOf L Y) (hst : st < 2) :
    ∃ e, e < (X.tr h).length ∧ pPolls L X h st e = pPolls L X Y st k ∧
      p2Polls L X h st e = p2Polls L X Y st k ∧
      Relation.TransGen (DepStep L K X) (.thread (h, e), false) (.thread (Y, f), false) := by
  have hX := H.cons
  have hwY : SameWarp L Y h := ⟨⟨hY, hh, by unfold ctaOf at hc; exact hc.symm⟩, by
    unfold warpOf at hY12 hh12; omega⟩
  -- the election returned, so lane `h`'s election of its instance is one of its filled needs
  obtain ⟨e, pc0, pc', mask0, mask', inst', l0, l', hel0, hel'⟩ :=
    ElectOrd.partner hX hwY hel (electMember_full (Nat.mod_lt _ (by decide)))
  have hinst : inst = inst' := by
    have h0 : X.get (Y, k) = some ⟨pc0, .elect mask0 inst' l0⟩ := hel0
    have h1 : X.get (Y, k) = some ⟨pc, .elect fullMask inst l⟩ := hel
    rw [h1] at h0
    simp only [Option.some.injEq, Event.mk.injEq, Kind.elect.injEq] at h0
    exact h0.2.2.1
  subst hinst
  have hord := H.eord (e := (Y, k)) (f := (h, e)) hwY hel hel'
  obtain ⟨h1, h2⟩ := H.rt.mma_elect hY hY12 hwY hst hel hel' hord
  exact ⟨e, len_of_get hel', h1.symm, h2.symm,
    elect_depStep hX (sameWarp_symm hwY) hel' hel hkf hf⟩

/-- The softmax lane of the partner warp of a correction thread's statistics barrier. -/
@[expose] def partnerLane (L : Launch) (p st : Nat) : Nat :=
  ctaOf L p * L.block + 32 * (warpOf L p - 8 + 4 * st)

/-- **The statistics partner**: a correction thread's passed `bar.sync` on its statistics
barrier of stage `st` has the partner warp's softmax lane's event of the same ordinal. -/
theorem soft_partner (H : RouteCtx P L mem0 K A X) {p y pc st : Nat} (hp : p < L.threads)
    (h8 : 8 ≤ warpOf L p) (h12 : warpOf L p < 12) (hst : st < 2)
    (hy : X.get (p, y) = some ⟨pc, .bar (statsId st (warpOf L p - 8)) (some 64) .sync⟩)
    (hpass : y + 1 < (X.tr p).length) :
    partnerLane L p st < L.threads ∧ ctaOf L (partnerLane L p st) = ctaOf L p ∧
      warpOf L (partnerLane L p st) = warpOf L p - 8 + 4 * st ∧
      ∃ a pc' cnt md, X.get (partnerLane L p st, a) =
          some ⟨pc', .bar (statsId st (warpOf L p - 8)) cnt md⟩ ∧
        barOrd X (partnerLane L p st) a (statsId st (warpOf L p - 8)) =
          barOrd X p y (statsId st (warpOf L p - 8)) := by
  have hb := H.pre.block
  have hc : ctaOf L (partnerLane L p st) = ctaOf L p := by
    unfold partnerLane ctaOf warpOf
    rw [hb]
    unfold warpOf at h12
    rw [hb] at h12
    omega
  have hw : warpOf L (partnerLane L p st) = warpOf L p - 8 + 4 * st := by
    unfold partnerLane warpOf ctaOf
    rw [hb]
    unfold warpOf at h12 h8
    rw [hb] at h12 h8
    omega
  have hlt := Stats.thread_lt_of_cta hp hc
  refine ⟨hlt, hc, hw, ?_⟩
  obtain ⟨a, pc', cnt, md, ha, hord⟩ :=
    H.soft hst (by omega) hy hpass hlt hc hw
  exact ⟨a, pc', cnt, md, ha, hord⟩

/-- **The statistics witness**: the partner lane's event of the ordinal of a passed `bar.sync` is
an arrival counted by the release the `bar.sync` waits for, so a witness of its return. -/
theorem stats_rendezvous (H : RouteCtx P L mem0 K A X) {p y pc st g a pc' : Nat}
    {cnt : Option Nat} {md : BarMode} (hp : p < L.threads) (h8 : 8 ≤ warpOf L p)
    (h12 : warpOf L p < 12) (hst : st < 2) (hg : g < L.threads) (hc : ctaOf L g = ctaOf L p)
    (hy : X.get (p, y) = some ⟨pc, .bar (statsId st (warpOf L p - 8)) (some 64) .sync⟩)
    (hpass : y + 1 < (X.tr p).length)
    (ha : X.get (g, a) = some ⟨pc', .bar (statsId st (warpOf L p - 8)) cnt md⟩)
    (hord : barOrd X g a (statsId st (warpOf L p - 8)) =
      barOrd X p y (statsId st (warpOf L p - 8))) :
    Witness L X (.thread (g, a)) (p, y) := by
  have hX := H.cons
  have hk : warpOf L p - 8 < 4 := by omega
  have hS := Stats.sources H.stf (st := st) hk
  have hG := Stats.shape H.pre hst hk
  have hsame : SameCta L g p := ⟨hg, hp, by unfold ctaOf at hc; exact hc⟩
  have hf : X.IsBarrier (p, y) (statsId st (warpOf L p - 8)) (some 64) pc := hy
  have hke := hS.arrive_key_of_credit hX hG ha hg hsame.2.2.symm hf hpass
    (by unfold barOrd at hord; exact hord.symm)
  obtain ⟨key, hkf, hdone⟩ := ctaBarDone_of_returned hX hf hpass
  have hkey := hS.arrival_key hX hG hf (CtaBarK.arrival hkf)
  simp only at hkey hke
  unfold barOrd at hord
  rw [hkey, ← hord] at hkf hdone
  obtain ⟨ic, hcomp⟩ := hdone
  exact Witness.of_ctaBarCounted hkf hcomp hke hsame.2.2

/-- A witness of a `bar.sync`'s return precedes each later event of its thread. -/
theorem rendezvous_path {e f : EvId} {pc id : Nat} {cnt : Option Nat}
    (hf : X.get f = some ⟨pc, .bar id cnt .sync⟩) (hr : Witness L X (.thread e) f) {k : Nat}
    (hfk : f.2 < k) (hk : k < (X.tr f.1).length) :
    Relation.TransGen (DepStep L K X) (.thread e, false) (.thread (f.1, k), false) :=
  (Relation.TransGen.single (DepStep.of_witness L hr)).tail
    (DepStep.of_resumes L (Resumes.of_blocking (b := false) hf rfl ⟨rfl, hfk, hk⟩))

/-! ### The nodes of the induction -/

/-- The thread events of the launch (with a bound on the trace lengths). -/
@[expose] def evs (L : Launch) (X : Execution) : Finset EvId :=
  Finset.range L.threads ×ˢ
    Finset.range (∑ g ∈ Finset.range L.threads, (X.tr g).length + 1)

open Classical in
/-- The nodes of the induction: the issues of the thread events and their commit
notifications. -/
@[expose] def nodes (L : Launch) (X : Execution) : Finset (Ref × Bool) :=
  (evs L X).image (fun e => ((.thread e : Ref), false)) ∪
    (evs L X ×ˢ (Finset.univ : Finset (Fin 16))).image
      (fun q => ((.async q.1 (.tcNotify q.2) : Ref), false))

theorem evs_mem (hX : Consistent L K A mem0 X) {e : EvId} {ev : Event}
    (he : X.get e = some ev) : e ∈ evs L X := by
  have hg := event_thread_lt hX he
  have hl := len_of_get he
  have h3 := Finset.single_le_sum (f := fun g => (X.tr g).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hg)
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hg, Finset.mem_range.mpr (by omega)⟩

theorem thread_mem (hX : Consistent L K A mem0 X) {e : EvId} {ev : Event}
    (he : X.get e = some ev) : ((.thread e : Ref), false) ∈ nodes L X := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (evs_mem hX he))

theorem notify_mem (hX : Consistent L K A mem0 X) {e : EvId} {ev : Event} (rank : Fin 16)
    (he : X.get e = some ev) : ((.async e (.tcNotify rank) : Ref), false) ∈ nodes L X := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e, rank),
    Finset.mem_product.mpr ⟨evs_mem hX he, Finset.mem_univ _⟩, rfl⟩)

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The routes of the correction's loads

**ORoute** (`oRoute`, the premise of `OAcc.oready`): a correction load of stage `st`'s
accumulator of credit `q` (`q` arrivals on the stage's P-ready object before it) is a rescale's or
a final pass's (`RouteFacts.corr_ld`).

* **rescale**: the load follows the correction's `bar.sync` on its statistics barrier of the
  stage of an ordinal `G` with `q + 1 ≤ genTiles n G`. The partner softmax warp's lane made its
  `bar.arrive` of ordinal `G` (`Stats.SoftArrives`, `soft_partner`), after an event with
  `genTiles n G` S-full polls before it (`RouteFacts.soft_gen`); that event happens before the
  load (`NamedBar.Sources.arrive_sync_baseCausality`, Core `CtaBarSync` with a `bar.arrive` source,
  as in `Stats.stats_baseCausality`) (`sync_route`).
* **final**: the load follows the correction's successful O-full poll of item `I` with
  `q ≤ n (I + 1)`; a PV MMA of the stage with at most `q` P-ready polls before it has
  `n · (O-full commits before it) < q ≤ n (I + 1)` (`RouteFacts.mma_pv`), so at most `I` O-full
  commits before it. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace OAcc
open Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **The rescale route**: a correction event after its statistics `bar.sync` of stage `st` of an
ordinal `G` with `v ≤ genTiles n G` follows a softmax event of the stage and CTA with at least
`v` S-full polls before it. -/
theorem sync_route (H : RouteCtx P L mem0 K A X) {h i st v : Nat} (hh : h < L.threads)
    (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12) (hst : st < 2) (hlen : i < (X.tr h).length)
    (hs : CorrSync L X h st i v) :
    ∃ g e, g < L.threads ∧ ctaOf L g = ctaOf L h ∧ warpOf L g < 8 ∧ warpOf L g / 4 = st ∧
      e < (X.tr g).length ∧ v ≤ sPolls L X g st e ∧ baseCausality L X (g, e) (h, i) := by
  obtain ⟨y, pcy, hyi, hyget, hG⟩ := hs
  have hpass : y + 1 < (X.tr h).length := by omega
  obtain ⟨hgl, hgc, hgw, b, pc', cnt, md, hb, hord⟩ := soft_partner H hh h8 h12 hst hyget hpass
  have hw' : warpOf L (partnerLane L h st) < 8 := by omega
  obtain ⟨e, heb, hge⟩ := H.rt.soft_gen hgl hw' hb (by unfold statsId; omega)
  have hws : warpOf L (partnerLane L h st) / 4 = st := by omega
  rw [hord, hws] at hge
  have hk : warpOf L h - 8 < 4 := by omega
  refine ⟨partnerLane L h st, e, hgl, hgc, hw', hws, by
    have : b < (X.tr (partnerLane L h st)).length := len_of_get hb
    omega,
    by omega, ?_⟩
  exact (Stats.sources H.stf hk).arrive_sync_baseCausality H.cons (Stats.shape H.pre hst hk)
    ⟨hgl, hh, by unfold ctaOf at hgc; exact hgc⟩ hb hyget hpass
    (by unfold barOrd at hord; exact hord) heb hyi hlen

/-- **ORoute**: the routes of the correction's loads. -/
theorem oRoute (H : RouteCtx P L mem0 K A X) : ORoute L X := by
  intro h i a st vals hh h8 h12 hld hcells
  obtain ⟨st', hst', hpos, hcells', hroute⟩ := H.rt.corr_ld hh h8 h12 hld
  have hst : st = st' := by
    have h1 := hcells 0 hpos
    have h2 := hcells' 0 hpos
    unfold InO at h1 h2
    omega
  subst hst
  have hlen : i < (X.tr h).length := TLd.lt hld
  rcases hroute with hs | ⟨j, pc, p, acq, sc, hji, hget, hq⟩
  · exact .inl (sync_route H hh h8 h12 hst' hlen hs)
  · right
    refine ⟨j, pc, p, acq, sc, hji, hget, fun x hx hxc _ hu => ?_⟩
    obtain ⟨cell, hc, hO⟩ := hxc
    obtain ⟨d, s, acc, mask, hm⟩ := hx
    have hpv := H.rt.mma_pv ⟨d, s, acc, mask, hm⟩ hc hO
    have hlt : kvTiles L * oFullCommits L X x.1 st x.2 <
        kvTiles L * (okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take j) + 1) := by omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    change oFullCommits L X x.1 st x.2 ≤ _
    omega

end OAcc

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The second P-ready gate, from the warp rendezvous and the object's handoff

* **The warp part** (`warp_baseCausality`): a softmax lane's store of tile `u` to the columns `112
  …` is followed by a `wait::st` that happens before every arrival on the second P-ready object by a
  lane of its warp in tile `u`. The arriving lane passed its `u`-th warp barrier before arriving;
  that barrier's instance holds the storing lane's `u`-th warp barrier (`WarpBar.partner`,
  `WarpBar.ordinal_eq`: both lanes name every lane), which follows the store (the store has the warp
  barriers of the earlier tiles before it) and so the `wait::st` (`ScoreFacts.soft_st`: a warp
  barrier is not a `tcgen05` event); the rendezvous is causality (`WarpBar.sync`, DEP-WARP-BARRIER).
* **The object part** (`p2Obs`): `P2Obs` holds, from the object's handoff (`P2Handoff`): an
  arriving softmax lane is its warp's producer, and its arrival of tile `u` is its `u`-th.
* **P2Gate** (`p2Gate_of`): the MMA thread's poll of phase `u` synchronizes with the arrival of tile
  `u` of the producer of the storing lane's warp (the handoff, which provides the arrival), which
  the `wait::st` happens before (the warp part). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- A softmax lane's warp barriers name every lane. -/
theorem soft_mask (hF : P2Facts L X) {h g : Nat} (hh : h < L.threads) (hw : warpOf L h < 8) :
    ∀ j m inst, X.WarpBar (h, j) m inst → electMember m (laneOf L g) := by
  intro j m inst hb
  rw [hF.soft_warpBar hh hw hb]
  exact electMember_full (Nat.mod_lt _ (by decide))

/-- **The warp part.** A softmax lane's store of tile `u` to the columns `112 …` is followed by a
`wait::st` that happens before an arrival on the second P-ready object by a lane of its warp in
tile `u`. -/
theorem warp_baseCausality (hX : Consistent L K A mem0 X) (ht : ScoreFacts L X) (hF : P2Facts L X)
    {h i a g k pc' tx cnt c st : Nat} {vals : List Value} {rel : Bool} {sc : MbarScope}
    (hh : h < L.threads) (hw : warpOf L h < 8) (hs : X.TSt (h, i) a vals .s32x32b)
    (hhg : SameWarp L h g) (hst : st < 2)
    (hk : X.get (g, k) = some ⟨pc', .arrive (pReady2Bar L c st) tx cnt rel sc⟩)
    (hgk : sPolls L X g st k = sPolls L X h (warpOf L h / 4) i) :
    ∃ w pc, i < w ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧ baseCausality L X (h, w) (g, k) := by
  have hg := hhg.1.2.1
  obtain ⟨-, hgw, hgst, -, -, -, -, -, hwb, -⟩ := hF.p2_arrive hg hst hk
  have hwe : warpOf L g = warpOf L h := hhg.2.symm
  rw [hwe] at hgw hgst
  subst hgst
  obtain ⟨-, -, h1, hwi, -, hwait⟩ := ht.soft_st hh hw hs
  obtain ⟨x, hxk, ev, hev, hq, hcnt⟩ := V5.Core.exists_nth Execution.isWarpBar (X.tr g)
    (n := sPolls L X h (warpOf L h / 4) i - 1) (k := k)
    (by change _ < warpBars X g k; omega)
  obtain ⟨pcx, m, inst, rfl⟩ : ∃ pc m inst, ev = ⟨pc, .warpBar m inst⟩ := by
    obtain ⟨pc, kind⟩ := ev
    cases kind <;> simp_all [Execution.isWarpBar]
  have hxw : X.WarpBar (g, x) m inst := ⟨pcx, hev⟩
  have hmg := soft_mask (g := h) hF hg (hwe ▸ hw)
  have hmh := soft_mask (g := g) hF hh hw
  obtain ⟨b, hp⟩ := WarpBar.partner hX (sameWarp_symm hhg) hxw (hmg _ _ _ hxw)
  have hord := WarpBar.ordinal_eq hX (sameWarp_symm hhg) hmg hmh hp
  obtain ⟨m', inst', -, hbw⟩ := id hp
  obtain ⟨pcs, hsget⟩ := id hs
  have hib : i < b := by
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | rfl
    · have h2 := WarpBar.warpBars_succ hbw
      have h3 := V5.Core.countP_take_mono Execution.isWarpBar (X.tr h) (show b + 1 ≤ i by omega)
      change warpBars X g x = _ at hcnt
      change warpBars X h (b + 1) ≤ warpBars X h i at h3
      omega
    · obtain ⟨pcb, hpb⟩ := hbw
      rw [hsget] at hpb
      cases hpb
  obtain ⟨pcb, hbget⟩ := id hbw
  obtain ⟨w, pc, hiw, hwb', hwget, -⟩ :=
    hwait b ⟨hib, _, hbget, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  exact ⟨w, pc, hiw, hwget, WarpBar.sync hhg hp.symm hwb' hxk (len_of_get hk)⟩

/-- **P2Gate**, from the warp rendezvous and the second objects' handoff. -/
theorem p2Gate_of (hX : Consistent L K A mem0 X) (hpre : Pre P L mem0) (ht : ScoreFacts L X)
    (hF : P2Facts L X) (hU : P2Handoff L X) : P2Gate L X := by
  intro h i a vals f hh hw hs _ hf hc hp2
  have hst : warpOf L h / 4 < 2 := by omega
  have h1 := (ht.soft_st hh hw hs).2.2.1
  obtain ⟨j, pcw, p, acq, scw, hjf, hwj, hcnt⟩ :=
    MbarRing.UnitHandoff.exists_poll (X := X) (h := f.1) (f := f.2)
      (m := pReady2Bar L (ctaOf L f.1) (warpOf L h / 4))
      (c := sPolls L X h (warpOf L h / 4) i - 1) (by unfold p2Polls at hp2; omega)
  obtain ⟨hin, hl⟩ := mma_in ht hf
  have hb := hpre.block
  have hlt : 4 * (ctaOf L h - ctaOf L f.1) + warpOf L h % 4 < 8 := by
    have := hc
    unfold leadCta warpOf ctaOf at *
    omega
  have hU' := hU _ _ hl hst
  obtain ⟨k, hk, hsy⟩ := hU' f.1 j pcw p acq scw
    (sPolls L X h (warpOf L h / 4) i - 1) hin hwj hcnt _ ⟨⟨_, hlt⟩, rfl⟩
  obtain ⟨rs, ⟨tx, cnt, pck, hx⟩, -⟩ := hsy
  have hg := event_thread_lt hX hx
  obtain ⟨hgc, hgw⟩ := p2Prod_spec (X := X) hpre (c := ctaOf L f.1) hst ⟨_, hlt⟩
  simp only at hgc hgw
  have hsame : SameWarp L h _ := sameWarp_of hh hg (by
      have := hc
      unfold leadCta at this
      simp only
      omega)
    (by simp only; omega)
  obtain ⟨-, -, -, -, -, -, -, harr, -⟩ := hF.p2_arrive hg hst hx
  obtain ⟨w, pcw', hiw, hwget, hW⟩ := warp_baseCausality hX ht hF hh hw hs hsame hst hx (by
    simp only at harr ⊢
    omega)
  exact ⟨w, pcw', hiw, hwget, hW.trans (hU'.hb (q := sPolls L X h (warpOf L h / 4) i - 1) hin hwj
    hcnt ⟨_, rfl⟩ hk.le hjf hf.lt)⟩

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # P is published to the PV MMAs

A PV MMA of stage `st` and tile `u` (`pPolls = u + 1`) reads its A operand from Tensor Memory, from
the stage's probabilities `P` (`InP st`), which the softmax thread of each row stores in tile `u`.
**PPublished** (`p_aRead`, `p_aReadSource`): the softmax store of tile `u` of the cell is the A
operand's source (Core `ReadSource .a`, EXT-TCFIG):

* it is done before the MMA (`Score.store_done`: its `wait::st`, the arrival on the P-ready
  object, or the warp's elected arrival on the second object for columns `112 …`, and the MMA
  thread's poll of phase `u`);
* every other write of the cell is ordered: a QK MMA of a tile `u' ≤ u` is done before the store
  (the softmax's poll of tile `u` observes the commit of tile `u`, `s_doneBefore`); a QK MMA of a
  later tile is pipelined after the PV MMA (one thread, A in Tensor Memory, the A-read → D-write
  row of §9.7.18.6.2); a store of the thread in an earlier tile is pipelined before it (st→st), one
  in a later tile follows the PV MMA's completion (the commit of tile `u + 1` tracks it); the thread
  stores each cell once per tile. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {A : List Assumption}

variable (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X) (hP : PReadyHandoff L X)
    (h2 : P2Gate L X) (hS : SFullHandoff L X) {mma : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {cellO : Cell} {st : Nat} (hmi : X.MmaIssue mma d s acc mask)
    (hmo : X.MmaCell mma cellO) (hO : InO st cellO) {index pos h i a j : Nat} {vals : List Value}
    (ha : aCell s index = some (tcDataCell32 L h a j, pos)) (hh : h < L.threads)
    (hw : warpOf L h < 8) (hs : X.TSt (h, i) a vals .s32x32b) (hj : j < vals.length)
    (htile : sPolls L X h (warpOf L h / 4) i = pPolls L X mma.1 (warpOf L h / 4) mma.2)
include hpre ht ho hP h2 hS hmi hmo hO ha hh hw hs hj htile

/-- **PPublished: order.** The softmax store of tile `u` of a cell the PV MMA of tile `u` reads is
written before the MMA, and every other write of the cell is ordered with the read. -/
theorem p_aRead :
    WriteBefore L X (h, i) mma ∧ ∀ other, TmemWrite L X other (tcDataCell32 L h a j) →
      other = (h, i) ∨ other = mma ∨ WriteBefore L X other (h, i) ∨ DoneBefore L X mma other ∨
        Pipelined L X .aRead mma .dWrite other ∨ Pipelined L X .aRead mma .cpWrite other := by
  obtain ⟨hP1, hcom, haT, hA⟩ := ht.pv_polls hmi hmo hO
  obtain ⟨hPc, hcta, hhi⟩ := hA index _ pos ha
  obtain ⟨hcells, hlh, hs1, -⟩ := ht.soft_st hh hw hs
  have hPj := hcells j hj
  have hsteq : st = warpOf L h / 4 := by
    unfold InP at hPc hPj
    omega
  subst hsteq
  have hst : warpOf L h / 4 < 2 := by omega
  have hS' : InS (warpOf L h / 4) (tcDataCell32 L h a j) := by
    unfold InP at hPc
    exact ⟨by omega, hPc.2⟩
  have hcm : ctaOf L mma.1 = leadCta (ctaOf L h) := hcta.symm
  have hlm := (mma_in ht ⟨_, _, _, _, hmi⟩).2
  refine ⟨.inr (.inl (store_done ht hP h2 hh hw hs ⟨_, _, _, _, hmi⟩ hcm (by omega)
    fun hall => by rw [htile, hhi (hall j hj)])), fun other hwo => ?_⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d', s', acc', mask', -, -, hoi, -⟩ := id hm
    have hco : ctaOf L other.1 = leadCta (ctaOf L h) := by
      rw [← (mma_s ht hoi hm hS' hst _ hm).2]
      rfl
    have hthr : mma.1 = other.1 := ht.tc_one ⟨_, _, _, _, hmi⟩ (.inl ⟨_, _, _, _, hoi⟩)
      (by rw [hlm, (mma_in ht ⟨_, _, _, _, hoi⟩).2, hco, hcm])
    by_cases hle : sCommits L X other.1 (warpOf L h / 4) other.2 + 1 ≤
        sPolls L X h (warpOf L h / 4) i
    · exact .inr (.inr (.inl (.inl (.inl (s_doneBefore ht hS hh hw ⟨_, _, _, _, hoi⟩
        (by rw [hco, leadCta_idem]) hle (TSt.lt hs))))))
    · have hlt := ht.pv_qk ⟨_, _, _, _, hmi⟩ ⟨_, _, _, _, hoi⟩ hthr hmo hO hm hS' (by omega)
      have hgl := (ht.mma_cells hmi).1
      exact .inr (.inr (.inr (.inr (.inl ⟨⟨⟨hgl, hthr ▸ hgl, by rw [hthr]⟩, by rw [hthr]⟩,
        .inl (IsMma.baseCausality ⟨_, _, _, _, hmi⟩ hthr hlt (IsMma.lt ⟨_, _, _, _, hoi⟩)),
        ⟨d, s, acc, mask, hmi, haT⟩, d', s', acc', mask', hoi⟩))))
  · obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hstc
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
    by_cases hc8 : 8 ≤ warpOf L other.1
    · obtain ⟨st', hst'2, hOc, -⟩ := ho.corr_st hgl hc8 hgw hst'
      have := hOc j' hj'
      rw [← hceq] at this
      unfold InO at this
      unfold InP at hPj
      omega
    have hw' : warpOf L other.1 < 8 := by omega
    have hP' := (ht.soft_st hgl hw' hst').1 j' hj'
    rw [← hceq] at hP'
    have hsteq : warpOf L h / 4 = warpOf L other.1 / 4 := by
      unfold InP at hP' hPj
      omega
    have hthr : h = other.1 := soft_cell_thread hpre hsteq hceq
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    rcases Nat.lt_trichotomy (sPolls L X h (warpOf L h / 4) k)
      (sPolls L X h (warpOf L h / 4) i) with hlt | heq | hgt
    · have hki : k < i := lt_of_count_lt hlt
      obtain ⟨pck, hkget⟩ := hst'
      exact .inr (.inr (.inl (.inr (.inl ⟨⟨a', vals', _, pck, hkget⟩, .inr (.inr
        ⟨⟨⟨hh, hh, rfl⟩, rfl⟩, .inl (baseCausality_tc hkget rfl hki (TSt.lt hs)),
          ⟨a', vals', _, pck, hkget⟩, a, vals, _, hs⟩)⟩))))
    · exact .inl (by rw [ht.soft_st_one hh hw hst' hs hj' hj hceq.symm heq])
    · have hlk := TSt.lt hst'
      exact .inr (.inr (.inr (.inl (s_doneBefore ht hS hh hw ⟨_, _, _, _, hmi⟩
        (by rw [hlm, hcm]) (by omega) hlk))))

/-- **PPublished.** The softmax store of tile `u` is the read source of the A-operand byte of the
PV MMA of tile `u` at its cell (`ReadSource .a`), given that the store is live at the MMA. -/
theorem p_aReadSource (hlive : SourceLive L X (h, i) mma (tcDataCell32 L h a j)) :
    ReadSource L X .a (h, i) mma (tcDataCell32 L h a j) := by
  obtain ⟨hwb, hother⟩ := p_aRead hpre ht ho hP h2 hS hmi hmo hO ha hh hw hs hj htile
  have hne : (h, i) ≠ mma := by
    intro heq
    have h12 := (ht.mma_cells hmi).2.1
    rw [← heq] at h12
    simp only at h12
    omega
  refine readSource_a.mpr ⟨hne, .inr (.inl ⟨a, vals, .s32x32b, j, hs, hj, ?_⟩), hwb,
    fun other hwo => ?_, hlive⟩
  · exact (tcDataCell_s32x32b _ _ _ _).symm
  rcases hother other hwo with h1 | h1 | h1 | h1 | h1 | h1
  · exact .inl h1
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inr (.inl h1)))
  · exact .inr (.inr (.inr (.inr (.inl h1))))
  · exact .inr (.inr (.inr (.inr (.inr h1))))

end Score

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # A QK MMA is done before a later PV MMA reading its cells

A PV MMA `x` of stage `st` reads its A operand from the stage's probabilities (`InP st`, inside
the scores `InS st`), and a QK MMA `w` writing such a cell is the same thread's. When `w` is issued
before `x`, `w` is done before `x` (`scoreDonePv`, the premise `Safety.ScoreDonePv`):

* `w`, of score tile `u` (`u` S-full commits before it), comes before the commit of tile `u`, and
  `x` is of a tile after `u`: a PV MMA of tile `t` precedes the QK MMAs of every tile `≥ t`
  (`ScoreFacts.pv_qk`), so `x` follows the MMA thread's poll of phase `u` of the stage's P-ready
  object;
* that poll observes the P-ready arrival of tile `u` of the softmax thread of row 0 of the stage in
  the leader CTA (`PReadyHandoff`), which follows the thread's S-full poll of tile `u`
  (`RouteFacts.soft_p`);
* that S-full poll observes the completion of every MMA before the commit of tile `u`, `w` among
  them (`Score.sfull_observes`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace TcMmaSources
open Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The thread of row 0 of stage `st`'s softmax in CTA `c`. -/
@[expose] def softRow0 (L : Launch) (c st : Nat) : Nat := c * L.block + 128 * st

/-- The thread of row 0 of a stage's softmax in an issuing thread's CTA is a softmax thread of the
stage, of that CTA. -/
theorem softRow0_spec (hpre : Pre P L mem0) {g st : Nat} (hg : g < L.threads) (hst : st < 2) :
    softRow0 L (ctaOf L g) st < L.threads ∧ warpOf L (softRow0 L (ctaOf L g) st) < 8 ∧
      warpOf L (softRow0 L (ctaOf L g) st) / 4 = st ∧
      ctaOf L (softRow0 L (ctaOf L g) st) = ctaOf L g := by
  have hb := hpre.block
  unfold softRow0 warpOf ctaOf
  unfold Launch.threads at hg ⊢
  rw [hb] at hg ⊢
  have hc : g / 512 < L.grid := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (g / 512 + 1) * 512 ≤ L.grid * 512 := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul] at this
    omega
  · omega
  · omega
  · omega

/-- **ScoreDonePv**: a QK MMA writing a cell that a later PV MMA of its thread reads as A is done
before that PV MMA. -/
theorem scoreDonePv (hpre : Pre P L mem0) (ht : ScoreFacts L X) (htc : TcFacts L X)
    (hr : RouteFacts L X) (hS : SFullHandoff L X) (hP : PReadyHandoff L X) {w x : EvId}
    {cell : Cell} (hw : X.MmaCell w cell) (hx : X.MmaACell x cell) (hthr : w.1 = x.1)
    (hlt : w.2 < x.2) : DoneBefore L X w x := by
  obtain ⟨d, s, acc, mask, index, b, hxi, hac⟩ := hx
  obtain ⟨c0, hc0⟩ := htc.mma_cell hxi
  obtain ⟨hgx, -, -, st, hst, h | h⟩ := ht.mma_cells hxi
  · have hnone := htc.qk_smem hst hxi hc0 (h c0 hc0).1
    simp [aCell, hnone] at hac
  obtain ⟨hO, -⟩ := h c0 hc0
  obtain ⟨-, -, -, hA⟩ := ht.pv_polls hxi hc0 hO
  obtain ⟨hPc, -, -⟩ := hA index cell b hac
  have hS' : InS st cell := by
    unfold InP at hPc
    exact ⟨by omega, hPc.2⟩
  obtain ⟨dw, sw, aw, mw, -, -, hwi, -⟩ := id hw
  have hwm : IsMma X w := ⟨_, _, _, _, hwi⟩
  have hxm : IsMma X x := ⟨_, _, _, _, hxi⟩
  -- `x` is of a tile after `w`'s
  set u := sCommits L X w.1 st w.2 with hu
  have hux : u + 1 ≤ pPolls L X x.1 st x.2 := by
    by_contra hn
    have := ht.pv_qk hxm hwm hthr.symm hc0 hO hw hS' (by omega)
    omega
  -- the softmax thread of row 0 of the stage, in the leader CTA
  obtain ⟨hin, hl⟩ := mma_in ht hxm
  obtain ⟨hhl, hhw, hhst, hhc⟩ := softRow0_spec hpre hgx hst
  set h := softRow0 L (ctaOf L x.1) st
  have hlh : leadCta (ctaOf L h) = ctaOf L x.1 := by rw [hhc, hl]
  have hprod : pProd L (ctaOf L x.1) st h := ⟨hhl, hlh, .inl ⟨hhw, hhst⟩⟩
  -- the MMA thread's poll of phase `u` observes the softmax arrival of tile `u`
  obtain ⟨j, pc, p, acq, sc, hjx, hwj, hcnt⟩ := MbarRing.UnitHandoff.exists_poll
    (X := X) (m := pReadyBar L (ctaOf L x.1) st) (h := x.1) (f := x.2) (c := u) hux
  obtain ⟨e, he, hsy⟩ := hP (ctaOf L x.1) st hl hst x.1 j pc p acq sc u hin hwj hcnt h hprod
  obtain ⟨rs, ⟨tx, cnt, pce, hev⟩, -⟩ := id hsy
  have hev' : X.get (h, e) = some ⟨pce,
      .arrive (pReadyBar L (leadCta (ctaOf L h)) (warpOf L h / 4)) tx cnt true rs⟩ := by
    rw [hlh, hhst]
    exact hev
  have hsp := hr.soft_p hhl hhw hev'
  have hpa : pArr L X h st e = u := by
    unfold pArr
    rw [hlh]
    exact he
  rw [hhst, hpa] at hsp
  -- the softmax thread's S-full poll of tile `u` observes `w`'s completion
  obtain ⟨j', pc', p', acq', sc', hje, hwj', hcnt'⟩ := MbarRing.UnitHandoff.exists_poll
    (X := X) (m := sFullBar L (ctaOf L h) (warpOf L h / 4)) (h := h) (f := e) (c := u)
    (by rw [hhst]; exact hsp)
  have hcw : leadCta (ctaOf L w.1) = leadCta (ctaOf L h) := by rw [hthr, hl, hlh]
  obtain ⟨ws, ho, hsc⟩ := sfull_observes ht hS hhl hhw hwj' hwm hcw (by
    unfold sPolls
    rw [hcnt', hhst])
  have hel : e < (X.tr h).length := len_of_get hev
  have hhx : baseCausality L X (h, e) x :=
    overwrite_gate ht hP hst (by rw [hlh]; exact hprod) (u := u) hpa.le hxm
      (by rw [hlh]) hux
  exact .inl ⟨(h, j'), ws, ho, hsc, (baseCausality_src (f := (h, e)) hwj' rfl rfl hje hel).trans
      hhx⟩

end TcMmaSources

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The stores a PV MMA reads its A operand from

A PV MMA of stage `st` and tile `u` (`pPolls = u + 1`) reads its A operand from Tensor Memory, at
cells of the stage's probabilities in its pair (`ScoreFacts.pv_polls`), each in the first 128
lanes (the PV descriptor is not a half datapath, `aCell_lane`). The cell is in the row of one
softmax thread of the stage (`cellThread`), and that thread stored it in tile `u`
(`pvAStore`, the existence part of `Safety.PvAStores`):

* below column `112`: the MMA thread's poll of phase `u` of the P-ready object observes the
  thread's arrival of tile `u` (`PReadyHandoff`), which comes after its stores of tile `u` of
  those columns (`TcMmaThreadFacts.soft_low`);
* from column `112`: the MMA thread's poll of phase `u` of the second P-ready object observes the
  arrival of tile `u` of the thread's warp's elected lane (`P2Handoff`), which comes after that
  lane's `u`-th warp barrier (`P2Facts.p2_arrive`); the barrier's instance holds the thread's
  `u`-th warp barrier (`WarpBar.partner`, `WarpBar.ordinal_eq`), which comes after its stores of
  tile `u` of those columns (`TcMmaThreadFacts.soft_high`).

The store's value is the value it wrote (`StoreValue`), and the store is live until the MMA:
every release of an allocation covering a cell an MMA accesses follows the MMA's completion
(`MmaLive`, the allocation premise; it is the deallocation order `Safety.MmaDoneDealloc` read on
the cell's allocation record). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace TcMmaSources
open Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **MmaLive**: every release of an allocation covering a cell an MMA accesses follows the MMA's
completion. -/
@[expose] def MmaLive (L : Launch) (X : Execution) : Prop :=
  ∀ {i : EvId} {cell : Cell}, IsMma X i → X.MmaAccess i cell → ∀ cta r, r ∈ X.tmemHistory cta →
    Tmem.Pair.Covers L X r cell.cta i cell.column → ∀ release, Tmem.Pair.ReleaseOf L X r release →
      DoneBefore L X i release

/-- A write is live until an MMA accessing its cell. -/
theorem sourceLive (hlive : MmaLive L X) {i src : EvId} {cell : Cell} (hi : IsMma X i)
    (ha : X.MmaAccess i cell) : SourceLive L X src i cell := by
  intro cta r hr hcov release hrel
  obtain ⟨pci, di, si, acci, maski, hgi⟩ := hi.get
  refine .inl ⟨fun ⟨a, vals, _, pc, h⟩ => ?_, fun ⟨a, vals, _, pc, h⟩ => ?_,
    fun _ => hlive hi ha cta r hr hcov release hrel⟩
  · rw [hgi] at h
    cases h
  · rw [hgi] at h
    cases h

/-- The descriptor of an MMA reading A from Tensor Memory: the PV one. -/
theorem pv_desc (htt : TcMmaThreadFacts L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} (hi : X.MmaIssue i d s acc mask) (ha : s.aTmem.isSome = true) :
    s.descriptor.kind = .f16 .f16 .f32 ∧ s.descriptor.m = 256 ∧ s.descriptor.n = 128 ∧
      s.descriptor.group = .two ∧ s.descriptor.ws = false ∧ halfDatapath s.descriptor = false := by
  have hd := Option.some.inj ((htt.mma_desc hi).2.2 ha)
  rw [← hd]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The descriptor of an MMA reading A from shared memory: the QK one. -/
theorem qk_desc (htt : TcMmaThreadFacts L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} (hi : X.MmaIssue i d s acc mask) (ha : s.aTmem = none) :
    s.descriptor.kind = .f16 .f16 .f32 ∧ s.descriptor.m = 256 ∧ s.descriptor.n = 128 ∧
      s.descriptor.group = .two ∧ s.descriptor.ws = false ∧ halfDatapath s.descriptor = false := by
  have hd := Option.some.inj ((htt.mma_desc hi).2.1 ha)
  rw [← hd]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The softmax thread of stage `st` whose row holds cell `c`. -/
@[expose]
def cellThread (L : Launch) (st : Nat) (c : Cell) : Nat := c.cta * L.block + 128 * st + c.lane

/-- The softmax thread of a cell of the first 128 lanes of a launched CTA: of the stage, of the
cell's CTA and lane. -/
theorem cellThread_spec (hpre : Pre P L mem0) {st : Nat} {c : Cell} (hst : st < 2)
    (hl : c.lane < 128) (hc : c.cta < L.grid) :
    cellThread L st c < L.threads ∧ warpOf L (cellThread L st c) = 4 * st + c.lane / 32 ∧
      ctaOf L (cellThread L st c) = c.cta ∧ tcDataCell32 L (cellThread L st c) 0 c.column = c := by
  have hb := hpre.block
  obtain ⟨cta, lane, col⟩ := c
  dsimp only at hl hc ⊢
  unfold cellThread warpOf ctaOf
  unfold Launch.threads
  simp only [tcDataCell32, laneBase, laneOf, Cell.mk.injEq]
  rw [hb]
  have : (cta + 1) * 512 ≤ L.grid * 512 := Nat.mul_le_mul_right _ hc
  rw [Nat.add_mul] at this
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- A cell of an issuer's pair is in a launched CTA. -/
theorem pair_cta_lt (hpre : Pre P L mem0) {g : Nat} {c : Cell} (hg : g < L.threads)
    (hc : leadCta c.cta = ctaOf L g) : c.cta < L.grid ∧ ctaOf L g ≤ c.cta ∧
      c.cta ≤ ctaOf L g + 1 := by
  have hb := hpre.block
  have hgr := hpre.grid
  unfold leadCta ctaOf at hc
  unfold ctaOf
  unfold Launch.threads at hg
  rw [hb] at hg hc ⊢
  have hlt : g / 512 < L.grid := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact hg
  omega

/-- **The store a PV MMA reads an A byte from**: the softmax thread of the cell's row stored the
cell in the MMA's tile. -/
theorem pvAStore (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : ScoreFacts L X)
    (htc : TcFacts L X) (htt : TcMmaThreadFacts L X) (hF : P2Facts L X) (hP : PReadyHandoff L X)
    (hU : P2Handoff L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {index pos : Nat} {cell : Cell} (hi : X.MmaIssue i d s acc mask)
    (ha : aCell s index = some (cell, pos)) :
    ∃ h k a j, ∃ vals : List Value, h < L.threads ∧ warpOf L h < 8 ∧ X.TSt (h, k) a vals .s32x32b ∧
      j < vals.length ∧ cell = tcDataCell32 L h a j ∧
      sPolls L X h (warpOf L h / 4) k = pPolls L X i.1 (warpOf L h / 4) i.2 := by
  obtain ⟨c0, hc0⟩ := htc.mma_cell hi
  obtain ⟨hgx, -, hl, st, hst, hcs | hcs⟩ := ht.mma_cells hi
  · have hnone := htc.qk_smem hst hi hc0 (hcs c0 hc0).1
    simp [aCell, hnone] at ha
  obtain ⟨hO, -⟩ := hcs c0 hc0
  obtain ⟨hP1, -, haT, hA⟩ := ht.pv_polls hi hc0 hO
  obtain ⟨hPc, hcta, hhigh⟩ := hA index cell pos ha
  have hlane := aCell_lane (pv_desc htt hi haT).2.2.2.2.2 ha
  obtain ⟨hgrid, hc1, hc2⟩ := pair_cta_lt hpre hgx hcta
  obtain ⟨hhl, hhw, hhc, hcell⟩ := cellThread_spec hpre hst hlane hgrid
  set h := cellThread L st cell
  have hhw8 : warpOf L h < 8 := by omega
  have hhst : warpOf L h / 4 = st := by omega
  have hlh : leadCta (ctaOf L h) = ctaOf L i.1 := by rw [hhc, hcta]
  have hxm : IsMma X i := ⟨_, _, _, _, hi⟩
  obtain ⟨hin, -⟩ := mma_in ht hxm
  have hP' : InP (warpOf L h / 4) (tcDataCell32 L h 0 cell.column) := by rw [hcell, hhst]; exact hPc
  refine ⟨h, ?_⟩
  rw [hhst]
  obtain ⟨u, hu⟩ : ∃ u, pPolls L X i.1 st i.2 = u + 1 := ⟨pPolls L X i.1 st i.2 - 1, by omega⟩
  rw [hu]
  by_cases hH : InPHigh st cell
  · -- from column `112`: the second P-ready object and the warp barrier
    have hp2 := hhigh hH
    obtain ⟨j, pc, p, acq, sc, -, hwj, hcnt⟩ := MbarRing.UnitHandoff.exists_poll
      (X := X) (m := pReady2Bar L (ctaOf L i.1) st) (h := i.1) (f := i.2)
      (c := u) (by rw [← hu, ← hp2]; exact le_refl _)
    have hab : 4 * (cell.cta - ctaOf L i.1) + cell.lane / 32 < 8 := by omega
    obtain ⟨k, hk, hsy⟩ := hU (ctaOf L i.1) st hl hst i.1 j pc p acq sc _ hin hwj hcnt
      _ ⟨⟨_, hab⟩, rfl⟩
    obtain ⟨hgc, hgw⟩ := p2Prod_spec (X := X) hpre (c := ctaOf L i.1) hst ⟨_, hab⟩
    set g := p2Prod L X (ctaOf L i.1) st ⟨_, hab⟩
    obtain ⟨rs, ⟨tx, cnt, pck, hx⟩, -⟩ := id hsy
    have hg := event_thread_lt hX hx
    obtain ⟨-, -, -, -, -, -, -, harr, hwb, -⟩ := hF.p2_arrive hg hst hx
    simp only at hgc hgw harr hwb
    have hgw8 : warpOf L g < 8 := by omega
    have hs : SameWarp L g h :=
      sameWarp_of hg hhl (by rw [hgc, hhc]; omega) (by rw [hgw, hhw]; omega)
    obtain ⟨x, hxk, ev, hev, hq, hcx⟩ := V5.Core.exists_nth Execution.isWarpBar (X.tr g)
      (n := u) (k := k) (by change _ < warpBars X g k; omega)
    obtain ⟨pcx, m, inst, rfl⟩ : ∃ pc m inst, ev = ⟨pc, .warpBar m inst⟩ := by
      obtain ⟨pc, kind⟩ := ev
      cases kind <;> simp_all [Execution.isWarpBar]
    have hxw : X.WarpBar (g, x) m inst := ⟨pcx, hev⟩
    have hmg := soft_mask (h := g) (g := h) hF hg hgw8
    have hmh := soft_mask (h := h) (g := g) hF hhl hhw8
    obtain ⟨y, hp⟩ := WarpBar.partner hX hs hxw (hmg _ _ _ hxw)
    have hord := WarpBar.ordinal_eq hX hs hmg hmh hp
    obtain ⟨m', inst', -, hyw⟩ := hp
    have hH' : InPHigh (warpOf L h / 4) (tcDataCell32 L h 0 cell.column) := by
      rw [hcell, hhst]; exact hH
    obtain ⟨k', a', j', vals', -, hst', hj', hceq, hsp⟩ := htt.soft_high hhl hhw8 hyw hP' hH'
    refine ⟨k', a', j', vals', hhl, hhw8, hst', hj', by rw [hceq, hcell], ?_⟩
    rw [← hhst, hsp, ← hord]
    unfold warpBars
    rw [hcx]
  · -- below column `112`: the P-ready object
    obtain ⟨j, pc, p, acq, sc, -, hwj, hcnt⟩ := MbarRing.UnitHandoff.exists_poll
      (X := X) (m := pReadyBar L (ctaOf L i.1) st) (h := i.1) (f := i.2)
      (c := u) (by rw [← hu]; exact le_refl _)
    obtain ⟨e, he, hsy⟩ := hP (ctaOf L i.1) st hl hst i.1 j pc p acq sc _ hin hwj hcnt h
      ⟨hhl, hlh, .inl ⟨hhw8, hhst⟩⟩
    obtain ⟨rs, ⟨tx, cnt, pce, hev⟩, -⟩ := id hsy
    have hev' : X.get (h, e) = some ⟨pce,
        .arrive (pReadyBar L (leadCta (ctaOf L h)) (warpOf L h / 4)) tx cnt true rs⟩ := by
      rw [hlh, hhst]
      exact hev
    have hH' : ¬ InPHigh (warpOf L h / 4) (tcDataCell32 L h 0 cell.column) := by
      rw [hcell, hhst]; exact hH
    obtain ⟨k', a', j', vals', -, hst', hj', hceq, hsp⟩ := htt.soft_low hhl hhw8 hev' hP' hH'
    refine ⟨k', a', j', vals', hhl, hhw8, hst', hj', by rw [hceq, hcell], ?_⟩
    rw [← hhst, hsp, hhst]
    unfold pArr
    rw [hlh, he]

/-- **PvAStores**: each A cell of a PV MMA is written by a softmax store of the MMA's tile, with
the value it stored, live until the MMA. -/
theorem pvAStores (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : ScoreFacts L X)
    (htc : TcFacts L X) (htt : TcMmaThreadFacts L X) (hF : P2Facts L X) (hP : PReadyHandoff L X)
    (hU : P2Handoff L X) (hlive : MmaLive L X) (A' : List Assumption) {i : EvId} {d : Nat}
    {s : OperandSpec} {acc : Bool} {mask : List Nat} {index pos : Nat} {cell : Cell}
    (hi : X.MmaIssue i d s acc mask) (ha : aCell s index = some (cell, pos)) :
    ∃ h k a j, ∃ vals : List Value, ∃ value, h < L.threads ∧ warpOf L h < 8 ∧
      X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧ cell = tcDataCell32 L h a j ∧
      sPolls L X h (warpOf L h / 4) k = pPolls L X i.1 (warpOf L h / 4) i.2 ∧
      vals[j]? = some value ∧ Wrote L A' X (h, k) cell value ∧ SourceLive L X (h, k) i cell := by
  obtain ⟨h, k, a, j, vals, hh, hw, hs, hj, hc, hu⟩ := pvAStore hpre hX ht htc htt hF hP hU hi ha
  refine ⟨h, k, a, j, vals, vals[j], hh, hw, hs, hj, hc, hu, List.getElem?_eq_getElem hj,
    .inr (.inl ⟨a, vals, _, j, hs, List.getElem?_eq_getElem hj,
      hc.trans (tcDataCell_s32x32b _ _ _ _).symm⟩),
    sourceLive hlive ⟨_, _, _, _, hi⟩ (.inr (.inr ⟨d, s, acc, mask, index, pos, hi, ha⟩))⟩

end TcMmaSources

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The accumulator sources of the MMAs

An accumulating MMA `i` reads the old value of each of its cells. Its source (`accSource`, Core
`ReadSource .acc`, `readSource_acc`) is:

* **scores** (`qk_accSource`): the last MMA of `i`'s thread before `i` writing the cell. It is of
  `i`'s score tile (`TcMmaThreadFacts.qk_acc`: a QK MMA of the tile writing the cell precedes `i`),
  pipelined before `i` (one thread, one accumulator). Every other MMA writing the cell is the same
  thread's, pipelined before the source or after `i`. A softmax store of a tile before `i`'s is
  done before the source (`Score.store_done`: the source follows the MMA thread's polls of the
  tile's phases, `ScoreFacts.qk_polls`); one of `i`'s tile or later follows `i`'s completion (the
  softmax's S-full poll of the tile observes it, `Score.s_doneBefore`). No correction store writes
  the scores.
* **output accumulator** (`pv_accSource`): the last MMA of `i`'s thread before `i` writing the
  cell, of `i`'s tile or of the tile before (`TcMmaThreadFacts.pv_acc`). Of `i`'s tile, it is the
  source: correction stores of earlier credits are done before it and later ones follow `i`
  (`OAcc.store_done`, `OAcc.done_store`). Of the tile before, `i` is the first MMA of its tile
  `u` writing the cell, and the source is the correction store of credit `u` writing the cell when
  there is one (the rescale, `OAcc.o_accSource_store`), the MMA otherwise (`OAcc.o_accSource_skip`).

Every source is live until `i` (`MmaLive`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace TcMmaSources
open Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem sCommits_mono {g st k k' : Nat} (h : k ≤ k') :
    sCommits L X g st k ≤ sCommits L X g st k' :=
  countP_take_mono _ _ h

theorem pPolls_mono {g st k k' : Nat} (h : k ≤ k') : pPolls L X g st k ≤ pPolls L X g st k' := by
  unfold pPolls okPolls
  exact countP_take_mono _ _ h

/-- Two MMAs of one thread with the same accumulator, in program order, are a D→D pipelined
pair. -/
theorem mma_pipe (ht : ScoreFacts L X) {x y : EvId} {d d' : Nat} {s s' : OperandSpec}
    {acc acc' : Bool} {mask mask' : List Nat} (hx : X.MmaIssue x d s acc mask)
    (hy : X.MmaIssue y d' s' acc' mask') (hthr : x.1 = y.1) (hlt : x.2 < y.2)
    (hacc : SameAccumulator d s d' s') : Pipelined L X .dWrite x .dWrite y := by
  obtain ⟨hg, -⟩ := ht.mma_cells hx
  have hyl : y.2 < (X.tr y.1).length := IsMma.lt ⟨_, _, _, _, hy⟩
  exact ⟨⟨⟨hg, hthr ▸ hg, by rw [hthr]⟩, by rw [hthr]⟩,
    .inl (IsMma.baseCausality ⟨_, _, _, _, hx⟩ hthr hlt
        hyl), d, s, acc, mask, d', s', acc', mask', hx, hy,
    hacc⟩

/-- **The accumulator source of a QK MMA at its last writer**: the last MMA `K` of its thread
before it writing the cell, after as many commits to the stage's S-full object. -/
theorem qk_accSource_last (ht : ScoreFacts L X) (ho : OAccFacts L X) (hS : SFullHandoff L X)
    (hP : PReadyHandoff L X) (h2 : P2Gate L X) (hlive : MmaLive L X)
    {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {cell : Cell}
    {st : Nat} (hst : st < 2) (hi : X.MmaIssue i d s acc mask) (hc : X.MmaCell i cell)
    (hS' : InS st cell) {K : Nat} (hK : K < i.2) (hcK : X.MmaCell (i.1, K) cell)
    (hcnt : sCommits L X i.1 st K = sCommits L X i.1 st i.2)
    (hmax : ∀ k, k < i.2 ∧ X.MmaCell (i.1, k) cell → k ≤ K) :
    ReadSource L X .acc (i.1, K) i cell := by
  obtain ⟨dK, sK, aK, mK, -, -, hiK, -⟩ := id hcK
  have hxm : IsMma X i := ⟨_, _, _, _, hi⟩
  have hKm : IsMma X (i.1, K) := ⟨_, _, _, _, hiK⟩
  have hcell : leadCta cell.cta = ctaOf L i.1 := (mma_s ht hi hc hS' hst cell hc).2
  refine readSource_acc.mpr ⟨fun h => by simp only [Prod.ext_iff] at h; omega, .inl hcK,
    .inl (.inr (mma_pipe ht hiK hi rfl hK (ht.mma_acc hiK hi hcK hc rfl (.inl ⟨hS', hS'⟩)))),
    fun other hwo => ?_, sourceLive hlive hxm (.inl hc)⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d', s', acc', mask', -, -, hoi, -⟩ := id hm
    have hco := (mma_s ht hoi hm hS' hst cell hm).2
    have hthr : other.1 = i.1 := ht.tc_one ⟨_, _, _, _, hoi⟩ (.inl hxm) (by rw [← hco, ← hcell])
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    rcases Nat.lt_trichotomy k K with hlt | rfl | hgt
    · exact .inr (.inr (.inl (.inl (.inr (mma_pipe ht hoi hiK rfl hlt
        (ht.mma_acc hoi hiK hm hcK rfl (.inl ⟨hS', hS'⟩)))))))
    · exact .inl rfl
    · rcases Nat.lt_trichotomy k i.2 with h | h | h
      · exact absurd (hmax k ⟨h, hm⟩) (by omega)
      · exact .inr (.inl (Prod.ext rfl h))
      · exact .inr (.inr (.inr (.inr (mma_pipe ht hi hoi rfl h
          (ht.mma_acc hi hoi hc hm rfl (.inl ⟨hS', hS'⟩))))))
  · obtain ⟨g, k⟩ := other
    obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hstc
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
    by_cases h8 : 8 ≤ warpOf L g
    · obtain ⟨st', -, hOc, -⟩ := ho.corr_st hgl h8 hgw hst'
      have := hOc j' hj'
      rw [← hceq] at this
      unfold InO at this
      unfold InS at hS'
      omega
    have hw' : warpOf L g < 8 := by omega
    have hP' := (ht.soft_st hgl hw' hst').1 j' hj'
    rw [← hceq] at hP'
    have hws : warpOf L g / 4 = st := by
      unfold InP at hP'
      unfold InS at hS'
      omega
    have hcta : cell.cta = ctaOf L g := by rw [hceq]; rfl
    by_cases hle : sPolls L X g st k ≤ sCommits L X i.1 st i.2
    · obtain ⟨hq1, hq2⟩ := ht.qk_polls hKm hcK hS'
      simp only at hq1 hq2
      refine .inr (.inr (.inl (.inr (.inl (store_done ht hP h2 hgl hw' hst' hKm ?_ ?_ ?_)))))
      · show ctaOf L i.1 = _
        rw [← hcell, hcta]
      · rw [hws]
        show _ ≤ pPolls L X i.1 st K
        omega
      · intro _
        rw [hws]
        show _ ≤ p2Polls L X i.1 st K
        omega
    · exact .inr (.inr (.inr (.inl (s_doneBefore ht hS hgl hw' hxm
        (by rw [← hcell, hcta, leadCta_idem]) (by rw [hws]; omega) (TSt.lt hst')))))

/-- **The accumulator source of a QK MMA**: the last MMA of its thread before it writing the
cell. -/
theorem qk_accSource (ht : ScoreFacts L X) (ho : OAccFacts L X) (htt : TcMmaThreadFacts L X)
    (hS : SFullHandoff L X) (hP : PReadyHandoff L X) (h2 : P2Gate L X) (hlive : MmaLive L X)
    {i : EvId} {d : Nat} {s : OperandSpec} {mask : List Nat} {cell : Cell} {st : Nat}
    (hst : st < 2) (hi : X.MmaIssue i d s true mask) (hc : X.MmaCell i cell)
    (hS' : InS st cell) :
    ∃ k < i.2, X.MmaCell (i.1, k) cell ∧ ReadSource L X .acc (i.1, k) i cell := by
  classical
  obtain ⟨k0, hk0, hc0, hcnt0⟩ := htt.qk_acc hi hc hS'
  let Q : Nat → Prop := fun k => k < i.2 ∧ X.MmaCell (i.1, k) cell
  have hQ : Q (Nat.findGreatest Q i.2) := Nat.findGreatest_spec (m := k0) hk0.le ⟨hk0, hc0⟩
  have hmax : ∀ k, Q k → k ≤ Nat.findGreatest Q i.2 := fun k hk => Nat.le_findGreatest hk.1.le hk
  obtain ⟨hK, hcK⟩ := hQ
  have hm1 := sCommits_mono (L := L) (X := X) (g := i.1) (st := st) (hmax k0 ⟨hk0, hc0⟩)
  have hm2 := sCommits_mono (L := L) (X := X) (g := i.1) (st := st) hK.le
  exact ⟨_, hK, hcK, qk_accSource_last ht ho hS hP h2 hlive hst hi hc hS' hK hcK (by omega) hmax⟩

/-- **The accumulator source of a PV MMA in its tile**: the last MMA `K` of its thread before it
writing the cell, when it is of the same tile. -/
theorem pv_accSource_tile (ht : ScoreFacts L X) (ho : OAccFacts L X) (hP : PReadyHandoff L X)
    (hR : OAcc.OReady L X) (hlive : MmaLive L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {cell : Cell} {st : Nat} (hst : st < 2)
    (hi : X.MmaIssue i d s acc mask) (hc : X.MmaCell i cell) (hO : InO st cell) {K : Nat}
    (hK : K < i.2) (hcK : X.MmaCell (i.1, K) cell)
    (htile : pPolls L X i.1 st K = pPolls L X i.1 st i.2)
    (hmax : ∀ k, k < i.2 ∧ X.MmaCell (i.1, k) cell → k ≤ K) :
    ReadSource L X .acc (i.1, K) i cell := by
  obtain ⟨dK, sK, aK, mK, -, -, hiK, -⟩ := id hcK
  have hxm : IsMma X i := ⟨_, _, _, _, hi⟩
  have hKm : IsMma X (i.1, K) := ⟨_, _, _, _, hiK⟩
  have hcell : leadCta cell.cta = ctaOf L i.1 := (mma_o ht hi hc hO cell hc).2
  refine readSource_acc.mpr ⟨fun h => by simp only [Prod.ext_iff] at h; omega, .inl hcK,
    .inl (.inr (mma_pipe ht hiK hi rfl hK (ht.mma_acc hiK hi hcK hc rfl (.inr ⟨hO, hO⟩)))),
    fun other hwo => ?_, sourceLive hlive hxm (.inl hc)⟩
  rcases tmemWrite_of_no_copy ht.no_cp ht.no_shift hwo with hm | hstc
  · obtain ⟨d', s', acc', mask', -, -, hoi, -⟩ := id hm
    have hco := (mma_o ht hoi hm hO cell hm).2
    have hthr : other.1 = i.1 := ht.tc_one ⟨_, _, _, _, hoi⟩ (.inl hxm) (by rw [← hco, ← hcell])
    obtain ⟨g, k⟩ := other
    simp only at hthr
    subst hthr
    rcases Nat.lt_trichotomy k K with hlt | rfl | hgt
    · exact .inr (.inr (.inl (.inl (.inr (mma_pipe ht hoi hiK rfl hlt
        (ht.mma_acc hoi hiK hm hcK rfl (.inr ⟨hO, hO⟩)))))))
    · exact .inl rfl
    · rcases Nat.lt_trichotomy k i.2 with h | h | h
      · exact absurd (hmax k ⟨h, hm⟩) (by omega)
      · exact .inr (.inl (Prod.ext rfl h))
      · exact .inr (.inr (.inr (.inr (mma_pipe ht hi hoi rfl h
          (ht.mma_acc hi hoi hc hm rfl (.inr ⟨hO, hO⟩))))))
  · obtain ⟨g, k⟩ := other
    obtain ⟨a', vals', j', hst', hj', hceq⟩ := ht.storeCell hstc
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hst')
    have h8 : 8 ≤ warpOf L g := by
      by_contra h8
      have hP' := (ht.soft_st hgl (by omega) hst').1 j' hj'
      rw [← hceq] at hP'
      unfold InP at hP'
      unfold InO at hO
      omega
    have hO' : InO st (tcDataCell32 L g a' j') := hceq ▸ hO
    have hcta : cell.cta = ctaOf L g := by rw [hceq]; rfl
    by_cases hle : pArr L X g st k + 1 ≤ pPolls L X i.1 st i.2
    · exact .inr (.inr (.inl (.inr (.inl (OAcc.store_done ht ho hP hgl h8 hgw hst hst' hj' hO'
        hKm (by show ctaOf L i.1 = _; rw [← hcell, hcta])
        (by show _ ≤ pPolls L X i.1 st K; omega))))))
    · exact .inr (.inr (.inr (.inl (OAcc.done_store ho hR hgl h8 hgw hst' hj' hO' hxm
        ⟨_, hc, hO⟩ (by rw [← hcell, hcta]) (by omega)))))

/-- **The accumulator source of a PV MMA**: the last MMA of its thread before it writing the cell,
or, for the first MMA of a tile writing the cell, the rescale store of the cell. -/
theorem pv_accSource (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (htt : TcMmaThreadFacts L X) (hP : PReadyHandoff L X) (hR : OAcc.OReady L X)
    (hlive : MmaLive L X) {i : EvId} {d : Nat} {s : OperandSpec} {mask : List Nat} {cell : Cell}
    {st : Nat} (hst : st < 2) (hi : X.MmaIssue i d s true mask) (hc : X.MmaCell i cell)
    (hO : InO st cell) :
    ∃ src, ReadSource L X .acc src i cell ∧ ((src.1 = i.1 ∧ src.2 < i.2 ∧ X.MmaCell src cell) ∨
      (src.1 < L.threads ∧ 8 ≤ warpOf L src.1 ∧ warpOf L src.1 < 12 ∧ StoreCell L X src cell)) := by
  classical
  obtain ⟨k0, hk0, hc0, hcnt0⟩ := htt.pv_acc hi hc hO
  let Q : Nat → Prop := fun k => k < i.2 ∧ X.MmaCell (i.1, k) cell
  have hQ : Q (Nat.findGreatest Q i.2) := Nat.findGreatest_spec (m := k0) hk0.le ⟨hk0, hc0⟩
  have hmax : ∀ k, Q k → k ≤ Nat.findGreatest Q i.2 := fun k hk => Nat.le_findGreatest hk.1.le hk
  set K := Nat.findGreatest Q i.2
  obtain ⟨hK, hcK⟩ := hQ
  obtain ⟨dK, sK, aK, mK, -, -, hiK, -⟩ := id hcK
  have hm1 := pPolls_mono (L := L) (X := X) (g := i.1) (st := st) (hmax k0 ⟨hk0, hc0⟩)
  have hm2 := pPolls_mono (L := L) (X := X) (g := i.1) (st := st) hK.le
  have hxm : IsMma X i := ⟨_, _, _, _, hi⟩
  have hKm : IsMma X (i.1, K) := ⟨_, _, _, _, hiK⟩
  have hcell : leadCta cell.cta = ctaOf L i.1 := (mma_o ht hi hc hO cell hc).2
  have hthr_of : ∀ x : EvId, IsMma X x → X.MmaCell x cell → x.1 = i.1 := by
    intro x hx hcx
    obtain ⟨d', s', acc', mask', hx'⟩ := hx
    have hco := (mma_o ht hx' hcx hO cell hcx).2
    exact ht.tc_one ⟨_, _, _, _, hx'⟩ (.inl hxm) (by rw [← hco, ← hcell])
  -- a store of the accumulator is a correction thread's
  have hcorr : ∀ {g k a j : Nat} {vals : List Value}, X.TSt (g, k) a vals .s32x32b →
    j < vals.length →
      tcDataCell32 L g a j = cell → g < L.threads ∧ 8 ≤ warpOf L g ∧ warpOf L g < 12 := by
    intro g k a j vals hs hj hceq
    obtain ⟨hgl, hgw⟩ := ht.tc_role (.inr hs)
    refine ⟨hgl, ?_, hgw⟩
    by_contra h8
    have hP' := (ht.soft_st hgl (by omega) hs).1 j hj
    rw [hceq] at hP'
    unfold InP at hP'
    unfold InO at hO
    omega
  by_cases htile : pPolls L X i.1 st K = pPolls L X i.1 st i.2
  · -- the last MMA writing the cell is of `i`'s tile
    exact ⟨(i.1, K), pv_accSource_tile ht ho hP hR hlive hst hi hc hO hK hcK htile hmax,
      .inl ⟨rfl, hK, hcK⟩⟩
  · -- `i` is the first MMA of its tile writing the cell
    have hb1 : pPolls L X i.1 st K + 1 = pPolls L X i.1 st i.2 := by omega
    have hfirst : ∀ x, IsMma X x → X.MmaCell x cell →
        pPolls L X i.1 st K + 1 ≤ pPolls L X x.1 st x.2 → x = i ∨ i.2 < x.2 := by
      intro x hx hcx hle
      have hx1 := hthr_of x hx hcx
      rcases Nat.lt_trichotomy x.2 i.2 with h | h | h
      · exfalso
        have hq := hmax x.2 ⟨h, by rw [← hx1]; exact hcx⟩
        have := pPolls_mono (L := L) (X := X) (g := i.1) (st := st) hq
        rw [hx1] at hle
        omega
      · exact .inl (Prod.ext hx1 h)
      · exact .inr h
    by_cases hex : ∃ g k a j, ∃ vals : List Value, X.TSt (g, k) a vals .s32x32b ∧ j < vals.length ∧
        tcDataCell32 L g a j = cell ∧ pArr L X g st k = pPolls L X i.1 st K
    · -- the rescale store of the cell
      obtain ⟨g, k, a, j, vals, hs, hj, hceq, hpa⟩ := hex
      obtain ⟨hgl, h8, hgw⟩ := hcorr hs hj hceq
      subst hceq
      have hsrc := OAcc.o_accSource_store hpre ht ho hP hR hgl h8 hgw hs hj hO hxm hc
        (by omega) (fun x hx hcx hle => hfirst x hx hcx (by rw [← hpa]; exact hle))
        (sourceLive hlive hxm (.inl hc))
      exact ⟨(g, k), hsrc, .inr ⟨hgl, h8, hgw, storeCell32 hs hj⟩⟩
    · -- no rescale of the cell: the last MMA of the tile before
      have hlast : ∀ x, IsMma X x → X.MmaCell x cell →
          pPolls L X x.1 st x.2 ≤ pPolls L X (i.1, K).1 st (i.1, K).2 →
          x = (i.1, K) ∨ x.2 < (i.1, K).2 := by
        intro x hx hcx hle
        have hx1 := hthr_of x hx hcx
        simp only at hle ⊢
        rcases Nat.lt_trichotomy x.2 K with h | h | h
        · exact .inr h
        · exact .inl (Prod.ext hx1 h)
        · exfalso
          by_cases hxi : x.2 < i.2
          · exact absurd (hmax x.2 ⟨hxi, by rw [← hx1]; exact hcx⟩) (by omega)
          · have := pPolls_mono (L := L) (X := X) (g := i.1) (st := st)
              (show i.2 ≤ x.2 by omega)
            rw [hx1] at hle
            omega
      have hsrc := OAcc.o_accSource_skip ht ho hP hR hO hst hKm hcK hxm hc (by simp only; omega)
        hlast (fun x hx hcx hle => hfirst x hx hcx hle)
        (fun g k a j vals hs hj hceq hpa => hex ⟨g, k, a, j, vals, hs, hj, hceq, hpa⟩)
        (sourceLive hlive hxm (.inl hc))
      exact ⟨(i.1, K), hsrc, .inl ⟨rfl, hK, hcK⟩⟩

/-- **The accumulator source of an accumulating MMA**: an earlier MMA of its thread writing the
cell, or a correction store of the cell. -/
theorem accSource (hpre : Pre P L mem0) (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (htt : TcMmaThreadFacts L X) (hS : SFullHandoff L X) (hP : PReadyHandoff L X)
    (h2 : P2Gate L X) (hR : OAcc.OReady L X) (hlive : MmaLive L X) {i : EvId} {d : Nat}
    {s : OperandSpec} {mask : List Nat} {cell : Cell} (hi : X.MmaIssue i d s true mask)
    (hc : X.MmaCell i cell) :
    ∃ src, ReadSource L X .acc src i cell ∧ ((src.1 = i.1 ∧ src.2 < i.2 ∧ X.MmaCell src cell) ∨
      (src.1 < L.threads ∧ 8 ≤ warpOf L src.1 ∧ warpOf L src.1 < 12 ∧ StoreCell L X src cell)) := by
  obtain ⟨-, -, -, st, hst, h | h⟩ := ht.mma_cells hi
  · obtain ⟨k, hk, hck, hsrc⟩ := qk_accSource ht ho htt hS hP h2 hlive hst hi hc (h cell hc).1
    exact ⟨_, hsrc, .inl ⟨rfl, hk, hck⟩⟩
  · exact pv_accSource hpre ht ho htt hP hR hlive hst hi hc (h cell hc).1

end TcMmaSources

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The values of the MMAs' results

Every MMA is a `kind::f16` MMA with an `.f32` accumulator, M = 256 and N = 128 (`qk_desc`,
`pv_desc`), evaluated by the kernel's assumption `fa4-fwd-ideal-arith` (the first of `asms`). A
completed MMA read its operands (`DEP-ASYNC-ORIGIN`), so its ideal arithmetic gives a
single-precision float at every result cell (`TcMma.eval_ok`) when its operand elements are FP16
values and its old value, when it accumulates, is a single-precision float:

* **shared operands** (`SmemElements`, a premise): the elements of B, and of A when A is in
  shared memory, are FP16 values: the bytes the input rings' tensor loads copied from the FP16
  inputs `Q`, `K`, `V` (`Rings.read_source`);
* **Tensor Memory A** (`pv_elements`): the two bytes of an element of a PV MMA's A operand are two
  adjacent bytes of one word (`aCell_pair`), read from the softmax store of the MMA's tile
  (`pvAStore`, `Score.p_aReadSource`, Core `AReadOk`), whose word is a pair of FP16 values
  (`TcMmaThreadFacts.soft_f16`) once the softmax thread's earlier loads returned single-precision
  floats;
* **old values** (`accSource`): the accumulator source is an earlier MMA of the thread writing the
  cell, pipelined before it with the same footprint (`sameAcc`), so completed (Core
  `CompletionClosed`) with a value by induction along the thread (`results`), or a correction
  store, whose words are single-precision floats (`TcMmaThreadFacts.corr_f32`) once the
  correction's earlier loads and statistics reads were finite.

The loads these facts need are of the MMAs' own results, so one induction covers them: a softmax
or correction load that precedes the MMA in the tcgen05 orders reads an MMA of the same thread
that is earlier (`hearly`: the orders have no cycle, `tcStep_acyclic`), whose result the
induction already gives (`softLoad_f32`, `corrLoad_f32`; the statistics word's store follows the
softmax loads, `ValueCtx.stats`).

Exports: `mmaValues` (`Safety.MmaValues`), `accSources` (`Safety.AccSources`), `pvAStoresAt`
(`Safety.PvAStores`), `softLoads_f32` and `corrStore_f32`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace TcMmaSources
open Score

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **SmemElements**: every element a completed MMA read from shared memory is an FP16 value:
each row of B, and each row of A when A is in shared memory. -/
@[expose] def SmemElements (X : Execution) : Prop :=
  ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {row k : Nat}, X.MmaIssue i d s acc mask →
    X.async.mmaDone i = true → X.async.mmaOperands i = some ops → k < 16 →
    (row < s.descriptor.n →
      ∃ y, Assumption.idealMmaElement (.f16 .f16 .f32) .b ops.b row k = .ok y) ∧
    (s.aTmem = none → row < s.descriptor.m →
      ∃ x, Assumption.idealMmaElement (.f16 .f16 .f32) .a ops.a row k = .ok x)

/-- Two MMAs writing a common cell have the same accumulator and write the same cells. -/
theorem sameAcc (ht : ScoreFacts L X) (htc : TcFacts L X) (htt : TcMmaThreadFacts L X)
    {x y : EvId} {d d' : Nat} {s s' : OperandSpec} {acc acc' : Bool} {mask mask' : List Nat}
    {cell : Cell} (hx : X.MmaIssue x d s acc mask) (hy : X.MmaIssue y d' s' acc' mask')
    (hcx : X.MmaCell x cell) (hcy : X.MmaCell y cell) :
    SameAccumulator d s d' s' ∧
      ∀ row col, writeCell s d mask row col = writeCell s' d' mask' row col := by
  obtain ⟨-, -, -, st, hst, h | h⟩ := ht.mma_cells hx
  · have hS := (h cell hcx).1
    have hacc := ht.mma_acc hx hy hcx hcy rfl (.inl ⟨hS, hS⟩)
    have hdx := (htt.mma_desc hx).2.1 (htc.qk_smem hst hx hcx hS)
    have hdy := (htt.mma_desc hy).2.1 (htc.qk_smem hst hy hcy hS)
    have hdesc : s.descriptor = s'.descriptor := Option.some.inj (hdx.symm.trans hdy)
    refine ⟨hacc, fun row col => ?_⟩
    rw [writeCell_congr hdesc hacc.2.2.2.1 hacc.2.2.2.2, hacc.1, (htt.mma_desc hx).1,
      (htt.mma_desc hy).1]
  · have hO := (h cell hcx).1
    have hacc := ht.mma_acc hx hy hcx hcy rfl (.inr ⟨hO, hO⟩)
    have hdx := (htt.mma_desc hx).2.2 (ht.pv_polls hx hcx hO).2.2.1
    have hdy := (htt.mma_desc hy).2.2 (ht.pv_polls hy hcy hO).2.2.1
    have hdesc : s.descriptor = s'.descriptor := Option.some.inj (hdx.symm.trans hdy)
    refine ⟨hacc, fun row col => ?_⟩
    rw [writeCell_congr hdesc hacc.2.2.2.1 hacc.2.2.2.2, hacc.1, (htt.mma_desc hx).1,
      (htt.mma_desc hy).1]

/-- An earlier MMA of a completed MMA's thread writing one of its cells has completed. -/
theorem src_done (hX : Consistent L kernel asms mem0 X) (ht : ScoreFacts L X)
    (htc : TcFacts L X) (htt : TcMmaThreadFacts L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {cell : Cell} {k : Nat} (hi : X.MmaIssue i d s acc mask)
    (hc : X.MmaCell i cell) (hk : k < i.2) (hcs : X.MmaCell (i.1, k) cell)
    (hd : X.async.mmaDone i = true) : X.async.mmaDone (i.1, k) = true := by
  obtain ⟨dK, sK, aK, mK, rowK, colK, hiK, hposK⟩ := id hcs
  obtain ⟨hacc, hw⟩ := sameAcc ht htc htt hiK hi hcs hc
  exact hX.mmaCompletion (i.1, k) i ⟨rfl, hk, mma_pipe ht hiK hi rfl hk hacc,
    _, _, _, _, _, _, _, _, hiK, hi, hw, rowK, colK, cell, hposK⟩ hd

/-- A completed MMA recorded its operands. -/
theorem operands_of_done (hX : Consistent L kernel asms mem0 X) {i : EvId}
    (hd : X.async.mmaDone i = true) : ∃ ops, X.async.mmaOperands i = some ops := by
  have hst := hX.tma.2.1.2 i hd
  cases h : X.async.mmaOperands i with
  | none => simp [AsyncCopy.Snapshot.mmaStarted, h] at hst
  | some ops => exact ⟨ops, rfl⟩

/-- The descriptor of every MMA. -/
theorem mma_desc' (htt : TcMmaThreadFacts L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i d s acc mask) :
    s.descriptor.kind = .f16 .f16 .f32 ∧ s.descriptor.m = 256 ∧ s.descriptor.n = 128 ∧
      s.descriptor.group = .two ∧ s.descriptor.ws = false ∧ halfDatapath s.descriptor = false := by
  cases ha : s.aTmem with
  | none => exact qk_desc htt hi ha
  | some _ => exact pv_desc htt hi (by simp [ha])

/-- **PvAStores** in the form of the safety premise. -/
theorem pvAStoresAt (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : ScoreFacts L X) (htc : TcFacts L X) (htt : TcMmaThreadFacts L X) (hF : P2Facts L X)
    (hP : PReadyHandoff L X) (hU : P2Handoff L X) (hlive : MmaLive L X) :
    ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {index pos : Nat}
      {cell : Cell}, X.MmaIssue i d s acc mask → X.async.mmaDone i = true →
      aCell s index = some (cell, pos) →
        ∃ h k a j vals value, h < L.threads ∧ warpOf L h < 8 ∧ X.TSt (h, k) a vals .s32x32b ∧
          j < vals.length ∧ cell = tcDataCell32 L h a j ∧
          sPolls L X h (warpOf L h / 4) k = pPolls L X i.1 (warpOf L h / 4) i.2 ∧
          Wrote L asms X (h, k) cell value ∧ SourceLive L X (h, k) i cell := by
  intro i d s acc mask index pos cell hi _ ha
  obtain ⟨h, k, a, j, vals, value, hh, hw, hs, hj, hc, hu, -, hwr, hl⟩ :=
    pvAStores hpre hX ht htc htt hF hP hU hlive asms hi ha
  exact ⟨h, k, a, j, vals, value, hh, hw, hs, hj, hc, hu, hwr, hl⟩

/-- **The A elements of a completed PV MMA are FP16 values**: each is read from a softmax store's
packed pair of FP16 values. -/
theorem pv_elements (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : ScoreFacts L X) (ho : OAccFacts L X) (htc : TcFacts L X) (htt : TcMmaThreadFacts L X)
    (hF : P2Facts L X) (hP : PReadyHandoff L X) (hU : P2Handoff L X) (h2 : P2Gate L X)
    (hS : SFullHandoff L X) (hlive : MmaLive L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {ops : AsyncCopy.MmaOperands} (hi : X.MmaIssue i d s acc mask)
    (haT : s.aTmem.isSome = true) (hops : X.async.mmaOperands i = some ops) {row k : Nat}
    (hrow : row < 256) (hk : k < 16)
    (hsl : ∀ {h0 k0 : Nat}, h0 < L.threads → warpOf L h0 < 8 →
      leadCta (ctaOf L h0) = leadCta (ctaOf L i.1) →
      Relation.TransGen (TcStep L X) (h0, k0) i →
      ∀ pc a' (vals' : List Value),
        X.get (h0, k0) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') :
    ∃ x, Assumption.idealMmaElement (.f16 .f16 .f32) .a ops.a row k = .ok x := by
  obtain ⟨hkd, hm, -, -, hws, -⟩ := pv_desc htt hi haT
  -- the A cell of the element's first byte
  have hbytes : 2 * (row * 16 + k) < Operand.bytes .a s.descriptor := by
    simp only [Operand.bytes, Operand.rows, Operand.extent, hkd, hm, hws, Kind.k, Kind.width]
    simp
    omega
  obtain ⟨⟨cell, p⟩, hac⟩ : ∃ c, aCell s (2 * (row * 16 + k)) = some c := by
    rcases (htc.mma_shape hi).2.2.2.2.2.2.2.2.2 .a _ hbytes with ⟨loc, hl⟩ | ⟨-, hc⟩
    · rw [byteLoc_a_tmem haT] at hl
      cases hl
    · exact hc
  obtain ⟨hac1, hp2, hp4⟩ := aCell_pair hac
  -- the output accumulator cell the MMA writes
  obtain ⟨c0, hc0⟩ := htc.mma_cell hi
  obtain ⟨-, -, -, st, hst, hcs | hcs⟩ := ht.mma_cells hi
  · have hnone := htc.qk_smem hst hi hc0 (hcs c0 hc0).1
    simp [hnone] at haT
  have hO := (hcs c0 hc0).1
  -- the softmax store of the cell
  obtain ⟨h, kk, a, j, vals, value, hh, hw, hs, hj, hceq, hu, hval, hwr, hl⟩ :=
    pvAStores hpre hX ht htc htt hF hP hU hlive asms hi hac
  have hvm : value ∈ vals := List.mem_of_getElem? hval
  subst hceq
  have hsrc := fun {index pos : Nat} (ha : aCell s index = some (tcDataCell32 L h a j, pos)) =>
    p_aReadSource hpre ht ho hP h2 hS hi hc0 hO ha hh hw hs hj hu hl
  -- the softmax thread's loads before its store precede the MMA, in its CTA pair
  obtain ⟨-, hcta, -⟩ := (ht.pv_polls hi hc0 hO).2.2.2 _ _ _ hac
  have hlead : leadCta (ctaOf L h) = leadCta (ctaOf L i.1) :=
    (leadCta_idem _).symm.trans (by rw [← cell_cta L h a j, hcta])
  have hkl : kk < (X.tr h).length := TSt.lt hs
  obtain ⟨x, y, rfl⟩ := htt.soft_f16 hh hw hs (fun k0 hk0 pc a' vals' hld =>
    hsl hh hw hlead (.head (.inl (.single (.inl (po_of_source_not_access (e := (h, k0))
      (f := (h, kk)) rfl hk0 hkl (by rw [hld]; rfl))))) (hsrc hac).2.2.1.tcStep) pc a' vals' hld)
    value hvm
  have hb0 := hX.tcRead.2 _ _ _ _ _ _ _ ⟨_, _, _, _, hi, hac⟩ (hsrc hac) hwr hops
    (by simp [Value.bytes, FloatFmt.bytes]; omega)
  have hb1 := hX.tcRead.2 _ _ _ _ _ _ _ ⟨_, _, _, _, hi, hac1⟩ (hsrc hac1) hwr hops
    (by simp [Value.bytes, FloatFmt.bytes]; omega)
  have hl2 := take_two hb0 hb1
  rcases (by omega : p = 0 ∨ p = 2) with rfl | rfl
  · exact ⟨x, idealMmaElement_of_bytes (by
      rw [hl2]
      simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes, List.range_succ])⟩
  · exact ⟨y, idealMmaElement_of_bytes (by
      rw [hl2]
      simp [Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes, List.range_succ])⟩

/-- The context of the value induction. -/
structure ValueCtx (P : Params) (L : Launch) (mem0 : Mem0) (X : Execution) : Prop where
  pre : Pre P L mem0
  cons : Consistent L kernel asms mem0 X
  score : ScoreFacts L X
  oacc : OAccFacts L X
  tc : TcFacts L X
  thread : TcMmaThreadFacts L X
  p2 : P2Facts L X
  sFull : SFullHandoff L X
  pReady : PReadyHandoff L X
  p2Handoff : P2Handoff L X
  p2Gate : P2Gate L X
  oReady : OAcc.OReady L X
  live : MmaLive L X
  smem : SmemElements X
  floats : FloatFacts L X
  corrCover : Floats.CorrCover L X
  tmemLive : Floats.TmemLive L X
  /-- Synchronization is guarded, so the tcgen05 orders have no cycle. -/
  guard : SyncGuarded L kernel X
  softCover : Floats.SoftCover L X
  /-- A correction thread's statistics read returns a finite single-precision word, once the
  loads of the row's softmax thread before its store, which happens before the read, returned
  single-precision floats (`Floats.stats_floats`). -/
  stats : ∀ {h j pc : Nat} {a : Acc} {bs : List (Option Byte)}, h < L.threads →
    8 ≤ warpOf L h → warpOf L h < 12 → X.get (h, j) = some ⟨pc, .rd a bs⟩ →
    (∀ {g i : Nat}, g < L.threads → warpOf L g < 8 → ctaOf L g = ctaOf L h →
      i < (X.tr g).length → baseCausality L X (g, i) (h, j) → ∀ k < i, ∀ pc a' (vals' : List Value),
        X.get (g, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') →
    ∃ x, F32Read bs x

/-- The ideal arithmetic of a completed MMA succeeds at each of its cells, on an `.f32` old
value when it accumulates. -/
theorem eval_cell (H : ValueCtx P L mem0 X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {row col : Nat} {cell : Cell} {ops : AsyncCopy.MmaOperands}
    (hi : X.MmaIssue i d s acc mask) (hpos : writeCell s d mask row col = some cell)
    (hd : X.async.mmaDone i = true) (hops : X.async.mmaOperands i = some ops) {old : Option Value}
    (hold : acc = true → ∃ r, old = some (.float .f32 r))
    (hsl : ∀ {h0 k0 : Nat}, h0 < L.threads → warpOf L h0 < 8 →
      leadCta (ctaOf L h0) = leadCta (ctaOf L i.1) →
      Relation.TransGen (TcStep L X) (h0, k0) i →
      ∀ pc a' (vals' : List Value),
        X.get (h0, k0) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') :
    ∃ r, eval asms s.descriptor acc ops.a ops.b old row col = .ok (.float .f32 r) := by
  obtain ⟨hkd, hm, hn, -, hws, -⟩ := mma_desc' H.thread hi
  obtain ⟨hv, hla, hlb⟩ := H.cons.mma_observation_shape hi hops
  obtain ⟨hrow, hcol⟩ := resultCell_rowcol (writeCell_resultCell hpos)
  have hA : ∀ k, k < 16 →
      ∃ x, Assumption.idealMmaElement (.f16 .f16 .f32) .a ops.a row k = .ok x := by
    intro k hk
    cases haT : s.aTmem with
    | none => exact (H.smem hi hd hops hk).2 haT hrow
    | some _ =>
      exact pv_elements H.pre H.cons H.score H.oacc H.tc H.thread H.p2 H.pReady H.p2Handoff
        H.p2Gate H.sFull H.live hi (by simp [haT]) hops (by omega) hk hsl
  refine eval_ok rfl hkd (by rw [hkd]; simp) hv hws ?_ ?_ hrow hcol hA
    (fun k hk => (H.smem hi hd hops hk).1 hcol) hold
  · rw [hla]
    simp [Operand.bytes, Operand.rows, Operand.extent, hws]
  · rw [hlb]
    simp [Operand.bytes, Operand.rows, Operand.extent]

/-- **A correction load returns single-precision floats** once the MMAs writing its cells that
completed before it have values: its source is such an MMA (`Floats.corr_source`), whose result
is a single-precision float (`Floats.wrote_f32`), and the load returns it (Core `LoadReadOk`). -/
theorem corrLoad_f32 (H : ValueCtx P L mem0 X) {h i : Nat} (hh : h < L.threads)
    (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12)
    (hv : ∀ {a j : Nat} {x d s acc mask}, X.MmaIssue x d s acc mask →
      X.MmaCell x (tcDataCell32 L h a j) → DoneBefore L X x (h, i) → CompletedValues L asms X x)
    {pc a : Nat} {vals : List Value} (hld : X.get (h, i) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩) :
    F32s vals := by
  intro v hv'
  obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem hv'
  obtain ⟨src, value, hrs, hwr, hsrcm⟩ := Floats.corr_source H.pre H.cons H.score H.oacc
    H.pReady H.oReady H.corrCover hv H.tmemLive hh h8 h12 ⟨pc, hld⟩ hjj
  obtain ⟨word, hword, hcw⟩ :=
    H.cons.tcRead.1 _ a vals _ jj src _ value ⟨pc, hld⟩ (loadCell32 ⟨pc, hld⟩ hjj) hrs hwr
  obtain ⟨r, rfl⟩ := Floats.wrote_f32 H.score H.floats hwr hsrcm
  rw [List.getElem?_eq_getElem hjj, Option.some.injEq] at hword
  rw [hword]
  rcases hcw with ⟨-, rfl⟩ | ⟨hb, -⟩
  · exact ⟨r, rfl⟩
  · simp [Value.bytes, FloatFmt.bytes] at hb

/-- **A softmax load returns single-precision floats** once the MMAs writing its cells that
completed before it have values: its source is such an MMA (`Floats.soft_source`), whose result
is a single-precision float (`Floats.wrote_f32`), and the load returns it (Core `LoadReadOk`). -/
theorem softLoad_f32 (H : ValueCtx P L mem0 X) {h i : Nat} (hh : h < L.threads)
    (hw : warpOf L h < 8)
    (hv : ∀ {a j : Nat} {x d s acc mask}, X.MmaIssue x d s acc mask →
      X.MmaCell x (tcDataCell32 L h a j) → DoneBefore L X x (h, i) → CompletedValues L asms X x)
    {pc a : Nat} {vals : List Value} (hld : X.get (h, i) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩) :
    F32s vals := by
  intro v hv'
  obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem hv'
  obtain ⟨src, value, hrs, hwr, hsrcm⟩ := Floats.soft_source H.pre H.cons H.score H.oacc
    H.pReady H.p2Gate H.sFull H.softCover hv H.tmemLive hh hw ⟨pc, hld⟩ hjj
  obtain ⟨word, hword, hcw⟩ :=
    H.cons.tcRead.1 _ a vals _ jj src _ value ⟨pc, hld⟩ (loadCell32 ⟨pc, hld⟩ hjj) hrs hwr
  obtain ⟨r, rfl⟩ := Floats.wrote_f32 H.score H.floats hwr hsrcm
  rw [List.getElem?_eq_getElem hjj, Option.some.injEq] at hword
  rw [hword]
  rcases hcw with ⟨-, rfl⟩ | ⟨hb, -⟩
  · exact ⟨r, rfl⟩
  · simp [Value.bytes, FloatFmt.bytes] at hb

/-- **Every cell of a completed MMA has a single-precision value**, by induction along the
issuing thread. -/
theorem results (H : ValueCtx P L mem0 X) :
    ∀ k g d s acc mask row col cell, X.MmaIssue (g, k) d s acc mask →
      writeCell s d mask row col = some cell → X.async.mmaDone (g, k) = true →
      ∃ r, Result L asms X (g, k) cell (.float .f32 r) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro g d s acc mask row col cell hi hpos hd
  -- an MMA of the CTA pair before `(g, k)` in the tcgen05 orders is earlier on thread `g`, since
  -- those orders have no cycle
  have hearly : ∀ {x : EvId} {dx sx ax mx}, X.MmaIssue x dx sx ax mx →
      leadCta (ctaOf L x.1) = leadCta (ctaOf L g) → Relation.TransGen (TcStep L X) x (g, k) →
      x.1 = g ∧ x.2 < k := by
    intro x dx sx ax mx hx hl hpath
    have hxg : x.1 = g := H.score.tc_one ⟨_, _, _, _, hx⟩ (.inl ⟨_, _, _, _, hi⟩) hl
    refine ⟨hxg, ?_⟩
    by_contra hge
    obtain ⟨pcx, hxget⟩ := hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | heq
    · exact tcStep_acyclic H.cons H.guard _ (hpath.tail (.inl (.single (.inl
        (po_of_not_access (e := (g, k)) (f := x) hxg.symm hlt (len_of_get hxget)
          (by rw [hxget]; rfl))))))
    · have hx' : x = (g, k) := Prod.ext hxg heq.symm
      subst hx'
      exact tcStep_acyclic H.cons H.guard _ hpath
  -- so a softmax load of the CTA pair before `(g, k)` returns single-precision floats
  have hsoftld : ∀ {h0 k0 : Nat}, h0 < L.threads → warpOf L h0 < 8 →
      leadCta (ctaOf L h0) = leadCta (ctaOf L g) →
      Relation.TransGen (TcStep L X) (h0, k0) (g, k) → ∀ pc a' (vals' : List Value),
        X.get (h0, k0) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals' := by
    intro h0 k0 hh0 hw0 hl0 hp0 pc a' vals' hld
    refine softLoad_f32 H hh0 hw0 ?_ hld
    intro a0 j0 x dx sx ax mx hx hxc hdb hdx c0 ⟨d0, s0, a1, m0, r0, c0', hx0, hp0'⟩
    obtain ⟨hxg, hxk⟩ := hearly hx (by
      rw [Floats.mma_lead H.score ⟨_, _, _, _, hx⟩ hxc, cell_cta, leadCta_idem, hl0])
      (hdb.tcStep.trans hp0)
    obtain ⟨xg, xk⟩ := x
    simp only at hxg hxk
    subst hxg
    obtain ⟨r, hr⟩ := ih xk hxk xg d0 s0 a1 m0 r0 c0' c0 hx0 hp0' hdx
    exact ⟨_, hr⟩
  obtain ⟨ops, hops⟩ := operands_of_done H.cons hd
  cases acc
  · obtain ⟨r, hr⟩ := eval_cell H hi hpos hd hops (old := none) (fun h => by cases h) hsoftld
    exact ⟨r, .overwrite hi hpos hops hr⟩
  · have hc : X.MmaCell (g, k) cell := ⟨_, _, _, _, _, _, hi, hpos⟩
    obtain ⟨src, hsrc, ⟨hs1, hs2, hcs⟩ | ⟨hgl, h8, h12, a, vals, sh, j, hst, hj, hceq⟩⟩ :=
      accSource H.pre H.score H.oacc H.thread H.sFull H.pReady H.p2Gate H.oReady H.live hi hc
    · obtain ⟨g', k'⟩ := src
      simp only at hs1 hs2
      subst hs1
      have hds := src_done H.cons H.score H.tc H.thread hi hc hs2 hcs hd
      obtain ⟨d', s', a', m', row', col', hi', hpos'⟩ := hcs
      obtain ⟨r', hr'⟩ := ih k' hs2 g' d' s' a' m' row' col' cell hi' hpos' hds
      obtain ⟨r, hr⟩ := eval_cell H hi hpos hd hops (old := some (.float .f32 r'))
        (fun _ => ⟨r', rfl⟩) hsoftld
      exact ⟨r, .accumulate hi hpos hops hr' hsrc hr⟩
    · obtain ⟨g', k'⟩ := src
      simp only at hgl h8 h12 hst hceq
      obtain rfl := H.score.tc_shape (.inr hst)
      have hwb : WriteBefore L X (g', k') (g, k) := hsrc.2.2.1
      have hk'l : k' < (X.tr g').length := TSt.lt hst
      obtain ⟨pcs, hsget⟩ := hst
      -- a correction load before the store reads an MMA of thread `g` before `k`
      have hlds : ∀ k0 < k', ∀ pc a' (vals' : List Value),
          X.get (g', k0) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals' := by
        intro k0 hk0 pc a' vals' hld
        refine corrLoad_f32 H hgl h8 h12 ?_ hld
        intro a0 j0 x dx sx ax mx hx hxc hdb hdx c0 ⟨d0, s0, a1, m0, r0, c0', hx0, hp0⟩
        -- `x` is an MMA of thread `g`: both write cells of `g'`'s CTA
        have hxg : x.1 = g := by
          refine H.score.tc_one ⟨_, _, _, _, hx⟩ (.inl ⟨_, _, _, _, hi⟩) ?_
          rw [Floats.mma_lead H.score ⟨_, _, _, _, hx⟩ hxc,
            Floats.mma_lead H.score ⟨_, _, _, _, hi⟩ hc, hceq]
          rfl
        -- and it precedes `k`, since the tcgen05 orders have no cycle
        have hxk : x.2 < k := by
          by_contra hge
          have hpath : Relation.TransGen (TcStep L X) x (g, k) :=
            (hdb.tcStep.tail (.inl (.single (.inl (po_of_not_access (e := (g', k0))
              (f := (g', k')) rfl hk0 hk'l (by rw [hsget]; rfl)))))).trans hwb.tcStep
          obtain ⟨pcx, hxget⟩ := hx
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | heq
          · refine tcStep_acyclic H.cons H.guard _ (hpath.tail (.inl (.single (.inl
              (po_of_not_access (e := (g, k)) (f := x) hxg.symm hlt (len_of_get hxget)
                (by rw [hxget]; rfl))))))
          · have hx' : x = (g, k) := Prod.ext hxg heq.symm
            subst hx'
            exact tcStep_acyclic H.cons H.guard _ hpath
        obtain ⟨xg, xk⟩ := x
        simp only at hxg hxk
        subst hxg
        obtain ⟨r, hr⟩ := ih xk hxk xg d0 s0 a1 m0 r0 c0' c0 hx0 hp0 hdx
        exact ⟨_, hr⟩
      -- a statistics read before the store reads a softmax store of `g'`'s CTA whose earlier
      -- loads precede `(g, k)`
      have hrds : ∀ k0 < k', ∀ pc (ac : Acc) (bs' : List (Option Byte)),
          X.get (g', k0) = some ⟨pc, .rd ac bs'⟩ → ∃ x, F32Read bs' x := by
        intro k0 hk0 pc ac bs' he
        refine H.stats hgl h8 h12 he fun {gs is} hgs hws hcg hisl hb k1 hk1 pc' a' v' hld => ?_
        refine hsoftld hgs hws ?_ ?_ pc' a' v' hld
        · rw [hcg, Floats.mma_lead H.score ⟨_, _, _, _, hi⟩ hc, hceq, tcDataCell_s32x32b,
            cell_cta, leadCta_idem]
        · have p1 : Relation.TransGen (TcStep L X) (gs, k1) (gs, is) :=
            .single (.inl (.single (.inl (po_of_source_not_access (e := (gs, k1))
              (f := (gs, is)) rfl hk1 hisl (by rw [hld]; rfl)))))
          have p3 : TcStep L X (g', k0) (g', k') :=
            .inl (.single (.inl (po_of_not_access (e := (g', k0)) (f := (g', k')) rfl hk0 hk'l
              (by rw [hsget]; rfl))))
          exact ((p1.tail (.inl hb)).tail p3).trans hwb.tcStep
      have hst : X.TSt (g', k') a vals .s32x32b := ⟨pcs, hsget⟩
      obtain ⟨r', hr'⟩ := H.thread.corr_f32 hgl h8 h12 hst hlds hrds vals[j]
        (List.getElem_mem hj)
      obtain ⟨r, hr⟩ := eval_cell H hi hpos hd hops (old := some (.float .f32 r'))
        (fun _ => ⟨r', rfl⟩) hsoftld
      exact ⟨r, .accumulateStored hi hpos hops
        (old := .float .f32 r') ⟨a, vals, _, j, hst,
          by rw [← hr']; exact List.getElem?_eq_getElem hj, hceq⟩ hsrc hr⟩

/-- **MmaValues**: every completed MMA's cells have values. -/
theorem mmaValues (H : ValueCtx P L mem0 X) :
    ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat},
      X.MmaIssue i d s acc mask → CompletedValues L asms X i := by
  intro i _ _ _ _ _ hd cell ⟨d, s, acc, mask, row, col, hi, hpos⟩
  obtain ⟨r, h⟩ := results H i.2 i.1 d s acc mask row col cell hi hpos hd
  exact ⟨_, h⟩

/-- **Every correction store writes single-precision floats** (`TcMmaThreadFacts.corr_f32`): the
correction's earlier loads return single-precision floats (`corrLoad_f32` with `mmaValues`) and
its earlier statistics reads are finite. -/
theorem corrStore_f32 (H : ValueCtx P L mem0 X) {h i a : Nat} {vals : List Value}
    (hh : h < L.threads) (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12)
    (hst : X.TSt (h, i) a vals .s32x32b) : F32s vals :=
  H.thread.corr_f32 hh h8 h12 hst
    (fun _ _ _ _ _ hld => corrLoad_f32 H hh h8 h12 (fun hx _ _ => mmaValues H hx) hld)
    (fun _ _ _ _ _ he => H.stats hh h8 h12 he fun hg hw _ _ _ _ _ _ _ _ hld =>
      softLoad_f32 H hg hw (fun hx _ _ => mmaValues H hx) hld)

/-- **Every softmax load returns single-precision floats** (`softLoad_f32` with `mmaValues`). -/
theorem softLoads_f32 (H : ValueCtx P L mem0 X) {h k pc a : Nat} {vals : List Value}
    (hh : h < L.threads) (hw : warpOf L h < 8)
    (hld : X.get (h, k) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩) : F32s vals :=
  softLoad_f32 H hh hw (fun hx _ _ => mmaValues H hx) hld

/-- **AccSources**: every completed accumulating MMA's old values have sources with values. -/
theorem accSources (H : ValueCtx P L mem0 X) : Safety.AccSources L X := by
  intro i _ _ _ _ _ hd cell ⟨d, s, mask, row, col, hi, hrc⟩
  have hc := H.tc.mma_reads hi hrc
  obtain ⟨src, hsrc, ⟨hs1, hs2, hcs⟩ | ⟨-, -, -, a, vals, sh, j, hst, hj, hceq⟩⟩ :=
    accSource H.pre H.score H.oacc H.thread H.sFull H.pReady H.p2Gate H.oReady H.live hi hc
  · obtain ⟨g', k'⟩ := src
    simp only at hs1 hs2
    subst hs1
    have hds := src_done H.cons H.score H.tc H.thread hi hc hs2 hcs hd
    obtain ⟨d', s', a', m', row', col', hi', hpos'⟩ := hcs
    obtain ⟨r', hr'⟩ := results H k' i.1 d' s' a' m' row' col' cell hi' hpos' hds
    exact ⟨_, _, hsrc, .inl hr'⟩
  · exact ⟨_, vals[j], hsrc, .inr (.inl ⟨a, vals, sh, j, hst, List.getElem?_eq_getElem hj, hceq⟩)⟩

end TcMmaSources

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The value links between the roles

The output values (`OutputValues`) follow from the threads' computations (`ValueFacts`) and three
links that say which value a read returns, each the value chain of one handoff:

* **`ScoreLoads`** (the scores): a softmax load of tile `u` returns, at each column `k`, the
  single-precision score `S = Q Kᵀ` of its row with key `visitKey (u % n) k` of its item
  `u / n`. Its chain: the load reads the last QK MMA of tile `u` writing the cell
  (`Score.s_readSource`, `Floats.soft_source`), whose result is the ideal MMA's sum over its
  K steps (`TcMma.Result`, assumption `fa4-fwd-ideal-arith`) of the products of its operand
  elements, the Q half of the item (`QRingSlotSources.read_source`) and the K block of the
  visit (`KvRing`), copied from the inputs `Q` and `K` (`RingCopies.copy`).
* **`StatsReads`** (the statistics word): a correction load after its `bar.sync` number `G`
  returns the bytes the row's softmax thread stored before its arrival number `G`. Its chain is
  the one of `Floats.stats_floats` (`Stats.stats_baseCausality`, the last write of each byte).
* **`PvChain`** (the accumulator): for probabilities `pv u k` the row's softmax thread stores
  in tile `u`, the last PV MMA of tile `u` leaves at column `d` of the correction thread's row
  a value `R u d`: the first tile of an item overwrites with `Σ_k pv u k · V(key, d)`, and a
  loop tile adds that sum to the correction's rescale store of credit `u` at the cell when
  there is one (`OAcc.o_rescale_result`) and to `R (u - 1) d` otherwise
  (`OAcc.o_skip_result`); a correction load of credit `q` returns `R (q - 1) d`
  (`OAcc.o_readSource`, `Floats.corr_source`). Its chain: the MMAs' accumulator sources
  (`TcMmaSources.accSource`), A operands (`TcMmaSources.pvAStore`, Core `AReadOk`) and B
  operands (the V block of the visit, `KvRing`), and the ideal MMA's sum over the eight K steps
  of the tile. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The score of column `k` of tile `u` of softmax thread `h`: query row `tileRow + ρ` of its
stage and key `visitKey (u % n) k` of its item `u / n`. -/
@[expose] def tileScore (P : Params) (L : Launch) (h u k : Nat) : ℝ :=
  score P (tileBatch L h (u / kvBlocks P)) (tileHead L h (u / kvBlocks P))
    (tileRow L h (u / kvBlocks P) (warpOf L h / 4) + rowOf L h)
    (visitKey P (u % kvBlocks P) k)

/-- **The scores**: every softmax load returns the scores of its tile. -/
@[expose] def ScoreLoads (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {h : Nat}, h < L.threads → warpOf L h < 8 → SoftLoads L X h (tileScore P L h)

/-- **The statistics word**: a correction load after its `bar.sync` number `G` returns the bytes
of the row's softmax store of generation `G`. -/
@[expose] def StatsReads (L : Launch) (X : Execution) : Prop :=
  ∀ {g st G r : Nat} {bs : List (Option Byte)}, g < L.threads → 8 ≤ warpOf L g →
    warpOf L g < 12 → st < 2 → StatRead L X g st G r bs →
      ∃ h i pc a, ∃ ws : List Byte, SoftPartner L g st h ∧ X.get (h, i) = some ⟨pc, .wr a ws⟩ ∧
        SoftStore L X h i a true ∧ barOrd X h i (warpOf L h + 3) = G ∧ bs = ws.map some

/-- The value `Σ_k pv u k · V(key, d)` the PV MMAs of tile `u` of correction thread `g`'s item
add at column `d`. -/
@[expose] def pvSum (P : Params) (L : Launch) (g : Nat) (pv : Nat → Nat → ℝ) (u d : Nat) : ℝ :=
  ∑ k ∈ Finset.range 128, pv u k *
    P.v (tileBatch L g (u / kvBlocks P)) (tileHead L g (u / kvBlocks P))
      (visitKey P (u % kvBlocks P) k) d

/-- **The accumulator**: the values `R u d` the PV MMAs of each tile leave at column `d` of
correction thread `g`'s row of stage `st`, for the probabilities its row's softmax thread
stores. -/
@[expose] def PvChain (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g st h : Nat} {pv : Nat → Nat → ℝ}, g < L.threads → 8 ≤ warpOf L g → warpOf L g < 12 →
    st < 2 → SoftPartner L g st h → SoftPStores L X h pv →
      ∃ R : Nat → Nat → ℝ,
        (∀ u d, u % kvBlocks P = 0 → d < 128 → R u d = pvSum P L g pv u d) ∧
        (∀ u d y, u % kvBlocks P ≠ 0 → d < 128 → CorrStored L X g st u d y →
          R u d = y + pvSum P L g pv u d) ∧
        (∀ u d, u % kvBlocks P ≠ 0 → d < 128 → (¬ ∃ y, CorrStored L X g st u d y) →
          R u d = R (u - 1) d + pvSum P L g pv u d) ∧
        ∀ {i a p q : Nat} {vals : List Value}, X.TLd (g, i) a vals .s32x32b → pArr L X g st i = q →
          p < vals.length → InO st (tcDataCell32 L g a p) →
            vals[p]? = some (.float .f32
              (R (q - 1) ((tcDataCell32 L g a p).column - (256 + 128 * st))))

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The operand values of the MMAs

The value chains of the scores (`ValuesScore`) and of the accumulator (`ValuesPv`) evaluate each
completed MMA by the kernel's assumption `fa4-fwd-ideal-arith` on its operand elements. They need
three premises beside the context of the MMA values (`TcMmaSources.ValueCtx`) and the thread
facts of the K steps (`MmaStepFacts`):

* **SmemInputs** (the shared operands): element `(row, kk)` of A of QK step `j` of stage `st` and
  score tile `u` (its thread's commits to the stage's S-full object, `sCommits`) is the FP16 value
  `Q` of query row `tileRow + row` of item `u / n` at head-dimension index `16 j + kk`; element
  `(col, kk)` of its B is `K` of key `visitKey (u % n) col` at `16 j + kk`; element `(col, kk)` of
  B of PV step `j` of tile `u` (`pPolls = u + 1`) is `V` of key `visitKey (u % n) (16 j + kk)` at
  head-dimension index `col`. It strengthens `TcMmaSources.SmemElements` (the elements are FP16
  values). `SmemElements.qk_a_element`, `qk_b_element` and `pv_b_element` give each element as
  the input element at the coordinates of the ring copy of the MMA's read use
  (`Rings.readUse`) and of its descriptor step; what remains for this premise is that the
  descriptor step is the K step (`qkStep`, `pvStep`), that the read use is the use of the
  tile's Q stage or KV visit, and that the copy's coordinates are the tile's.
* **SoftCoverLast**, **CorrCoverLast** (strengthening `Floats.SoftCover`, `Floats.CorrCover`): the
  MMAs of the tile a Tensor Memory load reads include step 7 of the tile's block, writing the
  loaded cell.
* **TmemLive** (`Floats.TmemLive`): the accesses are allocated and complete before the releases.

The lemmas here are the parts both chains share: counting K steps (`count_succ`, `count_zero`,
`count_lt`), the MMAs of one region writing the same cells (`region_cell`), the cells of an MMA
(`mma_geom`, `col0_qk`, `col0_pv`, `mma_ctas`, `cell_row`), the ideal evaluation of a completed
MMA (`eval_mma`) and the tile coordinates shared by the threads of a pair (`pair_tile`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace ValuesOps

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **SmemInputs**: the shared operand elements of every completed MMA are the FP16 inputs of its
tile and K step. -/
structure SmemInputs (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- Element `(row, kk)` of A of a QK MMA of stage `st` is `Q` of its tile's row `row`. -/
  qkA : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {cell : Cell} {st row kk : Nat}, st < 2 →
    X.MmaIssue i d s acc mask →
    X.async.mmaDone i = true → X.async.mmaOperands i = some ops → X.MmaCell i cell →
    InS st cell → row < 256 → kk < 16 →
      Assumption.idealMmaElement (.f16 .f16 .f32) .a ops.a row kk = .ok
        (P.q (tileBatch L i.1 (sCommits L X i.1 st i.2 / kvBlocks P))
          (tileHead L i.1 (sCommits L X i.1 st i.2 / kvBlocks P))
          (tileRow L i.1 (sCommits L X i.1 st i.2 / kvBlocks P) st + row)
          (16 * qkStep L X i.1 st i.2 + kk))
  /-- Element `(col, kk)` of B of a QK MMA of stage `st` is `K` of its visit's key `col`. -/
  qkB : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {cell : Cell} {st col kk : Nat}, st < 2 →
    X.MmaIssue i d s acc mask →
    X.async.mmaDone i = true → X.async.mmaOperands i = some ops → X.MmaCell i cell →
    InS st cell → col < 128 → kk < 16 →
      Assumption.idealMmaElement (.f16 .f16 .f32) .b ops.b col kk = .ok
        (P.k (tileBatch L i.1 (sCommits L X i.1 st i.2 / kvBlocks P))
          (tileHead L i.1 (sCommits L X i.1 st i.2 / kvBlocks P))
          (visitKey P (sCommits L X i.1 st i.2 % kvBlocks P) col)
          (16 * qkStep L X i.1 st i.2 + kk))
  /-- Element `(col, kk)` of B of a PV MMA of stage `st` is `V` of its visit's key `16 j + kk`
  at head-dimension index `col`. -/
  pvB : ∀ {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {ops : AsyncCopy.MmaOperands} {cell : Cell} {st col kk : Nat}, st < 2 →
    X.MmaIssue i d s acc mask →
    X.async.mmaDone i = true → X.async.mmaOperands i = some ops → X.MmaCell i cell →
    InO st cell → col < 128 → kk < 16 →
      Assumption.idealMmaElement (.f16 .f16 .f32) .b ops.b col kk = .ok
        (P.v (tileBatch L i.1 ((pPolls L X i.1 st i.2 - 1) / kvBlocks P))
          (tileHead L i.1 ((pPolls L X i.1 st i.2 - 1) / kvBlocks P))
          (visitKey P ((pPolls L X i.1 st i.2 - 1) % kvBlocks P)
            (16 * pvStep L X i.1 st i.2 + kk)) col)

/-- **SoftCoverLast**: step 7 of the QK block of the score tile a softmax load reads writes each
cell it loads. -/
@[expose] def SoftCoverLast (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a j : Nat} {vals : List Value}, h < L.threads → warpOf L h < 8 →
    X.TLd (h, i) a vals .s32x32b → j < vals.length →
    ∃ x, IsMma X x ∧ X.MmaCell x (tcDataCell32 L h a j) ∧
      sCommits L X x.1 (warpOf L h / 4) x.2 + 1 = sPolls L X h (warpOf L h / 4) i ∧
      qkStep L X x.1 (warpOf L h / 4) x.2 = 7

/-- **CorrCoverLast**: step 7 of the PV block of the tile before a correction load's credit
writes each cell it loads. -/
@[expose] def CorrCoverLast (L : Launch) (X : Execution) : Prop :=
  ∀ {h i a j st : Nat} {vals : List Value}, h < L.threads → 8 ≤ warpOf L h →
    warpOf L h < 12 → X.TLd (h, i) a vals .s32x32b → j < vals.length →
    InO st (tcDataCell32 L h a j) →
    ∃ x, IsMma X x ∧ X.MmaCell x (tcDataCell32 L h a j) ∧
      pPolls L X x.1 st x.2 = pArr L X h st i ∧ pvStep L X x.1 st x.2 = 7

/-- The context of the value chains. -/
structure Ctx (P : Params) (L : Launch) (mem0 : Mem0) (X : Execution) : Prop where
  base : TcMmaSources.ValueCtx P L mem0 X
  steps : MmaStepFacts P L X
  inputs : SmemInputs P L X
  softCover : SoftCoverLast L X
  corrCover : CorrCoverLast L X

/-! ## Counting K steps -/

section Count
open Classical

/-- The next counted index after `K` has one more counted index before it. -/
theorem count_succ {A : Nat → Prop} {f : Nat → Nat} {K k : Nat} (hK : K < k) (hA : A K)
    (hf : f K = f k) (hno : ∀ k', K < k' → k' < k → ¬ A k') :
    ((Finset.range k).filter fun k' => A k' ∧ f k' = f k).card =
      ((Finset.range K).filter fun k' => A k' ∧ f k' = f K).card + 1 := by
  have he : ((Finset.range k).filter fun k' => A k' ∧ f k' = f k) =
      insert K ((Finset.range K).filter fun k' => A k' ∧ f k' = f K) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hAx, hfx⟩
      rcases Nat.lt_trichotomy x K with h | h | h
      · exact .inr ⟨h, hAx, hfx.trans hf.symm⟩
      · exact .inl h
      · exact absurd hAx (hno x h hx)
    · rintro (rfl | ⟨hx, hAx, hfx⟩)
      · exact ⟨hK, hA, hf⟩
      · exact ⟨by omega, hAx, hfx.trans hf⟩
  rw [he, Finset.card_insert_of_notMem (by simp)]

/-- No counted index before `k` has `k`'s value: the count is zero. -/
theorem count_zero {A : Nat → Prop} {f : Nat → Nat} {k : Nat}
    (h : ∀ k', k' < k → A k' → f k' ≠ f k) :
    ((Finset.range k).filter fun k' => A k' ∧ f k' = f k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx ⟨hA, hf⟩
  exact h x (Finset.mem_range.mp hx) hA hf

/-- A later counted index with the same value has a greater count. -/
theorem count_lt {A : Nat → Prop} {f : Nat → Nat} {x y : Nat} (hxy : x < y) (hA : A x)
    (hf : f x = f y) :
    ((Finset.range x).filter fun k' => A k' ∧ f k' = f x).card <
      ((Finset.range y).filter fun k' => A k' ∧ f k' = f y).card := by
  have hsub : insert x ((Finset.range x).filter fun k' => A k' ∧ f k' = f x) ⊆
      ((Finset.range y).filter fun k' => A k' ∧ f k' = f y) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hz ⊢
    rcases hz with rfl | ⟨hz, hAz, hfz⟩
    · exact ⟨hxy, hA, hf⟩
    · exact ⟨by omega, hAz, hfz.trans hf⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp)] at this
  omega

/-- A later QK MMA of the same tile has a greater step. -/
theorem qkStep_lt {g st x y : Nat} (hxy : x < y) (hA : QkAt X g st x)
    (hf : sCommits L X g st x = sCommits L X g st y) : qkStep L X g st x < qkStep L X g st y := by
  unfold qkStep
  exact count_lt hxy hA hf

/-- A later PV MMA of the same tile has a greater step. -/
theorem pvStep_lt {g st x y : Nat} (hxy : x < y) (hA : PvAt X g st x)
    (hf : pPolls L X g st x = pPolls L X g st y) : pvStep L X g st x < pvStep L X g st y := by
  unfold pvStep
  exact count_lt hxy hA hf

end Count

/-! ## The cells of an MMA -/

/-- An MMA does not negate its operands. -/
theorem mma_neg (htt : TcMmaThreadFacts L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} (hi : X.MmaIssue i d s acc mask) :
    s.descriptor.negateA = false ∧ s.descriptor.negateB = false := by
  cases ha : s.aTmem with
  | none =>
    have hd := Option.some.inj ((htt.mma_desc hi).2.1 ha)
    rw [← hd]
    exact ⟨rfl, rfl⟩
  | some _ =>
    have hd := Option.some.inj ((htt.mma_desc hi).2.2 (by simp [ha]))
    rw [← hd]
    exact ⟨rfl, rfl⟩

/-- The two CTAs of an MMA are its issuer's (a leader CTA) and the next. -/
theorem mma_ctas (hpre : Pre P L mem0) (ht : ScoreFacts L X) (htc : TcFacts L X)
    (htt : TcMmaThreadFacts L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} (hi : X.MmaIssue i d s acc mask) :
    s.lowCta = ctaOf L i.1 ∧ s.highCta = ctaOf L i.1 + 1 ∧ ctaOf L i.1 % 2 = 0 := by
  obtain ⟨-, -, -, hml, -⟩ := htc.mma_shape hi
  obtain ⟨-, -, hl, -⟩ := ht.mma_cells hi
  obtain ⟨-, -, -, hg, -⟩ := TcMmaSources.mma_desc' htt hi
  have hc := hpre.cluster
  have he : ctaOf L i.1 % 2 = 0 := by
    unfold leadCta at hl
    omega
  have h1d := hpre.oneDimLaunch.1
  obtain ⟨ctas, hctas, hhd, hlast⟩ := hml
  rw [hg, Launch.ctaGroup_two] at hctas
  have hct : i.1 / L.block = ctaOf L i.1 := rfl
  simp only [Launch.peerCta, Launch.oneDim_clusterOfCta h1d, Launch.oneDim_rankOfCta h1d,
    Launch.oneDim_clusterStart h1d, Launch.oneDim_clusterSizeOf h1d, hc, hct] at hctas
  split_ifs at hctas <;> simp only [Option.bind_none, Option.bind_some, reduceCtorEq,
    Option.some.injEq] at hctas
  subst hctas
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.some.injEq] at hhd hlast
  refine ⟨?_, ?_, he⟩ <;> omega

/-- **The cells of an MMA**: output `(row, col)` is lane `row % 128` of the issuer's CTA
(`row < 128`) or the next, at column `d % 2^16 + col`; the MMA writes every column of the row. -/
theorem mma_geom (htt : TcMmaThreadFacts L X) (htc : TcFacts L X) {i : EvId} {d : Nat}
    {s : OperandSpec} {acc : Bool} {mask : List Nat} {row col : Nat} {cell : Cell}
    (hi : X.MmaIssue i d s acc mask) (hpos : writeCell s d mask row col = some cell) :
    row < 256 ∧ col < 128 ∧ cell = ⟨TcMma.rowCta s row, row % 128, d % 2 ^ 16 + col⟩ ∧
      ∀ col', col' < 128 → X.MmaCell i ⟨TcMma.rowCta s row, row % 128, d % 2 ^ 16 + col'⟩ := by
  obtain ⟨hkd, hm, hn, hg, -, -⟩ := TcMmaSources.mma_desc' htt hi
  have hmask := (htt.mma_desc hi).1
  subst hmask
  rw [writeCell_zero hm hg] at hpos
  obtain ⟨hrow, hcol, hc, hall⟩ := resultCell_pair hm hg hpos
  rw [hn] at hcol hall
  refine ⟨hrow, hcol, hc, fun col' hcol' => ?_⟩
  exact htc.mma_reads hi (hall col' hcol')

/-- A QK MMA of stage `st` writes from column `128 st`. -/
theorem col0_qk (ht : ScoreFacts L X) (htt : TcMmaThreadFacts L X) (htc : TcFacts L X)
    {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {row col st : Nat}
    {cell : Cell} (hi : X.MmaIssue i d s acc mask) (hpos : writeCell s d mask row col = some cell)
    (hS : InS st cell) (hst : st < 2) : d % 2 ^ 16 = 128 * st := by
  obtain ⟨-, -, -, hall⟩ := mma_geom htt htc hi hpos
  have hc : X.MmaCell i cell := ⟨_, _, _, _, _, _, hi, hpos⟩
  obtain ⟨-, -, -, st', hst', h | h⟩ := ht.mma_cells hi
  · have h0 := (h _ (hall 0 (by omega))).1
    have h1 := (h _ (hall 127 (by omega))).1
    have h2 := (h _ hc).1
    unfold InS at h0 h1 h2 hS
    dsimp only at h0 h1
    omega
  · have h2 := (h _ hc).1
    unfold InO at h2
    unfold InS at hS
    omega

/-- A PV MMA of stage `st` writes from column `256 + 128 st`. -/
theorem col0_pv (ht : ScoreFacts L X) (htt : TcMmaThreadFacts L X) (htc : TcFacts L X)
    {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} {row col st : Nat}
    {cell : Cell} (hi : X.MmaIssue i d s acc mask) (hpos : writeCell s d mask row col = some cell)
    (hO : InO st cell) : d % 2 ^ 16 = 256 + 128 * st ∧ st < 2 := by
  obtain ⟨-, -, -, hall⟩ := mma_geom htt htc hi hpos
  have hc : X.MmaCell i cell := ⟨_, _, _, _, _, _, hi, hpos⟩
  obtain ⟨-, -, -, st', hst', h | h⟩ := ht.mma_cells hi
  · have h2 := (h _ hc).1
    unfold InS at h2
    unfold InO at hO
    omega
  · have h0 := (h _ (hall 0 (by omega))).1
    have h1 := (h _ (hall 127 (by omega))).1
    have h2 := (h _ hc).1
    unfold InO at h0 h1 h2 hO
    dsimp only at h0 h1
    constructor <;> omega

/-- The thread whose register cell is output row `row` of an MMA: lane `row % 128` of CTA rank
`row / 128` of the issuer's pair. -/
theorem cell_row (hpre : Pre P L mem0) {c0 h a p row : Nat} {s : OperandSpec} {col : Nat}
    (hlow : s.lowCta = c0) (hhigh : s.highCta = c0 + 1) (he : c0 % 2 = 0) (hrow : row < 256)
    (hc : tcDataCell32 L h a p = ⟨TcMma.rowCta s row, row % 128, col⟩) :
    row = 128 * rankOf L h + rowOf L h ∧ leadCta (ctaOf L h) = c0 := by
  have hb := hpre.block
  have hcl := hpre.cluster
  simp only [tcDataCell32, laneBase, laneOf, TcMma.rowCta, hlow, hhigh, Cell.mk.injEq] at hc
  obtain ⟨h1, h2, -⟩ := hc
  unfold rankOf rowOf
  rw [Launch.oneDim_rankOfCta hpre.oneDimLaunch.1]
  unfold leadCta ctaOf
  rw [hb, hcl] at *
  split_ifs at h1 with hr <;> constructor <;> omega

/-- The threads of a pair share the tile coordinates of an item; the leader's rank is 0. -/
theorem pair_tile (hpre : Pre P L mem0) {g h : Nat} (hl : leadCta (ctaOf L h) = ctaOf L g)
    (j st : Nat) :
    tileBatch L g j = tileBatch L h j ∧ tileHead L g j = tileHead L h j ∧
      tileRow L g j st + 128 * rankOf L h = tileRow L h j st := by
  have hcl := hpre.cluster
  have hcg : clusterOf L g = clusterOf L h := by
    unfold clusterOf
    rw [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1,
      Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, ← hl, hcl]
    unfold leadCta
    omega
  have hrg : rankOf L g = 0 := by
    unfold rankOf
    rw [Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, ← hl, hcl]
    unfold leadCta
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [tileBatch, workOf, hcg]
  · simp only [tileHead, workOf, hcg]
  · simp only [tileRow, tileBlock, workOf, hcg, hrg]
    ring

/-- The MMAs of one region write the same cells. -/
theorem region_cell (ht : ScoreFacts L X) (htc : TcFacts L X) (htt : TcMmaThreadFacts L X)
    {x y : EvId} {d d' : Nat} {s s' : OperandSpec} {acc acc' : Bool} {mask mask' : List Nat}
    {c c' : Cell} {st : Nat} (hst : st < 2) (hx : X.MmaIssue x d s acc mask)
    (hy : X.MmaIssue y d' s' acc' mask') (hcx : X.MmaCell x c) (hcy : X.MmaCell y c')
    (hthr : x.1 = y.1) (hr : (InS st c ∧ InS st c') ∨ (InO st c ∧ InO st c')) :
    ∀ row col, writeCell s d mask row col = writeCell s' d' mask' row col := by
  have hlead : ∀ {z : EvId} {dz : Nat} {sz : OperandSpec} {az : Bool} {mz : List Nat}
      {cz : Cell}, X.MmaIssue z dz sz az mz → X.MmaCell z cz → leadCta cz.cta = ctaOf L z.1 := by
    intro z dz sz az mz cz hz hcz
    obtain ⟨-, -, -, sz, -, h | h⟩ := ht.mma_cells hz
    · exact (h cz hcz).2
    · exact (h cz hcz).2
  have hacc := ht.mma_acc hx hy hcx hcy (by rw [hlead hx hcx, hlead hy hcy, hthr]) hr
  have hdesc : s.descriptor = s'.descriptor := by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hdx := (htt.mma_desc hx).2.1 (htc.qk_smem hst hx hcx h1)
      have hdy := (htt.mma_desc hy).2.1 (htc.qk_smem hst hy hcy h2)
      exact Option.some.inj (hdx.symm.trans hdy)
    · have hdx := (htt.mma_desc hx).2.2 (ht.pv_polls hx hcx h1).2.2.1
      have hdy := (htt.mma_desc hy).2.2 (ht.pv_polls hy hcy h2).2.2.1
      exact Option.some.inj (hdx.symm.trans hdy)
  intro row col
  rw [writeCell_congr hdesc hacc.2.2.2.1 hacc.2.2.2.2, hacc.1, (htt.mma_desc hx).1,
    (htt.mma_desc hy).1]

/-! ## The ideal evaluation -/

/-- **A completed MMA's ideal value** at `(row, col)`: the sum of the products of its operand
elements plus its old value. -/
theorem eval_mma (H : TcMmaSources.ValueCtx P L mem0 X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {ops : AsyncCopy.MmaOperands} {row col : Nat} {cell : Cell}
    (hi : X.MmaIssue i d s acc mask) (hops : X.async.mmaOperands i = some ops)
    (hpos : writeCell s d mask row col = some cell) {x y : Nat → ℝ}
    (ha : ∀ k, k < 16 → Assumption.idealMmaElement (.f16 .f16 .f32) .a ops.a row k = .ok (x k))
    (hb : ∀ k, k < 16 → Assumption.idealMmaElement (.f16 .f16 .f32) .b ops.b col k = .ok (y k))
    {old : Option Value} {prev : ℝ}
    (hprev : Assumption.idealMmaAccumulator .f32 acc old = .ok prev) :
    eval asms s.descriptor acc ops.a ops.b old row col =
      .ok (.float .f32 (∑ k ∈ Finset.range 16, x k * y k + prev)) := by
  obtain ⟨hkd, hm, hn, -, hws, -⟩ := TcMmaSources.mma_desc' H.thread hi
  obtain ⟨hna, hnb⟩ := mma_neg H.thread hi
  obtain ⟨hv, hla, hlb⟩ := H.cons.mma_observation_shape hi hops
  obtain ⟨hrow, hcol⟩ := resultCell_rowcol (writeCell_resultCell hpos)
  refine eval_sum rfl hkd (by rw [hkd]; simp) hv hws hna hnb ?_ ?_ hrow hcol ha hb hprev
  · rw [hla]
    simp [Operand.bytes, Operand.rows, Operand.extent, hws]
  · rw [hlb]
    simp [Operand.bytes, Operand.rows, Operand.extent]

end ValuesOps

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The MMAs of a tile cover the cells its loads read

`softCoverLast` proves `ValuesOps.SoftCoverLast` and `corrCoverLast` proves
`ValuesOps.CorrCoverLast`: each cell a softmax load of score tile `u` reads is written by step 7 of
the QK block of tile `u`, and each cell a correction load of credit `q` reads by step 7 of the PV
block of tile `q - 1`. They imply `Floats.SoftCover` and `Floats.CorrCover` (`softCover`,
`corrCover`).

* **The footprint** (`mma_region`): an MMA of the kernel is M = 256, N = 128, `cta_group::2`
  with zero lane masks (`TcMmaThreadFacts.mma_desc`), its CTAs are its issuer's and the next
  (`ValuesOps.mma_ctas`), so it writes every lane of both CTAs of its pair over the 128 columns
  from its accumulator column (`resultCell_pair_all`, `writeCell_zero`); that column is the
  first of the region it writes (`ValuesOps.col0_qk`, `col0_pv`). A load's cell is lane
  `32 (warp % 4) + laneid` of its thread's CTA (`tcDataCell32`), in its stage's scores or
  accumulator (`ScoreFacts.soft_ld`, `OAccFacts.corr_ld`).
* **The issue**: a softmax load of tile `u` follows its poll of tile `u`, which observes the
  commit of tile `u` to the S-full object (`SFullHandoff`); the QK block of tile `u`, through
  step 7, precedes it (`CoverFacts.qk_sfull`). A correction load of credit `q` follows a
  softmax event with more than `q` S-full polls (`OAcc.sync_route`), whose poll of tile `q`
  observes the commit of tile `q`, preceded by the PV block of tile `q - 1`
  (`CoverFacts.pv_sfull`); or it follows its poll of the O-full object of item `I` with
  `q ≤ n (I + 1)`, which observes the commit of item `I`, preceded by the PV block of every tile
  before `n (I + 1)` (`OFullHandoff`, `CoverFacts.pv_ofull`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Cover

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- **An M = 256 `cta_group::2` MMA has a result cell at every row and column of its shape**
once it has one. -/
theorem resultCell_pair_all {s : OperandSpec} {base row col row' col' : Nat} {c : Cell}
    (hm : s.descriptor.m = 256) (hg : s.descriptor.group = .two)
    (h : resultCell s base row col = some c) (hr : row' < 256) (hc : col' < s.descriptor.n) :
    resultCell s base row' col' = some ⟨rowCta s row', row' % 128, base % 2 ^ 16 + col'⟩ := by
  have hsz : s.descriptor.group.size = 2 := by rw [hg]; rfl
  unfold resultCell at h ⊢
  dsimp only at h ⊢
  rw [hsz, hm] at h ⊢
  split at h
  · rename_i hcnd
    simp only [hcnd.1, hcnd.2.1, hr, hc, hcnd.2.2.2.2, and_self, ↓reduceIte,
      show (128 * 2 = 256) from rfl, show 256 / 2 = 128 from rfl, rowCta]
  · cases h

/-- **An MMA writes its whole region**: an MMA of the kernel writes every lane of both CTAs of
its pair over the 128 columns from its accumulator column. -/
theorem mma_region (hpre : Pre P L mem0) (ht : ScoreFacts L X) (htc : TcFacts L X)
    (htt : TcMmaThreadFacts L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {row col : Nat} {cell0 : Cell} (hi : X.MmaIssue i d s acc mask)
    (hpos : writeCell s d mask row col = some cell0) {cell : Cell} (hl : cell.lane < 128)
    (hcta : leadCta cell.cta = ctaOf L i.1) (h0 : d % 2 ^ 16 ≤ cell.column)
    (h1 : cell.column < d % 2 ^ 16 + 128) : X.MmaCell i cell := by
  obtain ⟨-, hm, hn, hg, -, -⟩ := TcMmaSources.mma_desc' htt hi
  have hmask := (htt.mma_desc hi).1
  subst hmask
  rw [writeCell_zero hm hg] at hpos
  obtain ⟨hlow, hhigh, -⟩ := ValuesOps.mma_ctas hpre ht htc htt hi
  unfold leadCta at hcta
  have hr : (cell.cta - ctaOf L i.1) * 128 + cell.lane < 256 := by omega
  have hres := resultCell_pair_all hm hg hpos hr
    (show cell.column - d % 2 ^ 16 < s.descriptor.n by omega)
  refine htc.mma_reads hi (hres.trans ?_)
  obtain ⟨cta, lane, column⟩ := cell
  simp only at hl hcta h0 h1 hr
  simp only [Option.some.injEq, Cell.mk.injEq, rowCta, hlow, hhigh]
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The lane of a load's cell is below 128. -/
theorem cell_lane (L : Launch) (h a j : Nat) : (tcDataCell32 L h a j).lane < 128 := by
  simp only [tcDataCell32, laneBase, laneOf]
  generalize h % L.block = r
  omega

/-- The leader of a load's cell's CTA is that of its thread's. -/
theorem cell_lead (L : Launch) (h a j : Nat) :
    leadCta (tcDataCell32 L h a j).cta = leadCta (ctaOf L h) := rfl

/-- **SoftCoverLast**: step 7 of the QK block of the score tile a softmax load reads writes each
cell it loads. -/
theorem softCoverLast (hpre : Pre P L mem0) (ht : ScoreFacts L X) (htc : TcFacts L X)
    (htt : TcMmaThreadFacts L X) (hcv : CoverFacts L X) (hS : Score.SFullHandoff L X) :
    ValuesOps.SoftCoverLast L X := by
  intro h i a j vals hh hw hld hj
  have hst : warpOf L h / 4 < 2 := by omega
  obtain ⟨hcells, -, hcnt⟩ := ht.soft_ld hh hw hld
  obtain ⟨jp, pc, p, acq, sc, -, hget, hq⟩ := MbarRing.UnitHandoff.exists_poll (X := X) (h := h)
    (f := i) (m := sFullBar L (ctaOf L h) (warpOf L h / 4)) (c := pArr L X h (warpOf L h / 4) i)
    (by unfold sPolls at hcnt; omega)
  obtain ⟨x, s, rank, ws, hcom, hcx, hmbar, hxc, -⟩ := hS hh hw hget
  obtain ⟨k, -, ⟨hk, cell0, hc0, hS0⟩, hkc, h7⟩ := hcv.qk_sfull hcom hst hmbar
  obtain ⟨d, s', acc, mask, row, col, hi, hpos⟩ := hc0
  have hlead : leadCta (ctaOf L x.1) = ctaOf L x.1 := (ht.mma_cells hi).2.2.1
  have hd := ValuesOps.col0_qk ht htt htc hi hpos hS0 hst
  have hcell := hcells j hj
  unfold InS at hcell
  have hu : sCommits L X x.1 (warpOf L h / 4) k = pArr L X h (warpOf L h / 4) i := by
    rw [hkc, hxc]
    exact hq
  refine ⟨(x.1, k), hk, mma_region hpre ht htc htt hi hpos (cell_lane L h a j)
    (by rw [cell_lead, ← hcx, hlead]) (by omega) (by omega),
    by rw [← hcnt]; exact congrArg (· + 1) hu, h7⟩

/-- **CorrCoverLast**: step 7 of the PV block of the tile before a correction load's credit
writes each cell it loads. -/
theorem corrCoverLast (H : Score.RouteCtx P L mem0 K A X) (ht : ScoreFacts L X)
    (ho : OAccFacts L X) (htc : TcFacts L X) (htt : TcMmaThreadFacts L X) (hcv : CoverFacts L X)
    (hS : Score.SFullHandoff L X) (hO : OAcc.OFullHandoff L X) : ValuesOps.CorrCoverLast L X := by
  intro h i a j st vals hh h8 h12 hld hj hOc
  obtain ⟨st1, hst1, hcells1, -, hq1⟩ := ho.corr_ld hh h8 h12 hld
  obtain ⟨st2, -, -, hcells2, hroute⟩ := H.rt.corr_ld hh h8 h12 hld
  have e1 : st1 = st := by
    have := hcells1 j hj
    unfold InO at this hOc
    omega
  have e2 : st2 = st := by
    have := hcells2 j hj
    unfold InO at this hOc
    omega
  rw [e1] at hq1
  rw [e2] at hroute
  have hst : st < 2 := e1 ▸ hst1
  have hlen : i < (X.tr h).length := Score.TLd.lt hld
  -- the commit observed on the load's route and step 7 of a PV block before it
  obtain ⟨y, k, ⟨hmk, cell0, hc0, hO0⟩, hkc, h7, hcy⟩ : ∃ y : EvId, ∃ k, PvAt X y.1 st k ∧
      pPolls L X y.1 st k = pArr L X h st i ∧ pvStep L X y.1 st k = 7 ∧
      leadCta (ctaOf L y.1) = leadCta (ctaOf L h) := by
    rcases hroute with hs | ⟨jf, pc, p, acq, sc, -, hget, hqI⟩
    · obtain ⟨g, e, hg, hgc, hgw, hgs, -, hge, -⟩ := OAcc.sync_route H hh h8 h12 hst hlen hs
      obtain ⟨jp, pc, p, acq, sc, -, hget, hcq⟩ := MbarRing.UnitHandoff.exists_poll (X := X)
        (h := g) (f := e) (m := sFullBar L (ctaOf L g) (warpOf L g / 4))
        (c := pArr L X h st i) (by rw [hgs]; unfold sPolls at hge; omega)
      obtain ⟨y, s, rank, ws, hcom, hcy, hmbar, hyc, -⟩ := hS hg hgw hget
      rw [hgs] at hmbar hyc hcq
      unfold sPolls at hyc
      obtain ⟨k, -, hpv, hkc, h7⟩ := hcv.pv_sfull hcom hst hmbar (by omega)
      exact ⟨y, k, hpv, by omega, h7, by rw [hcy, hgc]⟩
    · obtain ⟨y, s, rank, ws, hcom, hcy, hmbar, hyc, -⟩ := hO hh h8 h12 hst hget
      have hyc' : oFullCommits L X y.1 st y.2 =
          okPolls (oFullBar L (ctaOf L h) st) ((X.tr h).take jf) := hyc
      obtain ⟨k, -, hpv, hkc, h7⟩ := hcv.pv_ofull hcom hst hmbar hq1 (by rw [hyc']; exact hqI)
      exact ⟨y, k, hpv, hkc, h7, hcy⟩
  obtain ⟨d, s, acc, mask, row, col, hi, hpos⟩ := hc0
  have hlead : leadCta (ctaOf L y.1) = ctaOf L y.1 := (ht.mma_cells hi).2.2.1
  obtain ⟨hd, -⟩ := ValuesOps.col0_pv ht htt htc hi hpos hO0
  have hcell := hcells1 j hj
  rw [e1] at hcell
  unfold InO at hcell
  exact ⟨(y.1, k), hmk, mma_region H.pre ht htc htt hi hpos (cell_lane L h a j)
    (by rw [cell_lead, ← hcy, hlead]) (by omega) (by omega), hkc, h7⟩

/-- **SoftCover**: the QK MMAs of the score tile a softmax load reads write each cell it
loads. -/
theorem softCover (hpre : Pre P L mem0) (ht : ScoreFacts L X) (htc : TcFacts L X)
    (htt : TcMmaThreadFacts L X) (hcv : CoverFacts L X) (hS : Score.SFullHandoff L X) :
    Floats.SoftCover L X := fun hh hw hld hj =>
  have ⟨x, hx, hc, hn, _⟩ := softCoverLast hpre ht htc htt hcv hS hh hw hld hj
  ⟨x, hx, hc, hn⟩

/-- **CorrCover**: the PV MMAs of the tile before a correction load's credit write each cell it
loads. -/
theorem corrCover (H : Score.RouteCtx P L mem0 K A X) (ht : ScoreFacts L X) (ho : OAccFacts L X)
    (htc : TcFacts L X) (htt : TcMmaThreadFacts L X) (hcv : CoverFacts L X)
    (hS : Score.SFullHandoff L X) (hO : OAcc.OFullHandoff L X) : Floats.CorrCover L X :=
  fun hh h8 h12 hld hj hOc =>
    have ⟨x, hx, hc, hn, _⟩ := corrCoverLast H ht ho htc htt hcv hS hO hh h8 h12 hld hj hOc
    ⟨x, hx, hc, hn⟩

end Cover

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The statistics words are handed over in order

A statistics word (`statsWord`) is written by the softmax thread of its row and read by the
correction thread of its row, which handle the same rows (`rowOf`), so they use the same
statistics barrier (`same_barrier`). The softmax's store of generation `G` (its arrival number `G`
on the barrier follows the store) and the correction's load of generation `G'` (it follows the
correction's `bar.sync` number `G'`) are ordered both ways:

* **`stats_baseCausality`**: if `G ≤ G'`, the store happens before the load, through the softmax's
  arrival number `G` and the correction's `bar.sync` number `G`
  (`NamedBar.Sources.arrive_sync_baseCausality`, Core `CtaBarSync` with a `bar.arrive` source). The
  passed `bar.sync` has the softmax's barrier event of its ordinal
  (`NamedBar.Sources.member_arrival_any`; a softmax thread that exits does so after the store, so it
  made the arrival that follows the store), which comes after the store;
* **`stats_war`**: if `G' < G`, the load happens before the store, through the credit barrier: the
  correction's credit arrival with `G'` earlier ones follows its load, and the softmax's poll with
  `G' + 1` earlier successful polls, before its store, observes it (`StatsCredit`).

So every conflict on the statistics words is ordered (`stats_ordered`): two stores of a word are
one thread's, in program order, and loads do not conflict with each other. That no access of another
proxy touches a statistics word is the premise `hasync`, proved in `OutputRegion`
(`statsAsync`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.PCC PTX.Proof CtaBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Stats

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {K : Kernel}
  {A : List Assumption}

/-- Two statistics words with a common byte are one word. -/
theorem word_eq {c c' st st' ρ ρ' : Nat} {a b : Acc} {l : Loc}
    (ha : a.loc = statsWord L c st ρ) (hsa : a.size = 4) (hb : b.loc = statsWord L c' st' ρ')
    (hsb : b.size = 4) (hla : a.Covers l) (hlb : b.Covers l) (hρ : ρ < 128) (hρ' : ρ' < 128) :
    c = c' ∧ st = st' ∧ ρ = ρ' := by
  obtain ⟨-, hc, h1, h2⟩ := hla
  obtain ⟨-, hc', h1', h2'⟩ := hlb
  rw [ha, hsa] at *
  rw [hb, hsb] at *
  simp only [statsWord] at *
  omega

/-- **A row's softmax and correction threads use the same statistics barrier** of the stage. -/
theorem same_barrier (hpre : Pre P L mem0) {g h st : Nat} (hwh : 8 ≤ warpOf L h)
    (hwh' : warpOf L h < 12) (hst : warpOf L g / 4 = st)
    (hρ : rowOf L g = rowOf L h) :
    warpOf L g + 3 = statsId st (warpOf L g % 4) ∧
      warpOf L h - 5 + 4 * st = statsId st (warpOf L g % 4) := by
  unfold rowOf warpOf at *
  rw [hpre.block] at *
  unfold statsId
  omega

/-- Two softmax threads of one CTA, stage and row are one thread. -/
theorem soft_unique (hpre : Pre P L mem0) {g g' : Nat} (hc : ctaOf L g = ctaOf L g')
    (hw : warpOf L g < 8) (hw' : warpOf L g' < 8) (hst : warpOf L g / 4 = warpOf L g' / 4)
    (hρ : rowOf L g = rowOf L g') : g = g' := by
  unfold ctaOf warpOf rowOf at *
  rw [hpre.block] at *
  omega

/-- **A store of generation `G` happens before a load of generation `G' ≥ G`** of its word. -/
theorem stats_baseCausality (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X)
    (ht : StatsFacts L X)
    {g i h j st : Nat} {a b : Acc} {wa wb : Bool} (hg : g < L.threads) (hwg : warpOf L g < 8)
    (hs : SoftStore L X g i a wa) (hacs : X.Access (g, i) a wa) (hh : h < L.threads)
    (hwh : 8 ≤ warpOf L h) (hwh' : warpOf L h < 12) (hst : st < 2) (hl : CorrLoad L X h j b wb st)
    (hacc : X.Access (h, j) b wb) (hov : a.Overlap b)
    (hord : barOrd X g i (warpOf L g + 3) + 1 ≤ barOrd X h j (warpOf L h - 5 + 4 * st)) :
    baseCausality L X (g, i) (h, j) := by
  obtain ⟨-, hla, hsa, -, hnext⟩ := hs
  obtain ⟨-, hlb, hsb, -⟩ := hl
  obtain ⟨l, hcl, hcl'⟩ := hov
  obtain ⟨hc, hst', hρ⟩ := word_eq hla hsa hlb hsb hcl hcl' (rowOf_lt L g) (rowOf_lt L h)
  obtain ⟨hid, hid'⟩ := same_barrier hpre hwh hwh' hst' hρ
  rw [hid] at hnext hord
  rw [hid'] at hord
  -- the store's event is a memory access, not a barrier event
  obtain ⟨pci, ki, hgi, hki⟩ : ∃ pci ki, X.get (g, i) = some ⟨pci, ki⟩ ∧
      ((∃ a' bs, ki = .rd a' bs) ∨ (∃ a' ws, ki = .wr a' ws) ∨
        ∃ a' old new, ki = .rmw a' old new) := by
    rcases hacs with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩
    · exact ⟨pc, _, he, .inl ⟨_, _, rfl⟩⟩
    · exact ⟨pc, _, he, .inr (.inl ⟨_, _, rfl⟩)⟩
    · exact ⟨pc, _, he, .inr (.inr ⟨_, _, _, rfl⟩)⟩
  have hilen : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp
    (show (X.tr g)[i]? = some ⟨pci, ki⟩ from hgi)).1
  obtain ⟨y, pcy, cnty, my, hyj, hy, hyo⟩ :=
    exists_bar (X := X) (g := h) (x := j) (c := barOrd X g i (statsId st (warpOf L g % 4)))
      (by omega)
  obtain ⟨hcy, st'', k'', hst'', hk'', hidy, hwy⟩ :=
    stats_of_bar ht hh hy (by unfold statsId; omega)
  have hmy : my = .sync := by
    rcases hwy with ⟨h1, -⟩ | ⟨-, h1⟩
    · omega
    · exact h1
  subst hmy hcy
  have hlen := hacc.lt
  simp only at hlen
  have hk : warpOf L g % 4 < 4 := Nat.mod_lt _ (by decide)
  have hsucc : barOrd X g (i + 1) (statsId st (warpOf L g % 4)) =
      barOrd X g i (statsId st (warpOf L g % 4)) := by
    unfold barOrd
    rw [List.take_add_one, show (X.tr g)[i]? = some ⟨pci, ki⟩ from hgi, Option.toList_some,
      List.countP_append]
    have : Execution.isBarId (statsId st (warpOf L g % 4)) ⟨pci, ki⟩ = false := by
      rcases hki with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    simp [this]
  obtain ⟨j0, pc0, m0, hj0, ho0⟩ := NamedBar.Sources.member_arrival_any hX
    (sources ht (st := st) hk) (shape hpre hst hk) (f := (h, y)) hy (by simp only; omega) (g := g)
    (by unfold ctaOf at hc; exact hc)
    (by
      simp only [pair, Finset.mem_insert, Finset.mem_singleton]
      unfold warpOf at hst' ⊢
      omega)
    (fun ⟨x, pcx, hx⟩ => by
      have hlast := Execution.exit_last hX hg hx
      have hix : i ≠ x := by
        rintro rfl
        rw [hgi] at hx
        cases hx
        rcases hki with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h'
      obtain ⟨pca, ha⟩ := hnext (by omega)
      refine ⟨i + 1, pca, .arrive, ha, ?_⟩
      rw [← barOrd, ← barOrd, hsucc, hyo])
  have hij0 : i < j0 := by
    rcases Nat.lt_trichotomy i j0 with h' | rfl | h'
    · exact h'
    · rw [hgi] at hj0
      cases hj0
      rcases hki with ⟨_, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h'
    · have := barOrd_lt hj0 h'
      simp only at ho0
      unfold barOrd at this hyo
      omega
  simp only at ho0
  unfold barOrd at hyo
  exact (sources ht hk).arrive_sync_baseCausality hX (shape hpre hst hk)
    ⟨hg, hh, by unfold ctaOf at hc; exact hc⟩ hj0 hy (by omega) (by rw [ho0, hyo])
    hij0 hyj hlen

/-- **A load of generation `G'` happens before a store of generation `G > G'`** of its word,
through the credit barrier. -/
theorem stats_war (hpre : Pre P L mem0) (hU : StatsCredit L X)
    {g i h j st : Nat} {a b : Acc} {wa wb : Bool} (hg : g < L.threads) (hwg : warpOf L g < 8)
    (hs : SoftStore L X g i a wa) (hacc : X.Access (g, i) a wa) (hh : h < L.threads)
    (hwh : 8 ≤ warpOf L h) (hwh' : warpOf L h < 12) (hst : st < 2)
    (hl : CorrLoad L X h j b wb st) (hov : a.Overlap b)
    (hord : barOrd X h j (warpOf L h - 5 + 4 * st) ≤ barOrd X g i (warpOf L g + 3)) :
    baseCausality L X (h, j) (g, i) := by
  obtain ⟨-, hla, hsa, hpoll, -⟩ := hs
  obtain ⟨-, hlb, hsb, harr, -⟩ := hl
  obtain ⟨l, hcl, hcl'⟩ := hov
  obtain ⟨hc, hst', hρ⟩ := word_eq hla hsa hlb hsb hcl hcl' (rowOf_lt L g) (rowOf_lt L h)
  obtain ⟨hid, hid'⟩ := same_barrier hpre hwh hwh' hst' hρ
  rw [hid] at hpoll hord
  rw [hid'] at harr hord
  rw [hst', hc] at hpoll
  exact (hU (ctaOf L h) st hst).baseCausality_of_counts (h := g) (g := h)
    (q := barOrd X h j (statsId st (warpOf L g % 4)) - 1)
    ⟨hg, hc, hwg, hst'⟩ ⟨hh, rfl, hwh, hwh'⟩ (by omega) (by omega) hacc.lt

/-- **Every conflict on the statistics words is ordered**, given that no access of another proxy
reaches them. -/
theorem stats_ordered (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : StatsFacts L X)
    (hU : StatsCredit L X)
    (hasync : ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStatsArea L l → False) :
    ConflictsOrdered L X (InStatsArea L) := by
  intro e f a b l hc ha hb hl
  obtain ⟨hne, we, wf, hie, hif, hw, hov⟩ := hc
  cases e with
  | async i p => exact (hasync i p a we l hie ha hl).elim
  | thread e =>
  cases f with
  | async i p => exact (hasync i p b wf l hif hb hl).elim
  | thread f =>
  obtain ⟨g, i⟩ := e
  obtain ⟨h, j⟩ := f
  have hie' : X.Access (g, i) a we := hie
  have hif' : X.Access (h, j) b wf := hif
  have hg := access_thread_lt hX hie'
  have hh := access_thread_lt hX hif'
  rcases ht.stats_access hg hie' ha hl with ⟨hwg, hse⟩ | ⟨h8, h12, ste, hste, hle⟩ <;>
    rcases ht.stats_access hh hif' hb hl with ⟨hwh, hsf⟩ | ⟨h8', h12', stf, hstf, hlf⟩
  · obtain ⟨-, hla, hsa, -⟩ := hse
    obtain ⟨-, hlb, hsb, -⟩ := hsf
    obtain ⟨hc, hst, hρ⟩ := word_eq hla hsa hlb hsb ha hb (rowOf_lt L g) (rowOf_lt L h)
    obtain rfl := soft_unique hpre hc hwg hwh hst hρ
    have hij : i ≠ j := fun h' => hne (by rw [h'])
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact .inl (modelCausality.of_base L
        (.single (.inl (po_of_overlap hie' hif' rfl hlt ⟨l, ha, hb⟩))))
    · exact .inr (modelCausality.of_base L
        (.single (.inl (po_of_overlap hif' hie' rfl hlt ⟨l, hb, ha⟩))))
  · by_cases hord : barOrd X g i (warpOf L g + 3) + 1 ≤
        barOrd X h j (warpOf L h - 5 + 4 * stf)
    · exact .inl (modelCausality.of_base L
        (stats_baseCausality hpre hX ht hg hwg hse hie' hh h8' h12' hstf hlf hif' ⟨l, ha, hb⟩
          hord))
    · exact .inr (modelCausality.of_base L
        (stats_war hpre hU (g := g) (h := h) hg hwg hse hie' hh h8' h12' hstf hlf ⟨l, ha, hb⟩
          (by omega)))
  · by_cases hord : barOrd X h j (warpOf L h + 3) + 1 ≤
        barOrd X g i (warpOf L g - 5 + 4 * ste)
    · exact .inr (modelCausality.of_base L
        (stats_baseCausality hpre hX ht hh hwh hsf hif' hg h8 h12 hste hle hie' ⟨l, hb, ha⟩
          hord))
    · exact .inl (modelCausality.of_base L
        (stats_war hpre hU (g := h) (h := g) hh hwh hsf hif' hg h8 h12 hste hle ⟨l, hb, ha⟩
          (by omega)))
  · obtain ⟨rfl, -⟩ := hle
    obtain ⟨rfl, -⟩ := hlf
    simp at hw

end Stats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Every statistics load returns a single-precision float

Every `ld.shared` of a correction thread `h` loads its row's statistics word of a stage `st`
(`FloatFacts.corr_rd`), after its `bar.sync` number `G` on the row's statistics barrier (`CorrLoad`,
`G + 1` syncs before the load). That `bar.sync` passed, so the partner softmax thread `g` of the row
made its event number `G` on the barrier (`SoftArrives`), and before it its store of the word of
generation `G` (`FloatFacts.soft_arrive_store`), the bytes of a canonical single-precision word
(`FloatFacts.soft_store_f32`, `F32Word`). That store happens before the load
(`Stats.stats_baseCausality`), and it is the load's last write of each byte (`read_of_last_write`):
every write of a statistics byte is a softmax store of the word (`StatsFacts.stats_access`; no
asynchronous access reaches the statistics words, `hasync`), so a store of `g`
(`Stats.soft_unique`); an earlier one precedes the store in program order, a later one of the same
generation is the store itself (`FloatFacts.soft_store_one`), and one of a later generation happens
after the load (`Stats.stats_war`). So the load returns those bytes, which rebuild to that word
(`stats_floats`, `F32Read`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Floats
open Stats

variable {P : Params} {L : Launch} {X : Execution} {K : Kernel} {A : List Assumption}
  {mem0 : Mem0}

/-- A thread's count of events on barrier `id` grows along its trace. -/
theorem barOrd_mono {g i i' id : Nat} (h : i ≤ i') : barOrd X g i id ≤ barOrd X g i' id :=
  (List.take_sublist_take_left (l := X.tr g) h).countP_le

/-- A byte of a statistics word is in the statistics area. -/
theorem statsWord_area {c st ρ k : Nat} (hst : st < 2) (hρ : ρ < 128) (hk : k < 4) :
    InStatsArea L ((statsWord L c st ρ).at k) := by
  simp only [InStatsArea, statsWord, Loc.at]
  refine ⟨by trivial, ?_, ?_⟩ <;> omega

/-- **Every `ld.shared` of a correction thread returns the bytes of a canonical single-precision
word**, given that the loads of the row's softmax thread before its store, which happens before
the read, returned single-precision floats (`hsl`). -/
theorem stats_floats (hpre : Pre P L mem0) (hX : Consistent L K A mem0 X) (ht : StatsFacts L X)
    (hf : FloatFacts L X) (htm : TmemFacts L X) (hU : StatsCredit L X)
    (hsoft : SoftArrives L X)
    (hasync : ∀ i p a w l, X.Intent (.async i p) a w → a.Covers l → InStatsArea L l → False)
    {h j pc : Nat} {a : Acc} {bs : List (Option Byte)} (hh : h < L.threads)
    (h8 : 8 ≤ warpOf L h) (h12 : warpOf L h < 12) (he : X.get (h, j) = some ⟨pc, .rd a bs⟩)
    (hsl : ∀ {g i : Nat}, g < L.threads → warpOf L g < 8 → ctaOf L g = ctaOf L h →
      i < (X.tr g).length → baseCausality L X (g, i) (h, j) → ∀ k < i, ∀ pc a' (vals' : List Value),
        X.get (g, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') :
    ∃ x, F32Read bs x := by
  have hblk := hpre.block
  obtain ⟨st, hst, hcl⟩ := hf.corr_rd hh h8 h12 he
  obtain ⟨-, hla, hsa, harr, J, t, htn, hJ⟩ := hcl
  have hk : warpOf L h - 8 < 4 := by omega
  have hid : warpOf L h - 5 + 4 * st = statsId st (warpOf L h - 8) := by unfold statsId; omega
  rw [hid] at harr hJ
  -- the correction's `bar.sync` number `G`
  obtain ⟨y, pcy, cnty, my, hyj, hyget, hyo⟩ := exists_bar (X := X) (g := h) (x := j)
    (id := statsId st (warpOf L h - 8))
    (c := barOrd X h j (statsId st (warpOf L h - 8)) - 1) (by omega)
  obtain ⟨hcy, st', k', hst', hk', -, hw'⟩ := stats_of_bar ht hh hyget (by unfold statsId; omega)
  have hmy : my = .sync := by
    rcases hw' with ⟨h1, -⟩ | ⟨-, h1⟩
    · omega
    · exact h1
  subst hmy hcy
  -- the partner softmax thread of the row
  obtain ⟨g, hgdef⟩ : ∃ g,
      g = 32 * (warpOf L h - 8 + 4 * st) + laneOf L h + ctaOf L h * L.block := ⟨_, rfl⟩
  have hlane : laneOf L h < 32 := Nat.mod_lt _ (by decide)
  have hr : 32 * (warpOf L h - 8 + 4 * st) + laneOf L h < L.block := by rw [hblk]; omega
  have hgm : g % L.block = 32 * (warpOf L h - 8 + 4 * st) + laneOf L h := by
    rw [hgdef, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hcg : ctaOf L g = ctaOf L h := by
    unfold ctaOf
    rw [hgdef, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
    rfl
  have hwg : warpOf L g = warpOf L h - 8 + 4 * st := by
    rw [show warpOf L g = g % L.block / 32 from rfl, hgm]
    omega
  have hρ : rowOf L g = rowOf L h := by
    have hx : h % L.block = 32 * warpOf L h + laneOf L h := by unfold warpOf laneOf; omega
    unfold rowOf
    rw [hgm, hx]
    omega
  have hg : g < L.threads := thread_lt_of_cta hh hcg
  have hpassed : y + 1 < (X.tr h).length := by
    have := len_of_get he
    simp only at this
    omega
  obtain ⟨i0, pc0, cnt0, md0, hi0, ho0⟩ := hsoft hst hk hyget hpassed hg hcg hwg
  -- its store of the word of generation `G`
  obtain ⟨i, -, pcw, a', ws, hwget, hss, hio⟩ :=
    hf.soft_arrive_store hg (by omega) hi0 (by unfold statsId; omega)
      ⟨J, t, htn, by rw [ho0, hyo, hJ]; omega⟩
  have hss0 := hss
  obtain ⟨-, hla', hsa', -⟩ := hss0
  have hloc : a'.loc = a.loc := by
    rw [hla', hla, hcg, hρ, show warpOf L g / 4 = st by omega]
  have hsize : a'.size = a.size := by rw [hsa', hsa]
  have hcov' : ∀ k < a.size, a'.Covers (a.loc.at k) := fun k hk' => by
    rw [← hloc]
    exact Acc.covers_at (by omega)
  have harea : ∀ k < a.size, InStatsArea L (a.loc.at k) := fun k hk' => by
    rw [hla]
    exact statsWord_area hst (rowOf_lt L h) (by omega)
  have hacc : X.Access (h, j) a false := .inl ⟨bs, ⟨pc, he⟩, rfl⟩
  have hacc' : X.Access (g, i) a' true := .inr (.inl ⟨_, ⟨pcw, hwget⟩, rfl⟩)
  have hcl : CorrLoad L X h j a false st :=
    ⟨rfl, hla, hsa, by rw [hid]; exact harr, J, t, htn, by rw [hid]; exact hJ⟩
  have hid3 : warpOf L g + 3 = statsId st (warpOf L h - 8) := by unfold statsId; omega
  have hov : a'.Overlap a := ⟨_, hcov' 0 (by omega), Acc.covers_at (by omega)⟩
  -- the store happens before the load
  have hhb : baseCausality L X (g, i) (h, j) :=
    stats_baseCausality hpre hX ht hg (by omega) hss hacc' hh h8 h12 hst hcl hacc hov
      (by rw [hid3, hid, hio, ho0, hyo]; omega)
  obtain ⟨x, v, rfl, hrb, hval⟩ :=
    hf.soft_store_f32 hg (by omega) hwget hss (hsl hg (by omega) hcg (len_of_get hwget) hhb)
  have hvb := hval.bytes_eq
  refine (read_of_last_write hX (e := .thread (h, j)) (w := .thread (g, i)) (.inl ⟨pc, he⟩)
    (.inl ⟨pcw, hwget⟩) hloc hsize (by simp [Value.toBytes, hvb, hsa])
    (fun _ _ => modelCausality.of_base L hhb) ?_) ▸
    (⟨x, v, hrb, hval⟩ : ∃ x, F32Read (v.toBytes.map some) x)
  -- every write of a byte of the word is the store, before it or after the load
  intro k hk' w' dst' bytes hw hcov
  cases w' with
  | async i' p => exact (hasync i' p dst' true _ hw.intent hcov (harea k hk')).elim
  | thread e' =>
  obtain ⟨g', i'⟩ := e'
  have hacc'' : X.Access (g', i') dst' true :=
    hw.elim (fun h => .inr (.inl ⟨bytes, h, rfl⟩)) fun ⟨o, h⟩ => .inr (.inr ⟨o, _, h⟩)
  have hg' := access_thread_lt hX hacc''
  rcases ht.stats_access hg' hacc'' hcov (harea k hk') with ⟨hwg', hse⟩ | ⟨-, -, st'', -, hle⟩
  · have hse0 := hse
    obtain ⟨-, hla'', hsa'', -⟩ := hse0
    obtain ⟨hc, hst', hρ'⟩ := word_eq hla'' hsa'' hla' hsa' hcov (hcov' k hk')
      (rowOf_lt L g') (rowOf_lt L g)
    obtain rfl := soft_unique hpre hc hwg' (by omega) hst' hρ'
    have hov' : dst'.Overlap a' := ⟨_, hcov, hcov' k hk'⟩
    rcases Nat.lt_trichotomy i' i with hlt | rfl | hlt
    · exact .inr (.inl (modelCausality.of_base L
        (.single (.inl (po_of_overlap hacc'' hacc' rfl hlt hov')))))
    · exact .inl rfl
    · right; right
      obtain ⟨pcw', hwget'⟩ :=
        (Execution.memWrites_thread_iff_of_not_rmw fun _ _ _ _ h => htm.no_rmw h).mp hw
      have hmono := barOrd_mono (X := X) (g := g') (id := warpOf L g' + 3) hlt.le
      have hne : barOrd X g' i (warpOf L g' + 3) ≠ barOrd X g' i' (warpOf L g' + 3) := by
        intro heq
        have := hf.soft_store_one hg (by omega) hwget hwget' hss hse heq
        omega
      have hov'' : dst'.Overlap a := ⟨_, hcov, Acc.covers_at hk'⟩
      apply modelCausality.of_base L
      exact stats_war hpre hU (g := g') (h := h) hg' hwg' hse hacc'' hh h8 h12 hst hcl hov''
        (by rw [hid3, hid] at *; rw [hio, ho0, hyo] at hmono hne; omega)
  · exact absurd hle.1 (by simp)

end Floats

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # A table barrier's initialization is its first record

An object initialized by one event `e`, with count `c`, whose every other record is issued by
an event to which `e` is published (`InitPublished`: by causality, or by
`fence.mbarrier_init` and a cluster barrier, OBJ-MBAR-INIT-PUBLICATION), has `e`'s initialization as
its first record, without fault, and no other (`initFirst_of_published`, `InitFirst`): the published
initialization is not after the record in the object's history (`object_not_before_of_published`).

For the kernel's barrier table, barrier `b` of CTA `cta` (`init_first`):

* **Its other records are of its cluster, after the start** (`record_issuer`): every record but
  an initialization is a poll, an arrival, a copy's completion or a commit's arrival (no
  invalidation, bulk copy or cancellation request, `TmemFacts`), none of the prologue's kinds;
  its issuer is of the cluster when the barrier's users are (`Users`: the protocols' facts for
  threads and copies, `InitFacts.commit_cluster` for commits).
* **It is initialized** (`init_exists`): such an issuer passed the start cluster barrier, whose
  wait observed every arrival of the cluster, so each thread of the barrier's warp
  (`FBar.initWarp`) of `cta` reached its arrival. Lane 0 of the warp initialized the barrier
  before it, or an election before it returned another lane `l` (`InitFacts.init_done`); then
  the lane-`l` thread of the warp saw no election return another lane (elections of one warp
  with one mask agree, `ElectOk.deterministic`), so it initialized the barrier.
* **Once** (`init_unique`): an initialization of the barrier is by a thread of its warp of
  `cta`, with its count (`ClusterFacts.init_site`), by an elected lane, its thread's only one
  (`InitFacts.init`); two elected threads of one warp are one.
* **First**: every barrier initialization is fenced before the start cluster barrier, so it is
  published to every event of its cluster after the start (`ClusterStart.init_published`).

The protocols' premises follow (`ringInit`, `statsInit`, `outputInit`, `pReadyInit`,
`sFullInit`, `oFullInit`, `deallocInit`; each statement is the premise's definition). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.InitFirst
open PTX PTX.PCC PTX.Proof AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **An object initialized once, published to its other records, is initialized first.** -/
theorem initFirst_of_published (hX : Consistent L kernel asms mem0 X) {m : Loc} {e : EvId}
    {c : Nat} (hinit : X.MbInit e m c) (hcount : validCount c)
    (hsite : ∀ i pc n, X.get i = some ⟨pc, .mbInit m n⟩ → i = e ∧ n = c)
    (hpub : ∀ s ∈ X.objects m, (∀ n, s.action ≠ .init n) → InitPublished L X e s.id.issuer m) :
    PairTmaRing.InitFirst X m c := by
  intro _ _
  obtain ⟨r0, h0, hid, ha, hf, -⟩ := init_record_success_of_unique_init hX hinit hcount
    (fun _ s _ hs ha => (BarTable.init_source_of_site hX hsite (List.mem_of_getElem? hs) ha).1)
    (fun _ s hs hnon => object_not_before_of_published hX ⟨c, hinit⟩
      (hpub s (List.mem_of_getElem? hs) hnon))
  refine ⟨r0, h0, ha, hf, fun q hq ⟨n, hqa⟩ => ?_⟩
  exact hX.record_eq hq (List.mem_of_getElem? h0)
    ((BarTable.init_source_of_site hX hsite hq hqa).1.trans hid.symm)

/-- Every table barrier's count is a valid arrival count. -/
theorem count_valid (b : FBar) : validCount b.count := by
  unfold validCount limit FBar.count
  split <;> omega

/-- **A table barrier initialized once is initialized first**, when its every other record is
issued by an event of its CTA's cluster after the start (not of the prologue's kinds, not
undefined behaviour). -/
theorem table_init_first (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) {b : FBar} {cta : Nat} {e : EvId} {pc : Nat}
    (hinit : X.get e = some ⟨pc, .mbInit (b.loc L cta) b.count⟩)
    (hsite : ∀ i pc n, X.get i = some ⟨pc, .mbInit (b.loc L cta) n⟩ → i = e)
    (hrec : ∀ s ∈ X.objects (b.loc L cta), (∀ n, s.action ≠ .init n) →
      ∃ ev, X.get s.id.issuer = some ev ∧ ¬ PreKind ev.kind ∧ (∀ f, ev.kind ≠ .ub f) ∧
        ctaOf L s.id.issuer.1 / 2 = cta / 2) :
    PairTmaRing.InitFirst X (b.loc L cta) b.count := by
  obtain ⟨g0, a⟩ := e
  have hg0 := V5.Frame.lt_of_get hX hinit
  obtain ⟨b', hb', -, -⟩ := hc.init_site hg0 hinit
  have hcta : ctaOf L g0 = cta := (FBar.loc_inj hb').2.symm
  refine initFirst_of_published hX ⟨pc, hinit⟩ (count_valid b) (fun i pc' n hi => ?_) ?_
  · have he := hsite i pc' n hi
    subst he
    rw [hinit] at hi
    simp only [Option.some.injEq, Event.mk.injEq, Kind.mbInit.injEq, true_and] at hi
    exact ⟨rfl, hi.2.symm⟩
  · intro s hs hnon
    obtain ⟨ev, he, hk, hub, hcl⟩ := hrec s hs hnon
    generalize s.id.issuer = i at he hcl ⊢
    obtain ⟨g, j⟩ := i
    refine ClusterStart.init_published hpre hX hc hinit he hk hub ?_
    rw [clusterOf_eq hpre, clusterOf_eq hpre, hcta]
    exact hcl.symm

/-! ### The users of a barrier -/

/-- The users of object `m` are of its cluster: the threads that arrive on it or poll it, and
the threads that issue the copies completing on it. -/
structure Users (L : Launch) (X : Execution) (m : Loc) : Prop where
  arrive : ∀ {g j pc tx c : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, j) = some ⟨pc, .arrive m tx c rel sc⟩ → ctaOf L g / 2 = m.cta / 2
  wait : ∀ {g j pc p : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
    X.get (g, j) = some ⟨pc, .wait m p ok acq sc⟩ → ctaOf L g / 2 = m.cta / 2
  tensor : ∀ {i : EvId} {pc a : Nat} {sp : TensorCopy.Spec},
    X.get i = some ⟨pc, .tensorIssue a sp⟩ → sp.mbar = m → ctaOf L i.1 / 2 = m.cta / 2

/-- **The records of an object with users of its cluster, other than initializations, are
issued after the start by events of the cluster.** -/
theorem record_issuer (hX : Consistent L kernel asms mem0 X) (htm : TmemFacts L X)
    (hi : InitFacts L X) {m : Loc} (hu : Users L X m) {s : Record Ref}
    (hs : s ∈ X.objects m) (hnon : ∀ n, s.action ≠ .init n) :
    ∃ ev, X.get s.id.issuer = some ev ∧ ¬ PreKind ev.kind ∧ (∀ f, ev.kind ≠ .ub f) ∧
      ctaOf L s.id.issuer.1 / 2 = m.cta / 2 := by
  cases record_source hX.tma.2.2.1 hs with
  | init _ _ ha => exact absurd ha (hnon _)
  | inval _ he _ => exact absurd he htm.no_inval
  | wait hid he _ =>
    exact ⟨_, by rw [hid]; exact he, by simp [PreKind], by simp,
      by rw [hid]; exact hu.wait (V5.Frame.lt_of_get hX he) he⟩
  | arrive hid he _ =>
    exact ⟨_, by rw [hid]; exact he, by simp [PreKind], by simp,
      by rw [hid]; exact hu.arrive (V5.Frame.lt_of_get hX he) he⟩
  | tensor hid he hm _ =>
    exact ⟨_, by rw [hid]; exact he, by simp [PreKind], by simp,
      by rw [hid]; exact hu.tensor he hm⟩
  | increment _ he _ => exact absurd he htm.no_arriveOn
  | arriveOn _ he _ _ _ => exact absurd he htm.no_arriveOn
  | bulk _ he _ _ _ => exact absurd he htm.no_bulk
  | commit hid he ht _ =>
    exact ⟨_, by rw [hid]; exact he, by simp [PreKind], by simp,
      by rw [hid]; exact (hi.commit_cluster he ht).symm⟩
  | clc _ he _ _ _ => exact absurd he htm.no_clc

/-! ### Initialized once, by the barrier's warp -/

/-- An initialization of barrier `b` of CTA `cta` is by a thread of `b`'s warp of `cta`, with
`b`'s count. -/
theorem init_of_site (hc : ClusterFacts L X) {g k pc n cta : Nat} {b : FBar} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .mbInit (b.loc L cta) n⟩) :
    warpOf L g = b.initWarp ∧ ctaOf L g = cta ∧ n = b.count := by
  obtain ⟨b', hm, hn, h12, h0⟩ := hc.init_site hg he
  obtain ⟨rfl, rfl⟩ := FBar.loc_inj hm
  refine ⟨?_, rfl, hn⟩
  unfold FBar.initWarp
  split_ifs with hd
  · exact h12 hd
  · exact h0 hd

/-- **A table barrier is initialized once.** -/
theorem init_unique (hX : Consistent L kernel asms mem0 X) (hc : ClusterFacts L X)
    (hi : InitFacts L X) {b : FBar} {cta : Nat} {e i : EvId} {pc pc' n n' : Nat}
    (he : X.get e = some ⟨pc, .mbInit (b.loc L cta) n⟩)
    (hi' : X.get i = some ⟨pc', .mbInit (b.loc L cta) n'⟩) : i = e := by
  obtain ⟨g1, k1⟩ := e
  obtain ⟨g2, k2⟩ := i
  have hg1 := V5.Frame.lt_of_get hX he
  have hg2 := V5.Frame.lt_of_get hX hi'
  obtain ⟨hw1, hc1, -⟩ := init_of_site hc hg1 he
  obtain ⟨hw2, hc2, -⟩ := init_of_site hc hg2 hi'
  obtain ⟨⟨j1, -, q1, inst1, he1⟩, hu1⟩ := hi.init hg1 he
  obtain ⟨⟨j2, -, q2, inst2, he2⟩, -⟩ := hi.init hg2 hi'
  have hgg : g2 = g1 := selected_elect_thread_unique hX.elect he2 he1
    ⟨⟨hg2, hg1, show ctaOf L g2 = ctaOf L g1 by omega⟩,
      show warpOf L g2 = warpOf L g1 by omega⟩ rfl rfl
  subst hgg
  rw [hu1 _ _ _ hi']

/-! ### Initialized before its users -/

/-- Thread `h` of the cluster of an event after the start reached its cluster arrival. -/
theorem reach (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) {g j : Nat} {ev : Event} (he : X.get (g, j) = some ev)
    (hk : ¬ PreKind ev.kind) (hub : ∀ f, ev.kind ≠ .ub f) {h : Nat} (hh : h < L.threads)
    (hcl : ctaOf L h / 2 = ctaOf L g / 2) : clFirst X h < (X.tr h).length := by
  have hb : 0 < L.block := by rw [hpre.block]; decide
  have hg := V5.Frame.lt_of_get hX he
  have hsc : SameCluster L h g := by
    refine ⟨hh, hg, ?_⟩
    simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]
    exact hcl
  obtain ⟨-, ha, -⟩ := start_of_post_event hX hb hpre.oneDimLaunch.1 (ClusterStart.before hc)
    (ClusterStart.arrive' hc) (ClusterStart.wait' hc) hsc he (hc.post hg he hk hub)
  obtain ⟨_, _, hapres⟩ := hX.cluster.arrival_present ha
  exact len_of_get hapres

theorem initWarp_le (b : FBar) : b.initWarp ≤ 12 := by
  unfold FBar.initWarp
  split_ifs <;> omega

/-- **A table barrier with a user after the start is initialized.** -/
theorem init_exists (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (hi : InitFacts L X) (b : FBar) {cta g j : Nat}
    {ev : Event} (he : X.get (g, j) = some ev) (hk : ¬ PreKind ev.kind)
    (hub : ∀ f, ev.kind ≠ .ub f) (hcl : ctaOf L g / 2 = cta / 2) :
    ∃ e pc n, X.get e = some ⟨pc, .mbInit (b.loc L cta) n⟩ := by
  have hblk := hpre.block
  have hg := V5.Frame.lt_of_get hX he
  have hcg := cta_lt hg
  have hgr := hpre.grid
  have hwb := initWarp_le b
  have hcta : cta < L.grid := by omega
  have h0 : cta * L.block + 32 * b.initWarp < L.threads := by
    simp only [Launch.threads]
    rw [hblk] at ⊢
    nlinarith
  have hc0 : ctaOf L (cta * L.block + 32 * b.initWarp) = cta := by
    simp only [ctaOf, hblk]
    omega
  have hw0 : warpOf L (cta * L.block + 32 * b.initWarp) = b.initWarp := by
    simp only [warpOf, hblk]
    omega
  have hr0 := reach hpre hX hc he hk hub h0 (by rw [hc0]; omega)
  rcases hi.init_done h0 hr0 with hd | ⟨k, -, pc, inst, l, hel, hl⟩
  · obtain ⟨k, -, pc, n, hk⟩ := hd b hw0.symm
    rw [hc0] at hk
    exact ⟨_, pc, n, hk⟩
  · -- the leader lane of the warp reached its cluster arrival too; a full-mask election of the
    -- warp returns the same leader in every lane, so the leader lane did not elect another lane
    have hl32 : l < 32 := (hX.elect.1 _ _ _ _ _ hel).2.2.1
    have hh : cta * L.block + 32 * b.initWarp + l < L.threads := by
      simp only [Launch.threads]
      rw [hblk] at ⊢
      nlinarith
    have hch : ctaOf L (cta * L.block + 32 * b.initWarp + l) = cta := by
      simp only [ctaOf, hblk]
      omega
    have hwh : warpOf L (cta * L.block + 32 * b.initWarp + l) = b.initWarp := by
      simp only [warpOf, hblk]
      omega
    have hrh := reach hpre hX hc he hk hub hh (by rw [hch]; omega)
    rcases hi.init_done hh hrh with hd | ⟨k', -, pc', inst', l', hel', hl'⟩
    · obtain ⟨k, -, pc, n, hk⟩ := hd b hwh.symm
      rw [hch] at hk
      exact ⟨_, pc, n, hk⟩
    · have hsw : SameWarp L (cta * L.block + 32 * b.initWarp)
          (cta * L.block + 32 * b.initWarp + l) :=
        ⟨⟨h0, hh, by rw [hblk]; omega⟩, by rw [hblk]; omega⟩
      have hll := hX.elect.2.2 _ _ _ _ _ _ _ _ _ hel hel' hsw
      refine absurd ?_ hl'
      rw [← hll]
      simp only [laneOf, hblk]
      omega

/-! ### Initialized first -/

/-- **A table barrier whose users are of its cluster is initialized first, once, without fault,
with its count.** -/
theorem init_first (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (b : FBar) (cta : Nat)
    (hu : Users L X (b.loc L cta)) : PairTmaRing.InitFirst X (b.loc L cta) b.count := by
  intro r hr
  obtain ⟨e, pc, n, he⟩ : ∃ e pc n, X.get e = some ⟨pc, .mbInit (b.loc L cta) n⟩ := by
    by_cases hnon : ∃ n, r.action = .init n
    · obtain ⟨n, ha⟩ := hnon
      cases record_source hX.tma.2.2.1 hr with
      | init _ he _ => exact ⟨_, _, _, he⟩
      | increment _ he _ => exact absurd he htm.no_arriveOn
      | arriveOn _ he _ _ _ => exact absurd he htm.no_arriveOn
      | bulk _ he _ _ _ => exact absurd he htm.no_bulk
      | _ => simp_all
    · obtain ⟨ev, hev, hk, hub, hcl⟩ :=
        record_issuer hX htm hi hu hr (fun n h => hnon ⟨n, h⟩)
      exact init_exists hpre hX hc hi b hev hk hub hcl
  obtain ⟨-, -, rfl⟩ := init_of_site hc (V5.Frame.lt_of_get hX he) he
  exact table_init_first hpre hX hc he (fun i pc' n' hi' => init_unique hX hc hi he hi')
    (fun s hs hnon => record_issuer hX htm hi hu hs hnon) r hr

/-! ### The protocols' barriers -/

theorem count_ring {b : FBar} (h : b.ring) : b.count = 1 := by
  cases b <;> simp_all [FBar.ring, FBar.count]

/-- The users of a ring barrier are of its cluster. -/
theorem ring_users (hX : Consistent L kernel asms mem0 X) (ht : RingFacts L X) {b : FBar}
    (hb : b.ring) (cta : Nat) : Users L X (b.loc L cta) where
  arrive hg he := by
    obtain ⟨-, rfl, -⟩ := ht.arrive hg he hb
    rfl
  wait hg he := by
    obtain ⟨rfl, -⟩ := ht.poll hg he hb
    rfl
  tensor he hm := by
    obtain ⟨-, hc, -⟩ := ht.issue (V5.Frame.lt_of_get hX he) he hm hb
    show ctaOf L _ / 2 = cta / 2
    rw [hc, pairBase]
    omega

/-- **`RingInit`**: every ring barrier is initialized first, once, with count one. -/
theorem ringInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (ht : RingFacts L X) :
    ∀ cta (b : FBar), b.ring → PairTmaRing.InitFirst X (b.loc L cta) 1 := by
  intro cta b hb
  rw [← count_ring hb]
  exact init_first hpre hX hc htm hi b cta (ring_users hX ht hb cta)

/-- **`StatsInit`**: every credit barrier is initialized first, once, with count 128. -/
theorem statsInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (hs : StatsFacts L X) :
    ∀ c st, st < 2 → PairTmaRing.InitFirst X (statsBar L c st) 128 := by
  intro c st hst
  refine init_first hpre hX hc htm hi (.stats ⟨st, hst⟩) c ⟨fun hg he => ?_, fun hg he => ?_,
    fun he hm => absurd hm (hs.credit_tensor hst he)⟩
  · obtain ⟨-, -, rfl, -⟩ := hs.credit_arrive hg hst he
    rfl
  · obtain ⟨-, -, rfl, -⟩ := hs.credit_poll hg hst he
    rfl

/-- **`OutputInit`**: every staged barrier (count 128) and free barrier (count 32) is
initialized first, once. -/
theorem outputInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (ho : OutputFacts L X) :
    ∀ c st, st < 2 → PairTmaRing.InitFirst X (stagedBar L c st) 128 ∧
      PairTmaRing.InitFirst X (freeBar L c st) 32 := by
  intro c st hst
  refine ⟨init_first hpre hX hc htm hi (.oStaged ⟨st, hst⟩) c ⟨fun hg he => ?_,
    fun hg he => ?_, fun he hm => absurd hm (ho.stage_tensor hst he).1⟩,
    init_first hpre hX hc htm hi (.oFree ⟨st, hst⟩) c ⟨fun hg he => ?_, fun hg he => ?_,
    fun he hm => absurd hm (ho.stage_tensor hst he).2⟩⟩
  · obtain ⟨-, -, rfl, -⟩ := ho.staged_arrive hg hst he
    rfl
  · obtain ⟨-, rfl, -⟩ := ho.staged_poll hg hst he
    rfl
  · obtain ⟨-, rfl, -⟩ := ho.free_arrive hg hst he
    rfl
  · obtain ⟨-, -, rfl, -⟩ := ho.free_poll hg hst he
    rfl

/-- **`PReadyInit`**: every P-ready object is initialized first, once, with count 512. -/
theorem pReadyInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (hp : PReadyFacts L X) :
    ∀ c st, leadCta c = c → st < 2 → PairTmaRing.InitFirst X (pReadyBar L c st) 512 := by
  intro c st _ hst
  refine init_first hpre hX hc htm hi (.pReady ⟨st, hst⟩) c ⟨fun hg he => ?_, fun hg he => ?_,
    fun he hm => absurd hm (hp.p_tensor hst he)⟩
  · obtain ⟨hl, -⟩ := hp.p_arrive hg hst he
    show _ = c / 2
    rw [← hl, leadCta]
    omega
  · obtain ⟨rfl, -⟩ := hp.p_poll hg hst he
    rfl

/-- **`SFullInit`**: every S-full object is initialized first, once, with count one. -/
theorem sFullInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (hs : SFullFacts L X) :
    ∀ c st, st < 2 → PairTmaRing.InitFirst X (sFullBar L c st) 1 := by
  intro c st hst
  refine init_first hpre hX hc htm hi (.sFull ⟨st, hst⟩) c ⟨fun _ he => absurd he
    (hs.s_arrive hst), fun hg he => ?_, fun he hm => absurd hm (hs.s_tensor hst he)⟩
  obtain ⟨rfl, -⟩ := hs.s_poll hg hst he
  rfl

/-- **`OFullInit`**: every O-full object is initialized first, once, with count one. -/
theorem oFullInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (ho : OFullFacts L X) :
    ∀ c st, st < 2 → PairTmaRing.InitFirst X (oFullBar L c st) 1 := by
  intro c st hst
  refine init_first hpre hX hc htm hi (.oFull ⟨st, hst⟩) c ⟨fun _ he => absurd he
    (ho.o_arrive hst), fun hg he => ?_, fun he hm => absurd hm (ho.o_tensor hst he)⟩
  obtain ⟨rfl, -⟩ := ho.o_poll hg hst he
  rfl

/-- The handshake barrier's users are of its cluster. -/
theorem dealloc_users (htm : TmemFacts L X) (cta : Nat) : Users L X (FBar.loc L cta .dealloc) where
  arrive hg he := by
    obtain ⟨-, hp, -⟩ := htm.hs_arrive hg he rfl
    show _ = cta / 2
    rw [hp, pairCta]
    omega
  wait hg he := by
    obtain ⟨-, rfl, -⟩ := htm.hs_wait hg he rfl
    rfl
  tensor he hm := absurd hm (htm.hs_tensor he)

/-- **The handshake barrier is initialized first, once, with count 32.** -/
theorem deallocInit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hc : ClusterFacts L X) (htm : TmemFacts L X) (hi : InitFacts L X) (cta : Nat) :
    PairTmaRing.InitFirst X (FBar.loc L cta .dealloc) 32 :=
  init_first hpre hX hc htm hi .dealloc cta (dealloc_users htm cta)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.InitFirst

/-! # The Tensor Memory allocation of a CTA pair

Warp 12 of each CTA of a cluster makes the pair's resource operations: it allocates all 512
columns, relinquishes its permit and deallocates, in that order (`TmemFacts.event`,
`warpOps`). From the library's pair protocol (`Lemmas/Hw/Tmem/PairProtocol`):

* **TmemBase0.** Every allocation a CTA's history records is of all 512 columns at column 0
  (`base0`): it is the history's first record, and an empty allocator places 512 columns only
  at column 0. The address lane 0 stores after its allocation is therefore 0 (`store_zero`), and
  a read of the base word that returns that store's bytes reads 0 (`read_zero`).
* **The pair facts of warp 12** (`pairFacts`): a deallocation frees the column its thread read
  from the base word (`TmemFacts.dealloc_base`), which is 0 (`dealloc_zero`), the column of
  every recorded allocation; a thread of warp 12 exits after its three operations.
* **ResourceOk** (`resource_ok`): no CTA's allocator history faults or leaves an allocation live
  (`Tmem.Pair.no_resource_unsafe`, `Tmem.Pair.no_release_unsafe`).

That a read of the base word returns lane 0's store (`BaseRead`) is a fact of the memory model
and the barrier `bar.sync 2` between the store and the reads, outside the thread layer; it is a
premise here. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.TmemAlloc
open PTX PTX.Proof Tmem.Pair PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The resource operations are warp 12's.** -/
theorem warpOps (hpre : Pre P L mem0) (ht : TmemFacts L X) : TmemWarpOps L X 12 where
  cluster := hpre.cluster
  launch := hpre.oneDimLaunch
  warp_lt := by rw [hpre.block]; decide
  event hg he := by
    obtain ⟨h1, h2, h3, -⟩ := ht.event hg he
    exact ⟨h1, h2, h3⟩

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) (ht : TmemFacts L X)
include hpre hX ht

/-- The address lane 0 of warp 12 stores right after its allocation is 0. -/
theorem store_zero {cta j pca pcw n : Nat} {grp : CtaGroup} {dst : Option Loc} {wa : Acc}
    {wbs : List Byte}
    (hal : X.get (lane0 L cta, j) = some ⟨pca, .tc (.resource grp dst (.alloc n))⟩)
    (hw : X.get (lane0 L cta, j + 1) = some ⟨pcw, .wr wa wbs⟩) : wbs = (b32 0).toBytes := by
  have hto := warpOps hpre ht
  have hlen : j + 1 < (X.tr (lane0 L cta)).length := len_of_get hw
  obtain ⟨r, hr, hwi, hz⟩ := alloc_recorded hX hto (cta := cta)
    (hX.tmemPairBlocking.covered ⟨pca, _, _, _, hal, trivial⟩ hlen)
  obtain ⟨base, hwa⟩ : ∃ base, r.action = .alloc n base := by
    obtain ⟨-, -, -, hreq, -⟩ := record_info hX hto hr
    have hev := ((hX.tmemPair.1 _).1 r hr).2.2.2.2.1 0
    rw [hwi, hal] at hev
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hev
    exact Tmem.Action.request_eq_alloc (hreq.trans hev.2.2.2.symm)
  have h0 := hz _ _ hwa
  subst h0
  exact hX.tmemPairResult _ _ _ _ _ hal _ r 0 hr hwi hwa _ _ _ hw

/-- A read of the base word by warp 12 returns the 32-bit value 0. -/
theorem read_zero (hbr : BaseRead L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (hk : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hloc : a.loc = baseLoc L (ctaOf L g))
    (hsz : a.size = 4) (hw : warpOf L g = 12) :
    bs = (b32 0).toBytes.map some := by
  obtain ⟨j, pca, grp, dst, n, pcw, wa, wbs, hal, hwr, rfl⟩ :=
    hbr (V5.Frame.lt_of_get hX hk) hk hloc hsz hw
  rw [store_zero hpre hX ht hal hwr]

/-- A deallocation frees column 0. -/
theorem dealloc_zero (hbr : BaseRead L X) {g k pc a n : Nat} {grp : CtaGroup} {dst : Option Loc}
    (hk : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩) : a = 0 := by
  have hg := V5.Frame.lt_of_get hX hk
  obtain ⟨hw, -⟩ := ht.event hg hk
  obtain ⟨j, -, pcr, ra, bs, hrd, hloc, hsz, hcol⟩ := ht.dealloc_base hg hk
  rw [hcol 0 (read_zero hpre hX ht hbr hrd hloc hsz hw)]
  rfl

/-- **The Tensor Memory pair facts of warp 12.** -/
theorem pairFacts (hbr : BaseRead L X) : TmemPairFacts L X 12 where
  toTmemWarpOps := warpOps hpre ht
  dealloc _ hk r hr col hra := by
    rw [dealloc_zero hpre hX ht hbr hk, (alloc_zero hX (warpOps hpre ht) hr _ _ hra).2]
    rfl
  exit hg hw hk := ht.exit hg hw hk

/-- **ResourceOk**: no CTA's allocator history faults or records an allocation after a release,
and none leaves an allocation live once every thread has exited and every operation completed. -/
theorem resource_ok (hbr : BaseRead L X) : ¬ ResourceUnsafe L X ∧ ¬ ReleaseUnsafe L X :=
  have hp := pairFacts hpre hX ht hbr
  ⟨no_resource_unsafe hX hp, no_release_unsafe hX hp⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.TmemAlloc
