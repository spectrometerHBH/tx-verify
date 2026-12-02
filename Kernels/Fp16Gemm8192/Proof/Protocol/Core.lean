-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Kernel.ExitChain
public import Lemmas.Hw.MBarrier.MBarrierInitOrder
public import Lemmas.Exec.Order.ElectOrdinal
public import Lemmas.Protocol.ClusterTrace
public import Lemmas.Protocol.MbarInit
public import Lemmas.Protocol.ObjectSource
public import Lemmas.Protocol.PollPhase
public import Lemmas.Protocol.Region

public section

/-! # The records of the ring objects -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An event's index is within its thread's trace. -/
theorem idx_le {g k : Nat} {e : Event} (he : X.get (g, k) = some e) : k ≤ (X.tr g).length :=
  (List.getElem?_eq_some_iff.mp he).1.le

/-- The state a thread's wait fires from, in a tracked execution. -/
theorem wait_role (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g k : Nat}
    {e : Event}
    (hg : g < L.threads) (he : X.get (g, k) = some e) {m : Loc} {p : Nat} {ok acq : Bool}
    {sc : MbarScope} (hk : e.kind = .wait m p ok acq sc) :
    ∃ r, Frame.stateAt (code L) X g k = some (some (.inr r)) ∧ roleWarp (g % L.block / 32) r := by
  obtain ⟨τ, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by rintro pc f rfl; cases hk)
  cases τ with
  | inl q => exact (ht.prologue_no_wait hg he hσ _ _ _ _ _ hk).elim
  | inr r => exact ⟨r, hσ, ht.role_warp hg (List.getElem?_eq_some_iff.mp he).1.le hσ⟩

/-- Two threads of one warp of a CTA, in roles with the same election site, that use
mbarriers are one: only the warp's elected lane goes on. -/
theorem elected_unique (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {g h j k pc : Nat} {e f : Event} {r r' : Prologue.Role} (hcta : g / L.block = h / L.block)
    (hw : g % L.block / 32 = h % L.block / 32) (he : X.get (g, j) = some e)
    (hf : X.get (h, k) = some f) (hσ : Frame.stateAt (code L) X g j = some (some (.inr r)))
    (hσ' : Frame.stateAt (code L) X h k = some (some (.inr r'))) (hpc : r.electPc = some pc)
    (hpc' : r'.electPc = some pc) (hke : ObjectKind e.kind) (hkf : ObjectKind f.kind) :
    g = h := by
  have hg := Frame.lt_of_get hX he
  have hh := Frame.lt_of_get hX hf
  obtain ⟨j1, i1, l1, -, hE1, hl1⟩ := ht.elected hg he hσ hpc hke
  obtain ⟨j2, i2, l2, -, hE2, hl2⟩ := ht.elected hh hf hσ' hpc' hkf
  exact selected_elect_thread_unique hX.elect hE1 hE2 ⟨⟨hg, hh, hcta⟩, hw⟩ hl1 hl2

/-- Two threads of one MMA warp of a CTA that poll are one. -/
theorem mma_unique (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g h j k : Nat}
    {e f : Event} (hcta : g / L.block = h / L.block)
    (hw : g % L.block / 32 = h % L.block / 32) (hwg : g % L.block / 32 = 8 ∨ g % L.block / 32 = 9)
    (he : X.get (g, j) = some e) (hf : X.get (h, k) = some f) {m m' : Loc} {p p' : Nat}
    {ok ok' acq acq' : Bool} {sc sc' : MbarScope} (hke : e.kind = .wait m p ok acq sc)
    (hkf : f.kind = .wait m' p' ok' acq' sc') : g = h := by
  have mma : ∀ {x i : Nat} {ev : Event} {mb : Loc} {q : Nat} {o a' : Bool} {c : MbarScope},
      x < L.threads → (x % L.block / 32 = 8 ∨ x % L.block / 32 = 9) →
      X.get (x, i) = some ev → ev.kind = .wait mb q o a' c →
      ∃ mm, Frame.stateAt (code L) X x i = some (some (.inr (.mma mm))) := by
    intro x i ev mb q o a' c hx hw' hev hk
    obtain ⟨r, hσ, hr⟩ := wait_role hX ht hx hev hk
    cases r with
    | mma mm => exact ⟨mm, hσ⟩
    | loader l => simp only [roleWarp] at hr; omega
    | sched sd => simp only [roleWarp] at hr; omega
    | cons c => simp only [roleWarp] at hr; omega
  obtain ⟨m1, h1⟩ := mma (Frame.lt_of_get hX he) hwg he hke
  obtain ⟨m2, h2⟩ := mma (Frame.lt_of_get hX hf) (hw ▸ hwg) hf hkf
  exact elected_unique hX ht hcta hw he hf h1 h2 rfl rfl (by rw [hke]; trivial)
    (by rw [hkf]; trivial)

/-- No thread issues `cp.async.mbarrier.arrive`: the instruction at no site of the code is one. -/
theorem no_asyncArrive (hX : Consistent L kernel Prod mem0 X)
    (_ht : ThreadFacts L X) {g k pc : Nat} {m : Loc} {noinc : Bool}
    (he : X.get (g, k) = some ⟨pc, .asyncArrive m noinc⟩) : False :=
  not_event_of_code hX (bad := fun c => c == .asyncArrive)
    (pred := fun k => ∃ m noinc, k = .asyncArrive m noinc) (by decide +kernel)
    (fun _ ⟨_, _, h⟩ => by cases h)
    (fun c k hc ⟨_, _, hk⟩ => by rw [hk] at hc; cases c <;> simp [EventInClass] at hc ⊢)
    he ⟨m, noinc, rfl⟩

/-- No mbarrier record is a pending-count increment: only `cp.async.mbarrier.arrive` without
`.noinc` records one, and no thread issues it. -/
theorem no_increment (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {m : Loc}
    {r : Record Ref} (hr : r ∈ X.objects m) (ha : r.action = .increment) : False := by
  cases record_source hX.tma.2.2.1 hr with
  | increment _ he _ => exact no_asyncArrive hX ht he
  | init _ _ ha' | inval _ _ ha' | arrive _ _ ha' | wait _ _ ha' | tensor _ _ _ ha'
  | arriveOn _ _ _ _ ha' | bulk _ _ _ _ ha' | commit _ _ _ ha' | clc _ _ _ _ ha' =>
    rw [ha] at ha'; cases ha'

/-- No mbarrier history counts a pending-count increment (`no_increment`). -/
theorem incrementsBefore_zero (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (m : Loc) : incrementsBefore (X.objects m) (X.objects m).length = 0 :=
  incrementsBefore_length_of _ fun _ hr ha => no_increment hX ht hr ha

/-- Each kind of use of a ring barrier is by a role. -/
theorem Bar.role_of {L : Launch} {g : Nat} {d : ThreadD} {b : Bar}
    (h : b.pollBy L g d ∨ b.arriveBy L g d ∨ b.commitBy d ∨ b.copyBy d) : ∃ r, d = .inr r := by
  obtain ⟨rg, s, f⟩ := b
  cases rg <;> cases f <;> simp only [Bar.pollBy, Bar.arriveBy, Bar.commitBy, Bar.copyBy] at h <;>
    aesop

/-- A cancellation request completing on ring barrier `b` in CTA `cta` is one that the
barrier's table allows, completing on `b` in the requester's CTA and its cluster's targets. -/
theorem clc_source (ht : ThreadFacts L X) {g j : Nat} {e : Event} {d : ThreadD}
    (hg : g < L.threads) (he : X.get (g, j) = some e)
    (hσ : Frame.stateAt (code L) X g j = some (some d))
    {sp : Clc.Spec} {tg : List Nat} (hk : e.kind = .clcIssue sp tg) {b : Bar} {cta c : Nat}
    (hm : b.loc L cta = { sp.mbar with cta := c }) (hb : b.Valid) (htg : c ∈ tg) :
    b.clcBy L g d ∧ sp.mbar = b.loc L (g / L.block) ∧ cta = c ∧ c / 2 = g / L.block / 2 := by
  obtain ⟨b', hb', hby, hmb, -, hcl⟩ := (ht.ring_event hg he hσ).clc _ _ hk
  have h' : ({ sp.mbar with cta := c } : Loc) = b'.loc L c := by rw [hmb]; rfl
  obtain ⟨rfl, hcc⟩ := Bar.loc_inj hb hb' (hm.trans h')
  exact ⟨hby, hmb, hcc, hcl c htg⟩

/-- The issuing event of a record of a ring barrier that is not its initialization is a role
event of the barrier's cluster. -/
theorem issuer_role (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {b : Bar}
    {cta : Nat} (hb : b.Valid) {r : Record Ref} (hr : r ∈ X.objects (b.loc L cta))
    (hnoninit : ∀ n, r.action ≠ .init n) :
    ∃ g j ev role, r.id.issuer = (g, j) ∧ g < L.threads ∧ X.get (g, j) = some ev ∧
      Frame.stateAt (code L) X g j = some (some (.inr role)) ∧ cta / 2 = g / L.block / 2 := by
  have role : ∀ {g j : Nat} {ev : Event} {d : ThreadD}, g < L.threads → X.get (g, j) = some ev →
      Frame.stateAt (code L) X g j = some (some d) →
      (b.pollBy L g d ∨ b.arriveBy L g d ∨ b.commitBy d ∨ b.copyBy d) → cta / 2 = g / L.block / 2 →
      ∃ g' j' ev role, (g, j) = (g', j') ∧ g' < L.threads ∧ X.get (g', j') = some ev ∧
        Frame.stateAt (code L) X g' j' = some (some (.inr role)) ∧ cta / 2 = g' / L.block / 2 := by
    intro g j ev d hg he hσ hby hc
    obtain ⟨r, rfl⟩ := Bar.role_of hby
    exact ⟨g, j, ev, r, rfl, hg, he, hσ, hc⟩
  cases record_source hX.tma.2.2.1 hr with
  | inval _ he _ => exact (no_inval hX ht ⟨_, he⟩).elim
  | init hid he ha => exact absurd ha (hnoninit _)
  | increment _ he _ => exact (no_asyncArrive hX ht he).elim
  | @arriveOn i _ _ _ _ he _ _ _ => exact (no_asyncArrive hX ht (g := i.1) (k := i.2) he).elim
  | @arrive g j pc tx c rel sc hid he ha =>
    have hg := Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨hby, rfl, -, -⟩ := (ht.ring_event hg he hσ).arrive _ _ _ _ _ _ rfl hb
    rw [hid]
    exact role hg he hσ (.inr (.inl hby)) (by simp only [Bar.arriveCta]; split <;> omega)
  | @wait g j pc p ok acq sc hid he ha =>
    have hg := Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨hby, rfl⟩ := (ht.ring_event hg he hσ).wait _ _ _ _ _ _ rfl hb
    rw [hid]
    exact role hg he hσ (.inl hby) rfl
  | @tensor i pc a sp hid he hm ha =>
    obtain ⟨g, j⟩ := i
    have hg := Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨hby, rfl, -⟩ := (ht.ring_event hg he hσ).tensor _ _ _ _ rfl hm hb
    rw [hid]
    exact role hg he hσ (.inr (.inr (.inr hby))) (by omega)
  | @bulk i pc src hid he =>
    obtain ⟨g, j⟩ := i
    have hg := Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    exact absurd rfl ((ht.ring_event hg he hσ).copy src)
  | @commit i pc sp rank hid he htg ha =>
    obtain ⟨g, j⟩ := i
    have hg := Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨hby, hev, hrank, rfl, -⟩ := (ht.ring_event hg he hσ).commit _ _ _ _ rfl htg hb
    rw [hid]
    exact role hg he hσ (.inr (.inr (.inl hby))) (by omega)
  | @clc i pc sp tg c hid he hm htg hca =>
    obtain ⟨g, j⟩ := i
    have hg := Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨hby, -, rfl, hcl⟩ := clc_source ht hg he hσ rfl hm hb htg
    obtain ⟨sd, rfl⟩ : ∃ sd, d = .inr (.sched sd) := by
      obtain ⟨rg, s, f⟩ := b
      cases rg <;> cases f <;> simp only [Bar.clcBy] at hby
      exact hby.1
    rw [hid]
    exact ⟨g, j, _, _, rfl, hg, he, hσ, hcl⟩

/-- CTA thread 0 initializes every ring barrier, at the event its offset gives, with its count
(`RingEvent.init`): the initializer map of the barrier table. -/
theorem init_sites (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    Bar.table.InitSites L X (Bar.init L) := by
  rintro b cta ⟨g, j⟩ pc n hb he
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨h0, hcta, hj, hc⟩ := (ht.ring_event hg he hσ).init _ _ _ rfl hb
  have hg0 : g = cta * L.block := by
    rw [hcta]
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)).symm
  subst hg0 hj
  exact ⟨rfl, hc⟩

/-- An initialization record of a ring barrier is its CTA thread 0's initialization, with the
barrier's count. -/
theorem init_source (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {b : Bar}
    {cta : Nat} (hb : b.Valid) {s : Record Ref} (hs : s ∈ X.objects (b.loc L cta)) {n : Nat}
    (ha : s.action = .init n) :
    s.id = .thread (cta * L.block, b.initIndex) ∧ n = b.count ∧
      ∃ pc, X.get (cta * L.block, b.initIndex) = some ⟨pc, .mbInit (b.loc L cta) n⟩ :=
  BarTable.init_source (T := Bar.table) hX (init_sites hX ht) hb hs ha

/-- The first record of a ring barrier that has any record is its CTA thread 0's successful
initialization: the initialization is published to the issuer of every other record
(`ThreadFacts.ring_initialized`). -/
theorem first_record (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {b : Bar} {cta : Nat} (hb : b.Valid) {r : Record Ref}
    (hr : r ∈ X.objects (b.loc L cta)) :
    ∃ r0, (X.objects (b.loc L cta))[0]? = some r0 ∧
      r0.id = .thread (cta * L.block, b.initIndex) ∧
      r0.action = .init b.count ∧ r0.fault = none := by
  have hcl := hpre.cluster
  refine BarTable.first_record (T := Bar.table) hX (init_sites hX ht) hb (fun s hs hnon => ?_) hr
  obtain ⟨g, j, ev, role, hiss, hg, he, hσ, hc⟩ := issuer_role hX ht hb hs hnon
  have hcta : cta < L.grid := by
    have := cta_lt hpre hg
    have := hpre.grid
    have := hpre.block
    omega
  obtain ⟨pc, hget, hp⟩ := ht.ring_initialized hg he hσ hb hcta
    (by rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre]; exact hc)
  exact ⟨⟨pc, hget⟩, hiss ▸ hp⟩

/-- How a record of ring barrier `b` in CTA `cta` arises: CTA thread 0's initialization, a
poll, an arrival, a copy completion or a cancellation response of a thread that the barrier's
table allows, or the notification of an allowed thread's commit. -/
inductive BarSource (L : Launch) (X : Execution) (b : Bar) (cta : Nat) (r : Record Ref) : Prop
  | init {n : Nat} (ha : r.action = .init n) (hn : n = b.count)
      (hid : r.id = .thread (cta * L.block, b.initIndex))
  | poll {g j pc p : Nat} {ok acq : Bool} {sc : MbarScope} {d : ThreadD}
      (hid : r.id = .thread (g, j))
      (he : X.get (g, j) = some ⟨pc, .wait (b.loc L cta) p ok acq sc⟩)
      (ha : r.action = .pollParity p ok) (hσ : Frame.stateAt (code L) X g j = some (some d))
      (hby : b.pollBy L g d) (hcta : cta = g / L.block)
  | arrive {g j pc : Nat} {rel : Bool} {sc : MbarScope} {d : ThreadD}
      (hid : r.id = .thread (g, j))
      (he : X.get (g, j) = some ⟨pc, .arrive (b.loc L cta) b.arriveTx 1 rel sc⟩)
      (ha : r.action = .arrive 1 b.arriveTx) (hσ : Frame.stateAt (code L) X g j = some (some d))
      (hby : b.arriveBy L g d) (hcta : cta = b.arriveCta L g)
  | copy {g j pc a : Nat} {sp : TensorCopy.Spec} {d : ThreadD}
      (hid : r.id = .async (g, j) (.notify .load))
      (he : X.get (g, j) = some ⟨pc, .tensorIssue a sp⟩) (hm : sp.mbar = b.loc L cta)
      (ha : r.action = .completeTx b.completeBytes)
      (hσ : Frame.stateAt (code L) X g j = some (some d))
      (hby : b.copyBy d) (hcta : cta = 2 * (g / L.block / 2))
  | notify {g j pc : Nat} {sp : TcCommit.Spec} {rank : Fin 16} {d : ThreadD}
      (hid : r.id = .async (g, j) (.tcNotify rank))
      (he : X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩)
      (ht : TcCommit.target sp rank = some (b.loc L cta)) (ha : r.action = .arrive 1 0)
      (hσ : Frame.stateAt (code L) X g j = some (some d)) (hby : b.commitBy d)
      (hlead : g / L.block % 2 = 0)
      (hrank : rank.val < 2) (hcta : cta = g / L.block + rank.val)
      (hmb : sp.mbar = b.loc L (g / L.block))
  | clc {g j pc c : Nat} {sp : Clc.Spec} {tg : List Nat} {d : ThreadD}
      (hid : r.id = .async (g, j) (.notify (.cta c)))
      (he : X.get (g, j) = some ⟨pc, .clcIssue sp tg⟩) (htg : c ∈ tg)
      (ha : r.action = .completeTx b.completeBytes)
      (hσ : Frame.stateAt (code L) X g j = some (some d))
      (hby : b.clcBy L g d) (hmb : sp.mbar = b.loc L (g / L.block)) (hcta : cta = c)
      (hcl : c / 2 = g / L.block / 2)

/-- Every record of a ring barrier arises as `BarSource` says. -/
theorem bar_source (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {b : Bar}
    {cta : Nat} (hb : b.Valid) {r : Record Ref} (hr : r ∈ X.objects (b.loc L cta)) :
    BarSource L X b cta r := by
  cases record_source hX.tma.2.2.1 hr with
  | inval _ he _ => exact (no_inval hX ht ⟨_, he⟩).elim
  | increment _ he _ => exact (no_asyncArrive hX ht he).elim
  | @arriveOn i _ _ _ _ he _ _ _ => exact (no_asyncArrive hX ht (g := i.1) (k := i.2) he).elim
  | @init g j pc n hid he ha =>
    obtain ⟨hid', hn, -⟩ := init_source hX ht hb hr ha
    exact .init ha hn hid'
  | @wait g j pc p ok acq sc hid he ha =>
    have hg := Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨hby, hcta⟩ := (ht.ring_event hg he hσ).wait _ _ _ _ _ _ rfl hb
    exact .poll hid he ha hσ hby hcta
  | @arrive g j pc tx c rel sc hid he ha =>
    have hg := Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨hby, hcta, rfl, rfl⟩ := (ht.ring_event hg he hσ).arrive _ _ _ _ _ _ rfl hb
    exact .arrive hid he ha hσ hby hcta
  | @tensor i pc a sp hid he hm ha =>
    obtain ⟨g, j⟩ := i
    have hg := Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨hby, hcta, hbytes⟩ := (ht.ring_event hg he hσ).tensor _ _ _ _ rfl hm hb
    exact .copy hid he hm (by rw [ha, hbytes]) hσ hby hcta
  | @bulk i pc src hid he =>
    obtain ⟨g, j⟩ := i
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    exact absurd rfl ((ht.ring_event (Frame.lt_of_get hX he) he hσ).copy src)
  | @commit i pc sp rank hid he htg ha =>
    obtain ⟨g, j⟩ := i
    have hg := Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨hby, hlead, hrank, hcta, hmb⟩ := (ht.ring_event hg he hσ).commit _ _ _ _ rfl htg hb
    exact .notify hid he htg ha hσ hby hlead hrank hcta hmb
  | @clc i pc sp tg c hid he hm htg hca =>
    obtain ⟨g, j⟩ := i
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨hby, hmb, hcta, hcl⟩ := clc_source ht (Frame.lt_of_get hX he) he hσ rfl hm hb htg
    have hbytes : b.completeBytes = 16 := by
      obtain ⟨rg, s, f⟩ := b
      cases rg <;> cases f <;> simp only [Bar.clcBy] at hby
      rfl
    exact .clc hid he htg (by rw [hca, hbytes]) hσ hby hmb hcta hcl
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The elected lane of a warp -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
/-- A lane with an election event has an elected lane in its warp: the lane named by the
instance's leader, whose election of the instance is a need of the returned election (DEP-ORDER)
and returns the same leader (`ElectOk`). -/
theorem elected_of_elect {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {h j pc mask inst leader : Nat}
    (hel : X.Elect (h, j) pc mask inst leader) :
    ∃ h' j', h' < L.threads ∧ SameWarp L h h' ∧ X.Elect (h', j') pc mask inst (laneOf L h') := by
  obtain ⟨hh, -, hmem⟩ := hX.elect.1 _ _ _ _ _ hel
  obtain ⟨x, -, k, pc', ld', rfl, hget⟩ := elect_ready hX hel _ (elect_need_mem hel hmem)
  have hE' : X.Elect (warpLane L h leader, k) pc' mask inst ld' := hget
  obtain ⟨hh', -, -⟩ := hX.elect.1 _ _ _ _ _ hE'
  have hb := hpre.block
  have hl := hmem.1
  have hsw : SameWarp L h (warpLane L h leader) := by
    simp only [warpLane, laneOf] at hh' ⊢
    refine ⟨⟨hh, hh', ?_⟩, ?_⟩ <;> rw [hb] <;> omega
  have hlane : laneOf L (warpLane L h leader) = leader := by
    simp only [warpLane, laneOf]
    rw [hb]
    omega
  obtain ⟨rfl, -, rfl, -⟩ := hX.elect.2.1 _ _ _ _ _ _ _ _ _ hel hE' hsw
  exact ⟨_, k, hh', hsw, by rw [hlane]; exact hE'⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The exit order -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.ClusterPhase PTX.ClusterTrace
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
theorem clArrives_eq_countP (es : List Event) :
    clArrives es = es.countP ClusterTrace.isArr := rfl

/-- The exit wait of a trace prefix: its index lies before the prefix's end, and the thread
had exactly two cluster arrivals before it. -/
theorem exit_wait_of {T : List Event} {k : Nat} (h : ExitWaited (T.take k)) :
    ∃ j pc al, j < k ∧ T[j]? = some ⟨pc, .cluster (.wait al)⟩ ∧
      (T.take j).countP ClusterTrace.isArr = 2 := by
  obtain ⟨j, pc, al, hj, hc⟩ := h
  have hlen := (List.getElem?_eq_some_iff.mp hj).1
  simp only [List.length_take] at hlen
  have hjk : j < k := by omega
  refine ⟨j, pc, al, hjk, ?_, ?_⟩
  · rw [List.getElem?_take_of_lt hjk] at hj
    exact hj
  · have h1 : (T.take k).take j = T.take j := by
      rw [List.take_take, Nat.min_eq_left hjk.le]
    unfold clArrives at hc
    rw [h1] at hc
    exact hc

/-- An event that is not a cluster arrival is not counted as one. -/
theorem isArr_false_of_not {ev : Event} (hnot : ∀ rel al, ev.kind ≠ .cluster (.arrive rel al)) :
    ClusterTrace.isArr ev = false := by
  cases h : ClusterTrace.isArr ev with
  | false => rfl
  | true =>
    obtain ⟨rel, al, hk⟩ := ClusterTrace.isArr_kind h
    exact absurd hk (hnot rel al)

/-- A cluster arrival event of a thread releases. -/
theorem arrival_release {e : EvId} {pc : Nat} {rel al : Bool} (ht : ThreadFacts L X)
    (hX : Consistent L kernel Prod mem0 X)
    (hget : X.get e = some ⟨pc, .cluster (.arrive rel al)⟩) : rel = true := by
  have hg : e.1 < L.threads := Frame.lt_of_get hX (g := e.1) (k := e.2) hget
  obtain ⟨d, hd⟩ := Frame.event_state ht.sound hX ht.tracked hget nofun
  exact ((ht.cluster (g := e.1) (k := e.2) hg hget hd).2.1 rel al rfl).1

/-- An event of a thread with at most one cluster arrival up to it is before the thread's second
arrival. -/
theorem lt_of_second {e y z : EvId} {evY evZ : Event} (hy : X.get y = some evY)
    (hz : X.get z = some evZ) (hthY : y.1 = e.1) (hthZ : z.1 = e.1)
    (hYa : ClusterTrace.isArr evY = true) (hZa : ClusterTrace.isArr evZ = true) (hzy : z.2 < y.2)
    (hcount : ((X.tr e.1).take (e.2 + 1)).countP ClusterTrace.isArr ≤ 1) : e.2 < y.2 := by
  have hY' : (X.tr e.1)[y.2]? = some evY := by rw [← hthY]; exact hy
  have hZ' : (X.tr e.1)[z.2]? = some evZ := by rw [← hthZ]; exact hz
  by_contra hle
  have h1 := ClusterTrace.countP_take_lt (p := ClusterTrace.isArr) hzy hZ' hZa
  have h2 := ClusterTrace.countP_take_succ_of hY' hYa
  have h3 := ClusterTrace.countP_take_mono (xs := X.tr e.1) (p := ClusterTrace.isArr)
    (show y.2 + 1 ≤ e.2 + 1 by omega)
  omega

/-- **The exit arrival and wait, past an exit wait.** For an event `e` of a thread with at most one
cluster arrival up to it and an event `f` of its cluster made past its thread's exit wait: a release
arrival of `e`'s thread after `e` and the exit wait of `f`'s thread before `f` belong to one phase.
-/
theorem exitWaited_arrival (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {e f : EvId} {evf : Event}
    (hcount_e : ((X.tr e.1).take (e.2 + 1)).countP ClusterTrace.isArr ≤ 1)
    (hf : X.get f = some evf) (hEWf : ExitWaited ((X.tr f.1).take f.2))
    (hsame : SameCluster L e.1 f.1) :
    ∃ (y : EvId) (j : Nat), y.1 = e.1 ∧ e.2 < y.2 ∧
      ClusterBarrier.ArrivalOf L.block L.clusterSize.val
        (X.clusters (L.clusterOfCta (f.1 / L.block))) y 1 true ∧
      ClusterBarrier.WaitOf L.block L.clusterSize.val
        (X.clusters (L.clusterOfCta (f.1 / L.block))) (f.1, j) 1 ∧
      (∃ pc al, X.get (f.1, j) = some ⟨pc, .cluster (.wait al)⟩) ∧
      j < f.2 ∧ f.2 < (X.tr f.1).length := by
  have hfx : f.2 < (X.tr f.1).length := len_of_get hf
  have hone := hpre.oneDimLaunch.1
  have hsz : ∀ k, L.clusterSizeAt k = L.clusterSize.val := Launch.oneDim_clusterSizeAt hone
  have hcb := ClusterBlocking.of_consistent hX
  obtain ⟨j, pcj, alj, hjf, hwj, hcountj⟩ := exit_wait_of hEWf
  obtain ⟨c, hc⟩ : ∃ c, L.clusterOfCta (f.1 / L.block) = c := ⟨_, rfl⟩
  have hcE' : L.clusterOfCta (e.1 / L.block) = c := hsame.2.2.trans hc
  have hwget : X.get (f.1, j) = some ⟨pcj, .cluster (.wait alj)⟩ := hwj
  have hrecW : ClusterRecorded L X (f.1, j) :=
    hcb (f.1, j) pcj (.wait alj) hwget (by show j + 1 < (X.tr f.1).length; omega)
  obtain ⟨φ, i, s, t, cta, warp, lanes, lh, hi, hs, hwl, hφ, hp⟩ :=
    hX.cluster.waitOf_recorded hwget hrecW
  rw [hsz] at hs hp
  have hi' : (X.clusters c)[i]? = some (.wait cta warp lanes) := by
    rw [← hc]
    exact hi
  have hs' : ClusterBarrier.At L.block L.clusterSize.val (X.clusters c) i s := by
    rw [← hc]
    exact hs
  have hB : 0 < L.block := by
    rw [hpre.block]
    decide
  have hK : 0 < L.block * L.clusterSize.val := Nat.mul_pos hB L.clusterSize.pos
  -- the exit wait observes phase one
  have hφ1 : φ = 1 :=
    wait_phase_one hX.cluster hcb hX.object hc.symm hi' (by rw [hsz]; exact hs') hwl hφ
      (by rw [hsz]; exact hp) ⟨pcj, alj, hwget⟩ hcountj
  subst hφ1
  have hWait : ClusterBarrier.WaitOf L.block L.clusterSize.val (X.clusters c) (f.1, j) 1 :=
    ⟨i, s, t, cta, warp, lanes, lh, hi', hs', hwl, hφ, hp⟩
  -- the event's cluster coordinates
  have hsplit : e.1 = c * (L.block * L.clusterSize.val) + e.1 % (L.block * L.clusterSize.val) := by
    have := global_local_split L hone e.1
    rw [hcE'] at this
    exact this
  have hconc : ∃ (y : EvId) (pc : Nat) (al : Bool), y.1 = e.1 ∧ e.2 < y.2 ∧
      X.get y = some ⟨pc, .cluster (.arrive true al)⟩ ∧
      ClusterBarrier.ArrivalOf L.block L.clusterSize.val (X.clusters c) y 1 true := by
    by_cases hex : e.1 % (L.block * L.clusterSize.val) ∈ s.exited
    · -- the event's thread exited before the wait: its exit record is in the prefix
      have hs0 : ClusterBarrier.run L.block L.clusterSize.val {} ((X.clusters c).take i) =
          .done s := hs'
      rcases run_exited_source hs0 hex with h0 | ⟨xr, hxr⟩
      · simp at h0
      obtain ⟨qx, hqxi, hqx⟩ := exists_idx_of_mem_take hxr
      have hcl' : c < L.nclusters := by
        by_contra hn
        rw [hX.cluster.2.1 c (by omega)] at hi'
        simp at hi'
      have hsx := (hX.cluster.2.2 c hcl').2.1 _ (List.mem_of_getElem? hqx)
      obtain ⟨-, hxt0, pcx, hxget⟩ :
          e.1 % (L.block * L.clusterSize.val) < L.block * L.clusterSizeAt c ∧
            xr.1 = L.clusterStart c * L.block + e.1 % (L.block * L.clusterSize.val) ∧
            ∃ pc, X.get xr = some ⟨pc, .exit⟩ := hsx
      have hxt : xr.1 = c * (L.block * L.clusterSize.val) +
          e.1 % (L.block * L.clusterSize.val) := by
        rw [hxt0, Launch.oneDim_clusterStart hone, Nat.mul_assoc, Nat.mul_comm L.clusterSize.val]
      have hxget' : X.get (xr.1, xr.2) = some ⟨pcx, .exit⟩ := hxget
      have hthx : xr.1 < L.threads := Frame.lt_of_get hX hxget'
      obtain ⟨dx, hdx⟩ := Frame.event_state ht.sound hX ht.tracked hxget' nofun
      have hEWx := ((ht.cluster (g := xr.1) (k := xr.2) hthx hxget' hdx).2.2 rfl).2
      obtain ⟨j2, -, -, hj2, -, hcountx⟩ := exit_wait_of hEWx
      have hxM : xr.2 < (X.tr xr.1).length := len_of_get hxget'
      have hcount2 : 2 ≤ ((X.tr xr.1).take xr.2).countP ClusterTrace.isArr := by
        have := ClusterTrace.countP_take_mono (p := ClusterTrace.isArr) (xs := X.tr xr.1)
          (show j2 ≤ xr.2 by omega)
        omega
      have hxe : xr.1 = e.1 := by omega
      have hcx : c = L.clusterOfCta (xr.1 / L.block) := by
        rw [hxe, hcE']
      obtain ⟨a, rel, al, pca, ha1, ha2, hage, hA⟩ :=
        ClusterTrace.arrival_second hX.cluster hcb hX.object hcx hxM hcount2
      have hrel : rel = true := arrival_release ht hX hage
      subst hrel
      have hae : a.1 = e.1 := by omega
      obtain ⟨z, pcz, relz, alz, hz1, hz2, hzget⟩ :=
        ClusterTrace.prior_arrival hX.cluster hX.object hA
      have hlt : e.2 < a.2 :=
        lt_of_second hage hzget (by omega) (by omega)
          (ClusterTrace.isArr_of_kind rfl) (ClusterTrace.isArr_of_kind rfl) hz2 hcount_e
      exact ⟨a, pca, al, hae, hlt, hage, by rw [hsz] at hA; exact hA⟩
    · -- the event's thread is live at the wait: its phase-one arrival is recorded before it
      obtain ⟨y, rel0, hy1, hyA0⟩ := nth_arrival_before_wait hX.cluster hone hi' hs' hwl hφ hp
        (Nat.mod_lt _ hK) hex
      have hyA : ClusterBarrier.ArrivalOf L.block L.clusterSize.val (X.clusters c) y 1 rel0 := by
        have := hyA0.append (ys := (X.clusters c).drop i)
        rwa [List.take_append_drop] at this
      obtain ⟨pc0, al0, hget0⟩ := hX.cluster.arrival_present hyA
      have hrel0 : rel0 = true := arrival_release ht hX hget0
      subst hrel0
      have hy1' : y.1 = e.1 := by omega
      obtain ⟨z, pcz, relz, alz, hz1, hz2, hzget⟩ :=
        ClusterTrace.prior_arrival hX.cluster hX.object (by rw [hsz]; exact hyA)
      have hlt : e.2 < y.2 :=
        lt_of_second hget0 hzget (by omega) (by omega)
          (ClusterTrace.isArr_of_kind rfl) (ClusterTrace.isArr_of_kind rfl) hz2 hcount_e
      exact ⟨y, pc0, al0, hy1', hlt, hget0, hyA⟩
  obtain ⟨y, pc, al, hy1, hey, hyget, hyA⟩ := hconc
  rw [← hc] at hyA hWait
  exact ⟨y, j, hy1, hey, hyA, hWait, ⟨pcj, alj, hwget⟩, hjf, hfx⟩

/-- **The exit order, past an exit wait.** An event of a thread with at most one cluster arrival up
to it happens before every event of its cluster made past its thread's exit wait. -/
theorem exitWaited_order (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {e f : EvId} {evf : Event}
    (hcount_e : ((X.tr e.1).take (e.2 + 1)).countP ClusterTrace.isArr ≤ 1)
    (hf : X.get f = some evf) (hEWf : ExitWaited ((X.tr f.1).take f.2))
    (hsame : SameCluster L e.1 f.1) : baseCausality L X e f := by
  obtain ⟨y, j, hy1, hey, hyA, hWait, -, hjf, hfx⟩ :=
    exitWaited_arrival hpre hX ht hcount_e hf hEWf hsame
  exact baseCausality_of_arrival_wait hX.cluster hpre.oneDimLaunch.1 hsame hyA hy1 hey hWait rfl
    hjf hfx

/-- **The exit dependency, past an exit wait.** A successful poll of a thread with at most one
cluster arrival up to it precedes, in the dependency order, every event of its cluster made past
its thread's exit wait: the poll's return resumes the thread's exit arrival, which the exit wait
observes. -/
theorem exitWaited_enables (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {w f : EvId} {evf : Event} {pc q : Nat} {m : Loc} {acq : Bool}
    {sc : MbarScope} (hw : X.get w = some ⟨pc, .wait m q true acq sc⟩)
    (hcount_w : ((X.tr w.1).take (w.2 + 1)).countP ClusterTrace.isArr ≤ 1)
    (hf : X.get f = some evf) (hEWf : ExitWaited ((X.tr f.1).take f.2))
    (hsame : SameCluster L w.1 f.1) :
    Relation.TransGen (DepStep L kernel X) (.thread w, true) (.thread f, false) := by
  obtain ⟨y, j, hy1, hwy, hyA, hWait, ⟨pcj, alj, hwj⟩, hjf, hfx⟩ :=
    exitWaited_arrival hpre hX ht hcount_w hf hEWf hsame
  obtain ⟨apc, aal, hage⟩ := hX.cluster.arrival_present hyA
  have hyl : y.2 < (X.tr y.1).length := len_of_get hage
  obtain ⟨ex, hspin⟩ := ht.wait_spins (Frame.lt_of_get hX hw) hw
  have hres : Resumes kernel X w y := Resumes.of_spin hw hspin hy1.symm hwy hyl
  have hsz := Launch.oneDim_clusterSizeOf hpre.oneDimLaunch.1 (f.1 / L.block)
  exact depStep_of_arrival_wait hres hwj (by rw [hsz]; exact hyA) (by rw [hsz]; exact hWait) rfl
    hjf hfx

/-- **The exit order.** An event of a thread before its exit arrival, other than a cluster
arrival, happens before every exit in its cluster. -/
theorem exitOrder (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ExitOrder L X := by
  intro e f ev d pcf hev hd hcl hnot hf hsame
  have hg : e.1 < L.threads := Frame.lt_of_get hX hev
  have hh : f.1 < L.threads := Frame.lt_of_get hX hf
  obtain ⟨hcE, -, -⟩ := ht.cluster (g := e.1) (k := e.2) hg hev hd
  have hcount_e : ((X.tr e.1).take (e.2 + 1)).countP ClusterTrace.isArr ≤ 1 := by
    rw [ClusterTrace.countP_take_succ_not (show (X.tr e.1)[e.2]? = some ev from hev)
      (isArr_false_of_not hnot), ← clArrives_eq_countP, hcE]
    exact hcl
  obtain ⟨df, hdf⟩ := Frame.event_state ht.sound hX ht.tracked hf nofun
  exact exitWaited_order hpre hX ht hcount_e hf
    ((ht.cluster (g := f.1) (k := f.2) hh hf hdf).2.2 rfl).2 hsame

/-- **The exit dependency.** A successful poll of a thread before its exit arrival precedes, in
the dependency order, every exit in its cluster. -/
theorem exitEnables (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {w f : EvId} {d : ThreadD} {pc q pcf : Nat} {m : Loc} {acq : Bool}
    {sc : MbarScope} (hw : X.get w = some ⟨pc, .wait m q true acq sc⟩)
    (hd : Frame.stateAt (code L) X w.1 w.2 = some (some d)) (hcl : d.clPhase ≤ 1)
    (hf : X.get f = some ⟨pcf, .exit⟩) (hsame : SameCluster L w.1 f.1) :
    Relation.TransGen (DepStep L kernel X) (.thread w, true) (.thread f, false) := by
  have hg : w.1 < L.threads := Frame.lt_of_get hX hw
  have hh : f.1 < L.threads := Frame.lt_of_get hX hf
  obtain ⟨hcE, -, -⟩ := ht.cluster (g := w.1) (k := w.2) hg hw hd
  have hcount_w : ((X.tr w.1).take (w.2 + 1)).countP ClusterTrace.isArr ≤ 1 := by
    rw [ClusterTrace.countP_take_succ_not (show (X.tr w.1)[w.2]? = some _ from hw)
      (isArr_false_of_not (fun rel al h => by cases h)), ← clArrives_eq_countP, hcE]
    exact hcl
  obtain ⟨df, hdf⟩ := Frame.event_state ht.sound hX ht.tracked hf nofun
  exact exitWaited_enables hpre hX ht hw hcount_w hf
    ((ht.cluster (g := f.1) (k := f.2) hh hf hdf).2.2 rfl).2 hsame

/-! # Once a thread of a cluster has exited, every thread of it has made both arrivals -/
section ClusterExitAll
open PTX.ClusterPhase PTX.ClusterTrace
set_option linter.unusedSectionVars false
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A thread has at most two cluster arrivals on every prefix of its trace. -/
theorem clArrives_take_le (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g : Nat}
    (hg : g < L.threads) (k : Nat) :
    clArrives ((X.tr g).take k) ≤ 2 := by
  induction k with
  | zero => simp [clArrives]
  | succ k ih =>
    rw [clArrives_eq_countP] at ih ⊢
    cases hr : (X.tr g)[k]? with
    | none =>
      rw [List.take_add_one, hr]
      simpa using ih
    | some e =>
      by_cases ha : ClusterTrace.isArr e = true
      · obtain ⟨rel, al, hk⟩ := ClusterTrace.isArr_kind ha
        have hget : X.get (g, k) = some e := hr
        obtain ⟨d, hd⟩ :=
          Frame.event_state ht.sound hX ht.tracked hget (by rintro pc f rfl; cases hk)
        have hcl := ht.cluster (g := g) (k := k) hg hget hd
        have hcl' : clArrives ((X.tr g).take k) = d.clPhase := hcl.1
        have hle : d.clPhase ≤ 1 := (hcl.2.1 rel al hk).2
        rw [clArrives_eq_countP] at hcl'
        rw [ClusterTrace.countP_take_succ_of hr ha]
        omega
      · rw [ClusterTrace.countP_take_succ_not hr (by simpa using ha)]
        exact ih

/-- Two arrival records of a thread, at positions `a < b` of its trace, are two of its cluster
arrivals. -/
theorem two_of_arrivals {g a b : Nat} {ea eb : Event} (hab : a < b)
    (ha : (X.tr g)[a]? = some ea) (hb : (X.tr g)[b]? = some eb)
    (hpa : ClusterTrace.isArr ea = true) (hpb : ClusterTrace.isArr eb = true) :
    2 ≤ clArrives (X.tr g) := by
  rw [clArrives_eq_countP]
  have hlt : b < (X.tr g).length := (List.getElem?_eq_some_iff.mp hb).1
  have h1 := ClusterTrace.countP_take_lt (xs := X.tr g) (p := ClusterTrace.isArr) hab ha hpa
  have h2 := ClusterTrace.countP_take_succ_of hb hpb
  have h3 := ClusterTrace.countP_take_mono (xs := X.tr g) (p := ClusterTrace.isArr)
    (show b + 1 ≤ (X.tr g).length by omega)
  rw [List.take_length] at h3
  omega

/-- A completed exit wait of a thread gives every thread of its cluster two cluster arrivals. -/
theorem two_arrivals_of_wait (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {h j pcj : Nat} {alj : Bool}
    (hwget : X.get (h, j) = some ⟨pcj, .cluster (.wait alj)⟩) (hjl : j + 1 < (X.tr h).length)
    (hcountj : ((X.tr h).take j).countP ClusterTrace.isArr = 2)
    {g : Nat} (hsame : L.clusterOfCta (g / L.block) = L.clusterOfCta (h / L.block)) :
    2 ≤ clArrives (X.tr g) := by
  have hB : 0 < L.block := by
    rw [hpre.block]
    decide
  have hK : 0 < L.block * L.clusterSize.val := Nat.mul_pos hB L.clusterSize.pos
  have hone := hpre.oneDimLaunch.1
  have hsz : ∀ k, L.clusterSizeAt k = L.clusterSize.val := Launch.oneDim_clusterSizeAt hone
  have hcb := ClusterBlocking.of_consistent hX
  have hrecW : ClusterRecorded L X (h, j) :=
    hcb (h, j) pcj (.wait alj) hwget (by show j + 1 < (X.tr h).length; exact hjl)
  obtain ⟨φ, i, s, t, cta, warp, lanes, lh, hi, hs, hwl, hφ, hp⟩ :=
    hX.cluster.waitOf_recorded hwget hrecW
  rw [hsz] at hs hp
  obtain ⟨c, hc⟩ : ∃ c, L.clusterOfCta (h / L.block) = c := ⟨_, rfl⟩
  have hi' : (X.clusters c)[i]? = some (.wait cta warp lanes) := by
    rw [← hc]
    exact hi
  have hs' : ClusterBarrier.At L.block L.clusterSize.val (X.clusters c) i s := by
    rw [← hc]
    exact hs
  -- the exit wait observes phase one
  have hφ1 : φ = 1 :=
    wait_phase_one hX.cluster hcb hX.object hc.symm hi' (by rw [hsz]; exact hs') hwl hφ
      (by rw [hsz]; exact hp) ⟨pcj, alj, hwget⟩ hcountj
  subst hφ1
  have hgc : L.clusterOfCta (g / L.block) = c := hsame.trans hc
  have hsplit : g = c * (L.block * L.clusterSize.val) + g % (L.block * L.clusterSize.val) := by
    have := global_local_split L hone g
    rw [hgc] at this
    exact this
  have hcl' : c < L.nclusters := by
    by_contra hn
    rw [hX.cluster.2.1 c (by omega)] at hi'
    simp at hi'
  by_cases hex : g % (L.block * L.clusterSize.val) ∈ s.exited
  · -- the lane exited before the wait: its exit event is on its own trace, after its exit wait
    have hs0 : ClusterBarrier.run L.block L.clusterSize.val {} ((X.clusters c).take i) =
        .done s := hs'
    rcases run_exited_source hs0 hex with h0 | ⟨xr, hxr⟩
    · simp at h0
    obtain ⟨qx, hqxi, hqx⟩ := ClusterTrace.exists_idx_of_mem_take hxr
    have hsx := (hX.cluster.2.2 c hcl').2.1 _ (List.mem_of_getElem? hqx)
    obtain ⟨-, hxt0, pcx, hxget⟩ : g % (L.block * L.clusterSize.val) < L.block * L.clusterSizeAt c ∧
        xr.1 = L.clusterStart c * L.block + g % (L.block * L.clusterSize.val) ∧
        ∃ pc, X.get xr = some ⟨pc, .exit⟩ := hsx
    have hxt : xr.1 = c * (L.block * L.clusterSize.val) + g % (L.block * L.clusterSize.val) := by
      rw [hxt0, Launch.oneDim_clusterStart hone, Nat.mul_assoc, Nat.mul_comm L.clusterSize.val]
    have hxget' : X.get (xr.1, xr.2) = some ⟨pcx, .exit⟩ := hxget
    have hthx : xr.1 < L.threads := Frame.lt_of_get hX hxget'
    obtain ⟨dx, hdx⟩ := Frame.event_state ht.sound hX ht.tracked hxget' nofun
    have hEWx := ((ht.cluster (g := xr.1) (k := xr.2) hthx hxget' hdx).2.2 rfl).2
    obtain ⟨j2, -, -, hj2, -, hcountx⟩ := exit_wait_of hEWx
    have hxM : xr.2 < (X.tr xr.1).length := len_of_get hxget'
    have hxe : xr.1 = g := hxt.trans hsplit.symm
    rw [← hxe, clArrives_eq_countP]
    have h3 := ClusterTrace.countP_take_mono (xs := X.tr xr.1) (p := ClusterTrace.isArr)
      (show j2 ≤ (X.tr xr.1).length by omega)
    rw [List.take_length] at h3
    omega
  · -- the lane is live at the wait: its phase-one arrival is recorded before the wait
    obtain ⟨y, rel0, hy1, hyA0⟩ := nth_arrival_before_wait hX.cluster hone hi' hs' hwl hφ hp
      (Nat.mod_lt g hK) hex
    have hyA : ClusterBarrier.ArrivalOf L.block L.clusterSize.val (X.clusters c) y 1 rel0 := by
      have := hyA0.append (ys := (X.clusters c).drop i)
      rwa [List.take_append_drop] at this
    obtain ⟨pc0, al0, hget0⟩ := hX.cluster.arrival_present hyA
    have hrel0 : rel0 = true := arrival_release ht hX hget0
    subst hrel0
    obtain ⟨z, pcz, relz, alz, hz1, hz2, hzget⟩ := prior_arrival hX.cluster hX.object
      (by rw [hsz]; exact hyA)
    have hyg : y.1 = g := hy1.trans hsplit.symm
    have hzg : z.1 = g := hz1.trans hyg
    have hyR : (X.tr g)[y.2]? = some ⟨pc0, .cluster (.arrive true al0)⟩ :=
      trace_get hyg hget0
    have hzR : (X.tr g)[z.2]? = some ⟨pcz, .cluster (.arrive relz alz)⟩ :=
      trace_get hzg hzget
    exact two_of_arrivals hz2 hzR hyR (isArr_of_kind rfl) (isArr_of_kind rfl)

/-- **Every thread of a cluster has made both its cluster arrivals once a thread of it has
exited.** -/
theorem clusterExitAll (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ClusterExitAll L X := by
  intro h pc hh hlast g hg hsame
  have hne : X.tr h ≠ [] := by
    intro he
    rw [he] at hlast
    simp at hlast
  have hget : X.get (h, (X.tr h).length - 1) = some ⟨pc, .exit⟩ := by
    change (X.tr h)[(X.tr h).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  have hpos : 0 < (X.tr h).length := List.length_pos_of_ne_nil hne
  obtain ⟨d, hd⟩ := Frame.event_state ht.sound hX ht.tracked hget nofun
  have hEW := ((ht.cluster (g := h) (k := (X.tr h).length - 1) hh hget hd).2.2 rfl).2
  obtain ⟨j, pcj, alj, hjk, hwj, hcountj⟩ := exit_wait_of hEW
  have hwget : X.get (h, j) = some ⟨pcj, .cluster (.wait alj)⟩ := hwj
  have h2 := two_arrivals_of_wait hpre hX ht hwget (by omega) hcountj hsame
  have h3 := clArrives_take_le hX ht hg (X.tr g).length
  rw [List.take_length] at h3
  omega
end ClusterExitAll
end
end PTX.Kernels.Fp16Gemm8192.Proof
