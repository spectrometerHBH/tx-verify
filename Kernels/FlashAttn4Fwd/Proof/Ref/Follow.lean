-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionTrace
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStoreTrace
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderMmaTrace
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.V5.Frame
public import Lemmas.Step.WarpLanes
import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueV5
import Kernels.FlashAttn4Fwd.Proof.Ref.StoreV5
import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
public import Mathlib.Tactic.FinCases

public section

-- ===== from InitFacts =====
/-! # The barrier initializations, from the prologue's run invariant

`InitFacts` from the thread's machine:

* an initialization fires at a prologue state (a role has no `mbarrier.init` site,
  `Role.NoInitSite`), at an initialization site, which an election that returned the thread's
  lane precedes (`Prologue.Run.led`, with the full mask: `Prologue.Run.mask`); the thread's
  initializations are distinct (`Prologue.Run.nodup`) and each is of its table barrier, so it is
  the thread's only one of its barrier (`init_lead`);
* the thread's first cluster-barrier operation fires at the arrival site: a role state follows
  the cluster wait's event (`role_cluster`), and the wait site follows an earlier one. There
  the prologue's run invariant gives every barrier of the warp initialized, unless an election
  returned another lane (`Prologue.Run.done`; `init_done`);
* a commit's specification is resolved over the issuer's cluster (`commit_cluster`), for every
  commit event, whatever state the machine is in.

The first two take the machine's tracking of every thread (`Frame.Tracked`, a field of
`ThreadFacts`) and `Role.NoInitSite`, which each composed role's sites decide. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- No site of a composed role is an `mbarrier.init`. -/
@[expose] def Role.NoInitSite (L : Launch) : Prop :=
  ∀ g (r : Role) ins, kernel.code[(code L g).pc (.inr r)]? = some ins → initOp ins.op = false

/-- A role state follows a cluster-barrier operation of the thread. -/
@[expose] def RoleClusterJ : ThreadD → List Event → Prop
  | .inl _, _ => True
  | .inr _, es => ∃ e ∈ es, Prologue.isCluster e.kind = true

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A thread in a role has passed a cluster-barrier operation** (the cluster wait). -/
theorem role_cluster (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j r, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some (.inr r)) →
      ∃ e ∈ es.take j, Prologue.isCluster e.kind = true := by
  have h := PTX.V5.Domain.SiteMachine.run_inv (sound hpre hg) htr RoleClusterJ trivial ?_
    (.inl rfl)
  · exact fun j r hr => h j (.inr r) hr
  intro d d' pre e t ins o hJ hat _ hc hf hn
  rcases d' with p' | r'
  · trivial
  rcases d with p | r
  · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) = some (some (.inr r')) at hn
    cases hx : Prologue.next L g p e with
    | none => rw [hx] at hn; cases hn
    | some x =>
      rw [hx] at hn
      cases x with
      | none => cases hn
      | some x =>
        have hat' : Prologue.AtD L g p t := hat
        have hev := Prologue.event_ok hpre hat' hc hf hx
        cases x with
        | inl p' => simp [handoff] at hn
        | inr k =>
          have hs : p.site = .clWait := by
            obtain ⟨s⟩ := p
            cases s <;> simp only [Prologue.next] at hx
            all_goals (repeat' split at hx) <;> simp_all
          rw [hs] at hev
          obtain ⟨op, hop⟩ := hev
          exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), by rw [hop]; rfl⟩
  · obtain ⟨x, hx, hcl⟩ := hJ
    exact ⟨x, List.mem_append_left _ hx, hcl⟩

/-- An event of a prefix of the thread's run is an event of the execution before its end. -/
theorem get_of_mem_take {g k : Nat} {x : Event} (hx : x ∈ (X.tr g).take k) :
    ∃ j < k, X.get (g, j) = some x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < k := by simp at hj; omega
  refine ⟨j, hj', ?_⟩
  show (X.tr g)[j]? = some _
  rw [List.getElem_take]
  exact List.getElem?_eq_getElem _

/-- An event with its kind spelled out. -/
theorem get_kind {g j : Nat} {x : Event} {k : Kind} (hx : X.get (g, j) = some x)
    (hk : x.kind = k) : X.get (g, j) = some ⟨x.pc, k⟩ := by
  rw [hx, ← hk]

theorem isCluster_kind (x : Event) : PTX.isCluster x = Prologue.isCluster x.kind := by
  obtain ⟨_, k⟩ := x
  cases k <;> rfl

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- The event of a prologue state is of its site's kind. -/
theorem pro_event {g k : Nat} {p : Prologue.D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : Frame.stateAt (code L) X g k = some (some (.inl p))) (hub : ∀ f, e.kind ≠ .ub f) :
    Prologue.EvOk L g p.site e.kind := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    Frame.fired_site (C := code L) (fun _ hg => sound hpre hg) hX he hσ (.inl rfl)
  have hat' : Prologue.AtD L g p t := hat
  rcases Prologue.event_cases hpre hat' hc hf with h | ⟨⟨f, hf'⟩, -⟩
  · exact h
  · exact absurd hf' (hub f)

/-- An initialization fires at a prologue initialization site, after which the machine is at a
prologue state. -/
theorem init_state (ht : Frame.Tracked (code L) X) (hr : Role.NoInitSite L) {g k pc n : Nat}
    {m : Loc} (he : X.get (g, k) = some ⟨pc, .mbInit m n⟩) :
    ∃ p, Frame.stateAt (code L) X g k = some (some (.inl p)) ∧ p.site.led = true ∧
      (∃ b : FBar, m = b.loc L (ctaOf L g) ∧ n = b.count) ∧
      ∃ p', Frame.stateAt (code L) X g (k + 1) = some (some (.inl p')) := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  obtain ⟨d, hσ⟩ := Frame.event_state hC hX ht he (fun _ _ h => by cases h)
  rcases d with p | r
  · have hev := pro_event hpre hX he hσ (fun _ h => by cases h)
    have hst : Frame.stateAt (code L) X g (k + 1) =
        (Prologue.next L g p ⟨pc, .mbInit m n⟩).map (Option.bind · (handoff L g)) := by
      rw [Frame.stateAt_succ he, hσ]
      rfl
    refine ⟨p, hσ, ?_⟩
    rcases hev.init rfl with ⟨j, hs, hk⟩ | ⟨hs, hk⟩ <;> injection hk with h1 h2 <;>
      obtain ⟨s⟩ := p <;> simp only at hs <;> subst hs
    · exact ⟨rfl, ⟨_, h1, h2⟩, _, by rw [hst]; rfl⟩
    · exact ⟨rfl, ⟨_, h1, h2⟩, _, by rw [hst]; rfl⟩
  · obtain ⟨t, ins, o, -, -, hc, hf⟩ := Frame.fired_site (C := code L) hC hX he hσ (.inl rfl)
    exact absurd rfl (notInit_of_op (hr g r ins hc) hf m n)

/-- **An initialization** follows a full-mask election that returned the thread's lane, and is
the thread's only one of its barrier. -/
theorem init_lead (ht : Frame.Tracked (code L) X) (hr : Role.NoInitSite L) {g k pc n : Nat}
    {m : Loc} (hg : g < L.threads) (he : X.get (g, k) = some ⟨pc, .mbInit m n⟩) :
    LeadAt L X g k ∧ ∀ k' pc' n', X.get (g, k') = some ⟨pc', .mbInit m n'⟩ → k' = k := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have htr := Frame.trace hC hX hg
  obtain ⟨p, hσ, hled, ⟨b, hm, hn⟩, -⟩ := init_state hpre hX ht hr he
  have hR := Prologue.run hpre hg htr k p hσ
  refine ⟨?_, fun k' pc' n' he' => ?_⟩
  · obtain ⟨x, hx, mask, inst, hk⟩ := hR.led hled
    have hmask := hR.mask x hx mask inst _ hk
    subst hmask
    obtain ⟨j, hj, hget⟩ := get_of_mem_take hx
    exact ⟨j, hj, x.pc, inst, get_kind hget hk⟩
  · obtain ⟨-, -, -, ⟨b', hm', hn'⟩, -⟩ := init_state hpre hX ht hr he'
    have hb := (FBar.loc_inj (hm.symm.trans hm')).1
    subst hb
    have hnn : n' = n := hn'.trans hn.symm
    subst hnn
    -- Both events are in the run up to the later one, where the prologue invariant holds.
    have hlen : ∀ {i pc c} {l : Loc}, X.get (g, i) = some ⟨pc, .mbInit l c⟩ →
        i < (X.tr g).length := fun h => (List.getElem?_eq_some_iff.mp h).1
    have hk := hlen he
    have hk' := hlen he'
    obtain ⟨pcK, heK⟩ : ∃ pcK, X.get (g, max k k') = some ⟨pcK, .mbInit m n'⟩ := by
      rcases le_total k k' with h | h
      · rw [max_eq_right h]; exact ⟨_, he'⟩
      · rw [max_eq_left h]; exact ⟨_, he⟩
    obtain ⟨-, -, -, -, q, hq⟩ := init_state hpre hX ht hr heK
    have hR' := Prologue.run hpre hg htr (max k k' + 1) q hq
    have hgk : ∀ {i pc}, X.get (g, i) = some ⟨pc, .mbInit m n'⟩ → (hi : i < max k k' + 1) →
        ((X.tr g).take (max k k' + 1))[i]'(by simp; omega) = ⟨pc, .mbInit m n'⟩ := by
      intro i pc h hi
      have h' : (X.tr g)[i]? = some ⟨pc, .mbInit m n'⟩ := h
      rw [List.getElem_take]
      exact (List.getElem?_eq_some_iff.mp h').2
    have e1 := hgk he (by omega)
    have e2 := hgk he' (by omega)
    exact nodup_filter_map_idx (p := fun e : Event => Prologue.isInit e.kind) (f := Event.kind)
      hR'.nodup (by simp; omega) (by simp; omega) (by rw [e2]; rfl) (by rw [e1]; rfl)
      (by rw [e1, e2])

/-- **The cluster arrival**: a thread that reaches it initialized every barrier of its warp
before it, unless a full-mask election before it returned another lane. -/
theorem init_done (ht : Frame.Tracked (code L) X) {g : Nat} (hg : g < L.threads)
    (hcl : clFirst X g < (X.tr g).length) :
    (∀ b : FBar, b.initWarp = warpOf L g → ∃ k < clFirst X g, ∃ pc n,
      X.get (g, k) = some ⟨pc, .mbInit (b.loc L (ctaOf L g)) n⟩) ∨
    ∃ k < clFirst X g, ∃ pc inst l, X.Elect (g, k) pc 4294967295 inst l ∧ l ≠ laneOf L g := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have htr := Frame.trace hC hX hg
  set c := clFirst X g with hc
  have hfirst : PTX.isCluster (X.tr g)[c] = true := List.findIdx_getElem (w := hcl)
  have hnone : ∀ x ∈ (X.tr g).take c, Prologue.isCluster x.kind = false := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < c := by simp at hj; omega
    rw [List.getElem_take, ← isCluster_kind]
    exact List.not_of_lt_findIdx hj'
  have he : X.get (g, c) = some (X.tr g)[c] := List.getElem?_eq_getElem hcl
  obtain ⟨op, hop⟩ : ∃ op, ((X.tr g)[c]).kind = .cluster op := by
    rw [isCluster_kind] at hfirst
    revert hfirst
    cases ((X.tr g)[c]).kind <;> simp [Prologue.isCluster]
  obtain ⟨d, hσ⟩ := Frame.event_state hC hX ht he (fun _ f h => by rw [h] at hop; cases hop)
  rcases d with p | r
  · have hev := pro_event hpre hX he hσ (fun f h => by rw [hop] at h; cases h)
    rw [hop] at hev
    have hR := Prologue.run hpre hg htr c p hσ
    have hs : p.site = .clArrive := by
      rcases hev.cluster_site with h | h
      · exact h
      · have h0 := hR.clusters
        rw [List.countP_eq_zero.mpr fun x hx => by simp [hnone x hx], h] at h0
        cases h0
    have hget : ∀ {x}, x ∈ (X.tr g).take c → ∃ j < c, X.get (g, j) = some x :=
      fun hx => get_of_mem_take hx
    by_cases hl : ElectLead L g ((X.tr g).take c)
    · left
      have hd := hR.done hl
      rw [hs] at hd
      intro b hb
      by_cases hbd : b = .dealloc
      · subst hbd
        have hw : warpOf L g = 12 := by simpa [FBar.initWarp] using hb.symm
        obtain ⟨x, hx, hk⟩ := hd.2 hw rfl
        obtain ⟨j, hj, hx'⟩ := hget hx
        exact ⟨j, hj, x.pc, _, get_kind hx' hk⟩
      · have hw : warpOf L g = 0 := by simpa [FBar.initWarp, hbd] using hb.symm
        obtain ⟨j, rfl⟩ := FBar.exists_ofInit b hbd
        obtain ⟨x, hx, hk⟩ := hd.1 hw j j.isLt
        obtain ⟨i, hi, hx'⟩ := hget hx
        exact ⟨i, hi, x.pc, _, get_kind hx' hk⟩
    · right
      simp only [ElectLead, not_forall] at hl
      obtain ⟨x, hx, mask, inst, ld, hk, hne⟩ := hl
      have hmask := hR.mask x hx mask inst ld hk
      subst hmask
      obtain ⟨j, hj, hx'⟩ := hget hx
      exact ⟨j, hj, x.pc, inst, ld, get_kind hx' hk, hne⟩
  · obtain ⟨x, hx, hxc⟩ := role_cluster hpre hg htr c r hσ
    rw [hnone x hx] at hxc
    cases hxc

/-- **The targets of a commit** are barriers of the issuer's cluster. -/
theorem commit_cluster {i : EvId} {pc : Nat} {sp : TcCommit.Spec} {r : Fin 16} {m : Loc}
    (he : X.get i = some ⟨pc, .tc (.commit sp)⟩) (ht : TcCommit.target sp r = some m) :
    m.cta / 2 = ctaOf L i.1 / 2 := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  obtain ⟨g, k⟩ := i
  rcases Frame.fired hC hX he with ⟨σ, o, -, hf⟩ | ⟨-, pc', f, hf⟩
  · rcases Code.fired_op hf with ⟨pc', f, hf'⟩ | ⟨t, ins, -, hfire⟩
    · cases hf'
    · obtain ⟨group, mb, bits, hs⟩ := commit_resolves hfire rfl
      obtain ⟨hr, hcta⟩ := target_cta hs ht
      have hcl := hpre.cluster
      simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1,
        Launch.oneDim_clusterStart hpre.oneDimLaunch.1,
        Launch.oneDim_clusterSizeOf hpre.oneDimLaunch.1, hcl] at hr hcta
      show m.cta / 2 = g / L.block / 2
      omega
  · cases hf

/-- **The thread layer's facts for the barrier initializations**, given that the machine
follows every thread and that no composed role has an `mbarrier.init` site. -/
theorem initFacts (ht : Frame.Tracked (code L) X) (hr : Role.NoInitSite L) : InitFacts L X where
  init hg he := init_lead hpre hX ht hr hg he
  init_done hg hcl := init_done hpre hX ht hg hcl
  commit_cluster he ht := commit_cluster hpre hX he ht

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from Origin =====
/-! # Where a thread's events come from

A run invariant of the thread's machine (`RunInv`: it holds at the first state and every
continuing event keeps it) holds at the state before each event of a thread (`RunInv.holds`, by
`Code.run_inv_live` along the thread's trace). In an execution whose threads the machine follows
(`Frame.Tracked`), every event other than undefined behaviour is fired from such a state, at
its site's instruction, with the state's facts and invariant (`event_origin`). A layer above
that needs a role's run invariant at the role's events instantiates `event_origin` with an
invariant that is the role's on the role's states.

`roleJ` is that invariant for the loader, the MMA warp, the store warp, the softmax warps and
the correction warps (`roleJ_run`):
the prologue's events are of the prologue's kinds, which leaves each role's counts at zero at
its entry (`Loader.Counts.init`, `Mma.counts_init`, `Correction.counts_start`), and the roles'
steps keep them (`counts_step`). Every Tensor Core commit is an instruction of the MMA warp
(`kernel_commit_pcs`, and no other role's site is at a commit), so in a followed execution it
comes from an MMA state of a thread of warp 12 with the role's run invariant (`mma_commitRun`,
the premise `Mma.CommitRun`). No role site is a barrier initialization (`Role.noInitSite`): each
site's position is outside the initializations' (`kernel_init_pcs`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The roles' run invariants -/

/-- The prologue's events leave every count of the roles at zero. -/
theorem Prologue.ProKind.quiet {e : Event} (h : Prologue.ProKind e.kind) :
    (∀ m, okPoll m e = false ∧ arrivesOn m e = false ∧ commitsTo m e = false ∧
      issuesTo m e = false) ∧ Mma.isMma e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp only [Prologue.ProKind] at h <;>
    simp [okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, commitsTo, issuesTo, Mma.isMma]

/-- The correction role's counted events are not the prologue's. -/
theorem Prologue.ProKind.corrQuiet {es : List Event} (h : ∀ x ∈ es, Prologue.ProKind x.kind)
    (L : Launch) (g : Nat) : Correction.Quiet L g es := by
  have hz : ∀ p : Event → Bool, (∀ x, Prologue.ProKind x.kind → p x = false) →
      es.countP p = 0 := fun p hp => List.countP_eq_zero.mpr fun x hx => by simp [hp x (h x hx)]
  have hk : ∀ x : Event, Prologue.ProKind x.kind → ∀ m, okPoll m x = false ∧
      arrivesOn m x = false := fun x hx m =>
    ⟨((ProKind.quiet hx).1 m).1, ((ProKind.quiet hx).1 m).2.1⟩
  have hb : ∀ x : Event, Prologue.ProKind x.kind → ∀ id c md, barIs id c md x = false := by
    rintro ⟨pc, k⟩ hx id c md
    cases k <;> simp only [Prologue.ProKind] at hx <;> simp [barIs]
  have ht : ∀ x : Event, Prologue.ProKind x.kind → ∀ lo hi pc, tcLdAt lo hi x = false ∧
      tcStAt lo hi x = false ∧ isWaitSt x = false ∧ Correction.nzVote pc x = false ∧
      Correction.isVoteAt pc x = false := by
    rintro ⟨pc, k⟩ hx lo hi pc'
    cases k <;> simp only [Prologue.ProKind] at hx <;>
      simp [tcLdAt, tcStAt, isWaitSt, Correction.nzVote, Correction.isVoteAt]
  have hv : ∀ x : Event, Prologue.ProKind x.kind → Correction.isVote x = false ∧
      isNzVote x = false ∧ isTcColl x = false := by
    rintro ⟨pc, k⟩ hx
    cases k <;> simp only [Prologue.ProKind] at hx <;>
      simp_all [Correction.isVote, isNzVote, isTcColl]
  exact ⟨fun _ _ => hz _ fun x hx => hb x hx _ _ _,
    fun _ _ => hz _ fun x hx => (hk x hx _).2, fun _ _ => hz _ fun x hx => (hk x hx _).2,
    fun _ _ => hz _ fun x hx => (hk x hx _).1, fun _ _ => hz _ fun x hx => (hk x hx _).1,
    fun _ _ => hz _ fun x hx => (hk x hx _).2,
    ⟨hz _ fun x hx => hb x hx _ _ _, hz _ fun x hx => hb x hx _ _ _⟩,
    fun _ _ => hz _ fun x hx => (ht x hx _ _ 0).1,
    fun _ _ => hz _ fun x hx => (ht x hx _ _ 0).2.1,
    hz _ fun x hx => (ht x hx 0 0 0).2.2.1,
    fun _ _ => hz _ fun x hx => (ht x hx 0 0 _).2.2.2.1,
    fun _ _ => hz _ fun x hx => (ht x hx 0 0 _).2.2.2.2, hz _ fun x hx => (hv x hx).1,
    hz _ fun x hx => (hv x hx).2.1, hz _ fun x hx => (hv x hx).2.2⟩

/-- The store warp's counted events are not the prologue's. -/
theorem Prologue.ProKind.storeQuiet {e : Event} (h : Prologue.ProKind e.kind) :
    Store.isStore e = false ∧ Store.isCommit e = false ∧ Store.isBulkWait e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp only [Prologue.ProKind] at h <;>
    simp [Store.isStore, Store.isCommit, Store.isBulkWait]

/-- The softmax warps' counted events are not the prologue's. -/
theorem Prologue.ProKind.softQuiet {es : List Event} (h : ∀ x ∈ es, Prologue.ProKind x.kind)
    (L : Launch) (g : Nat) : Softmax.Quiet L g es := by
  have hz : ∀ p : Event → Bool, (∀ x, Prologue.ProKind x.kind → p x = false) →
      es.countP p = 0 := fun p hp => List.countP_eq_zero.mpr fun x hx => by simp [hp x (h x hx)]
  have hk : ∀ x : Event, Prologue.ProKind x.kind → ∀ m, okPoll m x = false ∧
      arrivesOn m x = false := fun x hx m =>
    ⟨((ProKind.quiet hx).1 m).1, ((ProKind.quiet hx).1 m).2.1⟩
  have hb : ∀ x : Event, Prologue.ProKind x.kind → ∀ id c md, barIs id c md x = false := by
    rintro ⟨pc, k⟩ hx id c md
    cases k <;> simp only [Prologue.ProKind] at hx <;> simp [barIs]
  have ht : ∀ x : Event, Prologue.ProKind x.kind → ∀ lo hi l, tcLdAt lo hi x = false ∧
      tcStAt lo hi x = false ∧ isWaitSt x = false ∧ writeAt l x = false := by
    rintro ⟨pc, k⟩ hx lo hi l
    cases k <;> simp only [Prologue.ProKind] at hx <;>
      simp [tcLdAt, tcStAt, isWaitSt, writeAt]
  have hw : ∀ x : Event, Prologue.ProKind x.kind → Execution.isWarpBar x = false := by
    rintro ⟨pc, k⟩ hx
    cases k <;> simp only [Prologue.ProKind] at hx <;> simp [Execution.isWarpBar]
  have hc : ∀ x : Event, Prologue.ProKind x.kind → isTcColl x = false := by
    rintro ⟨pc, k⟩ hx
    cases k <;> simp only [Prologue.ProKind] at hx <;> simp [isTcColl]
  have hp : ∀ x : Event, Prologue.ProKind x.kind → ∀ pc, okPollAt pc x = false := by
    rintro ⟨pc', k⟩ hx pc
    cases k <;> simp only [Prologue.ProKind] at hx <;> simp [okPollAt]
  exact ⟨hz _ fun x hx => (hk x hx _).1, hz _ fun x hx => (hk x hx _).1,
    hz _ fun x hx => (hk x hx _).2, hz _ fun x hx => (hk x hx _).2,
    hz _ fun x hx => hb x hx _ _ _,
    ⟨hz _ fun x hx => hb x hx _ _ _, hz _ fun x hx => hb x hx _ _ _⟩,
    hz _ fun x hx => (ht x hx _ _ (Softmax.statsWord L g)).1,
    hz _ fun x hx => (ht x hx _ _ (Softmax.statsWord L g)).2.1,
    hz _ fun x hx => (ht x hx 0 0 (Softmax.statsWord L g)).2.2.1,
    hz _ fun x hx => (ht x hx 0 0 (Softmax.statsWord L g)).2.2.2, hz _ fun x hx => hw x hx,
    hz _ fun x hx => hc x hx, fun pc => hz _ fun x hx => hp x hx pc⟩

/-- The roles' run invariants on the thread's states: the prologue's event kinds and its
elections (for a warp other than 0, then for warp 0), then the loader's, the MMA warp's, the
store warp's, the softmax warps' or the correction warps' counts. -/
@[expose] def roleJ (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inl p, es => (∀ x ∈ es, Prologue.ProKind x.kind) ∧
      (warpOf L g ≠ 0 → es.countP (Prologue.isElect ·.kind) = p.site.elects (warpOf L g)) ∧
      (warpOf L g = 0 → es.countP (Prologue.isElect ·.kind) = p.site.elects0)
  | .inr (.loader d), es => Loader.Counts L g d es
  | .inr (.mma d), es => Mma.Counts L g d es
  | .inr (.store d), es => Store.Counts L g d es
  | .inr (.softmax d), es => Softmax.Counts L g d es
  | .inr (.corr d), es => Correction.Counts L g d es
  | .inr _, _ => True

/-- The election tests of the roles agree. -/
theorem mma_isElectE_eq (x : Event) : Mma.isElectE x = Prologue.isElect x.kind := by
  obtain ⟨_, k⟩ := x
  cases k <;> rfl

theorem loader_isElectE_eq (x : Event) : Loader.isElectE x = Mma.isElectE x := by
  obtain ⟨_, k⟩ := x
  cases k <;> rfl

theorem softmax_isElectE_eq (x : Event) : Softmax.isElectE x = Mma.isElectE x := by
  obtain ⟨_, k⟩ := x
  cases k <;> rfl

/-- A prologue event is no Tensor Memory resource operation and no barrier arrival. -/
theorem proKind_tmemOp {y : Event} (h : Prologue.ProKind y.kind) :
    Tmem.Pair.isTmemOp y = false := by
  obtain ⟨_, k⟩ := y
  cases k <;> simp_all [Prologue.ProKind, Tmem.Pair.isTmemOp]

theorem proKind_barId {y : Event} {id : Nat} (h : Prologue.ProKind y.kind) :
    Execution.isBarId id y = false := by
  obtain ⟨_, k⟩ := y
  cases k <;> simp_all [Prologue.ProKind, Execution.isBarId]

theorem roleJ_run (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) :
    RunInv L g (roleJ L g) where
  init := ⟨fun _ hx => absurd hx List.not_mem_nil, fun _ => rfl, fun _ => rfl⟩
  step := by
    intro d d' pre e t u ins hJ hat hi hc hf hn
    rcases d with p | r
    · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) = some (some d') at hn
      have hat' : Prologue.AtD L g p t := hat
      cases hx : Prologue.next L g p e with
      | none => rw [hx] at hn; cases hn
      | some x =>
        rw [hx] at hn
        cases x with
        | none => cases hn
        | some x =>
          have hev := Prologue.event_ok hpre hat' hc hf hx
          have hk : Prologue.ProKind e.kind := hev.proKind
          have hall : ∀ y ∈ pre ++ [e], Prologue.ProKind y.kind := by
            intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hJ.1 y hy
            · rw [List.mem_singleton.mp hy]; exact hk
          have hq := fun y hy => Prologue.ProKind.quiet (hall y hy)
          cases x with
          | inl p' =>
            simp only [Option.map_some, Option.bind_some, handoff, Option.some.injEq] at hn
            subst hn
            refine ⟨hall, fun hw => ?_, fun hw => ?_⟩
            · rw [List.countP_append, hJ.2.1 hw, Prologue.elects_step hw hi hev hx]
              simp
            · rw [List.countP_append, hJ.2.2 hw, Prologue.elects0_step hw hi hev hx]
              simp
          | inr k =>
            simp only [Option.map_some, Option.bind_some, handoff] at hn
            have hsk := Prologue.next_inr hx
            have hel : ∀ w, warpOf L g = w → w ≠ 0 →
                (pre ++ [e]).countP Mma.isElectE = Prologue.Site.elects w .clWait := by
              intro w hw hw0
              subst hw
              have he' : Mma.isElectE e = false := by
                rw [hsk.1] at hev
                obtain ⟨op, hop⟩ := hev
                simp [Mma.isElectE, hop]
              rw [List.countP_append, ← hsk.1, ← hJ.2.1 hw0, List.countP_singleton, he']
              simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
              exact List.countP_congr fun x _ => by rw [mma_isElectE_eq]
            have hel0 : warpOf L g = 0 → (pre ++ [e]).countP Mma.isElectE = 14 := by
              intro hw0
              have he' : Mma.isElectE e = false := by
                rw [hsk.1] at hev
                obtain ⟨op, hop⟩ := hev
                simp [Mma.isElectE, hop]
              rw [List.countP_append, List.countP_singleton, he',
                show (14 : Nat) = Prologue.Site.clWait.elects0 from rfl, ← hsk.1, ← hJ.2.2 hw0]
              simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
              exact List.countP_congr fun x _ => by rw [mma_isElectE_eq]
            cases k <;> simp only [Role.start, Option.map_some,
              Option.some.injEq] at hn <;> subst hn
            · have hw14 : warpOf L g = 14 := by
                have h := hsk.2
                unfold RoleKind.ofWarp at h
                split_ifs at h
                assumption
              refine Loader.Counts.init (fun y hy m =>
                ⟨((hq y hy).1 m).1, ((hq y hy).1 m).2.1, ((hq y hy).1 m).2.2.2⟩) ?_
              rw [show (pre ++ [e]).countP Loader.isElectE = (pre ++ [e]).countP Mma.isElectE from
                List.countP_congr fun x _ => by rw [loader_isElectE_eq], hel 14 hw14 (by decide)]
              rfl
            · have hw12 : warpOf L g = 12 := by
                have h := hsk.2
                unfold RoleKind.ofWarp at h
                split_ifs at h
                assumption
              exact Mma.counts_init _
                (fun m => List.countP_eq_zero.mpr fun y hy => by simp [((hq y hy).1 m).1])
                (fun m => List.countP_eq_zero.mpr fun y hy => by simp [((hq y hy).1 m).2.1])
                (fun m => List.countP_eq_zero.mpr fun y hy => by simp [((hq y hy).1 m).2.2.1])
                (List.countP_eq_zero.mpr fun y hy => by simp [(hq y hy).2])
                (List.countP_eq_zero.mpr fun y hy => by simp [proKind_tmemOp (hall y hy)])
                (List.countP_eq_zero.mpr fun y hy => by simp [proKind_barId (hall y hy)])
                (by rw [hel 12 hw12 (by decide)]; rfl)
            · exact Store.Counts.init fun y hy m =>
                ⟨((hq y hy).1 m).1, ((hq y hy).1 m).2.1,
                  (Prologue.ProKind.storeQuiet (hall y hy)).1,
                  (Prologue.ProKind.storeQuiet (hall y hy)).2.1,
                  (Prologue.ProKind.storeQuiet (hall y hy)).2.2⟩
            · have hw8 : warpOf L g < 8 := by
                have h := hsk.2
                unfold RoleKind.ofWarp at h
                split_ifs at h
                assumption
              refine Softmax.counts_start (Prologue.ProKind.softQuiet hall L g) ?_
              rw [show (pre ++ [e]).countP Softmax.isElectE = (pre ++ [e]).countP Mma.isElectE
                from List.countP_congr fun x _ => by rw [softmax_isElectE_eq]]
              by_cases hw0 : warpOf L g = 0
              · simp [hel0 hw0, hw0]
              · have hw12 : warpOf L g ≠ 12 := by omega
                simp [hel _ rfl hw0, hw0, Prologue.Site.elects, hw12]
            · exact Correction.counts_start (Prologue.ProKind.corrQuiet hall L g)
            · trivial
    · obtain ⟨r', rfl, hk⟩ := code_next_inr hn
      cases r with
      | loader l =>
        cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
        rename_i l'
        exact Loader.counts_fired hpre hg hJ hat hi hc hf
          (next_role (fun _ _ h => Role.loader.inj h) hn)
      | mma m =>
        cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
        exact Mma.counts_fired hpre hg hJ hat hi hc hf
          (next_role (fun _ _ h => Role.mma.inj h) hn)
      | corr c =>
        cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
        have hT : 1 ≤ Correction.trips L := by
          have := skOf_eq hpre; have := hpre.skPos
          unfold Correction.trips; omega
        exact Correction.counts_step hT hi (Correction.site_event' hpre hg hi hat hc hf)
          (Correction.site_wr hpre hat hc hf) (Correction.site_vote hpre hat hc hf)
          (next_role (fun _ _ h => Role.corr.inj h) hn) hJ
      | store s =>
        cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
        exact Store.counts_step hpre hg hJ hi hat hc hf
          (next_role (fun _ _ h => Role.store.inj h) hn)
      | softmax s =>
        cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
        exact Softmax.counts_fired hpre hg hJ hat hi hc hf
          (next_role (fun _ _ h => Role.softmax.inj h) hn)
      | idle _ => cases r' <;> trivial

/-! ### Commits come from the MMA warp -/

/-- Every Tensor Core commit of the kernel is one of the MMA warp's. -/
theorem kernel_commit_pcs : OpPcsFast kernel.code commitOp Ref.Sites.tcCommit.toList = true := by
  decide +kernel

/-- Decide a fact of every site's instruction position: one goal per site, its parameters
reverted. -/
macro "site_decide" : tactic => `(tactic| (
  all_goals (try cases ‹Loader.UseK›)
  all_goals (try cases ‹Correction.Gen›)
  all_goals (repeat' (first | revert ‹Fin _› | revert ‹Bool›))
  all_goals decide))

/-- The positions of the commits and of the barrier initializations. -/
abbrev commitPcs : List Nat := Ref.Sites.tcCommit.toList
abbrev initPcs : List Nat := Ref.Sites.mbarInit.toList

theorem Prologue.site_not_commit (s : Prologue.Site) : s.pc ∉ commitPcs := by
  cases s <;> site_decide

theorem Loader.site_not (s : Loader.Site) : s.pc ∉ commitPcs ∧ s.pc ∉ initPcs := by
  cases s <;> site_decide

theorem Store.site_not (s : Store.Site) : s.pc ∉ commitPcs ∧ s.pc ∉ initPcs := by
  cases s <;> site_decide

theorem Idle.site_not (s : Idle.Site) : s.pc ∉ commitPcs ∧ s.pc ∉ initPcs := by
  cases s <;> site_decide

theorem Correction.site_not (s : Correction.Site) : s.pc ∉ commitPcs ∧ s.pc ∉ initPcs := by
  cases s <;> site_decide

theorem Softmax.site_not (s : Softmax.Site) : s.pc ∉ commitPcs ∧ s.pc ∉ initPcs := by
  cases s <;> site_decide

theorem Mma.site_not_init (s : Mma.Site) : s.pc ∉ initPcs := by
  cases s <;> site_decide

/-- **Commits come from the MMA warp** with its run invariant, in a followed execution. -/
theorem mma_commitRun (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : Frame.Tracked (code L) X) : Mma.CommitRun L X := by
  intro g k pc sp he
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (fun g hg => roleJ_run hpre hg) he nofun
  have hop : commitOp ins.op = true := by
    by_contra hne
    exact fires_notCommit (eventTmpl_notCommit (commitOp_ne (by simpa using hne))) hf sp rfl
  have hpc := OpPcsFast.mem kernel_commit_pcs hc hop
  have hg := Frame.lt_of_get hX he
  rcases d with p | r
  · exact absurd hpc (Prologue.site_not_commit p.site)
  cases r with
  | idle s => exact absurd hpc (Idle.site_not s.site).1
  | loader l => exact absurd hpc (Loader.site_not l.site).1
  | store s => exact absurd hpc (Store.site_not s.site).1
  | softmax s => exact absurd hpc (Softmax.site_not s.site).1
  | corr c => exact absurd hpc (Correction.site_not c.site).1
  | mma m =>
    have hw : RoleKind.Warp .mma (warpOf L g) :=
      role_warp_run hpre hg (Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k
        (.mma m) hσ
    exact ⟨hw, m, t, ins, o, hJ, hi.1, hat, hc, hf⟩

/-! ### No role initializes a barrier -/

/-- Every barrier initialization of the kernel is listed. -/
theorem kernel_init_pcs : OpPcsFast kernel.code initOp initPcs = true := by
  decide +kernel

/-- **No role site is a barrier initialization**: the sites of every role, the softmax
placeholder's included, are outside the initializations' positions. -/
theorem Role.noInitSite (L : Launch) : Role.NoInitSite L := by
  intro g r ins hc
  by_contra hop
  have hpc := OpPcsFast.mem kernel_init_pcs hc (by simpa using hop)
  cases r with
  | idle s => exact (Idle.site_not s.site).2 hpc
  | loader d => exact (Loader.site_not d.site).2 hpc
  | mma d => exact Mma.site_not_init d.site hpc
  | store d => exact (Store.site_not d.site).2 hpc
  | softmax d => exact (Softmax.site_not d.site).2 hpc
  | corr d => exact (Correction.site_not d.site).2 hpc

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from TrackedCount =====
/-! # The shuffles of a thread along its run

A thread's shuffles before each state of its machine are a function of the state (`shfls`): the
prologue's four broadcasts (`Prologue.Site.shfls`), then the loader's rank broadcast at each
item's head (`Loader.shfls`, the item count after the last item), or the MMA warp's Q-descriptor
broadcast and the fourteen constant broadcasts of each item (`Mma.shA`, `6 n + 2` per item, in
the count formulas of `MmaCountsGen.lean`); the other roles broadcast nothing. Every shuffle is
at a shuffle site (`kernel_shfl_pcs`), and a step from a shuffle site is a shuffle, so the count
of the thread's shuffles is the state's (`shflJ_run`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

/-- The positions of the shuffles. -/
abbrev shflPcs : List Nat := Ref.Sites.shfl.toList

/-- Every shuffle of the kernel is listed. -/
theorem kernel_shfl_pcs : OpPcsFast kernel.code Op.isShfl shflPcs = true := by
  decide +kernel

/-! ### The prologue -/

namespace Prologue

/-- The prologue's shuffle sites. -/
@[expose] def Site.isShfl : Site → Bool
  | .shfl0 | .shfl1 | .shfl2 | .shfl3 => true
  | _ => false

/-- The prologue's shuffles before a site: warp 0's first two election groups come before the
rank broadcast. -/
@[expose] def Site.shfls : Site → Nat
  | .shfl0 => 0 | .shfl1 => 1 | .shfl2 => 2
  | .elect12 | .init320 | .fence0 | .shfl3 => 3
  | .elect e => if e.val < 2 then 3 else 4
  | .init j => if (groupOf j).val < 2 then 3 else 4
  | .fence1 | .clArrive | .clWait => 4

theorem site_shfl_pc (s : Site) (h : s.isShfl = false) : s.pc ∉ shflPcs := by
  cases s <;> simp only [Site.isShfl, reduceCtorEq] at h <;> site_decide

theorem shfls_elect : ∀ k : Fin 14, (afterGroup k).shfls = (Site.elect k).shfls ∧
    (Site.init (groupStart k)).shfls = (Site.elect k).shfls := by decide

theorem shfls_init : ∀ j : Fin 36, (initNext j).shfls = (Site.init j).shfls := by decide

variable {L : Launch} {g : Nat} {p : D} {e : Event}

/-- A prologue step moves the count by the site's shuffle; the hand-off is after all four. -/
theorem shfls_next {x : D ⊕ RoleKind} (hn : next L g p e = some (some x)) :
    (match x with
      | .inl p' => p'.site.shfls
      | .inr _ => 4) = p.site.shfls + if p.site.isShfl then 1 else 0 := by
  obtain ⟨s⟩ := p
  cases s <;> simp only [next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try split_ifs)
  all_goals first
    | (simp only [Nat.add_zero, (shfls_elect _).1, (shfls_elect _).2, shfls_init]; done)
    | simp_all [Site.shfls, Site.isShfl]

/-- At a prologue shuffle site the continuing event is a shuffle. -/
theorem next_shfl (hs : p.site.isShfl = true) {x} (hn : next L g p e = some (some x)) :
    Execution.isShfl e = true := by
  obtain ⟨s⟩ := p
  obtain ⟨pc, k⟩ := e
  cases s <;> simp only [Site.isShfl, reduceCtorEq] at hs <;> simp only [next] at hn <;>
    cases k <;> simp_all [Execution.isShfl]

end Prologue

/-! ### The loader -/

namespace Loader
open Work

/-- The loader's shuffles before a state: one per item head passed, the item count after the
last item. -/
@[expose] def shfls (L : Launch) (g : Nat) (d : D) : Nat :=
  match d.site with
  | .setMaxReg => 0
  | .head => d.i
  | .drain _ | .drainQ | .elTail | .arriveTail | .exit => T L g
  | _ => d.i + 1

theorem site_shfl_pc (s : Site) (h : s ≠ .head) : s.pc ∉ shflPcs := by
  cases s <;> first | exact absurd rfl h | (clear h; site_decide)

variable {L : Launch} {g : Nat} {d d' : D} {e : Event}

theorem shfls_itemEnd (h : d.i < T L g) : shfls L g (afterUse.itemEndOf L g d) = d.i + 1 := by
  unfold afterUse.itemEndOf
  split_ifs with h1
  · simp [shfls]
  · simp [shfls]; omega

theorem shfls_afterUse (u : UseK) (h : d.i < T L g) : shfls L g (afterUse L g d u) = d.i + 1 := by
  cases u <;> simp only [afterUse]
  all_goals (try split_ifs)
  all_goals first | (simp [shfls]; done) | exact shfls_itemEnd h

theorem shfls_afterCopy (u : UseK) (j : Fin 2) (h : d.i < T L g) :
    shfls L g (afterCopy L g d u j) = d.i + 1 := by
  unfold afterCopy
  split_ifs
  · simp [shfls]
  · exact shfls_afterUse u h

/-- A loader step moves the count by the head's broadcast. -/
theorem shfls_next (hi : Inv L g d) (hn : next L g d e = some (some d')) :
    shfls L g d' = shfls L g d + if d.site = .head then 1 else 0 := by
  obtain ⟨s, i, t, ks, ph, qp⟩ := d
  have hT : s.inItem = true → i < T L g := hi.item
  cases s <;> simp only [next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try split_ifs)
  all_goals first
    | (simp_all; done)
    | (rw [shfls_afterCopy _ _ (hT rfl)]; simp [shfls])
    | simp_all [shfls]

/-- At the head the continuing event is a shuffle. -/
theorem next_shfl (hs : d.site = .head) (hn : next L g d e = some (some d')) :
    Execution.isShfl e = true := by
  obtain ⟨s, i, t, ks, ph, qp⟩ := d
  obtain ⟨pc, k⟩ := e
  simp only at hs
  subst hs
  simp only [next] at hn
  cases k <;> simp_all [Execution.isShfl]

end Loader


/-! ### The MMA warp -/

namespace Mma

/-- The MMA warp's shuffle sites: the Q descriptor's broadcast and the constant broadcasts. -/
@[expose] def Site.isShfl : Site → Bool
  | .shflQ | .shfl _ => true
  | _ => false

/-- The shuffles before a site, without the `6 t` of the trips done: the Q descriptor's, then
an item's three before the loop, a trip's six and the five after the loop, by their item
positions (`Site.ord`). -/
@[expose] def shA (s : Site) : Nat :=
  (if s.phase = 0 then 0 else 1) + s.after 3 + s.after 4 + s.after 10 + s.inTrip 102 +
    s.inTrip 103 + s.inTrip 104 + s.inTrip 110 + s.inTrip 116 + s.inTrip 117 + s.after 206 +
    s.after 207 + s.after 208 + s.after 216 + s.after 217

/-- A shuffle site's event. -/
@[expose] def shflEv (s : Site) (_ : Bool) : Bool := s.isShfl

theorem check_shfl : check shA 6 2 shflEv allValid = true := by decide +kernel

/-- The MMA warp's shuffles before a state. -/
@[expose] def shfls (L : Launch) (d : D) : Nat := cnt L shA 6 2 d

theorem site_shfl_pc (s : Site) (h : s.isShfl = false) : s.pc ∉ shflPcs := by
  cases s <;> simp only [Site.isShfl, reduceCtorEq] at h <;> site_decide

variable {L : Launch} {g : Nat} {d d' : D} {e : Event}

theorem shfls_start (L : Launch) (b : Value) :
    shfls L ⟨.setMaxReg, 0, 0, b⟩ = 0 := by
  simp [shfls, cnt, shA, Site.after, Site.inTrip, Site.ord, Site.phase, Site.loop]

/-- An MMA step moves the count by the site's broadcast. -/
theorem shfls_next (hi : Inv L g d) (hp : d.site.phase = 0 → d.i = 0)
    (hn : next L g d e = some (some d')) :
    shfls L d' = shfls L d + if d.site.isShfl then 1 else 0 :=
  cnt_next check_shfl hi hp hn rfl

/-- At a shuffle site the continuing event is a shuffle. -/
theorem next_shfl (hs : d.site.isShfl = true) (hn : next L g d e = some (some d')) :
    Execution.isShfl e = true := by
  obtain ⟨s, i, t, base⟩ := d
  obtain ⟨pc, k⟩ := e
  cases s <;> simp only [Site.isShfl, reduceCtorEq] at hs <;> simp only [next] at hn <;>
    cases k <;> simp_all [Execution.isShfl]

/-- After the items, on the leader CTA every item of the cluster is done. -/
@[expose] def EndOk (L : Launch) (g : Nat) (d : D) : Prop :=
  d.site.phase = 2 → rank L g = 0 → totOf L ≤ work L g d.i

theorem phase_next : (∀ k, (kvNext k).phase = 1) ∧ (∀ k, (pNext k).phase = 1) ∧
    (∀ k, (shflNext k).phase = 1) ∧ (∀ k b, (p2Next k b).phase = 1) ∧
    (∀ b j, (mmaNext b j).phase = 1) ∧ (∀ b, (skipGrp b).phase = 1) := by decide

theorem afterCommit_end (c : Fin 12) (h : (afterCommit L g d c).site.phase = 2) :
    (afterCommit L g d c).i = d.i + 1 ∧ ¬ work L g (d.i + 1) < totOf L := by
  fin_cases c <;> simp only [afterCommit] at h ⊢ <;> (try split_ifs at h ⊢) <;>
    simp_all [Site.phase]

theorem endOk_next (h : EndOk L g d) (hn : next L g d e = some (some d')) : EndOk L g d' := by
  intro hp hr
  obtain ⟨s, i, t, base⟩ := d
  cases s <;> simp only [next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals (try (obtain ⟨h1, h2⟩ := afterCommit_end _ hp; rw [h1]; omega))
  all_goals (try simp only [firstItem] at hp ⊢)
  all_goals (try split_ifs at hp ⊢)
  all_goals (try simp only [phase_next.1, phase_next.2.1, phase_next.2.2.1,
    phase_next.2.2.2.1, phase_next.2.2.2.2.1, phase_next.2.2.2.2.2] at hp)
  all_goals simp_all [Site.phase, EndOk]

end Mma


/-! ### The other roles -/

theorem Store.site_not_shfl (s : Store.Site) : s.pc ∉ shflPcs := by cases s <;> site_decide
theorem Idle.site_not_shfl (s : Idle.Site) : s.pc ∉ shflPcs := by cases s <;> site_decide
theorem Correction.site_not_shfl (s : Correction.Site) : s.pc ∉ shflPcs := by
  cases s <;> site_decide
theorem Softmax.site_not_shfl (s : Softmax.Site) : s.pc ∉ shflPcs := by cases s <;> site_decide

/-! ### The thread's count -/

/-- Whether a thread's state is at a shuffle. -/
@[expose] def isShflSite : ThreadD → Bool
  | .inl p => p.site.isShfl
  | .inr (.loader d) => decide (d.site = .head)
  | .inr (.mma d) => d.site.isShfl
  | .inr _ => false

/-- The thread's shuffles before a state. -/
@[expose] def shflCnt (L : Launch) (g : Nat) : ThreadD → Nat
  | .inl p => p.site.shfls
  | .inr (.loader d) => 4 + Loader.shfls L g d
  | .inr (.mma d) => 4 + Mma.shfls L d
  | .inr _ => 4

/-- The run invariant of the shuffle count: the roles' counts, the count of shuffles, and the
MMA warp's end. -/
@[expose] def shflJ (L : Launch) (g : Nat) (d : ThreadD) (es : List Event) : Prop :=
  roleJ L g d es ∧ es.countP Execution.isShfl = shflCnt L g d ∧
    (match d with
      | .inr (.mma m) => Mma.EndOk L g m
      | _ => True)

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- A site that is not a shuffle site fires no shuffle. -/
theorem not_shfl_of {d : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hs : (code L g).pc d ∉ shflPcs) (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) e o) :
    Execution.isShfl e = false := by
  by_contra h
  exact hs (OpPcsFast.mem kernel_shfl_pcs hc (fires_shfl_op hf (by simpa using h)))

theorem shflJ_run (hpre : Pre P L mem0) (hg : g < L.threads) : RunInv L g (shflJ L g) where
  init := ⟨(roleJ_run hpre hg).init, rfl, trivial⟩
  step := by
    intro d d' pre e t u ins hJ hat hi hc hf hn
    obtain ⟨hR, hC, hE⟩ := hJ
    refine ⟨(roleJ_run hpre hg).step hR hat hi hc hf hn, ?_, ?_⟩
    · rw [List.countP_append, hC, List.countP_singleton]
      rcases d with p | r
      · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) = some (some d') at hn
        cases hx : Prologue.next L g p e with
        | none => rw [hx] at hn; cases hn
        | some x =>
          rw [hx] at hn
          cases x with
          | none => cases hn
          | some x =>
            have hs := Prologue.shfls_next hx
            have hev : Execution.isShfl e = p.site.isShfl := by
              cases hp : p.site.isShfl
              · exact not_shfl_of (d := .inl p) (Prologue.site_shfl_pc _ hp) hc hf
              · exact Prologue.next_shfl hp hx
            rw [hev]
            cases x with
            | inl p' =>
              simp only [Option.map_some, Option.bind_some, handoff, Option.some.injEq] at hn
              subst hn
              exact hs.symm
            | inr k =>
              simp only [Option.map_some, Option.bind_some, handoff] at hn
              simp only at hs
              cases k <;> simp only [Role.start, Option.map_some,
                Option.some.injEq] at hn <;> subst hn <;>
                simp [shflCnt, Loader.shfls, Loader.start, Mma.start, Mma.shfls_start] <;> omega
      · obtain ⟨r', rfl, hk⟩ := code_next_inr hn
        cases r with
        | loader l =>
          cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
          rename_i l'
          have hn' := next_role (fun _ _ h => Role.loader.inj h) hn
          have hev : Execution.isShfl e = decide (l.site = .head) := by
            by_cases hh : l.site = .head
            · simp only [hh, decide_true]; exact Loader.next_shfl hh hn'
            · simp only [hh, decide_false]
              exact not_shfl_of (d := .inr (.loader l)) (Loader.site_shfl_pc _ hh) hc hf
          rw [hev, shflCnt, shflCnt, Loader.shfls_next hi hn']
          by_cases hh : l.site = .head <;> simp [hh, Nat.add_assoc]
        | mma m =>
          cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
          rename_i m'
          have hn' := next_role (fun _ _ h => Role.mma.inj h) hn
          have hev : Execution.isShfl e = m.site.isShfl := by
            cases hh : m.site.isShfl
            · exact not_shfl_of (d := .inr (.mma m)) (Mma.site_shfl_pc _ hh) hc hf
            · exact Mma.next_shfl hh hn'
          rw [hev, shflCnt, shflCnt, Mma.shfls_next hi.1 hR.pre hn']
          cases m.site.isShfl <;> simp [Nat.add_assoc]
        | idle s =>
          cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
          rw [not_shfl_of (d := .inr (.idle s)) (Idle.site_not_shfl _) hc hf]; rfl
        | store s =>
          cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
          rw [not_shfl_of (d := .inr (.store s)) (Store.site_not_shfl _) hc hf]; rfl
        | softmax s =>
          cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
          rw [not_shfl_of (d := .inr (.softmax s)) (Softmax.site_not_shfl _) hc hf]; rfl
        | corr s =>
          cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
          rw [not_shfl_of (d := .inr (.corr s)) (Correction.site_not_shfl _) hc hf]; rfl
    · rcases d with p | r
      · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) = some (some d') at hn
        rcases d' with p' | r'
        · trivial
        cases r' <;> try trivial
        rename_i m'
        intro hp
        cases hx : Prologue.next L g p e with
        | none => rw [hx] at hn; cases hn
        | some x =>
          rw [hx] at hn
          rcases x with _ | _ | k
          · cases hn
          · simp [handoff] at hn
          · cases k <;> simp [handoff, Role.start] at hn
            subst hn
            simp [Mma.start, Mma.Site.phase] at hp
      · obtain ⟨r', rfl, hk⟩ := code_next_inr hn
        cases r with
        | mma m =>
          cases r' <;> simp only [Role.kind, reduceCtorEq] at hk
          exact Mma.endOk_next hE (next_role (fun _ _ h => Role.mma.inj h) hn)
        | _ => cases r' <;> trivial

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from Tracked =====
/-! # The machine follows every thread

The thread's machine gives up (`some none`) only at a shuffle that
does not return the value the state expects (`opv`: the shared base, the warp index, the
cluster rank, the CTA's rank, the Q descriptor, a descriptor word or a Tensor Memory column).
Every shuffle is a full-warp `shfl.sync.idx` from lane 0 whose operand is the state's expected
value (`shfl_form`), so a shuffle returns lane 0's operand (DEP-WARP-SHUFFLE) unless lane 0 exited
before it.

Lane 0's operand is the thread's own: the `n`-th shuffles of two lanes of a warp are at states
with the same shuffle count (`TrackedCount.lean`), which determines the site and the
coordinates the expected value depends on (`opv_eq`); and a lane at its exit has made more
shuffles than any lane of its warp makes (`exit_cnt`). By induction on the shuffle count, the
machine follows every thread (`tracked`). The softmax machine never gives up: it records the
words a Tensor Memory load returns, whatever they are, and stops only at a dead thread
(`Softmax.next_ne`). The barrier initializations' facts follow (`initFacts'`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

/-- The value a state's shuffle broadcasts from lane 0 (`b32 0` away from a shuffle). -/
@[expose] def opv (L : Launch) (g : Nat) : ThreadD → Value
  | .inl p => match p.site with
    | .shfl0 => Prologue.sb L 0
    | .shfl1 | .shfl2 => b32 (warpOf L g)
    | .shfl3 => b32 (rankOf L g)
    | _ => b32 0
  | .inr (.loader _) => b32 (Work.rank L g)
  | .inr (.mma d) => match d.site with
    | .shflQ => b32 (Mma.qLo L false)
    | .shfl k => Mma.shflVal L d k
    | _ => b32 0
  | .inr _ => b32 0

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- A full-warp broadcast from lane 0 of a register valued `v`. -/
theorem shfl_at {pc dst r : Nat} {ty : Option DType} {mask : Opnd} {v : Value} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (hcode : kernel.code[pc]? = some ⟨none, .warp ⟨.shfl .idx, ty, [some dst],
      [.reg r, .imm 0, .imm 31], some mask⟩⟩)
    (hv : t.regs r = some v)
    (hc : kernel.code[pc]? = some ins) (hf : Fires pc (eventTmpl asms L g t ins.op) e o)
    (hs : Execution.isShfl e = true) : ∃ recv ok, e = ⟨pc, .shfl .idx v 0 31 recv ok⟩ := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact fires_shfl_idx (p := none) hv hf hs

/-- The source register of the loader's rank broadcast. -/
theorem Loader.rRank_eq : Loader.rRank = 338 := by decide +kernel

/-- The MMA warp's broadcast sources hold the broadcast values. -/
theorem Mma.shflSrc_mem {L : Launch} {g : Nat} {d : Mma.D} {k : Fin 14} (hs : d.site = .shfl k) :
    (Mma.shflSrc k, Mma.shflVal L d k) ∈ Mma.regTbl L g d := by
  obtain ⟨s, i, tt, base⟩ := d
  simp only at hs
  subst hs
  fin_cases k <;> simp [Mma.regTbl, Mma.siteTbl, Mma.shflVal, Mma.shflSrc]

/-- **A shuffle at a state broadcasts the state's value.** -/
theorem shfl_form {d : ThreadD} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD d t) (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) e o)
    (hs : Execution.isShfl e = true) :
    isShflSite d = true ∧
      ∃ recv ok, e = ⟨(code L g).pc d, .shfl .idx (opv L g d) 0 31 recv ok⟩ := by
  rcases d with p | r
  · obtain ⟨s⟩ := p
    cases hss : s.isShfl
    · exact absurd hs (by
        rw [not_shfl_of (d := .inl ⟨s⟩) (Prologue.site_shfl_pc _ hss) hc hf]; simp)
    refine ⟨hss, ?_⟩
    have hat' : Prologue.AtD L g ⟨s⟩ t := hat
    cases s <;> simp only [Prologue.Site.isShfl, reduceCtorEq] at hss
    · exact shfl_at Cert.Shard0.code_shfl_0 hat'.2.2.2.2.2 hc hf hs
    · exact shfl_at Cert.Shard0.code_shfl_1 hat'.2.2.2.2.2.2 hc hf hs
    · exact shfl_at Cert.Shard0.code_shfl_2 hat'.2.2.2.2.2.2 hc hf hs
    · exact shfl_at Cert.Shard0.code_shfl_3 hat'.2.2.2.2.2.2.2 hc hf hs
  · cases r with
    | loader l =>
      by_cases hh : l.site = .head
      · obtain ⟨s, i, tt, ks, ph, qp⟩ := l
        simp only at hh
        subst hh
        have hat' : Loader.AtD L g ⟨.head, i, tt, ks, ph, qp⟩ t := hat
        have hr := hat'.2.2.2.2.1.1.2.2.1
        rw [Loader.rRank_eq] at hr
        exact ⟨by simp [isShflSite], shfl_at Cert.Shard0.code_shfl_4 hr hc hf hs⟩
      · exact absurd hs (by
          rw [not_shfl_of (d := .inr (.loader l)) (Loader.site_shfl_pc _ hh) hc hf]; simp)
    | mma m =>
      cases hss : m.site.isShfl
      · exact absurd hs (by
          rw [not_shfl_of (d := .inr (.mma m)) (Mma.site_shfl_pc _ hss) hc hf]; simp)
      have hat' : Mma.AtD L g m t := hat
      have hR := Mma.atD_regs hat'
      obtain ⟨s, i, tt, base⟩ := m
      cases s <;> simp only [Mma.Site.isShfl, reduceCtorEq] at hss
      · exact ⟨rfl, shfl_at Cert.Shard1.code_shfl_5
          (Mma.RegsHold.mem hR (v := b32 (Mma.qLo L false)) (by simp [Mma.regTbl])) hc hf hs⟩
      · rename_i k
        have hv := Mma.RegsHold.mem hR (Mma.shflSrc_mem (d := ⟨.shfl k, i, tt, base⟩) rfl)
        refine ⟨rfl, ?_⟩
        fin_cases k
        · exact shfl_at Cert.Shard1.code_shfl_6 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_7 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_8 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_9 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_10 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_11 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_12 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_13 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_14 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_15 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_16 hv hc hf hs
        · exact shfl_at Cert.Shard1.code_shfl_17 hv hc hf hs
        · exact shfl_at Cert.Shard2.code_shfl_18 hv hc hf hs
        · exact shfl_at Cert.Shard2.code_shfl_19 hv hc hf hs
    | idle x => exact absurd hs (by
        rw [not_shfl_of (d := .inr (.idle x)) (Idle.site_not_shfl _) hc hf]; simp)
    | store x => exact absurd hs (by
        rw [not_shfl_of (d := .inr (.store x)) (Store.site_not_shfl _) hc hf]; simp)
    | softmax x => exact absurd hs (by
        rw [not_shfl_of (d := .inr (.softmax x)) (Softmax.site_not_shfl _) hc hf]; simp)
    | corr x => exact absurd hs (by
        rw [not_shfl_of (d := .inr (.corr x)) (Correction.site_not_shfl _) hc hf]; simp)


/-! ### The machine continues past a shuffle of the expected value -/

/-- A role's successor, mapped into the thread's states, is not `some none` when the role's own
successor is not. -/
theorem map_next_ne {α β : Type} {o : Option (Option α)} (F : α → β) (h : o ≠ some none) :
    o.map (Option.map F) ≠ some none := by
  rcases o with _ | _ | a
  · simp
  · exact absurd rfl h
  · simp

theorem Store.next_ne (L : Launch) (g : Nat) (d : Store.D) (e : Event) :
    Store.next L g d e ≠ some none := by
  intro h; unfold Store.next at h; repeat' split at h
  all_goals simp_all

theorem Correction.next_ne (L : Launch) (g : Nat) (d : Correction.D) (e : Event) :
    Correction.next L g d e ≠ some none := by
  intro h; unfold Correction.next at h; repeat' split at h
  all_goals simp_all

/-- The event a shuffle state expects: lane 0's broadcast of the state's value. -/
@[expose] def ShflOk (L : Launch) (g : Nat) (d : ThreadD) (e : Event) : Prop :=
  Execution.isShfl e = true → ∃ pc, e = ⟨pc, .shfl .idx (opv L g d) 0 31 (opv L g d) true⟩

/-- **The machine continues** at a state of a thread whose role is composed, after an event
that is not a shuffle or is lane 0's broadcast of the expected value. -/
theorem next_ne {d : ThreadD} {e : Event} (hi : (code L g).inv d)
    (hcomp : (Role.start L g (RoleKind.ofWarp (warpOf L g))).isSome = true)
    (hok : ShflOk L g d e) :
    (code L g).next d e ≠ some none := by
  rcases d with p | r
  · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) ≠ some none
    obtain ⟨s⟩ := p
    intro h
    cases hx : Prologue.next L g ⟨s⟩ e with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      cases x with
      | some x =>
        cases x with
        | inl p' => simp [handoff] at h
        | inr k =>
          have hk : k = RoleKind.ofWarp (warpOf L g) := by
            cases s <;> simp only [Prologue.next] at hx
            all_goals (repeat' split at hx) <;> simp_all
          subst hk
          simp only [Option.map_some, Option.bind_some, handoff] at h
          cases hst : Role.start L g (RoleKind.ofWarp (warpOf L g)) with
          | none => rw [hst] at hcomp; cases hcomp
          | some r => rw [hst] at h; cases h
      | none =>
        have hsh : Execution.isShfl e = true := by
          obtain ⟨pc, k⟩ := e
          cases s <;> simp only [Prologue.next] at hx <;> cases k <;>
            simp_all [Execution.isShfl]
        obtain ⟨pc, rfl⟩ := hok hsh
        cases s <;> simp [Prologue.next, opv, Prologue.sb, b32] at hx
  · cases r with
    | idle s =>
      apply map_next_ne
      intro h; obtain ⟨site⟩ := s; cases site <;> simp [Idle.next] at h
    | loader l =>
      apply map_next_ne
      intro h
      by_cases hs : Execution.isShfl e = true
      · obtain ⟨pc, rfl⟩ := hok hs
        obtain ⟨s, i, tt, ks, ph, qp⟩ := l
        cases s <;> simp [Loader.next, opv, b32, Work.rank] at h
      · obtain ⟨s, i, tt, ks, ph, qp⟩ := l
        obtain ⟨pc, k⟩ := e
        cases s <;> simp only [Loader.next] at h
        all_goals (repeat' split at h)
        all_goals simp_all [Execution.isShfl]
    | mma m =>
      apply map_next_ne
      intro h
      by_cases hs : Execution.isShfl e = true
      · obtain ⟨pc, rfl⟩ := hok hs
        obtain ⟨s, i, tt, base⟩ := m
        cases s <;> simp only [Mma.next, opv] at h
        all_goals (repeat' split at h)
        all_goals simp_all
      · obtain ⟨s, i, tt, base⟩ := m
        obtain ⟨pc, k⟩ := e
        cases s <;> simp only [Mma.next] at h
        all_goals (repeat' split at h)
        all_goals simp_all [Execution.isShfl]
    | store x => exact map_next_ne _ (Store.next_ne L g x e)
    | corr x => exact map_next_ne _ (Correction.next_ne L g x e)
    | softmax x => exact map_next_ne _ (Softmax.next_ne L g x e)


/-! ### Lanes at the same shuffle count -/

namespace Mma

theorem shfl_cnt (k : Fin 14) :
    shA (.shfl k) = (if k.val < 9 then 1 + k.val else k.val - 5) ∧
      (Site.shfl k).loop = (if k.val < 3 then 0 else 1) ∧
      region (.shfl k) = (if k.val < 3 then 1 else if k.val < 9 then 2 else 3) := by
  revert k; decide

theorem shflQ_cnt : shA .shflQ = 0 ∧ Site.shflQ.loop = 0 := by decide

theorem shflVal_congr {L : Launch} {d d' : D} (hi : d.i = d'.i) (ht : d.t = d'.t)
    (k : Fin 14) : shflVal L d k = shflVal L d' k := by
  fin_cases k <;> simp [shflVal, hi, ht]

/-- The shuffles before a broadcast `k` at trip `t` of item `i`, past the item's start. -/
theorem shfl_shfls {L : Launch} {g : Nat} {d : D} {k : Fin 14} (hs : d.site = .shfl k)
    (hi : Inv L g d) (hT : 1 ≤ trips L) :
    ∃ x, shfls L d = (6 * trips L + 2) * d.i + 1 + x ∧ x < 6 * trips L + 2 ∧
      x = (if k.val < 9 then k.val else k.val - 6) + 6 * d.t ∧
      (k.val < 3 → d.t = 0) ∧ (3 ≤ k.val → k.val < 9 → d.t + 1 < trips L) ∧
      (9 ≤ k.val → d.t + 1 = trips L) := by
  obtain ⟨hA, hl, hr⟩ := shfl_cnt k
  have htr := hi.trip
  unfold TripOk at htr
  rw [hs, hr] at htr
  simp only [shfls, cnt, hs, hA, hl]
  split_ifs at htr ⊢
  all_goals (try simp only at htr)
  all_goals exact ⟨_, by ring_nf; try omega, by omega, rfl, by omega, by omega, by omega⟩

/-- **Two broadcast states at the same count** are at the same broadcast, item and trip. -/
theorem shfl_decode {L : Launch} {g h : Nat} {d d' : D} (hT : 1 ≤ trips L)
    (hi : Inv L g d) (hi' : Inv L h d') (hp : d.site.phase = 0 → d.i = 0)
    (hp' : d'.site.phase = 0 → d'.i = 0) (hs : d.site.isShfl = true)
    (hs' : d'.site.isShfl = true) (hc : shfls L d = shfls L d') :
    (d.site = .shflQ ∧ d'.site = .shflQ) ∨
      (∃ k, d.site = .shfl k ∧ d'.site = .shfl k ∧ d.i = d'.i ∧ d.t = d'.t) := by
  have hq : ∀ {x : D}, x.site = .shflQ → (x.site.phase = 0 → x.i = 0) → shfls L x = 0 := by
    intro x hx hpx
    simp [shfls, cnt, hx, shflQ_cnt.1, shflQ_cnt.2, hpx (by rw [hx]; rfl)]
  obtain ⟨s, i, t, b⟩ := d
  obtain ⟨s', i', t', b'⟩ := d'
  simp only at hs hs' hp hp' hc ⊢
  cases s <;> simp only [Site.isShfl, reduceCtorEq] at hs <;>
    cases s' <;> simp only [Site.isShfl, reduceCtorEq] at hs'
  · exact .inl ⟨rfl, rfl⟩
  · rename_i k
    obtain ⟨x, hx, -⟩ := shfl_shfls (d := ⟨.shfl k, i', t', b'⟩) rfl hi' hT
    rw [hq (x := ⟨.shflQ, i, t, b⟩) rfl hp] at hc
    omega
  · rename_i k
    obtain ⟨x, hx, -⟩ := shfl_shfls (d := ⟨.shfl k, i, t, b⟩) rfl hi hT
    rw [hq (x := ⟨.shflQ, i', t', b'⟩) rfl hp'] at hc
    omega
  · rename_i k k'
    obtain ⟨x, hx, hxl, hxe, h1, h2, h3⟩ := shfl_shfls (d := ⟨.shfl k, i, t, b⟩) rfl hi hT
    obtain ⟨x', hx', hxl', hxe', h1', h2', h3'⟩ :=
      shfl_shfls (d := ⟨.shfl k', i', t', b'⟩) rfl hi' hT
    simp only at hx hx' hxe hxe' h1 h2 h3 h1' h2' h3'
    have hii : i = i' := by
      have e1 : ((6 * trips L + 2) * i + x) / (6 * trips L + 2) = i := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hxl, Nat.add_zero]
      have e2 : ((6 * trips L + 2) * i' + x') / (6 * trips L + 2) = i' := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hxl', Nat.add_zero]
      rw [← e1, ← e2]
      congr 1
      omega
    subst hii
    have hk : k = k' := by
      apply Fin.ext
      split_ifs at hxe hxe' <;> omega
    subst hk
    refine .inr ⟨k, rfl, rfl, rfl, ?_⟩
    split_ifs at hxe hxe' <;> omega

end Mma


theorem RoleKind.warp_unique {k k' : RoleKind} {w : Nat} (h : k.Warp w) (h' : k'.Warp w) :
    k = k' := by
  cases k <;> cases k' <;> simp only [RoleKind.Warp] at h h' <;> first | rfl | omega

theorem shflCnt_role (L : Launch) (g : Nat) (r : Role) : 4 ≤ shflCnt L g (.inr r) := by
  cases r <;> simp [shflCnt]

theorem trips_pos (hpre : Pre P L mem0) : 1 ≤ Mma.trips L := by
  have := skOf_eq hpre; have := hpre.skPos
  unfold Mma.trips; omega

/-- **Two lanes of a warp at the same shuffle count broadcast the same value.** -/
theorem opv_eq (hpre : Pre P L mem0) {g h : Nat} (hw : SameWarp L g h) {dg dh : ThreadD}
    {eg eh : List Event} (hJg : shflJ L g dg eg) (hJh : shflJ L h dh eh)
    (hig : (code L g).inv dg) (hih : (code L h).inv dh)
    (hkg : ∀ r, dg = .inr r → r.kind.Warp (warpOf L g))
    (hkh : ∀ r, dh = .inr r → r.kind.Warp (warpOf L h))
    (hsg : isShflSite dg = true) (hsh : isShflSite dh = true)
    (hc : shflCnt L g dg = shflCnt L h dh) : opv L g dg = opv L h dh := by
  have hwe : warpOf L g = warpOf L h := hw.2
  have hce : ctaOf L g = ctaOf L h := hw.1.2.2
  rcases dg with pg | rg <;> rcases dh with ph | rh
  · obtain ⟨sg⟩ := pg
    obtain ⟨sh⟩ := ph
    cases sg <;> simp only [isShflSite, Prologue.Site.isShfl, reduceCtorEq] at hsg <;>
      cases sh <;> simp only [isShflSite, Prologue.Site.isShfl, reduceCtorEq] at hsh <;>
      simp only [shflCnt, Prologue.Site.shfls] at hc <;>
      first | omega | simp [opv, hwe, rankOf, hce]
  · have := shflCnt_role L h rh
    obtain ⟨sg⟩ := pg
    have hc' : sg.shfls = shflCnt L h (.inr rh) := hc
    cases sg <;> simp only [isShflSite, Prologue.Site.isShfl, reduceCtorEq] at hsg <;>
      simp only [Prologue.Site.shfls] at hc' <;> omega
  · have := shflCnt_role L g rg
    obtain ⟨sh⟩ := ph
    have hc' : shflCnt L g (.inr rg) = sh.shfls := hc
    cases sh <;> simp only [isShflSite, Prologue.Site.isShfl, reduceCtorEq] at hsh <;>
      simp only [Prologue.Site.shfls] at hc' <;> omega
  · have hk := RoleKind.warp_unique (hkg rg rfl) (hwe ▸ hkh rh rfl)
    cases rg <;> cases rh <;> simp only [Role.kind, reduceCtorEq] at hk <;>
      simp only [isShflSite, Bool.false_eq_true] at hsg
    · simp [opv, Work.rank, hce]
    · rename_i m m'
      simp only [shflCnt, Nat.add_left_cancel_iff] at hc
      rcases Mma.shfl_decode (trips_pos hpre) hig.1 hih.1 hJg.1.pre hJh.1.pre hsg hsh hc with
        ⟨h1, h2⟩ | ⟨k, h1, h2, h3, h4⟩
      · simp [opv, h1, h2]
      · simp only [opv, h1, h2]
        exact Mma.shflVal_congr h3 h4 k


/-! ### A lane at its exit has made every shuffle of its warp -/

theorem Prologue.site_ne_exit (s : Prologue.Site) : s.pc ≠ Ref.Sites.exit_0 := by
  cases s <;> site_decide

theorem Loader.site_exit (s : Loader.Site) : s.pc = Ref.Sites.exit_0 → s = .exit := by
  cases s with
  | exit => intro _; rfl
  | _ => intro h; exact absurd h (by site_decide)

theorem Mma.site_exit (s : Mma.Site) : s.pc = Ref.Sites.exit_0 → s = .exit := by
  cases s with
  | exit => intro _; rfl
  | _ => intro h; exact absurd h (by site_decide)

theorem Mma.shfls_exit {L : Launch} {d : Mma.D} (hs : d.site = .exit) :
    Mma.shfls L d = (6 * Mma.trips L + 2) * d.i + 1 := by
  simp [Mma.shfls, Mma.cnt, hs, Mma.shA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.ord,
    Mma.Site.loop, Mma.Site.phase]

/-- **A lane at its exit has made more shuffles** than any lane of its warp at a shuffle. -/
theorem exit_cnt (hpre : Pre P L mem0) {g h : Nat} (hw : SameWarp L g h) {dg dh : ThreadD}
    {eg eh : List Event} (hJg : shflJ L g dg eg) (hJh : shflJ L h dh eh)
    (hig : (code L g).inv dg) (hih : (code L h).inv dh)
    (hkg : ∀ r, dg = .inr r → r.kind.Warp (warpOf L g))
    (hkh : ∀ r, dh = .inr r → r.kind.Warp (warpOf L h))
    (hsg : isShflSite dg = true) (hx : (code L h).pc dh = Ref.Sites.exit_0) :
    shflCnt L g dg < shflCnt L h dh := by
  have hwe : warpOf L g = warpOf L h := hw.2
  have hce : ctaOf L g = ctaOf L h := hw.1.2.2
  rcases dh with ph | rh
  · exact absurd hx (Prologue.site_ne_exit ph.site)
  have h4 := shflCnt_role L h rh
  rcases dg with pg | rg
  · obtain ⟨sg⟩ := pg
    have hc' : shflCnt L g (.inl ⟨sg⟩) = sg.shfls := rfl
    rw [hc']
    cases sg <;> simp only [isShflSite, Prologue.Site.isShfl, reduceCtorEq] at hsg <;>
      simp only [Prologue.Site.shfls] <;> omega
  have hk := RoleKind.warp_unique (hkg rg rfl) (hwe ▸ hkh rh rfl)
  cases rg <;> cases rh <;> simp only [Role.kind, reduceCtorEq] at hk <;>
    simp only [isShflSite, Bool.false_eq_true, decide_eq_true_eq] at hsg
  · rename_i l l'
    have hs := Loader.site_exit l'.site hx
    have hT : l.i < Work.T L g := hig.item (by rw [hsg]; rfl)
    have hTe : Work.T L g = Work.T L h := by
      simp only [Work.T, Work.cid, clusterOf, ctaOf] at hT ⊢
      simp only [ctaOf] at hce
      rw [hce]
    simp only [shflCnt, Loader.shfls, hsg, hs]
    omega
  · rename_i m m'
    have hs := Mma.site_exit m'.site hx
    have hP : 0 < 6 * Mma.trips L + 2 := by omega
    simp only [shflCnt, Mma.shfls_exit hs]
    cases hq : m.site with
    | shflQ =>
      have := hJg.1.pre (by rw [hq]; rfl)
      simp [Mma.shfls, Mma.cnt, hq, Mma.shflQ_cnt.1, Mma.shflQ_cnt.2, this]
    | shfl k =>
      obtain ⟨x, hx1, hx2, -⟩ := Mma.shfl_shfls hq hig.1 (trips_pos hpre)
      obtain ⟨hwk, hr⟩ := hig.1.i (by rw [hq]; trivial)
      have hE := hJh.2.2 (by rw [hs]; rfl)
      have hre : Mma.rank L h = Mma.rank L g := by
        simp only [Mma.rank, ctaOf] at hr hce ⊢; rw [hce]
      have hwke : ∀ i, Mma.work L h i = Mma.work L g i := by
        intro i; simp only [Mma.work, clusterOf, ctaOf] at hce ⊢; rw [hce]
      have hlt := hE (hre ▸ hr)
      rw [hwke] at hlt
      have hii : m.i + 1 ≤ m'.i := by
        by_contra hc
        have : m'.i * Mma.clusters L ≤ m.i * Mma.clusters L :=
          Nat.mul_le_mul_right _ (by omega)
        simp only [Mma.work] at hwk hlt
        omega
      have := Nat.mul_le_mul_left (6 * Mma.trips L + 2) hii
      rw [hx1]
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    | _ => simp [hq, Mma.Site.isShfl] at hsg


/-! ### Every lane of a composed warp is followed -/

/-- The only `ret` of the kernel (the kernel has no `exit`). -/
@[expose] def retOp : Op → Bool
  | .ret | .exit => true
  | _ => false

/-- An instruction that fires the exit event is a `ret` or an `exit`. -/
theorem retOp_of_fires {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {pc : Nat} {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    (hk : e.kind = .exit) : retOp op = true := by
  rcases fires_exit_op hf hk with rfl | rfl <;> rfl

theorem kernel_ret_pcs : OpPcsFast kernel.code retOp [Ref.Sites.exit_0] = true := by
  decide +kernel

/-- Every warp's role is composed. -/
theorem comp_of (L : Launch) (g : Nat) :
    (Role.start L g (RoleKind.ofWarp (warpOf L g))).isSome = true := by
  generalize RoleKind.ofWarp (warpOf L g) = k
  cases k <;> rfl

variable {X : Execution}

/-- **The machine follows every lane of a warp of a composed role.** By induction on the
shuffle count: a lane's machine continues up to its `n`-th shuffle, which returns lane 0's
`n`-th operand, the lane's own expected value. -/
theorem tracked_shfl (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) {g : Nat} :
    ∀ n h, SameWarp L g h → ∀ j, ((X.tr h).take j).countP Execution.isShfl ≤ n →
      Frame.stateAt (code L) X h j ≠ some none := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have hpos : 0 < L.block := by rw [hpre.block]; decide
  -- the facts of a followed state before an event
  have facts : ∀ {h k : Nat} {d : ThreadD} {e : Event}, X.get (h, k) = some e →
      Frame.stateAt (code L) X h k = some (some d) →
      ∃ t ins o, (code L h).AtD d t ∧ (code L h).inv d ∧
        kernel.code[(code L h).pc d]? = some ins ∧
        Fires ((code L h).pc d) (eventTmpl asms L h t ins.op) e o ∧
        shflJ L h d ((X.tr h).take k) ∧ (∀ r, d = .inr r → r.kind.Warp (warpOf L h)) := by
    intro h k d e he hσ
    have hh := Frame.lt_of_get hX he
    have hk : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := Frame.fired_site hC hX he hσ (.inl rfl)
    refine ⟨t, ins, o, hat, hi, hc, hf, RunInv.holds_of hC hX hh (shflJ_run hpre hh) hk hσ, ?_⟩
    rintro r rfl
    exact role_warp_run hpre hh (Frame.trace (C := code L) hC hX hh) k r hσ
  -- a non-ub event at a state that is not `some none` is at a followed state
  have live : ∀ {h k : Nat} {e : Event}, X.get (h, k) = some e → (∀ pc f, e ≠ ⟨pc, .ub f⟩) →
      Frame.stateAt (code L) X h k ≠ some none →
      ∃ d, Frame.stateAt (code L) X h k = some (some d) := by
    intro h k e he hub hne
    rcases Frame.fired hC hX he with ⟨σ, o, hσ, -⟩ | ⟨-, pc, f, rfl⟩
    · rcases σ with _ | d
      · exact absurd hσ hne
      · exact ⟨d, hσ⟩
    · exact absurd rfl (hub pc f)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro h hgh j
  induction j with
  | zero => intro _; rw [Frame.stateAt_zero]; simp
  | succ j ihj =>
    intro hcnt
    by_cases hj : j < (X.tr h).length
    · obtain ⟨e, he⟩ : ∃ e, (X.tr h)[j]? = some e := ⟨_, List.getElem?_eq_getElem hj⟩
      have htake : (X.tr h).take (j + 1) = (X.tr h).take j ++ [e] := by
        rw [List.take_add_one, he]; rfl
      rw [htake, List.countP_append] at hcnt
      have hprev := ihj (by omega)
      rw [Frame.stateAt_succ he]
      cases hσ : Frame.stateAt (code L) X h j with
      | none => intro h; cases h
      | some σ =>
        cases σ with
        | none => exact absurd hσ hprev
        | some d =>
        have he' : X.get (h, j) = some e := he
        obtain ⟨t, ins, o, hat, hi, hc, hf, hJ, hk⟩ := facts he' hσ
        simp only [Option.bind_some]
        refine next_ne hi (comp_of L h) ?_
        intro hs
        obtain ⟨hss, recv, ok, rfl⟩ := shfl_form hat hc hf hs
        -- the shuffle's index and lane 0's operand
        set n' := ((X.tr h).take j).countP Execution.isShfl with hn'
        have hlt : n' < n := by simp [Execution.isShfl] at hcnt; omega
        have hK : X.ShflK (h, j) n' := ⟨⟨_, _, _, _, _, _, _, he'⟩, rfl⟩
        obtain ⟨hok, hsrc⟩ := hX.shfl h j n' _ .idx _ 0 31 recv ok he' hK
        have hsrc0 : shflSource .idx (laneOf L h) 0 31 = (0, true) := by simp [shflSource]
        rw [hsrc0] at hok hsrc
        simp only [Nat.add_zero] at hok hsrc
        obtain ⟨hw0, -⟩ := laneZero_sameWarp hpos (Frame.lt_of_get hX he')
        have hg0 : SameWarp L g (h - laneOf L h) := Step.sameWarp_trans hgh hw0
        have hcnt0 : shflCnt L h d = n' := by rw [hn', hJ.2.1]
        suffices hr : recv = opv L h d by rw [hr, hok]; exact ⟨_, rfl⟩
        rcases hsrc with ⟨j0, pc0, b0, c0, r0, o0, hK0, he0⟩ | ⟨k0, pc0, hex, hcx⟩
        · -- lane 0's `n'`-th shuffle broadcasts its expected value, the lane's own
          have hc0 : ((X.tr (h - laneOf L h)).take j0).countP Execution.isShfl = n' := hK0.2
          obtain ⟨d0, hσ0⟩ := live he0 nofun (ihn n' hlt _ hg0 j0 hc0.le)
          obtain ⟨t0, ins0, o0', hat0, hi0, hc0', hf0, hJ0, hk0⟩ := facts he0 hσ0
          obtain ⟨hss0, recv0, ok0, he0'⟩ := shfl_form hat0 hc0' hf0 (by simp [Execution.isShfl])
          simp only [Event.mk.injEq, Kind.shfl.injEq] at he0'
          obtain ⟨-, -, hrecv, -⟩ := he0'
          have heq := opv_eq hpre hw0 hJ hJ0 hi hi0 hk hk0 hss hss0
            (by rw [hcnt0, hJ0.2.1.symm.trans hc0])
          rw [heq, hrecv]
        · -- lane 0 did not exit before its `n'`-th shuffle
          exfalso
          obtain ⟨d0, hσ0⟩ := live hex nofun (ihn n' hlt _ hg0 k0 hcx)
          obtain ⟨t0, ins0, o0', hat0, hi0, hc0', hf0, hJ0, hk0⟩ := facts hex hσ0
          have hret : retOp ins0.op = true := by
            exact retOp_of_fires hf0 rfl
          have hpc := OpPcsFast.mem kernel_ret_pcs hc0' hret
          simp only [List.mem_singleton] at hpc
          have := exit_cnt hpre hw0 hJ hJ0 hi hi0 hk hk0 hss hpc
          rw [hcnt0, ← hJ0.2.1] at this
          omega
    · have h1 : (X.tr h).take (j + 1) = (X.tr h).take j := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      rw [h1] at hcnt
      rw [Frame.stateAt_of_le (by omega)]
      rw [← Frame.stateAt_of_le (C := code L) (X := X) (g := h) (k := j) (by omega)]
      exact ihj hcnt


/-- **The machine follows every thread** at each of its events. -/
theorem tracked (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) :
    Frame.Tracked (code L) X :=
  fun g k hg => tracked_shfl hpre hX _ g ⟨⟨hg, hg, rfl⟩, rfl⟩ k le_rfl

/-- The barrier initializations' facts. -/
theorem initFacts' (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) :
    InitFacts L X :=
  initFacts hpre hX (tracked hpre hX) (Role.noInitSite L)

end
end PTX.Kernels.FlashAttn4Fwd.Proof
