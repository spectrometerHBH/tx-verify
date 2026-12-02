-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.OutputRing.Order
public import Lemmas.Hw.Step.Released
public import Kernels.Fp16Gemm8192.Proof.Progress.Cluster
public import Lemmas.Hw.Clc.ClcCompleteConsistentLaunch
import Kernels.Fp16Gemm8192.Proof.Progress.Next
import Lemmas.Hw.Tmem.AllocResultDependency
import Kernels.Fp16Gemm8192.Proof.Progress.Tmem
import Lemmas.Hw.Tmem.TmemResourceReady
import Kernels.Fp16Gemm8192.Proof.Support
import Lemmas.Hw.Step.WarpElect
import Lemmas.Hw.Step.WarpShfl
import Lemmas.Hw.Step.WarpBar

public section

section
namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.Tmem.Pair

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A completed allocation either has a result or leaves the representative lane at its ready
result store. -/
theorem allocation_publication (_hpre : Pre P L mem0) (ht : ThreadFacts L X)
    (hX : Consistent L kernel Prod mem0 X) (hub : ¬ HasUb X)
    {i : EvId} {pc : Nat} {group : CtaGroup} {dst : Option Loc} {count : Nat}
    (he : X.get i = some ⟨pc, .tc (.resource group dst (.alloc count))⟩)
    (hr : ReturnReady L X i) :
    (∃ store addr, AllocResult L X store i addr) ∨
      ∃ g w, SameWarp L i.1 g ∧ V5.Frame.Pending L X g ∧ Step.Released L X g ∧
        V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inl ⟨.allocWrite, w⟩)) := by
  obtain ⟨cta, r, hrec, lane, hlane⟩ := hr.1
  have hv := ((hX.tmemPair.1 cta).1 r hrec).2.2
  have hp := hv.2.2.1 lane
  rw [hlane, he] at hp
  obtain ⟨hpc, hgroup, hdst, hreq⟩ := by
    simpa only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq]
      using hp.symm
  have hwarp := WarpRequest.event_sameWarp hv lane 0
  rw [hlane] at hwarp
  let g := (r.own.event L 0).1
  let j := (r.own.event L 0).2
  have hget := hv.2.2.1 0
  rw [hpc, hgroup, hdst, hreq] at hget
  change X.get (g, j) = some ⟨pc, .tc (.resource group dst (.alloc count))⟩ at hget
  have hg := hwarp.1.2.1
  have hlen : j < (X.tr g).length := len_of_get hget
  obtain ⟨hwg, _, _, hshape, _⟩ := ht.tmem_event hg (noUb_of hub g) hget
  have hzero : g % L.block = 0 := by
    have hmod : g % L.block = r.own.warp * 32 := by
      have hlt : r.own.warp * 32 < L.block := by have := hv.2.1; omega
      simp only [g, WarpRequest.event, Fin.val_zero, Nat.add_zero]
      rw [Nat.mul_comm r.own.cta, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    change g % L.block / 32 = 0 at hwg
    rw [hmod, Nat.mul_div_cancel _ (by decide)] at hwg
    simp [hmod, hwg]
  have hcount : tmemOps ((X.tr g).take j) = 0 := by
    have hn := lt_of_tmemShape hshape
    generalize tmemOps ((X.tr g).take j) = n at hshape hn
    interval_cases n <;> simp_all [TmemShape]
  have hlead : laneOf L g = 0 := by simp [laneOf, hzero]
  have hnu : NoUb (X.tr g) := fun e he f hk => by
    obtain ⟨k, hk'⟩ := List.mem_iff_getElem?.mp he
    exact noUb_of hub g k e.pc f (by rw [Execution.get, hk']; cases e; cases hk; rfl)
  obtain ⟨w, hs, h20, hstore21⟩ := ht.alloc_pub hg hzero hnu hget
  let d : Prologue.D := ⟨.alloc, w⟩
  have hsite : d.site = .alloc := rfl
  by_cases hstored : 21 < (X.tr g).length
  · obtain ⟨col, ha, hw⟩ := hstore21 hstored
    have hsame := ha
    rw [← h20, hget] at hsame
    obtain ⟨htag, _, haddr, h512⟩ := by
      simpa only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq]
        using hsame
    have hc := (WarpRequest.event_props hv 0).1
    have hstore : X.get (g, j + 1) = some
        ⟨r.own.pc, .wr { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 }
          (PTX.V5.Core.b32 col).toBytes⟩ := by rw [h20, hpc, htag]; exact hw
    left
    exact ⟨_, _, hlane ▸ AllocResult.of_warpRequest hv (hreq.trans h512)
      (hdst.trans haddr) rfl hc hstore lane⟩
  · have hend : (X.tr g).length = j + 1 := by omega
    have hstate := V5.Frame.stateAt_succ (C := code L) hget
    rw [hs] at hstate
    have hs' : V5.Frame.stateAt (code L) X g (X.tr g).length =
        some (some (.inl ⟨.allocWrite, d.w⟩)) := by
      rw [hend, hstate]
      change Prologue.next L g d ⟨pc, .tc (.resource group dst (.alloc count))⟩ = _
      simp [Prologue.next, hsite, hlead]
    have hret : ReturnReady L X (g, j) := by
      refine ⟨⟨cta, r, hrec, 0, rfl⟩, fun _ => ?_⟩
      obtain ⟨ws, hcomp, w, hw, lane', hwLane⟩ :=
        hr.2 ⟨pc, group, dst, .alloc count, he, trivial⟩
      obtain ⟨grp', hv'⟩ := hcomp.valid hX.tmemPair hw
      have hwEq := WarpRequest.Valid.ext hv hv' (hlane.trans hwLane.symm)
      subst w
      exact ⟨ws, hcomp, r.own, hw, 0, rfl⟩
    right
    refine ⟨g, d.w, hwarp, ⟨hg, ?_, ?_⟩, ⟨fun pc' kind hlast _ => ?_⟩, hs'⟩
    · exact not_canceled_of_peer hX hg (by
        intro hn
        simp [hn, Execution.get, g] at hget) rfl
    · intro tag hexit
      have hexit' : X.get (g, j) = some ⟨tag, .exit⟩ := by
        have hk : (X.tr g).length - 1 = j := by omega
        rw [← hk]
        change (X.tr g)[(X.tr g).length - 1]? = _
        rw [← List.getLast?_eq_getElem?]
        exact hexit
      rw [hget] at hexit'
      cases hexit'
    · rw [show (X.tr g).length - 1 = j by omega, hget] at hlast
      cases hlast
      rw [show (X.tr g).length - 1 = j by omega]
      exact ReturnReady.ready hX.tmemPair hget hret (fun _ _ h => (h hlead).elim)

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at the warp-synchronous collectives

The class of the shuffle, the elections and the warp barrier (`ThreadD.coll`). A pending thread
`g` at such a site, with its last event released, steps (`warp_next_steps`):

* a lane of its warp that stopped before the site, or is at an earlier site, is a pending obligation
  of smaller rank (`lane_lower`); no lane is past the site (`coll_matched`);
* otherwise every lane of the warp is at the site, released (`lane_released`), and the warp performs
  one instance of the collective (`Step.shfl_counted_extension`, `Step.elect_counted_extension`,
  `Step.warpBar_counted_extension`): a counted extension. Before the shuffle, every lane's first
  event, the warp's cluster is launched first if no cancellation has decided it
  (`consistent_launchClc`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain Classical

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Every lane of warp 0 is a lane of a paired Tensor Memory operation of its CTA pair. -/
theorem lane_enc (x : Nat) :
    Tmem.Pair.pairLane L 0 (x / L.block - x / L.block % 2) (x / L.block % 2) (x % L.block) =
      x := by
  simp only [Tmem.Pair.pairLane, Nat.zero_mul, Nat.add_zero]
  have h1 : x / L.block - x / L.block % 2 + x / L.block % 2 = x / L.block := by
    have := Nat.mod_le (x / L.block) 2
    omega
  rw [h1]
  exact Nat.div_add_mod' x L.block

section
variable (hpre : Pre P L mem0) (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X)
  (hub : ¬ HasUb X)
include hpre ht hX hub

omit hpre in
/-- A lane at the site of a pending thread is pending and can perform the site's events. -/
theorem lane_ready {g h : Nat} (hg : g < L.threads) (hp : V5.Frame.Pending L X g) {d : ThreadD}
    {s : CollSite} (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
      (hs : d.coll = some s)
    (hw : SameWarp L g h) {dh : ThreadD}
    (hσh : V5.Frame.stateAt (code L) X h (X.tr h).length = some (some dh)) (hsh : dh.coll
      = some s) :
    ∃ t t1, Run kernel Prod L h {} (X.tr h) (some t) ∧
      Relation.ReflTransGen (Tau kernel Prod L h) t t1 ∧
      ∀ e, s.Fires L h e → ∃ u, EStep kernel Prod L h t1 e (some u) := by
  have hh := hw.1.2.1
  have hnx : ∀ pc, (X.tr h).getLast? ≠ some ⟨pc, .exit⟩ := by
    intro pc hl
    rw [ht.exited_state hh hl] at hσh
    cases hσh
  have hcl : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block) := by rw [hw.1.2.2]
  have hnc : ¬ ClcCanceled L X h := by
    by_cases hsh0 : s = .shfl
    · subst hsh0
      have h0 : X.tr h = [] := ht.coll_before hh (noUb_of hub h) hσh hsh
      have g0 : X.tr g = [] := ht.coll_before hg (noUb_of hub g) hσ hs
      rintro ⟨-, r, hr⟩
      exact hp.2.1 ⟨g0, r, by rw [← hcl]; exact hr⟩
    · exact not_canceled_of_peer hX hg (coll_ne_nil ht hub hg hσ hs hsh0) hcl
  obtain ⟨t, hr⟩ := V5.Frame.run_some hX hub ⟨hh, hnc, hnx⟩
  obtain ⟨t1, hl, hf⟩ := ht.coll_fire hh hσh hsh hr
  exact ⟨t, t1, hr, hl, hf⟩

/-- **A lane at the site is released.** -/
theorem lane_released {g h : Nat} (hg : g < L.threads) {d : ThreadD}
    {s : CollSite} (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hs : d.coll = some s)
    (hrel : Step.Released L X g)
    (hall : ∀ h, SameWarp L g h → ∃ dh, V5.Frame.stateAt (code L) X h (X.tr h).length =
      some (some dh) ∧
      dh.coll = some s)
    (hw : SameWarp L g h) : Step.Released L X h := by
  have hh := hw.1.2.1
  obtain ⟨dh, hσh, hsh⟩ := hall h hw
  have hbh := ht.coll_before hh (noUb_of hub h) hσh hsh
  have hbg := ht.coll_before hg (noUb_of hub g) hσ hs
  -- the register request of a role election, with its whole warp
  have hreg : (s ≠ .shfl ∧ s ≠ .elect ∧ s ≠ .warpBar) → Step.Released L X h := by
    rintro ⟨h1, h2, h3⟩
    have hb : ∀ x (hx : x < L.threads) (dx : ThreadD),
        V5.Frame.stateAt (code L) X x (X.tr x).length = some (some dx) → dx.coll = some s →
        0 < (X.tr x).length ∧ ∃ pc inc n inst,
          X.get (x, (X.tr x).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ := by
      intro x hx dx hσx hsx
      have := ht.coll_before hx (noUb_of hub x) hσx hsx
      cases s <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
        exact this
    obtain ⟨hpg, pcg, incg, ng, ig, hqg⟩ := hb g hg d hσ hs
    obtain ⟨hph, pch, inch, nh, ih, hqh⟩ := hb h hh dh hσh hsh
    have hgr := hrel.ready pcg _ hqg rfl
    obtain ⟨hrg, hog, -⟩ := ht.reg_event hg hqg
    obtain ⟨hrh, hoh, -⟩ := ht.reg_event hh hqh
    rw [hw.2] at hrg
    have heq : (pcg, incg, ng) = (pch, inch, nh) := hrg.trans hrh.symm
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    have hsame : SetMaxNReg.SameRequest L X (g, (X.tr g).length - 1) (h, (X.tr h).length - 1) :=
      ⟨hw, by simp only [SetMaxNReg.ordinal]; exact hog.trans hoh.symm, pcg, incg, ng, ig, ih, hqg,
        hqh⟩
    have hgh := SetMaxNReg.ready_of_sameRequest hqg hsame hgr
    refine ⟨fun pc k hq _ => ?_⟩
    rw [hqh] at hq
    cases hq
    exact hgh
  cases s with
  | shfl => exact released_nil hbh
  | elect =>
    obtain ⟨x, hx, hxs⟩ := hbh
    have hq : X.get (h, (X.tr h).length - 1) = some x := by
      change (X.tr h)[_]? = _
      rw [hx]
      rfl
    obtain ⟨pc, k⟩ := x
    cases k <;> simp only [Execution.isShfl, Bool.false_eq_true] at hxs
    exact released_of_kind hq (fun _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ h => by cases h)
  | warpBar =>
    -- `g`'s allocation is covered: it is `g`'s last event, or followed by lane 0's write
    obtain ⟨jg, pcg, grpg, dstg, actg, hqg, hopg, hlg⟩ := hbg
    have hw0 : g % L.block / 32 = 0 := (ht.tmem_event hg (noUb_of hub g) hqg).1
    have hact : ∀ {x j pc grp dst act}, x < L.threads →
        X.get (x, j) = some ⟨pc, .tc (.resource grp dst act)⟩ → tmemOps ((X.tr x).take j) = 0 →
        Tmem.Pair.MustWait X (x, j) := by
      intro x j pc grp dst act hx hq h0
      obtain ⟨-, -, -, hsh, -⟩ := ht.tmem_event hx (noUb_of hub x) hq
      rw [h0] at hsh
      obtain ⟨col, rfl⟩ := hsh
      exact ⟨pc, grp, dst, _, hq, trivial⟩
    have hcovg : Tmem.Pair.Covered L X (g, jg) := by
      rcases hlg with h1 | ⟨h2, -⟩
      · have hlj : (X.tr g).length - 1 = jg := by omega
        have hq' : X.get (g, (X.tr g).length - 1) = some ⟨pcg, .tc (.resource grpg dstg actg)⟩ :=
          by rw [hlj]; exact hqg
        have := (Tmem.Pair.ReturnReady.of_ready hq' (hrel.ready _ _ hq' rfl)).2
          (by rw [hlj]; exact hact hg hqg hopg)
        rwa [hlj] at this
      · exact hX.tmemPairBlocking.covered (hact hg hqg hopg) (by simp only; omega)
    -- every lane's allocation, covered with `g`'s, and made as one collective instance
    have hops : ∀ x, SameWarp L g x →
        ∃ jx, Tmem.Pair.TmemOp X x 0 jx ∧ Tmem.Pair.Covered L X (x, jx) ∧
        (jx + 1 = (X.tr x).length ∨ (jx + 2 = (X.tr x).length ∧
          ∃ pc' a bs, X.get (x, jx + 1) = some ⟨pc', .wr a bs⟩)) := by
      intro x hwx
      obtain ⟨dx, hσx, hsx⟩ := hall x hwx
      obtain ⟨jx, pcx, grpx, dstx, actx, hqx, hopx, hlx⟩ :=
        ht.coll_before hwx.1.2.1 (noUb_of hub x) hσx hsx
      have hx0 : x % L.block / 32 = 0 := hwx.2 ▸ hw0
      have hcta : x / L.block = g / L.block := hwx.1.2.2.symm
      refine ⟨jx, ⟨⟨_, _, _, _, hqx⟩, hopx⟩, ?_, hlx⟩
      have hm := Tmem.Pair.covered_all hX (ht.warpOps hpre)
        (key := g / L.block - g / L.block % 2)
        (s := g / L.block % 2) (ℓ := g % L.block) (s' := g / L.block % 2) (ℓ' := x % L.block)
        (n := 0) (j := jg) (j' := jx) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [lane_enc g]; exact ⟨⟨_, _, _, _, hqg⟩, hopg⟩) (by rw [lane_enc g]; exact hcovg)
        (by rw [← hcta, lane_enc x]; exact ⟨⟨_, _, _, _, hqx⟩, hopx⟩)
      rwa [← hcta, lane_enc x] at hm
    obtain ⟨jh, hoph, hcovh, hlh⟩ := hops h hw
    rcases hlh with h1 | ⟨h2, pc', a, bs, hwr⟩
    · have hlast : (X.tr h).length - 1 = jh := by omega
      obtain ⟨⟨pch, grph, dsth, acth, hqh⟩, -⟩ := id hoph
      have hq' : X.get (h, (X.tr h).length - 1) = some ⟨pch, .tc (.resource grph dsth acth)⟩ := by
        rw [hlast]; exact hqh
      refine ⟨fun pc k hq _ => ?_⟩
      rw [hq'] at hq
      cases hq
      have hret : Tmem.Pair.ReturnReady L X (h, (X.tr h).length - 1) := by
        rw [hlast]
        exact ⟨hcovh.performed hX.tmemPair, fun _ => hcovh⟩
      refine Tmem.Pair.ReturnReady.ready hX.tmemPair hq' hret ?_
      intro count hcount _
      subst acth
      -- An unpublished result leaves the leader at its store, before this barrier.
      rcases allocation_publication hpre ht hX hub hq' hret with hp | ⟨x, w, hs, _, _, hstate⟩
      · exact hp
      · have hsame : SameWarp L g x :=
          ⟨⟨hw.1.1, hs.1.2.1, hw.1.2.2.trans hs.1.2.2⟩, hw.2.trans hs.2⟩
        obtain ⟨d', hd', hcoll⟩ := hall x hsame
        rw [hstate] at hd'
        cases hd'
        cases hcoll
    · have hlast : (X.tr h).length - 1 = jh + 1 := by omega
      exact released_of_kind (by rw [hlast]; exact hwr) (fun _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ h => by cases h)
  | roleElect => exact hreg ⟨by simp, by simp, by simp⟩
  | mmaElect => exact hreg ⟨by simp, by simp, by simp⟩
  | schedElect => exact hreg ⟨by simp, by simp, by simp⟩

end

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # The warp collective class: the step

When every lane of `g`'s warp is at `g`'s collective site, the warp performs one instance of it
(`warp_batch`); otherwise a lane stopped before the site or is at an earlier site, a pending
obligation of smaller rank. So a released pending thread at a collective site steps
(`warp_next_steps`), and so does every released pending thread whose next event is a
warp-synchronous collective (`warp_steps`, the class `NextSteps L mem0 .warp` of the assembly). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain Classical

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A state whose next event is a warp-synchronous collective is at a collective site. -/
theorem coll_of_warp {d : ThreadD} (h : nextKind d = .warp) : ∃ s, d.coll = some s := by
  rcases d with ⟨s, _⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ <;> cases s <;>
    simp_all [nextKind, prologueKind, loaderKind, mmaKind, schedKind, consKind, ThreadD.coll]

section
variable (hpre : Pre P L mem0) (ht : ThreadFacts L X) (hX : Consistent L kernel Prod mem0 X)
  (hub : ¬ HasUb X)
include hpre ht hX hub

omit ht hub in
/-- An election site's batch: every lane performs the full-mask election at the site. -/
theorem elect_batch {g : Nat} (hg : g < L.threads) {s : CollSite}
    (hfe : ∀ h inst leader, s.Fires L h ⟨s.pc, .elect fullMask inst leader⟩)
    (hst : ∀ h, SameWarp L g h → X.tr h ≠ [] ∨ Step.Launched L X h)
    (hrels : ∀ h, SameWarp L g h → Step.Released L X h)
    (hready : ∀ h, SameWarp L g h → ∃ t t1, Run kernel Prod L h {} (X.tr h) (some t) ∧
      Relation.ReflTransGen (Tau kernel Prod L h) t t1 ∧
      ∀ e, s.Fires L h e → ∃ u, EStep kernel Prod L h t1 e (some u)) :
    ∃ Y, Consistent L kernel Prod mem0 Y ∧ X.le Y ∧ X.size L < Y.size L := by
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  obtain ⟨leader, hlm, hdet⟩ := Step.exists_leader (g := g) hX (member_full (laneOf_lt L g))
  refine Step.elect_counted_extension hX (pc := s.pc) hg (fun lane hl => Step.warp_full hb hg hl.1)
    (fun h _ => member_full (laneOf_lt L h)) hlm hdet hst hrels ?_ (fun _ => prod_wf _)
  intro h hw inst
  obtain ⟨t, t1, hr, hl, hf⟩ := hready h hw
  obtain ⟨u, hu⟩ := hf _ (hfe h inst leader)
  exact ⟨t, t1, _, hr, hl, hu⟩

/-- **Every lane at the site: the warp performs the collective**, a counted extension. -/
theorem warp_batch {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    {s : CollSite} (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hs : d.coll = some s)
    (hrel : Step.Released L X g)
    (hall : ∀ h, SameWarp L g h → ∃ dh, V5.Frame.stateAt (code L) X h (X.tr h).length =
      some (some dh) ∧
      dh.coll = some s) :
    ∃ Y, Consistent L kernel Prod mem0 Y ∧ X.le Y ∧ X.size L < Y.size L := by
  have hg := hp.1
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  have hready : ∀ h, SameWarp L g h → ∃ t t1, Run kernel Prod L h {} (X.tr h) (some t) ∧
      Relation.ReflTransGen (Tau kernel Prod L h) t t1 ∧
      ∀ e, s.Fires L h e → ∃ u, EStep kernel Prod L h t1 e (some u) := fun h hw => by
    obtain ⟨dh, hσh, hsh⟩ := hall h hw
    exact lane_ready ht hX hub hg hp hσ hs hw hσh hsh
  have hrels : ∀ h, SameWarp L g h → Step.Released L X h := fun h hw =>
    lane_released hpre ht hX hub hg hσ hs hrel hall hw
  by_cases hsh : s = .shfl
  · subst hsh
    have g0 : X.tr g = [] := ht.coll_before hg (noUb_of hub g) hσ hs
    have hlanes0 : ∀ h, SameWarp L g h → X.tr h = [] := fun h hw => by
      obtain ⟨dh, hσh, hsh⟩ := hall h hw
      exact ht.coll_before hw.1.2.1 (noUb_of hub h) hσh hsh
    -- the warp's shuffle from any execution with the same traces whose cluster is launched
    have hbatch : ∀ X', Consistent L kernel Prod mem0 X' → X'.tr = X.tr →
        (∀ h, SameWarp L g h → Step.Launched L X' h) →
        ∃ Y, Consistent L kernel Prod mem0 Y ∧ X'.le Y ∧ X'.size L < Y.size L := by
      intro X' hX' htr hl
      refine Step.shfl_counted_extension hX' hb (pc := CollSite.shfl.pc) (m := .idx)
        (fun h => V5.Core.b32 (h % L.block / 32)) (fun _ => 0) (fun _ => 31) hg
          (fun h hw => .inr (hl h hw))
        (fun h hw => released_nil (by rw [htr]; exact hlanes0 h hw)) ?_ (fun _ _ => prod_wf _)
      intro h hw recv ok
      obtain ⟨t, t1, hr, hl', hf⟩ := hready h hw
      obtain ⟨u, hu⟩ := hf _ ⟨recv, ok, rfl⟩
      exact ⟨t, t1, _, by rw [htr]; exact hr, hl', hu⟩
    have hcl : ∀ h, SameWarp L g h →
        L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block) := fun h hw => by
      rw [hw.1.2.2]
    cases hown : X.clcState.owner (L.clusterOfCta (g / L.block)) with
    | none =>
      have hv : Clc.ValidTask L (L.clusterOfCta (g / L.block)) := by
        rw [clc_valid_task_iff hpre.oneDimLaunch hpre.grid hpre.cluster]
        have h1 : g / L.block < 1024 := by
          have := hp.1
          unfold Launch.threads at this
          rw [hpre.grid, hpre.block] at this
          rw [hpre.block]
          omega
        simp only [clusterOfCta_eq hpre]
        omega
      obtain ⟨Y, hY, hle, hlt⟩ := hbatch _ (consistent_launchClc hX hv hown (prod_wf _)) rfl
        (fun h hw _ => by simp [Execution.launchClc, hcl h hw])
      exact ⟨Y, hY, Execution.le_trans (launchClc_le hown) hle, by rwa [launchClc_size] at hlt⟩
    | some o =>
      cases o with
      | launched => exact hbatch X hX rfl (fun h hw _ => by rw [hcl h hw]; exact hown)
      | canceled r => exact (hp.2.1 ⟨g0, r, hown⟩).elim
  · have hst : ∀ h, SameWarp L g h → X.tr h ≠ [] ∨ Step.Launched L X h := fun h hw => by
      obtain ⟨dh, hσh, hsh'⟩ := hall h hw
      exact .inl (coll_ne_nil ht hub hw.1.2.1 hσh hsh' hsh)
    cases s with
    | shfl => exact absurd rfl hsh
    | warpBar =>
      refine Step.warpBar_counted_extension hX (fun _ => CollSite.warpBar.pc) hg
        (fun lane hl => Step.warp_full hb hg hl.1) (fun h _ =>
          member_full (laneOf_lt L h)) hst hrels
        ?_ (fun _ => prod_wf _)
      intro h hw inst
      obtain ⟨t, t1, hr, hl, hf⟩ := hready h hw
      obtain ⟨u, hu⟩ := hf _ ⟨inst, rfl⟩
      exact ⟨t, t1, _, hr, hl, hu⟩
    | elect => exact elect_batch (s := .elect) hpre hX hg
                        (fun _ i l => ⟨i, l, rfl⟩) hst hrels hready
    | roleElect => exact elect_batch (s := .roleElect) hpre hX hg
                        (fun _ i l => ⟨i, l, rfl⟩) hst hrels hready
    | mmaElect => exact elect_batch (s := .mmaElect) hpre hX hg
                        (fun _ i l => ⟨i, l, rfl⟩) hst hrels hready
    | schedElect => exact elect_batch (s := .schedElect) hpre hX hg
                        (fun _ i l => ⟨i, l, rfl⟩) hst hrels hready

end

/-- **Progress at a warp-synchronous collective.** A pending thread at a collective site, whose last
event is released, steps: a lane of its warp before the site is an obligation of smaller rank, or
the whole warp performs the collective. -/
theorem warp_next_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat}
    (hp : V5.Frame.Pending L X g) {d : ThreadD} (hσ : V5.Frame.stateAt (code L) X g
      (X.tr g).length =
      some (some d))
    {s : CollSite} (hs : d.coll = some s) (hrel : Step.Released L X g) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  by_cases hlow : ∃ h, SameWarp L g h ∧
      ¬ ∃ dh, V5.Frame.stateAt (code L) X h (X.tr h).length = some (some dh) ∧ dh.coll = some s
  · obtain ⟨h, hw, hn⟩ := hlow
    rcases ht.coll_lane hg hσ hs hw (noUb_of hub h) with ⟨j, e, he, hm⟩ | hstop |
      ⟨d', hσh, hat | hbe⟩
    · exact (coll_matched ht hX hg hσ hs hw he hm (V5.Frame.run_some hX hub hp)).elim
    · obtain ⟨ho, hr⟩ := lane_lower ht hX hub hg hσ hs hrel hw (.inl hstop)
      exact .inr ⟨X, .thread h, hmax, ho, hr⟩
    · exact (hn ⟨d', hσh, hat⟩).elim
    · obtain ⟨ho, hr⟩ := lane_lower ht hX hub hg hσ hs hrel hw (.inr ⟨d', hσh, hbe⟩)
      exact .inr ⟨X, .thread h, hmax, ho, hr⟩
  · push Not at hlow
    exact .inl (warp_batch hpre ht hX hub hp hσ hs hrel hlow)

/-- **The warp collective class** (`NextSteps L mem0 .warp` of the assembly): a released pending
thread whose next event is a warp-synchronous collective steps. -/
theorem warp_steps (hpre : Pre P L mem0)
    (hfacts : ∀ Y, Consistent L kernel Prod mem0 Y → ThreadFacts L Y)
    (hsafe : ∀ Y, Consistent L kernel Prod mem0 Y → ¬ Unsafe L kernel Prod mem0 Y) :
    ∀ (X : Execution) (g : Nat) (d : ThreadD), Maximal L kernel Prod mem0 X →
      V5.Frame.Pending L X g → V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d) →
      nextKind d = .warp → Step.Released L X g → V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
        (rank L) X (.thread g) := by
  intro X g d hmax hp hσ hk hrel
  obtain ⟨s, hs⟩ := coll_of_warp hk
  exact warp_next_steps hpre (hfacts X hmax.1) (noUb_of_safe (hsafe X hmax.1)) hmax hp hσ hs hrel

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end
