-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Ref
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Lemmas.V5.Frame
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Measure
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.RefNext
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.RefNext
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.StrictWalkC
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.TcOrd
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Machine
import Lemmas.Hw.Step.ExitLast
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Core
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Continuations
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.NoUbGather
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Trace
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Coord
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Shape
public import Lemmas.Hw.Tmem.PairProtocol
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Events
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc

section

public section

/-! # The bodies of `AliveIn` and `StopsAt`

For `Common/` and the roles' exports, which read the vocabulary of the leaves
(`Common/Export/NoUbAt.lean`) through these two equations. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

theorem aliveIn_iff {P : Params} {L : Launch} {X : Execution} {g k : Nat} {r : RoleId} :
    AliveIn P L X g k r ↔
      ∃ σ, threadStateAt P L X g k = some (some σ) ∧ InRole P L g r σ := Iff.rfl

theorem stopsAt_iff {P : Params} {L : Launch} {X : Execution} {g k : Nat} :
    StopsAt P L X g k ↔ threadStateAt P L X g (k + 1) = none := Iff.rfl

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The startup's sites at collectives

A startup state at a collective is at one of the two shuffles (pcs 6 and 9) or, on warp 0, at an
election; `sh_site`: off warp 0 it is at a shuffle. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {L : Launch} {x : Nat}

/-- The startup's sites at collectives. -/
theorem startup_coll_site {d : Startup.D} {sh : Nat} (hW : Startup.RefW L x d sh)
    (hc : d.site.pc ∈ collPcs) : (∃ j, d.site = .sh j) ∨ ∃ j, d.site = .elect j := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j => exact .inl ⟨j, rfl⟩
  | elect j => exact .inr ⟨j, rfl⟩
  | init n => exact absurd hc (by simp only [Startup.Site.pc]; fin_cases n <;> decide)
  | enter q => exact absurd hc (by simp only [Startup.Site.pc]; cases q <;> decide)
  | _ => exact absurd hc (by simp [Startup.Site.pc]; decide)

theorem collPcs_lt : ∀ c ∈ collPcs, c < 2557 := by decide

/-- A collective startup state off warp 0 is at a shuffle. -/
theorem sh_site {d : Startup.D} {sh : Nat} (hw : warpOf L x ≠ 0)
    (hW : Startup.RefW L x d sh) (hc : d.site.pc ∈ collPcs) : ∃ j, d.site = .sh j := by
  rcases startup_coll_site hW hc with h | ⟨j, hj⟩
  · exact h
  · exfalso
    obtain ⟨site, x1, x2⟩ := d
    simp only at hj
    subst hj
    obtain ⟨-, -, -, this⟩ := hW
    simp only [warpOf, tidOf] at this hw
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # No undefined behaviour from the role leaves

`noUb_of_leaves`: if every role's leaf holds (`NoUbLeaf`), no event of a followed execution is
undefined behaviour. The thread machine follows every launched thread (`Follow`), so
`V5.Frame.noUb_of_followed_sites` uses the state's role to select a leaf that supplies its
`safe` and `live` obligations. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- The role of a followed state (`J` excludes the stubs). -/
private theorem role_of_state {g : Nat} {σ : (thread P L g).D} (hJ : (table P L).J g σ) :
    ∃ r, InRole P L g r σ := by
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d'⟩
  · exact ⟨_, .startup d n⟩
  · cases i with
    | wg0 => exact ⟨_, .wg0 d' n⟩
    | dequant => exact ⟨_, .dequant d' n⟩
    | wg1 =>
      rcases d' with s | ⟨j | r, d⟩
      · exact ⟨_, .head s n⟩
      · cases j with
        | mma => exact ⟨_, .mma d n⟩
        | tma => exact ⟨_, .tma d n⟩
        | index => exact ⟨_, .index d n⟩
        | idle => exact ⟨_, .idle d n⟩
      · obtain ⟨-, hW, -⟩ := hJ
        exact hW.elim
  · exact hJ.elim

/-- **No event is undefined behaviour, given every role's leaf.** -/
theorem noUb_of_leaves (hp : Pre P L m) (hl : ∀ r, NoUbLeaf P L m r) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X) : ¬ HasUb X := by
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  have hg := V5.Frame.lt_of_get hX he
  have hfollow := (follow_site_iff.mp hFw) g hg
  have key : ∀ k d e, X.get (g, k) = some e →
      threadStateAt P L X g k = some (some d) → (table P L).J g d →
      (∀ f, e.kind ≠ .ub f) ∧ (StopsAt P L X g k → e.kind = .exit) := by
    intro k d e he hσ hJ
    obtain ⟨r, hr⟩ := role_of_state hJ
    exact hl r hp X hX hFw g k e he (aliveIn_iff.mpr ⟨d, hσ, hr⟩)
  refine V5.Frame.noUb_of_followed_sites hX hfollow ?_ ?_ he f rfl
  · intro j d e hj hd hJ
    exact (key j d e hj hd hJ).1
  · intro j d e hj hd hJ _ hn
    apply (key j d e hj hd hJ).2
    refine stopsAt_iff.mpr ?_
    have hd' : threadStateAt P L X g j = some (some d) := hd
    change threadStateAt P L X g (j + 1) = none
    rw [threadState_succ (P := P) (L := L) hj, hd']
    change (thread P L g).next d e = none
    rw [← threadSite_next P L g d e]
    exact hn

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The following, step by step: warpgroup 1's sub-roles

A step of a sub-role of warpgroup 1 (`sub_good`): the sub-role does not stop, and its successor
either stays in the sub-role with its slot's invariant, or (an MMA or TMA lane that lost its
election, at the idle code's first event) returns to the head's idle exit, which passes on to the
idle code's first state (`subBack`, the gate `subOk .idle` from the lane's warp 4 or 5).

* the MMA and TMA warps (`mma_step`, `tma_step`): the invariant by `Mma.ref_step` / `Tma.ref_next`
  (void after an undefined behaviour: the guard counts it), the site facts by `siteOk_next` /
  `siteOk_step`; the machines stop only at a returning state (none is a state of the machine:
  `fresh`) and at a length load that read no 32-bit word, which the launch's lengths exclude
  (`Mma.next_topk`, `Tma.tma_topk`, …); the TMA warp's coordinate reads continue on any payload;
* the idle code (`idle_step`): it never stops. -/

/-! # The index warp does not stop

The index machine stops (`some none`) at a length load whose word is not a 32-bit one and at a pair
load whose payload is not a 32-bit word. A length load reads the launch's word (`ix_topk`,
`ix_extra`); a pair load reads a word of the lane's index row, which `Pre` allocates and the
read-only assumption returns (`main_pair_core`, `extra_pair_core`, `main_pair_word`,
`extra_pair_word`), from the state alone (`pair_state`): so the machine goes on (`ix_live`, the
no-stop obligation of `Common/FollowProof.lean`), with no `Follow`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- Away from the length loads and the pair loads the index machine never stops. -/
private theorem ix_ne_none {d : Index.D} {e : Event} (hA : d.site ≠ .lenA)
    (hB : d.site ≠ .lenB) (hP : ¬ (d.site = .pre ∨ d.site = .pf ∨ d.site = .xpre ∨
      d.site = .xpf)) : succ P L g d e ≠ some none := by
  intro h
  obtain ⟨site, el, ac, c⟩ := d
  cases site with
  | lenA => exact hA rfl
  | lenB => exact hB rfl
  | pre | pf | xpre | xpf => simp at hP
  | wA | wB => simp only [succ, poll] at h; split at h <;> simp at h
  | sA1 | sA2 | sB1 | sB2 => simp only [succ, shflNext] at h; split at h <;> simp at h
  | _ => simp [succ] at h

/-- **A pair load does not stop the machine**: its payload is the row's 32-bit word. -/
private theorem ix_pair_live (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {d : Index.D} {n : Cls → Nat} {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)))
    (hJ : (table P L).J g (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n))
    (hP : d.site = .pre ∨ d.site = .pf ∨ d.site = .xpre ∨ d.site = .xpf) :
    succ P L g d e ≠ some none := by
  obtain ⟨pc, kd⟩ := e
  have hsucc : ∀ {y : BitVec 64}, ∀ a bs, kd = .nc a bs → rebuild 3 bs = .ok (.bits 32 y) →
      succ P L g d ⟨pc, kd⟩ ≠ some none := by
    intro y a bs hk hr
    subst hk
    rcases hP with hs | hs | hs | hs <;>
      simp [succ, hs, ncPair, hr]
  cases kd with
  | nc a bs =>
    have hub : ∀ f, (⟨pc, .nc a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ :=
      thread_fired_site hp hX he hσ hub
    have hev := ev_of_state hp hX he hσ hJ hub
    have hpcσ := EventFrame.fires_source_pc hf
    have hpcd : pc = d.site.pc := hpcσ
    have hpc4 : pc = 2403 ∨ pc = 2429 ∨ pc = 2501 ∨ pc = 2517 := by
      rcases hP with hs | hs | hs | hs <;> rw [hpcd, hs] <;> simp [IxSite.pc]
    obtain ⟨d', n', i, heq, -, hpd, hEv, hel, hct, -, h0, h1⟩ :=
      pair_state hp hX he hpc4 hσ hJ hi hev hpcσ
    obtain ⟨rfl, rfl⟩ : d = d' ∧ n = n' := by
      simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at heq
      exact ⟨heq.1, heq.2⟩
    rcases hpc4 with h | h | h | h
    · obtain ⟨b, -, -, -, hlt, hsz, hloc⟩ :=
        main_pair_core hp hpd hEv hel hct h0 (Or.inl h)
      exact hsucc a bs rfl (main_pair_word hp hX he (Or.inl h) hlt hsz hloc)
    · obtain ⟨b, -, -, -, hlt, hsz, hloc⟩ :=
        main_pair_core hp hpd hEv hel hct h0 (Or.inr h)
      exact hsucc a bs rfl (main_pair_word hp hX he (Or.inr h) hlt hsz hloc)
    · obtain ⟨b, -, -, -, hlt, hsz, hloc⟩ :=
        extra_pair_core hp hpd hEv hel hct h0 h1 (Or.inl h)
      exact hsucc a bs rfl (extra_pair_word hp hX he (Or.inl h) hlt hsz hloc)
    · obtain ⟨b, -, -, -, hlt, hsz, hloc⟩ :=
        extra_pair_core hp hpd hEv hel hct h0 h1 (Or.inr h)
      exact hsucc a bs rfl (extra_pair_word hp hX he (Or.inr h) hlt hsz hloc)
  | _ => rcases hP with hs | hs | hs | hs <;> simp [succ, hs, ncPair]

/-- **The index warp's machine does not stop at its events** (the no-stop obligation of
`Common/FollowProof.lean`): its length loads read the launch's 32-bit words, its pair loads the
index row's. -/
theorem ix_live (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {d : Index.D} {n : Cls → Nat} {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)))
    (hJ : (table P L).J g (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)) :
    succ P L g d e ≠ some none := by
  have hok := (ix_ok hp hX hσ d n rfl).1
  have nc {s : IxSite} (hs : d.site = s) (hs' : s = .lenA ∨ s = .lenB)
      (hu : ∃ fl, e.kind = .ub fl) : succ P L g d e ≠ some none := by
    obtain ⟨fl, hk⟩ := hu
    rcases hs' with rfl | rfl <;> simp [succ, lenNext, hs, hk]
  by_cases hA : d.site = .lenA
  · by_cases hu : ∃ fl, e.kind = .ub fl
    · exact nc hA (.inl rfl) hu
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := ix_fired hp hX he (fun fl h => hu ⟨fl, h⟩) hσ
    have hok' := hok
    simp only [ixLenOk, hA] at hok'
    rw [ix_topk hp hX he hat hi hc hf hok'.1 hA]
    simp
  by_cases hB : d.site = .lenB
  · by_cases hu : ∃ fl, e.kind = .ub fl
    · exact nc hB (.inr rfl) hu
    obtain ⟨t, ins, o, hat, hi, hc, hf⟩ := ix_fired hp hX he (fun fl h => hu ⟨fl, h⟩) hσ
    have hok' := hok
    simp only [ixLenOk, hB] at hok'
    rw [ix_extra hp hX he hat hi hc hf hok'.1 hB]
    simp
  by_cases hP : d.site = .pre ∨ d.site = .pf ∨ d.site = .xpre ∨ d.site = .xpf
  · exact ix_pair_live hp hX he hσ hJ hP
  exact ix_ne_none hA hB hP


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {X : Execution}

theorem next_sub (i : SubEntry) (d : (subFrag P L g i).D) (n : Cls → Nat) (e : Event) :
    (thread P L g).next (.inr ⟨.inl .wg1, .inr ⟨.inl i, d⟩⟩, n) e =
      ((subFrag P L g i).next d e).map (Option.map fun d' =>
        (.inr ⟨.inl .wg1, backEnterTable (wg1HeadCode P L g)
          (wg1PartTable P L g)
          (selectRole (wg1Enter P L g) (subSel P L g))
          (fun | .inl i => subBack P L g i | .inr _ => fun _ => none) (.inl i) d'⟩,
          V5.SiteMachine.bump cls n e)) := by
  rw [next_frag]
  rcases h : (subFrag P L g i).next d e with _ | _ | d'
  · change _ = none
    have h' : (wg1Parts P L g (.inl i)).next d e = none := h
    simp [frag, siteTable, SiteFacts.next, warpgroupSite, h']
  · have h' : (wg1Parts P L g (.inl i)).next d e = some none := h
    simp [frag, siteTable, SiteFacts.next, warpgroupSite, h']
  · have h' : (wg1Parts P L g (.inl i)).next d e = some (some d') := h
    simp only [frag, siteTable, SiteFacts.next, warpgroupSite, h',
      Option.map_some]
    rfl

/-- A sub-role's slot counts three shuffles. -/
theorem wg1J_shfl {i : SubEntry} {d : (subFrag P L g i).D} {n : Cls → Nat}
    (h : wg1J P L g (.inr ⟨.inl i, d⟩) n) : 3 ≤ n .shfl := by
  cases i
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1

/-- **A sub-role's step is good**, from its slot's invariant at a successor that stays and the
gate of the idle code at one that returns. -/
theorem sub_good {i : SubEntry} {d : (subFrag P L g i).D} {n : Cls → Nat} {e : Event}
    (hJ : JF P L g (.inr ⟨.inl .wg1, .inr ⟨.inl i, d⟩⟩, n))
    (hns : (subFrag P L g i).next d e ≠ some none)
    (hstay : ∀ d', (subFrag P L g i).next d e = some (some d') → subBack P L g i d' = none →
      wg1J P L g (.inr ⟨.inl i, d'⟩) (V5.SiteMachine.bump cls n e))
    (hret : subOk L g .idle = true ∨ ∀ d', subBack P L g i d' = none) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inr ⟨.inl .wg1, .inr ⟨.inl i, d⟩⟩, n) e := by
  obtain ⟨⟨hb, hW, h2, hwg⟩, -⟩ := hJ
  have hb' := Nat.le_trans hb (bump_ge n e .bar0)
  have h2' := Nat.le_trans h2 (bump_ge n e .shfl)
  unfold VFrame.StepGood
  rw [threadSite_next]
  rw [next_sub]
  rcases hs : (subFrag P L g i).next d e with _ | _ | d'
  · simp
  · exact absurd hs hns
  refine ⟨by simp, fun σ' h' => ?_⟩
  simp only [Option.map_some, Option.some.injEq] at h'
  subst h'
  cases hk : subBack P L g i d' with
  | none =>
    simp only [V5.SiteMachine.backEnter, hk]
    exact ⟨⟨hb', hstay d' hs hk, h2', hwg⟩, hk⟩
  | some s =>
    have hok : subOk L g .idle = true := by
      rcases hret with h | h
      · exact h
      · rw [h d'] at hk
        cases hk
    have hs' : s = .idle := by
      cases i with
      | mma | tma =>
        simp only [subBack] at hk
        split at hk
        · split_ifs at hk
          cases hk
          rfl
        · cases hk
      | index | idle => cases hk
    subst hs'
    simp only [V5.SiteMachine.backEnter, hk, V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf,
      Option.map_some, subSel, hok, ite_true]
    exact ⟨⟨hb', ⟨Nat.le_trans (wg1J_shfl hW) (bump_ge n e .shfl), hok⟩, h2', hwg⟩, rfl⟩

/-! ### The idle code -/

/-- The idle code never stops. -/
theorem idle_live (s : IdleSite) (e : Event) : Wg1.isucc P s e ≠ some none := by
  cases s with
  | ldA | ldB =>
    simp only [Wg1.isucc, Wg1.idleNext, Wg1.afterNc]
    split
    · split <;> simp
    · simp
  | bar | ret => simp [Wg1.isucc, Wg1.idleNext]

/-- **A step of the idle code is good.** -/
theorem idle_step {s : IdleSite} {n : Cls → Nat} {e : Event}
    (hJ : JF P L g (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, s⟩⟩, n)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, s⟩⟩, n) e := by
  obtain ⟨⟨-, ⟨h3, hok⟩, -, -⟩, -⟩ := id hJ
  exact sub_good hJ (idle_live s e)
    (fun _ _ _ => ⟨Nat.le_trans h3 (bump_ge n e .shfl), hok⟩) (.inr fun _ => rfl)

/-! ### The MMA warp -/

/-- **The MMA warp does not stop** at a state of the machine with its site facts: a returning
state is none (`fresh`), and a length load reads the launch's word. -/
theorem mma_live (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {i : EvId}
    {e : Event} (hget : X.get i = some e) {d : Mma.D} (hok : Mma.SiteOk P L g d)
    (hback : subBack P L g .mma d = none)
    (hsite : (∀ f, e.kind ≠ .ub f) → ∃ t ins o, (Mma.sites P L g).AtD d t ∧
      kernel.code[(Mma.sites P L g).pc d]? = some ins ∧
      Fires ((Mma.sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    Mma.succ P L g d e ≠ some none := by
  intro h
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    cases site with
    | leave s =>
      obtain rfl := hok.2.2 s rfl
      simp [subBack] at hback
    | _ => simp [Mma.succ, Mma.ncWord, Mma.poll, hf] at h
  obtain ⟨t, ins, o, hat, hc, hf⟩ := hsite fun f h => hu ⟨f, h⟩
  cases site with
  | loadTopk => rw [Mma.next_topk hp hX hget hok hat hc hf] at h; cases h
  | loadExtra => rw [Mma.next_extra hp hX hget hok hat hc hf] at h; cases h
  | leave s =>
    obtain rfl := hok.2.2 s rfl
    simp [subBack] at hback
  | elect => simp only [Mma.succ] at h; split at h <;> cases h
  | qWait | qCopyWait | kvWait | soWait =>
    simp only [Mma.succ, Mma.poll] at h; split at h <;> cases h
  | _ => simp [Mma.succ] at h

/-- **A step of the MMA warp is good**, fed from the trace. -/
theorem mma_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {d : Mma.D} {n : Cls → Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)))
    (hJ : JF P L g (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n) e := by
  obtain ⟨⟨-, ⟨h3, hw, ⟨hR, hok⟩, -⟩, -, -⟩, hback⟩ := id hJ
  have hsite := fun hu => thread_fired_site hp hX he hσ hu
  refine sub_good hJ (mma_live hp hX he hok hback fun hu => ?_) (fun d' hn _ => ?_) (.inl ?_)
  · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := hsite hu
    exact ⟨t, ins, o, hat, hc, hf⟩
  · have hok' := Mma.siteOk_next hn
    refine ⟨Nat.le_trans h3 (bump_ge n e .shfl), hw, ⟨fun h0 => ?_, hok'⟩, hok'.2.2⟩
    have hev := ev_of_state hp hX he hσ hJ.1 (not_ub_of_bump h0)
    exact Mma.ref_step (hR (Nat.le_zero.mp (h0 ▸ bump_ge n e .ub))) hev hn
  · simp only [subOk, beq_iff_eq] at hw
    simp [subOk, hw]

/-! ### The TMA warp and the index warp -/

/-- **The TMA warp does not stop** at a state of the machine with its site facts: a returning
state is none (`fresh`), a length load reads the launch's word, and a coordinate element continues
on any payload. -/
theorem tma_live (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {i : EvId}
    {e : Event} (hget : X.get i = some e) {d : Tma.D} (hok : Tma.SiteOk P L g d)
    (hback : subBack P L g .tma d = none)
    (hsite : (∀ f, e.kind ≠ .ub f) → ∃ t ins o, (Tma.sites P L g).AtD d t ∧
      kernel.code[(Tma.sites P L g).pc d]? = some ins ∧
      Fires ((Tma.sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    Tma.succ P L g d e ≠ some none := by
  intro h
  obtain ⟨site, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    cases site with
    | leave s =>
      obtain rfl := hok.2.2 s rfl
      simp [subBack] at hback
    | _ => simp [Tma.succ, Tma.ncWord, Tma.rdAny, Tma.poll, Tma.electNext, hf] at h
  obtain ⟨t, ins, o, hat, hc, hf⟩ := hsite fun f h => hu ⟨f, h⟩
  cases site with
  | loadTopk => rw [Tma.tma_topk hp hX hget hok hat hc hf rfl] at h; cases h
  | loadExtra => rw [Tma.tma_extra hp hX hget hok hat hc hf rfl] at h; cases h
  | leave s =>
    obtain rfl := hok.2.2 s rfl
    simp [subBack] at hback
  | elect => simp only [Tma.succ, Tma.electNext] at h; split at h <;> cases h
  | qWait | storeWait | coordWait | rawWait =>
    simp only [Tma.succ, Tma.poll] at h; split at h <;> cases h
  | coord0 | coord1 | coord2 | coord3 =>
    simp only [Tma.succ, Tma.rdAny, Tma.afterQuad] at h; split at h <;> cases h
  | _ => simp [Tma.succ] at h

/-- **A step of the TMA warp is good**, fed from the trace. -/
theorem tma_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {d : Tma.D} {n : Cls → Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)))
    (hJ : JF P L g (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n) e := by
  obtain ⟨⟨-, ⟨h3, hw, ⟨hR, hok⟩, -⟩, -, -⟩, hback⟩ := id hJ
  have hsite := fun hu => thread_fired_site hp hX he hσ hu
  refine sub_good hJ (tma_live hp hX he hok hback fun hu => ?_) (fun d' hn _ => ?_) (.inl ?_)
  · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := hsite hu
    exact ⟨t, ins, o, hat, hc, hf⟩
  · have hok' := Tma.siteOk_step hn
    refine ⟨Nat.le_trans h3 (bump_ge n e .shfl), hw, ⟨fun h0 => ?_, hok'⟩, hok'.2.2⟩
    have hev := ev_of_state hp hX he hσ hJ.1 (not_ub_of_bump h0)
    exact Tma.ref_next (hR (Nat.le_zero.mp (h0 ▸ bump_ge n e .ub))) hev hn
  · simp only [subOk, beq_iff_eq] at hw
    simp [subOk, hw]

/-- **A step of the index warp is good**: the machine does not stop at the event (`ix_live`,
`Common/IndexNoStop.lean`). -/
theorem index_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {d : Index.D} {n : Cls → Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)))
    (hJ : JF P L g (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n) e := by
  obtain ⟨⟨-, ⟨h3, hw, hR⟩, -, -⟩, -⟩ := id hJ
  refine sub_good hJ (ix_live hp hX he hσ hJ.1) (fun d' hn _ => ?_) (.inr fun _ => rfl)
  refine ⟨Nat.le_trans h3 (bump_ge n e .shfl), hw, fun h0 => ?_⟩
  have hev := ev_of_state hp hX he hσ hJ.1 (not_ub_of_bump h0)
  exact Index.ref_step hp (hR (Nat.le_zero.mp (h0 ▸ bump_ge n e .ub))) hev hn

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The following theorem of one execution

`follow_at`: the thread machine follows every launched thread of a consistent execution
(`Follow`), by the library's induction (`VFrame.followedOn` along `VFrame.lexOrder` of the warp
collectives up to an event, `VFrame.inductive_lex`) with the invariant `JF` (`jf_init`) and one
good step per fragment: the startup (`startup_step`), warpgroup 1's head (`head_step`), the MMA
warp (`mma_step`), the idle code (`idle_step`), the TMA and index warps (`tma_step`,
`index_step`) and warpgroups 0 and 2 (`wg0_step`, `dequant_step`). No machine stops at a
followed event: warpgroup 0 (`wg0_live`), warpgroup 2 (`deq_live`), the index warp (`ix_live`),
the TMA warp (`tma_live`: its coordinate reads continue on any payload).

It has no premise beyond `Pre` and `Consistent`: the startup follows every value the read-back at
pc 92 returns (a zero word to the relinquishment, any other word to the `trap`, a value without
a word to the comparison's fault). The launch-level form is `Common/Export/Followed.lean`'s
`follow_of`. -/

/-! # The following, step by step: warpgroups 0 and 2

A step of warpgroup 0 (`wg0_step`) or warpgroup 2 (`dequant_step`) keeps `JF`: the slot's
invariant by `Wg0.ref_step` / `Dequant.ref_step` (void after an undefined behaviour: the guard
counts it), given that the machine does not stop at the event. Warpgroup 0 does not stop
(`wg0_live`): its length loads read the launch's words (`Wg0.lenOk`, `Wg0.succ_live`); nor
does warpgroup 2 (`deq_live`, `Common/DequantWords.lean`). Their first states have the
invariant at the hand-off (`frag_init`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {X : Execution}

/-- **A step of warpgroup 0 or 2 is good**, from the slot's invariant at the successor. -/
theorem wg_good {i : Entry} {d : (frag P L g i).D} {n : Cls → Nat} {e : Event}
    (hfr : ∀ d' n', fresh (P := P) (L := L) (g := g) (.inr ⟨.inl i, d'⟩, n'))
    (hns : (frag P L g i).next d e ≠ some none)
    (hstay : ∀ d', (frag P L g i).next d e = some (some d') →
      fragJ P L g i d' (V5.SiteMachine.bump cls n e)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inr ⟨.inl i, d⟩, n) e := by
  unfold VFrame.StepGood
  rw [threadSite_next]
  rw [next_frag]
  rcases hs : (frag P L g i).next d e with _ | _ | d'
  · simp
  · exact absurd hs hns
  refine ⟨by simp, fun σ' h' => ?_⟩
  simp only [Option.map_some, Option.some.injEq] at h'
  subst h'
  exact ⟨hstay d' hs, hfr d' _⟩

/-- **Warpgroup 0's length loads read the launch's words** at a followed state. -/
theorem wg0_live (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {d : (frag P L g .wg0).D} {n : Cls → Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (hJ : JF P L g (.inr ⟨.inl .wg0, d⟩, n)) : Wg0.LenOk P L g d e := by
  obtain ⟨⟨-, ⟨hR, -⟩, -, -⟩, -⟩ := id hJ
  have hloc : n (.wg0 .ub) = 0 := (state_count hσ _).trans (wg0_take_noUb hX he)
  obtain ⟨-, hl, -⟩ := hR (state_ub hX hσ he) hloc
  refine Wg0.lenOk (w := warpW L g) hp hX he hl fun hu => ?_
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ :=
    thread_fired_site hp hX he hσ hu
  exact ⟨t, ins, o, hat, hinv, hc, hf⟩

/-- **A step of warpgroup 0 is good.** -/
theorem wg0_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {d : (frag P L g .wg0).D} {n : Cls → Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .wg0, d⟩, n)))
    (hJ : JF P L g (.inr ⟨.inl .wg0, d⟩, n)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inr ⟨.inl .wg0, d⟩, n) e := by
  obtain ⟨⟨hb, ⟨hR, hT⟩, h2, hwg⟩, -⟩ := id hJ
  have hok := wg0_live hp hX he hσ hJ
  refine wg_good (fun _ _ => trivial) (Wg0.succ_live hok) fun d' hn => ?_
  refine ⟨Nat.le_trans hb (bump_ge n e .bar0), ⟨fun h0 => ?_, fun h0 => ?_⟩,
    Nat.le_trans h2 (bump_ge n e .shfl), hwg⟩
  · have hev := ev_of_state hp hX he hσ hJ.1 (not_ub_of_bump h0)
    exact Wg0.ref_step hp (hR (Nat.le_zero.mp (h0 ▸ bump_ge n e .ub))) hev hok hn
  · have hev := ev_of_state hp hX he hσ hJ.1 (not_ub_of_bump h0)
    exact Wg0.tmemAt_step (hT (Nat.le_zero.mp (h0 ▸ bump_ge n e .ub))) hev hn
      (not_ub_of_bump h0)

/-- **A step of warpgroup 2 is good**: its machine does not stop at the event (`deq_live`). -/
theorem dequant_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {d : (frag P L g .dequant).D} {n : Cls → Nat} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .dequant, d⟩, n)))
    (hJ : JF P L g (.inr ⟨.inl .dequant, d⟩, n)) :
    VFrame.StepGood (threadSite P L) (JF P L) g (.inr ⟨.inl .dequant, d⟩, n) e := by
  obtain ⟨⟨hb, hR, h2, hwg⟩, -⟩ := id hJ
  refine wg_good (fun _ _ => trivial) (deq_live hp hX he hσ) fun d' hn => ?_
  refine ⟨Nat.le_trans hb (bump_ge n e .bar0), fun h0 => ?_, Nat.le_trans h2 (bump_ge n e .shfl),
    hwg⟩
  have hev := ev_of_state hp hX he hσ hJ.1 (not_ub_of_bump h0)
  exact Dequant.ref_step hp (hR (Nat.le_zero.mp (h0 ▸ bump_ge n e .ub))) hev hn

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {X : Execution}

/-- **Every step from a followed state with `JF` is good**, once no earlier event is bad. -/
theorem step_good (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {σ : (thread P L g).D} {e : Event} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some σ)) (hJ : JF P L g σ)
    (hprev : Prev P L X (g, k)) : VFrame.StepGood (threadSite P L) (JF P L) g σ e := by
  rcases σ with ⟨d | ⟨i | r, d⟩, n⟩
  · exact startup_step hp hX he hσ hJ hprev
  · cases i with
    | wg0 => exact wg0_step hp hX he hσ hJ
    | dequant => exact dequant_step hp hX he hσ hJ
    | wg1 =>
      rcases d with s | ⟨j | r, d⟩
      · exact head_step hp hX he hσ hJ hprev
      · cases j with
        | mma => exact mma_step hp hX he hσ hJ
        | idle => exact idle_step hJ
        | tma => exact tma_step hp hX he hσ hJ
        | index => exact index_step hp hX he hσ hJ
      · obtain ⟨⟨-, hW, -⟩, -⟩ := hJ
        exact hW.elim
  · obtain ⟨hW, -⟩ := hJ
    exact hW.elim

/-- **The thread machine follows every launched thread.** -/
theorem follow_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) :
    Follow P L X := by
  refine follow_site_iff.mpr fun g hg k => ?_
  obtain ⟨h1, h2⟩ := VFrame.followedOn (C := threadSite P L) (J := JF P L)
    (Q := fun g => g < L.threads) (VFrame.inductive_lex (VFrame.collUpTo X)) (fun _ _ => jf_init)
    (fun g _ _ _ hg he hσ hJ hprev =>
      step_good hp hX he hσ hJ hprev) hg k
  exact ⟨h1, fun d hd => (h2 d hd).1⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The MMA lane's length words are the launch's
-- domain: consistent

After the election the MMA lane records the parameters (the CTA is inside the batch,
`batch_in`) and then the words its two `.nc` length loads read, the row's words in a consistent
execution (`next_topk`, `next_extra`, `Mma/Nc.lean`); every other step keeps them
(`Mma.words_step`). So from the first Q load on the words are `lenWA`, `lenWB`
(`mma_words`), and the role's block count is the CTA's (`mma_rounds`). -/

/-! # The MMA warp reaches the trap only below the total's test

-- domain: consistent

Every state the machine reaches by a step that is at the trap records the two length words
whose padded total fails the test of the code (pcs 1887-1895): `succ_trapC`. The trap is built
only by `lensD`; no other transition builds it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- The trap's total test: the padded total of the recorded lengths is not above 63. -/
@[expose]
def TrapC (x : Mma.D) : Prop :=
  x.site = .trap → Word.scmpi .gt .s (Mma.r27 x.l0 x.l1) 63 = false

theorem lensD_trapC (d : Mma.D) (a b : BitVec 64) : TrapC (Mma.lensD d a b) := by
  unfold TrapC Mma.lensD
  split_ifs with h
  · intro h'; cases h'
  · intro _; simpa using h

theorem afterTopk_trapC (d : Mma.D) (a : BitVec 64) : TrapC (Mma.afterTopk P d a) := by
  unfold Mma.afterTopk
  split
  · exact lensD_trapC _ _ _
  · intro h; cases h

theorem leadNext_trapC (d : Mma.D) : TrapC (Mma.leadNext P L g d) := by
  unfold Mma.leadNext
  split
  · intro h; cases h
  · split
    · exact afterTopk_trapC _ _
    · intro h; cases h

theorem loopEntry_trapC (d : Mma.D) : TrapC (Mma.loopEntry d) := by
  unfold Mma.loopEntry
  split <;> intro h <;> cases h

theorem loopEnd_trapC (d : Mma.D) : TrapC (Mma.loopEnd d) := by
  unfold Mma.loopEnd
  split <;> intro h <;> cases h

theorem succ_trapC {d a : Mma.D} {f : Event} (h : Mma.succ P L g d f = some (some a)) :
    TrapC a := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp only [Mma.succ, Mma.poll, Mma.ncWord] at h
  all_goals ((repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals subst h
  all_goals first
    | with_reducible exact leadNext_trapC _
    | with_reducible exact afterTopk_trapC _ _
    | with_reducible exact lensD_trapC _ _ _
    | with_reducible exact loopEntry_trapC _
    | with_reducible exact loopEnd_trapC _
    | (simp only [TrapC]; intro h; cases h)
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **The words an MMA state after the election has recorded.** -/
@[expose]
def mmaWordsOk (P : Params) (L : Launch) (g : Nat) (d : Mma.D) : Prop :=
  match d.site with
  | .loadTopk => d.l1 = pw P.extra_topk
  | .loadExtra => d.l0 = lenWA P L (g / L.block)
  | .trap => d.l0 = lenWA P L (g / L.block) ∧ d.l1 = lenWB P L (g / L.block) ∧
      Word.scmpi .gt .s (Mma.r27 d.l0 d.l1) 63 = false
  | _ => d.l0 = lenWA P L (g / L.block) ∧ d.l1 = lenWB P L (g / L.block)

/-- The MMA states after the election with their words. -/
@[expose]
def MmaWordsR : (thread P L g).D → Prop :=
  SubR .mma fun d => Mma.Post d.site ∧ mmaWordsOk P L g d

private theorem ok_of {d : Mma.D} (ht : d.site ≠ .loadTopk) (hx : d.site ≠ .loadExtra)
    (h0 : d.l0 = lenWA P L (g / L.block)) (h1 : d.l1 = lenWB P L (g / L.block))
    (hq : TrapC d) : mmaWordsOk P L g d := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site with
  | loadTopk => exact absurd rfl ht
  | loadExtra => exact absurd rfl hx
  | trap => exact ⟨h0, h1, hq rfl⟩
  | _ => exact ⟨h0, h1⟩

private theorem words_of {d : Mma.D} (ht : d.site ≠ .loadTopk) (hx : d.site ≠ .loadExtra)
    (h : mmaWordsOk P L g d) :
    d.l0 = lenWA P L (g / L.block) ∧ d.l1 = lenWB P L (g / L.block) := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site with
  | loadTopk => exact absurd rfl ht
  | loadExtra => exact absurd rfl hx
  | trap => exact ⟨h.1, h.2.1⟩
  | _ => exact h

/-- The lengths' words after the first length `a`, the launch's. -/
private theorem ok_lens {d : Mma.D} {a b : BitVec 64} (ha : a = lenWA P L (g / L.block))
    (hb : b = lenWB P L (g / L.block)) : mmaWordsOk P L g (Mma.lensD d a b) := by
  unfold Mma.lensD
  split
  · exact ⟨ha, hb⟩
  · exact ⟨ha, hb, Bool.eq_false_iff.mpr ‹_›⟩

private theorem ok_after {d : Mma.D} {a : BitVec 64} (ha : a = lenWA P L (g / L.block))
    (hb : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true → d.l1 = lenWB P L (g / L.block)) :
    mmaWordsOk P L g (Mma.afterTopk P d a) := by
  unfold Mma.afterTopk
  split
  · exact ok_lens ha (hb ‹_›)
  · exact ha

/-- **The elected lane's first state records the launch's words** (or the parameters before
the loads). -/
theorem lead_ok (hp : Pre P L m) (d : Mma.D) : mmaWordsOk P L g (Mma.leadNext P L g d) := by
  unfold Mma.leadNext
  simp only [batch_in hp g, Bool.false_eq_true, ite_false]
  split
  · rename_i hA
    apply ok_after
    · simp only [lenWA, hA, ite_true]
    · intro hB
      simp only [lenWB, hB, ite_true]
  · simp only [mmaWordsOk]

/-- **The thread state behind an MMA event.** -/
theorem mma_fired (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {d : Mma.D} {n : Cls → Nat} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hσ : threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n))) :
    ∃ t ins o, (Mma.sites P L g).AtD d t ∧ kernel.code[(Mma.sites P L g).pc d]? = some ins ∧
      Fires ((Mma.sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
    thread_fired_site hp hX he hσ hub
  exact ⟨t, ins, o, hat, hc, hf⟩

/-- A step of the MMA lane after the election keeps its words. -/
private theorem step_ok (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {i : Nat} {f : Event} {d a : Mma.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g i =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)))
    (hf : (X.tr g)[i]? = some f) (hP : Mma.Post d.site) (hok : mmaWordsOk P L g d)
    (ha : Mma.succ P L g d f = some (some a)) : mmaWordsOk P L g a := by
  have hget : X.get (g, i) = some f := hf
  have hJ := (follow_iff.mp hFw g (V5.Frame.lt_of_get hX hget) i).2 _ hσ
  obtain ⟨-, ⟨-, -, ⟨-, hso⟩, -⟩, -, -⟩ := hJ
  have nub {s : Mma.Site} (hs : d.site = s) (hs' : s = .loadTopk ∨ s = .loadExtra) :
      ∀ fl, f.kind ≠ .ub fl := by
    intro fl hk
    rcases hs' with rfl | rfl <;> simp [Mma.succ, hs, Mma.ncWord, hk] at ha
  by_cases ht : d.site = .loadTopk
  · obtain ⟨t, ins, o, hat, hc, hf'⟩ := mma_fired hp hX hget (nub ht (.inl rfl)) hσ
    obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
    simp only at ht
    subst ht
    rw [Mma.next_topk hp hX hget hso hat hc hf', Option.some.injEq, Option.some.injEq] at ha
    subst ha
    have hA := hso.1 rfl
    simp only [mmaWordsOk] at hok
    apply ok_after
    · simp only [lenWA, hA, rowOf_cta, Bool.false_eq_true, ite_false]
    · intro hB
      simp only [lenWB, hB, hok, ite_true]
  by_cases hx : d.site = .loadExtra
  · obtain ⟨t, ins, o, hat, hc, hf'⟩ := mma_fired hp hX hget (nub hx (.inr rfl)) hσ
    obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
    simp only at hx
    subst hx
    rw [Mma.next_extra hp hX hget hso hat hc hf', Option.some.injEq, Option.some.injEq] at ha
    subst ha
    have hB := hso.2.1 rfl
    simp only [mmaWordsOk] at hok
    apply ok_lens hok
    simp only [lenWB, hB, rowOf_cta, Bool.false_eq_true, ite_false]
  obtain ⟨h0, h1, ht', hx'⟩ := Mma.words_step hP.1 ht hx ha
  obtain ⟨w0, w1⟩ := words_of ht hx hok
  exact ok_of ht' hx' (h0.trans w0) (h1.trans w1) (succ_trapC ha)

/-- **The MMA lane's states after its election record the launch's words**
(`mmaWordsOk`). -/
theorem mma_words_of (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j i : Nat} {inst : Nat}
    (hj : X.get (g, j) = some ⟨1853, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩) (hji : j < i)
    {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ)) :
    MmaWordsR σ := by
  obtain ⟨σj, hσj, hJj, hij, hevj, hpcj⟩ := ev_at hp hX hFw hj (fun _ h => by cases h)
  obtain ⟨dj, nj, rfl, -, hEj, hlj, -⟩ := mma_state hJj hij hevj hpcj
    ⟨show 1850 ≤ 1853 by decide, show 1853 < 2162 by decide⟩
  obtain ⟨hsj, -, -⟩ := Mma.ev_elect hlj hEj
  have hn : threadStateAt P L X g (j + 1) = (thread P L g).toMachine.next (some
      (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, dj⟩⟩, nj)) ⟨1853, .elect (2 ^ 32 - 1) inst
        (PTX.laneOf L g)⟩ := by
    rw [threadState_succ (P := P) (L := L) hj, hσj]
    rfl
  have hb : ∀ a, (wg1PartTable P L g (.inl .mma)).next dj
      ⟨1853, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ = some (some a) →
      subBack P L g .mma a = none := fun a ha => by
    simp only [wg1PartTable, siteTable, SiteFacts.next, wg1Parts, subSites, Mma.sites] at ha
    simp [Mma.succ, hsj] at ha
    subst ha
    simp [subBack, (Mma.lead_post (P := P) (L := L) (g := g) dj).2 _]
  cases hn' : (thread P L g).toMachine.next (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, dj⟩⟩, nj))
      ⟨1853, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ with
  | none =>
    rw [hn'] at hn
    have := threadState_none_mono hn (show j + 1 ≤ i by omega)
    rw [hσ] at this
    cases this
  | some o =>
    cases o with
    | none => simp [V5.SiteMachine.toMachine, Mma.succ, hsj] at hn'
    | some σ1 =>
      rw [hn'] at hn
      obtain ⟨a, ha, rfl⟩ := sub_step hn' (hb)
      simp only [wg1PartTable, siteTable, SiteFacts.next, wg1Parts, subSites, Mma.sites] at ha
      simp only [Mma.succ, hsj, ↓reduceIte, Option.some.injEq] at ha
      subst ha
      refine region_stays_ev MmaWordsR (j := j + 1) ?_ hn
        ⟨_, _, rfl, Mma.lead_post dj, lead_ok hp dj⟩ i (by omega) σ hσ
      rintro i0 σ0 σ' f - hσ0 ⟨d, n, rfl, hP, hl⟩ hf hn0
      obtain ⟨a, ha, rfl⟩ := sub_step hn0 fun a ha =>
        by simp [subBack, (Mma.succ_post (P := P) (L := L) (g := g) hP ha).2 _]
      exact ⟨a, _, rfl, Mma.succ_post hP ha, step_ok hp hX hFw hσ0 hf hP hl ha⟩

/-- **The MMA lane's states after an event of the MMA code after the election record the
launch's words** (`mmaWordsOk`). -/
theorem mma_words (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) {i : Nat} (hki : k ≤ i)
    {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ)) :
    MmaWordsR σ := by
  obtain ⟨j, hjk, inst, hj⟩ := mma_won hp hX hFw he hub hr
  exact mma_words_of hp hX hFw hj (by omega) hσ

/-- **The MMA lane's block count is the CTA's**: at a state after the length loads of a lane
with an event of the MMA code after the election, the blocks of the recorded words are
`blocksOf P L (g / L.block)`. -/
theorem mma_rounds (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) {i : Nat} (hki : k ≤ i) {d : Mma.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g i =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)))
    (ht : d.site ≠ .loadTopk) (hx : d.site ≠ .loadExtra) :
    Mma.rounds d.l0 d.l1 = blocksOf P L (g / L.block) := by
  obtain ⟨d', n', heq, -, hok⟩ := mma_words hp hX hFw he hub hr hki hσ
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
  obtain ⟨rfl, -⟩ := heq
  obtain ⟨h0, h1⟩ := words_of ht hx hok
  rw [h0, h1]
  simp only [Mma.rounds, blocksOf, roundsOf, nblkL, totL_eq, Mma.r27, Mma.nblk, Mma.pad, padL]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The MMA lane's exit is the closing one

The reference invariant of the MMA role allows two exits (`Mma/Ref.lean`): the early return of a
CTA beyond the batch right after the election, and the exit after the CTA barrier. For a lane with
an event of the MMA code after the election, only the second is reached: the machine enters the
exit from a state after the election only from the barrier (`mma_exit_from`), so an exit state
after that event follows a barrier state (`mma_bar_before`), whose counts (eight Q loads) rule out
the early return's (none); the exit's counts are the full ones (`mma_exit_counts`), those of the
CTA's block count behind an `exit` event (`mma_exit_full`). For the MMA
role's time exports (`Mma/Export/Time.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **From a state after the election the machine enters the exit only from the barrier.** -/
theorem mma_exit_from {d d' : Mma.D} {f : Event} (hP : Mma.Post d.site)
    (h : Mma.succ P L g d f = some (some d')) (hx : d'.site = .exit) (hd : d.site ≠ .exit) :
    d.site = .outBar := by
  obtain ⟨hs, hl⟩ := hP
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  cases site <;> simp only [Mma.succ, Mma.ncWord, Mma.poll] at h
  case elect => exact absurd rfl hs
  case leave i => exact absurd rfl (hl i)
  case exit => exact absurd rfl hd
  case outBar => rfl
  all_goals ((repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h)
  all_goals simp [Mma.afterTopk, Mma.lensD, Mma.loopEntry, Mma.loopEnd] at hx
  all_goals split_ifs at hx

/-- The counts at the barrier. -/
private theorem bar_cnt {d : Mma.D} {n : Mma.Cnt → Nat} (hc : Mma.RefCore L g d n)
    (hs : d.site = .outBar) : ∀ c, c ≠ .ub → n c = Mma.cntAt (Mma.objs L g) 31
      (Mma.rounds d.l0 d.l1) 0 false c := by
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  simp only at hs
  subst hs
  exact hc

/-- The state firing an MMA event after the election is not at the exit. -/
private theorem fire_ne (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) :
    ∃ d0 n0, threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d0⟩⟩, n0)) ∧ Mma.Post d0.site ∧
      d0.site ≠ .exit := by
  obtain ⟨σ0, hσ0, hJ0, hi0, hev0, hpc0⟩ := ev_at hp hX hFw he hu
  obtain ⟨d0, n0, rfl, -, hE0, hl0, -⟩ := mma_state hJ0 hi0 hev0 hpc0 ⟨by omega, hr.2⟩
  have h1 := hE0.1
  refine ⟨d0, n0, hσ0, ⟨fun h => ?_, hl0⟩, fun h => ?_⟩ <;> rw [h] at h1 <;>
    simp only [Mma.Site.pc] at h1 <;> omega

/-- **An exit state after an MMA event after the election follows a barrier state.** -/
theorem mma_bar_before (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) :
    ∀ i, k ≤ i → ∀ (d : Mma.D) n, threadStateAt P L X g i =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)) → d.site = .exit →
      ∃ i' < i, ∃ d' : Mma.D, ∃ n', threadStateAt P L X g i' =
        some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d'⟩⟩, n')) ∧ d'.site = .outBar := by
  obtain ⟨d0, n0, hσ0, hP0, hx0⟩ := fire_ne hp hX hFw he hu hr
  have hreg := region_stays PostR post_next hσ0 ⟨d0, n0, rfl, hP0⟩
  intro i
  induction i with
  | zero =>
    intro hk d n hσ hx
    rw [show k = 0 by omega] at hσ0
    rw [hσ0] at hσ
    simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq,
      true_and] at hσ
    rw [hσ.1] at hx0
    exact absurd hx hx0
  | succ i ih =>
    intro hki d n hσ hx
    by_cases hk : k = i + 1
    · subst hk
      rw [hσ0] at hσ
      simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq,
        true_and] at hσ
      rw [hσ.1] at hx0
      exact absurd hx hx0
    cases hf : (X.tr g)[i]? with
    | none =>
      have hl : (X.tr g).length ≤ i := List.getElem?_eq_none_iff.mp hf
      rw [threadState_of_le (by omega), ← threadState_of_le hl] at hσ
      obtain ⟨i', hi', h⟩ := ih (by omega) d n hσ hx
      exact ⟨i', by omega, h⟩
    | some f =>
      rw [threadState_succ (P := P) (L := L) hf] at hσ
      cases hs : threadStateAt P L X g i with
      | none => rw [hs] at hσ; cases hσ
      | some o =>
        rw [hs] at hσ
        cases o with
        | none => simp [V5.SiteMachine.toMachine] at hσ
        | some σ1 =>
          obtain ⟨d1, n1, rfl, hP1⟩ := hreg i (by omega) σ1 hs
          by_cases hx1 : d1.site = .exit
          · obtain ⟨i', hi', h⟩ := ih (by omega) d1 n1 hs hx1
            exact ⟨i', by omega, h⟩
          · obtain ⟨a, ha, hσa⟩ := sub_step hσ fun a ha =>
              by simp [subBack, (Mma.succ_post (P := P) (L := L) (g := g) hP1 ha).2 _]
            simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hσa
            rw [← hσa.1] at ha
            exact ⟨i, by omega, d1, n1, hs, mma_exit_from hP1 ha hx hx1⟩

/-- **The counts at an exit state after an MMA event after the election are the full ones**
(before undefined behaviour). -/
theorem mma_exit_counts (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) {i : Nat} (hki : k ≤ i) {d : Mma.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g i =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)))
    (hx : d.site = .exit) (hu0 : ((X.tr g).take i).countP (cls .ub) = 0)
    (hu1 : ((X.tr g).take i).countP (Mma.cls .ub) = 0) :
    ∀ c, c ≠ .ub → ((X.tr g).take i).countP (Mma.cls c) =
      Mma.cntAt (Mma.objs L g) 31 (Mma.rounds d.l0 d.l1) 0 true c := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨i', hi', d', n', hσ', hb⟩ := mma_bar_before hp hX hFw he hu hr i hki d n hσ hx
  have hmono : ∀ c, ((X.tr g).take i').countP c ≤ ((X.tr g).take i).countP c := fun c =>
    (List.take_sublist_take_left hi'.le).countP_le
  have href : ∀ {j} {d : Mma.D} {n : Cls → Nat}, threadStateAt P L X g j =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)) → j ≤ i →
      Mma.RefCore L g d (fun c => ((X.tr g).take j).countP (Mma.cls c)) := by
    intro j d n hs hj
    obtain ⟨-, ⟨-, -, ⟨hR, -⟩, -⟩, -, -⟩ := (follow_iff.mp hFw g hg j).2 _ hs
    have hc : ∀ c, n c = ((X.tr g).take j).countP (cls c) := state_count hs
    simp only [hc] at hR
    have h0 : ((X.tr g).take j).countP (cls .ub) = 0 := by
      have := (List.take_sublist_take_left (l := X.tr g) hj).countP_le (p := cls .ub); omega
    have h1 : ((X.tr g).take j).countP (Mma.cls .ub) = 0 := by
      have := (List.take_sublist_take_left (l := X.tr g) hj).countP_le (p := Mma.cls .ub); omega
    exact hR h0 h1
  have hb8 := (bar_cnt (href hσ' hi'.le) hb) .tma (by simp)
  rcases Mma.exit_cnt (href hσ (Nat.le_refl i)) hx with h0 | h0
  · have ha := h0 .tma (by simp)
    have hm := hmono (Mma.cls .tma)
    have z0 : Mma.cntAt (Mma.objs L g) 1 0 0 false .tma = 0 := by
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt]
    have z8 : Mma.cntAt (Mma.objs L g) 31 (Mma.rounds d'.l0 d'.l1) 0 false .tma = 8 := by
      simp [Mma.cntAt, Mma.proCnt, Mma.loopCnt]
    exfalso
    omega
  · exact h0

/-- **The counts behind an `exit` of a lane with an MMA event after the election** are the full
ones of the CTA's block count. -/
theorem mma_exit_full (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) {x pc : Nat} (hx : X.get (g, x) = some ⟨pc, .exit⟩) :
    ∀ c, c ≠ .ub → ((X.tr g).take x).countP (Mma.cls c) =
      Mma.cntAt (Mma.objs L g) 31 (blocksOf P L (g / L.block)) 0 true c := by
  have hg := V5.Frame.lt_of_get hX hx
  have hl := Execution.exit_last hX hg hx
  have hk : k ≤ x := by
    have : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    omega
  obtain ⟨d0, n0, hσ0, hP0, -⟩ := fire_ne hp hX hFw he hu hr
  obtain ⟨σ, hσ, -, -, hev, -⟩ := ev_at hp hX hFw hx (fun _ h => by cases h)
  obtain ⟨d, n, rfl, hP⟩ :=
    region_stays PostR post_next hσ0 ⟨d0, n0, rfl, hP0⟩ x hk σ hσ
  have hs : d.site = .exit := by
    obtain ⟨-, hk'⟩ : Mma.Ev L g d ⟨pc, .exit⟩ := hev
    obtain ⟨-, hl'⟩ := hP
    obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
    cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv] at hk' ⊢
    case leave i => exact hl' i rfl
  have hR := mma_rounds hp hX hFw he hu hr hk hσ
    (by rw [hs]; intro h; cases h) (by rw [hs]; intro h; cases h)
  rw [← hR]
  exact mma_exit_counts hp hX hFw he hu hr hk hσ hs
    ((state_count hσ .ub).symm.trans (state_ub hX hσ hx)) (take_noUb hX hx)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The measure along a followed thread

Every step of a followed thread from a state before an event that is no undefined behaviour keeps
the glued measure (`Common/Measure.lean`) and every counted event raises it (`measure_raise`):
the startup and warpgroup 1's head and idle code raise their measures at every step, the
warpgroup-1 dispatch and the startup's exit enter a fragment above the state's slot, an MMA or
TMA lane that lost its election returns to the idle code above the MMA and TMA codes, and inside
a role the role's `measure_step` (a failed poll does not count) applies with the role's reference
invariant at both states: the role table's invariant (the thread is followed at both events), with
no undefined behaviour counted, globally (`state_ub`) and in the role's own class (the lanes'
`take_noUb`; the event is none). The index warp's measure is invariant-free (`Index.bplace`). -/

/-! # The termination measure of the thread machine

The glued measure, assembled from the roles' measures: the startup's (`Startup.measure`, at most
`34`), every warpgroup's state above it (from `fragBase`); in warpgroup 1 the head
(`Wg1.measure`, at most `2`), its sub-roles above it, and the idle code above the MMA and TMA
codes (a lane of warp 4 or 5 that lost its election enters it from them). Every role's slot
(`wg0Measure`, `dequantMeasure`, `mmaMeasure`, `tmaMeasure`, `indexMeasure`) holds its lane's
measure; `subTop` is the MMA and TMA codes' top. Every state's measure is at most `top`
(`measure_le`); along a followed thread every step keeps it and every counted event raises it
(`Common/Bound.lean`), so a thread's counted events are at most `top + 2`
(`Common/Export/Bound.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-- The first measure of the warpgroups' states: above every startup state. -/
@[expose]
def fragBase : Nat := 35

/-! ### The slots -/

/-- **Slot `Wg0`**: warpgroup 0's place capped at its top (`Wg0/Measure.lean`). -/
@[expose]
def wg0Measure (P : Params) (L : Launch) (g : Nat) :
    (wg0Code P L g (warpW L g)).D → (Cls → Nat) → Nat :=
  fun d _ => Wg0.measure d

/-- **Slot `Dequant`**: warpgroup 2's place capped at its top (`Dequant/Measure.lean`). -/
@[expose]
def dequantMeasure (P : Params) (L : Launch) (g : Nat) :
    (dequantCode P L g (warpW L g)).D → (Cls → Nat) → Nat :=
  fun d _ => Dequant.measure d

/-- **Slot `Mma`**. -/
@[expose]
def mmaMeasure (P : Params) (L : Launch) (g : Nat) : (mmaCode P L g).D → (Cls → Nat) → Nat :=
  fun d _ => Mma.measure d

/-- **Slot `Tma`**: the TMA warp's place capped at its top (`Tma/Measure.lean`). -/
@[expose]
def tmaMeasure (P : Params) (L : Launch) (g : Nat) : (tmaCode P L g).D → (Cls → Nat) → Nat :=
  fun d _ => Tma.measure d

/-- **Slot `Index`**: the index warp's bound place, its loops ranked by their counters
(`Index/Measure.lean`, `Index.bplace`). -/
@[expose]
def indexMeasure (P : Params) (L : Launch) (g : Nat) : (indexCode P L g).D → (Cls → Nat) → Nat :=
  fun d _ => Index.bplace d

/-- The largest measure of the MMA and TMA codes (the lanes B and T raise it). -/
@[expose]
def subTop : Nat := max Mma.top Tma.top

/-- **Slot `Wg1`**: the head below its sub-roles, the idle code above the MMA and TMA codes. -/
@[expose]
def wg1Measure (P : Params) (L : Launch) (g : Nat) : (wg1Code P L g).D → (Cls → Nat) → Nat
  | .inl s, _ => Wg1.measure s
  | .inr ⟨.inl .mma, d⟩, n => 3 + mmaMeasure P L g d n
  | .inr ⟨.inl .tma, d⟩, n => 3 + tmaMeasure P L g d n
  | .inr ⟨.inl .index, d⟩, n => 3 + indexMeasure P L g d n
  | .inr ⟨.inl .idle, s⟩, _ => 4 + subTop + Wg1.imeasure s
  | .inr ⟨.inr _, _⟩, _ => 3

/-! ### The measure -/

/-- The measure of each warpgroup's state. -/
@[expose]
def fragMeasure (P : Params) (L : Launch) (g : Nat) :
    (i : Entry) → (frag P L g i).D → (Cls → Nat) → Nat
  | .wg0 => wg0Measure P L g
  | .wg1 => wg1Measure P L g
  | .dequant => dequantMeasure P L g

/-- **The measure of a state of the thread machine**; a stub's is `fragBase`. -/
@[expose]
def measure (P : Params) (L : Launch) (g : Nat) : (thread P L g).D → Nat
  | (.inl d, _) => Startup.measure d
  | (.inr ⟨.inl i, d⟩, n) => fragBase + fragMeasure P L g i d n
  | (.inr ⟨.inr _, _⟩, _) => fragBase

/-- **The largest measure.** -/
@[expose]
def top : Nat :=
  fragBase + (Wg0.top + Dequant.top + (4 + subTop + 3) + (3 + Index.btop))

/-- **Every state's measure is at most `top`.** -/
theorem measure_le (P : Params) (L : Launch) (g : Nat) (σ : (thread P L g).D) :
    measure P L g σ ≤ top := by
  have h0 := Wg0.measure_le
  have h1 := Dequant.measure_le
  have h2 := Mma.measure_le
  have h3 := Tma.measure_le
  have h4 := Index.bplace_le
  have h5 := Wg1.time_le
  have h6 := Wg1.itime_le
  have hm : Mma.top ≤ subTop := Nat.le_max_left _ _
  have ht : Tma.top ≤ subTop := Nat.le_max_right _ _
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d⟩
  · have := Startup.measure_le d
    simp only [measure, top, fragBase]
    omega
  · cases i with
    | wg0 => have := h0 d; simp only [measure, fragMeasure, wg0Measure, top]; omega
    | dequant => have := h1 d; simp only [measure, fragMeasure, dequantMeasure, top]; omega
    | wg1 =>
      rcases d with s | ⟨j | r, d⟩
      · have := h5 s; simp only [measure, fragMeasure, wg1Measure, Wg1.measure, top]; omega
      · cases j with
        | mma => have := h2 d; simp only [measure, fragMeasure, wg1Measure, mmaMeasure, top]; omega
        | tma => have := h3 d; simp only [measure, fragMeasure, wg1Measure, tmaMeasure, top]; omega
        | index =>
          have := h4 d; simp only [measure, fragMeasure, wg1Measure, indexMeasure, top]; omega
        | idle =>
          have := h6 d; simp only [measure, fragMeasure, wg1Measure, Wg1.imeasure, top]; omega
      · simp only [measure, fragMeasure, wg1Measure, top]; omega
  · simp only [measure, top]; omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The measure keeps from `a` to `b`, and a counted event `e` raises it. -/
@[expose]
def Raise (a b : Nat) (e : Event) : Prop := a ≤ b ∧ (e.counts = true → a < b)

theorem Raise.of_lt {a b : Nat} {e : Event} (h : a < b) : Raise a b e :=
  ⟨Nat.le_of_lt h, fun _ => h⟩

theorem Raise.add {a b : Nat} {e : Event} (c : Nat) (h : Raise a b e) : Raise (c + a) (c + b) e :=
  ⟨Nat.add_le_add_left h.1 c, fun hc => Nat.add_lt_add_left (h.2 hc) c⟩

theorem map_some {α β : Type} {o : Option (Option α)} {f : α → β} {b : β}
    (h : o.map (Option.map f) = some (some b)) : ∃ a, o = some (some a) ∧ f a = b := by
  rcases o with _ | _ | a
  · cases h
  · cases h
  · simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h⟩

/-- A class the event is not in keeps its count. -/
theorem bump_keep {n : Cls → Nat} {e : Event} {c : Cls} (h : cls c e = false) :
    V5.SiteMachine.bump cls n e c = n c := by
  simp [V5.SiteMachine.bump, h]

theorem cls_ub {e : Event} (hu : ∀ f, e.kind ≠ .ub f) : cls .ub e = false := by
  show (match e.kind with | .ub _ => true | _ => false) = false
  split
  next f hf => exact absurd hf (hu f)
  next => rfl

theorem wg0_ub {e : Event} (hu : ∀ f, e.kind ≠ .ub f) : cls (.wg0 .ub) e = false := by
  have hk : Wg0.kindOf e ≠ some .ub := by unfold Wg0.kindOf; split <;> simp_all
  simp [cls, Wg0.cls, hk]

theorem dequant_ub {e : Event} (hu : ∀ f, e.kind ≠ .ub f) : cls (.dequant .ub) e = false := by
  have hk : Dequant.kindOf e ≠ some .ub := by unfold Dequant.kindOf; split <;> simp_all
  simp [cls, Dequant.cls, hk]

/-- A sub-role's state `d` of a lane that lost its election (MMA or TMA) returns to the idle code
above it, or (out of the idle gate) to a stub, which no followed state is. -/
theorem back_raise {e : Event} {j : SubEntry} {d : (subFrag P L g j).D} {d' : (subFrag P L g j).D}
    {n n' : Cls → Nat} {p : (wg1HeadCode P L g).D} (hx : wg1Measure P L g (.inr ⟨.inl j, d⟩) n ≤
      3 + subTop) (hb : subBack P L g j d' = some p)
    (hJ' : (table P L).J g (.inr ⟨.inl .wg1, enterTable (wg1HeadCode P L g)
      (wg1PartTable P L g)
      (selectRole (wg1Enter P L g) (subSel P L g)) p⟩, n')) :
    Raise (measure P L g (.inr ⟨.inl .wg1, .inr ⟨.inl j, d⟩⟩, n))
      (measure P L g (.inr ⟨.inl .wg1, enterTable (wg1HeadCode P L g)
        (wg1PartTable P L g)
        (selectRole (wg1Enter P L g) (subSel P L g)) p⟩, n')) e := by
  have hp : p = Wg1.Site.idle := by
    cases j <;> simp only [subBack, reduceCtorEq] at hb
    · split at hb
      · split_ifs at hb; exact (Option.some.inj hb).symm
      · cases hb
    · split at hb
      · split_ifs at hb; exact (Option.some.inj hb).symm
      · cases hb
  subst hp
  cases ho : subOk L g .idle
  · simp only [V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf, subSel, ho, Option.map_some,
      Bool.false_eq_true, ↓reduceIte] at hJ'
    obtain ⟨-, hF, -⟩ := hJ'
    exact hF.elim
  · refine Raise.add fragBase (Raise.of_lt ?_)
    simp only [V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf, subSel, ho, Option.map_some,
      ↓reduceIte]
    exact Nat.lt_of_le_of_lt hx
      (show 3 + subTop < 4 + subTop + Wg1.imeasure (idleFirst P L g) by omega)

/-- **Every step of a followed thread keeps the measure, and a counted event raises it.** -/
theorem measure_raise (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) {k : Nat} {σ σ' : (thread P L g).D} {e : Event}
    (he : X.get (g, k) = some e) (hσ : threadStateAt P L X g k = some (some σ))
    (hu : ∀ f, e.kind ≠ .ub f) (hn : (thread P L g).next σ e = some (some σ')) :
    Raise (measure P L g σ) (measure P L g σ') e := by
  have hF := follow_iff.mp hFw
  have hJ := (hF g hg k).2 σ hσ
  have hσ' : threadStateAt P L X g (k + 1) = some (some σ') := by
    rw [threadState_succ (P := P) (L := L) he, hσ]; exact hn
  have hJ' := (hF g hg (k + 1)).2 σ' hσ'
  have h0 := state_ub hX hσ he
  obtain ⟨s, n⟩ := σ
  have hc := state_count hσ
  have h0' : V5.SiteMachine.bump cls n e .ub = 0 := by rw [bump_keep (cls_ub hu)]; exact h0
  rcases s with d | ⟨i | r, d⟩
  · rw [next_startup] at hn
    obtain ⟨d', hs, rfl⟩ := map_some hn
    refine Raise.of_lt ?_
    have hlt := Startup.measure_step hs
    have hle := Startup.measure_le d
    unfold enterTable V5.SiteMachine.enter
    split
    · next x _ =>
      rcases x with i | r
      · simp only [measure, fragBase]; omega
      · simp only [measure, fragBase]; omega
    · simp only [measure]; omega
  · cases i with
    | wg0 =>
      rw [next_frag] at hn
      obtain ⟨d', hs, rfl⟩ := map_some hn
      have hw : n (.wg0 .ub) = 0 := (hc _).trans (wg0_take_noUb hX he)
      have hw' : V5.SiteMachine.bump cls n e (.wg0 .ub) = 0 := by
        rw [bump_keep (wg0_ub hu)]
        exact hw
      obtain ⟨-, hW, -⟩ := hJ
      obtain ⟨-, hW', -⟩ := hJ'
      exact Raise.add fragBase (Wg0.measure_step (hW.1 h0 hw).1 (hW'.1 h0' hw').1 hs)
    | dequant =>
      rw [next_frag] at hn
      obtain ⟨d', hs, rfl⟩ := map_some hn
      have hw : n (.dequant .ub) = 0 := (hc _).trans (wg2_take_noUb hX he)
      have hw' : V5.SiteMachine.bump cls n e (.dequant .ub) = 0 := by
        rw [bump_keep (dequant_ub hu)]; exact hw
      obtain ⟨-, hW, -⟩ := hJ
      obtain ⟨-, hW', -⟩ := hJ'
      exact Raise.add fragBase (Dequant.measure_step (hW h0) hw (hW' h0') hw' hs)
    | wg1 =>
      rcases d with s | ⟨j | r, d⟩
      · rw [next_head] at hn
        obtain ⟨s', hs, rfl⟩ := map_some hn
        refine Raise.add fragBase (Raise.of_lt ?_)
        have hlt := Wg1.measure_step hs
        have hle := Wg1.time_le s
        unfold enterTable V5.SiteMachine.enter
        split
        · next x _ =>
          rcases x with j | r
          · cases j <;> simp only [fragMeasure, wg1Measure, Wg1.measure] at hlt hle ⊢ <;> omega
          · simp only [fragMeasure, wg1Measure, Wg1.measure] at hlt hle ⊢; omega
        · simp only [fragMeasure, wg1Measure]; exact hlt
      · rw [next_sub] at hn
        obtain ⟨d', hs, rfl⟩ := map_some hn
        cases j with
        | mma =>
          have hw : n (.mma .ub) = 0 := (hc _).trans (take_noUb hX he)
          obtain ⟨-, ⟨-, -, ⟨hM, -⟩, -⟩, -⟩ := hJ
          have hx : wg1Measure P L g (.inr ⟨.inl .mma, d⟩) n ≤ 3 + subTop := by
            have := Mma.measure_le d
            have : Mma.top ≤ subTop := Nat.le_max_left _ _
            simp only [wg1Measure, mmaMeasure]; omega
          cases hb : subBack P L g .mma d' with
          | some p =>
            simp only [V5.SiteMachine.backEnter, hb] at hJ' ⊢
            exact back_raise hx hb hJ'
          | none =>
            simp only [V5.SiteMachine.backEnter, hb] at hJ' ⊢
            obtain ⟨-, ⟨-, -, ⟨hM', -⟩, -⟩, -⟩ := hJ'
            have hw' := Mma.bump_ub (n := fun c => n (.mma c)) hu hw
            exact Raise.add fragBase (Raise.add 3 (Mma.measure_step (hM h0 hw) (hM' h0' hw') hs))
        | tma =>
          have hw : n (.tma .ub) = 0 := (hc _).trans (lane5_take_noUb hX he)
          obtain ⟨-, ⟨-, -, ⟨hM, -⟩, -⟩, -⟩ := hJ
          have hx : wg1Measure P L g (.inr ⟨.inl .tma, d⟩) n ≤ 3 + subTop := by
            have := Tma.measure_le d
            have : Tma.top ≤ subTop := Nat.le_max_right _ _
            simp only [wg1Measure, tmaMeasure]; omega
          cases hb : subBack P L g .tma d' with
          | some p =>
            simp only [V5.SiteMachine.backEnter, hb] at hJ' ⊢
            exact back_raise hx hb hJ'
          | none =>
            simp only [V5.SiteMachine.backEnter, hb] at hJ' ⊢
            obtain ⟨-, ⟨-, -, ⟨hM', -⟩, -⟩, -⟩ := hJ'
            have hw' := Tma.bump_ub0 (n := fun c => n (.tma c)) hu hw
            exact Raise.add fragBase (Raise.add 3 (Tma.measure_step (hM h0 hw) (hM' h0' hw') hs))
        | index =>
          simp only [V5.SiteMachine.backEnter, subBack]
          exact Raise.add fragBase (Raise.add 3 (Index.bplace_mono hs))
        | idle =>
          simp only [V5.SiteMachine.backEnter, subBack]
          exact Raise.add fragBase (Raise.add (4 + subTop) (Raise.of_lt (Wg1.imeasure_step hs)))
      · rw [next_frag] at hn
        simp [frag, siteTable, SiteFacts.next, warpgroupSite, wg1Parts, stubSite] at hn
  · simp [thread] at hn

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section

public section

/-! # The following theorem of the launch

`follow_of`: every consistent execution is followed by the thread machine (`Follow`), with no
premise beyond `Pre`. The proof is `Common/FollowProof.lean`'s `follow_at`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The following theorem of the launch.** -/
theorem follow_of (hp : Pre P L m) :
    ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X :=
  fun _ hX => follow_at hp hX

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The side conditions of a warp-level step

Two of the facts the library's warp progress lemmas ask of the kernel besides its own relation: no
lane waits for a launch and no lane is canceled (the code issues no cluster launch control
request). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {L : Launch} {m : Mem0} {X : Execution}

/-- Every thread is launched. -/
theorem launched_all (hX : Consistent L kernel Assumptions.all m X) :
    ∀ h, Step.Launched L X h := fun _ ⟨_, _, _, hi⟩ => (noClcIssue hX hi).elim

/-- No thread is canceled. -/
theorem noCanceled (hX : Consistent L kernel Assumptions.all m X) :
    ∀ h, ¬ ClcCanceled L X h := by
  rintro h ⟨-, r, hr⟩
  obtain ⟨i, s, ts, -, ⟨pc, hi⟩, -⟩ := hX.clc.canceled_has_issue hr
  exact noClcIssue hX ⟨pc, hi⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A followed thread's events are bounded

The trace-level bound of the bound leaf: in a consistent execution that the thread machine
follows, every launched thread makes at most a fixed number of counted events (`Event.counts`: a
failed poll does not count). The glued measure's top less the measure of the thread's state is a
rank that every step from a followed state keeps and every counted event lowers
(`measure_raise`), so the V5 trace rank bounds the counted events by the
top plus two (the stop and the death). The number depends on nothing (the roles' places are
capped, the index warp's loops by their 32-bit counters). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **Every thread of a followed consistent execution makes boundedly many counted events.** -/
theorem thread_counts (hp : Pre P L m) :
    ∃ N, ∀ X, Consistent L kernel Assumptions.all m X → Follow P L X →
      ∀ g < L.threads, (X.tr g).countP Event.counts ≤ N := by
  refine ⟨top + 2, fun X hX hFw g hg => ?_⟩
  have hF := follow_iff.mp hFw
  have ht : V5.Frame.Tracked (threadSite P L) X := fun h k hh hs =>
    (hF h hh k).1 hs
  have h := countFollowed (C := threadSite P L) (fun _ _ => threadSite_sound hp) hX hg ht
    (fun σ => top - measure P L g σ)
    fun k d d' e he hσ hu hn => by
      obtain ⟨h1, h2⟩ := measure_raise hX hFw hg he hσ hu
        ((threadSite_next P L g d e).symm.trans hn)
      have := measure_le P L g d'
      split
      · have := h2 ‹_›
        omega
      · omega
  have := measure_le P L g (thread P L g).init
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The dispatch's row: where an mbarrier event is

`mbarRow_place`: under `Follow`, an event of a launched lane that names an mbarrier is at a pc of
the code of the role whose lane condition the lane meets (`MbarRow.Place`). The state behind the
event is at the event's pc and in its role's code (`place_state`, `Common/Where.lean`), or at the
final `ret`, whose event is `exit` and names no mbarrier. `barRow_place`: the same for a
named-barrier event (`BarRow.Place`), `tmemRow_place` for a `tcgen05` event (`TmemRow.Place`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- An event of a launched lane, neither undefined behaviour nor `exit`, is at a pc of the code of
the role whose lane condition the lane meets. -/
private theorem event_place (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hne : e.kind ≠ .exit) :
    StartupAt e.pc ∨ Wg0At L g e.pc ∨ Wg1At L g e.pc ∨ MmaAt L g e.pc ∨ TmaAt L g e.pc ∨
      IndexAt L g e.pc ∨ DequantAt L g e.pc := by
  obtain ⟨σ, hσ, hJ, hi, -, hpc⟩ := ev_at hp hX hFw he hub
  rw [hpc]
  rcases place_state hp hJ hi with h | h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
  · exfalso
    obtain ⟨t, ins, o, -, -, hc, hf⟩ :=
      thread_fired_site hp hX he hσ hub
    exact hne (congrArg Event.kind (ReturnV5.fired h hc hf).1)

/-- **Row `MbarRow.Place`**. -/
theorem mbarRow_place (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MbarRow.Place P L X := by
  intro g k e l _ he hm
  obtain ⟨pc, kd⟩ := e
  refine event_place hp hX hFw he ?_ ?_
  · rintro f rfl
    simp [MbarRow.Names] at hm
  · rintro rfl
    simp [MbarRow.Names] at hm

/-- **Row `BarRow.Place`**. -/
theorem barRow_place (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Place P L X := by
  intro g k e _ he hb
  obtain ⟨pc, kd⟩ := e
  refine event_place hp hX hFw he ?_ ?_
  · rintro f rfl
    simp [Execution.isBar] at hb
  · rintro rfl
    simp [Execution.isBar] at hb

/-- **Row `TmemRow.Place`**. -/
theorem tmemRow_place (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRow.Place P L X := by
  intro g k e c _ he hk
  refine event_place hp hX hFw he ?_ ?_
  · intro f h; rw [hk] at h; cases h
  · intro h; rw [hk] at h; cases h

/-- **Row `MemRow.Place`**. -/
theorem memRow_place (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRow.Place P L X := by
  intro g k e _ he hm
  refine event_place hp hX hFw he ?_ ?_ <;>
    rcases hm with ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, o, n, h⟩ <;>
    first | (intro f hf; rw [h] at hf; cases hf) | (intro hf; rw [h] at hf; cases hf)

/-- **Where a tensor copy is issued**: a tensor load or store of a launched lane is at a pc of
the code of the role whose lane condition the lane meets. -/
theorem tensor_place (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hk : (∃ a s, e.kind = .tensorIssue a s) ∨ ∃ a s, e.kind = .tensorStore a s) :
    StartupAt e.pc ∨ Wg0At L g e.pc ∨ Wg1At L g e.pc ∨ MmaAt L g e.pc ∨ TmaAt L g e.pc ∨
      IndexAt L g e.pc ∨ DequantAt L g e.pc := by
  have hn : (∀ f, e.kind ≠ .ub f) ∧ e.kind ≠ .exit := by
    rcases hk with ⟨a, s, h⟩ | ⟨a, s, h⟩ <;> rw [h] <;>
      exact ⟨fun f hf => (by cases hf), fun hf => (by cases hf)⟩
  exact event_place hp hX hFw he hn.1 hn.2

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

public section

/-! # An event at a state of warpgroup 1 fires from a strictly good concrete state

`strict_event`: an event fired from a state of the head, the idle code, the MMA warp or the TMA
warp of a followed lane is its site's event, fired from a concrete state that is strictly good
(`Code.Good`), not a fault alternative (`thread_strict_site`, with `thread_prev`: the step before it
is strict for its event). For a TMA state the step before it from a TMA state is the caller's
(`htma`). The machine dies at the event only where the sub-role's own machine does
(`thread_next_none_sub`, `thread_next_none_head`). -/

/-! # The step before a state of warpgroup 1's head, idle code, MMA or TMA warp is strict

`thread_prev`: when the thread machine's step from `dj` on event `e` reaches a state `σ` of the
head, the idle code, the MMA warp or the TMA warp, the step is strict for that event
(`Code.StepFor`). The predecessors are the startup (strict), the head (its shuffle is strict for
the words it reaches these roles by: `Wg1.stepFor_hsh`), the idle code, the MMA warp and the TMA
warp's election (a lane that loses it returns to the idle code). The TMA warp's other steps are
tolerant: for a TMA target `σ` the step from a TMA state is the caller's (`htma`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The shapes of a state of the head, the idle code, the MMA warp or the TMA warp. -/
theorem strict_shapes {σ : (thread P L g).D}
    (h : InRole P L g .wg1 σ ∨ InRole P L g .mma σ ∨ InRole P L g .tma σ) :
    (∃ s, σ.1 = .inr ⟨Sum.inl Entry.wg1, .inl s⟩) ∨
    (∃ s, σ.1 = .inr ⟨Sum.inl Entry.wg1, .inr ⟨Sum.inl SubEntry.idle, s⟩⟩) ∨
    (∃ d, σ.1 = .inr ⟨Sum.inl Entry.wg1, .inr ⟨Sum.inl SubEntry.mma, d⟩⟩) ∨
    (∃ d, σ.1 = .inr ⟨Sum.inl Entry.wg1, .inr ⟨Sum.inl SubEntry.tma, d⟩⟩) := by
  rcases h with h | h | h <;> cases h
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, rfl⟩))
  · exact .inr (.inr (.inr ⟨_, rfl⟩))

/-- Only the election leads the TMA warp to a hand-back state. -/
private theorem tma_leave_elect {d d3 : Tma.D} {e : Event} {s : IdleSite}
    (hn : Tma.succ P L g d e = some (some d3)) (hs : d3.site = .leave s) :
    d.site = .elect := by
  obtain ⟨site, a⟩ := d
  obtain ⟨site3, b⟩ := d3
  cases site <;> simp only [Tma.succ] at hn ⊢
  all_goals try simp only [Tma.poll, Tma.rdAny, Tma.afterQuad, Tma.ncWord, Tma.afterTopk, Tma.lensD,
    Tma.loopEntry, Tma.loopEnd, Tma.word32] at hn
  all_goals try (repeat' split at hn)
  all_goals simp_all [Tma.afterGather, Tma.afterCoord]
  all_goals (obtain ⟨hn, -⟩ := hn; split_ifs at hn)

/-- A word `7` does not reach the head, the idle code, the MMA warp or the TMA warp. -/
private theorem hsh_not7 {e : Event} {d' : (wg1Code P L g).D}
    (hn : (wg1Code P L g).next (Sum.inl Wg1.Site.hsh) e = some (some d'))
    (hd : (∃ s, d' = Sum.inl s) ∨ (∃ s, d' = .inr ⟨Sum.inl SubEntry.idle, s⟩) ∨
      (∃ d, d' = .inr ⟨Sum.inl SubEntry.mma, d⟩) ∨ (∃ d, d' = .inr ⟨Sum.inl SubEntry.tma, d⟩)) :
    ∀ md av bv cv x ok, e = ⟨Wg1.Site.pc P L g .hsh, .shfl md av bv cv (.bits 32 x) ok⟩ →
      ¬ Word.scmpi .eq .b x 7 = true := by
  intro md av bv cv x ok he c7
  subst he
  change (wg1Loop P L g).next (.inl Wg1.Site.hsh) _ = some (some d') at hn
  rw [V5.SiteMachine.loop_next_inl] at hn
  dsimp only [Wg1.headSiteMachine] at hn
  simp only [Wg1.succ, Wg1.dispatch, c7, ↓reduceIte, Option.map_some, Option.some.injEq,
    V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf, subSel] at hn
  split at hn <;> split at hn <;> rcases hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
    simp_all

/-- A step of a sub-role's state in warpgroup 1's dispatch level. -/
private theorem wg1_next_inr {i : SubEntry} {d2 : (subFrag P L g i).D} {e : Event}
    {d' : (wg1Code P L g).D}
    (h : (wg1Code P L g).next (.inr ⟨Sum.inl i, d2⟩) e = some (some d')) :
    ∃ d3, (subFrag P L g i).next d2 e = some (some d3) ∧
      (subBack P L g i d3 = none → d' = .inr ⟨Sum.inl i, d3⟩) := by
  change (((subFrag P L g i).next d2 e).map (Option.map _)) = _ at h
  rcases hq : (subFrag P L g i).next d2 e with _ | _ | d3
  · rw [hq] at h; cases h
  · rw [hq] at h; cases h
  · rw [hq] at h
    simp only [Option.map_some, Option.some.injEq] at h
    refine ⟨d3, rfl, fun hb => ?_⟩
    rw [← h]
    simp [V5.SiteMachine.backEnter, wg1Return, hb]

/-- **The step before a state of the head, the idle code, the MMA or the TMA warp is strict.** -/
theorem thread_prev (hp : Pre P L m) {dj σ : (thread P L g).D} {e : Event}
    (hn : (thread P L g).next dj e = some (some σ))
    (hσ : InRole P L g .wg1 σ ∨ InRole P L g .mma σ ∨ InRole P L g .tma σ)
    (htma : (∃ d, σ.1 = .inr ⟨Sum.inl Entry.wg1, .inr ⟨Sum.inl SubEntry.tma, d⟩⟩) →
      ∀ d n, dj = (.inr ⟨Sum.inl Entry.wg1, .inr ⟨Sum.inl SubEntry.tma, d⟩⟩, n) →
        (threadSite P L g).StepFor dj e) :
    (threadSite P L g).StepFor dj e := by
  intro t u ins hat hinv hc hf
  obtain ⟨x, n⟩ := dj
  have hsh := strict_shapes hσ
  rcases x with d | ⟨i, y⟩
  · exact thread_start_stepFor hp ins hat hinv hc hf
  · obtain ⟨d', hd', hs1⟩ := role_next_role (R := threadParts P L g) hn
    rw [threadPart_next] at hd'
    rcases i with i | r
    · cases i
      · exfalso
        rcases hsh with ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩ <;> rw [h] at hs1 <;> cases hs1
      · have hshape : (∃ s, d' = Sum.inl s) ∨ (∃ s, d' = .inr ⟨Sum.inl SubEntry.idle, s⟩) ∨
            (∃ d, d' = .inr ⟨Sum.inl SubEntry.mma, d⟩) ∨
            (∃ d, d' = .inr ⟨Sum.inl SubEntry.tma, d⟩) := by
          rcases hsh with ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩ <;> rw [h] at hs1 <;>
            obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hs1)).2 <;> simp
        rcases y with h | ⟨j, d2⟩
        · refine thread_wg1_stepFor (wg1_inl_stepFor fun hx => ?_) ins hat hinv hc hf
          cases h
          · exact fun ins ha hi hc hf =>
              (Wg1.headReleaseStep .smr rfl (by decide)).step ins ha hi hc hf
          · exact Wg1.stepFor_hsh hp e (hsh_not7 hd' hshape)
          all_goals simp [Wg1.exitOf] at hx
        · rcases j with j | r
          · cases j
            · exact thread_wg1_stepFor
                (wg1_inr_stepFor (P := P) (L := L) (g := g) (i := .mma) (d := d2) (e := e) fun _ =>
                  fun ins ha hi hc hf => (Mma.stepAt hp d2).step ins ha hi hc hf) ins hat hinv hc hf
            · obtain ⟨d3, hd3, hb3⟩ := wg1_next_inr hd'
              by_cases hT : ∃ d, σ.1 = .inr ⟨Sum.inl Entry.wg1, .inr ⟨Sum.inl SubEntry.tma, d⟩⟩
              · exact htma hT d2 n rfl ins hat hinv hc hf
              · by_cases hb : subBack P L g .tma d3 = none
                · exfalso
                  exact hT ⟨d3, by rw [hs1, hb3 hb]⟩
                · have hl : d3.site = .leave (idleFirst P L g) := by
                    by_contra hne
                    exact hb (by
                      simp only [subBack]
                      cases hs : d3.site <;> simp [hs] at hne ⊢
                      exact hne)
                  have hel := tma_leave_elect (P := P) (L := L) (g := g) hd3 hl
                  exact thread_wg1_stepFor
                    (wg1_inr_stepFor (P := P) (L := L) (g := g) (i := .tma) (d := d2) (e := e)
                      fun _ => fun ins ha hi hc hf =>
                        (Tma.stepAt_elect hp d2 hel).step ins ha hi hc hf)
                    ins hat hinv hc hf
            · exfalso
              obtain ⟨d3, hd3, hb3⟩ := wg1_next_inr hd'
              rw [hb3 rfl] at hshape
              rcases hshape with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h
            · exact thread_wg1_stepFor
                (wg1_inr_stepFor (P := P) (L := L) (g := g) (i := .idle) (d := d2) (e := e)
                  fun _ => fun ins ha hi hc hf =>
                    (Wg1.stepAt_idle hp d2).step ins ha hi hc hf)
                ins hat hinv hc hf
          · exfalso
            cases hd'
      · exfalso
        rcases hsh with ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩ <;> rw [h] at hs1 <;> cases hs1
    · exfalso
      cases hd'

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}

/-- **An event at a state of the head, the idle code, the MMA or the TMA warp fires from a
strictly good concrete state.** -/
theorem strict_event (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {e : Event} {σ : (thread P L g).D} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some σ))
    (hR : InRole P L g .wg1 σ ∨ InRole P L g .mma σ ∨ InRole P L g .tma σ)
    (htma : ∀ j dj ej, j + 1 = k → (X.tr g)[j]? = some ej →
      threadStateAt P L X g j = some (some dj) →
      (thread P L g).next dj ej = some (some σ) →
      (∃ d, σ.1 = .inr ⟨Sum.inl Entry.wg1, .inr ⟨Sum.inl SubEntry.tma, d⟩⟩) →
      ∀ d n, dj = (.inr ⟨Sum.inl Entry.wg1, .inr ⟨Sum.inl SubEntry.tma, d⟩⟩, n) →
        (threadSite P L g).StepFor dj ej) :
    ∃ t o ins, (thread P L g).Good (some σ) t ∧
      kernel.code[(thread P L g).pc σ]? = some ins ∧
      Fires ((thread P L g).pc σ) (eventTmpl Assumptions.all L g t ins.op) e o :=
  thread_strict_site hp hX he hσ fun j dj ej hj hej hs hn =>
    thread_prev hp hn hR (htma j dj ej hj hej hs hn)

/-- **The same for a state of the head, the idle code or the MMA warp**: the step before it is
strict. -/
theorem strict_event_nontma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {e : Event} {σ : (thread P L g).D} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some σ))
    (hR : InRole P L g .wg1 σ ∨ InRole P L g .mma σ) :
    ∃ t o ins, (thread P L g).Good (some σ) t ∧
      kernel.code[(thread P L g).pc σ]? = some ins ∧
      Fires ((thread P L g).pc σ) (eventTmpl Assumptions.all L g t ins.op) e o := by
  refine strict_event hp hX he hσ (by tauto) fun j dj ej _ _ _ _ hT => ?_
  obtain ⟨d, hd⟩ := hT
  exfalso
  rcases hR with h | h <;> cases h <;> cases hd

/-- A dead step of the thread machine at a sub-role's state is the sub-role's. -/
theorem thread_next_none_sub {i : SubEntry} {d : (subFrag P L g i).D} {n : Cls → Nat}
    {e : Event}
    (h : (thread P L g).next (.inr ⟨Sum.inl Entry.wg1, .inr ⟨Sum.inl i, d⟩⟩, n) e = none) :
    (subFrag P L g i).next d e = none := by
  have h1 := thread_counted_next_dead.mp h
  have h2 : (wg1Code P L g).next (.inr ⟨Sum.inl i, d⟩) e = none := by
    rw [V5.SiteMachine.branch_next_inr, threadPart_next] at h1
    exact Option.map_eq_none_iff.mp h1
  change (((subFrag P L g i).next d e).map (Option.map _)) = none at h2
  simpa using h2

/-- A dead step of the thread machine at a head state is the head's. -/
theorem thread_next_none_head {s : Wg1.Site} {n : Cls → Nat} {e : Event}
    (h : (thread P L g).next (.inr ⟨Sum.inl Entry.wg1, .inl s⟩, n) e = none) :
    Wg1.succ s e = none := by
  have h1 := thread_counted_next_dead.mp h
  have h2 : (wg1Code P L g).next (.inl s) e = none := by
    rw [V5.SiteMachine.branch_next_inr, threadPart_next] at h1
    exact Option.map_eq_none_iff.mp h1
  change ((Wg1.succ s e).map (Option.map _)) = none at h2
  simpa using h2

/-- The thread machine's death at event `k`, as the dead step of its state. -/
theorem next_none_of_stops {k : Nat} {e : Event} {σ : (thread P L g).D}
    (he : X.get (g, k) = some e) (hσ : threadStateAt P L X g k = some (some σ))
    (hs : StopsAt P L X g k) : (thread P L g).next σ e = none := by
  have h1 := stopsAt_iff.mp hs
  rw [threadState_succ (P := P) (L := L) (show (X.tr g)[k]? = some e from he), hσ] at h1
  exact h1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A startup initialization follows a won election

`startup_init_won`: an mbarrier initialization of a launched lane at a startup pc (below 103) has
no barrier-0 event before it, and an earlier event of the lane is the election at pc 31 that the
lane won (it returned the lane's own index). This is the history half of the row
`InitRows.won` (`Protocol/Mbar/InitFirst.lean`).

Proof: the initialization is fired from a startup state at an initialization site
(`startup_state`); going back along the thread machine (`threadState_succ`), the state before
an initialization site is a startup state at an initialization site or at the second election,
which went there only for the lane's own index (`succ_init`); a fragment never returns to the
startup and a stub state has no invariant. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- A startup step into an initialization site comes from an initialization site or from the
second election, won by the lane. -/
private theorem succ_init {d d' : Startup.D} (hs : Startup.succ L g d e = some (some d'))
    {i : Fin 23} (hi : d'.site = .init i) :
    (∃ i', d.site = .init i') ∨
      (d.site = .elect 1 ∧ ∃ mk inst, e.kind = .elect mk inst (PTX.laneOf L g)) := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | init i' => exact .inl ⟨i', rfl⟩
  | elect j =>
    simp only [Startup.succ] at hs
    split at hs
    · next mk inst ld hk =>
      fin_cases j
      · obtain rfl := Option.some.inj (Option.some.inj hs)
        simp at hi
      · simp only at hs
        split_ifs at hs with hl
        · exact .inr ⟨rfl, mk, inst, by rw [hk, hl]⟩
        · obtain rfl := Option.some.inj (Option.some.inj hs)
          simp at hi
    · cases hs
  | sh j =>
    exfalso
    simp only [Startup.succ] at hs
    split at hs
    · obtain ⟨x, rfl⟩ := word32_some hs
      fin_cases j
      · simp at hi
      · simp only at hi
        split_ifs at hi
    · cases hs
  | ld =>
    exfalso
    simp only [Startup.succ] at hs
    split at hs
    · split at hs
      · unfold Startup.afterLd at hs
        split at hs
        · split_ifs at hs <;> (obtain rfl := Option.some.inj (Option.some.inj hs); simp at hi)
        · cases hs
      · cases hs
    · cases hs
  | alloc =>
    exfalso
    simp only [Startup.succ] at hs
    split_ifs at hs <;> (obtain rfl := Option.some.inj (Option.some.inj hs); simp at hi)
  | bar =>
    exfalso
    simp only [Startup.succ, Startup.enterOf] at hs
    split_ifs at hs <;> (obtain rfl := Option.some.inj (Option.some.inj hs); simp at hi)
  | enter q => simp [Startup.succ] at hs
  | trap => simp [Startup.succ] at hs
  | fence =>
    obtain rfl := Option.some.inj (Option.some.inj hs)
    simp at hi
  | allocSt =>
    obtain rfl := Option.some.inj (Option.some.inj hs)
    simp at hi
  | relinq =>
    obtain rfl := Option.some.inj (Option.some.inj hs)
    simp at hi

/-- **The history of a startup state of a class `Q`**: when every successor into `Q` is a step
from `Q` or the second election's step (whose result satisfies `W`), a state of `Q` follows an
election at pc 31 with a result of `W`. -/
private theorem startup_hist (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) (Q : Startup.D → Prop) (W : Nat → Prop)
    (hQ : ∀ d d' e, Startup.succ L g d e = some (some d') → Q d' →
      Q d ∨ (d.site = .elect 1 ∧ ∃ mk inst ld, e.kind = .elect mk inst ld ∧ W ld))
    (h0 : ¬ Q ⟨.sh 0, 0, 0⟩) :
    ∀ k (d : Startup.D) (n : Cls → Nat),
      threadStateAt P L X g k = some (some (.inl d, n)) → Q d →
      ∃ j < k, ∃ mk inst ld, X.get (g, j) = some ⟨31, .elect mk inst ld⟩ ∧ W ld := by
  intro k
  induction k with
  | zero =>
    intro d n hσ hi
    rw [threadState_zero, thread_init] at hσ
    simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq] at hσ
    obtain ⟨rfl, -⟩ := hσ
    exact (h0 hi).elim
  | succ k ih =>
    intro d n hσ hi
    rcases hk : (X.tr g)[k]? with _ | e
    · have hlen : (X.tr g).length ≤ k := List.getElem?_eq_none_iff.mp hk
      have h' : threadStateAt P L X g (k + 1) = threadStateAt P L X g k := by
        unfold threadStateAt V5.Frame.stateAt
        rw [List.take_of_length_le hlen, List.take_of_length_le (by omega)]
      obtain ⟨j, hj, hw⟩ := ih d n (h' ▸ hσ) hi
      exact ⟨j, by omega, hw⟩
    · rw [threadState_succ (P := P) (L := L) hk] at hσ
      obtain ⟨τ, hτ, hn⟩ := Option.bind_eq_some_iff.mp hσ
      rcases τ with _ | ⟨s, n'⟩
      · cases hn
      have hn' : (thread P L g).next (s, n') e = some (some (.inl d, n)) := hn
      rcases s with d' | ⟨i | r, d'⟩
      · rw [next_startup] at hn'
        rcases h : Startup.succ L g d' e with _ | _ | d''
        · rw [h] at hn'; cases hn'
        · rw [h] at hn'; cases hn'
        rw [h] at hn'
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn'
        obtain ⟨h1, -⟩ := hn'
        have hd : d'' = d := by
          unfold enterTable V5.SiteMachine.enter at h1
          split at h1
          · cases h1
          · exact Sum.inl.inj h1
        subst hd
        rcases hQ d' d'' e h hi with hi' | ⟨hs1, mk, inst, ld, hel, hW⟩
        · obtain ⟨j, hj, hw⟩ := ih d' n' hτ hi'
          exact ⟨j, by omega, hw⟩
        · have he : X.get (g, k) = some e := hk
          obtain ⟨σ, hσ', -, -, hev⟩ :=
            ev_state hp hX hFw he (fun f h => by rw [hel] at h; cases h)
          rw [hτ] at hσ'
          obtain rfl := Option.some.inj (Option.some.inj hσ')
          obtain ⟨site, x1, x2⟩ := d'
          simp only at hs1
          subst hs1
          obtain ⟨-, -, hpc, -⟩ := (hev : Startup.Ev L g ⟨.elect 1, x1, x2⟩ e)
          obtain ⟨pc, kd⟩ := e
          simp only at hpc hel
          subst hpc hel
          exact ⟨k, by omega, mk, inst, ld, he, hW⟩
      · rw [next_frag] at hn'
        rcases h : (frag P L g i).next d' e with _ | _ | d'' <;> rw [h] at hn' <;> simp at hn'
      · exact ((follow_iff.mp hFw g hg k).2 _ hτ).elim

/-- The history of a startup state at an initialization site: an earlier event is the election
at pc 31 that the lane won. -/
private theorem hist (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) :
    ∀ k (d : Startup.D) (n : Cls → Nat),
      threadStateAt P L X g k = some (some (.inl d, n)) → (∃ i, d.site = .init i) →
      ∃ j < k, ∃ mk inst, X.get (g, j) = some ⟨31, .elect mk inst (PTX.laneOf L g)⟩ := by
  intro k d n hσ hi
  obtain ⟨j, hj, mk, inst, ld, hget, hld⟩ := startup_hist hp hX hFw hg
    (fun d => ∃ i, d.site = .init i) (fun ld => ld = PTX.laneOf L g)
    (fun d d' e hs ⟨i, hi⟩ => by
      rcases succ_init hs hi with h | ⟨h, mk, inst, hk⟩
      · exact .inl h
      · exact .inr ⟨h, mk, inst, _, hk, rfl⟩)
    (by rintro ⟨i, hi⟩; cases hi) k d n hσ hi
  subst hld
  exact ⟨j, hj, mk, inst, hget⟩

/-- The startup states after the second election: the sites of the election's two outcomes, and
the barrier of a lane on the path of the elections (`x2 = 0`). -/
private def PostElect (d : Startup.D) : Prop :=
  (∃ i, d.site = .init i) ∨ d.site = .fence ∨ d.site = .alloc ∨ d.site = .allocSt ∨
    d.site = .ld ∨ d.site = .relinq ∨ (d.site = .bar ∧ d.x2 = 0)

/-- A step into `PostElect` is a step from it or the second election. -/
private theorem postElect_pred {d d' : Startup.D} {e : Event}
    (hs : Startup.succ L g d e = some (some d')) (hi : PostElect d') :
    PostElect d ∨ (d.site = .elect 1 ∧ ∃ mk inst ld, e.kind = .elect mk inst ld ∧ True) := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | init i => exact .inl (.inl ⟨i, rfl⟩)
  | fence => exact .inl (.inr (.inl rfl))
  | alloc => exact .inl (.inr (.inr (.inl rfl)))
  | allocSt => exact .inl (.inr (.inr (.inr (.inl rfl))))
  | ld => exact .inl (.inr (.inr (.inr (.inr (.inl rfl)))))
  | relinq => exact .inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  | trap => simp [Startup.succ] at hs
  | enter q => simp [Startup.succ] at hs
  | bar =>
    exfalso
    simp only [Startup.succ, Startup.enterOf] at hs
    split_ifs at hs <;> (obtain rfl := Option.some.inj (Option.some.inj hs); simp [PostElect] at hi)
  | elect j =>
    simp only [Startup.succ] at hs
    split at hs
    · next mk inst ld hk =>
      fin_cases j
      · obtain rfl := Option.some.inj (Option.some.inj hs)
        simp [PostElect] at hi
      · exact .inr ⟨rfl, mk, inst, ld, hk, trivial⟩
    · cases hs
  | sh j =>
    exfalso
    simp only [Startup.succ] at hs
    split at hs
    · obtain ⟨x, rfl⟩ := word32_some hs
      fin_cases j
      · simp [PostElect] at hi
      · simp only at hi
        split_ifs at hi with hne
        · have hx : x = 0 := by simpa [PostElect] using hi
          subst hx
          revert hne
          decide
        · simp [PostElect] at hi
    · cases hs

/-- **The barrier of a warp-0 lane follows an election at pc 31**: the startup's first barrier-0
event of a lane of warp 0 comes after the second election. -/
theorem startup_bar_elect (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) (he : X.get (g, k) = some e) {cnt : Option Nat}
    {mode : BarMode} (hk : e.kind = .bar 0 cnt mode)
    (h0 : ((X.tr g).take k).countP isBar0 = 0) (hw : warpOf L g = 0) :
    ∃ j < k, ∃ mk inst ld, X.get (g, j) = some ⟨31, .elect mk inst ld⟩ := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  have h0' : ((X.tr g).take k).countP (cls .bar0) = 0 := h0
  obtain ⟨⟨s, n⟩, hσ, hJ, hi, hev⟩ := ev_state hp hX hFw he hub
  have hb := state_count hσ .bar0
  simp only at hb
  rcases s with d | ⟨i | r, d'⟩
  · obtain ⟨-, hW, -⟩ := hJ
    have hs := state_count hσ .shfl
    simp only at hs
    obtain ⟨site, x1, x2⟩ := d
    have hev' : Startup.Ev L g ⟨site, x1, x2⟩ e := hev
    have hx : Startup.exitOf ⟨site, x1, x2⟩ = none := by
      simpa [selectRole, startupEnter] using hi.2
    cases site with
    | bar =>
      simp only [Startup.RefW] at hW
      obtain ⟨-, -, hx2'⟩ := hW
      have hx2 : x2 = 0 := by rw [hx2']; simp [warpW, hw]
      obtain ⟨j, hj, mk, inst, ld, hget, -⟩ := startup_hist hp hX hFw hg PostElect (fun _ => True)
        (fun d d' e hs hi => by
          rcases postElect_pred hs hi with h | ⟨h1, mk, inst, ld, h2, h3⟩
          · exact .inl h
          · exact .inr ⟨h1, mk, inst, ld, h2, h3⟩)
        (by simp [PostElect]) k ⟨.bar, x1, x2⟩ n hσ
        (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hx2⟩))))))
      exact ⟨j, hj, mk, inst, ld, hget⟩
    | sh j => fin_cases j <;> simp [Startup.Ev, hk] at hev'
    | enter q => simp [Startup.exitOf] at hx
    | _ => simp [Startup.Ev, hk] at hev'
  · exfalso
    have hJ' : 1 ≤ n .bar0 := by cases i <;> exact hJ.1
    omega
  · exact hJ.elim

/-- **An initialization at a startup pc follows a won election at pc 31**, with no barrier-0
event before it. -/
theorem startup_init_won (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) (he : X.get (g, k) = some e) {l : Loc} {c : Nat}
    (hk : e.kind = .mbInit l c) (hpc : e.pc < 103) :
    ((X.tr g).take k).countP isBar0 = 0 ∧
      ∃ j < k, ∃ mk inst, X.get (g, j) = some ⟨31, .elect mk inst (PTX.laneOf L g)⟩ := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨-, -, -, -, -, h0, -⟩ := startup_at hp hX hFw he hub hpc
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, -, hE, hx, -⟩ := startup_state hJ hi hev hpc' hpc
  refine ⟨h0, hist hp hX hFw hg k d n hσ ?_⟩
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | init i => exact ⟨i, rfl⟩
  | sh j => fin_cases j <;> simp [Startup.Ev, hk] at hE
  | enter q => simp [Startup.exitOf] at hx
  | _ => simp [Startup.Ev, hk] at hE

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The exports of every role, by role: the progress rows

The one place where a trace-level statement is assembled from the roles' states by a case split
on the thread machine's state. Each role has two progress rows (`lane-rules`, rule 2), the only
way the progress classes see a waiting lane:

* **next-event row** `<role>_next`: under `Follow`, a next event of a lane of the role (no
  undefined behaviour) is classified by its pc. The role is identified by the next event's pc
  region (the regions are disjoint, `Common/Sites.lean`); a prefix-count hypothesis is added only
  where the pc does not determine the class. The event is classified: a wait on a named object
  and parity, an issue that continues, or `exit`. It is stated for every next event; the
  existence of one comes from the released lane at the use site (`Descent.next_classUQ`,
  `VProgress.wait_site_stepsUN`);
* **wait-step row** `<role>_wait`: a pending released lane whose next event is a failed poll of
  `⟨pc, .wait l q false true sc⟩` steps given the channel's blocker (`VProgress.WaitBlk`).
  The step uses `VProgress.wait_site_stepsUN` and the state taken privately
  (`next_state`, `Common/View.lean`).

**Recipe for a role lane's two rows** (`mma_next`, `mma_wait` are the model):
1. in the role, prove `ev_class` (its next events classified by pc, from `Ref` and `Ev`),
   `wait_op` (each poll site's instruction is a wait), `evK_wait_site` and `evK_wait_det` (the
   shape table fixes a poll's object and parity), as `Mma/{Class,Poll}.lean`;
2. add the role's time and measure slots (`Common/{Time,Measure}.lean`, from `<Role>/{Time,
   Measure}.lean`) so that `time_ge` holds for its states;
3. `<role>_next`: `next_<role>`-style state (`next_state` + `<role>_state`), then `ev_class`;
4. `<role>_wait`: `role_wait` with `<role>_state` and the two poll facts (five lines, as
   `mma_wait`);
5. add both rows to `Common/Export/Next.lean`'s per-role bundle.

The startup and warpgroup 1's head and idle code poll no mbarrier, so their wait-step rows hold
because no such next event exists. A role lane adds its two rows here the same way (the
coordinator lands them); `Protocol/` and `Top/` import this file and the roles' export files,
never a role's internals. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {e : Event}

/-! ### The startup (pcs below 103) -/

/-- **Startup, next-event row**: a next event below pc 103 is at a pc up to `97`, polls no
mbarrier and is no `exit`; at pc 97 it is `bar.sync 0`. -/
theorem startup_next (hp : Pre P L m) (hFw : Follow P L X)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc0 : e.pc < 103) :
    e.pc ≤ 97 ∧ (∀ l q ok b sc, e.kind ≠ .wait l q ok b sc) ∧ e.kind ≠ .exit ∧
      (e.pc = 97 → e.kind = .bar 0 none .sync) := by
  obtain ⟨σ, -, hJ, hi, hev, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨d, n, rfl, -, -, hev, hx, hpc'⟩ := startup_state hJ hi hev hpc hpc0
  obtain ⟨hw, hex, hbar⟩ := Startup.ev_quiet hev hx
  have hne : ∀ r, d.site ≠ .enter r := fun r hr => by simp [Startup.exitOf, hr] at hx
  have hle := Startup.Site.pc_le d.site hne
  exact ⟨by omega, hw, hex, fun h97 => hbar (Startup.Site.eq_bar hne (by omega))⟩

/-- **Startup, wait-step row**: vacuous, the startup polls no mbarrier. -/
theorem startup_wait (hp : Pre P L m) (hFw : Follow P L X) (_hpd : V5.Frame.Pending L X g)
    (_hrel : Step.Released L X g) {pc : Nat} {l : Loc} {q : Nat} {sc : MbarScope}
    (hpc0 : pc < 103)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (_hblk : VProgress.WaitBlk (timed P L) X g l q) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨-, hw, -⟩ := startup_next hp hFw hn (fun f h => by cases h) hpc0
  exact absurd rfl (hw l q false true sc)

/-! ### Warpgroup 1's head (pcs 1842, 1843) and idle code (pcs 2596, 2601, 2604) -/

/-! ### The MMA warp (pcs 1853–2160) -/

/-- **MMA warp, next-event row**: a next event at a pc of the MMA code is a poll of `bar_q_tma`
(pc 1931) or `bar_q_utccp` (pc 1983) with parity 0, of a stage of `dequantReady` (pc 2012) or
`soReady` (pc 2107) of the lane's CTA, or neither a poll nor an exit. -/
theorem mma_next (hp : Pre P L m) (hFw : Follow P L X)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc0 : 1853 ≤ e.pc ∧ e.pc ≤ 2160) :
    (e.pc = 1931 ∧ ∃ ok, e.kind = .wait (MbarRow.loc L g .qTma) 0 ok true .cta) ∨
      (e.pc = 1983 ∧ ∃ ok, e.kind = .wait (MbarRow.loc L g .qUtccp) 0 ok true .cta) ∨
      (e.pc = 2012 ∧ ∃ b q ok,
        e.kind = .wait (MbarRow.loc L g (.dequantReady b)) q ok true .cta) ∨
      (e.pc = 2107 ∧ ∃ b q ok, e.kind = .wait (MbarRow.loc L g (.soReady b)) q ok true .cta) ∨
      ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit) := by
  obtain ⟨d, hR, hev, hl, hu⟩ := next_mma hp hFw hn hub ⟨by omega, by omega⟩
  exact Mma.ev_class hp hR hu hl hev hub hpc0.2

/-- **The wait-step row of any role**: a pending released lane whose next event is a failed
poll steps, given the poll's blocker and the role's two facts at the state behind the poll (taken
privately here): the instruction at its pc is a wait, and its shape table determines the polled
object and parity. The time bound is the glued table's (`time_ge`). -/
private theorem role_wait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc : Nat} {l : Loc} {q : Nat} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (hblk : VProgress.WaitBlk (timed P L) X g l q)
    (hrole : ∀ σ, (table P L).J g σ → (thread P L g).inv σ →
      (table P L).Ev g σ ⟨pc, .wait l q false true sc⟩ → pc = (thread P L g).pc σ →
      σ ≠ (thread P L g).init ∧
      (∀ ins, kernel.code[(thread P L g).pc σ]? = some ins → VProgress.waitOp ins.op = true) ∧
        ∀ l' q' ok sc', (table P L).Ev g σ ⟨(thread P L g).pc σ, .wait l' q' ok true sc'⟩ →
          l' = l ∧ q' = q) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := next_state hp hFw hn (fun f h => by cases h)
  obtain ⟨hin, hop, hdet⟩ := hrole σ hJ hi hev hpc
  have hne : X.tr g ≠ [] := by
    intro h0
    rw [h0, List.length_nil, threadState_zero] at hσ
    exact hin (Option.some.inj (Option.some.inj hσ)).symm
  rw [timed_eq] at hblk ⊢
  refine VProgress.wait_site_stepsUN (M := ⟨threadSite P L, time P L⟩) wfQuiet_all hmax hnu
    (fun _ _ => threadSite_sound hp) hpd hσ hne hrel
    (fun ins hins => by
      rw [threadSite_pc σ] at hins
      exact hop ins hins)
    (P := (table P L).Ev g _) (fun hat hi' hc hf _ => by
      rw [threadSite_pc σ] at hc hf
      exact (shapeOk hp (fun _ => True)).shape g trivial _ _ _ _ _ hJ
        ((threadSite_atD σ _).mp hat) ((threadSite_inv σ).mp hi') hc hf)
    (fun l' q' ok sc' hP => ?_) (fun l' q' sc' hP _ => ?_) (time_ge P L g σ)
  · rw [threadSite_pc (P := P) (L := L) (g := g) σ] at hP
    obtain ⟨hl', -⟩ := hdet l' q' ok sc' hP
    obtain ⟨before, hb, -⟩ := hblk
    exact ⟨before, hl' ▸ hb⟩
  · rw [threadSite_pc (P := P) (L := L) (g := g) σ] at hP
    obtain ⟨hl', hq'⟩ := hdet l' q' false sc' hP
    subst hl' hq'
    exact hblk

/-- **MMA warp, wait-step row**: a pending released lane whose next event is a failed poll at a
pc of the MMA code steps, given the poll's blocker. -/
theorem mma_wait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc : Nat} {l : Loc} {q : Nat} {sc : MbarScope}
    (hpc0 : 1853 ≤ pc ∧ pc ≤ 2160)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (hblk : VProgress.WaitBlk (timed P L) X g l q) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  role_wait hp hFw hmax hnu hpd hrel hn hblk fun σ hJ hi hev hpc => by
    obtain ⟨d, n, rfl, -, hE, hl, -⟩ := mma_state hJ hi hev hpc ⟨by simp only; omega,
      by simp only; omega⟩
    exact ⟨(fun h => by cases h), Mma.wait_op (Mma.evK_wait_site hl hE.2 rfl),
      fun l' q' ok sc' hP => Mma.evK_wait_det hl hE.2 hP.2 rfl rfl⟩

/-! ### The TMA warp (pcs 2162–2331, `MbarRow.TmaAt`) -/

/-- **TMA warp, next-event row**: a next event at a pc of the TMA code is a poll of `bar_q_utccp`
(pc 2205) or `bar_last_store_done` (pc 2209) with parity 0, of a slot of `coordReady` (pc 2234)
or `rawFree` (pc 2245) of the lane's CTA, or neither a poll nor an exit. -/
theorem tma_next (hp : Pre P L m) (hFw : Follow P L X)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc0 : 2162 ≤ e.pc ∧ e.pc < 2332) :
    (e.pc = 2205 ∧ ∃ ok, e.kind = .wait (MbarRow.loc L g .qUtccp) 0 ok true .cta) ∨
      (e.pc = 2209 ∧ ∃ ok, e.kind = .wait (MbarRow.loc L g .lastStoreDone) 0 ok true .cta) ∨
      (e.pc = 2234 ∧ ∃ b q ok,
        e.kind = .wait (MbarRow.loc L g (.coordReady b)) q ok true .cta) ∨
      (e.pc = 2245 ∧ ∃ b q ok, e.kind = .wait (MbarRow.loc L g (.rawFree b)) q ok true .cta) ∨
      ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨d, n, rfl, hR, -, hE, hl, -⟩ := tma_state hJ hi hev hpc hpc0
  have hu : n (.tma .ub) = 0 := by
    obtain ⟨Y, hY, hpre, he⟩ := hn
    have h0 := lane5_take_noUb hY he
    rw [hpre] at h0
    exact (state_count hσ (.tma .ub)).trans (by rw [List.take_length]; exact h0)
  exact Tma.ev_class hp (hR (next_ub hn hσ)) hu hl hE hub hpc0.2

/-- **TMA warp, wait-step row**: a pending released lane whose next event is a failed poll at a
pc of the TMA code steps, given the poll's blocker. -/
theorem tma_wait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc : Nat} {l : Loc} {q : Nat} {sc : MbarScope}
    (hpc0 : 2162 ≤ pc ∧ pc < 2332)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (hblk : VProgress.WaitBlk (timed P L) X g l q) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  role_wait hp hFw hmax hnu hpd hrel hn hblk fun σ hJ hi hev hpc => by
    obtain ⟨d, n, rfl, -, -, hE, hl, -⟩ := tma_state hJ hi hev hpc ⟨by simp only; omega,
      by simp only; omega⟩
    exact ⟨(fun h => by cases h), Tma.wait_op (Tma.evK_wait_site hl hE.2 rfl),
      fun l' q' ok sc' hP => Tma.evK_wait_det hl hE.2 hP.2 rfl rfl⟩

/-! ### The index warp (pcs 2332–2586, `MbarRow.IndexAt`) -/

/-- **Index warp, next-event row**: a next event at a pc of the index code is a poll of a slot of
`valid_coord_free` of the lane's CTA (pc 2446 in the main loop, 2534 in the extra loop), named
barrier 12 (pc 2585), or neither a poll nor an exit. -/
theorem index_next (hp : Pre P L m) (hFw : Follow P L X)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc0 : 2332 ≤ e.pc ∧ e.pc < 2587) :
    (e.pc = 2446 ∧ ∃ b q ok,
        e.kind = .wait (MbarRow.loc L g (.coordFree b)) q ok true .cta) ∨
      (e.pc = 2534 ∧ ∃ b q ok,
        e.kind = .wait (MbarRow.loc L g (.coordFree b)) q ok true .cta) ∨
      (e.pc = 2585 ∧ e.kind = .bar 12 none .sync) ∨
      ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit) := by
  obtain ⟨σ, -, hJ, hi, hev, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := index_state hJ hi hev hpc hpc0
  exact Index.ev_class hp hE hub hpc0.2

/-- **Index warp, wait-step row**: a pending released lane whose next event is a failed poll at a
pc of the index code steps, given the poll's blocker. -/
theorem index_wait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc : Nat} {l : Loc} {q : Nat} {sc : MbarScope}
    (hpc0 : 2332 ≤ pc ∧ pc < 2587)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (hblk : VProgress.WaitBlk (timed P L) X g l q) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  role_wait hp hFw hmax hnu hpd hrel hn hblk fun σ hJ hi hev hpc => by
    obtain ⟨d, n, rfl, -, hE, -⟩ := index_state hJ hi hev hpc ⟨by simp only; omega,
      by simp only; omega⟩
    exact ⟨(fun h => by cases h), Index.wait_op (Index.evK_wait_site hE.2 rfl),
      fun l' q' ok sc' hP => Index.evK_wait_det hE.2 hP.2 rfl rfl⟩

/-! ### Warpgroup 2 (pcs 2606–3610) -/

/-- **Warpgroup 2, next-event row**: a next event at a pc of warpgroup 2's code is a poll of
`bar_q_utccp` with parity 0 (pc 2644), of a slot's `rawReady` (pc 2677) or `svDone` (pc 2684) of
the lane's CTA, named barrier 12 (pc 3610), or neither a poll nor an exit. -/
theorem dequant_next (hp : Pre P L m) (hFw : Follow P L X)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc0 : 2606 ≤ e.pc ∧ e.pc ≤ 3610) :
    (e.pc = 2644 ∧ ∃ ok, e.kind = .wait (MbarRow.loc L g .qUtccp) 0 ok true .cta) ∨
      (e.pc = 2677 ∧ ∃ b q ok,
        e.kind = .wait (MbarRow.loc L g (.rawReady b)) q ok true .cta) ∨
      (e.pc = 2684 ∧ ∃ b q ok, e.kind = .wait (MbarRow.loc L g (.svDone b)) q ok true .cta) ∨
      (e.pc = 3610 ∧ e.kind = .bar 12 none .sync) ∨
      ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit) := by
  obtain ⟨σ, -, hJ, hi, hev, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := dequant_state hp hJ hi hev hpc ⟨hpc0.1, by omega⟩
  exact Dequant.ev_class hp hE hub hpc0.2

/-- **Warpgroup 2, wait-step row**: a pending released lane whose next event is a failed poll at a
pc of warpgroup 2's code steps, given the poll's blocker. -/
theorem dequant_wait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc : Nat} {l : Loc} {q : Nat} {sc : MbarScope}
    (hpc0 : 2606 ≤ pc ∧ pc ≤ 3610)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (hblk : VProgress.WaitBlk (timed P L) X g l q) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  role_wait hp hFw hmax hnu hpd hrel hn hblk fun σ hJ hi hev hpc => by
    obtain ⟨d, n, rfl, -, hE, -⟩ := dequant_state hp hJ hi hev hpc ⟨by simp only; omega,
      by simp only; omega⟩
    exact ⟨(fun h => by cases h), Dequant.wait_op (Dequant.evK_wait_site hE.2 rfl),
      fun l' q' ok sc' hP => Dequant.evK_wait_det hE.2 hP.2 rfl rfl⟩

/-- **The TMA warp's wait-step row in the bundle's form** (`WaitRows.tma`). -/
theorem tma_waitRow (hp : Pre P L m) (hFw : Follow P L X) :
    NextRow.Wait P L m X (MbarRow.TmaAt L) := fun hs hmax _ _ _ _ _ hpd hrel hat hn hblk => by
  obtain ⟨-, hlo, hhi⟩ := hat
  exact tma_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel ⟨hlo, hhi⟩ hn hblk

/-- **The index warp's wait-step row in the bundle's form** (`WaitRows.index`). -/
theorem index_waitRow (hp : Pre P L m) (hFw : Follow P L X) :
    NextRow.Wait P L m X (MbarRow.IndexAt L) := fun hs hmax _ _ _ _ _ hpd hrel hat hn hblk => by
  obtain ⟨-, hlo, hhi⟩ := hat
  exact index_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel ⟨hlo, hhi⟩ hn hblk

/-- **Warpgroup 2's wait-step row in the bundle's form** (`WaitRows.dequant`). -/
theorem dequant_waitRow (hp : Pre P L m) (hFw : Follow P L X) :
    NextRow.Wait P L m X (MbarRow.DequantAt L) := fun hs hmax _ _ _ _ _ hpd hrel hat hn hblk => by
  obtain ⟨-, -, hlo, hhi⟩ := hat
  exact dequant_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel ⟨hlo, by omega⟩ hn
    hblk


/-! ### Warpgroup 0 (pcs 103–1841) -/

/-- **Warpgroup 0, next-event row**: a next event at a pc of warpgroup 0's code is a poll of the
valid-mask slot `coordReady (slot4 (polls4 … coordReady es))` (pc 264) or of the score slot
`qkDone (slot2 (polls2 … qkDone es))` (pc 272), each with the parity of the lane's successful polls
of it, of the last block's `svDone (slot2 (b - 1))` with parity `(b - 1) / 2 % 2` (pc 1184, `b`
the blocks `polls2 … qkDone es`), or neither a poll nor an exit; `es` is the lane's trace. -/
theorem wg0_next (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hn : VProgress.NextEv L kernel Assumptions.all m X g e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc0 : 103 ≤ e.pc ∧ e.pc < 1842) :
    (e.pc = 264 ∧ MbarRow.Wait e
        (MbarRow.loc L g (.coordReady (MbarRow.slot4 (MbarRow.polls4 L g .coordReady (X.tr g)))))
        (okPolls (MbarRow.loc L g
          (.coordReady (MbarRow.slot4 (MbarRow.polls4 L g .coordReady (X.tr g))))) (X.tr g) % 2)) ∨
      (e.pc = 272 ∧ MbarRow.Wait e
        (MbarRow.loc L g (.qkDone (MbarRow.slot2 (MbarRow.polls2 L g .qkDone (X.tr g)))))
        (okPolls (MbarRow.loc L g
          (.qkDone (MbarRow.slot2 (MbarRow.polls2 L g .qkDone (X.tr g))))) (X.tr g) % 2)) ∨
      (e.pc = 1184 ∧ MbarRow.Wait e
        (MbarRow.loc L g (.svDone (MbarRow.slot2 (MbarRow.polls2 L g .qkDone (X.tr g) - 1))))
        ((MbarRow.polls2 L g .qkDone (X.tr g) - 1) / 2 % 2)) ∨
      ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨d, n, rfl, hR, hE, hw⟩ := wg0_state hJ hi hev hpc hpc0
  obtain ⟨Y, hY, hpre, he⟩ := hn
  have hσY : threadStateAt P L Y g (X.tr g).length = some (some (_, n)) :=
    (trace_state_congr (by rw [hpre, List.take_length])).trans hσ
  have hc : ∀ c, n (.wg0 c) = (X.tr g).countP (Wg0.cls c) := fun c =>
    (state_count hσ (.wg0 c)).trans (by rw [List.take_length]; rfl)
  have hu : n (.wg0 .ub) = 0 := by
    rw [hc, ← hpre]
    exact wg0_take_noUb hY he
  refine Wg0.ev_class hp (hR (state_ub hY hσY he)) hu (fun l => ?_) hE hub hpc0.2
  have h := wg0_okPolls hp hX hFw hw (X.tr g).length l
  rw [List.take_length] at h
  rw [h, hc]

/-- **Warpgroup 0, wait-step row**: a pending released lane whose next event is a failed poll at a
pc of warpgroup 0's code steps, given the poll's blocker. -/
theorem wg0_wait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc : Nat} {l : Loc} {q : Nat} {sc : MbarScope}
    (hpc0 : 103 ≤ pc ∧ pc < 1842)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q false true sc⟩)
    (hblk : VProgress.WaitBlk (timed P L) X g l q) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  role_wait hp hFw hmax hnu hpd hrel hn hblk fun σ hJ hi hev hpc => by
    obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc ⟨by simp only; omega,
      by simp only; omega⟩
    exact ⟨(fun h => by cases h), Wg0.wait_op (Wg0.evK_wait_site hE.2 rfl),
      fun l' q' ok sc' hP => Wg0.evK_wait_det hE.2 hP.2 rfl rfl⟩

/-- **Warpgroup 0's wait-step row in the bundle's form** (`WaitRows.wg0`). -/
theorem wg0_waitRow (hp : Pre P L m) (hFw : Follow P L X) :
    NextRow.Wait P L m X (MbarRow.Wg0At L) := fun hs hmax _ _ _ _ _ hpd hrel hat hn hblk => by
  obtain ⟨-, hlo, hhi⟩ := hat
  exact wg0_wait hp hFw hmax (V5.Progress.safe_noUb (hs.2 X hmax.1)) hpd hrel ⟨hlo, hhi⟩ hn hblk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Barrier 12 in the roles of warps 4–11

The closing `barrier.sync 12` of every role of warps 4–11 (the MMA lane, the TMA lane, the index
warp, the idle code, warpgroup 2) is a site of its own (the role's bar site) followed by the exit
(the idle code's `ret`). Per role:

* the bar site is the only site at the barrier's pc (`*_pcBar`), and an `exit` event is fired only
  at the exit site (`*_evExit`);
* a step from a site before the barrier does not reach the exit (`*_noExit`): the early return of
  a CTA beyond the batch does not happen (`batch_in`); the bar site steps to the exit;
* a site before the barrier is strictly before its place (`*_preLt`: the block counters are below
  the CTA's block count, below `2 ^ 26`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-! ### The MMA lane -/

theorem mma_evEnd {d : Mma.D} {e : Event} (hl : ∀ i, d.site ≠ .leave i) (hev : Mma.Ev L g d e)
    (hk : e.kind = .exit ∨ ∃ c md, e.kind = .bar 12 c md) :
    (d.site = .exit ∧ e.kind = .exit) ∨ d.site = .outBar := by
  obtain ⟨-, hK⟩ := hev
  obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
  rcases hk with hk | ⟨c, md, hk⟩ <;>
    cases site <;> simp [Mma.EvK, Mma.PollEv, Mma.CommitEv, Mma.MmaEv, hk] at hK ⊢
  all_goals exact hl _ rfl

theorem mma_noExit (hp : Pre P L m) {d d' : Mma.D} {f : Event}
    (h : Mma.succ P L g d f = some (some d')) (hb : d.site ≠ .outBar) (hx : d.site ≠ .exit) :
    d'.site ≠ .exit := by
  intro hx'
  have hl : ∀ i, d.site ≠ .leave i := by
    intro i hi
    rw [Mma.succ, hi] at h
    simp at h
  by_cases he : d.site = .elect
  · obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
    simp only at he
    subst he
    simp only [Mma.succ] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    split_ifs at hx' with h1
    revert hx'
    unfold Mma.leadNext Mma.afterTopk Mma.lensD
    simp only [batch_in hp g, Bool.false_eq_true, ite_false]
    split_ifs <;> simp
  · exact hb (mma_exit_from ⟨he, hl⟩ h hx' hx)

theorem mma_preLt {d : Mma.D} {n : Mma.Cnt → Nat} (hJ : Mma.RefCore L g d n)
    (hb : d.site ≠ .outBar) (hx : d.site ≠ .exit) : Mma.place d < Mma.endPlace := by
  obtain ⟨s, l0, l1, neg, cnt, pha, par⟩ := d
  have hi := Mma.off_le s
  have hi' := Mma.idx_le s
  simp only at hb hx
  unfold Mma.place
  split
  · rename_i h; exact absurd h hb
  · rename_i h; exact absurd h hx
  · split_ifs with h
    · obtain ⟨⟨-, -, hR', hr, -⟩, -⟩ := (Mma.core_loop h).1 hJ
      simp only at hR' hr ⊢
      simp only [Mma.endPlace, endSlot, mmaOrg, mmaBlk0, loopBase, mmaOff, stride, blockCap,
        mmaPvc] at hi hi' ⊢
      omega
    · cases s <;> simp only [Mma.Site.ord, Mma.endPlace, endSlot, mmaOrg, loopBase, stride,
        blockCap] <;> omega

/-! ### The TMA lane -/

theorem tma_evEnd {d : Tma.D} {e : Event} (hl : ∀ i, d.site ≠ .leave i) (hev : Tma.Ev L g d e)
    (hk : e.kind = .exit ∨ ∃ c md, e.kind = .bar 12 c md) :
    (d.site = .exit ∧ e.kind = .exit) ∨ d.site = .outBar := by
  obtain ⟨-, hK⟩ := hev
  obtain ⟨site, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
  rcases hk with hk | ⟨c, md, hk⟩ <;>
    cases site <;> simp [Tma.EvK, Tma.Poll, RdAt, hk] at hK ⊢
  all_goals exact hl _ rfl

theorem tma_noExit (hp : Pre P L m) {d d' : Tma.D} {f : Event}
    (h : Tma.succ P L g d f = some (some d')) (hb : d.site ≠ .outBar) (hx : d.site ≠ .exit) :
    d'.site ≠ .exit := by
  intro hx'
  obtain ⟨site, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
  cases site <;>
    simp only [Tma.succ, Tma.electNext, Tma.ncWord, Tma.word32, Tma.poll, Tma.rdAny] at h
  case outBar => exact hb rfl
  case exit => exact hx rfl
  case elect =>
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    split_ifs at hx'
    exact Tma.lead_ne_exit _ (batch_in hp g) hx'
  all_goals (repeat' split at h)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals (try simp [Tma.afterTopk, Tma.lensD, Tma.loopEntry, Tma.loopEnd, Tma.afterCoord,
    Tma.afterGather, Tma.afterQuad_site] at hx')
  all_goals (try split_ifs at hx')

theorem tma_preLt {d : Tma.D} {n : Tma.Cnt → Nat} (hJ : Tma.RefCore L g d n)
    (hb : d.site ≠ .outBar) (hx : d.site ≠ .exit) : Tma.place d < Tma.endPlace := by
  have hi := Tma.idx_le d.site
  have ho : d.site.ord ≤ 5 + d.site.idx := by cases d.site <;> simp only [Tma.Site.ord] <;> omega
  obtain ⟨s, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
  simp only at hb hx hi ho
  unfold Tma.place
  split
  · rename_i h; exact absurd h hb
  · rename_i h; exact absurd h hx
  · simp only [Tma.endPlace, endSlot, tmaOrg, loopBase, stride, blockCap, tmaBlk0, tmaOff,
      Tma.Site.idx, Tma.Site.stage, Tma.Site.rdN, Tma.Site.gN] at hi ho ⊢
    split_ifs with h
    · obtain ⟨⟨-, -, hR', hr, -⟩, -⟩ := (Tma.core_loop h).1 hJ
      simp only at hR' hr ⊢
      omega
    · omega

/-! ### Warpgroup 2 -/

theorem deq_evEnd {d : Dequant.Control.D} {e : Event} (hev : Dequant.Ev L g d e)
    (hk : e.kind = .exit ∨ ∃ c md, e.kind = .bar 12 c md) :
    (d.site = .exit ∧ e.kind = .exit) ∨ d.site = .bar := by
  obtain ⟨-, hK⟩ := hev
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  rcases hk with hk | ⟨c, md, hk⟩ <;>
    cases site <;> simp [Dequant.EvK, Dequant.PollEv, Dequant.LoadEv, Dequant.StoreEv, hk] at hK ⊢

theorem deq_rawNext (r : Fin 4) (t : Fin 8) : Dequant.Control.rawNext r t ≠ .exit := by
  revert r t; decide

theorem deq_storeNext (r : Fin 4) (t : Fin 8) : Dequant.Control.storeNext r t ≠ .exit := by
  revert r t; decide

theorem deq_noExit (hp : Pre P L m) {d d' : Dequant.Control.D} {f : Event}
    (h : Dequant.Control.succ P L g d f = some (some d')) (hb : d.site ≠ .bar)
    (hx : d.site ≠ .exit) : d'.site ≠ .exit := by
  intro hx'
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases site <;> simp only [Dequant.Control.succ, Dequant.Control.poll,
    Dequant.Control.dataRd, ncWordNext] at h
  case bar => exact hb rfl
  case exit => exact hx rfl
  all_goals (repeat' split at h)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals (try simp [Dequant.Control.afterSmr, batch_in hp g, Dequant.Control.afterA,
    Dequant.Control.loopEntry, Dequant.Control.advance, Dequant.Control.scaleNext,
    deq_rawNext, deq_storeNext] at hx')
  all_goals (try split_ifs at hx')

theorem deq_preLt {d : Dequant.Control.D} {n : Dequant.Cnt → Nat} (hJ : Dequant.Ref L g d n)
    (h0 : n .ub = 0) (hb : d.site ≠ .bar) (hx : d.site ≠ .exit) :
    Dequant.place d < Dequant.endPlace := by
  have hR := Dequant.rounds_lt d.l0 d.l1
  have hi := Dequant.idx_le d.site
  have he := Dequant.elOff_le d
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  have hJ' := hJ h0
  simp only at hb hx
  cases s <;> simp only [Dequant.place, deqBlk0, Dequant.endPlace, endSlot, deqOrg, loopBase,
    deqOff, stride, blockCap, ne_eq, not_true_eq_false] at hb hx hR hi he ⊢ <;> try omega
  all_goals
    obtain ⟨i, hw, -⟩ := hJ'
    have hb := Dequant.blk_eq hw
    obtain ⟨hlt, -⟩ := hw
    simp only at hb hlt hR ⊢
    rw [hb]
    omega

/-! ### The index warp -/

theorem ix_evEnd {d : Index.D} {e : Event} (hev : Index.Ev P L g d e)
    (hk : e.kind = .exit ∨ ∃ c md, e.kind = .bar 12 c md) :
    (d.site = .exit ∧ e.kind = .exit) ∨ d.site = .bar := by
  obtain ⟨-, hK⟩ := hev
  obtain ⟨site, el, ac, c⟩ := d
  rcases hk with hk | ⟨c', md, hk⟩ <;>
    cases site <;>
      simp [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv, Index.StoreEv,
          hk] at hK ⊢

theorem ix_first (hp : Pre P L m) : (Index.ofC (ixFirst P L g)).site ≠ .exit := by
  have h := Index.afterA_site (P := P)
    { l0 := pw P.topk, l1 := pw P.extra_topk : IxCtl }
  unfold ixFirst
  simp only [batch_in hp g, Bool.false_eq_true, ite_false]
  split_ifs
  · intro hx
    rw [hx] at h
    simp at h
  · intro hx
    cases hx

theorem ix_noExit {d d' : Index.D} {f : Event} (h : Index.succ P L g d f = some (some d'))
    (hb : d.site ≠ .bar) (hx : d.site ≠ .exit) : d'.site ≠ .exit := by
  intro hx'
  obtain ⟨site, el, ac, c⟩ := d
  cases site <;> simp only [Index.succ, Index.lenNext, Index.ncPair, Index.poll, ncWordNext] at h
  case bar => exact hb rfl
  case exit => exact hx rfl
  all_goals (try (obtain ⟨r, rfl⟩ := Index.shflNext_some h; simp at hx'))
  all_goals (repeat' split at h)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals (try simp only [Index.ldNext, Index.stNext, Index.ofC] at hx')
  all_goals (try split_ifs at hx')
  all_goals (try simp only [Index.afterSt] at hx')
  all_goals (try split_ifs at hx')
  all_goals (try simp at hx')
  all_goals first
    | exact absurd (hx' ▸ Index.afterA_site (P := P) _) (by decide)
    | exact absurd (hx' ▸ Index.lens_site _) (by decide)
    | exact absurd (hx' ▸ Index.afterPre_site _) (by decide)
    | exact absurd (hx' ▸ Index.mainEnd_site _) (by decide)
    | exact absurd (hx' ▸ Index.afterXpre_site _) (by decide)
    | exact absurd (hx' ▸ Index.xEnd_site _) (by decide)

theorem ix_place {d : Index.D} {n : Index.Cnt → Nat} (hB : Index.Body P L g d n)
    (hx : d.site ≠ .exit) : Index.place L g d n ≤ Index.ixEndPlace ∧
      (d.site ≠ .bar → Index.place L g d n < Index.ixEndPlace) := by
  obtain ⟨i, hpre, -, -, hrc, hct, -⟩ := hB
  have hb : Index.blockOf L g n = i := by
    unfold Index.blockOf
    rw [(hrc 0).2, (hrc 1).2, (hrc 2).2, (hrc 3).2]
    exact Index.ring_sum i
  have hR := Index.rounds_lt d.c.l0 d.c.l1
  obtain ⟨site, el, ac, c⟩ := d
  simp only at hx hpre hct hR ⊢
  unfold Index.place Index.placeAt
  rw [hb]
  have hE : Index.ixEndPlace = ixBlk0 + stride * (blockCap + 4) := by decide
  cases site <;> simp only [Index.Ctr, Index.MainW, Index.XW, Index.preSite, Index.ord,
    forall_const, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true,
    IsEmpty.forall_iff] at hx hpre hct ⊢
  all_goals (try rw [Index.endAt_eq (by simp only [blockCap]; omega)])
  all_goals rw [hE]
  all_goals simp only [Index.nMin, ixBlk0, loopBase, ixOff, ixOrg, stride, blockCap] at hct ⊢
  all_goals (try omega)
  exact ⟨Nat.le_refl _, trivial⟩

/-! ### The phases -/

@[expose]
def mmaPh : Mma.Site → Nat
  | .outBar => 1
  | .exit => 2
  | _ => 0

@[expose]
def tmaPh : Tma.Site → Nat
  | .outBar => 1
  | .exit => 2
  | _ => 0

@[expose]
def ixPh : IxSite → Nat
  | .bar => 1
  | .exit => 2
  | _ => 0

@[expose]
def idlePh : IdleSite → Nat
  | .bar => 1
  | .ret => 2
  | _ => 0

@[expose]
def deqPh : Dequant.Site → Nat
  | .bar => 1
  | .exit => 2
  | _ => 0

theorem mma_phPlace {d : Mma.D} {n : Mma.Cnt → Nat} (hJ : Mma.RefCore L g d n) :
    (mmaPh d.site = 0 → Mma.place d < Mma.endPlace) ∧
      (mmaPh d.site = 1 → Mma.place d = Mma.endPlace) ∧
      (mmaPh d.site = 2 → Mma.place d = Mma.endPlace + 1) := by
  by_cases hb : d.site = .outBar
  · simp [mmaPh, Mma.place, hb]
  by_cases hx : d.site = .exit
  · simp [mmaPh, Mma.place, hx]
  have h := mma_preLt hJ hb hx
  have h0 : mmaPh d.site = 0 := by unfold mmaPh; split <;> simp_all
  omega

theorem tma_phPlace {d : Tma.D} {n : Tma.Cnt → Nat} (hJ : Tma.RefCore L g d n) :
    (tmaPh d.site = 0 → Tma.place d < Tma.endPlace) ∧
      (tmaPh d.site = 1 → Tma.place d = Tma.endPlace) ∧
      (tmaPh d.site = 2 → Tma.place d = Tma.endPlace + 1) := by
  by_cases hb : d.site = .outBar
  · simp [tmaPh, Tma.place, hb]
  by_cases hx : d.site = .exit
  · simp [tmaPh, Tma.place, hx]
  have h := tma_preLt hJ hb hx
  have h0 : tmaPh d.site = 0 := by unfold tmaPh; split <;> simp_all
  omega

theorem deq_phPlace {d : Dequant.Control.D} {n : Dequant.Cnt → Nat} (hJ : Dequant.Ref L g d n)
    (h0 : n .ub = 0) :
    (deqPh d.site = 0 → Dequant.place d < Dequant.endPlace) ∧
      (deqPh d.site = 1 → Dequant.place d = Dequant.endPlace) ∧
      (deqPh d.site = 2 → Dequant.place d = Dequant.endPlace + 1) := by
  by_cases hb : d.site = .bar
  · simp [deqPh, Dequant.place, hb]
  by_cases hx : d.site = .exit
  · simp [deqPh, Dequant.place, hx]
  have h := deq_preLt hJ h0 hb hx
  have h1 : deqPh d.site = 0 := by unfold deqPh; split <;> simp_all
  omega

theorem ix_phPlace {d : Index.D} {n : Index.Cnt → Nat} (hB : Index.Body P L g d n) :
    (ixPh d.site = 0 → Index.place L g d n < Index.ixEndPlace) ∧
      (ixPh d.site = 1 → Index.place L g d n = Index.ixEndPlace) ∧
      (ixPh d.site = 2 → Index.ixEndPlace < Index.place L g d n) := by
  by_cases hx : d.site = .exit
  · have : Index.ixEndPlace ≤ Index.endAt (Index.blockOf L g n) := Nat.le_max_left _ _
    simp only [ixPh, Index.place, Index.placeAt, hx]
    omega
  obtain ⟨h1, h2⟩ := ix_place hB hx
  by_cases hb : d.site = .bar
  · simp only [ixPh, hb]
    have : Index.ixEndPlace ≤ Index.endAt (Index.blockOf L g n) := Nat.le_max_left _ _
    simp only [Index.place, Index.placeAt, hb] at h1 ⊢
    omega
  have h0 : ixPh d.site = 0 := by unfold ixPh; split <;> simp_all
  have := h2 hb
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The coordinate words in the TMA lane's state are 32-bit words

`CoordW d`: the words the state keeps at the sites of `CoordInv` (`Common/TmaCoordInv.lean`) are
32-bit words, when every read of the lane at a pc of its code rebuilds to one (`CoordWordsBits`).
`coordW_step` is one step. -/

/-! # The coordinate words in the TMA lane's state are its last reads

The TMA lane's state keeps the words of its coordinate loads (`ac`, `cq`, `cp`,
`Tma/Machine.lean`). `CoordInv X g i d`: at the state before event `i` of lane `g`, the words
the state keeps are the words of the lane's last reads at the loads' pcs (`coordWords`): at the
elements of quadruple `k`'s load the elements so far (`accOf`) and quadruple `k - 1` in `cq`, at
gather `k` quadruple `k` in `cp` and `k + 1` in `cq` (quadruple 15 in `cq` at the last gather).
`coordInv_step` is one step, `tma_coordInv` the invariant at every state of the lane's winner. -/

/-! # The winner's region with the trace index

`tma_region_idx`: like `tma_region` (`Common/TmaLen.lean`), but the invariant `Q i d` names the
trace index `i` of its state, so that it can speak of the lane's earlier events, and a step also
knows its event's pc is its site's. The induction runs up to a bound `K` below which the lane has
no undefined behaviour. For the TMA role's value exports. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The TMA states after the election with `Q` at index `i`. -/
@[expose]
def TmaIdxR (Q : Nat → Tma.D → Prop) (i : Nat) : (thread P L g).D → Prop :=
  fun σ => ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n) ∧ Tma.Post d.site ∧ Q i d

/-- **The winner's region with the trace index**: after the election that lane `g` won (at
`j`), every state before index `K` is a TMA state with `Q` at its index, when every elected
first state has `Q`, and every step of the lane keeps it. -/
theorem tma_region_idx (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (Q : Nat → Tma.D → Prop) {j inst K : Nat} (hKl : K ≤ (X.tr g).length)
    (hj : X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩)
    (hub : ∀ i0 f, j < i0 → i0 < K → (X.tr g)[i0]? = some f → ∀ fl, f.kind ≠ .ub fl)
    (hlead : ∀ d, Q (j + 1) (Tma.leadNext P L g d))
    (hstep : ∀ {i0 : Nat} {d a : Tma.D} {n : Cls → Nat} {f : Event}, j < i0 → i0 < K →
      threadStateAt P L X g i0 =
        some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)) →
      Tma.Post d.site → Q i0 d → (X.tr g)[i0]? = some f → f.pc = d.site.pc →
      Tma.succ P L g d f = some (some a) → Q (i0 + 1) a)
    {i : Nat} (hji : j < i) (hiK : i ≤ K) {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g i = some (some σ)) : TmaIdxR Q i σ := by
  induction i, (Nat.succ_le_of_lt hji) using Nat.le_induction generalizing σ with
  | base =>
    rcases tma_lead hp hX hFw hj with hn | ⟨dj, nj, hn⟩
    · rw [hn] at hσ
      cases hσ
    · rw [hn, Option.some.injEq, Option.some.injEq] at hσ
      subst hσ
      exact ⟨_, _, rfl, (Tma.lead_post (P := P) (L := L) (g := g) dj).1, hlead dj⟩
  | succ i hji' ih =>
    obtain ⟨f, hg⟩ : ∃ f, (X.tr g)[i]? = some f :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [threadState_succ (P := P) (L := L) hg] at hσ
    cases hs : threadStateAt P L X g i with
    | none => simp [hs] at hσ
    | some o =>
      rw [hs] at hσ
      cases o with
      | none => simp [V5.SiteMachine.toMachine] at hσ
      | some σ0 =>
        obtain ⟨d, n, rfl, hP, hq⟩ := ih (by omega) (by omega) hs
        simp only [Option.bind_some] at hσ
        obtain ⟨a, ha, rfl⟩ := sub_step hσ fun a ha =>
          by simp [subBack, (Tma.succ_post (P := P) (L := L) (g := g) hP ha).2 _]
        have hget : X.get (g, i) = some f := hg
        obtain ⟨σ1, hσ1, -, -, -, hpc⟩ := ev_at hp hX hFw hget
          (hub i f (by omega) (by omega) hg)
        rw [hs] at hσ1
        cases hσ1
        exact ⟨a, _, rfl, Tma.succ_post hP ha, hstep (by omega) (by omega) hs hP hq hg hpc ha⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

/-- The words the state keeps are the lane's last reads. -/
@[expose]
def CoordInv (X : Execution) (g i : Nat) (d : Tma.D) : Prop :=
  match d.site with
  | .coord0 k => 1 ≤ k.val → d.cq.list = coordWords X g i (k.val - 1)
  | .coord1 k => Tma.accOf d = (lastAt X g i (coordLoadPc k.val) 1).map rdVal ∧
      (1 ≤ k.val → d.cq.list = coordWords X g i (k.val - 1))
  | .coord2 k => Tma.accOf d = (lastAt X g i (coordLoadPc k.val) 2).map rdVal ∧
      (1 ≤ k.val → d.cq.list = coordWords X g i (k.val - 1))
  | .coord3 k => Tma.accOf d = (lastAt X g i (coordLoadPc k.val) 3).map rdVal ∧
      (1 ≤ k.val → d.cq.list = coordWords X g i (k.val - 1))
  | .gather k => (k.val < 15 → d.cp.list = coordWords X g i k.val ∧
      d.cq.list = coordWords X g i (k.val + 1)) ∧
      (k.val = 15 → d.cq.list = coordWords X g i 15)
  | _ => True

/-- The coordinate loads' pcs are distinct. -/
theorem coordLoadPc_inj {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : coordLoadPc a = coordLoadPc b) : a = b := by
  unfold coordLoadPc at h
  split_ifs at h <;> omega

/-- No gather's pc is a coordinate load's. -/
theorem gatherPc_ne {a b : Nat} (ha : a < 16) (hb : b < 16) : gatherPc a ≠ coordLoadPc b := by
  unfold gatherPc coordLoadPc
  split_ifs <;> omega


variable {P : Params} {L : Launch} {X : Execution} {g i : Nat} {f : Event}

theorem lastAt_zero (X : Execution) (g i p : Nat) : lastAt X g i p 0 = [] := by
  simp [lastAt, lastN]

theorem rdVal_rd {a : Acc} {bs : List (Option Byte)} (h : f.kind = .rd a bs) :
    rdVal f = (rebuild 3 bs).toOption.getD (.pred false) := by
  simp [rdVal, h]

/-- The event of a coordinate element is a read. -/
theorem rdAny_of {a : Tma.D} {c : Value → Tma.D}
    (hs : Tma.rdAny f c = some (some a)) :
    ∃ ac bs, f.kind = .rd ac bs ∧ a = c (rdVal f) := by
  unfold Tma.rdAny at hs
  split at hs
  · rename_i ac bs hk
    simp only [Option.some.injEq] at hs
    exact ⟨ac, bs, hk, by rw [rdVal_rd hk, hs]⟩
  · cases hs

/-- The words of the other loads stay as they were when an event at another pc comes. -/
private theorem words_stay (hg : (X.tr g)[i]? = some f) {q : Nat} (h : f.pc ≠ coordLoadPc q) :
    coordWords X g (i + 1) q = coordWords X g i q := by
  unfold coordWords
  rw [lastAt_succ_ne hg h]

/-- A site that is no coordinate element and no gather (the first element is the loop's
entry). -/
@[expose]
def Tma.Site.Plain : Tma.Site → Prop
  | .coord0 k => k.val = 0
  | .coord1 _ | .coord2 _ | .coord3 _ | .gather _ => False
  | _ => True

/-- A site outside the block's loads and gathers. -/
@[expose]
def Tma.Site.Other : Tma.Site → Prop
  | .coord0 _ | .coord1 _ | .coord2 _ | .coord3 _ | .gather _ => False
  | _ => True

private theorem plain_lens (d : Tma.D) (x y : BitVec 64) : (Tma.lensD d x y).site.Plain := by
  simp [Tma.lensD, Tma.Site.Plain]

theorem plain_lead (d : Tma.D) : (Tma.leadNext P L g d).site.Plain := by
  unfold Tma.leadNext
  split
  · simp [Tma.Site.Plain]
  split
  · unfold Tma.afterTopk
    split <;> simp [Tma.lensD, Tma.Site.Plain]
  · simp [Tma.Site.Plain]

private theorem plain_entry (d : Tma.D) : (Tma.loopEntry d).site.Plain := by
  unfold Tma.loopEntry
  split <;> simp [Tma.Site.Plain]

private theorem plain_end (d : Tma.D) : (Tma.loopEnd d).site.Plain := by
  unfold Tma.loopEnd
  split <;> simp [Tma.Site.Plain]

private theorem poll_cases {d d' a : Tma.D} {e : Event} (h : Tma.poll d e d' = some (some a)) :
    a = d ∨ a = d' := by
  unfold Tma.poll at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    split <;> simp
  · cases h

private theorem nc_cases {e : Event} {c : BitVec 64 → Tma.D} {a : Tma.D}
    (h : Tma.ncWord e c = some (some a)) : ∃ x, a = c x := by
  unfold Tma.ncWord at h
  split at h
  · split at h
    · unfold Tma.word32 at h
      split at h
      · simp only [Option.some.injEq] at h
        exact ⟨_, h.symm⟩
      · cases h
    · cases h
  · cases h

/-- **A step from a site outside the loads and gathers goes to a plain site.** -/
theorem plain_succ {d a : Tma.D} (hs : d.site.Other)
    (h : Tma.succ P L g d f = some (some a)) : a.site.Plain := by
  cases hd : d.site
  case coord0 => rw [hd] at hs; exact hs.elim
  case coord1 => rw [hd] at hs; exact hs.elim
  case coord2 => rw [hd] at hs; exact hs.elim
  case coord3 => rw [hd] at hs; exact hs.elim
  case gather => rw [hd] at hs; exact hs.elim
  case elect =>
    simp only [Tma.succ, hd, Tma.electNext] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      split
      · exact plain_lead _
      · simp [Tma.Site.Plain]
    · cases h
  case loadTopk =>
    simp only [Tma.succ, hd] at h
    obtain ⟨x, rfl⟩ := nc_cases h
    unfold Tma.afterTopk
    split <;> simp [Tma.lensD, Tma.Site.Plain]
  case loadExtra =>
    simp only [Tma.succ, hd] at h
    obtain ⟨x, rfl⟩ := nc_cases h
    exact plain_lens _ _ _
  case qWait =>
    simp only [Tma.succ, hd] at h
    rcases poll_cases h with rfl | rfl <;> simp [Tma.Site.Plain, hd]
  case storeWait =>
    simp only [Tma.succ, hd] at h
    rcases poll_cases h with rfl | rfl
    · simp [hd, Tma.Site.Plain]
    · exact plain_entry _
  case coordWait =>
    simp only [Tma.succ, hd] at h
    rcases poll_cases h with rfl | rfl <;> simp [Tma.Site.Plain, hd]
  case rawWait =>
    simp only [Tma.succ, hd] at h
    rcases poll_cases h with rfl | rfl <;> simp [Tma.Site.Plain, hd]
  case rawArrive =>
    simp only [Tma.succ, hd, Option.some.injEq] at h
    subst h
    simp [Tma.Site.Plain]
  case coordFree =>
    simp only [Tma.succ, hd, Option.some.injEq] at h
    subst h
    exact plain_end _
  case outBar =>
    simp only [Tma.succ, hd, Option.some.injEq] at h
    subst h
    simp [Tma.Site.Plain]
  case exit => simp [Tma.succ, hd] at h
  case leave => simp only [Tma.succ, hd] at h; cases h

theorem coordInv_plain {a : Tma.D} (h : a.site.Plain) : CoordInv X g i a := by
  unfold CoordInv
  cases hs : a.site <;> simp_all [Tma.Site.Plain]

private theorem pc_ne {p k q : Nat} (hk : k < 16) (hq : q < 16) (hn : q ≠ k)
    (hp : p = coordLoadPc k) : p ≠ coordLoadPc q :=
  fun h => hn (coordLoadPc_inj hq hk (h.symm.trans hp))

/-- **A step keeps the invariant.** -/
theorem coordInv_step {d a : Tma.D} (hg : (X.tr g)[i]? = some f) (hpc : f.pc = d.site.pc)
    (hq : CoordInv X g i d) (ha : Tma.succ P L g d f = some (some a)) :
    CoordInv X g (i + 1) a := by
  obtain ⟨s, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
  dsimp only at hpc hq ha
  cases s with
  | coord0 k =>
    simp only [Tma.succ] at ha
    obtain ⟨-, -, hk, rfl⟩ := rdAny_of ha
    have hpk : f.pc = coordLoadPc k.val := hpc
    refine ⟨?_, fun h1 => ?_⟩
    · simp only [Tma.accOf]
      rw [lastAt_succ_eq hg hpk 0, lastAt_zero]
      rfl
    · simp only [CoordInv] at hq
      rw [words_stay hg (pc_ne k.isLt (by omega) (by omega) hpk)]
      exact hq h1
  | coord1 k =>
    simp only [Tma.succ] at ha
    obtain ⟨-, -, hk, rfl⟩ := rdAny_of ha
    have hpk : f.pc = coordLoadPc k.val := hpc
    simp only [CoordInv, Tma.accOf] at hq ⊢
    refine ⟨?_, fun h1 => ?_⟩
    · rw [lastAt_succ_eq hg hpk 1, List.map_append, ← hq.1]
      rfl
    · rw [words_stay hg (pc_ne k.isLt (by omega) (by omega) hpk)]
      exact hq.2 h1
  | coord2 k =>
    simp only [Tma.succ] at ha
    obtain ⟨-, -, hk, rfl⟩ := rdAny_of ha
    have hpk : f.pc = coordLoadPc k.val := hpc
    simp only [CoordInv, Tma.accOf] at hq ⊢
    refine ⟨?_, fun h1 => ?_⟩
    · rw [lastAt_succ_eq hg hpk 2, List.map_append, ← hq.1]
      rfl
    · rw [words_stay hg (pc_ne k.isLt (by omega) (by omega) hpk)]
      exact hq.2 h1
  | coord3 k =>
    simp only [Tma.succ] at ha
    obtain ⟨-, -, hk, rfl⟩ := rdAny_of ha
    have hpk : f.pc = coordLoadPc k.val := hpc
    simp only [CoordInv, Tma.accOf] at hq
    have hnew : (Tma.afterQuad ⟨.coord3 k, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ k
        (rdVal f)).cq.list = coordWords X g (i + 1) k.val := by
      unfold coordWords
      rw [lastAt_succ_eq hg hpk 3, List.map_append, ← hq.1]
      rfl
    unfold Tma.afterQuad Tma.afterCoord
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceIte, CoordInv]
      intro _
      rw [show ((1 : Fin 16).val - 1) = k.val by rw [h0]; rfl]
      exact hnew
    · simp only [h0, ↓reduceIte, CoordInv]
      refine ⟨fun _ => ⟨?_, ?_⟩, fun h => by omega⟩
      · rw [words_stay hg (pc_ne k.isLt (by omega) (by omega) hpk)]
        exact hq.2 (by omega)
      · rw [show k.val - 1 + 1 = k.val by omega]
        exact hnew
  | gather k =>
    simp only [Tma.succ] at ha
    obtain rfl := (Option.some.inj (Option.some.inj ha))
    have hpk : f.pc = gatherPc k.val := by
      rw [hpc]; unfold Tma.Site.pc gatherPc; rfl
    simp only [CoordInv] at hq
    unfold Tma.afterGather
    by_cases h15 : k.val = 15
    · simp [h15, CoordInv]
    by_cases h14 : k.val = 14
    · simp only [h14, ↓reduceIte, CoordInv]
      refine ⟨fun h => by omega, fun _ => ?_⟩
      have := (hq.1 (by omega)).2
      have h15' : coordWords X g i 15 = coordWords X g i (k.val + 1) := by
        rw [show k.val + 1 = 15 by omega]
      rw [words_stay hg (hpk ▸ gatherPc_ne k.isLt (by omega)), h15']
      exact this
    · simp only [h15, h14, ↓reduceIte, CoordInv]
      have hv : (k + 2 : Fin 16).val = k.val + 2 := by
        rw [Fin.val_add]; show (k.val + 2) % 16 = _; omega
      intro _
      rw [hv, words_stay hg (hpk ▸ gatherPc_ne k.isLt (by omega))]
      rw [show k.val + 2 - 1 = k.val + 1 by omega]
      exact (hq.1 (by omega)).2
  | elect | loadTopk | loadExtra | qWait | storeWait | coordWait | rawWait | rawArrive
    | coordFree | outBar | exit | leave _ =>
    exact coordInv_plain (plain_succ (by simp [Tma.Site.Other]) ha)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-- A value that is a 32-bit word. -/
@[expose]
def IsW32 (v : Value) : Prop := ∃ z, v = .bits 32 z

/-- The words the state keeps are 32-bit words. -/
@[expose]
def CoordW (d : Tma.D) : Prop :=
  match d.site with
  | .coord0 k => 1 ≤ k.val → ∀ v ∈ d.cq.list, IsW32 v
  | .coord1 k | .coord2 k | .coord3 k =>
      (∀ v ∈ Tma.accOf d, IsW32 v) ∧ (1 ≤ k.val → ∀ v ∈ d.cq.list, IsW32 v)
  | .gather k => (k.val < 15 → (∀ v ∈ d.cp.list, IsW32 v) ∧ ∀ v ∈ d.cq.list, IsW32 v) ∧
      (k.val = 15 → ∀ v ∈ d.cq.list, IsW32 v)
  | _ => True

variable {P : Params} {L : Launch} {g : Nat} {f : Event}

theorem coordPc_range (k : Fin 16) : 2162 ≤ Tma.coordPc k ∧ Tma.coordPc k < 2332 := by
  fin_cases k <;> decide

theorem coordW_plain {a : Tma.D} (h : a.site.Plain) : CoordW a := by
  unfold CoordW
  cases hs : a.site <;> simp_all [Tma.Site.Plain]

/-- A step keeps `CoordW`, when the event of a coordinate element is a 32-bit word. -/
theorem coordW_step {d a : Tma.D} (hpc : f.pc = d.site.pc)
    (hv : ∀ ac bs, f.kind = .rd ac bs → 2162 ≤ f.pc → f.pc < 2332 → IsW32 (rdVal f))
    (hq : CoordW d) (ha : Tma.succ P L g d f = some (some a)) : CoordW a := by
  obtain ⟨s, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
  dsimp only at hpc hq ha
  cases s with
  | coord0 k =>
    simp only [Tma.succ] at ha
    obtain ⟨ac', bs, hk, rfl⟩ := rdAny_of ha
    simp only [CoordW, Tma.accOf] at hq ⊢
    have := hv ac' bs hk (by rw [hpc]; exact (coordPc_range _).1)
      (by rw [hpc]; exact (coordPc_range _).2)
    refine ⟨fun v hv' => ?_, hq⟩
    simp only [List.mem_singleton] at hv'
    exact hv' ▸ this
  | coord1 k =>
    simp only [Tma.succ] at ha
    obtain ⟨ac', bs, hk, rfl⟩ := rdAny_of ha
    simp only [CoordW, Tma.accOf] at hq ⊢
    have := hv ac' bs hk (by rw [hpc]; exact (coordPc_range _).1)
      (by rw [hpc]; exact (coordPc_range _).2)
    refine ⟨fun v hv' => ?_, hq.2⟩
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact hq.1 _ (by simp)
    · simp only [List.mem_singleton] at hv'
      exact hv' ▸ this
  | coord2 k =>
    simp only [Tma.succ] at ha
    obtain ⟨ac', bs, hk, rfl⟩ := rdAny_of ha
    simp only [CoordW, Tma.accOf] at hq ⊢
    have := hv ac' bs hk (by rw [hpc]; exact (coordPc_range _).1)
      (by rw [hpc]; exact (coordPc_range _).2)
    refine ⟨fun v hv' => ?_, hq.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl
    · exact hq.1 _ (by simp)
    · exact hq.1 _ (by simp)
    · exact this
  | coord3 k =>
    simp only [Tma.succ] at ha
    obtain ⟨ac', bs, hk, rfl⟩ := rdAny_of ha
    simp only [CoordW, Tma.accOf] at hq
    have := hv ac' bs hk (by rw [hpc]; exact (coordPc_range _).1)
      (by rw [hpc]; exact (coordPc_range _).2)
    have hnew : ∀ w ∈ ({ ac with w3 := rdVal f } : Tma.Quad).list, IsW32 w := by
      intro w hw
      simp only [Tma.Quad.list, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact hq.1 _ (by simp)
      · exact hq.1 _ (by simp)
      · exact hq.1 _ (by simp)
      · exact this
    unfold Tma.afterQuad Tma.afterCoord
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceIte, CoordW]
      exact fun _ => hnew
    · simp only [h0, ↓reduceIte, CoordW]
      exact ⟨fun _ => ⟨hq.2 (by omega), hnew⟩, fun h => by omega⟩
  | gather k =>
    simp only [Tma.succ] at ha
    obtain rfl := (Option.some.inj (Option.some.inj ha))
    simp only [CoordW] at hq
    unfold Tma.afterGather
    by_cases h15 : k.val = 15
    · simp [h15, CoordW]
    by_cases h14 : k.val = 14
    · simp only [h14, ↓reduceIte, CoordW]
      exact ⟨fun h => by omega, fun _ => (hq.1 (by omega)).2⟩
    · simp only [h15, h14, ↓reduceIte, CoordW]
      intro _
      exact (hq.1 (by omega)).2
  | elect | loadTopk | loadExtra | qWait | storeWait | coordWait | rawWait | rawArrive
    | coordFree | outBar | exit | leave _ =>
    exact coordW_plain (plain_succ (by simp [Tma.Site.Other]) ha)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section

public section

/-! # Role-scoped view of the thread machine for warpgroup 2 (dequant)

Exposes warpgroup 2's state and firing lemmas on top of `Common.Follow` and `Dequant.*`, hiding
`Common.{Roles,Where,DequantWords}` behind private imports so edits to other roles do not rebuild
`Dequant/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of warpgroup 2's code** is fired from a warpgroup-2 state whose
reference invariant holds at the thread's prefix counts. -/
theorem dequant_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2606 ≤ e.pc ∧ e.pc < 3611) :
    ∃ d, Dequant.Ref L g d (fun c => ((X.tr g).take k).countP (Dequant.cls c)) ∧
      Dequant.Ev L g d e ∧ 8 ≤ warp L g ∧ warp L g < 12 :=
  Proof.dequant_at hp hX hFw he hub hr

/-- **Warpgroup 2 firing view** for `Dequant/Export/Nc.lean`. -/
theorem dequant_fired_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2606 ≤ e.pc ∧ e.pc < 3611) :
    ∃ d : Dequant.Control.D, Dequant.Ev L g d e ∧
      (d.site = .lenA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
      (d.site = .lenB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) ∧
      ∃ t, ∃ ins : Instr, ∃ o, (Dequant.Control.sites P L g (warpW L g)).AtD d t ∧
        (Dequant.Control.sites P L g (warpW L g)).inv d ∧
        kernel.code[(Dequant.Control.sites P L g (warpW L g)).pc d]? = some ins ∧
        Fires ((Dequant.Control.sites P L g (warpW L g)).pc d)
          (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -, -⟩ := dequant_state hp hJ hi hev hpcσ hr
  have hok := deq_words hp hX hσ d n rfl
  obtain ⟨t, ins, o, hat', hinv, hc', hf⟩ := deq_fired hp hX he hub hσ
  refine ⟨d, hE, ?_, ?_, t, ins, o, hat', hinv, hc', hf⟩
  · intro hs; simp only [deqWordsOk, hs] at hok; exact hok.1
  · intro hs; simp only [deqWordsOk, hs] at hok; exact hok.1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView

end

section

public section

/-! # Role-scoped view of the thread machine for the index warp

Exposes the index warp's state and firing lemmas on top of `Common.Follow` and `Index.*`, hiding
`Common.{Roles,Where,IndexLive}` behind private imports so edits to other roles do not rebuild
`Index/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of the index code** is fired from an index state whose reference
invariant holds at the thread's prefix counts. -/
theorem index_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2332 ≤ e.pc ∧ e.pc < 2587) :
    ∃ d, Index.Ref P L g d (fun c => ((X.tr g).take k).countP (Index.cls c)) ∧
      Index.Ev P L g d e ∧ warp L g = 7 :=
  Proof.index_at hp hX hFw he hub hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView

end

section

public section

/-! # Role-scoped view of the thread machine for the MMA warp

Exposes only the MMA warp's state, election, rounds, firing, and exit lemmas on top of
`Common.Follow` and `Mma.*`, hiding `Common.{Roles,Where,View,Sound,MmaWon,MmaWords,MmaExit}`
behind private imports so edits to other roles do not rebuild `Mma/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of the MMA code** is fired from an MMA state whose reference invariant
holds at the thread's prefix counts. -/
theorem mma_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1850 ≤ e.pc ∧ e.pc < 2162) :
    ∃ d, Mma.Ref L g d (fun c => ((X.tr g).take k).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      (∀ i, d.site ≠ .leave i) ∧ warp L g = 4 :=
  Proof.mma_at hp hX hFw he hub hr

/-- **The MMA state behind a next event** at a pc of the MMA code. -/
theorem next_mma (hp : Pre P L m) (hFw : Follow P L X)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1850 ≤ e.pc ∧ e.pc < 2162) :
    ∃ d, Mma.Ref L g d (fun c => (X.tr g).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      (∀ i, d.site ≠ .leave i) ∧ (X.tr g).countP (Mma.cls .ub) = 0 :=
  Proof.next_mma hp hFw hn hub hr

/-- **An MMA event past the election** was preceded by a winning election of the lane. -/
theorem mma_won (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) :
    ∃ j < k, ∃ inst,
      X.get (g, j) = some ⟨1853, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ :=
  Proof.mma_won hp hX hFw he hub hr

/-- **An MMA event at or after a post-election event** is in a post-election MMA state. -/
theorem post_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j : Nat} {e0 : Event} (he0 : X.get (g, j) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr : 1853 < e0.pc ∧ e0.pc < 2162) (hjk : j ≤ k)
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d, Mma.Ref L g d (fun c => ((X.tr g).take k).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      Mma.Post d.site :=
  Proof.post_at hp hX hFw he0 hu0 hr hjk he hub

/-- **Counts at exit** for an MMA lane that passed its election. -/
theorem mma_exit_full (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) {x pc : Nat} (hx : X.get (g, x) = some ⟨pc, .exit⟩) :
    ∀ c, c ≠ .ub → ((X.tr g).take x).countP (Mma.cls c) =
      Mma.cntAt (Mma.objs L g) 31 (blocksOf P L (g / L.block)) 0 true c :=
  Proof.mma_exit_full hp hX hFw he hu hr hx

/-- **MMA state with rounds**: combines `mma_at` with `mma_rounds` for `SvCount` and `SvLast`. -/
theorem mma_at_rounds (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) :
    ∃ d, Mma.Ref L g d (fun c => ((X.tr g).take k).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      (∀ i, d.site ≠ .leave i) ∧ warp L g = 4 ∧
      (d.site ≠ .loadTopk → d.site ≠ .loadExtra →
        Mma.rounds d.l0 d.l1 = blocksOf P L (g / L.block)) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, hE, hl, hw⟩ := mma_state hJ hi hev hpc ⟨by omega, hr.2⟩
  have hR := hR (state_ub hX hσ he)
  have hc : (fun c => n (.mma c)) = fun c => ((X.tr g).take k).countP (Mma.cls c) :=
    funext fun c => state_count hσ (.mma c)
  rw [hc] at hR
  exact ⟨d, hR, hE, hl, hw, fun ht hx => mma_rounds hp hX hFw he hub hr le_rfl hσ ht hx⟩

/-- **MMA firing view** for `Mma/Export/Nc.lean`. -/
theorem mma_fired_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1850 ≤ e.pc ∧ e.pc < 2162) :
    ∃ d, Mma.Ev L g d e ∧ (∀ i, d.site ≠ .leave i) ∧ Mma.SiteOk P L g d ∧
      ∃ t, ∃ ins : Instr, ∃ o, (Mma.sites P L g).AtD d t ∧
        kernel.code[(Mma.sites P L g).pc d]? = some ins ∧
        Fires ((Mma.sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, hl, -⟩ := mma_state hJ hi hev hpcσ hr
  obtain ⟨-, ⟨-, -, ⟨-, hso⟩, -⟩, -, -⟩ := (follow_iff.mp hFw g hg k).2 _ hσ
  obtain ⟨t, ins, o, hat', hc', hf⟩ := mma_fired hp hX he hub hσ
  exact ⟨d, hE, hl, hso, t, ins, o, hat', hc', hf⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView

end

section

public section

/-! # Role-scoped view of the thread machine for the startup

Exposes startup state and TMEM-count lemmas on top of `Common.Follow` and `Startup.*`, hiding
`Common.{Roles,Where,TmemCnt}` behind private imports so edits to other roles do not rebuild
`Startup/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a startup pc** is fired from a startup state with its reference and warp
invariants. -/
theorem startup_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc < 103) :
    ∃ d sh, Startup.Ref d (((X.tr g).take k).countP isMbInit) 0 ∧ Startup.RefW L g d sh ∧
      Startup.Ev L g d e ∧ Startup.exitOf d = none ∧ e.pc = d.site.pc := by
  obtain ⟨d, hR, hW, hE, hx, -, hpc'⟩ := Proof.startup_at hp hX hFw he hub hpc
  exact ⟨d, _, hR, hW, hE, hx, hpc'⟩

/-- **Startup state before any barrier-0 event.** -/
theorem startup_view (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (h0 : ((X.tr g).take k).countP isBar0 = 0) :
    ∃ d, Startup.Ref d (((X.tr g).take k).countP isMbInit) 0 ∧ Startup.Ev L g d e ∧
      Startup.exitOf d = none :=
  Proof.startup_view hp hX hFw he hub h0

/-- **Startup state with TMEM-op and warp invariants.** -/
theorem startup_tmemW (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc < 103) :
    ∃ d sh, Startup.RefT d (Tmem.Pair.tmemOps ((X.tr g).take k)) ∧ Startup.RefW L g d sh ∧
      Startup.Ev L g d e ∧ Startup.exitOf d = none :=
  Proof.startup_tmemW hp hX hFw he hub hpc

/-- **Startup state with TMEM-op invariant.** -/
theorem startup_tmem (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc < 103) :
    ∃ d, Startup.RefT d (Tmem.Pair.tmemOps ((X.tr g).take k)) ∧ Startup.Ev L g d e ∧
      Startup.exitOf d = none :=
  Proof.startup_tmem hp hX hFw he hub hpc

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView

end

section

public section

/-! # Role-scoped view of the thread machine for the TMA warp

Exposes the TMA warp's state, election, and firing lemmas on top of `Common.Follow` and `Tma.*`,
hiding `Common.{Roles,Where,Sound,TmaWon}` behind private imports so edits to other roles do not
rebuild `Tma/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of the TMA code** is fired from a TMA state whose reference invariant
holds at the thread's prefix counts. -/
theorem tma_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2162 ≤ e.pc ∧ e.pc < 2332) :
    ∃ d, Tma.Ref L g d (fun c => ((X.tr g).take k).countP (Tma.cls c)) ∧
      Tma.SiteOk P L g d ∧ Tma.Ev L g d e ∧ (∀ i, d.site ≠ .leave i) ∧ warp L g = 5 :=
  Proof.tma_at hp hX hFw he hub hr

/-- **A TMA event past the election** was preceded by a winning election of the lane. -/
theorem tma_won (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2165 < e.pc ∧ e.pc < 2332) :
    ∃ j < k, ∃ inst,
      X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ :=
  Proof.tma_won hp hX hFw he hub hr

/-- **TMA firing view** for `Tma/Export/Nc.lean`. -/
theorem tma_fired_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2162 ≤ e.pc ∧ e.pc < 2332) :
    ∃ d, Tma.SiteOk P L g d ∧ Tma.Ev L g d e ∧ (∀ i, d.site ≠ .leave i) ∧
      ∃ t, ∃ ins : Instr, ∃ o, (Tma.sites P L g).AtD d t ∧
        kernel.code[(Tma.sites P L g).pc d]? = some ins ∧
        Fires ((Tma.sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hok, hE, hl, -⟩ := tma_state hJ hi hev hpcσ hr
  obtain ⟨t, ins, o, hat', -, hc', hf⟩ :=
    thread_fired_site hp hX he hσ hub
  exact ⟨d, hok, hE, hl, t, ins, o, hat', hc', hf⟩

/-- **TMA gather state and firing view.** -/
theorem tma_gather_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hr : 2165 < e.pc ∧ e.pc < 2332)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    ∃ d t, ∃ ins : Instr, ∃ o kk, (Tma.sites P L g).AtD d t ∧ d.site = .gather kk ∧
      kernel.code[(Tma.sites P L g).pc d]? = some ins ∧
      Fires ((Tma.sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o ∧
      (Tma.isMain d = true ∨ P.extra_topk ≠ 0) ∧ Tma.LoopOk d ∧ Tma.Ev L g d e ∧
      ∀ c, c ≠ .ub → ((X.tr g).take k).countP (Tma.cls c) =
        Tma.cntAt (Tma.objs L g) 3 d.cnt.toNat d.site.stage d.site.rdN d.site.gN false c :=
  Proof.tma_gather_at hp hX hFw he hr hk

/-- **A TMA gather moves 2304 bytes.** -/
theorem tma_gather_bytes (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hr : 2165 < e.pc ∧ e.pc < 2332)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    TensorTransfer.bytes s.descriptor = 2304 :=
  Proof.tma_gather_bytes hp hX hFw he hr hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView

end

section

public section

/-! # Role-scoped view of the thread machine for warpgroup 0

Exposes warpgroup 0's state lemma on top of `Common.Follow` and `Wg0.*`, hiding
`Common.{Roles,Where}` behind private imports so edits to other roles do not rebuild
`Wg0/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of warpgroup 0's code** is fired from a warpgroup-0 state whose
reference invariant holds at the thread's prefix counts. -/
theorem wg0_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 103 ≤ e.pc ∧ e.pc < 1842) :
    ∃ d : (Wg0.Control.sites P L g (warpW L g)).D,
      Wg0.Ref P L g d (fun c => ((X.tr g).take k).countP (Wg0.cls c)) ∧
      Wg0.Ev P L g (warpW L g) d e ∧ warp L g < 4 :=
  Proof.wg0_at hp hX hFw he hub hr

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView

end

section

public section

/-! # Role-scoped view of the thread machine for warpgroup 1's head and idle code

Exposes only warpgroup 1's state, firing, and `AliveIn` lemmas on top of `Common.Follow` and
`Wg1.{Machine,Shape}`, hiding `Common.{Roles,Where,Sound,IdleLive,NoUbView,StrictEvent}` behind
private imports so edits to other roles do not rebuild `Wg1/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of warpgroup 1's head or idle code** is fired from a head or idle
state with its event shape. -/
theorem wg1_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : (1842 ≤ e.pc ∧ e.pc < 1850) ∨ (2587 ≤ e.pc ∧ e.pc < 2606)) :
    (∃ s : Wg1.Site, (s = .smr ∨ s = .hsh) ∧ Wg1.Ev L g s e ∧ e.pc = s.pc P L g) ∨
    (∃ s : IdleSite, s ≠ .ret ∧ Wg1.IEv s e ∧ e.pc = s.pc) := by
  obtain ⟨σ, -, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  rcases wg1_state hJ hi hev hpc hr with ⟨s, hs, hev, hpc', -⟩ | ⟨s, hne, hev, hpc', -⟩
  · exact .inl ⟨s, hs, hev, hpc'⟩
  · exact .inr ⟨s, hne, hev, hpc'⟩

/-- **Firing view of warpgroup 1's head or idle code**: adds the fired instruction and the idle
pointer non-null invariant for `.ldA`/`.ldB`. -/
theorem wg1_fired_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : (1842 ≤ e.pc ∧ e.pc < 1850) ∨ (2587 ≤ e.pc ∧ e.pc < 2606)) :
    (∃ s : Wg1.Site, (s = .smr ∨ s = .hsh) ∧ Wg1.Ev L g s e) ∨
    (∃ s : IdleSite, Wg1.IEv s e ∧
      (s = .ldA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
      (s = .ldB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) ∧
      ∃ t, ∃ ins : Instr, ∃ o, (Wg1.idleSite P L g).AtD s t ∧
        kernel.code[(Wg1.idleSite P L g).pc s]? = some ins ∧
        Fires ((Wg1.idleSite P L g).pc s) (eventTmpl Assumptions.all L g t ins.op) e o) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  have h := state_role hJ hi
  rw [← hpcσ] at h
  cases h with
  | head s n hs _ _ _ _ => exact .inl ⟨s, hs, hev⟩
  | idle s n _ _ _ _ =>
    have hok := idle_ok hσ s n rfl
    obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
      thread_fired_site hp hX he hσ hub
    refine .inr ⟨s, hev, ?_, ?_, t, ins, o, hat, hc, hf⟩
    · rintro rfl; exact hok
    · rintro rfl; exact hok
  | _ => exfalso; omega

/-- **Strict firing view for `wg1_noUb`**: unpacks `AliveIn ... .wg1` and `StopsAt` into head or
idle code states without exposing `Common.Roles`. -/
theorem wg1_aliveIn (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) (ha : AliveIn P L X g k .wg1) :
    (∃ s : Wg1.Site, Wg1.exitOf s = none ∧
      (∃ t o, ∃ ins : Instr, (Wg1.headSiteMachine .deferred P L g).AtD s t ∧
        (Wg1.headSiteMachine .deferred P L g).inv s ∧
        kernel.code[(Wg1.headSiteMachine .deferred P L g).pc s]? = some ins ∧
        Fires ((Wg1.headSiteMachine .deferred P L g).pc s)
          (eventTmpl Assumptions.all L g t ins.op) e o) ∧
      (StopsAt P L X g k → Wg1.succ s e = none)) ∨
    (∃ s : IdleSite,
      (s = .ldA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
      (s = .ldB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) ∧
      (∃ t o, ∃ ins : Instr, (Wg1.idleSite P L g).AtD s t ∧ (Wg1.idleSite P L g).inv s ∧
        kernel.code[(Wg1.idleSite P L g).pc s]? = some ins ∧
        Fires ((Wg1.idleSite P L g).pc s) (eventTmpl Assumptions.all L g t ins.op) e o) ∧
      (StopsAt P L X g k → Wg1.isucc P s e = none)) := by
  obtain ⟨σ, hσ, hr⟩ := aliveIn_iff.mp ha
  obtain ⟨t, o, ins, hgood, hc, hf⟩ := strict_event_nontma hp hX he hσ (.inl hr)
  have hnone := fun hs => next_none_of_stops he hσ hs
  cases hr with
  | head s n =>
    obtain ⟨hat, hinv⟩ := hgood
    have hex : Wg1.exitOf s = none := by
      simpa [wg1Enter] using selectRole_none.mp hinv.2
    refine .inl ⟨s, hex, ⟨t, o, ins, hat, hinv.1, hc, hf⟩, fun hs => ?_⟩
    exact thread_next_none_head (hnone hs)
  | idle s n =>
    obtain ⟨hat, hinv⟩ := hgood
    have hok : idleOk P s := idle_ok hσ s n rfl
    refine .inr ⟨s, ?_, ?_, ⟨t, o, ins, hat, hinv.1, hc, hf⟩, fun hs => ?_⟩
    · rintro rfl; exact hok
    · rintro rfl; exact hok
    · exact thread_next_none_sub (hnone hs)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView

end

end
