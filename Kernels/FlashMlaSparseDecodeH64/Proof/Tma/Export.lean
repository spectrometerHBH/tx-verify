-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Gather
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Coord
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.RefNext
import Lemmas.Hw.Step.ExitLast
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.NoUbGather
import Lemmas.Hw.Tensor.BoxNone
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
import Lemmas.Kernel.ElectSource
import Lemmas.V5.Domain.Ops
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TensorIssue

section

-- domain: consistent
public section

/-! # An event at a coordinate load's pc is a coordinate read

An event of a TMA lane at the pc of coordinate quadruple `q`'s load, which is no undefined
behaviour, is a read at a pc of the role (`tma_coordRd`): the four elements of the load. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g i : Nat}

/-- **An event at a coordinate load's pc is a coordinate read.** -/
theorem tma_coordRd (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {f : Event} {q : Nat} (he : X.get (g, i) = some f) (hq : q < 16)
    (hpc : f.pc = coordLoadPc q) (hub : ∀ fl, f.kind ≠ .ub fl) : tmaRd f = true := by
  have hrange : 2250 ≤ coordLoadPc q ∧ coordLoadPc q ≤ 2300 := by
    simp only [coordLoadPc]; split_ifs <;> omega
  obtain ⟨d, -, -, ⟨hpcd, hE⟩, hl, -⟩ :=
    tma_at hp hX hFw he hub ⟨by rw [hpc]; omega, by rw [hpc]; omega⟩
  tma_state d
  have hr : 2165 ≤ f.pc ∧ f.pc ≤ 2330 := by rw [hpc]; omega
  have hrd : ∀ k : Fin 16, ∀ j : Nat, RdAt L g
      (Tma.crdB L ⟨s, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩) (Tma.coordOff k) 4 j f →
      tmaRd f = true := by
    intro k j h
    rcases h with ⟨a', bs', hk, -⟩ | ⟨fl, hf⟩
    · simp [tmaRd, hk, hr]
    · exact absurd hf (hub fl)
  cases s with
  | coord0 k => exact hrd k 0 hE
  | coord1 k => exact hrd k 1 hE
  | coord2 k => exact hrd k 2 hE
  | coord3 k => exact hrd k 3 hE
  | _ =>
    all_goals first
      | exact absurd rfl (hl _)
      | (exfalso; simp only [Tma.Site.pc] at hpcd; unfold coordLoadPc at hpc;
          split_ifs at hpcd hpc <;> omega)

/-- **No event of the TMA code before an event of the lane is undefined behaviour.** -/
theorem tma_prefix_noUb (hX : Consistent L kernel Assumptions.all m X) {k i : Nat} {e f : Event}
    (he : X.get (g, k) = some e) (hi : i < k) (hf : (X.tr g)[i]? = some f)
    (h1 : 2165 ≤ f.pc) (h2 : f.pc ≤ 2330) : ∀ fl, f.kind ≠ .ub fl := by
  intro fl hk
  have hm : f ∈ (X.tr g).take k :=
    List.mem_iff_getElem?.mpr ⟨i, by rw [List.getElem?_take_of_lt hi]; exact hf⟩
  have := List.countP_eq_zero.mp (lane5_take_noUb hX he) f hm
  simp [Tma.cls, Tma.kindOf, Tma.inRole, hk, h1, h2] at this

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The TMA lane's waits

The waiter rows of the TMA lane (`Tma/Export/Time.lean` imports this file publicly and states the
channel table): `tma_slot_wait` (pc 2205), `tma_won_on`, `tma_lastWait`, `tma_crWait`,
`tma_rfWait`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}


/-- The TMA sites at the pcs of the polls. -/
private theorem site_pc {s : Tma.Site} (hl : ∀ i, s ≠ .leave i) {p : Nat} (h : p = s.pc) :
    (p = 2205 → s = .qWait) ∧ (p = 2209 → s = .storeWait) ∧ (p = 2234 → s = .coordWait) ∧
      (p = 2245 → s = .rawWait) := by
  cases s with
  | leave i => exact absurd rfl (hl i)
  | coord0 k | coord1 k | coord2 k | coord3 k =>
    have := k.isLt
    simp only [Tma.Site.pc, Tma.coordPc] at h
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> split_ifs at h <;> omega
  | gather k =>
    have := k.isLt
    simp only [Tma.Site.pc] at h
    refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩ <;> split_ifs at h <;> omega
  | _ => simp only [Tma.Site.pc] at h; subst h; simp

/-- **The TMA lane at its wait on `bar_q_utccp` is at the commit's slot** `qUtccpSlot`. -/
theorem tma_slot_wait (hp : Pre P L m) (hFw : Follow P L X) {l : Loc} {p : Nat}
    {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X y ⟨2205, .wait l p ok acq sc⟩) :
    V5.Progress.threadTime (timed P L) X y = qUtccpSlot := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := next_state hp hFw hn (fun _ h => by cases h)
  obtain ⟨d, n, rfl, -, -, hE, hl, -⟩ := tma_state hJ hi hev hpc ⟨by simp, by simp⟩
  have hs := (site_pc hl hE.1).1 rfl
  rw [threadTime_of_state hσ]
  simp only [time, fragTime, wg1Time, tmaTime, Tma.time, Tma.place_qWait hs, idleBase, roleBase,
    qUtccpSlot]

/-- **A lane at an event of the TMA code after the election won the election.** -/
theorem tma_won_on (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {k : Nat} {e : Event} (he : X.get (y, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hon : TmaOn L y e.pc) :
    ∃ k0 < k, ∃ inst, X.get (y, k0) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L y)⟩ :=
  tma_won hp hX hFw he hub ⟨hon.2, hon.1.2.2⟩

/-! ### The waits -/

section
variable {g : Nat} (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
  (hFw : Follow P L X)
include hp hX hFw

/-- **The TMA lane at a poll after `bar_q_utccp` at its trace's end**: the election's winner
with an event at a `TmaOn` pc, its words, the reference invariant at its counts, at time
`tmaOrg + place`. -/
private theorem tma_wait_end {e : Event} (hn : VProgress.NextEv L kernel Assumptions.all m X g e)
    (hub : ∀ f, e.kind ≠ .ub f) (hr : 2205 < e.pc ∧ e.pc < 2332) :
    ∃ d : Tma.D, Tma.Ev L g d e ∧ (∀ i, d.site ≠ .leave i) ∧ warp L g = 5 ∧
      (∃ k e, X.get (g, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ TmaOn L g e.pc) ∧
      tmaWordsOk P L g d ∧ Tma.RefCore L g d (fun c => (X.tr g).countP (Tma.cls c)) ∧
      V5.Progress.threadTime (timed P L) X g = tmaOrg + Tma.place d := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨d, n, rfl, hR, -, hE, hl, hw⟩ := tma_state hJ hi hev hpc ⟨by omega, hr.2⟩
  have hu : ((X.tr g).take (X.tr g).length).countP (cls .ub) = 0 :=
    (state_count hσ .ub).symm.trans (next_ub hn hσ)
  obtain ⟨-, u1⟩ := ub_zero hu (Nat.le_refl _)
  have hR := hR (next_ub hn hσ) ((state_count hσ (.tma .ub)).trans u1)
  have hpc' : e.pc = d.site.pc := hE.1
  have hne : d.site ≠ .elect := fun h => by rw [h] at hpc'; simp only [Tma.Site.pc] at hpc'; omega
  obtain ⟨j, hjl, inst, hj⟩ := tma_won_at hp hX hFw hσ hR hne
  obtain ⟨d', n', heq, -, hwd, hR'⟩ := tma_win_state hp hX hFw hj hjl hσ hu
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq] at heq
  obtain ⟨⟨-, -, -, rfl⟩, -⟩ := heq
  have hj1 : j + 1 < (X.tr g).length := by
    refine Nat.lt_of_le_of_ne hjl fun h => ?_
    rcases tma_lead hp hX hFw hj with hn' | ⟨dj, nj, hn'⟩
    · rw [h, hσ] at hn'
      cases hn'
    · rw [h, hσ] at hn'
      simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff,
        heq_eq_eq] at hn'
      obtain ⟨⟨-, -, -, rfl⟩, -⟩ := hn'
      rcases Tma.lead_site dj (batch_in hp g) with h' | h' | h' <;>
        rw [h'] at hpc' <;> simp only [Tma.Site.pc] at hpc' <;> omega
  refine ⟨d, hE, hl, hw, tma_on_of hp hX hFw hj hj1 (Nat.le_refl _) hu, hwd, ?_, ?_⟩
  · rw [List.take_length] at hR'
    exact hR'
  · rw [threadTime_of_state hσ]
    simp only [time, fragTime, wg1Time, tmaTime, Tma.time, idleBase, roleBase, tmaOrg]

/-- **The TMA lane at its wait on `last_store_done`** (pc 2209): it has a `TmaOn` event, waits
for the object's first use and is no earlier than `lastWait`. -/
theorem tma_lastWait {c p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2209, .wait (mbarLoc L c .lastStoreDone) p ok acq sc⟩) :
    (∃ k e, X.get (g, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ TmaOn L g e.pc) ∧
    okPolls (mbarLoc L c .lastStoreDone) (X.tr g) < 1 ∧
    lastWait ≤ V5.Progress.threadTime (timed P L) X g := by
  obtain ⟨d, hE, hl, hw, hon, -, hR, ht⟩ :=
    tma_wait_end hp hX hFw hn (fun _ h => by cases h) ⟨by simp, by simp⟩
  obtain ⟨-, h2, -, -⟩ := site_pc hl hE.1
  have hs := h2 rfl
  obtain ⟨-, hK⟩ := hE
  simp only [Tma.EvK, hs, Tma.Poll] at hK
  rcases hK with ⟨ok', hk⟩ | ⟨f, hk⟩
  · simp only [Kind.wait.injEq] at hk
    obtain ⟨hl', -⟩ := hk
    obtain ⟨rfl, -⟩ := Tma.loc_fam (hl'.trans (Tma.lastW_loc hp))
    have hpro : Tma.ProSite d.site := by rw [hs]; exact ⟨rfl, by simp, by simp⟩
    have hP := lane5_okPolls hp hX hFw hw (X.tr g).length (loc L g .lastStoreDone)
    rw [List.take_length, (Tma.core_pro hpro).mp hR _ (by simp), hs] at hP
    refine ⟨hon, ?_, ?_⟩
    · have h0 := Tma.tcnt_pro1 (g := g) hp
      simp only [Tma.Site.pro] at hP
      simp only [loc] at hP h0
      omega
    · rw [ht, Tma.place_pro hpro, hs]
      simp [Tma.Site.ord, lastWait, tmaOrg, tmaLastW]
  · cases hk

/-- **The TMA lane at its wait on `coordReady j`** (pc 2234): it has a `TmaOn` event, waits for
a use below the CTA's uses of the slot, and is no earlier than `crWaitT` of that use's block. -/
theorem tma_crWait {c p : Nat} {j : Fin 4} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2234, .wait (mbarLoc L c (.coordReady j)) p ok acq sc⟩) :
    (∃ k e, X.get (g, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ TmaOn L g e.pc) ∧
    okPolls (mbarLoc L c (.coordReady j)) (X.tr g) < ringUses 4 j.val (blocksOf P L c) ∧
    crWaitT (4 * okPolls (mbarLoc L c (.coordReady j)) (X.tr g) + j.val) ≤
      V5.Progress.threadTime (timed P L) X g := by
  obtain ⟨d, hE, hl, hw, hon, hwd, hR, ht⟩ :=
    tma_wait_end hp hX hFw hn (fun _ h => by cases h) ⟨by simp, by simp⟩
  obtain ⟨-, -, h3, -⟩ := site_pc hl hE.1
  have hs := h3 rfl
  have hlp : d.site.inLoop = true := by rw [hs]; rfl
  obtain ⟨⟨-, -, -, hrR, -, -, hslot, -, -, -⟩, hcnt⟩ := (Tma.core_loop hlp).mp hR
  have hrd := tma_rounds_of (by rw [hs]; simp) (by rw [hs]; simp) hwd
  obtain ⟨-, hK⟩ := hE
  simp only [Tma.EvK, hs, Tma.Poll] at hK
  rcases hK with ⟨ok', hk⟩ | ⟨f, hk⟩
  · simp only [Kind.wait.injEq] at hk
    obtain ⟨hl', -⟩ := hk
    obtain ⟨rfl, hj⟩ :=
      Tma.loc_fam (hl'.trans ((Tma.ready_of hslot).trans (Tma.ready_loc hp (slot4 d.cnt.toNat))))
    cases MbarFam.coordReady.inj hj
    have hP := lane5_okPolls hp hX hFw hw (X.tr g).length
      (loc L g (.coordReady (slot4 d.cnt.toNat)))
    rw [List.take_length, hcnt _ (by simp), Tma.tcnt_ready hp] at hP
    simp only [loc] at hP
    rw [hP, ht, Tma.place_loop hlp, ← hrd]
    refine ⟨hon, ?_, ?_⟩ <;>
      simp only [hs, Tma.useAt, ringUses, Tma.ind, slot4, Tma.Site.idx, Tma.Site.stage,
        Tma.Site.rdN, Tma.Site.gN, crWaitT, frame, loopBase, stride, tmaOff, tmaCw, tmaBlk0,
        tmaOrg] <;>
      split_ifs <;> omega
  · cases hk

/-- **The TMA lane at its wait on `rawFree j`** (pc 2245): it has a `TmaOn` event, waits for a
use below the CTA's uses of the slot, and is no earlier than `rfWait` of that use's block. -/
theorem tma_rfWait {c p : Nat} {j : Fin 2} {ok acq : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2245, .wait (mbarLoc L c (.rawFree j)) p ok acq sc⟩) :
    (∃ k e, X.get (g, k) = some e ∧ (∀ f, e.kind ≠ .ub f) ∧ TmaOn L g e.pc) ∧
    okPolls (mbarLoc L c (.rawFree j)) (X.tr g) < ringUses 2 j.val (blocksOf P L c) ∧
    rfWait (2 * okPolls (mbarLoc L c (.rawFree j)) (X.tr g) + j.val) ≤
      V5.Progress.threadTime (timed P L) X g := by
  obtain ⟨d, hE, hl, hw, hon, hwd, hR, ht⟩ :=
    tma_wait_end hp hX hFw hn (fun _ h => by cases h) ⟨by simp, by simp⟩
  obtain ⟨-, -, -, h4⟩ := site_pc hl hE.1
  have hs := h4 rfl
  have hlp : d.site.inLoop = true := by rw [hs]; rfl
  obtain ⟨⟨-, -, -, hrR, -, hbuf, -, -, -, -⟩, hcnt⟩ := (Tma.core_loop hlp).mp hR
  have hrd := tma_rounds_of (by rw [hs]; simp) (by rw [hs]; simp) hwd
  obtain ⟨-, hK⟩ := hE
  simp only [Tma.EvK, hs, Tma.Poll] at hK
  rcases hK with ⟨ok', hk⟩ | ⟨f, hk⟩
  · simp only [Kind.wait.injEq] at hk
    obtain ⟨hl', -⟩ := hk
    obtain ⟨rfl, hj⟩ :=
      Tma.loc_fam (hl'.trans ((Tma.free_of hbuf).trans (Tma.free_loc hp (slot2 d.cnt.toNat))))
    cases MbarFam.rawFree.inj hj
    have hP := lane5_okPolls hp hX hFw hw (X.tr g).length
      (loc L g (.rawFree (slot2 d.cnt.toNat)))
    rw [List.take_length, hcnt _ (by simp), Tma.tcnt_free hp] at hP
    simp only [loc] at hP
    rw [hP, ht, Tma.place_loop hlp, ← hrd]
    refine ⟨hon, ?_, ?_⟩ <;>
      simp only [hs, Tma.useAt, ringUses, Tma.ind, slot2, Tma.Site.idx, Tma.Site.stage,
        Tma.Site.rdN, Tma.Site.gN, rfWait, frame, loopBase, stride, tmaOff, tmaRw, tmaBlk0,
        tmaOrg] <;>
      split_ifs <;> omega
  · cases hk

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The TMA lane's time facts

A lane whose next event is the TMA lane's wait at pc 2205 is a TMA state at the wait
(`tma_state`, `Common/Where.lean`), whose glued time is `qUtccpSlot` (`tma_slot_wait`): the
slot of the MMA lane's commit (`qUtccpSlot`), the TMA part of `QueryTime.slot`.

## The channel table (slots of `Lib/Slots.lean`, the CTA's block count `blocksOf P L c`)

The waits (lane `g` with `VProgress.NextEv … g ⟨pc, .wait (mbarLoc L c f) p ok acq sc⟩`; no other
hypothesis): each gives an event of `g` at a `TmaOn` pc (so `g` is the CTA's `tmaLane`,
`laneOn_eq` with `TmaOne`), the use number `u = okPolls (mbarLoc L c f) (X.tr g)` below the CTA's
uses, and the slot of that use's block below the lane's time.

| channel | waiter (pc) | u bound | time bound |
|---|---|---|---|
| `last_store_done` | `tma_lastWait` (2209) | `u < 1` | `lastWait ≤ t` |
| `valid_coord_ready[j]` | `tma_crWait` (2234) | `u < ringUses 4 j R` | `crWaitT (4 u + j) ≤ t` |
| `raw_free[j]` | `tma_rfWait` (2245) | `u < ringUses 2 j R` | `rfWait (2 u + j) ≤ t` |

The producers (lane `g` that won its CTA's election: `hwin : X.get (g, k0) = some ⟨2165, .elect
(2 ^ 32 - 1) inst (PTX.laneOf L g)⟩`, from a `TmaOn` event by `tma_won_on`; `hc : g / L.block =
c`; with `a = arrivals (mbarLoc L c f) (X.tr g)`):

* `raw_ready[j]` (pc 2305, `N = 2`): early `tma_rrEarly` (`¬ HasUb X`, `a < ringUses 2 j R`):
  `t ≤ rrArr (2 a + j)`; exit `tma_rrExit` (`X.get (g, k) = some ⟨pc, .exit⟩`):
  `ringUses 2 j R ≤ a`.
* `raw_ready[j]` loads (pcs of the 16 gathers, `I = (X.tr g).countP (issuesTo (mbarLoc L c
  (.rawReady j)))`): early `tma_riEarly` (`I < 16 * ringUses 2 j R`): `t ≤ rrArr (2 (I / 16) + j)`;
  exit `tma_riExit`: `16 * ringUses 2 j R ≤ I`.
* `valid_coord_free[j]` (pc 2308, `N = 4`): early `tma_cfEarly`: `t ≤ cfArrT (4 a + j)`; exit
  `tma_cfExit`: `ringUses 4 j R ≤ a`.

All producer facts come from one view of the lane's last state (`tma_end`): the election or a
prologue state (time at most `137`), a block-`r` state at `frame r + tmaOff + x` with its counts
(`Tma.cntAt`), or the CTA barrier or the exit after it with every block's counts
(`tma_exit_full`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y : Nat}

/-- A site of stage 3 (the arrival on `coordFree`) is past the block's 16 gathers. -/
private theorem stage_gN (s : Tma.Site) : s.stage < 3 ∨ s.gN = 16 := by
  cases s <;> simp [Tma.Site.stage, Tma.Site.gN]

/-! ### The view of the winner's last state -/

section
variable {g : Nat}

/-- A state's counts on the role's classes at prefix `i`. -/
private def pc' (X : Execution) (g i : Nat) : Tma.Cnt → Nat :=
  fun c => ((X.tr g).take i).countP (Tma.cls c)

/-- The counts after every block, before the CTA barrier. -/
private abbrev Full (L : Launch) (g : Nat) (n : Tma.Cnt → Nat) (R : Nat) : Prop :=
  ∀ c, c ≠ .ub → n c = Tma.cntAt (Tma.objs L g) 3 R 0 0 0 false c

/-- No undefined behaviour in any prefix. -/
private theorem noUbG (hub : ¬ HasUb X) (i : Nat) : ((X.tr g).take i).countP (cls .ub) = 0 :=
  List.countP_eq_zero.mpr fun f hf hcl => hub (by
    obtain ⟨j, -, hj⟩ := get_lt_of_mem_take hf
    obtain ⟨pc, kd⟩ := f
    cases kd <;> simp [cls] at hcl
    exact ⟨(g, j), pc, _, hj⟩)

variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  {j inst : Nat} (hj : X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩)
include hp hX hFw hj

/-- **The time of a state of the winner from its election on**, plus `δ` when the machine
stops after it. -/
private theorem winner_time_step (hub : ¬ HasUb X) {Q : Nat → Prop} (hpro : ∀ t, t ≤ 137 → Q t)
    (hloop : ∀ i r x (s : Tma.Site), i ≤ (X.tr g).length → r < blocksOf P L (g / L.block) →
      x ≤ 83 → (s.stage < 3 → x ≤ 82) →
      (∀ c, c ≠ .ub → pc' X g i c = Tma.cntAt (Tma.objs L g) 3 r s.stage s.rdN s.gN false c) →
      Q (frame r + tmaOff + x))
    (hend : ∀ i, i ≤ (X.tr g).length → Full L g (pc' X g i) (blocksOf P L (g / L.block)) → False)
    {i δ : Nat} {σ : (thread P L g).D} (hi : i ≤ (X.tr g).length) (hji : j ≤ i) (hδ : δ ≤ 1)
    (hσ : threadStateAt P L X g i = some (some σ))
    (hmv : δ = 1 → ∀ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n) →
      d.site ≠ .rawArrive ∧ d.site ≠ .coordFree) :
    Q (time P L g σ + δ) := by
  rcases Nat.eq_or_lt_of_le hji with rfl | hji
  · obtain ⟨σj, hσj, hJj, hij, hevj, hpcj⟩ := ev_at hp hX hFw hj (fun _ h => by cases h)
    rw [hσj, Option.some.injEq, Option.some.injEq] at hσ
    subst hσ
    obtain ⟨dj, nj, rfl, -, -, hEj, hlj, -⟩ := tma_state hJj hij hevj hpcj
      ⟨show 2162 ≤ 2165 by decide, show 2165 < 2332 by decide⟩
    obtain ⟨hsj, -, -⟩ := Tma.ev_elect hlj hEj
    have h0 : Tma.place dj = 0 := by
      rw [Tma.place_pro (by rw [hsj]; exact ⟨rfl, by simp, by simp⟩), hsj]
      rfl
    apply hpro
    simp only [time, fragTime, wg1Time, tmaTime, Tma.time, h0, idleBase, roleBase]
    omega
  obtain ⟨d, n, rfl, hP, hw, hR⟩ := tma_win_state hp hX hFw hj hji hσ (noUbG hub i)
  have ht : time P L g (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n) = tmaOrg + Tma.place d := by
    simp only [time, fragTime, wg1Time, tmaTime, Tma.time, idleBase, roleBase, tmaOrg]
  rw [ht]
  by_cases hlp : d.site.inLoop = true
  · obtain ⟨⟨-, -, -, hrR, -⟩, hcnt⟩ := (Tma.core_loop hlp).mp hR
    rw [tma_rounds_of (fun h => by rw [h] at hlp; cases hlp)
      (fun h => by rw [h] at hlp; cases hlp) hw] at hrR
    have hpl := Tma.place_loop hlp
    have hx : d.site.idx + δ ≤ 83 ∧ (d.site.stage < 3 → d.site.idx + δ ≤ 82) := by
      rcases Tma.idx_mid d.site with h | h | h
      · exact ⟨by omega, fun _ => by omega⟩
      · have h0 : δ = 0 := by
          by_contra h1
          exact (hmv (by omega) d n rfl).1 h
        simp only [h, h0, Tma.Site.idx, Tma.Site.stage, Tma.Site.rdN, Tma.Site.gN]
        omega
      · have h0 : δ = 0 := by
          by_contra h1
          exact (hmv (by omega) d n rfl).2 h
        simp only [h, h0, Tma.Site.idx, Tma.Site.stage, Tma.Site.rdN, Tma.Site.gN]
        omega
    have heq : tmaOrg + Tma.place d + δ = frame d.cnt.toNat + tmaOff + (d.site.idx + δ) := by
      rw [hpl]
      simp only [frame, tmaOrg, tmaBlk0, loopBase, tmaOff, stride]
      omega
    rw [heq]
    exact hloop i _ _ d.site hi hrR hx.1 hx.2 hcnt
  by_cases hb : d.site = .outBar
  · simp only [Tma.RefCore, hb] at hR
    rw [tma_rounds_of (by rw [hb]; simp) (by rw [hb]; simp) hw] at hR
    exact (hend i hi hR).elim
  by_cases hx : d.site = .exit
  · obtain ⟨i', -, hi', hF⟩ := tma_exit_full hp hX hFw hj hji hi (noUbG hub i) hσ hx
    exact (hend i' (by omega) hF).elim
  · have hpl := Tma.place_pro_le ⟨by simpa using hlp, hx, hb⟩
    exact hpro _ (by simp only [tmaOrg]; omega)

/-- **The winner's last state**: the principle behind the producers' facts. -/
private theorem tma_end (hub : ¬ HasUb X) {Q : Nat → Prop} (hpro : ∀ t, t ≤ 137 → Q t)
    (hloop : ∀ i r x (s : Tma.Site), i ≤ (X.tr g).length → r < blocksOf P L (g / L.block) →
      x ≤ 83 → (s.stage < 3 → x ≤ 82) →
      (∀ c, c ≠ .ub → pc' X g i c = Tma.cntAt (Tma.objs L g) 3 r s.stage s.rdN s.gN false c) →
      Q (frame r + tmaOff + x))
    (hend : ∀ i, i ≤ (X.tr g).length → Full L g (pc' X g i) (blocksOf P L (g / L.block)) → False) :
    Q (V5.Progress.threadTime (timed P L) X g) := by
  have hjl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
  refine time_last (hpro 0 (by omega)) (fun σ hs => ?_) (fun σ f hs hf hn => ?_)
  · simpa using
      winner_time_step hp hX hFw hj hub hpro hloop hend (Nat.le_refl _) hjl.le (Nat.zero_le 1)
      hs (by omega)
  · refine winner_time_step hp hX hFw hj hub hpro hloop hend
      (by omega) (by omega) (Nat.le_refl 1) hs
      fun _ d n hd => ?_
    rw [hd] at hn
    exact ⟨fun h => tma_arr_next (.inl h) hn, fun h => tma_arr_next (.inr h) hn⟩

/-- **The counts behind the winner's exit**: at a prefix every block's. -/
private theorem exit_full {k pc : Nat} (hx : X.get (g, k) = some ⟨pc, .exit⟩) :
    ∃ i, i ≤ (X.tr g).length ∧ Full L g (pc' X g i) (blocksOf P L (g / L.block)) := by
  have hk := Execution.exit_last hX (V5.Frame.lt_of_get hX hx) hx
  have hjl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
  have hjk : j < k := by
    refine Nat.lt_of_le_of_ne (by omega) fun h => ?_
    rw [h, hx] at hj
    cases hj
  obtain ⟨σ, hσ, -, -, hev, -⟩ := ev_at hp hX hFw hx (fun _ h => by cases h)
  have hu : ((X.tr g).take k).countP (cls .ub) = 0 :=
    (state_count hσ .ub).symm.trans (state_ub hX hσ hx)
  obtain ⟨d, n, rfl, hP, -, -⟩ := tma_win_state hp hX hFw hj hjk hσ hu
  have hE : Tma.Ev L g d ⟨pc, .exit⟩ := hev
  obtain ⟨i', -, hi', hF⟩ := tma_exit_full hp hX hFw hj hjk (by omega) hu hσ
    (Tma.ev_exit hP.2 hE rfl)
  exact ⟨i', by omega, hF⟩

/-- The arrivals of the lane on its CTA's objects at prefix `i`. -/
private theorem arr_at (i : Nat) (f : MbarFam) :
    arrivals (MbarRow.loc L g f) ((X.tr g).take i) ≤ arrivals (MbarRow.loc L g f) (X.tr g) ∧
    arrivals (MbarRow.loc L g f) ((X.tr g).take i) = pc' X g i (.arrive (MbarRow.loc L g f)) := by
  obtain ⟨σj, hσj, hJj, hij, hevj, hpcj⟩ := ev_at hp hX hFw hj (fun _ h => by cases h)
  obtain ⟨-, -, -, -, -, -, -, hw⟩ := tma_state hJj hij hevj hpcj
    ⟨show 2162 ≤ 2165 by decide, show 2165 < 2332 by decide⟩
  exact ⟨(List.take_sublist i _).countP_le, lane5_arrivals hp hX hFw hw i _⟩

/-- **The TMA lane short of its uses of `rawReady j` is no later than the arrival slot of its next
use.** -/
theorem tma_rrEarly (hub : ¬ HasUb X) {c : Nat} {s : Fin 2} (hc : g / L.block = c)
    (hlt : arrivals (mbarLoc L c (.rawReady s)) (X.tr g) < ringUses 2 s.val (blocksOf P L c)) :
    V5.Progress.threadTime (timed P L) X g ≤
      rrArr (2 * arrivals (mbarLoc L c (.rawReady s)) (X.tr g) + s.val) := by
  subst hc
  have hs := s.isLt
  refine tma_end (Q := fun t => t ≤ rrArr (2 * arrivals (mbarLoc L (g / L.block) (.rawReady s))
    (X.tr g) + s.val)) hp hX hFw hj hub (fun t ht => ?_) (fun i r x s' hi _ hx h3 hcnt => ?_)
    (fun i hi hF => ?_)
  · simp only [rrArr, frame, loopBase, stride, tmaOff, tmaRa]
    omega
  · obtain ⟨hle, heq⟩ := arr_at hp hX hFw hj i (.rawReady s)
    rw [heq, hcnt _ (by simp), Tma.tcnt_raw hp] at hle
    simp only [MbarRow.loc] at hle
    simp only [Tma.useAt, Tma.ind, ringUses, rrArr, frame, loopBase, stride, tmaOff, tmaRa] at hle ⊢
    split_ifs at hle <;> omega
  · obtain ⟨hle, heq⟩ := arr_at hp hX hFw hj i (.rawReady s)
    rw [heq, hF _ (by simp), Tma.tcnt_raw hp] at hle
    simp only [MbarRow.loc] at hle
    simp only [Tma.useAt, Tma.ind, ringUses] at hle hlt
    omega

/-- **The TMA lane that exited has made all its uses of `rawReady j`.** -/
theorem tma_rrExit {c k pc : Nat} {s : Fin 2} (hc : g / L.block = c)
    (hx : X.get (g, k) = some ⟨pc, .exit⟩) :
    ringUses 2 s.val (blocksOf P L c) ≤ arrivals (mbarLoc L c (.rawReady s)) (X.tr g) := by
  subst hc
  obtain ⟨i, -, hF⟩ := exit_full hp hX hFw hj hx
  obtain ⟨hle, heq⟩ := arr_at hp hX hFw hj i (.rawReady s)
  rw [heq, hF _ (by simp), Tma.tcnt_raw hp] at hle
  simp only [MbarRow.loc] at hle
  simp only [Tma.useAt, Tma.ind, ringUses] at hle ⊢
  omega

/-- **The TMA lane short of its uses of `coordFree j` is no later than the arrival slot of its
next use.** -/
theorem tma_cfEarly (hub : ¬ HasUb X) {c : Nat} {s : Fin 4} (hc : g / L.block = c)
    (hlt : arrivals (mbarLoc L c (.coordFree s)) (X.tr g) < ringUses 4 s.val (blocksOf P L c)) :
    V5.Progress.threadTime (timed P L) X g ≤
      cfArrT (4 * arrivals (mbarLoc L c (.coordFree s)) (X.tr g) + s.val) := by
  subst hc
  have hs := s.isLt
  refine tma_end (Q := fun t => t ≤ cfArrT (4 * arrivals (mbarLoc L (g / L.block) (.coordFree s))
    (X.tr g) + s.val)) hp hX hFw hj hub (fun t ht => ?_) (fun i r x s' hi _ hx _ hcnt => ?_)
    (fun i hi hF => ?_)
  · simp only [cfArrT, frame, loopBase, stride, tmaOff, tmaCf]
    omega
  · obtain ⟨hle, heq⟩ := arr_at hp hX hFw hj i (.coordFree s)
    rw [heq, hcnt _ (by simp), Tma.tcnt_cfree hp] at hle
    simp only [MbarRow.loc] at hle
    simp only [ringUses, cfArrT, frame, loopBase, stride, tmaOff, tmaCf] at hle ⊢
    omega
  · obtain ⟨hle, heq⟩ := arr_at hp hX hFw hj i (.coordFree s)
    rw [heq, hF _ (by simp), Tma.tcnt_cfree hp] at hle
    simp only [MbarRow.loc] at hle
    simp only [ringUses] at hle hlt
    omega

/-- **The TMA lane that exited has made all its uses of `coordFree j`.** -/
theorem tma_cfExit {c k pc : Nat} {s : Fin 4} (hc : g / L.block = c)
    (hx : X.get (g, k) = some ⟨pc, .exit⟩) :
    ringUses 4 s.val (blocksOf P L c) ≤ arrivals (mbarLoc L c (.coordFree s)) (X.tr g) := by
  subst hc
  obtain ⟨i, -, hF⟩ := exit_full hp hX hFw hj hx
  obtain ⟨hle, heq⟩ := arr_at hp hX hFw hj i (.coordFree s)
  rw [heq, hF _ (by simp), Tma.tcnt_cfree hp] at hle
  simp only [MbarRow.loc] at hle ⊢
  exact hle

/-- The lane's tensor loads on its CTA's objects at prefix `i`. -/
private theorem iss_at (i : Nat) (f : MbarFam) :
    ((X.tr g).take i).countP (issuesTo (MbarRow.loc L g f)) ≤
      (X.tr g).countP (issuesTo (MbarRow.loc L g f)) ∧
    ((X.tr g).take i).countP (issuesTo (MbarRow.loc L g f)) =
      pc' X g i (.gather (MbarRow.loc L g f)) := by
  obtain ⟨σj, hσj, hJj, hij, hevj, hpcj⟩ := ev_at hp hX hFw hj (fun _ h => by cases h)
  obtain ⟨-, -, -, -, -, -, -, hw⟩ := tma_state hJj hij hevj hpcj
    ⟨show 2162 ≤ 2165 by decide, show 2165 < 2332 by decide⟩
  exact ⟨(List.take_sublist i _).countP_le, lane5_issues hp hX hFw hw i _⟩

/-- **The TMA lane short of its loads on `rawReady j`** is no later than the arrival slot of the
block of its next load: with `I` loads made, block `2 (I / 16) + j`. -/
theorem tma_riEarly (hub : ¬ HasUb X) {c : Nat} {s : Fin 2} (hc : g / L.block = c)
    (hlt : (X.tr g).countP (issuesTo (mbarLoc L c (.rawReady s))) <
      16 * ringUses 2 s.val (blocksOf P L c)) :
    V5.Progress.threadTime (timed P L) X g ≤
      rrArr (2 * ((X.tr g).countP (issuesTo (mbarLoc L c (.rawReady s))) / 16) + s.val) := by
  subst hc
  have hs := s.isLt
  refine tma_end (Q := fun t => t ≤ rrArr (2 * ((X.tr g).countP
    (issuesTo (mbarLoc L (g / L.block) (.rawReady s))) / 16) + s.val)) hp hX hFw hj hub
    (fun t ht => ?_) (fun i r x s' hi _ hx h3 hcnt => ?_) (fun i hi hF => ?_)
  · simp only [rrArr, frame, loopBase, stride, tmaOff, tmaRa]
    omega
  · obtain ⟨hle, heq⟩ := iss_at hp hX hFw hj i (.rawReady s)
    rw [heq, hcnt _ (by simp), Tma.tcnt_gather hp] at hle
    simp only [MbarRow.loc] at hle
    have hg := stage_gN s'
    simp only [Tma.ind, ringUses, rrArr, frame, loopBase, stride, tmaOff, tmaRa] at hle ⊢
    split_ifs at hle <;> omega
  · obtain ⟨hle, heq⟩ := iss_at hp hX hFw hj i (.rawReady s)
    rw [heq, hF _ (by simp), Tma.tcnt_gather hp] at hle
    simp only [MbarRow.loc] at hle
    simp only [Tma.ind, ringUses] at hle hlt
    split_ifs at hle <;> omega

/-- **The TMA lane that exited has made all its loads on `rawReady j`** (16 per use). -/
theorem tma_riExit {c k pc : Nat} {s : Fin 2} (hc : g / L.block = c)
    (hx : X.get (g, k) = some ⟨pc, .exit⟩) :
    16 * ringUses 2 s.val (blocksOf P L c) ≤
      (X.tr g).countP (issuesTo (mbarLoc L c (.rawReady s))) := by
  subst hc
  obtain ⟨i, -, hF⟩ := exit_full hp hX hFw hj hx
  obtain ⟨hle, heq⟩ := iss_at hp hX hFw hj i (.rawReady s)
  rw [heq, hF _ (by simp), Tma.tcnt_gather hp] at hle
  simp only [MbarRow.loc] at hle
  simp only [Tma.ind] at hle
  split_ifs at hle <;> omega

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The TMA lane's counts the channels take

For a lane `y` of warp 5 in CTA `c` (the CTA's TMA lane; a lane that lost the election makes none
of these events): its arrival on `rawReady s` follows more successful polls of `rawFree s` than
its earlier arrivals on `rawReady s` (`tma_rawArr`), its gather on `rawReady s` more than a
sixteenth of its earlier gathers on it (`tma_rawIss`), and its arrival on `coordFree s` more
successful polls of `coordReady s` than its earlier arrivals on `coordFree s` (`tma_coordArr`):
block `r` uses slot `r % 2` of the tile and `r % 4` of the ring, after its two polls and before
its arrivals, and gathers sixteen times. These are `RawInputs.{tmaArr,tmaIss}`
(`Protocol/Raw/Observe.lean`) and `CoordInputs.tmaArr` (`Protocol/Coord/Observe.lean`) for the
CTA's TMA thread, a lane of warp 5 of the CTA. A TMA lane waiting at 2205 is no earlier than the
slot of `bar_q_utccp` (`tma_query_slot`: `QueryTime.tmaSlot`, `Protocol/Query/Lag.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {y i : Nat}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hw : warp L y = 5)
include hp hX hFw hw

/-- A synchronizing event of the lane is fired from a TMA state of the loop with the reference
counts at the lane's prefix. -/
private theorem tma_sync_at {e : Event} (he : X.get (y, i) = some e) (hk : PollCommit e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d, Tma.RefCore L y d (fun c => ((X.tr y).take i).countP (Tma.cls c)) ∧ Tma.Ev L y d e ∧
      ∀ j, d.site ≠ .leave j := by
  have hin := lane5_inRole hp hX hFw hw he hk
  simp only [Tma.inRole, decide_eq_true_eq] at hin
  obtain ⟨d, hR, -, hev, hl, -⟩ := tma_at hp hX hFw he hub ⟨by omega, by omega⟩
  exact ⟨d, hR (lane5_take_noUb hX he), hev, hl⟩

/-- **The TMA lane's arrival on `rawReady s`** follows more successful polls of `rawFree s` than
its earlier arrivals on `rawReady s`. -/
theorem tma_rawArr {c pc tx cnt : Nat} {s : Fin 2} {rel : Bool} {sc : MbarScope}
    (hc : y / L.block = c)
    (he : X.get (y, i) = some ⟨pc, .arrive (mbarLoc L c (.rawReady s)) tx cnt rel sc⟩) :
    arrivals (mbarLoc L c (.rawReady s)) ((X.tr y).take i) <
      okPolls (mbarLoc L c (.rawFree s)) ((X.tr y).take i) := by
  subst hc
  obtain ⟨d, hR, hev, hl⟩ := tma_sync_at hp hX hFw hw he
    (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩))) (fun _ h => by cases h)
  have hP := lane5_okPolls hp hX hFw hw i
  have hA := lane5_arrivals hp hX hFw hw i
  rcases Tma.ev_arrive hl hev rfl with hs | hs
  · obtain ⟨⟨-, -, -, -, -, hbuf, -, -, -, -⟩, hn⟩ := (Tma.core_loop (by rw [hs]; rfl)).mp hR
    obtain ⟨-, hK⟩ := hev
    simp only [Tma.EvK, hs, Kind.arrive.injEq] at hK
    have hl' : loc L y (.rawReady s) = loc L y (.rawReady (slot2 d.cnt.toNat)) :=
      hK.1.trans ((Tma.raw_of hbuf).trans (Tma.raw_loc hp (slot2 d.cnt.toNat)))
    have hs' : s = slot2 d.cnt.toNat := by
      have := (Tma.loc_eq_iff.mp hl')
      cases this
      rfl
    show arrivals (loc L y (.rawReady s)) _ < okPolls (loc L y (.rawFree s)) _
    rw [hA, hP, hn _ (by simp), hn _ (by simp), Tma.tcnt_raw hp, Tma.tcnt_free hp, hs']
    simp [Tma.useAt, Tma.ind, hs, Tma.Site.stage, slot2]
  · obtain ⟨⟨-, -, -, -, -, -, hslot, -, -, -⟩, -⟩ := (Tma.core_loop (by rw [hs]; rfl)).mp hR
    obtain ⟨-, hK⟩ := hev
    simp only [Tma.EvK, hs, Kind.arrive.injEq] at hK
    have hl' : loc L y (.rawReady s) = loc L y (.coordFree (slot4 d.cnt.toNat)) :=
      hK.1.trans ((Tma.cfree_of hslot).trans (Tma.cfree_loc hp (slot4 d.cnt.toNat)))
    nomatch Tma.loc_eq_iff.mp hl'

/-- **The TMA lane's gather on `rawReady s`** follows more than a sixteenth of its earlier gathers
on `rawReady s` successful polls of `rawFree s`. -/
theorem tma_rawIss {c pc al : Nat} {s : Fin 2} {sp : TensorCopy.Spec} (hc : y / L.block = c)
    (he : X.get (y, i) = some ⟨pc, .tensorIssue al sp⟩)
    (hm : sp.mbar = mbarLoc L c (.rawReady s)) :
    ((X.tr y).take i).countP (issuesTo (mbarLoc L c (.rawReady s))) <
      16 * okPolls (mbarLoc L c (.rawFree s)) ((X.tr y).take i) := by
  subst hc
  obtain ⟨d, hR, hev, hl⟩ := tma_sync_at hp hX hFw hw he
    (.inr (.inr (.inl ⟨_, _, rfl⟩))) (fun _ h => by cases h)
  have hP := lane5_okPolls hp hX hFw hw i
  have hI := lane5_issues hp hX hFw hw i
  obtain ⟨k, hs⟩ := Tma.ev_gather hl hev rfl
  obtain ⟨⟨-, -, -, -, -, hbuf, -, -, -, -⟩, hn⟩ := (Tma.core_loop (by rw [hs]; rfl)).mp hR
  obtain ⟨-, hK⟩ := hev
  simp only [Tma.EvK, hs] at hK
  obtain ⟨a, s', hK, hmb⟩ | ⟨f, hK⟩ := hK
  · simp only [Kind.tensorIssue.injEq] at hK
    obtain ⟨-, rfl⟩ := hK
    have hl' : loc L y (.rawReady s) = loc L y (.rawReady (slot2 d.cnt.toNat)) :=
      hm.symm.trans (hmb.trans ((Tma.raw_of hbuf).trans (Tma.raw_loc hp (slot2 d.cnt.toNat))))
    have hs' : s = slot2 d.cnt.toNat := by
      have := (Tma.loc_eq_iff.mp hl')
      cases this
      rfl
    show ((X.tr y).take i).countP (issuesTo (loc L y (.rawReady s))) <
      16 * okPolls (loc L y (.rawFree s)) _
    rw [hI, hP, hn _ (by simp), hn _ (by simp), Tma.tcnt_gather hp, Tma.tcnt_free hp, hs']
    have hk := k.isLt
    simp [Tma.useAt, Tma.ind, hs, Tma.Site.stage, Tma.Site.gN, slot2]
    omega
  · cases hK

/-- **The TMA lane's arrival on `coordFree s`** follows more successful polls of `coordReady s`
than its earlier arrivals on `coordFree s`. -/
theorem tma_coordArr {c pc : Nat} {s : Fin 4} {sc : MbarScope} (hc : y / L.block = c)
    (he : X.get (y, i) = some ⟨pc, .arrive (mbarLoc L c (.coordFree s)) 0 1 true sc⟩) :
    arrivals (mbarLoc L c (.coordFree s)) ((X.tr y).take i) <
      okPolls (mbarLoc L c (.coordReady s)) ((X.tr y).take i) := by
  subst hc
  obtain ⟨d, hR, hev, hl⟩ := tma_sync_at hp hX hFw hw he
    (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩))) (fun _ h => by cases h)
  have hP := lane5_okPolls hp hX hFw hw i
  have hA := lane5_arrivals hp hX hFw hw i
  rcases Tma.ev_arrive hl hev rfl with hs | hs
  · obtain ⟨⟨-, -, -, -, -, hbuf, -, -, -, -⟩, -⟩ := (Tma.core_loop (by rw [hs]; rfl)).mp hR
    obtain ⟨-, hK⟩ := hev
    simp only [Tma.EvK, hs, Kind.arrive.injEq] at hK
    have hl' : loc L y (.coordFree s) = loc L y (.rawReady (slot2 d.cnt.toNat)) :=
      hK.1.trans ((Tma.raw_of hbuf).trans (Tma.raw_loc hp (slot2 d.cnt.toNat)))
    nomatch Tma.loc_eq_iff.mp hl'
  · obtain ⟨⟨-, -, -, -, -, -, hslot, -, -, -⟩, hn⟩ := (Tma.core_loop (by rw [hs]; rfl)).mp hR
    obtain ⟨-, hK⟩ := hev
    simp only [Tma.EvK, hs, Kind.arrive.injEq] at hK
    have hl' : loc L y (.coordFree s) = loc L y (.coordFree (slot4 d.cnt.toNat)) :=
      hK.1.trans ((Tma.cfree_of hslot).trans (Tma.cfree_loc hp (slot4 d.cnt.toNat)))
    have hs' : s = slot4 d.cnt.toNat := by
      have := (Tma.loc_eq_iff.mp hl')
      cases this
      rfl
    show arrivals (loc L y (.coordFree s)) _ < okPolls (loc L y (.coordReady s)) _
    rw [hA, hP, hn _ (by simp), hn _ (by simp), Tma.tcnt_cfree hp, Tma.tcnt_ready hp, hs']
    simp [Tma.useAt, Tma.ind, hs, Tma.Site.stage, slot4]
end

/-- **`QueryTime.tmaSlot`**: the TMA lane at its wait on `bar_q_utccp` is no earlier than the
slot. -/
theorem tma_query_slot (hp : Pre P L m) (hFw : Follow P L X) {g c p : Nat} {ok acq : Bool}
    {sc : MbarScope} (_hat : MbarRow.TmaAt L g 2205)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2205, .wait (mbarLoc L c .qUtccp) p ok acq sc⟩) :
    qUtccpSlot ≤ V5.Progress.threadTime (timed P L) X g :=
  (tma_slot_wait hp hFw hn).ge

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The TMA warp's gathers: their shared destinations

`tma_gather_dst`: a byte a gather of the TMA lane writes lies in the 2304 bytes at
`131072 + 36864 b + 2304 q` of the lane's CTA (raw tile `b`, gather `q`), so in the raw region
`raw b` (`tma_gather_raw`). The gather's destination and box are `Tma.gather_dst`; its state is
`tma_gather_at` (`Common/TmaLen.lean`). A gather reads global memory (`tensor_readLoc_global`).
`tma_gatherUse`: the gather (past the election) is gather `q` of use `u` of its tile `b`, on
`rawReady b`, after
`16 u + q` loads on it and `u + 1` successful polls of `rawFree b` (the reference counts at the
gather's state, `Tma.tcnt_gather`, `Tma.tcnt_free`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The box of a TMA gather: raw tile `b`, gather `q`, unswizzled, 2304 bytes, through a cache
map (`Tma.gather_dst`, at the gather's state `tma_gather_at`). -/
private theorem gather_spec (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.TmaAt L g e.pc) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) :
    ∃ b < 2, ∃ q < 16,
      s.sharedBase = ⟨.shared, g / L.block, L.sharedBase + (36864 * b + (131072 + 2304 * q))⟩ ∧
      s.descriptor.swizzle = .none ∧ TensorTile.rows s.descriptor.box *
        (TensorTile.count s.descriptor.box 0 * s.descriptor.format.bytes) = 2304 ∧
      ∃ d0, s.descriptor = TensorMode.fourRows.transfer d0 ∧ KvMap P ⟨s.outer, d0⟩ := by
  have hub : ∀ f, e.kind ≠ .ub f := by intro f h; rw [hk] at h; cases h
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, -, -, ⟨hpc, hE⟩, hl', -⟩ := tma_at hp hX hFw he hub hr
  obtain ⟨i, hs⟩ := Tma.ev_gather hl' ⟨hpc, hE⟩ hk
  have hpcR : 2165 < e.pc ∧ e.pc < 2332 := by
    rw [hpc, hs]
    exact (by decide : ∀ i : Fin 16, 2165 < (Tma.Site.gather i).pc ∧
      (Tma.Site.gather i).pc < 2332) i
  obtain ⟨d', t, ins, o, q, hat', hs', hc, hf, hmain, hL, -⟩ := tma_gather_at hp hX hFw he hpcR hk
  obtain ⟨-, -, -, -, -, hbuf, -⟩ := hL
  obtain ⟨h1, h2, h3, d0, h4, h5⟩ :=
    Tma.gather_dst hp hat' hs' hc hf hmain (Nat.mod_lt d'.cnt.toNat (by decide)) hbuf hk
  exact ⟨_, Nat.mod_lt d'.cnt.toNat (by decide), q.val, q.isLt, h1, h2, h3, d0, h4, h5.kvMap⟩

/-- **The destination of a TMA gather**: byte `(x, y, j)` of a tensor load of the TMA lane lies in
the 2304 bytes of gather `q` of raw tile `b` of the lane's CTA. -/
theorem tma_gather_dst (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.TmaAt L g e.pc) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) {x y j : Nat} {l : Loc}
    (hl : TensorCopy.writeLoc s x y j = some l) :
    ∃ b < 2, ∃ q < 16, l.space = .shared ∧ l.cta = g / L.block ∧
      L.sharedBase + (131072 + 36864 * b + 2304 * q) ≤ l.addr ∧
      l.addr < L.sharedBase + (131072 + 36864 * b + 2304 * q) + 2304 := by
  obtain ⟨b, hb, q, hq, hsb, hsw, hsz, -⟩ := gather_spec hp hX hFw he hat hk
  obtain ⟨h1, h2, h3, h4⟩ := TensorCopy.writeLoc_none hsw hl
  rw [hsz, hsb] at h4
  rw [hsb] at h1 h2 h3
  refine ⟨b, hb, q, hq, h1, h2, ?_, ?_⟩ <;> simp only at h3 h4 <;> omega

/-- **A TMA gather reads through a cache map**: its descriptor is the four-row form of the main
cache's map or, with the extra cache on, the extra cache's (`Pre.mapKVBind`,
`Pre.mapExtraKvBind`). -/
theorem tma_gather_map (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.TmaAt L g e.pc) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) :
    ∃ d0, s.descriptor = TensorMode.fourRows.transfer d0 ∧ KvMap P ⟨s.outer, d0⟩ := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := gather_spec hp hX hFw he hat hk
  exact h

/-- **A TMA gather writes its raw tile**: every byte a tensor load of the TMA lane writes lies in
`raw b` of the lane's CTA for some `b`. -/
theorem tma_gather_raw (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.TmaAt L g e.pc) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) {x y j : Nat} {l : Loc}
    (hl : TensorCopy.writeLoc s x y j = some l) :
    ∃ b : Fin 2, MemRow.LocIn L (g / L.block) (.raw b) l := by
  obtain ⟨b, hb, q, hq, h1, h2, h3, h4⟩ := tma_gather_dst hp hX hFw he hat hk hl
  refine ⟨⟨b, hb⟩, h1, h2, ?_, ?_⟩ <;> simp only [Region.lo, Region.size] <;> omega

/-- **The use of a TMA gather**: a tensor load of the TMA lane is gather `q` of a use `u` of raw
tile `b`: its barrier is `rawReady b`, its box the 2304 unswizzled bytes of gather `q` of tile
`b`, and the lane has made `16 u + q` earlier loads on `rawReady b` and `u + 1` successful
polls of `rawFree b`. -/
theorem tma_gatherUse (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : MbarRow.TmaAt L g e.pc) {a : Nat} {s : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a s) :
    2165 < e.pc ∧ ∃ b : Fin 2, ∃ q < 16, ∃ u, s.mbar = mbarLoc L (g / L.block) (.rawReady b) ∧
      s.sharedBase = ⟨.shared, g / L.block, L.sharedBase + (36864 * b.val + (131072 + 2304 * q))⟩ ∧
      s.descriptor.swizzle = .none ∧ TensorTile.rows s.descriptor.box *
        (TensorTile.count s.descriptor.box 0 * s.descriptor.format.bytes) = 2304 ∧
      ((X.tr g).take k).countP (issuesTo (mbarLoc L (g / L.block) (.rawReady b))) = 16 * u + q ∧
      okPolls (mbarLoc L (g / L.block) (.rawFree b)) ((X.tr g).take k) = u + 1 := by
  have hub : ∀ f, e.kind ≠ .ub f := by intro f h; rw [hk] at h; cases h
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, -, -, ⟨hpc, hE⟩, hl', hw⟩ := tma_at hp hX hFw he hub hr
  obtain ⟨i, hs⟩ := Tma.ev_gather hl' ⟨hpc, hE⟩ hk
  have hpcR : 2165 < e.pc ∧ e.pc < 2332 := by
    rw [hpc, hs]
    exact (by decide : ∀ i : Fin 16, 2165 < (Tma.Site.gather i).pc ∧
      (Tma.Site.gather i).pc < 2332) i
  obtain ⟨d', t, ins, o, q, hat', hs', hc, hf, hmain, hL, hev, hn⟩ :=
    tma_gather_at hp hX hFw he hpcR hk
  have hL' := hL
  obtain ⟨-, -, -, -, -, hbuf, -⟩ := hL'
  have hb2 := Nat.mod_lt d'.cnt.toNat (by decide : 0 < 2)
  obtain ⟨hsb, hsw, hsz, -⟩ := Tma.gather_dst hp hat' hs' hc hf hmain hb2 hbuf hk
  obtain ⟨-, hK⟩ := hev
  simp only [Tma.EvK, hs'] at hK
  obtain ⟨a', s', hK, hmb⟩ | ⟨f, hK⟩ := hK
  · rw [hk] at hK
    simp only [Kind.tensorIssue.injEq] at hK
    obtain ⟨-, rfl⟩ := hK
    refine ⟨hpcR.1, MbarRow.slot2 d'.cnt.toNat, q.val, q.isLt,
      ringUses 2 (MbarRow.slot2 d'.cnt.toNat) d'.cnt.toNat,
      hmb.trans ((Tma.raw_of hbuf).trans (Tma.raw_loc hp (MbarRow.slot2 d'.cnt.toNat))), hsb, hsw,
      hsz, ?_, ?_⟩
    · show ((X.tr g).take k).countP
        (issuesTo (MbarRow.loc L g (.rawReady (MbarRow.slot2 d'.cnt.toNat)))) = _
      rw [lane5_issues hp hX hFw hw, hn _ (by simp), Tma.tcnt_gather hp]
      simp [Tma.ind, hs', Tma.Site.gN, MbarRow.slot2]
    · show okPolls (MbarRow.loc L g (.rawFree (MbarRow.slot2 d'.cnt.toNat))) _ = _
      rw [lane5_okPolls hp hX hFw hw, hn _ (by simp), Tma.tcnt_free hp]
      simp [Tma.useAt, Tma.ind, hs', Tma.Site.stage, MbarRow.slot2]
  · rw [hk] at hK
    cases hK

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The block and the map of a TMA gather

A gather `q` of the TMA lane is in a block `r`: it is made after `64 r + 8 + 4 q` (`64 r + 64` for
gather 15) coordinate reads of the lane, and its descriptor is the main cache's four-row map when
`r` is below the main cache's blocks `numOrigBlocks (topkLen)` and the extra cache's from then on
(`tma_gatherBlk`). With `tma_rdBlock` (`Tma/Export/Use.lean`) it ties the gather to the block of
the coordinate reads it takes its rows from. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- The four-row transfer of a cache map is the gather's map. -/
private theorem gather_map_main {o : Nat} {d0 : TensorDescriptor.Descriptor o}
    {desc : TensorDescriptor.Descriptor o} (hd : desc = TensorMode.fourRows.transfer d0)
    (h : (⟨o, d0⟩ : Σ n, TensorDescriptor.Descriptor n) =
      ⟨1, mapKv P.kvBase P.numBlocks P.blockStride P.kvClass⟩) :
    (⟨o, desc⟩ : Σ n, TensorDescriptor.Descriptor n) = gatherMap P false := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
  subst h1
  obtain rfl := eq_of_heq h2
  simp [hd, gatherMap, mapKv]

private theorem gather_map_extra {o : Nat} {d0 : TensorDescriptor.Descriptor o}
    {desc : TensorDescriptor.Descriptor o} (hd : desc = TensorMode.fourRows.transfer d0)
    (h : (⟨o, d0⟩ : Σ n, TensorDescriptor.Descriptor n) =
      ⟨1, mapExtraKv P.extraKvBase P.extraNumBlocks P.extraBlockStride P.extraKvClass⟩) :
    (⟨o, desc⟩ : Σ n, TensorDescriptor.Descriptor n) = gatherMap P true := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
  subst h1
  obtain rfl := eq_of_heq h2
  simp [hd, gatherMap, mapExtraKv]

/-- **The block and the map of a TMA gather.** -/
theorem tma_gatherBlk (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hat : MbarRow.TmaAt L g e.pc) {a : Nat}
    {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    ∃ q < 16, ∃ r, e.pc = gatherPc q ∧
      ((X.tr g).take k).countP tmaRd = 64 * r + (if q = 15 then 64 else 4 * q + 8) ∧
      (r < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) →
        (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) = gatherMap P false) ∧
      (FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) ≤ r →
        (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) = gatherMap P true) := by
  have hub : ∀ f, e.kind ≠ .ub f := by intro f h; rw [hk] at h; cases h
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d0, -, -, ⟨hpc, hE⟩, hl', -⟩ := tma_at hp hX hFw he hub hr
  obtain ⟨i, hs⟩ := Tma.ev_gather hl' ⟨hpc, hE⟩ hk
  have hpcq : e.pc = gatherPc i.val := by
    rw [hpc, hs]; unfold Tma.Site.pc gatherPc; rfl
  have hpcR : 2165 < e.pc ∧ e.pc < 2332 := by
    rw [hpc, hs]
    exact (by decide : ∀ i : Fin 16, 2165 < (Tma.Site.gather i).pc ∧
      (Tma.Site.gather i).pc < 2332) i
  obtain ⟨d, n, t, ins, o, q, hσ, hat', hs', hc, hf, hmain, hL, hev, hn⟩ :=
    tma_gather_at_n hp hX hFw he hpcR hk
  have hpcq : e.pc = gatherPc q.val := by
    have h1 : e.pc = d.site.pc := hev.1
    rw [h1, hs']; unfold Tma.Site.pc gatherPc; rfl
  obtain ⟨j, hjk, inst, hj⟩ := tma_won hp hX hFw he hub hpcR
  obtain ⟨d2, n2, heq, -, hok⟩ := tma_words hp hX hFw hj hjk hσ
  have h2d : d2 = d := by
    simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at heq
    exact heq.1.symm
  rw [h2d] at hok
  obtain ⟨h0, -⟩ := tma_words_of_ok (by rw [hs']; simp) (by rw [hs']; simp) hok
  have hL' := hL
  obtain ⟨-, -, -, -, -, hbuf, -⟩ := hL'
  have hb2 := Nat.mod_lt d.cnt.toNat (by decide : 0 < 2)
  obtain ⟨-, -, -, d1, hd1, hmap⟩ := Tma.gather_dst hp hat' hs' hc hf hmain hb2 hbuf hk
  have hM := tma_isMain hp h0 hL
  refine ⟨q.val, q.isLt, d.cnt.toNat, hpcq, ?_, fun hlt => ?_, fun hge => ?_⟩
  · have := hn .rd (by simp)
    rw [show Tma.cls .rd = tmaRd from funext Tma.cls_rd] at this
    rw [this]
    simp only [Tma.cntAt, Tma.proCnt, Tma.loopCnt, Bool.false_eq_true, ↓reduceIte, hs',
      Tma.Site.rdN]
    omega
  · rw [hM] at hmap
    simp only [hlt, decide_true] at hmap
    rcases hmap with ⟨-, h⟩ | ⟨h, -⟩
    · exact gather_map_main hd1 h
    · exact absurd h (by decide)
  · rw [hM] at hmap
    have hn' : ¬ d.cnt.toNat < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) := by
      omega
    simp only [hn', decide_false] at hmap
    rcases hmap with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact absurd h (by decide)
    · exact gather_map_extra hd1 h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The block of a gather and its raw tile use

A gather `q` of the TMA lane in block `r` (`64 r + ...` coordinate reads before it, the count
`tma_gatherBlk` names) loads raw tile `slot2 r` on `rawReady` after `16 u + q` earlier loads on it,
`u = ringUses 2 (slot2 r) r` (`tma_gatherBlkUse`): `tma_gatherBlk` and `tma_gatherUse` both come
from the lane's loop counter, which is `r`; this file states them for one gather. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A gather's block, tile and use.** -/
theorem tma_gatherBlkUse (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hat : MbarRow.TmaAt L g e.pc) {a : Nat}
    {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    ∃ q < 16, ∃ r, e.pc = gatherPc q ∧
      ((X.tr g).take k).countP tmaRd = 64 * r + (if q = 15 then 64 else 4 * q + 8) ∧
      s.mbar = mbarLoc L (g / L.block) (.rawReady (MbarRow.slot2 r)) ∧
      s.sharedBase = ⟨.shared, g / L.block, L.sharedBase +
        (36864 * (MbarRow.slot2 r).val + (131072 + 2304 * q))⟩ ∧
      ((X.tr g).take k).countP (issuesTo (mbarLoc L (g / L.block) (.rawReady (MbarRow.slot2 r)))) =
        16 * ringUses 2 (MbarRow.slot2 r) r + q := by
  have hub : ∀ f, e.kind ≠ .ub f := by intro f h; rw [hk] at h; cases h
  obtain ⟨hw5, hr⟩ := hat
  obtain ⟨d0, -, -, ⟨hpc, hE⟩, hl', hw⟩ := tma_at hp hX hFw he hub hr
  obtain ⟨i, hs⟩ := Tma.ev_gather hl' ⟨hpc, hE⟩ hk
  have hpcR : 2165 < e.pc ∧ e.pc < 2332 := by
    rw [hpc, hs]
    exact (by decide : ∀ i : Fin 16, 2165 < (Tma.Site.gather i).pc ∧
      (Tma.Site.gather i).pc < 2332) i
  obtain ⟨d, t, ins, o, q, hat', hs', hc, hf, hmain, hL, hev, hn⟩ :=
    tma_gather_at hp hX hFw he hpcR hk
  have hpcq : e.pc = gatherPc q.val := by
    have h1 : e.pc = d.site.pc := hev.1
    rw [h1, hs']; unfold Tma.Site.pc gatherPc; rfl
  obtain ⟨-, hK⟩ := hev
  simp only [Tma.EvK, hs'] at hK
  obtain ⟨a', s', hK, hmb⟩ | ⟨f, hK⟩ := hK
  · rw [hk] at hK
    simp only [Kind.tensorIssue.injEq] at hK
    obtain ⟨-, rfl⟩ := hK
    obtain ⟨-, -, -, -, -, hbuf, -⟩ := hL
    refine ⟨q.val, q.isLt, d.cnt.toNat, hpcq, ?_, ?_, ?_, ?_⟩
    · have := hn .rd (by simp)
      rw [show Tma.cls .rd = tmaRd from funext Tma.cls_rd] at this
      rw [this]
      simp only [Tma.cntAt, Tma.proCnt, Tma.loopCnt, Bool.false_eq_true, ↓reduceIte, hs',
        Tma.Site.rdN]
      omega
    · exact hmb.trans ((Tma.raw_of hbuf).trans (Tma.raw_loc hp (MbarRow.slot2 d.cnt.toNat)))
    · have hb2 := Nat.mod_lt d.cnt.toNat (by decide : 0 < 2)
      obtain ⟨hsb, -⟩ := Tma.gather_dst hp hat' hs' hc hf hmain hb2 hbuf hk
      exact hsb
    · show ((X.tr g).take k).countP
        (issuesTo (MbarRow.loc L g (.rawReady (MbarRow.slot2 d.cnt.toNat)))) = _
      rw [lane5_issues hp hX hFw hw, hn _ (by simp), Tma.tcnt_gather hp]
      simp [Tma.ind, hs', Tma.Site.gN, MbarRow.slot2]
  · rw [hk] at hK
    cases hK

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The TMA warp's gathers: their coordinate operands

`tma_gather_rows`: a gather of the TMA lane (gather `q`) records the column origin `0` and, as its
four row coordinates, the words of the lane's last load of coordinate quadruple `q` (`coordWords`:
the words of its last four reads at the load's pc), as signed 32-bit coordinates (`wordInt`). The
TMA lane's state keeps the words its loads returned (`Common/TmaCoordInv.lean`); at the gather the
coordinate registers hold them (`Tma.crdWord`), and the gather's operands are those registers. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The coordinate operands of a gather4 load, when the instruction is one. -/
private def gatherForm : Op → Option (List Opnd)
  | .cpTensor _ _ _ _ _ cs _ _ none .fourRows _ => some cs
  | _ => none

/-- **Gather `i`'s code**: a unicast gather4 load whose coordinates are register 691 (the origin,
zero) and the four words of quadruple `i`. -/
private theorem gather_code : ∀ i < 16,
    (kernel.code[gatherPc i]?).bind (fun ins => gatherForm ins.op) =
      some ((691 :: Tma.ldRegs i).map Opnd.reg) := by
  decide +kernel

/-- The coordinate registers are live at their gather. -/
private theorem gather_live :
    ∀ i < 16, ∀ r ∈ 691 :: Tma.ldRegs i, r ∈ Regs.liveBefore (gatherPc i) := by
  decide +kernel

/-- No coordinate register is in the value tables. -/
private theorem keys_none (b : BitVec 64) (d : Tma.D) :
    ∀ r ∈ Tma.crdRegs,
      (Tma.dstVals b ++ Tma.valuesLoop P L d ++ Tma.valuesPre P L g d).lookup r = none ∧
      (Tma.valuesLaunch L g).lookup r = none := by
  intro r hr
  simp only [Tma.crdRegs, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨i, hi, hr⟩ := hr
  interval_cases i <;> simp only [Tma.ldRegs, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
    rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem gatherForm_eq {op : Op} {cs : List Opnd} (h : gatherForm op = some cs) :
    ∃ ca grp dst off map mb moff pol,
      op = .cpTensor ca grp dst off map cs mb moff none .fourRows pol := by
  cases op <;> simp only [gatherForm, reduceCtorEq] at h
  rename_i ca grp dst off map cs' mb moff mc mode pol
  cases mc <;> cases mode <;> simp only [reduceCtorEq, Option.some.injEq] at h
  subst h
  exact ⟨ca, grp, dst, off, map, mb, moff, pol, rfl⟩

/-- The registers `valueOf` takes from the coordinate words. -/
private theorem crd_value (P : Params) (L : Launch) (g : Nat) (d : Tma.D) (k : Fin 16)
    (hs : d.site = .gather k) (j : Fin 4) :
    Tma.valueOf P L g d ((Tma.ldRegs k.val).getD j.val 0) =
      (if k.val < 15 then d.cp else d.cq).list.getD j.val (.pred false) := by
  have hslot : ∀ k : Fin 16, ∀ j : Fin 4,
      Tma.crdSlot ((Tma.ldRegs k.val).getD j.val 0) = some (k.val, j.val) := by decide
  have hmem' : ∀ k : Fin 16, ∀ j : Fin 4, (Tma.ldRegs k.val).getD j.val 0 ∈ Tma.crdRegs := by
    decide
  have hmem := hmem' k j
  have hv : Tma.values P L g d = Tma.dstVals (Tma.rawB L d) ++ Tma.valuesLoop P L d ++
      Tma.valuesPre P L g d := by
    unfold Tma.values
    rw [hs]
  obtain ⟨h1, h2⟩ := keys_none (P := P) (L := L) (g := g) (Tma.rawB L d) d _ hmem
  unfold Tma.valueOf
  rw [hv, h1, h2]
  simp only [Option.getD_none, Tma.crdWord, hslot k j, Tma.crdSrc, hs]
  split_ifs <;> simp_all

/-- No event of a lane's prefix before an event is undefined behaviour. -/
private theorem prefix_noUb (hX : Consistent L kernel Assumptions.all m X) {g k i0 : Nat}
    {e f : Event} (he : X.get (g, k) = some e) (hi : i0 < k) (hf : (X.tr g)[i0]? = some f) :
    ∀ fl, f.kind ≠ .ub fl := by
  intro fl hk
  have h0 := take_noUb_of (g := g)
    (c := fun f : Event => match f.kind with | .ub _ => true | _ => false)
    (fun f hf => by
      obtain ⟨pc', kd⟩ := f
      cases kd <;> first | exact ⟨_, rfl⟩ | simp at hf) hX he
  have hm : f ∈ (X.tr g).take k :=
    List.mem_iff_getElem?.mpr ⟨i0, by rw [List.getElem?_take_of_lt hi]; exact hf⟩
  have := List.countP_eq_zero.mp h0 f hm
  obtain ⟨pc', kd⟩ := f
  simp only at hk
  subst hk
  simp at this

/-- **The coordinates of a TMA gather**: gather `q` of the TMA lane has the column origin `0` and
as its row coordinates the words of the lane's last load of quadruple `q`. -/
theorem tma_gather_rows (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hW : CoordWordsBits L X) {g k pc a : Nat} {s : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue a s⟩) (hat : MbarRow.TmaAt L g pc) :
    ∃ q < 16, pc = gatherPc q ∧ s.origin 0 = 0 ∧ ∃ ys : Fin 4 → Int, s.rows = some ys ∧
      ∀ j : Fin 4, ys j = wordInt ((coordWords X g k q).getD j.val (.pred false)) := by
  have hub : ∀ f, (⟨pc, .tensorIssue a s⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨hw5, hr⟩ := hat
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, -, hE, hl, -⟩ := tma_state hJ hi hev hpc hr
  obtain ⟨q, hs⟩ := Tma.ev_gather hl hE rfl
  have hpcq : pc = gatherPc q.val := by
    have := hE.1
    rw [hs] at this
    exact this
  have hpcR : 2165 < pc ∧ pc < 2332 := by
    rw [hpcq]
    exact (by decide : ∀ i : Fin 16, 2165 < gatherPc i.val ∧ gatherPc i.val < 2332) q
  obtain ⟨j, hjk, inst, hj⟩ := tma_won hp hX hFw he hub hpcR
  have hKl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hreg := tma_region_idx hp hX hFw (fun i d => CoordInv X g i d ∧ CoordW d) hKl hj
    (fun i0 f _ hi hf => prefix_noUb hX he hi hf)
    (fun d => ⟨coordInv_plain (plain_lead d), coordW_plain (plain_lead d)⟩)
    (fun {i0 d a n f} _ _ _ _ hq hg hpcf ha => ⟨coordInv_step hg hpcf hq.1 ha,
      coordW_step hpcf (fun ac bs hk h1 h2 => by
        have hget : X.get (g, i0) = some ⟨f.pc, .rd ac bs⟩ := by
          obtain ⟨pc', kd⟩ := f
          simp only at hk
          subst hk
          exact hg
        obtain ⟨z, hz⟩ := hW hget ⟨hw5, h1, h2⟩
        exact ⟨z, by rw [rdVal_rd hk, hz]; rfl⟩) hq.2 ha⟩) hjk le_rfl hσ
  obtain ⟨d', n', heq, -, hinv, hw⟩ := hreg
  simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq] at heq
  obtain ⟨⟨-, -, -, rfl⟩, -⟩ := heq
  obtain ⟨t, ins, o, hAt, hc, hf⟩ := tma_fired hp hX he hub hσ
  obtain ⟨-, -, -, -, hH⟩ := hAt
  have hpcd : (Tma.sites P L g).pc d = gatherPc q.val := by
    show d.site.pc = _
    rw [hs]
    rfl
  rw [hpcd] at hc hf
  have hform := gather_code q.val q.isLt
  rw [hc, Option.bind_some] at hform
  obtain ⟨ca, grp, dst, off, map, mb, moff, pol, hop⟩ := gatherForm_eq hform
  rw [hop] at hf
  have hcopy := tensorIssueCopy hf rfl
  have h4 : ∀ q < 16, Tma.ldRegs q = [(Tma.ldRegs q).getD 0 0, (Tma.ldRegs q).getD 1 0,
      (Tma.ldRegs q).getD 2 0, (Tma.ldRegs q).getD 3 0] := by decide
  rw [h4 q.val q.isLt] at hcopy
  simp only [List.map_cons, List.map_nil] at hcopy
  -- the registers hold the words
  have hlive : ∀ r ∈ 691 :: Tma.ldRegs q.val, t.regs r = some (Tma.valueOf P L g d r) := by
    intro r hr
    have hmem := mem_factsFrom (live := Tma.tmaLive d.site.pc) (val := Tma.valueOf P L g d)
      (r := r) (by rw [hs]; exact gather_live q.val q.isLt r hr)
    exact holds_mem hH hmem
  have hWd : (if q.val < 15 then d.cp else d.cq).list = coordWords X g k q.val ∧
      ∀ v ∈ (if q.val < 15 then d.cp else d.cq).list, IsW32 v := by
    simp only [CoordInv, hs] at hinv
    simp only [CoordW, hs] at hw
    by_cases h15 : q.val < 15
    · simp only [h15, ↓reduceIte]
      exact ⟨(hinv.1 h15).1, (hw.1 h15).1⟩
    · simp only [h15, ↓reduceIte]
      have h' : q.val = 15 := by have := q.isLt; omega
      rw [h']
      exact ⟨hinv.2 h', hw.2 h'⟩
  have hj : ∀ j : Fin 4, ∃ z, (coordWords X g k q.val).getD j.val (.pred false) = .bits 32 z ∧
      t.regs ((Tma.ldRegs q.val).getD j.val 0) = some (.bits 32 z) := by
    intro j
    have hmem : (Tma.ldRegs q.val).getD j.val 0 ∈ 691 :: Tma.ldRegs q.val := by
      have : ∀ q : Fin 16, ∀ j : Fin 4,
          (Tma.ldRegs q.val).getD j.val 0 ∈ 691 :: Tma.ldRegs q.val := by
        decide
      exact this q j
    have h1 := hlive _ hmem
    rw [crd_value P L g d q hs j, hWd.1] at h1
    have h2 : IsW32 ((coordWords X g k q.val).getD j.val (.pred false)) := by
      rw [← hWd.1]
      apply hWd.2
      fin_cases j <;> simp [Tma.Quad.list]
    obtain ⟨z, hz⟩ := h2
    exact ⟨z, hz, by rw [h1, hz]⟩
  have h691 : t.regs 691 = some (.bits 32 (Word.i32 0)) := by
    have := hlive 691 List.mem_cons_self
    rw [this]
    unfold Tma.valueOf Tma.values
    rw [hs]
    rfl
  obtain ⟨z0, hw0, hr0⟩ := hj 0
  obtain ⟨z1, hw1, hr1⟩ := hj 1
  obtain ⟨z2, hw2, hr2⟩ := hj 2
  obtain ⟨z3, hw3, hr3⟩ := hj 3
  let rows (j : Fin 4) : Int :=
    (BitVec.ofNat 32 (truncBits 32 ([z0, z1, z2, z3].getD j.val 0)).toNat).toInt
  have decodedCoords : s.origin 0 = 0 ∧ s.rows = some rows := by
    change t.regs ((Tma.ldRegs q.val).getD 0 0) = _ at hr0
    change t.regs ((Tma.ldRegs q.val).getD 1 0) = _ at hr1
    change t.regs ((Tma.ldRegs q.val).getD 2 0) = _ at hr2
    change t.regs ((Tma.ldRegs q.val).getD 3 0) = _ at hr3
    have hbits : [Opnd.reg 691, .reg ((Tma.ldRegs q.val).getD 0 0),
        .reg ((Tma.ldRegs q.val).getD 1 0), .reg ((Tma.ldRegs q.val).getD 2 0),
        .reg ((Tma.ldRegs q.val).getD 3 0)].mapM (readBits L g t 32) =
        .ok [0, truncBits 32 z0, truncBits 32 z1, truncBits 32 z2, truncBits 32 z3] := by
      simp only [List.mapM_cons, List.mapM_nil, readBits, readReg, h691, hr0, hr1, hr2, hr3,
        bind, Except.bind, pure, Except.pure]
      rfl
    unfold tensorLoadCopy at hcopy
    simp only [bind, Except.bind, pure, Except.pure, hbits] at hcopy
    repeat' (split at hcopy <;> (try (cases hcopy; done)))
    all_goals
      cases hcopy
      refine ⟨rfl, ?_⟩
      simp only [TensorMode.rowCoordinates, Option.some.injEq]
      funext j
      fin_cases j <;> rfl
  refine ⟨q.val, q.isLt, hpcq, decodedCoords.1, rows, decodedCoords.2, fun j => ?_⟩
  fin_cases j
  · show (BitVec.ofNat 32 (truncBits 32 z0).toNat).toInt =
      wordInt ((coordWords X g k q.val).getD 0 (.pred false))
    have h : (coordWords X g k q.val).getD 0 (.pred false) = .bits 32 z0 := hw0
    rw [h]
    rfl
  · show (BitVec.ofNat 32 (truncBits 32 z1).toNat).toInt =
      wordInt ((coordWords X g k q.val).getD 1 (.pred false))
    have h : (coordWords X g k q.val).getD 1 (.pred false) = .bits 32 z1 := hw1
    rw [h]
    rfl
  · show (BitVec.ofNat 32 (truncBits 32 z2).toNat).toInt =
      wordInt ((coordWords X g k q.val).getD 2 (.pred false))
    have h : (coordWords X g k q.val).getD 2 (.pred false) = .bits 32 z2 := hw2
    rw [h]
    rfl
  · show (BitVec.ofNat 32 (truncBits 32 z3).toNat).toInt =
      wordInt ((coordWords X g k q.val).getD 3 (.pred false))
    have h : (coordWords X g k q.val).getD 3 (.pred false) = .bits 32 z3 := hw3
    rw [h]
    rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The TMA lane's mbarrier row

`mbarRow_tma`: an event of a warp-5 lane at a pc of the TMA code that names an mbarrier is fired
from a TMA state (`tma_at`, `Common/Where.lean`) whose site is one of the role's mbarrier sites,
on the site's object (`Tma/Objs.lean`, `Tma/ObjCnt.lean`); the reference invariant's counts are
the lane's prefix counts of successful polls and arrivals (`lane5_okPolls`, `lane5_arrivals`,
`Common/TmaLane.lean`), which give the ring slots and parities of `TmaUse`: block `r` polls and
arrives on slot `r % 4` of the coordinate ring and `r % 2` of the raw tile. A gather moves 2304
bytes (`tma_gather_bytes`, `Common/TmaLen.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The ring's parity word reads as its parity. -/
private theorem prW_W {q : Nat} (hq : q < 2) :
    (truncBits 32 (Word.andi (Word.zext16 (W q)) 255)).toNat % 2 = q := by
  interval_cases q <;> decide

/-- The tile's flipped parity word reads as the flipped parity. -/
private theorem pfW_W {q : Nat} (hq : q < 2) :
    (truncBits 32 (Word.andi (Word.zext16w (Word.xor16 (W q))) 255)).toNat % 2 =
      (q + 1) % 2 := by
  interval_cases q <;> decide

/-- **Row `MbarRow.Tma`**: every event of a warp-5 lane at a pc of the TMA code that names an
mbarrier is one of `TmaUse`. -/
theorem mbarRow_tma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MbarRow.Tma P L X := by
  intro g k e l _ he hat hm
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [MbarRow.Names] at hm
  obtain ⟨hw, hr⟩ := hat
  obtain ⟨d, hR, -, hev, hl, -⟩ := tma_at hp hX hFw he hub hr
  have hc := hR (lane5_take_noUb hX he)
  have hP := lane5_okPolls hp hX hFw hw k
  have hA := lane5_arrivals hp hX hFw hw k
  obtain ⟨hpc, hk⟩ := hev
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub ⊢
  subst hpc
  tma_state d
  cases s with
  | qWait =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have hl' := hm.trans (Tma.qUtW_loc hp)
      refine .qWait rfl hl' ⟨ok, by rw [hm]; rfl⟩ ?_
      rw [hP, (Tma.core_pro ⟨rfl, by simp, by simp⟩).mp hc _ (by simp), hl']
      exact Tma.tcnt_pro0 hp
    · exact absurd hk (hub f)
  | storeWait =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have hl' := hm.trans (Tma.lastW_loc hp)
      refine .lastWait rfl hl' ⟨ok, by rw [hm]; rfl⟩ ?_
      rw [hP, (Tma.core_pro ⟨rfl, by simp, by simp⟩).mp hc _ (by simp), hl']
      exact Tma.tcnt_pro1 hp
    · exact absurd hk (hub f)
  | coordWait =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -, hpr, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    simp only at hslot hpr hn
    subst hpr
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have hl' : l = loc L g (.coordReady (slot4 cnt.toNat)) :=
        hm.trans ((Tma.ready_of hslot).trans (Tma.ready_loc hp (slot4 cnt.toNat)))
      have h4 : polls4 L g .coordReady ((X.tr g).take k) = cnt.toNat := by
        unfold polls4
        rw [hP, hP, hP, hP, hn _ (by simp), hn _ (by simp), hn _ (by simp), hn _ (by simp),
          Tma.tcnt_ready hp _ _ _ _ 0, Tma.tcnt_ready hp _ _ _ _ 1,
          Tma.tcnt_ready hp _ _ _ _ 2, Tma.tcnt_ready hp _ _ _ _ 3]
        simp [Tma.useAt, Tma.ind, ringUses, Tma.Site.stage]
        omega
      have h1 : okPolls l ((X.tr g).take k) = cnt.toNat / 4 := by
        rw [hP, hn _ (by simp), hl', Tma.tcnt_ready hp _ _ _ _ _]
        simp [Tma.useAt, Tma.ind, ringUses, Tma.Site.stage, slot4]
        omega
      refine .coordWait rfl (by rw [h4]; exact hl') ⟨ok, ?_⟩
      rw [h1, ← hm]
      exact congrArg (fun q => Kind.wait _ q ok true .cta) (prW_W (Nat.mod_lt _ (by decide)))
    · exact absurd hk (hub f)
  | rawWait =>
    obtain ⟨⟨-, -, -, -, -, hbuf, -, hpf, -, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    simp only at hbuf hpf hn
    subst hpf
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have hl' : l = loc L g (.rawFree (slot2 cnt.toNat)) :=
        hm.trans ((Tma.free_of hbuf).trans (Tma.free_loc hp (slot2 cnt.toNat)))
      have h2 : polls2 L g .rawFree ((X.tr g).take k) = cnt.toNat := by
        unfold polls2
        rw [hP, hP, hn _ (by simp), hn _ (by simp), Tma.tcnt_free hp _ _ _ _ 0,
          Tma.tcnt_free hp _ _ _ _ 1]
        simp [Tma.useAt, Tma.ind, ringUses, Tma.Site.stage]
        omega
      have h1 : okPolls l ((X.tr g).take k) = cnt.toNat / 2 := by
        rw [hP, hn _ (by simp), hl', Tma.tcnt_free hp _ _ _ _ _]
        simp [Tma.useAt, Tma.ind, ringUses, Tma.Site.stage, slot2]
        omega
      refine .freeWait rfl (by rw [h2]; exact hl') ⟨ok, ?_⟩
      rw [h1, ← hm]
      exact congrArg (fun q => Kind.wait _ q ok true .cta)
        ((pfW_W (Nat.mod_lt (cnt.toNat / 2) (by decide))).trans (by omega))
    · exact absurd hk (hub f)
  | gather i =>
    obtain ⟨⟨-, -, -, -, -, hbuf, -, -, -, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    simp only at hbuf hn
    rcases hk with ⟨a, s, hk, hmb⟩ | ⟨f, hk⟩
    · subst hk
      simp only [MbarRow.Names] at hm
      have hl' : l = loc L g (.rawReady (slot2 cnt.toNat)) := by
        rw [← hm, hmb]
        exact (Tma.raw_of hbuf).trans (Tma.raw_loc hp (slot2 cnt.toNat))
      have h2 : arrs2 L g .rawReady ((X.tr g).take k) = cnt.toNat := by
        unfold arrs2
        rw [hA, hA, hn _ (by simp), hn _ (by simp), Tma.tcnt_raw hp _ _ _ _ 0,
          Tma.tcnt_raw hp _ _ _ _ 1]
        simp [Tma.useAt, Tma.ind, ringUses, Tma.Site.stage]
        omega
      have hpcR : 2165 < (Tma.Site.gather i).pc ∧ (Tma.Site.gather i).pc < 2332 :=
        (by decide : ∀ i : Fin 16, 2165 < (Tma.Site.gather i).pc ∧ (Tma.Site.gather i).pc < 2332) i
      exact .rawLoad ((by decide : ∀ i : Fin 16, (Tma.Site.gather i).pc ∈ rawLoadPcs) i)
        (by rw [h2]; exact hl')
        ⟨a, s, rfl, hm, tma_gather_bytes hp hX hFw he hpcR rfl⟩
    · exact absurd hk (hub f)
  | rawArrive =>
    obtain ⟨⟨-, -, -, -, -, hbuf, -, -, -, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    simp only at hbuf hn
    simp only [Tma.EvK] at hk
    subst hk
    simp only [MbarRow.Names] at hm
    have hl' : l = loc L g (.rawReady (slot2 cnt.toNat)) :=
      hm.trans ((Tma.raw_of hbuf).trans (Tma.raw_loc hp (slot2 cnt.toNat)))
    have h2 : arrs2 L g .rawReady ((X.tr g).take k) = cnt.toNat := by
      unfold arrs2
      rw [hA, hA, hn _ (by simp), hn _ (by simp), Tma.tcnt_raw hp _ _ _ _ 0,
          Tma.tcnt_raw hp _ _ _ _ 1]
      simp [Tma.useAt, Tma.ind, ringUses, Tma.Site.stage]
      omega
    exact .rawArrive rfl (by rw [h2]; exact hl') (by rw [hm]; rfl)
  | coordFree =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -, -, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    simp only at hslot hn
    simp only [Tma.EvK] at hk
    subst hk
    simp only [MbarRow.Names] at hm
    have hl' : l = loc L g (.coordFree (slot4 cnt.toNat)) :=
      hm.trans ((Tma.cfree_of hslot).trans (Tma.cfree_loc hp (slot4 cnt.toNat)))
    have h4 : arrs4 L g .coordFree ((X.tr g).take k) = cnt.toNat := by
      unfold arrs4
      rw [hA, hA, hA, hA, hn _ (by simp), hn _ (by simp), hn _ (by simp), hn _ (by simp),
        Tma.tcnt_cfree hp _ _ _ _ 0, Tma.tcnt_cfree hp _ _ _ _ 1,
        Tma.tcnt_cfree hp _ _ _ _ 2, Tma.tcnt_cfree hp _ _ _ _ 3]
      simp [ringUses]
      omega
    exact .coordFree rfl (by rw [h4]; exact hl') (by rw [hm]; rfl)
  | leave i => exact absurd rfl (hl i)
  | elect =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | loadTopk | loadExtra =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | coord0 _ | coord1 _ | coord2 _ | coord3 _ =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | outBar | exit =>
    simp only [Tma.EvK] at hk
    subst hk
    simp [MbarRow.Names] at hm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The TMA warp's memory accesses

`memRow_tma` (`MemRow.Tma`): from the shape table (`Tma/Ev.lean`, through `tma_at`), case by
site. A coordinate read of quadruple `q`, element `j`, reads the word at the quadruples' base
plus `coordOff q + 4 j`; in a block state the slot word is `W s` with `s < 4` (`LoopOk`), so the
base is the workspace byte `256 s` and the read is the workspace's `221728 + 256 s + 16 q + 4 j`
(`Tma.crd_loc`). `tma_mem_noMbar`: every memory access of the lane is a non-coherent read or ends
below the mbarriers. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A memory event is no undefined behaviour. -/
private theorem memEvent_ub {e : Event} (hm : MemRow.MemEvent e) : ∀ f, e.kind ≠ .ub f := by
  rcases hm with ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, o, n, h⟩ <;> intro f hf <;>
    rw [h] at hf <;> cases hf

/-- A coordinate read of the table, at a slot below 4, is a read of `TmaRd`. -/
private theorem crd_rd (hp : Pre P L m) {g : Nat} {d : Tma.D} {b j : Nat} (hb : b < 4)
    (hj : j < 4) (hs : d.slot = W b) (q : Fin 16) {e : Event} (hm : MemRow.MemEvent e)
    (h : RdAt L g (Tma.crdB L d) (Tma.coordOff q) 4 j e) :
    ∃ a bs, e.kind = .rd a bs ∧ MemRow.TmaRd L g a := by
  rcases h with ⟨a, bs, hk, hl, hsz⟩ | ⟨f, hf⟩
  · refine ⟨a, bs, hk, b, hb, q.val, q.isLt, j, hj, ?_, hsz⟩
    change a.loc = (smLoc L g (Tma.crdB L d) (Tma.coordOff q)).at (4 * j) at hl
    rw [hl, Tma.crd_loc hp hb hs q]
    simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]
    omega
  · exact absurd hf (memEvent_ub hm f)

/-- **Row `MemRow.Tma`**. -/
theorem memRow_tma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRow.Tma P L X := by
  intro g k e _ he hat hm
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, hR, -, ⟨-, hE⟩, hl, -⟩ := tma_at hp hX hFw he (memEvent_ub hm) hr
  have hc := hR (lane5_take_noUb hX he)
  tma_state d
  cases s with
  | coord0 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, -⟩ := (Tma.core_loop rfl).mp hc
    exact .inr (crd_rd hp (Nat.mod_lt _ (by decide)) (by decide) hslot q hm hE)
  | coord1 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, -⟩ := (Tma.core_loop rfl).mp hc
    exact .inr (crd_rd hp (Nat.mod_lt _ (by decide)) (by decide) hslot q hm hE)
  | coord2 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, -⟩ := (Tma.core_loop rfl).mp hc
    exact .inr (crd_rd hp (Nat.mod_lt _ (by decide)) (by decide) hslot q hm hE)
  | coord3 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, -⟩ := (Tma.core_loop rfl).mp hc
    exact .inr (crd_rd hp (Nat.mod_lt _ (by decide)) (by decide) hslot q hm hE)
  | _ =>
    obtain ⟨pc, kd⟩ := e
    rcases hm with ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, o, n, rfl⟩ <;>
      simp [Tma.EvK, Tma.Poll] at hE ⊢
    all_goals exact absurd rfl (hl _)

/-- **No memory access of the TMA lane reaches the mbarriers**: a non-coherent read, or a shared
read of the lane's CTA ending below them. -/
theorem tma_mem_noMbar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hat : MbarRow.TmaAt L g e.pc) (hm : MemRow.MemEvent e) :
    (∃ a bs, e.kind = .nc a bs) ∨ ∃ a : Acc, (∃ bs, e.kind = .rd a bs) ∧
      a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo := by
  rcases memRow_tma hp hX hFw hg he hat hm with h | ⟨a, bs, hk, h⟩
  · exact .inl h
  · exact .inr ⟨a, ⟨bs, hk⟩, MemRow.tmaRd_below h⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
-- Merged from Bar.lean
/-! # The TMA lane's named barrier

The only named-barrier event of the TMA code is the CTA barrier `barrier.sync 12` at pc 2330,
after the block loop, without a thread count (the count operand is the CTA's 384 threads, which
the template records as none): `tma_bar`, and the row `barRow_tma`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A barrier event at a TMA pc is `barrier.sync 12` at pc 2330.** -/
theorem tma_bar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc b : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar b cnt mode⟩) (hr : 2162 ≤ pc ∧ pc < 2332) :
    pc = 2330 ∧ b = 12 ∧ cnt = none ∧ mode = .sync := by
  obtain ⟨d, -, -, ⟨hpc, hk⟩, hl, -⟩ := tma_at hp hX hFw he (fun _ h => by cases h) hr
  tma_state d
  cases s <;> simp [Tma.EvK, Tma.Poll, RdAt] at hk
  case outBar => exact ⟨hpc, hk⟩
  case leave i => exact absurd rfl (hl i)

/-- **Row `BarRow.Tma`**: a barrier event of a lane of the role is `everyone_sync` at 2330. -/
theorem barRow_tma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Tma P L X := by
  intro g k e _ he hat hb
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar b cnt mode =>
    obtain ⟨-, hr⟩ := hat
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tma_bar hp hX hFw he hr
    exact ⟨rfl, rfl⟩
  | _ => simp [Execution.isBar] at hb

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Elect.lean
/-! # One TMA lane per CTA

`tmaOne`: two lanes of one CTA with events at TMA pcs after the election are lanes of warp 5
that each won the election at pc 2165 with the full mask (`tma_won`, `Common/TmaWon.lean`), so
they have one lane index (`elect_winner`) and are one lane. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **`TmaOne`**: one TMA lane per CTA. -/
theorem tmaOne (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmaOne L X := by
  intro g g' k k' e e' he he' hu hu' hon hon' hc
  obtain ⟨⟨hw, -, hr⟩, hlo⟩ := hon
  obtain ⟨⟨hw', -, hr'⟩, hlo'⟩ := hon'
  obtain ⟨j, -, inst, hj⟩ := tma_won hp hX hFw he hu ⟨hlo, hr⟩
  obtain ⟨j', -, inst', hj'⟩ := tma_won hp hX hFw he' hu' ⟨hlo', hr'⟩
  have hx := tidOf_x_eq hp g
  have hx' := tidOf_x_eq hp g'
  simp only [MbarRow.warp] at hw hw'
  have hs : SameWarp L g g' :=
    ⟨⟨V5.Frame.lt_of_get hX he, V5.Frame.lt_of_get hX he', hc⟩, by rw [hp.block]; omega⟩
  exact sameWarp_eq_of_lane_eq hs (elect_winner hX (e := (g, j)) (f := (g', j')) hj hj' hs)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Nc.lean
/-! # The TMA warp's `.nc` reads are allocated

The TMA warp's two `.nc` reads are its length loads (pcs 2181 and 2191), whose pointers are set:
each reads the four bytes of its row of the array (`Tma.topk_read`, `Tma.extra_read`), which
`Pre` allocates (`paramTopkLen`, `paramExtraTopkLen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The TMA warp's `.nc` read covers allocated bytes only.** -/
theorem tma_ncAlloc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : TmaAt L g e.pc) {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs)
    (l : Loc) (hc : a.Covers l) : NcRead P m l := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, hso, ⟨-, hK⟩, hl, t, ins, o, hat', hc', hf⟩ :=
    RoleView.tma_fired_at hp hX hFw he hub ⟨hlo, hhi⟩
  have hs : d.site = .loadTopk ∨ d.site = .loadExtra := by
    unfold Tma.EvK at hK
    revert hK hl
    generalize d.site = s
    intro hK hl
    cases s <;> simp [Tma.Poll, RdAt, hk] at hK ⊢
    all_goals exact absurd rfl (hl _)
  rcases hs with hs | hs
  · obtain ⟨x, hx⟩ := len_ptr (hso.1 hs)
    obtain ⟨bs', hr⟩ := Tma.topk_read hp hx hs hat' hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_topk hp (ctaid_lt hp g).2 hx hk hr l hc
  · obtain ⟨x, hx⟩ := len_ptr (hso.2.1 hs)
    obtain ⟨bs', hr⟩ := Tma.extra_read hp hx hs hat' hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_extra hp (ctaid_lt hp g).2 hx hk hr l hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Tmem.lean
/-! # The TMA lane fires no `tcgen05` event

`tmemRow_tma`: no event of the TMA lane's shape table (`Tma/Ev.lean`, through `tma_at`) is a
`tcgen05` event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `TmemRow.Tma`**. -/
theorem tmemRow_tma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRow.Tma P L X := by
  intro g k e c _ he hat hk
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, -, -, ⟨-, hE⟩, hl, -⟩ := tma_at hp hX hFw he (fun _ h => by rw [hk] at h; cases h) hr
  tma_state d
  cases s <;> simp [Tma.EvK, Tma.Poll, RdAt, hk] at hE
  case leave i => exact absurd rfl (hl i)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

section

-- domain: consistent
public section

/-! # The TMA warp makes no undefined behaviour

`tma_noUb`: an event fired from a state of the TMA warp of a followed lane is no undefined
behaviour, and the machine stops at it only if it is the exit, when every read of the TMA warp's
code rebuilds a 32-bit word (`CoordWordsBits`, proved from the index warp's stores by
`coord_words_bits`). The state before the event is strictly good (`strict_event`: the step
before it is the TMA warp's strict step, `Tma.stepFor_site`, whose coordinate element is strict
for the bytes it read, `CoordWordsBits`), so the event is the template of its site
(`Tma/NoUbSite.lean`, `Tma/NoUbGather.lean`): the election's mask is the full warp, a length load
reads the row's word through a set pointer, the polls and the coordinate reads name aligned
addresses, and a gather has its map, destination, barrier and coordinate words (the words the
quadruples' loads kept are 32-bit words along the lane, `Tma.CoordInv`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The pcs of the coordinate loads are the TMA code's. -/
private theorem coord_pc_range {s : Tma.Site} (h : Tma.IsCoord s) :
    2162 ≤ s.pc ∧ s.pc < 2332 := by
  obtain ⟨k, hk⟩ := h
  rcases hk with rfl | rfl | rfl | rfl <;> revert k <;> decide

/-- **The coordinate words along the lane after its election are 32-bit words** where the machine
reads them. -/
private theorem tma_coord_inv (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hcw : CoordWordsBits L X) (hw : MbarRow.warp L g = 5) {j inst : Nat}
    (hj : X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩) {i : Nat}
    (hji : j < i) {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ)) :
    SubR .tma (fun d => Tma.Post d.site ∧ Tma.CoordInv d) σ := by
  refine tma_region hp hX hFw Tma.CoordInv hj (fun d => Tma.coordInv_lead d) ?_ hji hσ
  intro i0 d a n f hσ0 hP hq hf ha
  refine Tma.coordInv_succ hq (fun hc x bs hk => ?_) ha
  have hub : ∀ fl, f.kind ≠ .ub fl := fun fl h => by rw [hk] at h; cases h
  have hget : X.get (g, i0) = some f := hf
  obtain ⟨σ', hσ', -, -, -, hpc⟩ := ev_at hp hX hFw hget hub
  rw [hσ0] at hσ'
  obtain rfl := Option.some.inj (Option.some.inj hσ')
  have hr := coord_pc_range hc
  have hpc' : f.pc = d.site.pc := hpc
  obtain ⟨pc, kd⟩ := f
  simp only at hk hpc'
  subst hk
  exact hcw hget ⟨hw, by omega, by omega⟩

/-- With the extra cache off, the CTA's extra length word is zero. -/
private theorem lenWB_zero (hp : Pre P L m) (h0 : P.extra_topk = 0) :
    lenWB P L (g / L.block) = 0 := by
  unfold lenWB
  split
  · rw [h0]
    rfl
  · rename_i hne
    obtain ⟨x, hx⟩ := len_ptr (b := P.extraTopkLenBase) (by simpa using hne)
    have hm := hp.paramExtraTopkLen
    rw [hx] at hm
    obtain ⟨-, -, hmem⟩ := hm
    have h := (hmem _ (ctaid_lt hp g).2 0 (by decide)).2 _ (ctaid_lt hp g).2
    rw [h0] at h
    rw [rowOf_cta, Nat.le_zero.mp h]
    rfl

/-- **The TMA warp makes no undefined behaviour.** -/
theorem tma_noUb (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hcw : CoordWordsBits L X)
    (g k : Nat) (e : Event) (he : X.get (g, k) = some e) (ha : AliveIn P L X g k .tma) :
    (∀ f, e.kind ≠ .ub f) ∧ (StopsAt P L X g k → e.kind = .exit) := by
  obtain ⟨σ, hσ, hr⟩ := aliveIn_iff.mp ha
  have hg := V5.Frame.lt_of_get hX he
  have hnb := noUbBefore_of_get hX he
  obtain ⟨t, o, ins, hgood, hc, hf⟩ := strict_event hp hX he hσ (.inr (.inr hr))
    (fun j dj ej hj hej hs hn hT d n hdj => by
      subst hdj
      have hget : X.get (g, j) = some ej := hej
      refine fun {t u} ins hat hinv hc hf => ?_
      refine thread_wg1_stepFor (n := n) (wg1_inr_stepFor (i := .tma) fun _ =>
        Tma.stepFor_site (g := g) hp d ej fun hcd x bs hk => ?_) ins hat hinv hc hf
      have hub := hnb.ne (by omega) hget
      have hr' : 2162 ≤ ej.pc ∧ ej.pc < 2332 := by
        rw [hk]
        exact coord_pc_range hcd
      obtain ⟨-, -, -, -, -, hw⟩ := tma_at hp hX hFw hget hub hr'
      rw [hk] at hget hr'
      obtain ⟨z, hz⟩ := hcw hget ⟨hw, hr'.1, hr'.2⟩
      exact ⟨_, hz⟩)
  obtain ⟨hat, hinv⟩ := hgood
  have hJ := (follow_iff.mp hFw g hg k).2 σ hσ
  have hRole := state_role hJ hinv
  cases hr with
  | tma d n =>
    cases hRole with
    | tma d' n' hR hok hl hw hpc hrg =>
      have hu : n (.tma .ub) = 0 := (state_count hσ (.tma .ub)).trans (lane5_take_noUb hX he)
      have hcore := hR (state_ub hX hσ he) hu
      have hev := Tma.shape hp hat hinv.1 hc hf
      have hkind : Tma.EvK L g d e := hev.2
      have hu0 : ((X.tr g).take k).countP (cls .ub) = 0 :=
        (state_count hσ .ub).symm.trans (state_ub hX hσ he)
      have hub : ∀ f, e.kind ≠ .ub f := by
        cases hs : d.site with
        | elect => exact Tma.noUb_elect d hs hat hinv.1 hc hf
        | loadTopk => exact Tma.noUb_lens hp d hok (.inl hs) hat hinv.1 hc hf
        | loadExtra => exact Tma.noUb_lens hp d hok (.inr hs) hat hinv.1 hc hf
        | qWait => exact Tma.noUb_qWait hp d hs hat hinv.1 hc hf
        | storeWait => exact Tma.noUb_storeWait hp d hs hat hinv.1 hc hf
        | coordWait => exact Tma.noUb_coordWait hp d hs hat hinv.1 hc hf
        | rawWait => exact Tma.noUb_rawWait hp d hs hat hinv.1 hc hf
        | coord0 kk => exact Tma.noUb_coord hp d ⟨kk, .inl hs⟩ hat hinv.1 hc hf
        | coord1 kk => exact Tma.noUb_coord hp d ⟨kk, .inr (.inl hs)⟩ hat hinv.1 hc hf
        | coord2 kk => exact Tma.noUb_coord hp d ⟨kk, .inr (.inr (.inl hs))⟩ hat hinv.1 hc hf
        | coord3 kk => exact Tma.noUb_coord hp d ⟨kk, .inr (.inr (.inr hs))⟩ hat hinv.1 hc hf
        | gather kk =>
          have hloop : d.site.inLoop = true := by rw [hs]; rfl
          obtain ⟨hL, -⟩ := (Tma.core_loop hloop).mp hcore
          obtain ⟨-, -, -, -, -, hbuf, -⟩ := id hL
          obtain ⟨j, hjk, inst, hj⟩ := tma_won_at hp hX hFw hσ hcore (by rw [hs]; simp)
          obtain ⟨dI, nI, heqI, -, hI⟩ := tma_coord_inv hp hX hFw hcw hw hj hjk hσ
          obtain ⟨d3, n3, heq3, -, hw3, -⟩ := tma_win_state hp hX hFw hj hjk hσ hu0
          simp only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq] at heqI heq3
          obtain ⟨⟨-, -, -, rfl⟩, -⟩ := heqI
          obtain ⟨⟨-, -, -, rfl⟩, -⟩ := heq3
          have hmain : Tma.isMain d = true ∨ P.extra_topk ≠ 0 := by
            by_cases h0 : P.extra_topk = 0
            · obtain ⟨-, h1⟩ := tma_words_of_ok (by rw [hs]; simp) (by rw [hs]; simp) hw3
              exact .inl (Tma.isMain_of hL (h1.trans (lenWB_zero hp h0)))
            · exact .inr h0
          exact Tma.noUb_gather hp hg d ⟨kk, hs⟩ hI (Nat.mod_lt d.cnt.toNat (by decide))
            hbuf hmain hat hinv.1 hc hf
        | rawArrive | coordFree | outBar | exit =>
          simp only [Tma.EvK, hs] at hkind
          rw [hkind]
          intro f h
          cases h
        | leave s => exact absurd hs (hl s)
      refine ⟨hub, fun hs => ?_⟩
      have hn : Tma.succ P L g d e = none := thread_next_none_sub (next_none_of_stops he hσ hs)
      obtain ⟨site, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
      cases site with
      | exit => simpa only [Tma.EvK] using hkind
      | leave s => exact absurd rfl (hl s)
      | elect =>
        simp only [Tma.EvK] at hkind
        rcases hkind with ⟨inst, ld, hk⟩ | ⟨f, hk⟩
        · simp [Tma.succ, Tma.electNext, hk] at hn
        · exact absurd hk (hub f)
      | loadTopk =>
        rw [Tma.tma_topk hp hX he hok hat hc hf rfl] at hn
        cases hn
      | loadExtra =>
        rw [Tma.tma_extra hp hX he hok hat hc hf rfl] at hn
        cases hn
      | qWait | storeWait | coordWait | rawWait =>
        simp only [Tma.EvK, Tma.Poll] at hkind
        rcases hkind with ⟨ok, hk⟩ | ⟨f, hk⟩
        · simp [Tma.succ, Tma.poll, hk] at hn
        · exact absurd hk (hub f)
      | coord0 kk | coord1 kk | coord2 kk | coord3 kk =>
        simp only [Tma.EvK, RdAt] at hkind
        rcases hkind with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
        · simp [Tma.succ, Tma.rdAny, hk] at hn
        · exact absurd hk (hub f)
      | gather kk => simp [Tma.succ] at hn
      | rawArrive => simp [Tma.succ] at hn
      | coordFree => simp [Tma.succ] at hn
      | outBar => simp [Tma.succ] at hn

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The use of a coordinate read

The per-use index of the TMA lane's coordinate reads (the ring region `tmaCoord`): a read of block
`r` is a word of slot `s = r % 4` (`Tma.crd_loc`, as in `MemRow.TmaRd`), after the block's
successful poll of `coordReady s` and before its arrival on `coordFree s` (stage 2 of the block),
so the lane has made `u + 1` successful polls of `coordReady s` and `u = r / 4` arrivals on
`coordFree s` (`tma_rdUse`; the read is past the election, so the lane is the CTA's TMA thread),
read off the reference invariant's counts (`Tma.tcnt_ready`,
`Tma.tcnt_cfree`) and the ledger's (`lane5_okPolls`, `lane5_arrivals`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The conclusion of `tma_rdUse`. -/
@[expose]
def TmaRdUse (L : Launch) (X : Execution) (g k : Nat) (a : Acc) : Prop :=
  ∃ s : Fin 4, (∃ q < 16, ∃ j < 4, MemRow.WsAcc L (g / L.block)
      (221728 + 256 * s.val + 16 * q + 4 * j) 4 a) ∧
    ∃ u, okPolls (mbarLoc L (g / L.block) (.coordReady s)) ((X.tr g).take k) = u + 1 ∧
      arrivals (mbarLoc L (g / L.block) (.coordFree s)) ((X.tr g).take k) = u

/-- A coordinate read at stage 2 of block `r`, at the block's slot. -/
private theorem rd_use (hp : Pre P L m) {g k pc r rd gs j : Nat} {d : Tma.D} {a : Acc}
    {bs : List (Option Byte)} (hj : j < 4) (hslot : d.slot = W (r % 4))
    (hn : ∀ c, c ≠ .ub →
      ((X.tr g).take k).countP (Tma.cls c) = Tma.cntAt (Tma.objs L g) 3 r 2 rd gs false c)
    (hP : ∀ l, okPolls l ((X.tr g).take k) = ((X.tr g).take k).countP (Tma.cls (.acq l)))
    (hA : ∀ l, arrivals l ((X.tr g).take k) = ((X.tr g).take k).countP (Tma.cls (.arrive l)))
    (q : Fin 16) (h : RdAt L g (Tma.crdB L d) (Tma.coordOff q) 4 j ⟨pc, .rd a bs⟩) :
    TmaRdUse L X g k a := by
  rcases h with ⟨a', bs', hk, hl, hsz⟩ | ⟨f, hf⟩
  · cases hk
    have hr4 : r % 4 < 4 := Nat.mod_lt _ (by decide)
    refine ⟨⟨r % 4, hr4⟩, ⟨q.val, q.isLt, j, hj, ?_, hsz⟩, r / 4, ?_, ?_⟩
    · change a.loc = (smLoc L g (Tma.crdB L d) (Tma.coordOff q)).at (4 * j) at hl
      rw [hl, Tma.crd_loc hp hr4 hslot q]
      simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]
      omega
    · show okPolls (MbarRow.loc L g (.coordReady ⟨r % 4, hr4⟩)) _ = _
      rw [hP, hn _ (by simp), Tma.tcnt_ready hp]
      simp only [Tma.useAt, Tma.ind, ringUses_here rfl hr4]
      simp
    · show arrivals (MbarRow.loc L g (.coordFree ⟨r % 4, hr4⟩)) _ = _
      rw [hA, hn _ (by simp), Tma.tcnt_cfree hp]
      exact ringUses_here rfl hr4
  · cases hf

/-- A coordinate read is past the election. -/
private theorem pc_gt {pc : Nat} {q : Fin 16} (h : pc = Tma.coordPc q) : 2165 < pc := by
  rw [h]
  unfold Tma.coordPc
  split_ifs <;> omega

/-- **The use of a coordinate read**: a shared read of the TMA lane is a word of a slot `s`, with
`u + 1` successful polls of `coordReady s` and `u` arrivals on `coordFree s` before it. -/
theorem tma_rdUse (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hat : MbarRow.TmaAt L g pc) :
    2165 < pc ∧ TmaRdUse L X g k a := by
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, hR, -, ⟨hpc, hE⟩, hl, hw⟩ := tma_at hp hX hFw he (fun _ h => by cases h) hr
  have hc := hR (lane5_take_noUb hX he)
  have hP := lane5_okPolls hp hX hFw hw k
  have hA := lane5_arrivals hp hX hFw hw k
  tma_state d
  cases s with
  | coord0 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    exact ⟨pc_gt hpc, rd_use hp (by decide) hslot hn hP hA q hE⟩
  | coord1 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    exact ⟨pc_gt hpc, rd_use hp (by decide) hslot hn hP hA q hE⟩
  | coord2 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    exact ⟨pc_gt hpc, rd_use hp (by decide) hslot hn hP hA q hE⟩
  | coord3 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    exact ⟨pc_gt hpc, rd_use hp (by decide) hslot hn hP hA q hE⟩
  | _ =>
    simp [Tma.EvK, Tma.Poll] at hE
    all_goals exact absurd rfl (hl _)


/-- A coordinate read at stage 2 of block `r`: its place among the reads and its slot word. -/
private theorem rd_blk (hp : Pre P L m) {g k pc r rd gs j : Nat} {d : Tma.D} {a : Acc}
    {bs : List (Option Byte)} (hslot : d.slot = W (r % 4))
    (hn : ∀ c, c ≠ .ub →
      ((X.tr g).take k).countP (Tma.cls c) = Tma.cntAt (Tma.objs L g) 3 r 2 rd gs false c)
    (hP : ∀ l, okPolls l ((X.tr g).take k) = ((X.tr g).take k).countP (Tma.cls (.acq l)))
    (q : Fin 16) (hrd : rd = 4 * q.val + j)
    (h : RdAt L g (Tma.crdB L d) (Tma.coordOff q) 4 j ⟨pc, .rd a bs⟩) :
    ((X.tr g).take k).countP tmaRd = 64 * r + 4 * q.val + j ∧
      MemRow.WsAcc L (g / L.block) (221728 + 256 * (r % 4) + 16 * q.val + 4 * j) 4 a ∧
      okPolls (mbarLoc L (g / L.block) (.coordReady (MbarRow.slot4 r))) ((X.tr g).take k) =
        r / 4 + 1 := by
  rcases h with ⟨a', bs', hk, hl, hsz⟩ | ⟨f, hf⟩
  · cases hk
    have hr4 : r % 4 < 4 := Nat.mod_lt _ (by decide)
    refine ⟨?_, ⟨?_, hsz⟩, ?_⟩
    · have := hn .rd (by simp)
      rw [show Tma.cls .rd = tmaRd from funext Tma.cls_rd] at this
      rw [this]
      simp only [Tma.cntAt, Tma.proCnt, Tma.loopCnt, Bool.false_eq_true, ↓reduceIte]
      omega
    · change a.loc = (smLoc L g (Tma.crdB L d) (Tma.coordOff q)).at (4 * j) at hl
      rw [hl, Tma.crd_loc hp hr4 hslot q]
      simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]
      omega
    · show okPolls (MbarRow.loc L g (.coordReady ⟨r % 4, hr4⟩)) _ = _
      rw [hP, hn _ (by simp), Tma.tcnt_ready hp]
      simp only [Tma.useAt, Tma.ind, ringUses_here rfl hr4]
      simp
  · cases hf

/-- **The block of a coordinate read**: the read is word `j` of quadruple `q` of block `r`, the
`64 r + 4 q + j`-th read of the lane, at the quadruple's load pc, in the block's ring slot. -/
theorem tma_rdBlock (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hat : MbarRow.TmaAt L g pc) :
    ∃ r q j, q < 16 ∧ j < 4 ∧ pc = coordLoadPc q ∧
      ((X.tr g).take k).countP tmaRd = 64 * r + 4 * q + j ∧
      MemRow.WsAcc L (g / L.block) (221728 + 256 * (r % 4) + 16 * q + 4 * j) 4 a ∧
      okPolls (mbarLoc L (g / L.block) (.coordReady (MbarRow.slot4 r))) ((X.tr g).take k) =
        r / 4 + 1 := by
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, hR, -, ⟨hpc, hE⟩, hl, hw⟩ := tma_at hp hX hFw he (fun _ h => by cases h) hr
  have hc := hR (lane5_take_noUb hX he)
  have hP := lane5_okPolls hp hX hFw hw k
  tma_state d
  have hpcq : ∀ q : Fin 16, pc = Tma.coordPc q → pc = coordLoadPc q.val := fun q h => by
    rw [h]; simp only [Tma.coordPc, coordLoadPc]
  cases s with
  | coord0 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    obtain ⟨h1, h2, h3⟩ := rd_blk hp hslot hn hP q (by simp [Tma.Site.rdN]) hE
    exact ⟨_, q.val, 0, q.isLt, by decide, hpcq q hpc, h1, h2, h3⟩
  | coord1 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    obtain ⟨h1, h2, h3⟩ := rd_blk hp hslot hn hP q (by simp [Tma.Site.rdN]) hE
    exact ⟨_, q.val, 1, q.isLt, by decide, hpcq q hpc, h1, h2, h3⟩
  | coord2 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    obtain ⟨h1, h2, h3⟩ := rd_blk hp hslot hn hP q (by simp [Tma.Site.rdN]) hE
    exact ⟨_, q.val, 2, q.isLt, by decide, hpcq q hpc, h1, h2, h3⟩
  | coord3 q =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -⟩, hn⟩ := (Tma.core_loop rfl).mp hc
    obtain ⟨h1, h2, h3⟩ := rd_blk hp hslot hn hP q (by simp [Tma.Site.rdN]) hE
    exact ⟨_, q.val, 3, q.isLt, by decide, hpcq q hpc, h1, h2, h3⟩
  | _ =>
    simp [Tma.EvK, Tma.Poll] at hE
    all_goals exact absurd rfl (hl _)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
