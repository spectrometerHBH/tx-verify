-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Core
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Table
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Sound
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.RefNext
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Continuations
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.NoUbGather
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.StrictWalkC
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Measure

section

section

public section

/-! # Synchronizing event predicate and prefix no-UB lemma

`PollCommit` (a successful poll, a commit, a tensor copy or an mbarrier arrival), `exit_not_sync`,
and `take_noUb_of`: the role-independent pieces of `Common/RoleLane.lean`, split out so
`Common/*Lane.lean` can import `Common/RoleLane.lean` privately without leaking `Common/Roles.lean`
into every role's exports. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {f : Event}

/-- A successful poll, a commit, a tensor copy or an mbarrier arrival. -/
@[expose]
def PollCommitK (K : Kind) : Prop :=
  (∃ l q a sc, K = .wait l q true a sc) ∨ (∃ s, K = .tc (.commit s)) ∨
    (∃ a s, K = .tensorIssue a s) ∨ ∃ l tx c r sc, K = .arrive l tx c r sc

/-- An event of `PollCommitK`. -/
@[expose]
def PollCommit (f : Event) : Prop := PollCommitK f.kind

/-- An exit synchronizes nothing. -/
theorem exit_not_sync (hx : f.kind = .exit) (hk : PollCommit f) : False := by
  unfold PollCommit PollCommitK at hk
  rw [hx] at hk
  simp at hk

/-- An element of a prefix of `X.tr g` occurs at some index in `X.tr g`. -/
theorem get_of_mem_take {k : Nat} (hf : f ∈ (X.tr g).take k) : ∃ j, X.get (g, j) = some f := by
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  exact ⟨j, by show (X.tr g)[j]? = some f; rw [← List.getElem?_take_of_lt hjk,
    List.getElem?_eq_getElem hj, hfj]⟩

/-- **No event before a thread's event is undefined behaviour** (it would be the thread's last),
so a class of undefined behaviour counts none. -/
theorem take_noUb_of {c : Event → Bool} (hc : ∀ f, c f = true → ∃ fl, f.kind = .ub fl)
    {k : Nat} {e : Event} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) : ((X.tr g).take k).countP c = 0 := by
  refine List.countP_eq_zero.mpr fun f hf hcl => ?_
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  have hget : X.get (g, j) = some f := by
    show (X.tr g)[j]? = some f
    rw [← List.getElem?_take_of_lt hjk, List.getElem?_eq_getElem hj, hfj]
  obtain ⟨fl, hfl⟩ := hc f hcl
  obtain ⟨pc, kd⟩ := f
  simp only at hfl
  subst hfl
  have := ubLast hX hget he
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The thread machine is sound (UB-tolerant)

`threadSite_sound`: the counted thread machine follows every launched thread through any final
undefined behaviour (`Code.SoundU`), from the startup's start and steps (`Startup.stepAt_all`),
warpgroup 1's V5 dispatch loop (the head, idle code, MMA, TMA and index warps),
warpgroup 0's control machine (`Wg0.Control.stepAt`),
warpgroup 2's control machine (`Dequant.Control.stepAt`), and the hand-offs:

* the startup to a warpgroup: the warpgroup's `setmaxnreg` with the entry registers
  (`Lib/Entry.lean`), the same terms as the startup's table (`startup_wg1`, `startup_dequant`);
* the head to a sub-role: the MMA warp's election and the TMA warp's at pcs 1853 and 2165 with the
  entry registers (`head_mma`, `head_tma`), the idle code's first event with its own table (by
  definition), the index warp's first event with its control table (by definition: the head's
  index exit carries `ixFacts` at `ixFirst`);
* an MMA or TMA lane that lost its election back to the head's idle exit (`mmaLeave`,
  `tmaLeave`): the machine's losing step walks on to the idle code's first event (`idleFirst`)
  with the idle code's registers. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- Every warpgroup's and sub-role's first instruction is an unguarded event instruction. -/
theorem entry_sites (r : Entry) : eventBoundary kernel r.pc = true := by
  cases r <;> decide +kernel

/-- Every site of the index warp is an unguarded event instruction. -/
theorem ix_sites (s : IxSite) : eventBoundary kernel s.pc = true := by
  cases s <;> decide +kernel

theorem sub_sites (r : SubEntry) : eventBoundary kernel (SubEntry.pc P L g r) = true := by
  cases r
  · show eventBoundary kernel 1853 = true; decide +kernel
  · show eventBoundary kernel 2165 = true; decide +kernel
  · show eventBoundary kernel (ixFirst P L g).1.pc = true
    exact ix_sites _
  · simp only [SubEntry.pc, idleFirst, idleAfterA]
    split_ifs <;> decide +kernel

/-- The startup's facts at an entry's pc give the entry registers. -/
theorem startup_entry {d : Startup.D} {t : TState} {pc : Nat} (hs : d.site.pc = pc)
    (hat : Startup.AtFacts L g d t)
    (hl : ∀ r ∈ Regs.liveBefore pc, r ∈ Startup.liveAt pc ∧
      Startup.valueOf L g d r = entryVal L g r) :
    ∀ r ∈ Regs.liveBefore pc, t.regs r = some (entryVal L g r) := by
  intro r hr
  obtain ⟨hLive, hValue⟩ := hl r hr
  have hAtSite : r ∈ Startup.liveAt d.site.pc := hs.symm ▸ hLive
  rw [← hValue]
  exact holds_mem (hat.2.2.2.2) (mem_factsFrom hAtSite)

/-- **The hand-off to warpgroup 1's head**: the startup's facts at pc 1842. -/
theorem startup_wg1 {d : Startup.D} {t : TState} (hs : d.site = .enter .wg1)
    (hat : Startup.AtFacts L g d t) : (Wg1.headSiteMachine .deferred P L g).AtD .smr t := by
  obtain ⟨site, x1, x2⟩ := d
  simp only at hs
  subst hs
  refine ⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, ?_⟩
  refine holds_of_pointwise (startup_entry (pc := 1842) rfl hat fun r hr => ?_)
  have hl : Regs.liveBefore 1842 = [459, 460, 461, 464, 466, 2990, 2991] := by decide +kernel
  rw [hl] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide +kernel, rfl⟩

/-- **The hand-off to warpgroup 2**: the startup's facts at pc 2606 are the dequantizer's first
facts. -/
theorem startup_dequant {d : Startup.D} {t : TState} {w : BitVec 64} (hs : d.site = .enter .wg2)
    (hat : Startup.AtFacts L g d t) :
    (Dequant.Control.sites P L g w).AtD (Dequant.Control.sites P L g w).init t := by
  obtain ⟨site, x1, x2⟩ := d
  simp only at hs
  subst hs
  refine ⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, ?_⟩
  have hl : Regs.liveBefore 2606 = [460, 461, 463, 2991] := by decide +kernel
  have hF := startup_entry (pc := 2606) rfl hat fun r hr => by
    rw [hl] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨by decide +kernel, rfl⟩
  have hc : Dequant.Control.ctlLive 2606 = [460, 461, 463, 2991] := by decide +kernel
  refine holds_of_pointwise fun r hr => ?_
  change r ∈ Dequant.Control.ctlLive 2606 at hr
  have hEntry : r ∈ Regs.liveBefore 2606 := by rwa [hl, ← hc]
  rw [hc] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact hF _ hEntry

/-- **The hand-off to warpgroup 0**: the startup's facts at pc 103, with the warp word the
gate checks, are the control machine's first facts. -/
theorem startup_wg0 {d : Startup.D} {t : TState} (hs : d.site = .enter .wg0)
    (hx : d.x2 = warpW L g) (hat : Startup.AtFacts L g d t) :
    (Wg0.Control.sites P L g (warpW L g)).AtD (Wg0.Control.sites P L g (warpW L g)).init t := by
  obtain ⟨site, x1, x2⟩ := d
  simp only at hs hx
  subst hs hx
  have hF := hat.2.2.2.2
  refine ⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, ?_⟩
  refine holds_of_pointwise fun r hr => ?_
  change r ∈ Wg0.Control.ctlLive 103 at hr
  have hl : Wg0.Control.ctlLive 103 = [459, 460, 461, 463, 465, 466, 2880, 2990, 2991] := by
    decide +kernel
  rw [hl] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact holds_mem hF (mem_factsFrom (live := Startup.liveAt 103) (by decide +kernel))

/-- **The hand-off to the MMA warp**: the head's facts at pc 1853 are the MMA warp's first
facts. -/
theorem head_mma {t : TState} (hat : (Wg1.headSiteMachine .deferred P L g).AtD .mma t) :
    (Mma.sites P L g).AtD (Mma.sites P L g).init t := by
  have hF := hat.2.2.2.2
  obtain ⟨h1, h2, h3, h4, -⟩ := hat
  refine ⟨h1, h2, h3, h4, ?_⟩
  refine holds_of_pointwise fun r hr => ?_
  change r ∈ Regs.liveBefore 1853 at hr
  have hl : Regs.liveBefore 1853 = [459, 460, 793, 794, 2990, 2991] := by decide +kernel
  have hm := holds_mem hF (mem_factsFrom hr)
  rw [hl] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hm

/-- **The hand-off to the TMA warp**: the head's facts at pc 2165 are the TMA warp's first
facts. -/
theorem head_tma {t : TState} (hat : (Wg1.headSiteMachine .deferred P L g).AtD .tma t) :
    (Tma.sites P L g).AtD (Tma.sites P L g).init t := by
  have hF := hat.2.2.2.2
  obtain ⟨h1, h2, h3, h4, -⟩ := hat
  refine ⟨h1, h2, h3, h4, ?_⟩
  refine holds_of_pointwise fun r hr => ?_
  change r ∈ Regs.liveBefore 2165 at hr
  have hm := holds_mem hF (mem_factsFrom hr)
  rw [show Regs.liveBefore 2165 = [460, 662, 663, 2990, 2991] by decide +kernel] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact hm

/-- The head's exit state supplies the selected branch's initial state. -/
theorem wg1Site_handoff :
    V5.SiteMachine.Handoff (Wg1.headSiteMachine .deferred P L g) (wg1Parts P L g)
      (selectRole (wg1Enter P L g) (subSel P L g)) := by
  intro d j t hx hat hi
  unfold selectRole at hx
  cases he : wg1Enter P L g d with
  | none => simp [he] at hx
  | some r =>
    simp only [he, Option.map_some, Option.some.injEq] at hx
    cases hs : subSel P L g r d with
    | some i =>
      rw [hs] at hx
      subst j
      simp only [subSel] at hs
      split_ifs at hs
      simp only [Option.some.injEq] at hs
      subst i
      cases d <;> simp only [wg1Enter, Wg1.exitOf, Option.map_some, Option.map_none,
        Option.some.injEq, reduceCtorEq] at he <;> subst r
      · exact ⟨head_mma hat, trivial⟩
      · exact ⟨head_tma hat, trivial⟩
      · exact ⟨hat, Index.IxSite.elems_pos _⟩
      · exact ⟨hat, trivial⟩
    | none =>
      rw [hs] at hx
      subst j
      have hpc : (Wg1.headSiteMachine .deferred P L g).pc d = SubEntry.pc P L g r := by
        cases d <;> simp only [wg1Enter, Wg1.exitOf, Option.map_some, Option.map_none,
          Option.some.injEq, reduceCtorEq] at he <;> subst r <;> rfl
      exact ⟨⟨hat.1.trans hpc, hat.2.1, hat.2.2.1, hat.2.2.2.1, trivial⟩, sub_sites r⟩

/-- The losing MMA and TMA lanes hand back to the head's idle exit. -/
theorem wg1Site_back :
    V5.SiteMachine.Back (Wg1.headSiteMachine .deferred P L g) (wg1Parts P L g)
      (wg1Return P L g) := by
  rintro (i | r) d p t hb hat _
  · cases i with
    | mma =>
      simp only [wg1Return, subBack] at hb
      split at hb
      · rename_i p' hs
        split_ifs at hb with hl
        cases hb
        exact ⟨mmaLeave d t (by rw [hs, hl]) hat, trivial⟩
      · cases hb
    | tma =>
      simp only [wg1Return, subBack] at hb
      split at hb
      · rename_i p' hs
        split_ifs at hb with hl
        cases hb
        exact ⟨tmaLeave d t (by rw [hs, hl]) hat, trivial⟩
      · cases hb
    | _ => cases hb
  · cases hb

/-- Each sub-role starts without handing back to the head. -/
theorem wg1Site_init : ∀ i, wg1Return P L g i ((wg1Parts P L g i).init) = none := by
  rintro (i | r)
  · cases i <;> rfl
  · rfl

/-- The V5 dispatch loop follows its four sub-roles and the idle hand-backs. -/
theorem wg1Loop_steps (hp : Pre P L m) : ∀ d, (wg1Loop P L g).StepAt d := by
  apply V5.SiteMachine.loop_steps
  · intro d hx
    apply Wg1.headSiteStep hp d
    simpa [selectRole, wg1Enter] using hx
  · rintro (i | r) d _
    · cases i with
      | mma => exact (Mma.stepAt hp d).toDeferred
      | tma => exact Tma.stepAt hp d
      | index => exact Index.stepAt d
      | idle => exact Wg1.stepAt_idleSite hp d
    · exact stubSite_step id d
  · exact wg1Site_handoff
  · exact wg1Site_back
  · exact wg1Site_init

/-- The startup's first state is reached from the empty state. -/
theorem startup_start (hp : Pre P L m) : ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g)
    {} t ∧ (startupCode P L g).AtD (startupCode P L g).init t ∧
      (startupCode P L g).inv (startupCode P L g).init := by
  obtain ⟨t, hr, ha, hi⟩ := Startup.start (g := g) hp
  exact ⟨t, hr, Startup.siteAt_iff_facts.mp ha, hi⟩

abbrev roleBranch (P : Params) (L : Launch) (g : Nat)
    (R : Entry ⊕ Entry → V5.SiteMachine .deferred kernel Assumptions.all L g) :=
  (Startup.siteMachine L g).toDeferred.branch R (selectRole (startupEnter P L g) (sel P L g))

private theorem threadPart_atD (i : Entry ⊕ Entry) (d : (threadParts P L g i).D)
    (t : TState) :
    (threadParts P L g i).AtD d t ↔ (threadPartTable P L g i).AtD d t := by
  rcases i with i | r
  · cases i with
    | wg0 => rfl
    | wg1 => exact wg1At_iff d t
    | dequant => rfl
  · rfl

private theorem threadPart_inv (i : Entry ⊕ Entry) (d : (threadParts P L g i).D) :
    (threadParts P L g i).inv d ↔ (threadPartTable P L g i).inv d := by
  rcases i with i | r
  · cases i with
    | wg0 => rfl
    | wg1 => exact wg1Inv_iff d
    | dequant => rfl
  · rfl

/-- The native dispatcher transfers the startup's facts to the selected role. -/
theorem threadSite_handoff :
    V5.SiteMachine.Handoff (Startup.siteMachine L g).toDeferred (threadParts P L g)
      (selectRole (startupEnter P L g) (sel P L g)) := by
  intro d j t hx ha _
  have hat := Startup.siteAt_iff_facts.mp ha
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | enter r =>
    cases r <;>
      simp only [selectRole, startupEnter, Startup.exitOf, sel, Option.map_some] at hx <;>
      split_ifs at hx with hgate <;> simp only [Option.some.injEq] at hx <;> subst hx
    · exact ⟨startup_wg0 rfl hgate.2 hat, Nat.one_pos⟩
    · exact ⟨⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, trivial⟩, trivial⟩
    · exact ⟨startup_wg1 (P := P) rfl hat, trivial, rfl⟩
    · exact ⟨⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, trivial⟩, trivial⟩
    · exact ⟨startup_dequant (w := warpW L g) rfl hat, Nat.one_pos⟩
    · exact ⟨⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, trivial⟩, trivial⟩
  | _ => simp [selectRole, startupEnter, Startup.exitOf] at hx

/-- V5 dispatch soundness from the startup sites and the control fragments' handoffs. -/
theorem threadSite_sound (hp : Pre P L m) : (threadSite P L g).Sound := by
  apply V5.SiteMachine.counted_sound
  refine V5.SiteMachine.branch_sound ?_ ?_ ?_ ?_
  · obtain ⟨t, ht, hgood⟩ := Startup.start (g := g) hp
    exact ⟨t, ht, .inl hgood⟩
  · intro d hx
    exact (Startup.stepAt_all (g := g) hp d (by
      simpa [selectRole, startupEnter] using hx)).toDeferred
  · rintro (i | r) d
    · cases i with
      | wg0 => exact Wg0.Control.siteSteps hp d
      | wg1 => exact wg1Loop_steps hp d
      | dequant => exact Dequant.Control.siteSteps (w := warpW L g) hp d
    · exact stubSite_step (fun _ => entry_sites r) d
  · exact threadSite_handoff

/-- **An invariant along the thread machine's states** (`VFrame.stateAt_inv` over the V5
dispatch). -/
theorem thread_inv {X : Execution} (I : Nat → (thread P L g).D → Prop)
    (h0 : I 0 (thread P L g).init)
    (hs : ∀ k e s s', (X.tr g)[k]? = some e → threadStateAt P L X g k = some (some s) →
      I k s → (thread P L g).next s e = some (some s') → I (k + 1) s') :
    ∀ k s, k ≤ (X.tr g).length → threadStateAt P L X g k = some (some s) → I k s :=
  fun k s hk h => VFrame.stateAt_inv (C := threadSite P L) (X := X) (g := g) I h0
    (fun k e s s' he hσ hI hn => hs k e s s' he hσ hI
      ((threadSite_next P L g s e).symm.trans hn)) k s hk h

/-- **A count with a closed form along the thread machine's states** (`VFrame.count_closed` over
the V5 dispatch). -/
theorem thread_count {X : Execution} (Q : Event → Bool) (f : (thread P L g).D → Nat)
    (h0 : f (thread P L g).init = 0)
    (hs : ∀ k e s s', (X.tr g)[k]? = some e → threadStateAt P L X g k = some (some s) →
      ((X.tr g).take k).countP Q = f s → (thread P L g).next s e = some (some s') →
      f s' = f s + (if Q e = true then 1 else 0)) :
    ∀ k s, threadStateAt P L X g k = some (some s) → ((X.tr g).take k).countP Q = f s :=
  fun k s h => VFrame.count_closed (C := threadSite P L) (X := X) (g := g) Q f h0
    (fun k e s s' he hσ hI hn => hs k e s s' he hσ hI
      ((threadSite_next P L g s e).symm.trans hn)) k s h

section
variable {P : Params} {L : Launch} {g : Nat}
  {R R' : Entry ⊕ Entry → V5.SiteMachine .deferred kernel Assumptions.all L g} {e : Event}

/-- A continuing role step has the successor of its active branch. -/
theorem role_next_role {i : Entry ⊕ Entry} {d : (R i).D}
    {n : Cls → Nat} {s' : ((roleBranch P L g R).counted cls).D}
    (h : ((roleBranch P L g R).counted cls).next (.inr ⟨i, d⟩, n) e = some (some s')) :
    ∃ d', (R i).next d e = some (some d') ∧ s'.1 = .inr ⟨i, d'⟩ := by
  have hb := (V5.SiteMachine.counted_next_some (C := roleBranch P L g R) (cls := cls) h).1
  rw [V5.SiteMachine.branch_next_inr] at hb
  rcases hn : (R i).next d e with _ | _ | d' <;> rw [hn] at hb
  · cases hb
  · cases hb
  · exact ⟨d', rfl, (Option.some.inj (Option.some.inj hb)).symm⟩

/-- A continuing branch step also continues the counted dispatcher. -/
theorem role_next_of_role {i : Entry ⊕ Entry} {d d' : (R i).D}
    {n : Cls → Nat} (h : (R i).next d e = some (some d')) :
    ∃ s', ((roleBranch P L g R).counted cls).next (.inr ⟨i, d⟩, n) e = some (some s') := by
  rw [V5.SiteMachine.counted_next, V5.SiteMachine.branch_next_inr, h]
  exact ⟨_, rfl⟩

/-- The startup successor determines the role selected at a continuing handoff. -/
theorem role_next_start {b : Startup.D} {n : Cls → Nat}
    {s' : ((roleBranch P L g R).counted cls).D}
    (h : ((roleBranch P L g R).counted cls).next (.inl b, n) e = some (some s')) :
    ∃ b', Startup.succ L g b e = some (some b') ∧
      s'.1 = V5.SiteMachine.enter (Startup.siteMachine L g).toDeferred R
        (selectRole (startupEnter P L g) (sel P L g)) b' := by
  have hb := (V5.SiteMachine.counted_next_some (C := roleBranch P L g R) (cls := cls) h).1
  change ((Startup.succ L g b e).map (Option.map _)) = _ at hb
  rcases hn : Startup.succ L g b e with _ | _ | b' <;> rw [hn] at hb
  · cases hb
  · cases hb
  · exact ⟨b', rfl, (Option.some.inj (Option.some.inj hb)).symm⟩

/-- Two dispatchers initialized by the same startup both continue its continuing steps. -/
theorem role_next_start_of {b : Startup.D} {n n' : Cls → Nat}
    {s' : ((roleBranch P L g R).counted cls).D}
    (h : ((roleBranch P L g R).counted cls).next (.inl b, n) e = some (some s')) :
    ∃ s'', ((roleBranch P L g R').counted cls).next (.inl b, n') e = some (some s'') := by
  obtain ⟨b', hb, -⟩ := role_next_start h
  rw [V5.SiteMachine.counted_next]
  change ∃ s'', (((Startup.succ L g b e).map (Option.map _)).map (Option.map _)) = _
  rw [hb]
  exact ⟨_, rfl⟩


end


/-- The V5 dispatch has the same site PC as the role thread. -/
theorem threadSite_pc (d : (thread P L g).D) :
    (threadSite P L g).pc d = (thread P L g).pc d := rfl

/-- Both dispatches use the same role invariant. -/
theorem threadSite_inv (d : (thread P L g).D) :
    (threadSite P L g).inv d ↔ (thread P L g).inv d := Iff.rfl

/-- Concrete states of the two dispatches agree. -/
theorem threadSite_atD (d : (thread P L g).D) (t : TState) :
    (threadSite P L g).AtD d t ↔ (thread P L g).AtD d t := Iff.rfl


/-- The native step obligations identify the instruction of a concrete firing. -/
theorem thread_fired_of_good {d : (thread P L g).D} {t : TState} {e : Event}
    {o : Option TState} (hp : Pre P L m) (h : (thread P L g).Good (some d) t)
    (he : EStep kernel Assumptions.all L g t e o) :
    ∃ ins, kernel.code[(thread P L g).pc d]? = some ins ∧
      Fires ((thread P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨ins, hc, hf⟩ := V5.SiteMachine.fired_of_atD (threadSite_sound hp).steps
    ((threadSite_atD d t).mpr h.1) ((threadSite_inv d).mpr h.2) he
  rw [threadSite_pc] at hc hf
  exact ⟨ins, hc, hf⟩

/-- The glued site machine recovers the concrete firing used by the role views. -/
theorem thread_fired_site {X : Execution} {k : Nat}
    {d : (thread P L g).D} {e : Event} (hp : Pre P L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e)
    (hd : threadStateAt P L X g k = some (some d)) (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ t ins o, (thread P L g).AtD d t ∧ (thread P L g).inv d ∧
      kernel.code[(thread P L g).pc d]? = some ins ∧
      Fires ((thread P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ :=
    V5.Frame.fired_site (C := threadSite P L) (fun _ _ => threadSite_sound hp) hX he hd
      (.inr fun pc f heq => hu f (congrArg Event.kind heq))
  rw [threadSite_pc d] at hc hf
  exact ⟨t, ins, o, (threadSite_atD d t).mp hat, (threadSite_inv d).mp hi, hc, hf⟩

/-- The event's source PC is that of its followed V5 site. -/
theorem thread_event_pc {X : Execution} {k : Nat} {d : (thread P L g).D} {e : Event}
    (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g, k) = some e) (hd : threadStateAt P L X g k = some (some d))
    (hu : ∀ f, e.kind ≠ .ub f) : e.pc = (thread P L g).pc d := by
  obtain ⟨_, _, _, _, _, _, hf⟩ := thread_fired_site hp hX he hd hu
  exact EventFrame.fires_source_pc hf

/-- A nonfaulting event at a followed V5 position has an abstract state satisfying its invariant. -/
theorem thread_followed_state {X : Execution} {k : Nat} {e : Event}
    {J : ∀ g, (thread P L g).D → Prop} (hp : Pre P L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hF : V5.Frame.FollowedAt (threadSite P L) J X g k) :
    ∃ d, threadStateAt P L X g k = some (some d) ∧ J g d := by
  rcases V5.Frame.fired (C := threadSite P L) (fun _ _ => threadSite_sound hp) hX he with
    ⟨d, _, hd, _⟩ | ⟨_, pc, f, rfl⟩
  · have hd' := hd
    cases d with
    | none => exact (hF.1 hd).elim
    | some d => exact ⟨d, hd', hF.2 d hd⟩
  · exact (hu f rfl).elim

/-- Local execution after a followed V5 prefix reaches a site or ends in a fault. -/
theorem thread_end_at {X : Execution} {t : TState} {d : (thread P L g).D}
    (hp : Pre P L m) (hg : g < L.threads) (hr : Run kernel Assumptions.all L g {} (X.tr g) (some t))
    (hσ : threadStateAt P L X g (X.tr g).length = some (some d)) :
    (∃ s ins, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t s ∧
      (thread P L g).AtD d s ∧ (thread P L g).inv d ∧
      kernel.code[(thread P L g).pc d]? = some ins ∧
      out kernel Assumptions.all L g s = .ev (eventTmpl Assumptions.all L g s ins.op)) ∨
    V5.UbEnd kernel Assumptions.all L g t := by
  rcases V5.Frame.end_at_or_dead (C := threadSite P L) (fun _ _ => threadSite_sound hp)
    hg hr hσ with ⟨s, ins, hr, hd, hi, hc, ho⟩ | hf
  · rw [threadSite_pc] at hc
    exact .inl ⟨s, ins, hr, (threadSite_atD d s).mp hd, (threadSite_inv d).mp hi, hc, ho⟩
  · exact .inr hf

/-- The V5 dispatcher supplies the concrete state of an event reached by a strict transition. -/
theorem thread_strict_site (hp : Pre P L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) {k : Nat} {e : Event}
    {σ : (thread P L g).D} (he : X.get (g, k) = some e)
    (hσ : threadStateAt P L X g k = some (some σ))
    (hprev : ∀ j dj ej, j + 1 = k → (X.tr g)[j]? = some ej →
      threadStateAt P L X g j = some (some dj) →
      (thread P L g).next dj ej = some (some σ) → (threadSite P L g).StepFor dj ej) :
    ∃ t o ins, (thread P L g).Good (some σ) t ∧ kernel.code[(thread P L g).pc σ]? = some ins ∧
      Fires ((thread P L g).pc σ) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨t, o, ins, ha, hi, hc, hf⟩ :=
    V5.Frame.strict_site (C := threadSite P L)
      (fun _ _ => threadSite_sound hp) hX he hσ
      (fun _ => by
        obtain ⟨t, ht, ha, hi⟩ := Startup.start (g := g) hp
        exact ⟨t, ht, ha, hi, rfl⟩)
      (fun j dj ej hj hej hs hn => hprev j dj ej hj hej
        hs ((threadSite_next P L g dj ej).symm.trans hn))
  rw [threadSite_pc σ] at hc hf
  exact ⟨t, o, ins, ⟨(threadSite_atD σ t).mp ha, (threadSite_inv σ).mp hi⟩, hc, hf⟩


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

section

public section

/-! # The state behind an event (for the roles' exports)

Under `Follow`, an event of a launched thread that is no undefined behaviour is fired from a state
of the thread machine with the role table's invariant and shape (`ev_state`, from the UB-tolerant
soundness `threadSite_sound` and `shapeOk`). Its ghost counts come from the trace prefix
(`VFrame.count_eq`). An event before barrier 0 is in startup (`startup_view`) because every
other fragment's invariant requires that barrier.
A role's export file imports this file privately; files above `Common/` do not. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- A followed site gives the invariant and instruction shape of a nonfaulting event. -/
theorem ev_shape_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    {σ : (threadSite P L g).D}
    (hσ : V5.Frame.stateAt (threadSite P L) X g k = some (some σ)) :
    (table P L).J g σ ∧ (thread P L g).inv σ ∧ (table P L).Ev g σ e := by
  have hg := V5.Frame.lt_of_get hX he
  have hJ := ((follow_site_iff.mp hFw) g hg k).2 σ hσ
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := V5.Frame.fired_site
    (C := threadSite P L) (fun _ _ => threadSite_sound hp) hX he hσ
    (.inr fun _ f h => hub f (congrArg Event.kind h))
  rw [threadSite_pc σ] at hc hf
  have hi := (threadSite_inv σ).mp hinv
  exact ⟨hJ, hi, (shapeOk hp (fun _ => True)).shape g trivial σ t ins e o hJ
    ((threadSite_atD σ t).mp hat) hi hc hf⟩

/-- **The state behind an event.** -/
theorem ev_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ σ, threadStateAt P L X g k = some (some σ) ∧ (table P L).J g σ ∧
      (thread P L g).inv σ ∧ (table P L).Ev g σ e := by
  have hg := V5.Frame.lt_of_get hX he
  rcases V5.Frame.fired (C := threadSite P L) (fun _ _ => threadSite_sound hp) hX he with
    ⟨σ, _, hσ, _⟩ | ⟨_, _, f, rfl⟩
  · cases σ with
    | none => exact absurd hσ ((follow_site_iff.mp hFw) g hg k).1
    | some d => exact ⟨d, hσ, ev_shape_at hp hX hFw he hub hσ⟩
  · exact hub f rfl |>.elim

/-- The ghost count of a class at the state behind an event is the thread's prefix count. -/
theorem state_count {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g k = some (some σ)) (c : Cls) :
    σ.2 c = ((X.tr g).take k).countP (cls c) :=
  VFrame.count_eq (C := threadDispatch P L)
    (cls := fun _ => cls) hσ c

/-- **A state before an event has counted no undefined behaviour** (it would be the thread's
last event). -/
theorem state_ub (hX : Consistent L kernel Assumptions.all m X) {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g k = some (some σ)) (he : X.get (g, k) = some e) :
    σ.2 .ub = 0 := by
  rw [state_count hσ .ub]
  refine List.countP_eq_zero.mpr fun f hf hcl => ?_
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  have hget : X.get (g, j) = some f := by
    show (X.tr g)[j]? = some f
    rw [← List.getElem?_take_of_lt hjk, List.getElem?_eq_getElem hj, hfj]
  obtain ⟨pc, kd⟩ := f
  cases kd <;> simp [cls] at hcl
  have := ubLast hX hget he
  omega

/-- **An event before which the thread passed no barrier-0 event is fired from a startup state**,
with the startup's invariant (at the prefix counts) and shape. -/
theorem startup_view (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (h0 : ((X.tr g).take k).countP (cls .bar0) = 0) :
    ∃ d, Startup.Ref d (((X.tr g).take k).countP (cls .mbInit)) 0 ∧ Startup.Ev L g d e ∧
      Startup.exitOf d = none := by
  obtain ⟨⟨s, n⟩, hσ, hJ, hi, hev⟩ := ev_state hp hX hFw he hub
  have hb := state_count hσ .bar0
  have hm := state_count hσ .mbInit
  simp only at hb hm
  rcases s with d | ⟨i | r, d'⟩
  · refine ⟨d, ?_, hev, ?_⟩
    · obtain ⟨hJ', -⟩ : Startup.Ref d (n .mbInit) (n .bar0) ∧ _ := hJ
      rw [hm, hb, h0] at hJ'
      exact hJ'
    · have hx := hi.2
      simpa [selectRole, startupEnter] using hx
  · exfalso
    have hJ' : 1 ≤ n .bar0 := by cases i <;> exact hJ.1
    omega
  · exact hJ.elim

/-- **The state behind a next event**: under `Follow`, a next event of a lane (no undefined
behaviour) is fired from the lane's state at its trace's end, with the role table's invariant and
shape, at the state's pc. -/
theorem next_state (hp : Pre P L m) (hFw : Follow P L X)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ σ, threadStateAt P L X g (X.tr g).length = some (some σ) ∧
      (table P L).J g σ ∧ (thread P L g).inv σ ∧ (table P L).Ev g σ e ∧
      e.pc = (thread P L g).pc σ := by
  have hF := follow_iff.mp hFw
  obtain ⟨Y, hY, hpre, he⟩ := hn
  have hg := V5.Frame.lt_of_get hY he
  have hst : threadStateAt P L Y g (X.tr g).length =
      threadStateAt P L X g (X.tr g).length :=
    trace_state_congr (by rw [hpre, List.take_length])
  have hG := hF g hg (X.tr g).length
  rcases V5.Frame.fired (C := threadSite P L) (fun _ _ => threadSite_sound hp) hY he with
    ⟨σo, o, hs, -⟩ | ⟨-, pc, f, rfl⟩
  · have hs := hs
    cases σo with
    | none => exact absurd (hst ▸ hs) hG.1
    | some σ =>
      have hsX : threadStateAt P L X g (X.tr g).length = some (some σ) := hst ▸ hs
      obtain ⟨t, ins, o', hat, hi, hc, hf⟩ := thread_fired_site hp hY he hs hub
      exact ⟨σ, hsX, hG.2 σ hsX, hi,
        (shapeOk hp (fun _ => True)).shape g trivial σ t ins e o' (hG.2 σ hsX) hat hi hc hf,
        EventFrame.fires_source_pc hf⟩
  · exact absurd rfl (hub f)

/-- **The state behind a next event has no undefined behaviour**: the lane's state at its trace's
end, when the lane has a next event, has global ub count 0. -/
theorem next_ub (hn : VProgress.NextEv L kernel Assumptions.all m X g e) {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ)) : σ.2 .ub = 0 := by
  obtain ⟨Y, hY, hpre, he⟩ := hn
  exact state_ub hY ((trace_state_congr (by rw [hpre, List.take_length])).trans hσ) he

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # Where the states are: a state of the thread machine by its pc

The one case split on the thread machine's state, `state_role`: a state with the role table's
invariant is in exactly one role (`RoleAt`, one constructor per role with the role's state,
reference invariant, warp facts and pc range). Every `<role>_state` below (a state at a pc of the
role's region is the role's, with its event's shape) is a corollary by pc arithmetic, and every
`<role>_at` (the same for a trace event, at the thread's prefix counts) one more step. The
progress rows (`Common/Export.lean`) and the roles' trace-level exports import this file
privately. A role lane adds its role by one `RoleAt` constructor, one `state_role` case and its
two corollaries.

`ev_at` and `next_at` take the state behind a trace event and behind a next event, with the
event's pc. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

theorem idle_pc_ge (s : IdleSite) : 2596 ≤ s.pc := by cases s <;> decide

/-- The MMA warp's sites but its hand-backs are in its code (pcs 1853–2160) or its exit. -/
theorem mma_pc (s : Mma.Site) (hl : ∀ i, s ≠ .leave i) :
    (1853 ≤ s.pc ∧ s.pc ≤ 2160) ∨ (s = .exit ∧ s.pc = 3611) := by
  cases s with
  | leave i => exact absurd rfl (hl i)
  | exit => exact .inr ⟨rfl, rfl⟩
  | qLoad k => refine .inl ?_; have := k.isLt; simp only [Mma.Site.pc]; omega
  | qCopy k => refine .inl ?_; have := k.isLt; simp only [Mma.Site.pc]; split_ifs <;> omega
  | qk k => refine .inl ?_; have := k.isLt; simp only [Mma.Site.pc]; split_ifs <;> omega
  | pv k => refine .inl ?_; have := k.isLt; simp only [Mma.Site.pc]; split_ifs <;> omega
  | _ => exact .inl (by decide)

/-- The TMA warp's sites but its hand-backs are in its code (pcs 2165–2330) or its exit. -/
theorem tma_pc (s : Tma.Site) (hl : ∀ i, s ≠ .leave i) :
    (2165 ≤ s.pc ∧ s.pc ≤ 2330) ∨ (s = .exit ∧ s.pc = 3611) := by
  cases s with
  | leave i => exact absurd rfl (hl i)
  | exit => exact .inr ⟨rfl, rfl⟩
  | coord0 k | coord1 k | coord2 k | coord3 k =>
    refine .inl ?_; have := k.isLt; simp only [Tma.Site.pc, Tma.coordPc]; split_ifs <;> omega
  | gather k => refine .inl ?_; have := k.isLt; simp only [Tma.Site.pc]; split_ifs <;> omega
  | _ => exact .inl (by decide)

/-- Warpgroup 2's sites are in its code (pcs 2606–3610) or its exit. -/
theorem dequant_pc (s : Dequant.Site) :
    (2606 ≤ s.pc ∧ s.pc ≤ 3610) ∨ (s = .exit ∧ s.pc = 3611) := by
  by_cases hx : s = .exit
  · subst hx
    exact .inr ⟨rfl, rfl⟩
  · have := Dequant.Site.pc_lt s hx
    have := (Dequant.Site.pc_range s).1
    exact .inl ⟨by omega, by omega⟩

/-- Warpgroup 0's sites are in its code (pcs 103–1841) or its exit. -/
theorem wg0_pc (s : Wg0.Site) : (103 ≤ s.pc ∧ s.pc ≤ 1841) ∨ (s = .exit ∧ s.pc = 3611) := by
  cases s with
  | sld a k => refine .inl ?_; revert a k; decide
  | pst k | pld k => refine .inl ?_; revert k; decide
  | ost c | rld c | rldw c | rst c | rstw c | old c | oldw c | ofpx c | obar c | oel c
    | otma c => refine .inl ?_; revert c; decide
  | ost2 c k => refine .inl ?_; revert c k; decide
  | exit => exact .inr ⟨rfl, rfl⟩
  | _ => exact .inl ⟨by decide, by decide⟩

/-- The startup's states are at pc 97 or below. -/
theorem startup_pc {d : (startupCode P L g).D} {n : Cls → Nat}
    (hi : (thread P L g).inv (.inl d, n)) : (thread P L g).pc (.inl d, n) ≤ 97 := by
  have hx : Startup.exitOf d = none := by
    have := hi.2
    simpa [selectRole, startupEnter] using this
  exact Startup.Site.pc_le d.site fun r hr => by simp [Startup.exitOf, hr] at hx

/-- An MMA state with the invariant is no hand-back. -/
theorem mma_leave {d : (mmaCode P L g).D} {n : Cls → Nat}
    (hJ : (table P L).J g (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n))
    (hi : (thread P L g).inv (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)) :
    ∀ i, d.site ≠ .leave i := by
  intro i hdi
  obtain ⟨-, ⟨-, -, -, hlv⟩, -, -⟩ := hJ
  have hb := hi.2
  simp [subBack, hdi, hlv i hdi] at hb

/-- A TMA state with the invariant is no hand-back. -/
private theorem tma_leave {d : (tmaCode P L g).D} {n : Cls → Nat}
    (hJ : (table P L).J g (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n))
    (hi : (thread P L g).inv (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)) :
    ∀ i, d.site ≠ .leave i := fun i hdi => by
  obtain ⟨-, ⟨-, -, -, hlv⟩, -, -⟩ := hJ
  simpa [subBack, hdi, hlv i hdi] using hi.2


/-- The index warp's sites are in its code (pcs 2332–2586) or its exit. -/
theorem index_pc (s : IxSite) : (2332 ≤ s.pc ∧ s.pc < 2587) ∨ (s = .exit ∧ s.pc = 3611) := by
  cases s <;> decide

/-- A lane of warpgroup `w` is in warps `4 w` to `4 w + 3`. -/
private theorem warp_of_wg {w : Nat} (h : wgOf L g = w) :
    4 * w ≤ warp L g ∧ warp L g < 4 * w + 4 := by
  simp only [wgOf, tidOf] at h
  simp only [warp]
  omega

/-- An idle site is before the `ret` at pcs 2596–2605, or the `ret`. -/
private theorem idle_range (s : IdleSite) :
    (2596 ≤ s.pc ∧ s.pc < 2606) ∨ s.pc = 3611 := by
  cases s <;> decide

/-- **The role of a state at pc `pc`**, one constructor per role of the thread machine, each with
the role's state, its reference invariant at the state's counts, the lane's warp facts and the
role's pc range (the final `ret`, pc 3611, is each role's exit). The role's shape table is the
table's (`(table P L).Ev g σ e` unfolds to it once `σ` is the constructor's state). A role lane
adds its role by adding one constructor here and one case to `state_role`. -/
inductive RoleAt (P : Params) (L : Launch) (g : Nat) (pc : Nat) : (thread P L g).D → Prop
  | startup (d : (startupCode P L g).D) (n : Cls → Nat)
      (hR : Startup.Ref d (n .mbInit) (n .bar0)) (hW : Startup.RefW L g d (n .shfl))
      (hx : Startup.exitOf d = none) (hpc : pc = d.site.pc) (hr : pc ≤ 97) :
      RoleAt P L g pc (.inl d, n)
  | head (s : Wg1.Site) (n : Cls → Nat) (hs : s = .smr ∨ s = .hsh)
      (hpc : pc = Wg1.Site.pc P L g s) (hr : pc = 1842 ∨ pc = 1843) (hg : wgOf L g = 1)
      (hw : 4 ≤ warp L g ∧ warp L g < 8) :
      RoleAt P L g pc (.inr ⟨.inl .wg1, .inl s⟩, n)
  | idle (s : IdleSite) (n : Cls → Nat) (hpc : pc = s.pc)
      (hw : 4 ≤ warpOf L g ∧ warpOf L g < 7) (hr : (2596 ≤ pc ∧ pc < 2606) ∨ pc = 3611)
      (hret : s = .ret → pc = 3611) :
      RoleAt P L g pc (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, s⟩⟩, n)
  | index (d : (indexCode P L g).D) (n : Cls → Nat)
      (hR : n .ub = 0 → Index.Ref P L g d (fun c => n (.index c))) (hw : warp L g = 7)
      (hpc : pc = d.site.pc) (hr : (2332 ≤ pc ∧ pc < 2587) ∨ (d.site = .exit ∧ pc = 3611)) :
      RoleAt P L g pc (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)
  | mma (d : (mmaCode P L g).D) (n : Cls → Nat)
      (hR : n .ub = 0 → Mma.Ref L g d (fun c => n (.mma c)))
      (hok : Mma.SiteOk P L g d) (hl : ∀ i, d.site ≠ .leave i) (hw : warp L g = 4)
      (hpc : pc = d.site.pc)
      (hr : (1853 ≤ pc ∧ pc ≤ 2160) ∨ (d.site = .exit ∧ pc = 3611)) :
      RoleAt P L g pc (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n)
  | tma (d : (tmaCode P L g).D) (n : Cls → Nat)
      (hR : n .ub = 0 → Tma.Ref L g d (fun c => n (.tma c)))
      (hok : Tma.SiteOk P L g d) (hl : ∀ i, d.site ≠ .leave i) (hw : warp L g = 5)
      (hpc : pc = d.site.pc)
      (hr : (2165 ≤ pc ∧ pc ≤ 2330) ∨ (d.site = .exit ∧ pc = 3611)) :
      RoleAt P L g pc (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n)
  | dequant (d : (dequantCode P L g (warpW L g)).D) (n : Cls → Nat)
      (hR : n .ub = 0 → Dequant.Ref L g d (fun c => n (.dequant c)))
      (hw : 8 ≤ warp L g ∧ warp L g < 12)
      (hpc : pc = d.site.pc) (hr : (2606 ≤ pc ∧ pc ≤ 3610) ∨ (d.site = .exit ∧ pc = 3611)) :
      RoleAt P L g pc (.inr ⟨.inl .dequant, d⟩, n)
  | wg0 (d : (wg0Code P L g (warpW L g)).D) (n : Cls → Nat)
      (hR : n .ub = 0 → Wg0.Ref P L g d (fun c => n (.wg0 c))) (hw : warp L g < 4)
      (hpc : pc = Wg0.Site.pc (d : Wg0.Control.D).site)
      (hr : (103 ≤ pc ∧ pc ≤ 1841) ∨ ((d : Wg0.Control.D).site = .exit ∧ pc = 3611)) :
      RoleAt P L g pc (.inr ⟨.inl .wg0, d⟩, n)

/-- **The one case split on the thread machine's state**: a state with the role table's
invariant and the machine's is in exactly one role (`RoleAt`) at its pc. -/
theorem state_role {σ : (thread P L g).D} (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) : RoleAt P L g ((thread P L g).pc σ) σ := by
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d'⟩
  · have hx : Startup.exitOf d = none := by
      have := hi.2
      simpa [selectRole, startupEnter] using this
    obtain ⟨hR, hW, -⟩ := hJ
    exact .startup d n hR hW hx rfl (startup_pc hi)
  · cases i with
    | wg0 =>
      obtain ⟨-, ⟨hR, -⟩, -, hg⟩ := hJ
      have := warp_of_wg (w := 0) hg
      exact .wg0 d' n hR (by omega) rfl (wg0_pc _)
    | dequant =>
      obtain ⟨-, hR, -, hg⟩ := hJ
      have := warp_of_wg (w := 2) hg
      exact .dequant d' n hR ⟨by omega, by omega⟩ rfl (dequant_pc _)
    | wg1 =>
      have hJ' := hJ
      obtain ⟨-, hW, -, hg⟩ := hJ
      have := warp_of_wg (w := 1) hg
      rcases d' with s | ⟨j | r, d⟩
      · have hx := hi.2
        cases s with
        | smr => exact .head .smr n (.inl rfl) rfl (.inl rfl) hg ⟨by omega, by omega⟩
        | hsh => exact .head .hsh n (.inr rfl) rfl (.inr rfl) hg ⟨by omega, by omega⟩
        | _ => simp [selectRole, wg1Enter, Wg1.exitOf] at hx
      · cases j with
        | mma =>
          obtain ⟨-, hsub, ⟨hR, hok⟩, -⟩ := hW
          simp only [subOk, beq_iff_eq] at hsub
          have hl := mma_leave hJ' hi
          exact .mma d n hR hok hl hsub rfl (mma_pc d.site hl)
        | tma =>
          obtain ⟨-, hsub, ⟨hR, hok⟩, -⟩ := hW
          simp only [subOk, beq_iff_eq] at hsub
          have hl := tma_leave hJ' hi
          exact .tma d n hR hok hl hsub rfl (tma_pc d.site hl)
        | index =>
          obtain ⟨-, hsub, hR⟩ := hW
          simp only [subOk, beq_iff_eq] at hsub
          exact .index d n hR hsub rfl (index_pc d.site)
        | idle =>
          obtain ⟨-, hsub⟩ := hW
          simp only [subOk, Bool.and_eq_true, decide_eq_true_eq] at hsub
          exact .idle d n rfl hsub (idle_range d) fun h => by subst h; rfl
      · exact hW.elim
  · exact hJ.elim

/-- **A state by its pc**: in the code of the role whose lane condition the thread meets, or at
the final `ret`. -/
theorem place_state (_hp : Pre P L m) {σ : (thread P L g).D} (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) :
    StartupAt ((thread P L g).pc σ) ∨ Wg0At L g ((thread P L g).pc σ) ∨
      Wg1At L g ((thread P L g).pc σ) ∨ MmaAt L g ((thread P L g).pc σ) ∨
      TmaAt L g ((thread P L g).pc σ) ∨ IndexAt L g ((thread P L g).pc σ) ∨
      DequantAt L g ((thread P L g).pc σ) ∨
      (thread P L g).pc σ = 3611 := by
  have hw : warp L g = warpOf L g := rfl
  have h := state_role hJ hi
  generalize (thread P L g).pc σ = q at h ⊢
  simp only [StartupAt, Wg0At, Wg1At, MmaAt, TmaAt, IndexAt, DequantAt]
  cases h <;> omega

/-- **The state behind a trace event, at the event's pc.** -/
theorem ev_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ σ, threadStateAt P L X g k = some (some σ) ∧ (table P L).J g σ ∧
      (thread P L g).inv σ ∧ (table P L).Ev g σ e ∧ e.pc = (thread P L g).pc σ := by
  obtain ⟨σ, hσ, hJ, hi, hev⟩ := ev_state hp hX hFw he hub
  exact ⟨σ, hσ, hJ, hi, hev,
    thread_event_pc hp hX he hσ hub⟩

/-- The role's counts of a trace state are the thread's prefix counts. -/
private theorem counts {α : Type} {s} {n : Cls → Nat}
    (hσ : threadStateAt P L X g k = some (some (s, n))) (f : α → Cls) :
    (fun c => n (f c)) = fun c => ((X.tr g).take k).countP (cls (f c)) :=
  funext fun c => state_count hσ (f c)

/-- **A state at a pc below 103** is a startup state, not an exit, with its event's shape. -/
theorem startup_state {σ : (thread P L g).D} (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hr : e.pc < 103) :
    ∃ d n, σ = (.inl d, n) ∧ Startup.Ref d (n .mbInit) (n .bar0) ∧
      Startup.RefW L g d (n .shfl) ∧ Startup.Ev L g d e ∧ Startup.exitOf d = none ∧
      e.pc = d.site.pc := by
  have h := state_role hJ hi
  rw [← hpc] at h
  cases h with
  | startup d n hR hW hx hpc' _ => exact ⟨d, n, rfl, hR, hW, hev, hx, hpc'⟩
  | _ => exfalso; omega

/-- **A trace event below pc 103 is the startup's**: fired from a startup state with the
startup's invariants at the thread's prefix counts, which hold no barrier-0 event. -/
theorem startup_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc < 103) :
    ∃ d, Startup.Ref d (((X.tr g).take k).countP (cls .mbInit)) 0 ∧
      Startup.RefW L g d (((X.tr g).take k).countP (cls .shfl)) ∧ Startup.Ev L g d e ∧
      Startup.exitOf d = none ∧ ((X.tr g).take k).countP (cls .bar0) = 0 ∧
      e.pc = d.site.pc := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, hW, hE, hx, hpd⟩ := startup_state hJ hi hev hpc' hpc
  have hc : ∀ c, n c = ((X.tr g).take k).countP (cls c) := state_count hσ
  rw [hc, hc] at hR
  rw [hc] at hW
  have h0 : ((X.tr g).take k).countP (cls .bar0) = 0 := by
    obtain ⟨site, x1, x2⟩ := d
    cases site <;> simp only [Startup.Ref] at hR <;> first | exact hR.2 |
      simp [Startup.exitOf] at hx
  rw [h0] at hR
  exact ⟨d, hR, hW, hE, hx, h0, hpd⟩

/-- **A state at a pc of warpgroup 1's head or idle code** is a head state before the dispatch
or an idle state before the `ret`, and its event has the site's shape. -/
theorem wg1_state {σ : (thread P L g).D} (hJ : (table P L).J g σ) (hi : (thread P L g).inv σ)
    (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hr : (1842 ≤ e.pc ∧ e.pc < 1850) ∨ (2587 ≤ e.pc ∧ e.pc < 2606)) :
    (∃ s, (s = .smr ∨ s = .hsh) ∧ Wg1.Ev L g s e ∧ e.pc = Wg1.Site.pc P L g s ∧
        wgOf L g = 1) ∨
      (∃ s : IdleSite, s ≠ .ret ∧ Wg1.IEv s e ∧ e.pc = s.pc ∧ 4 ≤ warpOf L g ∧
        warpOf L g < 7) := by
  have h := state_role hJ hi
  rw [← hpc] at h
  cases h with
  | head s n hs hpc' _ hg _ => exact .inl ⟨s, hs, hev, hpc', hg⟩
  | idle s n hpc' hw _ hret =>
    exact .inr ⟨s, fun h => absurd (hret h) (by omega), hev, hpc', hw.1, hw.2⟩
  | _ => exfalso; omega

/-- **A state at a pc of warpgroup 0's code** (pcs 103–1841) is a warpgroup-0 state of a lane of
warps 0–3, with the role's reference invariant at its counts and its event's shape. -/
theorem wg0_state {σ : (thread P L g).D} (hJ : (table P L).J g σ) (hi : (thread P L g).inv σ)
    (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hr : 103 ≤ e.pc ∧ e.pc < 1842) :
    ∃ d n, σ = (.inr ⟨.inl .wg0, d⟩, n) ∧ (n .ub = 0 → Wg0.Ref P L g d (fun c => n (.wg0 c))) ∧
      Wg0.Ev P L g (warpW L g) d e ∧ warp L g < 4 := by
  have h := state_role hJ hi
  rw [← hpc] at h
  cases h with
  | wg0 d n hR hw _ _ => exact ⟨d, n, rfl, hR, hev, hw⟩
  | _ => exfalso; omega

/-- **A state at a pc of the MMA code** (pcs 1850–2161) is an MMA state, not a hand-back, of a
lane of warp 4, with the role's reference invariant at its counts and its event's shape. -/
theorem mma_state {σ : (thread P L g).D} (hJ : (table P L).J g σ) (hi : (thread P L g).inv σ)
    (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hr : 1850 ≤ e.pc ∧ e.pc < 2162) :
    ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .mma, d⟩⟩, n) ∧
      (n .ub = 0 → Mma.Ref L g d (fun c => n (.mma c))) ∧ Mma.Ev L g d e ∧
      (∀ i, d.site ≠ .leave i) ∧
      warp L g = 4 := by
  have h := state_role hJ hi
  rw [← hpc] at h
  cases h with
  | mma d n hR _ hl hw _ _ => exact ⟨d, n, rfl, hR, hev, hl, hw⟩
  | _ => exfalso; omega

/-- **A state at a pc of the TMA code** (pcs 2162–2331) is a TMA state, not a hand-back, of a
lane of warp 5, with the role's reference invariant at its counts, its launch facts and its
event's shape. -/
theorem tma_state {σ : (thread P L g).D} (hJ : (table P L).J g σ) (hi : (thread P L g).inv σ)
    (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hr : 2162 ≤ e.pc ∧ e.pc < 2332) :
    ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .tma, d⟩⟩, n) ∧
      (n .ub = 0 → Tma.Ref L g d (fun c => n (.tma c))) ∧ Tma.SiteOk P L g d ∧ Tma.Ev L g d e ∧
      (∀ i, d.site ≠ .leave i) ∧ warp L g = 5 := by
  have h := state_role hJ hi
  rw [← hpc] at h
  cases h with
  | tma d n hR hok hl hw _ _ => exact ⟨d, n, rfl, hR, hok, hev, hl, hw⟩
  | _ => exfalso; omega

/-- **A state at a pc of the index code** (pcs 2332–2586) is an index state of a lane of warp 7,
with the role's reference invariant at its counts and its event's shape. -/
theorem index_state {σ : (thread P L g).D} (hJ : (table P L).J g σ) (hi : (thread P L g).inv σ)
    (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hr : 2332 ≤ e.pc ∧ e.pc < 2587) :
    ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n) ∧
      (n .ub = 0 → Index.Ref P L g d (fun c => n (.index c))) ∧ Index.Ev P L g d e ∧
      warp L g = 7 := by
  have h := state_role hJ hi
  rw [← hpc] at h
  cases h with
  | index d n hR hw _ _ => exact ⟨d, n, rfl, hR, hev, hw⟩
  | _ => exfalso; omega

/-- **A state at a pc of warpgroup 2's code** (pcs 2606–3610) is a warpgroup-2 state of a lane of
warps 8–11, with the role's reference invariant at its counts and its event's shape. -/
theorem dequant_state {σ : (thread P L g).D} (_hp : Pre P L m) (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hr : 2606 ≤ e.pc ∧ e.pc < 3611) :
    ∃ d n, σ = (.inr ⟨.inl .dequant, d⟩, n) ∧
      (n .ub = 0 → Dequant.Ref L g d (fun c => n (.dequant c))) ∧
      Dequant.Ev L g d e ∧ 8 ≤ warp L g ∧ warp L g < 12 := by
  have h := state_role hJ hi
  rw [← hpc] at h
  cases h with
  | dequant d n hR hw _ _ => exact ⟨d, n, rfl, hR, hev, hw.1, hw.2⟩
  | _ => exfalso; omega

/-- **A trace event at a pc of warpgroup 0's code** is fired from a warpgroup-0 state whose
reference invariant holds at the thread's prefix counts. -/
theorem wg0_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 103 ≤ e.pc ∧ e.pc < 1842) :
    ∃ d : (wg0Code P L g (warpW L g)).D,
      Wg0.Ref P L g d (fun c => ((X.tr g).take k).countP (Wg0.cls c)) ∧
      Wg0.Ev P L g (warpW L g) d e ∧ warp L g < 4 := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, hE, hw⟩ := wg0_state hJ hi hev hpc hr
  have hR := hR (state_ub hX hσ he)
  rw [counts hσ Cls.wg0] at hR
  exact ⟨d, hR, hE, hw⟩

/-- **A trace event at a pc of the MMA code** is fired from an MMA state whose reference invariant
holds at the thread's prefix counts. -/
theorem mma_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1850 ≤ e.pc ∧ e.pc < 2162) :
    ∃ d, Mma.Ref L g d (fun c => ((X.tr g).take k).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      (∀ i, d.site ≠ .leave i) ∧ warp L g = 4 := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, hE, hl, hw⟩ := mma_state hJ hi hev hpc hr
  have hR := hR (state_ub hX hσ he)
  rw [counts hσ Cls.mma] at hR
  exact ⟨d, hR, hE, hl, hw⟩

/-- **A trace event at a pc of the TMA code** is fired from a TMA state whose reference invariant
holds at the thread's prefix counts. -/
theorem tma_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2162 ≤ e.pc ∧ e.pc < 2332) :
    ∃ d, Tma.Ref L g d (fun c => ((X.tr g).take k).countP (Tma.cls c)) ∧
      Tma.SiteOk P L g d ∧ Tma.Ev L g d e ∧ (∀ i, d.site ≠ .leave i) ∧ warp L g = 5 := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, hok, hE, hl, hw⟩ := tma_state hJ hi hev hpc hr
  have hR := hR (state_ub hX hσ he)
  rw [counts hσ Cls.tma] at hR
  exact ⟨d, hR, hok, hE, hl, hw⟩

/-- **A trace event at a pc of the index code** is fired from an index state whose reference
invariant holds at the thread's prefix counts. -/
theorem index_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2332 ≤ e.pc ∧ e.pc < 2587) :
    ∃ d, Index.Ref P L g d (fun c => ((X.tr g).take k).countP (Index.cls c)) ∧
      Index.Ev P L g d e ∧ warp L g = 7 := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, hE, hw⟩ := index_state hJ hi hev hpc hr
  have hR := hR (state_ub hX hσ he)
  rw [counts hσ Cls.index] at hR
  exact ⟨d, hR, hE, hw⟩

/-- **A trace event at a pc of warpgroup 2's code** is fired from a warpgroup-2 state whose
reference invariant holds at the thread's prefix counts. -/
theorem dequant_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2606 ≤ e.pc ∧ e.pc < 3611) :
    ∃ d, Dequant.Ref L g d (fun c => ((X.tr g).take k).countP (Dequant.cls c)) ∧
      Dequant.Ev L g d e ∧ 8 ≤ warp L g ∧ warp L g < 12 := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, hE, hw⟩ := dequant_state hp hJ hi hev hpc hr
  have hR := hR (state_ub hX hσ he)
  rw [counts hσ Cls.dequant] at hR
  exact ⟨d, hR, hE, hw⟩

/-- **The MMA state behind a next event** at a pc of the MMA code, with the role's reference
invariant at the trace's counts, which hold no undefined behaviour. -/
theorem next_mma (hp : Pre P L m) (hFw : Follow P L X)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1850 ≤ e.pc ∧ e.pc < 2162) :
    ∃ d, Mma.Ref L g d (fun c => (X.tr g).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      (∀ i, d.site ≠ .leave i) ∧ (X.tr g).countP (Mma.cls .ub) = 0 := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨d, n, rfl, hR, hE, hl, -⟩ := mma_state hJ hi hev hpc hr
  have hR := hR (by
    obtain ⟨Y, hY, hpre, he⟩ := hn
    have hσY : threadStateAt P L Y g (X.tr g).length = some (some (_, n)) :=
      (trace_state_congr (by rw [hpre, List.take_length])).trans hσ
    exact state_ub hY hσY he)
  have hc : (fun c => n (.mma c)) = fun c => (X.tr g).countP (Mma.cls c) :=
    funext fun c => (state_count hσ (.mma c)).trans (by rw [List.take_length]; rfl)
  rw [hc] at hR
  refine ⟨d, hR, hE, hl, List.countP_eq_zero.mpr fun f hf hcl => ?_⟩
  obtain ⟨Y, hY, hpre, he⟩ := hn
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf
  have hYj : Y.get (g, j) = some f := by
    show (Y.tr g)[j]? = some f
    rw [← List.getElem?_take_of_lt hj, hpre, List.getElem?_eq_getElem hj, hfj]
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | ub fl =>
    have := ubLast hY hYj he
    omega
  | wait l q ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf] at hcl
  | tc t => cases t <;> simp [Mma.cls, Mma.kindOf] at hcl
  | _ => simp [Mma.cls, Mma.kindOf] at hcl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

section

public section

/-! # A lane's synchronizing events are its role's

The general part of "a lane of the role's warps polls, arrives, commits and issues only at pcs of
its role, so its trace-level prefix counts are the role's ledger counts":

* `lane_role`: a synchronizing event (`PollCommit`: a successful poll, a commit, a tensor issue
  or an mbarrier arrival) of a lane is fired from a state of a working role (`RoleAt`), at a pc
  of no quiet role (the startup, warpgroup 1's head and idle code fire none);
* `count_role`: if every synchronizing event of a lane is at a pc of the role (`inRole`), the
  lane's prefix count of a synchronizing predicate `p` is the role's ledger count of the class
  that is `p` inside the role; `okPoll_sync`, `arrives_sync`, `commits_sync`, `issues_sync` are
  the four predicates' side conditions;
* `take_noUb_of`: no event before a thread's event is undefined behaviour.

A role's instance (`Common/{Mma,Tma,Dequant,Wg0}Lane.lean`) proves `<lane>_inRole` from
`lane_role` (its `RoleAt` case, the exit's shape, `omega` on the warp for the others) and each
count by `count_role` with its class's `cls` unfolding. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g j : Nat} {f : Event}

/-- **The role of a synchronizing event**: fired from a state of a working role, at a pc of no
startup, head or idle state. -/
theorem lane_role (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hf : X.get (g, j) = some f) (hk : PollCommit f) :
    ∃ σ, RoleAt P L g f.pc σ ∧ (table P L).Ev g σ f ∧ 103 ≤ f.pc ∧ f.pc ≠ 1842 ∧
      f.pc ≠ 1843 ∧ ∀ s n, σ ≠ (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, s⟩⟩, n) := by
  have no : ∀ K : Kind, f.kind = K → ¬ PollCommitK K → False := fun K hK hn =>
    hn (hK ▸ hk)
  have hub : ∀ fl, f.kind ≠ .ub fl := fun fl h => no _ h (by simp [PollCommitK])
  obtain ⟨σ, -, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw hf hub
  have h := state_role hJ hi
  rw [← hpc] at h
  refine ⟨σ, h, hev, ?_⟩
  cases h with
  | startup d n _ _ hx _ _ =>
    exfalso
    obtain ⟨site, x1, x2⟩ := d
    cases site with
    | sh j => fin_cases j <;> obtain ⟨r, ok, hk⟩ := hev <;> exact no _ hk (by simp [PollCommitK])
    | elect j => obtain ⟨inst, ld, -, hk⟩ := hev; exact no _ hk (by simp [PollCommitK])
    | init n => exact no _ hev (by simp [PollCommitK])
    | fence | alloc | relinq | bar => exact no _ hev (by simp [PollCommitK])
    | allocSt => obtain ⟨col, -, hk⟩ := hev; exact no _ hk (by simp [PollCommitK])
    | ld =>
      rcases hev with ⟨a, bs, hk, -⟩ | ⟨fl, hk⟩
      · exact no _ hk (by simp [PollCommitK])
      · exact hub fl hk
    | trap => exact (hub _ hev).elim
    | enter r => simp [Startup.exitOf] at hx
  | head s n hs =>
    exfalso
    rcases hs with rfl | rfl
    · obtain ⟨inst, hk⟩ := hev
      exact no _ hk (by simp [PollCommitK])
    · obtain ⟨r, ok, hk⟩ := hev
      exact no _ hk (by simp [PollCommitK])
  | idle s n =>
    exfalso
    cases s with
    | ldA | ldB =>
      rcases hev with ⟨a, bs, hk⟩ | ⟨fl, hk⟩
      · exact no _ hk (by simp [PollCommitK])
      · exact hub fl hk
    | bar | ret => exact no _ hev (by simp [PollCommitK])
  | _ => exact ⟨by omega, by omega, by omega, fun s n h => by cases h⟩

/-- **A lane's count of a synchronizing predicate is its role's**: every synchronizing event of
the lane is at a pc of the role, and inside the role the class `c` is the predicate `p`. -/
theorem count_role {inRole p c : Event → Bool}
    (hin : ∀ j f, X.get (g, j) = some f → PollCommit f → inRole f = true)
    (hps : ∀ f, p f = true → PollCommit f) (hc : ∀ f, c f = (inRole f && p f)) (k : Nat) :
    ((X.tr g).take k).countP p = ((X.tr g).take k).countP c := by
  refine List.countP_congr fun f hf => ?_
  obtain ⟨j, hj⟩ := get_of_mem_take hf
  rw [hc]
  constructor
  · intro h
    simp [hin j f hj (hps f h), h]
  · intro h
    simp only [Bool.and_eq_true] at h
    exact h.2

/-- A successful poll synchronizes. -/
theorem okPoll_sync {l : Loc} (h : okPoll l f = true) : PollCommit f := by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | wait l' q ok a sc => cases ok <;> simp_all [PollCommit, PollCommitK, sourceWaitSuccess]
  | _ => simp [sourceWaitSuccess] at h

/-- An arrival synchronizes. -/
theorem arrives_sync {l : Loc} (h : arrivesOn l f = true) : PollCommit f := by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | arrive l' tx c r sc => exact .inr (.inr (.inr ⟨l', tx, c, r, sc, rfl⟩))
  | _ => simp [sourceArrive] at h

/-- A commit synchronizes. -/
theorem commits_sync {l : Loc} (h : MbarRow.commitsTo l f = true) : PollCommit f := by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | tc t =>
    cases t with
    | commit s => exact .inr (.inl ⟨s, rfl⟩)
    | _ => simp [MbarRow.commitsTo] at h
  | _ => simp [MbarRow.commitsTo] at h

/-- A tensor issue synchronizes. -/
theorem issues_sync {l : Loc} (h : issuesTo l f = true) : PollCommit f := by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | tensorIssue a s => exact .inr (.inr (.inl ⟨a, s, rfl⟩))
  | _ => simp [issuesTo] at h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A lane with an event of a sub-role's code after its election won it

The sub-role-independent part of "a lane of warpgroup 1's MMA or TMA warp with an event after the
election won it, and stays in the sub-role": the thread machine never leaves the idle code or a
stub (`IdleR`, `idle_next`) nor a region of a sub-role `j` kept by `j`'s steps without a hand-back
(`SubR`, `sub_next`), and a region it does not leave holds at every later state
(`region_stays`). So a lane whose election step at index `j` would enter the idle region, but that
is outside it at a later index, is the election's leader (`won_of`). A sub-role's instance
(`Common/MmaWon.lean`) supplies its election count, the shape of its election event, its losing
step and the step fact that keeps its post-election region (`Mma.succ_post`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- The idle region of the thread machine: warpgroup 1's idle code or a stub. -/
@[expose]
def IdleR : (thread P L g).D → Prop
  | (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, _⟩⟩, _) => True
  | (.inr ⟨.inl .wg1, .inr ⟨.inr _, _⟩⟩, _) => True
  | (.inr ⟨.inr _, _⟩, _) => True
  | _ => False

/-- **The thread machine stays in the idle region.** -/
theorem idle_next {σ σ' : (thread P L g).D} (h : IdleR σ) {f : Event}
    (hn : (thread P L g).toMachine.next (some σ) f = some (some σ')) : IdleR σ' := by
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d'⟩
  · exact h.elim
  · cases i with
    | wg1 =>
      rcases d' with s | ⟨j | r, d⟩
      · exact h.elim
      · cases j with
        | idle =>
          simp only [V5.SiteMachine.toMachine] at hn
          simp at hn
          obtain ⟨a, -, rfl⟩ := hn
          simp [V5.SiteMachine.backEnter, wg1Return, subBack, IdleR]
        | _ => exact h.elim
      · simp [V5.SiteMachine.toMachine] at hn
    | _ => exact h.elim
  · simp [V5.SiteMachine.toMachine] at hn

/-- **A region the thread's steps keep**: from a state in it at index `j`, every later state of
the thread is in it, when each step of the thread from index `j` on (from a state in the region,
on the thread's event there) keeps it. -/
theorem region_stays_ev (R : (thread P L g).D → Prop) {j : Nat}
    (hc : ∀ {i : Nat} {σ σ' : (thread P L g).D} {f : Event}, j ≤ i →
      threadStateAt P L X g i = some (some σ) → R σ → (X.tr g)[i]? = some f →
      (thread P L g).toMachine.next (some σ) f = some (some σ') → R σ')
    {σ : (thread P L g).D}
    (hj : threadStateAt P L X g j = some (some σ)) (hI : R σ) :
    ∀ i, j ≤ i → ∀ σ', threadStateAt P L X g i = some (some σ') → R σ' := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro σ' h
    rw [hj] at h
    cases h
    exact hI
  | succ i hji ih =>
    intro σ' h
    cases hg : (X.tr g)[i]? with
    | none =>
      have hl : (X.tr g).length ≤ i := List.getElem?_eq_none_iff.mp hg
      rw [threadState_of_le (by omega), ← threadState_of_le hl] at h
      exact ih σ' h
    | some f =>
      rw [threadState_succ (P := P) (L := L) hg] at h
      cases hi : threadStateAt P L X g i with
      | none => simp [hi] at h
      | some o =>
        rw [hi] at h
        cases o with
        | none => simp [V5.SiteMachine.toMachine] at h
        | some σ0 => exact hc hji hi (ih σ0 hi) hg h

/-- **A region the thread machine does not leave**: from a state in it, every later state of
the thread is in it. -/
theorem region_stays (R : (thread P L g).D → Prop)
    (hc : ∀ {σ σ' : (thread P L g).D}, R σ → ∀ {f : Event},
      (thread P L g).toMachine.next (some σ) f = some (some σ') → R σ')
    {j : Nat} {σ : (thread P L g).D}
    (hj : threadStateAt P L X g j = some (some σ)) (hI : R σ) :
    ∀ i, j ≤ i → ∀ σ', threadStateAt P L X g i = some (some σ') → R σ' :=
  region_stays_ev R (fun _ _ hR _ hn => hc hR hn) hj hI

/-- An event of the lane's first `k` is an event of the lane before `k`. -/
theorem get_lt_of_mem_take {f : Event} (hf : f ∈ (X.tr g).take k) :
    ∃ j < k, X.get (g, j) = some f := by
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf
  have hjk : j < k := by simp only [List.length_take] at hj; omega
  refine ⟨j, hjk, ?_⟩
  show (X.tr g)[j]? = some f
  rw [← List.getElem?_take_of_lt hjk, List.getElem?_eq_getElem hj, hfj]

/-- **A region of sub-role `j`**: its states with `Q`. -/
@[expose]
def SubR (j : SubEntry) (Q : (subFrag P L g j).D → Prop) (σ : (thread P L g).D) : Prop :=
  ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl j, d⟩⟩, n) ∧ Q d

/-- **A step of sub-role `j`** that hands nothing back stays in `j`'s code. -/
theorem sub_step {j : SubEntry} {d : (subFrag P L g j).D} {n : Cls → Nat} {f : Event}
    {σ' : (thread P L g).D}
    (hn : (thread P L g).toMachine.next (some (.inr ⟨.inl .wg1, .inr ⟨.inl j, d⟩⟩, n)) f =
      some (some σ'))
    (hb : ∀ a, (wg1PartTable P L g (Sum.inl j)).next d f =
      some (some a) → subBack P L g j a = none) :
    ∃ a, (wg1PartTable P L g (Sum.inl j)).next d f =
      some (some a) ∧ σ' = (.inr ⟨.inl .wg1, .inr ⟨.inl j, a⟩⟩, V5.SiteMachine.bump cls n f) := by
  simp only [V5.SiteMachine.toMachine] at hn
  simp at hn
  obtain ⟨a, ha, rfl⟩ := hn
  have ha' : (wg1Parts P L g (.inl j)).next d f = some (some a) := ha
  rw [wg1Part_next] at ha'
  refine ⟨a, ha', ?_⟩
  simp [V5.SiteMachine.backEnter, hb a ha']

/-- **The thread machine stays in a region of sub-role `j`** whose steps keep `Q` and hand
nothing back. -/
theorem sub_next {j : SubEntry} {Q : (subFrag P L g j).D → Prop}
    (hQ : ∀ {d a : (subFrag P L g j).D} {f : Event}, Q d →
      (wg1PartTable P L g (Sum.inl j)).next d f =
        some (some a) → Q a ∧ subBack P L g j a = none)
    {σ σ' : (thread P L g).D} (h : SubR j Q σ) {f : Event}
    (hn : (thread P L g).toMachine.next (some σ) f = some (some σ')) : SubR j Q σ' := by
  obtain ⟨d, n, rfl, hd⟩ := h
  obtain ⟨a, ha, rfl⟩ := sub_step hn fun a ha => (hQ hd ha).2
  exact ⟨a, _, rfl, (hQ hd ha).1⟩

/-- **A lane outside the idle region after its election step won the election**: if the step at
index `j` (an election with leader `ld`) enters the idle region unless the lane is the leader,
and the lane's state at a later index `k` is outside it, the lane is the leader. -/
theorem won_of {j : Nat} {pc mk inst ld : Nat} {σj σ : (thread P L g).D}
    (hj : X.get (g, j) = some ⟨pc, .elect mk inst ld⟩) (hjk : j < k)
    (hσj : threadStateAt P L X g j = some (some σj))
    (hσ : threadStateAt P L X g k = some (some σ)) (hout : ¬ IdleR σ)
    (hnone : (thread P L g).toMachine.next (some σj) ⟨pc, .elect mk inst ld⟩ ≠ some none)
    (hlose : PTX.laneOf L g ≠ ld → ∀ σ1,
      (thread P L g).toMachine.next (some σj) ⟨pc, .elect mk inst ld⟩ = some (some σ1) →
        IdleR σ1) :
    PTX.laneOf L g = ld := by
  by_contra hld
  have hn : threadStateAt P L X g (j + 1) =
      (thread P L g).toMachine.next (some σj) ⟨pc, .elect mk inst ld⟩ := by
    rw [threadState_succ (P := P) (L := L) hj, hσj]
    rfl
  cases hn' : (thread P L g).toMachine.next (some σj) ⟨pc, .elect mk inst ld⟩ with
  | none =>
    rw [hn'] at hn
    have := threadState_none_mono hn (show j + 1 ≤ k by omega)
    rw [hσ] at this
    cases this
  | some o =>
    cases o with
    | none => exact hnone hn'
    | some σ1 =>
      rw [hn'] at hn
      exact hout (region_stays IdleR idle_next hn (hlose hld σ1 hn') k (by omega) _ hσ)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The index warp does not stop at its length loads
-- domain: consistent

The index warp is at a length load only when the load's pointer is set (`ixLenOk`, kept along the
thread by `ix_ok`: the first state `ixFirst` and the step after the first length `ixAfterA`
test the pointers, no other step goes to a length load). There the load reads the row's 32-bit
word in a consistent execution (`ix_topk`, `ix_extra`, `Index/Nc.lean`), so the machine goes on
(`ix_live`, `Common/IndexNoStop.lean`). So the recorded length words
are the launch's (`ixLenOk` off the length loads, `Index.words_step` for the other steps) and the
role's block count is the CTA's (`ix_rounds`: `roundsOf d.c.l0 d.c.l1 = blocksOf`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The words an index state has recorded**: at a length load its pointer is set and the
other length is the parameter or the loaded word; elsewhere both words are the launch's. -/
@[expose]
def ixLenOk (P : Params) (L : Launch) (g : Nat) (d : Index.D) : Prop :=
  match d.site with
  | .lenA => eqz64 (pw8 (P.topkLenBase.getD 0)) = false ∧ d.c.l1 = pw P.extra_topk
  | .lenB => eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false ∧ d.c.l0 = lenWA P L (g / L.block)
  | _ => d.c.l0 = lenWA P L (g / L.block) ∧ d.c.l1 = lenWB P L (g / L.block)

/-- The words of a state off the length loads. -/
theorem ix_words_of {d : Index.D} (hA : d.site ≠ .lenA) (hB : d.site ≠ .lenB)
    (h : ixLenOk P L g d) :
    d.c.l0 = lenWA P L (g / L.block) ∧ d.c.l1 = lenWB P L (g / L.block) := by
  obtain ⟨site, el, ac, c⟩ := d
  cases site with
  | lenA => exact absurd rfl hA
  | lenB => exact absurd rfl hB
  | _ => exact h

private theorem ok_of {d : Index.D} (hA : d.site ≠ .lenA) (hB : d.site ≠ .lenB)
    (h0 : d.c.l0 = lenWA P L (g / L.block)) (h1 : d.c.l1 = lenWB P L (g / L.block)) :
    ixLenOk P L g d := by
  obtain ⟨site, el, ac, c⟩ := d
  cases site with
  | lenA => exact absurd rfl hA
  | lenB => exact absurd rfl hB
  | _ => exact ⟨h0, h1⟩

private theorem ok_lens {c : IxCtl} (h0 : c.l0 = lenWA P L (g / L.block))
    (h1 : c.l1 = lenWB P L (g / L.block)) : ixLenOk P L g (ofC (ixLens c)) := by
  obtain ⟨k0, k1, kA, kB⟩ := kw_lens c
  exact ok_of kA kB (k0.trans h0) (k1.trans h1)

/-- After the top-k length (the parameter or the loaded word `a`). -/
private theorem ok_afterA {c : IxCtl} (h0 : c.l0 = lenWA P L (g / L.block))
    (h1 : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = true → c.l1 = lenWB P L (g / L.block)) :
    ixLenOk P L g (ofC (ixAfterA P c)) := by
  unfold ixAfterA
  split
  · exact ok_lens h0 (h1 ‹_›)
  · rename_i h
    exact ⟨by simpa using h, h0⟩

/-- The index warp's first state. -/
theorem ix_ok_init (hp : Pre P L m) : ixLenOk P L g (ofC (ixFirst P L g)) := by
  unfold ixFirst
  simp only [batch_in hp g, Bool.false_eq_true, ite_false]
  split
  · rename_i hA
    exact ok_afterA (by simp only [lenWA, hA, ite_true]) fun hB => by
      simp only [lenWB, hB, ite_true]
  · rename_i h
    exact ⟨by simpa using h, rfl⟩

/-- **The thread state behind an index event.** -/
theorem ix_fired (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {d : Index.D} {n : Cls → Nat} {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f)
    (hσ : threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n))) :
    ∃ t ins o, (Index.sites P L g).AtD d t ∧ (Index.sites P L g).inv d ∧
      kernel.code[(Index.sites P L g).pc d]? = some ins ∧
      Fires ((Index.sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨t, ins, o, hat, hi, hc, hf⟩ :=
    thread_fired_site hp hX he hσ hub
  exact ⟨t, ins, o, hat, hi.1, hc, hf⟩

/-- **A step keeps `ixLenOk`**, in a consistent execution (the length loads read the row's
words). -/
private theorem ix_ok_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {d d' : Index.D} {n : Cls → Nat} {i : Nat} {f : Event}
    (hσ : threadStateAt P L X g i =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)))
    (hf : (X.tr g)[i]? = some f) (hok : ixLenOk P L g d) (h : succ P L g d f = some (some d')) :
    ixLenOk P L g d' := by
  have hget : X.get (g, i) = some f := hf
  have nc {s : IxSite} (hs : d.site = s) (hs' : s = .lenA ∨ s = .lenB) : ∀ fl, f.kind ≠ .ub fl := by
    intro fl hk
    rcases hs' with rfl | rfl <;> simp [succ, lenNext, hs, hk] at h
  by_cases hA : d.site = .lenA
  · obtain ⟨t, ins, o, hat, hi, hc, hf'⟩ := ix_fired hp hX hget (nc hA (.inl rfl)) hσ
    have hok' := hok
    simp only [ixLenOk, hA] at hok'
    rw [ix_topk hp hX hget hat hi hc hf' hok'.1 hA, Option.some.injEq, Option.some.injEq] at h
    subst h
    refine ok_afterA (by simp [lenWA, hok'.1, rowOf_cta]) fun hB => ?_
    simp only [lenWB, hB, ite_true]
    exact hok'.2
  by_cases hB : d.site = .lenB
  · obtain ⟨t, ins, o, hat, hi, hc, hf'⟩ := ix_fired hp hX hget (nc hB (.inr rfl)) hσ
    have hok' := hok
    simp only [ixLenOk, hB] at hok'
    rw [ix_extra hp hX hget hat hi hc hf' hok'.1 hB, Option.some.injEq, Option.some.injEq] at h
    subst h
    exact ok_lens hok'.2 (by simp [lenWB, hok'.1, rowOf_cta])
  obtain ⟨k0, k1, kA, kB⟩ := words_step h hA hB
  obtain ⟨w0, w1⟩ := ix_words_of hA hB hok
  exact ok_of kA kB (k0.trans w0) (k1.trans w1)

/-- Only lanes `0 mod 4` reach the validity byte's store. -/
@[expose]
def IxSkip (L : Launch) (g : Nat) (d : Index.D) : Prop :=
  d.site = .bA ∨ d.site = .bB → ixSkipB L g = false

/-- A site before a block's poll is no validity byte's store. -/
private theorem skip_of_zero {d : Index.D} (h : incW d.site = 0) : IxSkip L g d := by
  rintro (h' | h') <;> simp [h', incW] at h

/-- A site other than the validity byte's store. -/
private theorem skip_ne {d : Index.D} (h1 : d.site ≠ .bA) (h2 : d.site ≠ .bB) : IxSkip L g d := by
  rintro (h | h) <;> simp_all

private theorem w_lens (c : IxCtl) : incW (ixLens c).1 = 0 := by
  unfold ixLens
  dsimp only
  split
  · obtain ⟨-, -, h⟩ := zero_noMain { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 }
    exact h
  · rfl

private theorem w_afterA (c : IxCtl) : incW (ixAfterA P c).1 = 0 := by
  unfold ixAfterA
  split
  · exact w_lens c
  · rfl

/-- A length load's successor is its continuation at the loaded word. -/
private theorem len_succ {f : Event} {F : BitVec 64 → Index.D} {d' : Index.D}
    (h : lenNext f F = some (some d')) : ∃ x, d' = F x := by
  unfold lenNext at h
  split at h
  · unfold ncWordNext at h
    split at h
    · simp only [Option.some.injEq] at h
      exact ⟨_, h.symm⟩
    all_goals cases h
  · cases h

/-- **The validity byte's store is reached only through `afterSt`.** -/
private theorem skip_step {d d' : Index.D} {f : Event} (hs : IxSkip L g d)
    (h : succ P L g d f = some (some d')) : IxSkip L g d' := by
  obtain ⟨site, el, ac, c⟩ := d
  have hz : ∀ p : IxSite × IxCtl, incW p.1 = 0 → IxSkip L g (ofC p) := fun _ h => skip_of_zero h
  have hpair : ∀ {s : IxSite} {nx : BitVec 64 → BitVec 64 → Index.D}, s ≠ .bA → s ≠ .bB →
      (∀ y0 y1, IxSkip L g (nx y0 y1)) → ncPair f ⟨s, el, ac, c⟩ nx = some (some d') →
      IxSkip L g d' := by
    intro s nx h1 h2 hn h
    obtain ⟨y, rfl⟩ := ncPair_some h
    rcases ldNext_cases ⟨s, el, ac, c⟩ y nx with ⟨h3, -⟩ | ⟨y0, y1, h3⟩
    · exact skip_ne (by rw [h3]; exact h1) (by rw [h3]; exact h2)
    · rw [h3]
      exact hn y0 y1
  have hpoll : ∀ {s t : IxSite}, s ≠ .bA → s ≠ .bB → t ≠ .bA → t ≠ .bB →
      poll f ⟨s, el, ac, c⟩ t = some (some d') → IxSkip L g d' := by
    intro s t h1 h2 h3 h4 h
    simp only [poll] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      split
      · exact skip_ne h3 h4
      · exact skip_ne h1 h2
    · cases h
  cases site <;> simp only [succ] at h
  · obtain ⟨x, rfl⟩ := len_succ h
    exact hz _ (w_afterA _)
  · obtain ⟨x, rfl⟩ := len_succ h
    exact hz _ (w_lens _)
  · exact hpair (by decide) (by decide) (fun y0 y1 => by
      obtain ⟨-, -, hw⟩ := zero_afterPre { c with m0 := y0, m1 := y1 }
      exact hz _ hw) h
  · exact hpair (by decide) (by decide) (fun _ _ => hz _ rfl) h
  · exact hpoll (by decide) (by decide) (by decide) (by decide) h
  · obtain ⟨r, rfl⟩ := shflNext_some h
    exact skip_ne (by simp) (by simp)
  · obtain ⟨r, rfl⟩ := shflNext_some h
    exact skip_ne (by simp) (by simp)
  · simp only [Option.some.injEq] at h
    subst h
    rcases stNext_cases ⟨.stA, el, ac, c⟩ (ofC (afterSt L g .bA .arrA, c)) with ⟨h3, -⟩ | h3
    · exact skip_ne (by rw [h3]; simp) (by rw [h3]; simp)
    · rw [h3]
      unfold afterSt
      split
      · exact skip_ne (by simp) (by simp)
      · intro _
        simp_all
  · simp only [Option.some.injEq] at h
    subst h
    exact skip_ne (by simp) (by simp)
  · simp only [Option.some.injEq] at h
    subst h
    obtain ⟨-, -, hw, -⟩ := keeps_mainEnd c
    exact hz _ hw
  · exact hpair (by decide) (by decide) (fun y0 y1 => by
      obtain ⟨-, -, hw, -⟩ := keeps_afterXpre { c with e0 := y0, e1 := y1 }
      exact hz _ hw) h
  · exact hpair (by decide) (by decide) (fun _ _ => hz _ rfl) h
  · exact hpoll (by decide) (by decide) (by decide) (by decide) h
  · obtain ⟨r, rfl⟩ := shflNext_some h
    exact skip_ne (by simp) (by simp)
  · obtain ⟨r, rfl⟩ := shflNext_some h
    exact skip_ne (by simp) (by simp)
  · simp only [Option.some.injEq] at h
    subst h
    rcases stNext_cases ⟨.stB, el, ac, c⟩ (ofC (afterSt L g .bB .arrB, c)) with ⟨h3, -⟩ | h3
    · exact skip_ne (by rw [h3]; simp) (by rw [h3]; simp)
    · rw [h3]
      unfold afterSt
      split
      · exact skip_ne (by simp) (by simp)
      · intro _
        simp_all
  · simp only [Option.some.injEq] at h
    subst h
    exact skip_ne (by simp) (by simp)
  · simp only [Option.some.injEq] at h
    subst h
    obtain ⟨-, -, hw, -⟩ := keeps_xEnd c
    exact hz _ hw
  · simp only [Option.some.injEq] at h
    subst h
    exact skip_ne (by simp) (by simp)
  · cases h

/-- The index states with `ixLenOk` at an element of their site. -/
@[expose]
def IxR (P : Params) (L : Launch) (g : Nat) (σ : (thread P L g).D) : Prop :=
  ∀ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n) →
    ixLenOk P L g d ∧ d.el < d.site.elems ∧ IxSkip L g d

/-- Warpgroup 1's head enters the index warp at its first state. -/
private theorem enter_sub (hp : Pre P L m) {p : (wg1HeadCode P L g).D} {d : Index.D}
    (h : V5.SiteMachine.enter (Wg1.headSiteMachine .deferred P L g) (wg1Parts P L g)
      (selectRole (wg1Enter P L g) (subSel P L g)) p = .inr ⟨.inl .index, d⟩) :
    ixLenOk P L g d ∧ d.el < d.site.elems ∧ IxSkip L g d := by
  unfold V5.SiteMachine.enter at h
  split at h
  · rename_i i _
    simp only [Sum.inr.injEq] at h
    cases i with
    | inl e =>
      cases e <;> simp only [Sigma.mk.inj_iff, Sum.inl.injEq, reduceCtorEq, false_and] at h
      obtain ⟨-, h2⟩ := h
      cases eq_of_heq h2
      obtain ⟨-, -, hz⟩ := zero_first P L g
      exact ⟨ix_ok_init hp, IxSite.elems_pos _, skip_of_zero hz⟩
    | inr r => simp at h
  · simp at h

/-- The startup enters warpgroup 1 at its first state. -/
private theorem enter_top (hp : Pre P L m) {s : (startupCode P L g).D} {d : Index.D}
    {n n' : Cls → Nat}
    (h : (enterTable (startupCode P L g) (threadPartTable P L g)
      (selectRole (startupEnter P L g) (sel P L g)) s, n) =
      (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n')) :
    ixLenOk P L g d ∧ d.el < d.site.elems ∧ IxSkip L g d := by
  unfold enterTable V5.SiteMachine.enter at h
  split at h
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
    obtain ⟨h1, -⟩ := h
    rename_i i _
    cases i with
    | inl e =>
      cases e <;> simp only [Sigma.mk.inj_iff, Sum.inl.injEq, reduceCtorEq, false_and] at h1
      obtain ⟨-, h2⟩ := h1
      exact enter_sub hp (eq_of_heq h2)
    | inr r => simp at h1
  · simp at h

/-- **The index warp's states have `ixLenOk`**, at an element of their site. -/
theorem ix_ok (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g k = some (some σ)) : IxR P L g σ := by
  refine region_stays_ev (IxR P L g) (j := 0) ?_ (threadState_zero ..) ?_ k
    (Nat.zero_le k) σ hσ
  · rintro i ⟨s | ⟨r, x⟩, n⟩ σ' f - hσi hR hf hn d' n' rfl
    · simp only [V5.SiteMachine.toMachine] at hn
      cases hs : Startup.succ L g s f with
      | none => simp [hs] at hn
      | some o =>
        cases o with
        | none => simp [hs] at hn
        | some s' =>
          have heq := threadEnter_eq (P := P) (L := L) (g := g) s'
          simp only [hs, Option.map_some, Option.some.injEq, heq] at hn
          exact enter_top hp hn
    · rw [thread_next_part] at hn
      cases hs : (threadParts P L g r).next x f with
      | none => simp [hs] at hn
      | some o =>
        cases o with
        | none => rw [hs] at hn; cases hn
        | some a =>
          rw [hs] at hn
          have hpair := Option.some.inj (Option.some.inj hn)
          have hsum := Sum.inr.inj (congrArg Prod.fst hpair)
          obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.mp hsum
          cases eq_of_heq ha
          rcases x with h0 | ⟨j, d⟩
          · simp only [Option.map_eq_some_iff] at hs
            obtain ⟨a, -, a1, rfl, ha⟩ := hs
            exact enter_sub hp ha
          · simp only [Option.map_eq_some_iff] at hs
            obtain ⟨a, hj, a1, rfl, ha⟩ := hs
            unfold V5.SiteMachine.backEnter at ha
            split at ha
            · exact enter_sub hp ha
            · simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at ha
              obtain ⟨rfl, h2⟩ := ha
              cases eq_of_heq h2
              obtain ⟨hok, hel, hsk⟩ := hR _ _ rfl
              exact ⟨ix_ok_step hp hX hσi hf hok hj, el_step hj hel, skip_step hsk hj⟩
  · rintro d n h
    exact enter_top (s := (startupCode P L g).init) (n := fun _ => 0) hp h

/-- **The index lane's block count is the CTA's**: away from the length loads the blocks of its
recorded words are `blocksOf P L (g / L.block)`. -/
theorem ix_rounds (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {k : Nat}
    {d : Index.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X g k =
      some (some (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)))
    (hA : d.site ≠ .lenA) (hB : d.site ≠ .lenB) :
    roundsOf d.c.l0 d.c.l1 = blocksOf P L (g / L.block) := by
  obtain ⟨h0, h1⟩ := ix_words_of hA hB (ix_ok hp hX hσ d n rfl).1
  rw [h0, h1]
  rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end
