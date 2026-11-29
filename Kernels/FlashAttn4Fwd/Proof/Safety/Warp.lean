-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Assumptions
import Kernels.FlashAttn4Fwd.Audit.AssumptionSites
public import Kernels.FlashAttn4Fwd.Proof.Interface.WarpSync
public import Kernels.FlashAttn4Fwd.Spec
import Lemmas.Flow.PollLands
public import Lemmas.Flow.PollSynced

public section

/-! # Poll guards, warp-divergence safety, and `tcgen05` collective agreement -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Safety

open PTX PTX.Proof PTX.Assumption

noncomputable section

set_option maxRecDepth 100000

/-- Every guarded `bra.uni` or aligned instruction is the branch of a wait loop on the poll
right before it, and every poll is followed by its branch. -/
theorem poll_guards : kernel.pollGuardsOk = true := by decide +kernel

/-- Every poll branch is a site of `Assumptions.pollAgree`: the sites are all the guarded
`bra.uni` positions (`Assumptions.pollAgreeSites_ops`). -/
theorem poll_selected : ∀ pc, kernel.pollBranch pc = true →
    Assumptions.all.any (·.uniPoll pc) = true := by
  intro pc hpc
  obtain ⟨-, -, dst, neg, tgt, base, off, par, acq, sc, hcb, -⟩ := pollBranch_spec hpc
  have hm : pc ∈ Assumptions.pollAgreeSites := by
    rw [Assumptions.pollAgreeSites_ops.2]
    exact List.mem_map.mpr ⟨(_, pc), List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr hcb, rfl⟩, rfl⟩
  rw [Assumptions.all_uniPoll]
  exact List.contains_iff_mem.mpr hm

/-- The software `exp2` segments stop off the poll branches. -/
theorem segStops : kernel.segStopsOk cuteExp2 Assumptions.swExp2Sites = true := by
  decide +kernel

/-- **Every local step of the kernel's assumptions lands at the next position or off the poll
branches.** -/
theorem local_lands {L : Launch} : LocalLands kernel Assumptions.all L := by
  refine LocalLands.of_rules
    (RulesFrame.idealReal (RulesFrame.cons_none (fun _ _ _ _ => rfl)
      (RulesFrame.approxExact ?_)))
    (.cons (.of_none fun _ _ _ => rfl) (.cons (.of_none fun _ _ _ => rfl)
      (.cons (.of_none fun _ _ _ => rfl) (.cons (segmentExact_segLands segStops)
      (.cons pairEvenAt_segLands ?_)))))
  · repeat' first | exact RulesFrame.nil | refine RulesFrame.cons_none (fun _ _ _ _ => rfl) ?_
  · repeat' first | exact .nil | refine .cons (.of_none fun _ _ _ => rfl) ?_

/-- **No warp-divergent execution**, given synchronized polls (polls of different objects
ordered in the execution-dependency order; polls of one object exempt by
`Assumptions.pollAgree`). -/
theorem no_warpDivergent {L : Launch} {X : Execution}
    (hsync : PollSynced L kernel Assumptions.all X) :
    ¬ WarpDivergent L kernel Assumptions.all X :=
  not_warpDivergent_synced poll_guards local_lands hsync

section

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **An event of a launched thread other than undefined behaviour fires from a state of its
machine.** -/
theorem live_of_get (ht : ThreadFacts L X) (hX : Consistent L kernel asms mem0 X) {g k : Nat}
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ d, St L X g k = some (some d) :=
  Frame.event_state (C := code L) ht.sound hX ht.tracked he hub

/-- **Polls of one position by two lanes of a warp of different objects are ordered.** -/
theorem poll_synced (ht : ThreadFacts L X) (hX : Consistent L kernel asms mem0 X)
    (hw : WarpSyncFacts L X) : PollSynced L kernel asms X := by
  obtain ⟨R, hR⟩ := hw.poll_round
  refine PollSynced.of_rounds (warpKey L) R warpKey_eq (fun hg he => ?_)
    (fun pc h => poll_selected (pc + 1) h) hw.poll_order
  obtain ⟨d, hd⟩ := live_of_get ht hX he (by intro _ _ h; cases h)
  exact hR hg hd he

/-- **No warp-collective `tcgen05` mismatch**: two lanes of a warp at their `n`-th collective
event execute one instruction with the same operands (`tcgen05` divergence clause of
`AlignedMismatch`), and no lane of the warp exits before performing it (exit clause). -/
theorem no_tcMismatch (ht : ThreadFacts L X) (hX : Consistent L kernel asms mem0 X)
    (hw : WarpSyncFacts L X) :
    ¬ AlignedClass.tc.Divergent L kernel X ∧ ¬ AlignedClass.tc.Exited L kernel X := by
  obtain ⟨F, hF⟩ := hw.tc_seq
  obtain ⟨T, hlt, hex⟩ := hw.tc_count
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨g, kg⟩, ⟨h, kh⟩, n, pcg, pch, ke, kf, hsw, hgk, hhk, hge, hhe, hne⟩ :=
      (AlignedClass.divergent_tc_iff L).mp h
    obtain ⟨dg, hdg⟩ := live_of_get ht hX hge (by intro _ _ h; cases h)
    obtain ⟨dh, hdh⟩ := live_of_get ht hX hhe (by intro _ _ h; cases h)
    have h1 := hF (Frame.lt_of_get hX hge) hdg hge hgk
    have h2 := hF (Frame.lt_of_get hX hhe) hdh hhe hhk
    rw [warpKey_eq hsw, h2] at h1
    simp only [Prod.mk.injEq] at h1
    rcases hne with hne | hne
    · exact hne h1.1.symm
    · exact hne h1.2.symm
  · obtain ⟨⟨g, kg⟩, ⟨h, kh⟩, n, hsw, hgk, ⟨⟨pcx, hhx⟩, hle⟩⟩ :=
      (AlignedClass.exited_tc_iff L).mp h
    obtain ⟨ev, hev, hcoll⟩ := hgk.1
    obtain ⟨dg, hdg⟩ := live_of_get ht hX hev (by rintro pc f rfl; simp [isTcColl] at hcoll)
    have hn := hlt (Frame.lt_of_get hX hev) hdg hgk
    obtain ⟨dh, hdh⟩ := live_of_get ht hX hhx (by intro _ _ h; cases h)
    have hT := hex (Frame.lt_of_get hX hhx) hdh hhx
    rw [← warpKey_eq hsw] at hT
    have hsub : ((X.tr h).take kh).countP isTcColl ≤ (X.tr h).countP isTcColl :=
      (List.take_sublist _ _).countP_le
    simp only at hle hn hT
    omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Safety
