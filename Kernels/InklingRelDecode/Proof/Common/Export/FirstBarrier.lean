-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.RegIssueAny
import Lemmas.Hw.Step.BarArrival
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane

/-! ## Common.Export.BarZero -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof

private theorem halfRange_BarZero : BarRow.halfZeroSites.all (fun p =>
    (27<p && p<574) || (574<p && p<2331)) = true := by decide

/-- Every counted arrival on barrier zero is from one of the four data warps,
after its two startup rendezvous. Uncounted arrivals can come from all warps. -/
theorem barZeroSources {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) :
    NamedBar.PhSources L X (Finset.range 4) (some 128) 2 0 := by
  rintro ⟨g,k⟩ pc cnt ⟨mode,event⟩ hg
  obtain ⟨_,one|full|half⟩ := Lib.recorded_bar hX hp.block event
  · cases one.1
  · exact .inl full.2.1
  obtain ⟨_,rfl,site⟩ := half
  have halfCnt : BarRow.recCnt L.block 128 = some 128 := by rw [hp.block]; decide
  rw [halfCnt] at event ⊢
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp event).1.le
  have ord : 2 ≤ c0 X g k := by
    by_contra! early
    have clear (f : Fault) : (⟨pc,.bar 0 (some 128) mode⟩ : Event).kind ≠ .ub f := by simp
    obtain ⟨_,_,_,sites,_,shape⟩ := early_at hp hX event clear (by omega)
    obtain ⟨_,eq⟩ := (early_bar sites shape).1 rfl
    cases eq
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX event (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have p := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX event hs (by simp)
  change pc = _ at p
  have range := List.all_eq_true.mp halfRange_BarZero pc site
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at range
  have low : g%L.block<128 := by
    rcases range with pro|soft
    · obtain ⟨_,_,_,rfl⟩ := (p ▸ state_role s).prologue pro.1 pro.2
      exact data_warp hp hX hk hs
    · obtain ⟨_,_,_,_,rfl⟩ := (p ▸ state_role s).softmax soft.1 soft.2
      exact data_warp hp hX hk hs
  exact .inr ⟨rfl,Finset.mem_range.mpr (by dsimp; omega),ord⟩

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.BarHalf -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof

private theorem halfRange_BarHalf : BarRow.halfZeroSites.all (fun p =>
    (27<p && p<574) || (574<p && p<2331)) = true := by decide

/-- A half-CTA rendezvous follows at most two barrier-1 events of its thread. -/
theorem half_publication {Q L m X g k pc md} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k) = some ⟨pc,.bar 0 (some 128) md⟩) :
    ((X.tr g).take k).countP (Execution.isBarId 1) ≤ 2 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, r⟩ := Lib.recorded_bar hX hp.block he
  have site : pc ∈ BarRow.halfZeroSites := by
    rcases r with ⟨h, -⟩ | ⟨-, e, -⟩ | ⟨-, -, s⟩
    · exact absurd h (by decide)
    · cases e
    · exact s
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have p := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  change pc = _ at p
  rw [publication_prefix hp hX hg (Frame5.noUbBefore_of_get hX he) hs]
  have range := List.all_eq_true.mp halfRange_BarHalf pc site
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at range
  rcases range with pro|soft
  · obtain ⟨_,_,_,rfl⟩ := (p ▸ state_role s).prologue pro.1 pro.2
    change Prologue.publicationPhase _ ≤ 2
    unfold Prologue.publicationPhase
    split <;> omega
  · obtain ⟨_,_,_,_,rfl⟩ := (p ▸ state_role s).softmax soft.1 soft.2
    change Softmax.publicationPhase _ ≤ 2
    unfold Softmax.publicationPhase
    split <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end

/-! ## Common.Export.FirstBar -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Export
open PTX PTX.Proof

private theorem startup_clear (s : Startup.Site) : s.pc ∉ Lib.barOneSites := by
  cases s <;> first | decide | (rename_i r; cases r <;> decide)

private theorem prologue_hit (s : Prologue.Site) (hit : s.pc ∈ Lib.barOneSites) : s.pc=573 := by
  revert hit
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem soft_late (s : Softmax.Site) : 1 ≤ Softmax.publicationPhase s := by
  cases s <;> simp [Softmax.publicationPhase]

private theorem epilogue_late (s : Epilogue.Site) : 1 ≤ Epilogue.publicationPhase s := by
  unfold Epilogue.publicationPhase
  split <;> omega

/-- A default-partition lane's barrier-one rendezvous before any other is the prologue's
releasing barrier. -/
theorem first_barrier_pc {Q L m X g k pc cnt mode} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨pc,.bar 1 cnt mode⟩)
    (zero : ((X.tr g).take k).countP (Execution.isBarId 1)=0) (lane : g%L.block<128) : pc=573 := by
  have hg := V5.Frame.lt_of_get hX he
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (by simp) ⟨control_tracked hp hX g k hg,fun _ _ => trivial⟩
  have at_pc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs (by simp)
  have phase := publication_prefix hp hX hg (Frame5.noUbBefore_of_get hX he) hs
  rw [zero] at phase
  obtain ⟨t,ins,o,_,code,fire⟩ : ∃ t ins o, _ ∧ kernel.code[pc]?=some ins ∧
      Fires pc (eventTmpl Assumptions.all L g t ins.op) ⟨pc,.bar 1 cnt mode⟩ o := by
    obtain ⟨_,bad⟩|⟨t,ins,o,ht,code,fire⟩ := V5.Core.get_source hX he
    · cases bad
    exact ⟨t,ins,o,ht,code,fire⟩
  have hit : pc ∈ Lib.barOneSites := of_decide_eq_true (Lib.barOne_fires hp.block code fire).symm
  have pcs : (thread Q L g).pc s=pc := at_pc.symm
  rw [←pcs] at hit
  rw [←pcs]
  obtain ⟨s,n⟩ := s
  rcases s with s | ⟨r,s⟩
  · exact (startup_clear _ hit).elim
  · rcases r with r | r
    · cases r with
      | dispatch w x =>
        obtain ⟨wide,_⟩ := worker_warp hp hX hk hs
        omega
      | prologue w =>
        rcases s with s | ⟨ent,s | ⟨_,s⟩⟩
        · have := prologue_hit s.site hit
          exact this
        · have := soft_late s.site
          change 0 = Softmax.publicationPhase s.site at phase
          omega
        · have := epilogue_late s.site
          change 0 = Epilogue.publicationPhase s.site at phase
          omega
    · have clear : Startup.Entry.pc r ∉ Lib.barOneSites := by cases r <;> decide
      exact absurd hit clear

end PTX.Kernels.InklingRelDecode.Proof.Export

end
end
