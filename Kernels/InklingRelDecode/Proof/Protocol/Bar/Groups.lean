-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Lemmas.MBarrier.BarrierOrdinal
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Lemmas.Protocol.NamedBarSources
public import Lemmas.Protocol.NamedBarMember
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Mathlib.Tactic.IntervalCases
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
import Kernels.InklingRelDecode.Proof.Common.Export.EpiEntry
import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
public import Lemmas.V5.Core.Exec
import Kernels.InklingRelDecode.Proof.Common.WorkerRefStep
public import Lemmas.V5.Machine
public import Lemmas.V5.Domain.Trace
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalInject
import Kernels.InklingRelDecode.Proof.Epilogue.Export.BarCap
import Kernels.InklingRelDecode.Proof.Mma.CoverHist
import Kernels.InklingRelDecode.Proof.Protocol.Shared.FinalWitness
import Lemmas.Protocol.GatedFaults
import Lemmas.Protocol.NotifyBlocker
public import Kernels.InklingRelDecode.Proof.Common.Time
import Lemmas.Protocol.UnitReachBlocker
public import Kernels.InklingRelDecode.Proof.Protocol.Tmem.DataStatic
import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Lemmas.Protocol.PollLe
public import Lemmas.Protocol.ReachJoint
public import Kernels.InklingRelDecode.Proof.Lib.Word32
import Kernels.InklingRelDecode.Proof.Softmax.Soft.WinIn
public import Lemmas.Protocol.NamedBarMulti
import Lemmas.Protocol.NamedBarPhaseKeys
import Lemmas.Order.DependencyWitness
public import Kernels.InklingRelDecode.Proof.Softmax.Export.RescaleData
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds

/-! ## Protocol.Bar.AlignedKind -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar
open PTX

variable {L : Launch} {m : Mem0} {X : Execution}

private theorem one_unaligned : ∀ p ∈ Lib.barOneSites, kernel.alignedAt p = false := by
  decide +kernel

private theorem full_aligned : ∀ p ∈ BarRow.fullZeroSites, kernel.alignedAt p = true := by
  decide +kernel

private theorem sites_apart : ∀ p ∈ BarRow.fullZeroSites ++ BarRow.halfZeroSites,
    p ∉ Lib.barOneSites := by
  decide

/-- **An aligned whole-CTA barrier event is a full barrier-0 rendezvous at one of the four full
sites.** -/
theorem aligned_event {i ev} (hX : Consistent L kernel Assumptions.all m X) (hb : L.block = 256)
    (he : X.get i = some ev) (h : kernel.isAlignedCtaBar ev = true) :
    ∃ pc, ev = ⟨pc, .bar 0 none .sync⟩ ∧ pc ∈ BarRow.fullZeroSites := by
  obtain ⟨pc, id, mode, rfl, al⟩ := Kernel.isAlignedCtaBar_iff h
  obtain ⟨rfl, rest⟩ := Lib.recorded_bar hX hb he
  rcases rest with ⟨rfl, -, site⟩ | ⟨rfl, -, site⟩ | ⟨-, cnt, -⟩
  · rw [one_unaligned pc site] at al
    cases al
  · exact ⟨pc, rfl, site⟩
  · simp [BarRow.recCnt, hb] at cnt

/-- A full barrier-0 rendezvous at a full site is aligned. -/
theorem aligned_of_site {pc} (h : pc ∈ BarRow.fullZeroSites) :
    kernel.isAlignedCtaBar ⟨pc, .bar 0 none .sync⟩ = true := by
  simp [Kernel.isAlignedCtaBar, full_aligned pc h]

/-- The barrier of a barrier event is determined by its pc. -/
theorem bar_id_of_pc {i pc id cnt md} (hX : Consistent L kernel Assumptions.all m X)
    (hb : L.block = 256) (he : X.get i = some ⟨pc, .bar id cnt md⟩) :
    id = if pc ∈ Lib.barOneSites then 1 else 0 := by
  obtain ⟨-, rest⟩ := Lib.recorded_bar hX hb he
  rcases rest with ⟨rfl, -, site⟩ | ⟨rfl, -, site⟩ | ⟨rfl, -, site⟩
  · simp [site]
  · simp [sites_apart pc (List.mem_append_left _ site)]
  · simp [sites_apart pc (List.mem_append_right _ site)]

/-- Barrier events at one pc are on one barrier. -/
theorem isBarId_of_pc {i j pc k k'} (hX : Consistent L kernel Assumptions.all m X)
    (hb : L.block = 256) (hi : X.get i = some ⟨pc, k⟩) (hj : X.get j = some ⟨pc, k'⟩)
    (bi : Execution.isBar ⟨pc, k⟩ = true) (bj : Execution.isBar ⟨pc, k'⟩ = true) (n : Nat) :
    Execution.isBarId n ⟨pc, k⟩ = Execution.isBarId n ⟨pc, k'⟩ := by
  cases k <;> simp [Execution.isBar] at bi
  cases k' <;> simp [Execution.isBar] at bj
  rw [bar_id_of_pc hX hb hi, bar_id_of_pc hX hb hj]
  simp only [Execution.isBarId]

private theorem isBar_of_id {n pc k} (h : Execution.isBarId n ⟨pc, k⟩ = true) :
    Execution.isBar ⟨pc, k⟩ = true := by
  cases k <;> simp_all [Execution.isBarId, Execution.isBar]

private theorem ids_apart {pc k} (h : Execution.isBarId 0 ⟨pc, k⟩ = true) :
    Execution.isBarId 1 ⟨pc, k⟩ = false := by
  cases k <;> simp_all [Execution.isBarId]

private theorem ids_apart' {pc k} (h : Execution.isBarId 1 ⟨pc, k⟩ = true) :
    Execution.isBarId 0 ⟨pc, k⟩ = false := by
  cases k <;> simp_all [Execution.isBarId]

theorem isBarId_split {l : List Event}
    (h : ∀ ev ∈ l, Execution.isBar ev = true →
      Execution.isBarId 0 ev = true ∨ Execution.isBarId 1 ev = true) :
    l.countP Execution.isBar = l.countP (Execution.isBarId 0) + l.countP (Execution.isBarId 1) := by
  induction l with
  | nil => rfl
  | cons ev l ih =>
    have tail := ih (fun x mem => h x (List.mem_cons_of_mem _ mem))
    obtain ⟨pc, k⟩ := ev
    by_cases isb : Execution.isBar ⟨pc, k⟩ = true
    · rcases h _ List.mem_cons_self isb with h0 | h1
      · simp [isb, h0, ids_apart h0]
        omega
      · simp [isb, h1, ids_apart' h1]
        omega
    · have n0 : Execution.isBarId 0 ⟨pc, k⟩ = false :=
        Bool.eq_false_iff.mpr fun x => isb (isBar_of_id x)
      have n1 : Execution.isBarId 1 ⟨pc, k⟩ = false :=
        Bool.eq_false_iff.mpr fun x => isb (isBar_of_id x)
      simp [isb, n0, n1]
      omega

/-- **Every barrier event of a prefix is on barrier 0 or 1.** -/
theorem bar_count_split {g k} (hX : Consistent L kernel Assumptions.all m X) (hb : L.block = 256) :
    ((X.tr g).take k).countP Execution.isBar =
      ((X.tr g).take k).countP (Execution.isBarId 0) +
        ((X.tr g).take k).countP (Execution.isBarId 1) := by
  apply isBarId_split
  intro ev mem isb
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take mem)
  obtain ⟨pc, kd⟩ := ev
  cases kd <;> simp [Execution.isBar] at isb
  obtain ⟨-, rest⟩ := Lib.recorded_bar hX hb (show X.get (g, n) = _ from hn)
  rcases rest with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Execution.isBarId]

/-- The first two rendezvous of a lane are full ones: a barrier event at pc 12 or 14 is the
aligned whole-CTA barrier 0. -/
theorem early_aligned {i pc id cnt md} (hX : Consistent L kernel Assumptions.all m X)
    (hb : L.block = 256) (he : X.get i = some ⟨pc, .bar id cnt md⟩) (h : pc = 12 ∨ pc = 14) :
    kernel.isAlignedCtaBar ⟨pc, .bar id cnt md⟩ = true := by
  obtain ⟨rfl, rest⟩ := Lib.recorded_bar hX hb he
  rcases h with rfl | rfl <;> rcases rest with ⟨-, -, s⟩ | ⟨rfl, rfl, -⟩ | ⟨-, -, s⟩
  all_goals first | exact absurd s (by decide) | exact aligned_of_site (by decide)


theorem bar_shape {pc k} (h : Execution.isBar ⟨pc, k⟩ = true) :
    ∃ id cnt md, k = .bar id cnt md := by
  cases k <;> simp_all [Execution.isBar]

/-- A barrier event off barrier 1 is a rendezvous of barrier 0 that waits. -/
theorem zero_sync {i pc id cnt md} (hX : Consistent L kernel Assumptions.all m X)
    (hb : L.block = 256) (he : X.get i = some ⟨pc, .bar id cnt md⟩)
    (off : pc ∉ Lib.barOneSites) : id = 0 ∧ md = .sync := by
  have := bar_id_of_pc hX hb he
  simp only [off, ↓reduceIte] at this
  exact ⟨this, (Lib.recorded_bar hX hb he).1⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar

end
end

/-! ## Protocol.Bar.Groups -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar
open PTX

variable {Q : Params} {L : Launch} {m : Mem0}

/-- The four data warps are among the warps of the CTA. -/
theorem group_sub (hp : Pre Q L m) :
    Finset.range 4 ⊆ Finset.range (CtaBarrier.warps L.block) := by
  intro w hw
  simp only [Finset.mem_range, CtaBarrier.warps, hp.block] at hw ⊢
  omega

/-- The data group is not the whole CTA. -/
theorem group_ne (hp : Pre Q L m) : 4 ≠ CtaBarrier.warps L.block := by
  simp [CtaBarrier.warps, hp.block]

/-- The count 128 decodes to the four data warps. -/
theorem group_target : CtaBarrier.target L.block (some 128) = .ok 4 := by
  simp [CtaBarrier.target]

/-- **The loop group of barrier 0**: the four data warps, passing the count 128. -/
theorem loop_shape (hp : Pre Q L m) : NamedBar.Shape L (some 128) (Finset.range 4) 0 := by
  have hb : L.block = 256 := hp.block
  refine ⟨by simp, by simp [CtaBarrier.target], ?_, by decide⟩
  intro w hw
  simp only [Finset.mem_range, hb] at hw ⊢
  omega

/-- **The whole-CTA group of barrier 0**: all eight warps, without a count. -/
theorem all_shape (hp : Pre Q L m) :
    NamedBar.Shape L none (Finset.range (CtaBarrier.warps L.block)) 0 := by
  have hb : L.block = 256 := hp.block
  refine ⟨?_, by simp [CtaBarrier.target], ?_, by decide⟩
  · simp [CtaBarrier.warps, hb]
  · intro w hw
    simp only [Finset.mem_range, CtaBarrier.warps, hb] at hw ⊢
    omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar

end
end

/-! ## Protocol.Bar.One -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every arrival on barrier 1 is a lane of a warp of the CTA passing no count.** -/
theorem one_sources (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) :
    NamedBar.Sources L X none (Finset.range (CtaBarrier.warps L.block)) 1 := by
  intro e pc cnt ⟨mode,he⟩ hg
  have hb : L.block=256 := hp.block
  rcases (Lib.recorded_bar hX hb he).2 with one | ⟨h,_⟩ | ⟨h,_⟩
  · refine ⟨?_,one.2.1⟩
    have := Nat.mod_lt e.1 (show L.block>0 by omega)
    simp only [Finset.mem_range,CtaBarrier.warps,hb] at this ⊢
    omega
  all_goals omega

/-- **The group of barrier 1**: all 8 warps, without a thread count. -/
theorem one_shape (hp : Pre Q L m) :
    NamedBar.Shape L none (Finset.range (CtaBarrier.warps L.block)) 1 := by
  have hb : L.block=256 := hp.block
  refine ⟨?_,?_,?_,by decide⟩
  · simp [CtaBarrier.warps,hb]
  · simp [CtaBarrier.target]
  · intro w hw
    simp only [Finset.mem_range,CtaBarrier.warps,hb] at hw ⊢
    omega

/-- **Two threads of one CTA synchronize through barrier-1 arrivals of one ordinal.** -/
theorem one_baseCausality (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {g h i j before after pc pc'} (hsame : SameCta L g h)
    (he : X.IsBarrier (g,i) 1 none pc) (hf : X.IsBarrier (h,j) 1 none pc')
    (hpassed : j+1 < (X.tr h).length)
    (hordinal : ((X.tr g).take i).countP (Execution.isBarId 1)=
      ((X.tr h).take j).countP (Execution.isBarId 1))
    (hbefore : before < i) (hafter : j < after) (hlen : after < (X.tr h).length) :
    baseCausality L X (g,before) (h,after) :=
  (one_sources hp hX).same_ordinal_baseCausality hX (one_shape hp) hsame he hf hpassed
    hordinal hbefore hafter hlen

/-- **Every thread of the CTA has the barrier-1 arrival that a passed thread passed**, an
exiting thread by `exited`. -/
theorem one_member (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {f : EvId} {pc : Nat} (hf : X.IsBarrier f 1 none pc) (hpassed : f.2+1 < (X.tr f.1).length)
    {g : Nat} (hcta : g/L.block=f.1/L.block)
    (exited : (∃ j pcx, X.get (g,j)=some ⟨pcx,.exit⟩) →
      ∃ i pc', X.IsBarrier (g,i) 1 none pc' ∧ ((X.tr g).take i).countP (Execution.isBarId 1)=
        ((X.tr f.1).take f.2).countP (Execution.isBarId 1)) :
    ∃ i pc', X.IsBarrier (g,i) 1 none pc' ∧
      ((X.tr g).take i).countP (Execution.isBarId 1)=
        ((X.tr f.1).take f.2).countP (Execution.isBarId 1) := by
  have hb : L.block=256 := hp.block
  refine (one_sources hp hX).member_arrival hX (one_shape hp) hf hpassed hcta ?_ exited
  have := Nat.mod_lt g (show L.block>0 by omega)
  simp only [Finset.mem_range,CtaBarrier.warps,hb] at this ⊢
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar

end
end

/-! ## Protocol.Bar.AlignedExit -/

section

public section

/-! # ERR-ALIGNED, early exit at `barrier{.cta}`

The aligned whole-CTA barriers are the full rendezvous at pcs 12, 14, 2850 and 2853. A lane makes
at most two before any of them (its first two, and the final one comes after both), and an exit
follows three (the first two events of a lane are at pcs 12 and 14, and the final one precedes
every exit). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar
open PTX
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem aligned_le_bar0 (hX : Consistent L kernel Assumptions.all m X) (hb : L.block = 256)
    (g k : Nat) : ((X.tr g).take k).countP kernel.isAlignedCtaBar ≤
      ((X.tr g).take k).countP (Execution.isBarId 0) := by
  apply List.countP_mono_left
  intro ev mem al
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take mem)
  obtain ⟨pc, rfl, -⟩ := aligned_event hX hb (show X.get (g, n) = _ from hn) al
  rfl

/-- **At most two aligned barriers before an aligned barrier.** -/
theorem aligned_prior_le (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) {g k ev}
    (he : X.get (g,k) = some ev) (h : kernel.isAlignedCtaBar ev = true) :
    ((X.tr g).take k).countP kernel.isAlignedCtaBar ≤ 2 := by
  have hb : L.block = 256 := hp.block
  by_contra big
  obtain ⟨j, e2, hj, g2, al2, c2⟩ := exists_nthEv (X := X) (p := kernel.isAlignedCtaBar)
    (g := g) (k := k) (n := 2) (by omega)
  obtain ⟨pc2, rfl, -⟩ := aligned_event hX hb g2 al2
  obtain ⟨pc, rfl, -⟩ := aligned_event hX hb he h
  have two : 2 ≤ ((X.tr g).take j).countP (Execution.isBarId 0) :=
    c2 ▸ aligned_le_bar0 hX hb g j
  have fin2 : Lib.finalSync pc2 = true := (Export.final_late hp hX g2).mpr two
  have step := countP_take_succ (p := Execution.isBarId 0) g2 (by simp [Execution.isBarId])
  have mono := countP_take_mono (Execution.isBarId 0) (X.tr g) (show j + 1 ≤ k from hj)
  by_cases fin : Lib.finalSync pc = true
  · have zero := Export.final_first hp hX he fin
    have mem : (⟨pc2, .bar 0 none .sync⟩ : Event) ∈ (X.tr g).take k :=
      List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact g2)
    exact List.countP_eq_zero.mp zero _ mem fin2
  · have lt : ¬ 2 ≤ ((X.tr g).take k).countP (Execution.isBarId 0) :=
      fun h2 => fin ((Export.final_late hp hX he).mpr h2)
    omega

private theorem dataBar_early (p lim t : Nat) (h : t < 2) :
    Lib.dataBar p lim t = 12 ∨ Lib.dataBar p lim t = 14 := by
  interval_cases t <;> simp [Lib.dataBar]

private theorem early_pc (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) {g i pc id cnt md}
    (he : X.get (g,i) = some ⟨pc, .bar id cnt md⟩)
    (lt : ((X.tr g).take i).countP Execution.isBar < 2) : pc = 12 ∨ pc = 14 := by
  have hb : L.block = 256 := hp.block
  have split := bar_count_split (g := g) (k := i) hX hb
  by_cases lg : g % L.block < 128
  · have key := Export.data_bar_pc hp hX hf he lg
    dsimp only at key
    have small : ((X.tr g).take i).countP (Execution.isBarId 0) +
        ((X.tr g).take i).countP (Execution.isBarId 1) -
        ((X.tr g).take i).countP (fun e => e.pc == 2326) < 2 := by omega
    rcases key with h | ⟨-, h2⟩
    · rw [h]
      exact dataBar_early _ _ _ small
    · rcases dataBar_early (Iface.preloadCount Q L (g / L.block))
        (Lib.blocksOf Q L (g / L.block)) _ small with h | h <;> omega
  · have key := Export.worker_bar_pc hp hX words he (by omega)
    dsimp only at key
    generalize hn : ((X.tr g).take i).countP (Execution.isBarId 0) +
      ((X.tr g).take i).countP (Execution.isBarId 1) = n at key
    rw [key]
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · exact .inl (Lib.workerBar_fixed _).1
    · exact .inr (Lib.workerBar_fixed _).2.1

/-- **An exit follows at least three aligned barriers.** -/
theorem exit_aligned_ge (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) {g j pc} (he : X.get (g,j) = some ⟨pc, .exit⟩) :
    3 ≤ (X.tr g).countP kernel.isAlignedCtaBar := by
  have hb : L.block = 256 := hp.block
  obtain ⟨u, p, uj, gu, two⟩ := Export.exit_final_bar hp hX he
  have fin := (Export.final_late hp hX gu).mpr two
  have site : p ∈ BarRow.fullZeroSites := by
    simp only [Lib.finalSync, Bool.or_eq_true, beq_iff_eq] at fin
    rcases fin with rfl | rfl <;> decide
  have alu := aligned_of_site site
  have bars : 2 ≤ ((X.tr g).take u).countP Execution.isBar :=
    two.trans (List.countP_mono_left fun ev _ h => by
      obtain ⟨pc, k⟩ := ev
      cases k <;> simp_all [Execution.isBarId, Execution.isBar])
  obtain ⟨i0, ⟨q0, k0⟩, hi0, g0, b0, c0⟩ := exists_nthEv (X := X) (p := Execution.isBar) (g := g)
    (k := u) (n := 0) (by omega)
  obtain ⟨i1, ⟨q1, k1⟩, hi1, g1, b1, c1⟩ := exists_nthEv (X := X) (p := Execution.isBar) (g := g)
    (k := u) (n := 1) (by omega)
  obtain ⟨a0, n0, d0, rfl⟩ := bar_shape b0
  obtain ⟨a1, n1, d1, rfl⟩ := bar_shape b1
  have al0 := early_aligned hX hb g0 (early_pc hp hX hf words g0 (by omega))
  have al1 := early_aligned hX hb g1 (early_pc hp hX hf words g1 (by omega))
  have o01 : i0 < i1 := by
    by_contra bad
    have := countP_take_mono Execution.isBar (X.tr g) (show i1 ≤ i0 by omega)
    omega
  have o1u : i1 < u := by
    by_contra bad
    have := countP_take_mono Execution.isBar (X.tr g) (show u ≤ i1 by omega)
    omega
  have s0 := countP_take_succ (p := kernel.isAlignedCtaBar) g0 al0
  have m1 := countP_take_mono kernel.isAlignedCtaBar (X.tr g) (show i0 + 1 ≤ i1 by omega)
  have s1 := countP_take_succ (p := kernel.isAlignedCtaBar) g1 al1
  have m2 := countP_take_mono kernel.isAlignedCtaBar (X.tr g) (show i1 + 1 ≤ u by omega)
  have su := countP_take_succ (p := kernel.isAlignedCtaBar) gu alu
  have mend := countP_take_mono kernel.isAlignedCtaBar (X.tr g)
    (show u + 1 ≤ (X.tr g).length from (List.getElem?_eq_some_iff.mp gu).1)
  rw [List.take_length] at mend
  omega

/-- **No participant of an aligned `barrier{.cta}` exits early.** -/
theorem not_exited (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) : ¬ AlignedClass.bar.Exited L kernel X := by
  rintro ⟨e, f, ev, -, he, hm, -, ⟨pcx, hx⟩, hle⟩
  have a := aligned_prior_le hp hX he hm
  have b := exit_aligned_ge hp hX hf words hx
  have hle' : (X.tr f.1).countP kernel.isAlignedCtaBar ≤
      ((X.tr e.1).take e.2).countP kernel.isAlignedCtaBar := hle
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar

end
end

/-! ## Protocol.Bar.CtaWorker -/

section

public section

/-! # The workers' final rendezvous follows the loop's half-CTA rendezvous

A worker lane's barrier-0 events are the full aligned ones, so its final one (`2853`) is its third
and follows four barrier-1 events. The third of them (ordinal 2) was passed, so every lane of the
CTA has a barrier-1 event of ordinal 2; a half-CTA rendezvous of a data lane follows at most two
barrier-1 events, so it is not the last event of its lane. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar
open PTX PTX.Proof
open PTX.V5.Core (exists_nth eq_of_count_eq countP_take_mono countP_take_le_length nthEv
  countP_take_succ nthEv_unique exists_nthEv nthEv_spec nthEv_eq nthEv_lt_iff nthEv_spec_of_get
  nthEv_lt)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem one_shape' (hX : Consistent L kernel Assumptions.all m X) (hb : L.block = 256)
    {i pc c md} (he : X.get i = some ⟨pc,.bar 1 c md⟩) : c = none ∧ md = .sync := by
  obtain ⟨hm, r⟩ := Lib.recorded_bar hX hb he
  rcases r with ⟨-, hc, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨hc, hm⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private theorem worker_full (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {g n pc c md} (hw : 128 ≤ g % L.block) (he : X.get (g,n) = some ⟨pc,.bar 0 c md⟩) :
    c = none ∧ pc ∈ BarRow.fullZeroSites ∧ md = .sync := by
  obtain ⟨hm, r⟩ := Lib.recorded_bar hX hp.block he
  rcases r with ⟨h, -⟩ | ⟨-, hc, hs⟩ | ⟨-, hc, hs⟩
  · exact absurd h (by decide)
  · exact ⟨hc, hs, hm⟩
  · exfalso
    have src := Export.barZeroSources hp hX ⟨g,n⟩ pc c ⟨md,he⟩ (V5.Frame.lt_of_get hX he)
    have halfCnt : BarRow.recCnt L.block 128 = some 128 := by rw [hp.block]; decide
    rw [halfCnt] at hc
    rcases src with h | ⟨-, hwarp, -⟩
    · rw [hc] at h; cases h
    · simp only [Finset.mem_range] at hwarp
      rw [hp.block] at hw hwarp
      omega

private theorem worker_aligned_count (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k} (hw : 128 ≤ g % L.block) :
    ((X.tr g).take k).countP (Execution.isBarId 0) ≤
      ((X.tr g).take k).countP kernel.isAlignedCtaBar := by
  apply List.countP_mono_left
  intro ev mem h0
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take mem)
  obtain ⟨pcx, cx, mx, rfl⟩ := NamedBar.isBarId_form h0
  obtain ⟨hc, f, hmd⟩ := worker_full hp hX hw (show X.get (g,n) = _ from hn)
  subst hc hmd
  exact aligned_of_site f

private theorem workerBar_final (w t : Nat) (h : Lib.finalSync (Lib.workerBar w t) = true) :
    t = 6 := by
  have key : ∀ mid : List Nat, (mid = [2334,2335] ∨ mid = [2346,2419] ∨ mid = [2424,2554]) →
      Lib.finalSync (([12,14,2338] ++ mid ++ [2338,2853]).getD t 0) = true → t = 6 := by
    intro mid hm h
    rcases Nat.lt_or_ge t 7 with lt | ge
    · rcases hm with rfl | rfl | rfl <;> interval_cases t <;> simp_all [Lib.finalSync]
    · rcases hm with rfl | rfl | rfl <;>
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at h <;>
        simp [Lib.finalSync] at h
  unfold Lib.workerBar Lib.workerMid at h
  by_cases h1 : w < 6
  · simp only [h1, ↓reduceIte] at h
    exact key _ (.inl rfl) h
  · by_cases h2 : w = 6
    · simp only [h2, ↓reduceIte] at h
      exact key _ (.inr (.inl rfl)) h
    · simp only [h1, h2, ↓reduceIte] at h
      exact key _ (.inr (.inr rfl)) h

/-- **A worker's final rendezvous follows at least three barrier-1 events.** -/
theorem worker_final_b1 (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) {g k pc cnt md} (hw : 128 ≤ g % L.block)
    (he : X.get (g,k) = some ⟨pc,.bar 0 cnt md⟩)
    (hord : 2 ≤ ((X.tr g).take k).countP (Execution.isBarId 0)) :
    3 ≤ ((X.tr g).take k).countP (Execution.isBarId 1) := by
  have hb : L.block = 256 := hp.block
  obtain ⟨hc, f, hmd⟩ := worker_full hp hX hw he
  subst hc hmd
  have fin : Lib.finalSync pc = true := (Export.final_late hp hX he).mpr hord
  have wp := Export.worker_bar_pc hp hX words he hw
  dsimp only at wp
  have split := bar_count_split (g := g) (k := k) hX hb
  have le2 := aligned_prior_le hp hX he (aligned_of_site f)
  have c0le := worker_aligned_count hp hX (g := g) (k := k) hw
  rw [wp] at fin
  have six := workerBar_final _ _ fin
  omega

/-- **The workers' final rendezvous follows every half-CTA rendezvous of the data lanes of its
CTA.** -/
theorem worker_late (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (words : RoleBytes L X) {g k pc cnt md} (hw : 128 ≤ g % L.block)
    (he : X.get (g,k) = some ⟨pc,.bar 0 cnt md⟩)
    (hord : 2 ≤ ((X.tr g).take k).countP (Execution.isBarId 0)) {g' k' pc'}
    (cta : g' / L.block = g / L.block)
    (he' : X.get (g',k') = some ⟨pc',.bar 0 (some 128) .sync⟩) :
    k' + 1 < (X.tr g').length := by
  have hb : L.block = 256 := hp.block
  have b1 := worker_final_b1 hp hX words hw he hord
  obtain ⟨j, ev, hj, gj, bj, cj⟩ := exists_nthEv (X := X) (p := Execution.isBarId 1)
    (g := g) (k := k) (n := 2) (by omega)
  obtain ⟨pcx, cx, mx, rfl⟩ := NamedBar.isBarId_form bj
  obtain ⟨rfl, rfl⟩ := one_shape' hX hb gj
  have hpassed : (g,j).2 + 1 < (X.tr (g,j).1).length := by
    have : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    show j + 1 < (X.tr g).length
    omega
  obtain ⟨i, pci, hi, hiord⟩ := one_member hp hX (f := (g,j)) gj hpassed (g := g') cta (by
    rintro ⟨jx, pcx', hjx⟩
    have big := Export.exit_barriers hp hX words hjx
    obtain ⟨i, ev2, -, gi, bi, ci⟩ := exists_nthEv (X := X) (p := Execution.isBarId 1)
      (g := g') (k := jx) (n := 2) (by omega)
    obtain ⟨pcy, cy, my, rfl⟩ := NamedBar.isBarId_form bi
    obtain ⟨rfl, rfl⟩ := one_shape' hX hb gi
    exact ⟨i, pcy, gi, ci.trans cj.symm⟩)
  have hc1 := Export.half_publication hp hX he'
  have hil : i < (X.tr g').length := (List.getElem?_eq_some_iff.mp hi).1
  have hik : k' < i := by
    by_contra hge
    have hne : i ≠ k' := by
      rintro rfl
      have h1 : X.get (g', i) = some ⟨pc', .bar 0 (some 128) .sync⟩ := he'
      have h2 : X.get (g', i) = some ⟨pci, .bar 1 none .sync⟩ := hi
      rw [h1] at h2
      simp at h2
    have hsucc := countP_take_succ (p := Execution.isBarId 1) hi (by simp [Execution.isBarId])
    have hmono := countP_take_mono (Execution.isBarId 1) (X.tr g') (show i + 1 ≤ k' by omega)
    simp only at hiord
    omega
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar

end
end

/-! ## Protocol.OFinal.Obj -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.OFinal
open PTX MbarRow RowCert
open PTX.V5.Domain (commitsTo)

@[expose] def obj (L : Launch) (c : Nat) : Loc := ⟨.shared,c,L.sharedBase+Iface.oFinal⟩

private theorem other {L c g n} (lt : n<Iface.oFinal) (eq : obj L c=loc L g n) : False := by
  have off := (Loc.mk.inj eq).2.2
  exact lt.ne (Nat.add_left_cancel off).symm

theorem use {Q L X c g k e} (rows : MbarRows Q L X) (hg : g<L.threads)
    (he : X.get (g,k)=some e) (hm : RowCert.MbarOf e (obj L c)) :
    e.kind=.mbInit (obj L c) 1 ∨
      (e.pc=2565 ∧ Wait e (obj L c) 0) ∨
      (e.pc=2553 ∧ g/L.block=c ∧ g%L.block/32=7 ∧ Commit e (obj L c)) := by
  have ready : ∀ s, Iface.kvReady s<Iface.oFinal := by decide
  have empty : ∀ s, Iface.kvEmpty s<Iface.oFinal := by decide
  have score : ∀ s, Iface.sReady s<Iface.oFinal := by decide
  have prob : ∀ s, Iface.pReady s<Iface.oFinal := by decide
  cases mbar_use rows hg he hm with
  | dispatch _ h | startup _ h => cases h
  | prologue _ h =>
    cases h with
    | init _ _ _ hk _ _ _ _ _ => exact .inl hk
    | preloadArrive _ _ addr _ | preloadCopy _ _ addr _ => exact (other (ready _) addr).elim
  | loader _ h =>
    cases h with
    | emptyWait _ addr _ => exact (other (empty _) addr).elim
    | readyArrive _ _ addr _ | readyCopy _ _ addr _ => exact (other (ready _) addr).elim
  | epilogue _ h => cases h with | finalWait pc _ wait => exact .inr (.inl ⟨pc,wait⟩)
  | softmax _ h =>
    cases h with
    | sWait _ addr _ => exact (other (score _) addr).elim
    | pArrive _ _ addr _ => exact (other (prob _) addr).elim
    | oWait _ addr _ => exact (other (by decide : Iface.oDone<Iface.oFinal) addr).elim
  | mma hw h =>
    cases h with
    | readyWait _ addr _ => exact (other (ready _) addr).elim
    | pWait _ addr _ => exact (other (prob _) addr).elim
    | sCommit _ addr _ => exact (other (score _) addr).elim
    | emptyCommit _ addr _ => exact (other (empty _) addr).elim
    | doneCommit _ addr _ => exact (other (by decide : Iface.oDone<Iface.oFinal) addr).elim
    | finalCommit pc addr kind => exact .inr (.inr ⟨pc,(Loc.mk.inj addr).2.1.symm,hw.1,kind⟩)

theorem wait_info {Q L X c g k pc p ok ac sc} (rows : MbarRows Q L X) (hg : g<L.threads)
    (he : X.get (g,k)=some ⟨pc,.wait (obj L c) p ok ac sc⟩) : pc=2565 ∧ p=0 := by
  rcases use rows hg he rfl with bad|⟨pc,_,kind⟩|⟨_,_,_,_,bad,_⟩
  · cases bad
  · exact ⟨pc,(Kind.wait.inj kind).2.1⟩
  · cases bad

theorem wait_first {Q L m X c g k pc p ok ac sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X)
    (he : X.get (g,k)=some ⟨pc,.wait (obj L c) p ok ac sc⟩) :
    V5.okPolls (obj L c) ((X.tr g).take k)=0 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨rfl,_⟩ := wait_info rows hg he
  have first := Epilogue.Export.final_first hp hX hf (fun h => Shared.role_bytes hp hX h) he
  by_contra! pos
  obtain ⟨j,pc,_,_,_,jk,get⟩ :=
    V5.exists_okPoll (by omega : 0 < V5.okPolls (obj L c) ((X.tr g).take k))
  obtain ⟨rfl,_⟩ := wait_info rows hg get
  have mem := List.mem_iff_getElem?.mpr ⟨j,(List.getElem?_take_of_lt jk).trans get⟩
  exact List.countP_eq_zero.mp first _ mem rfl

theorem commit_info {Q L X c g k pc sp rank} (rows : MbarRows Q L X) (hg : g<L.threads)
    (he : X.get (g,k)=some ⟨pc,.tc (.commit sp)⟩) (ht : TcCommit.target sp rank=some (obj L c)) :
    pc=2553 ∧ g/L.block=c ∧ g%L.block/32=7 ∧ sp.mbar=obj L c := by
  rcases use rows hg he ⟨rank,ht⟩ with bad|⟨_,_,bad⟩|⟨pos,cta,warp,_,kind,addr,_⟩
  · cases bad
  · cases bad
  · obtain rfl := TcKind.commit.inj (Kind.tc.inj kind)
    exact ⟨pos,cta,warp,addr⟩

theorem history {Q L m X c} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X) :
    MbarRing.Notify.Obj X (obj L c) (KV.leader L X c 7) (obj L c) 0 := by
  refine MbarRing.Notify.Obj.of_commits hX (Mbar.initFirst hX rows init _) ?_ ?_
    (fun he _ => Lib.no_copy hX he) (fun he _ => Lib.no_asyncArrive hX he)
    (Lib.no_clc hX) (Lib.no_inval hX) ?_ ?_ (by decide)
  · intro g k pc tx cnt rel sc he
    rcases use rows (V5.Frame.lt_of_get hX he) he rfl with bad|⟨_,_,bad⟩|⟨_,_,_,_,bad,_⟩
    all_goals cases bad
  · rintro ⟨g,k⟩ pc a sp he hm
    rcases use rows (V5.Frame.lt_of_get hX he) he hm with bad|⟨_,_,bad⟩|⟨_,_,_,_,bad,_⟩
    all_goals cases bad
  · rintro ⟨g,k⟩ pc sp rank he ht
    have hg := V5.Frame.lt_of_get hX he
    obtain ⟨rfl,cta,warp,addr⟩ := commit_info rows hg he ht
    obtain ⟨ev,mem,won⟩ := Mma.Export.elected hp hX hf he (fun _ => nofun)
      (by change 2553 ∈ _; decide)
    have lead := KV.leader_eq hX hg ⟨ev,(List.take_sublist k _).subset mem,won⟩
    rw [cta,warp] at lead
    exact ⟨lead.symm,addr⟩
  · intro g k pc p ac sc he
    rw [(wait_info rows (V5.Frame.lt_of_get hX he) he).2,wait_first hp hX hf rows he]

theorem target_zero {Q L m X g i pc sp l} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (get : X.get (g,i)=some ⟨pc,.tc (.commit sp)⟩) (addr : sp.mbar=l) :
    TcCommit.target sp 0=some l := by
  have warp := Mma.Export.commit_warp hp hX hf get
  obtain ⟨off,rfl,_⟩ := Mma.Export.commit hp hX hf warp get
  rw [←addr]
  simp [TcCommit.target]

theorem commit_zero {Q L m X g i pc sp c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X)
    (he : X.get (g,i)=some ⟨pc,.tc (.commit sp)⟩) (objEq : sp.mbar=obj L c) :
    ((X.tr g).take i).countP (commitsTo (obj L c))=0 := by
  obtain ⟨rfl,_,_,_⟩ := commit_info rows (V5.Frame.lt_of_get hX he) he (target_zero hp hX hf he
      objEq)
  have fresh := Mma.Export.final_first hp hX hf (fun h => Shared.role_bytes hp hX h) he
  by_contra! nz
  have prior : 0<((X.tr g).take i).countP (commitsTo (obj L c)) := by omega
  obtain ⟨ev,mem,counted⟩ := List.countP_pos_iff.mp prior
  obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp get).1
  rw [List.length_take] at lt
  have ji : j < i := by omega
  rw [List.getElem?_take_of_lt ji] at get
  obtain ⟨prev,kind,addr⟩ := MbarRing.Notify.commit_of_commitsTo counted
  obtain ⟨p,kd⟩ := ev
  cases kind
  obtain ⟨rfl,_,_,_⟩ := commit_info rows (V5.Frame.lt_of_get hX get) get
    (target_zero hp hX hf get addr)
  exact fresh j ji _ get

theorem fault_free {Q L m X c} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X) :
    ∀ r ∈ X.objects (obj L c), r.fault=none := by
  apply MbarRing.Notify.Obj.fault_free hX (history hp hX hf rows init)
  apply MbarRing.Notify.gated_of_paths
  intro i pc sp rank he addr _ _ prior
  have zero := commit_zero hp hX hf rows he addr
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.OFinal

end
end

/-! ## Protocol.OFinal.Lag -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.OFinal
open PTX PTX.V5.Progress PTX.MbarRing
open PTX.V5.Domain (commitsTo)

@[expose] def Waiting (L : Launch) (m : Mem0) (X : Execution) (c g : Nat) :=
  ∃ sc, NextEv L kernel Assumptions.all m X g ⟨2565,.wait (obj L c) 0 false true sc⟩

private theorem short {Q L m X c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hu : NoUbOutside L X) (hc : c<L.grid)
    (zero : (X.tr (KV.leader L X c 7)).countP (commitsTo (obj L c))=0) :
    threadTime (scheduleV Q L) X (KV.leader L X c 7)<Lib.Slots.finalWait ∧
      ∀ k pc, X.get (KV.leader L X c 7,k)≠some ⟨pc,.exit⟩ := by
  obtain ⟨hg,cta,warp⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  apply Export.final_short hp hX hf (fun h => Shared.role_bytes hp hX h) hg warp
    (Warp.leader_wins hp hX hc (by decide)) _ hu
  intro i sp he
  obtain ⟨off,rfl,site⟩ := Mma.Export.commit hp hX hf warp he
  rcases site with ⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩|⟨_,rfl⟩ <;> try contradiction
  apply List.countP_eq_zero.mp zero _ (List.mem_of_getElem? he)
  simp [commitsTo,obj,cta]

/-- Only one final notification is ever due. Its producer is early or has already issued
it; an exited producer has issued it. This includes the warp's pre-election prefix. -/
theorem lag {Q L m X c} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (hu : NoUbOutside L X) (hc : c<L.grid) :
    ∃ τ, LagN (scheduleV Q L) X (obj L c) 0 (·=KV.leader L X c 7) (Waiting L m X c)
      τ 1 (commitsTo (obj L c)) := by
  let y := KV.leader L X c 7
  let late := max Lib.Slots.finalWait (threadTime (scheduleV Q L) X y)+1
  have zero {g} (wait : Waiting L m X c g) : V5.okPolls (obj L c) (X.tr g)=0 := by
    obtain ⟨sc,Y,hY,pref,he⟩ := wait
    have n := wait_first hp hY (followed Y hY) (rows Y hY) he
    rwa [pref] at n
  refine ⟨fun n => if n=0 then Lib.Slots.finalWait else late,?_,?_,?_,?_,?_⟩
  · intro a b le
    dsimp only [late]
    split_ifs <;> omega
  · intro g w
    obtain ⟨sc,hn⟩ := w
    rw [zero ⟨sc,hn⟩,Epilogue.Export.final_wait_time hp (followed X hX) hn]
    exact Nat.le_refl _
  · rintro _ rfl _
    simp only [Nat.add_zero]
    split
    · rename_i no
      exact (short hp hX (followed X hX) hu hc no).1
    · exact Nat.lt_succ_of_le (Nat.le_max_right ..)
  · rintro _ k pc rfl exit
    by_contra! lt
    exact (short hp hX (followed X hX) hu hc (by omega)).2 k pc exit
  · intro g w
    rw [zero w]
    decide

end PTX.Kernels.InklingRelDecode.Proof.Protocol.OFinal

end
end

/-! ## Protocol.P.DoneBudget -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.P
open PTX PTX.V5.Progress PTX.MbarRing Scalar
open PTX.V5.Domain (commitsTo)

/-- A done commit of the elected lane is the notification at the PV site. -/
theorem done_receipt {Q L m X c y k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (followed : Follow Q L X)
    (rows : MbarRows Q L X) (hy : y<L.threads) (atK : (X.tr y)[k]?=some e)
    (kind : commitsTo (Object.done.loc L c) e) :
    ∃ sp, X.get (y,k)=some ⟨2548,.tc (.commit sp)⟩ := by
  obtain ⟨sp,kd,addr⟩ := Notify.commit_of_commitsTo kind
  obtain ⟨pc,knd⟩ := e
  cases kd
  have target := OFinal.target_zero hp hX followed atK addr
  obtain ⟨_,use⟩ := uses rows hy atK ⟨0,target⟩
  cases use with
  | init bad => cases bad
  | doneWait _ _ h => obtain ⟨_,bad⟩ := h; cases bad
  | doneCommit pc _ _ => cases pc; exact ⟨_,atK⟩

/-- A peer waiting for probabilities still owes the broadcast for its next PV round.
The elected lane can have committed at most one output per completed PV broadcast. -/
theorem done_count {Q L m X c g s} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (words : RoleBytes L X) (wait : Waiting L m X (.prob s) c g) :
    (X.tr (KV.leader L X c 7)).countP (commitsTo (Object.done.loc L c))≤
      V5.pollRound 2510 (X.tr g) := by
  obtain ⟨q,sc,hn⟩ := wait
  have hg := hn.lt
  obtain ⟨Y,hY,pre,event⟩ := id hn
  obtain ⟨cta,use⟩ := uses (rows Y hY) hg event rfl
  have warp : g%L.block/32=7 := by
    cases use with
    | init bad | probArrive _ _ bad => cases bad
    | probWait _ hw _ => exact hw
  have hc : c<L.grid := cta ▸ Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  let y := KV.leader L X c 7
  have hw : SameWarp L g y := ⟨⟨hg,hy,cta.trans cy.symm⟩,warp.trans wy.symm⟩
  have peer := Mma.Export.poll_shuffles hp hY (followed Y hY) warp event (by simp) (.inr rfl)
  change ((Y.tr g).take _).countP Execution.isShfl =
    1+min (V5.pollRound 2510 ((Y.tr g).take _)+2) (Lib.blocksOf Q L (g/L.block))+
      V5.pollRound 2510 ((Y.tr g).take _) at peer
  rw [pre,cta] at peer
  apply Lib.count_le_tags (fun k => V5.pollRound 2510 ((X.tr y).take k)-1)
  · intro k e atK kind
    obtain ⟨sp,get⟩ := done_receipt hp hX (followed X hX) (rows X hX) hy atK kind
    have ⟨pos,clock⟩ := Mma.Export.done_shuffles (g := y) hp hX (followed X hX) wy get
    have le := Lib.shuffle_credit hX hw hn get
    change y/L.block=c at cy
    rw [cy] at clock
    change ((X.tr y).take k).countP Execution.isShfl≤_ at le
    omega
  · intro k j e f ekh ek ejh ej eq
    obtain ⟨sp,get⟩ := done_receipt hp hX (followed X hX) (rows X hX) hy ekh ek
    obtain ⟨sp',get'⟩ := done_receipt hp hX (followed X hX) (rows X hX) hy ejh ej
    have pos := (Mma.Export.done_shuffles (g := y) hp hX (followed X hX) wy get).1
    have pos' := (Mma.Export.done_shuffles (g := y) hp hX (followed X hX) wy get').1
    exact Mma.Export.done_unique (g := y) hp hX (followed X hX) words wy get get'
      (by change _-1=_-1 at eq; omega)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.P

end
end

/-! ## Protocol.OFinal.Observe -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.OFinal
open PTX PTX.V5.Progress PTX.MbarRing MbarRow

theorem final_wait {Q L X g k l q ok ac sc} (rows : MbarRows Q L X) (hg : g<L.threads)
    (he : X.get (g,k)=some ⟨2565,.wait l q ok ac sc⟩) :
    l=obj L (g/L.block) ∧ q=0 ∧ ac=true ∧ sc=.cta := by
  have region := rows.place hg he (l := l) rfl
  have epi : EpilogueAt L g 2565 := by
    simpa [StartupAt,PrologueAt,SoftmaxAt,DispatchAt,LoaderAt,MmaAt] using region
  cases rows.epilogue hg he epi (l := l) rfl with
  | finalWait _ addr wait =>
    obtain ⟨_,kind⟩ := wait
    obtain ⟨-,hq,-,hac,hsc⟩ := Kind.wait.inj kind
    exact ⟨addr,hq,hac,hsc⟩

/-- The final commit has no earlier commit, so no poll precedes it in the dependency order. -/
theorem final_reach {Q L m X c h} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X) :
    Notify.Reach L kernel Assumptions.all X (obj L c) (KV.leader L X c 7) (obj L c) 0 h := by
  have o := history (c := c) hp hX hf rows init
  intro x hx j lt
  obtain ⟨_,_,_,he,addr,_,ord⟩ := o.S_rec hx
  have z := commit_zero hp hX hf rows he addr
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.OFinal

end
end

/-! ## Protocol.Mbar.ScalarCommits -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.MbarRing MbarRow
open PTX.V5.Domain (commitsTo)
open PTX.V5.Core (countP_take_mono)

theorem take_event {α : Type} {l : List α} {i k : Nat} {e : α} (h : (l.take i)[k]?=some e) :
    k < i ∧ l[k]? = some e := by
  rw [List.getElem?_take] at h
  split at h
  · exact ⟨by assumption,h⟩
  · cases h

theorem score_receipt {Q L m X c s y k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X)
    (hy : y<L.threads) (atK : (X.tr y)[k]?=some e)
    (kind : commitsTo ((Object.score s).loc L c) e) :
    ∃ sp, X.get (y,k)=some ⟨2499,.tc (.commit sp)⟩ ∧
      s.val=(V5.pollRound 2462 ((X.tr y).take k)-1)%2 := by
  obtain ⟨sp,kd,addr⟩ := Notify.commit_of_commitsTo kind
  obtain ⟨pc,knd⟩ := e
  cases kd
  have target := OFinal.target_zero hp hX hf atK addr
  obtain ⟨_,use⟩ := uses rows hy atK ⟨0,target⟩
  cases use with
  | init bad => cases bad
  | scoreWait _ _ h => obtain ⟨_,bad⟩ := h; cases bad
  | scoreCommit pc _ _ => cases pc; exact ⟨_,atK,rfl⟩

/-- A score commit has at most as many earlier commits to its slot as the elected lane has
successful probability polls on that slot: each earlier commit is a block two or more behind. -/
theorem score_commits {Q L m X c s y i pc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X)
    (words : RoleBytes L X) (hy : y<L.threads) (warp : y%L.block/32=7) (cta : y/L.block=c)
    (get : X.get (y,i)=some ⟨pc,.tc (.commit sp)⟩) (obj : sp.mbar=(Object.score s).loc L c) :
    ((X.tr y).take i).countP (commitsTo ((Object.score s).loc L c))≤
      V5.okPolls ((Object.prob s).loc L c) ((X.tr y).take i) := by
  obtain ⟨_,get2,slot⟩ := score_receipt (c := c) (s := s) hp hX hf rows hy
    get (by simp [commitsTo,obj])
  obtain rfl : pc=2499 := congrArg Event.pc (Option.some.inj (get.symm.trans get2))
  obtain ⟨pos,_,pv⟩ := Mma.Export.score_polls hp hX hf warp get
  dsimp only at slot
  have count := Scalar.count rows hy (Object.prob s) i
  simp only [roundAt,Object.pc,cta] at count
  rw [count,pv]
  have bound : ((X.tr y).take i).countP (commitsTo ((Object.score s).loc L c))≤
      (V5.pollRound 2462 ((X.tr y).take i)-1)/2 := by
    apply Lib.count_le_tags (fun k => (V5.pollRound 2462 (((X.tr y).take i).take k)-1)/2)
    · intro k e atK kind
      obtain ⟨ki,atK'⟩ := take_event atK
      obtain ⟨sp',get',sl⟩ := score_receipt hp hX hf rows hy atK' kind
      obtain ⟨pos',_,_⟩ := Mma.Export.score_polls hp hX hf warp get'
      rw [List.take_take,Nat.min_eq_left ki.le]
      have le := countP_take_mono (V5.okPollAt 2462) (X.tr y) ki.le
      have ne : V5.pollRound 2462 ((X.tr y).take k)≠V5.pollRound 2462 ((X.tr y).take i) := by
        intro eq
        exact absurd (Mma.Export.score_unique hp hX hf words warp get' get eq) (by omega)
      change V5.pollRound 2462 _≤V5.pollRound 2462 _ at le
      omega
    · intro k j e f ekh ek ejh ej eq
      obtain ⟨ki,ek'⟩ := take_event ekh
      obtain ⟨ji,ej'⟩ := take_event ejh
      obtain ⟨_,get1,s1⟩ := score_receipt hp hX hf rows hy ek' ek
      obtain ⟨_,get2,s2⟩ := score_receipt hp hX hf rows hy ej' ej
      obtain ⟨p1,_,_⟩ := Mma.Export.score_polls hp hX hf warp get1
      obtain ⟨p2,_,_⟩ := Mma.Export.score_polls hp hX hf warp get2
      rw [List.take_take,List.take_take,Nat.min_eq_left ki.le,Nat.min_eq_left ji.le] at eq
      exact Mma.Export.score_unique hp hX hf words warp get1 get2 (by omega)
  have : s.val=(V5.pollRound 2462 ((X.tr y).take i)-1)%2 := slot
  change _≤(V5.pollRound 2462 ((X.tr y).take i)-2+2-1-s.val)/2
  omega

/-- A done commit has strictly fewer earlier done commits than the elected lane has PV polls. -/
theorem done_commits {Q L m X c y i pc sp} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X)
    (words : RoleBytes L X) (hy : y<L.threads) (warp : y%L.block/32=7)
    (get : X.get (y,i)=some ⟨pc,.tc (.commit sp)⟩) (obj : sp.mbar=Object.done.loc L c) :
    ((X.tr y).take i).countP (commitsTo (Object.done.loc L c))+1≤
      V5.pollRound 2510 ((X.tr y).take i) := by
  obtain ⟨_,get2⟩ := P.done_receipt (c := c) hp hX hf rows hy get (by simp [commitsTo,obj])
  obtain rfl : pc=2548 := congrArg Event.pc (Option.some.inj (get.symm.trans get2))
  obtain ⟨pos,_⟩ := Mma.Export.done_shuffles hp hX hf warp get
  have bound : ((X.tr y).take i).countP (commitsTo (Object.done.loc L c))≤
      V5.pollRound 2510 ((X.tr y).take i)-1 := by
    apply Lib.count_le_tags (fun k => V5.pollRound 2510 (((X.tr y).take i).take k)-1)
    · intro k e atK kind
      obtain ⟨ki,atK'⟩ := take_event atK
      obtain ⟨sp',get'⟩ := P.done_receipt hp hX hf rows hy atK' kind
      obtain ⟨pos',_⟩ := Mma.Export.done_shuffles hp hX hf warp get'
      rw [List.take_take,Nat.min_eq_left ki.le]
      have le := countP_take_mono (V5.okPollAt 2510) (X.tr y) ki.le
      have ne : V5.pollRound 2510 ((X.tr y).take k)≠V5.pollRound 2510 ((X.tr y).take i) := by
        intro eq
        exact absurd (Mma.Export.done_unique hp hX hf words warp get' get eq) (by omega)
      change V5.pollRound 2510 _≤V5.pollRound 2510 _ at le
      omega
    · intro k j e f ekh ek ejh ej eq
      obtain ⟨ki,ek'⟩ := take_event ekh
      obtain ⟨ji,ej'⟩ := take_event ejh
      obtain ⟨_,get1⟩ := P.done_receipt hp hX hf rows hy ek' ek
      obtain ⟨_,get2⟩ := P.done_receipt hp hX hf rows hy ej' ej
      obtain ⟨p1,_⟩ := Mma.Export.done_shuffles hp hX hf warp get1
      obtain ⟨p2,_⟩ := Mma.Export.done_shuffles hp hX hf warp get2
      rw [List.take_take,List.take_take,Nat.min_eq_left ki.le,Nat.min_eq_left ji.le] at eq
      exact Mma.Export.done_unique hp hX hf words warp get1 get2 (by omega)
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Mbar.ScalarArrivals -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.MbarRing MbarRow
open PTX.V5.Core (countP_take_succ countP_take_mono)

/-- An arrival on a probability slot is the lane's publication, on the slot of its ordinal. -/
theorem arrival_event {Q L X c s g j e} (rows : MbarRows Q L X) (hg : g<L.threads)
    (get : X.get (g,j)=some e) (hit : V5.arrivesOn ((Object.prob s).loc L c) e) :
    ∃ tx n rel sc, e=⟨1013,.arrive ((Object.prob s).loc L c) tx n rel sc⟩ ∧
      s.val=((X.tr g).take j).countP (fun a => a.pc==1013)%2 := by
  obtain ⟨p,k⟩ := e
  cases k <;> simp [V5.arrivesOn,sourceArrive] at hit
  rename_i l tx n rel sc
  subst l
  obtain ⟨_,use⟩ := uses rows hg get rfl
  cases use with
  | init kd => cases kd
  | probWait _ _ kd => obtain ⟨_,kd⟩ := kd; cases kd
  | probArrive pc _ _ => exact ⟨_,_,_,_,congrArg (Event.mk · _) pc,rfl⟩

/-- An arrival on a probability slot is on the slot of its ordinal among the lane's
publications, and the earlier arrivals on the slot are at most half of that ordinal. -/
theorem arrival_ordinal {Q L X c s g k pc tx n rel sc} (rows : MbarRows Q L X)
    (hg : g<L.threads)
    (get : X.get (g,k)=some ⟨pc,.arrive ((Object.prob s).loc L c) tx n rel sc⟩) :
    pc=1013 ∧ s.val=((X.tr g).take k).countP (fun a => a.pc==1013)%2 ∧
      V5.arrivals ((Object.prob s).loc L c) ((X.tr g).take k)≤
        ((X.tr g).take k).countP (fun a => a.pc==1013)/2 := by
  obtain ⟨_,_,_,_,tag,slot⟩ := arrival_event (c := c) (s := s) rows hg get
    (by simp [V5.arrivesOn,sourceArrive])
  refine ⟨congrArg Event.pc tag,slot,?_⟩
  set p : Event → Bool := fun e => e.pc==1013 with hpd
  apply Lib.count_le_tags (fun j => (((X.tr g).take k).take j).countP p/2)
  · intro j e atJ use
    obtain ⟨ji,atJ'⟩ := take_event atJ
    obtain ⟨_,_,_,_,tag,pos⟩ := arrival_event rows hg atJ' use
    replace pos : s.val=((X.tr g).take j).countP p%2 := pos
    have step := countP_take_succ (p := p) atJ' (by simp [tag,hpd])
    have le := countP_take_mono p (X.tr g) (show j+1 ≤ k from ji)
    rw [List.take_take,Nat.min_eq_left ji.le]
    change _≤((X.tr g).take k).countP p at le
    omega
  · intro j j' e f he ue hf uf eq
    obtain ⟨ji,he'⟩ := take_event he
    obtain ⟨ji',hf'⟩ := take_event hf
    obtain ⟨_,_,_,_,tag,pos⟩ := arrival_event rows hg he' ue
    obtain ⟨_,_,_,_,tag',pos'⟩ := arrival_event rows hg hf' uf
    replace pos : s.val=((X.tr g).take j).countP p%2 := pos
    replace pos' : s.val=((X.tr g).take j').countP p%2 := pos'
    rw [List.take_take,List.take_take,Nat.min_eq_left ji.le,Nat.min_eq_left ji'.le] at eq
    exact nthEv_unique (p := p) he' (by simp [tag,hpd]) hf' (by simp [tag',p]) (by omega)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Mbar.ScalarReach -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.MbarRing MbarRow
open PTX.V5.Core (countP_take_mono)
open PTX.V5.Domain (commitsTo)

/-- The reuse paths of the three scalar channels of CTA `c` that end at a node: the elected
lane's polls of a probability slot reach the lane-zero arrivals, and lane zero's polls of a score
slot and of the output reach the elected lane's commits. -/
@[expose] def Goals (L : Launch) (X : Execution) (c : Nat) (n : Lib.DepNode) : Prop :=
  (∀ s : Fin 2, Reach.UnitAt L kernel X ((Object.prob s).loc L c) 1 (fun _ => c*L.block) 0
    (KV.leader L X c 7) n) ∧
  (∀ s : Fin 2, Reach.NotifyAt L kernel X ((Object.score s).loc L c) (KV.leader L X c 7)
    ((Object.score s).loc L c) 0 (c*L.block) n) ∧
  Reach.NotifyAt L kernel X (Object.done.loc L c) (KV.leader L X c 7) (Object.done.loc L c) 0
    (c*L.block) n

theorem spin {L A m X} (hX : Consistent L kernel A m X) :
    ∀ w pc m' q acq sc, X.get w = some ⟨pc,.wait m' q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit :=
  fun _ _ _ _ _ _ he => (Lib.poll_site hX he).2

/-- Thread `h`'s poll `j` of slot `m` reaches lane zero's later publication `ka` of CTA `c`, when
`j + 1` is at most the lane zero's polls of the slot before it. -/
@[expose] def ToArrival (L : Launch) (X : Execution) (c : Nat) (m : Loc) (h : Nat) : Prop :=
  ∀ {j ka l tx cnt rel sc}, X.get (c*L.block,ka)=some ⟨1013,.arrive l tx cnt rel sc⟩ →
    j+1≤V5.okPolls m ((X.tr (c*L.block)).take ka) →
    Relation.TransGen (DepStep L kernel X) (.thread (h,Poll.nth X m h j),true)
      (.thread (c*L.block,ka),false)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {c : Nat}

/-- **Lane zero's own polls reach its later publications.** -/
theorem ToArrival.zero (hX : Consistent L kernel Assumptions.all m X) {o : Loc} :
    ToArrival L X c o (c*L.block) := fun get enough =>
  .single (Reach.poll_guard (spin hX) (List.getElem?_eq_some_iff.mp get).1 enough)

/-- **A lane-zero arrival follows each earlier poll of the elected lane on its slot**: the poll
precedes the score commit two blocks later, whose notification the lane's score poll observes. -/
theorem prob_path (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hc : c<L.grid) {s : Fin 2} {ka pc tx cnt rel sc j}
    (get : X.get (c*L.block,ka)=some ⟨pc,.arrive ((Object.prob s).loc L c) tx cnt rel sc⟩)
    (hj : j<V5.arrivals ((Object.prob s).loc L c) ((X.tr (c*L.block)).take ka))
    (ih : ∀ n' ∈ Reach.nodes L X, Relation.TransGen (DepStep L kernel X) n'
      (.thread (c*L.block,ka),false) → Goals L X c n') :
    Relation.TransGen (DepStep L kernel X)
      (.thread (KV.leader L X c 7,Poll.nth X ((Object.prob s).loc L c) (KV.leader L X c 7) j),true)
      (.thread (c*L.block,ka),false) := by
  have hz : c*L.block<L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have cta : c*L.block/L.block=c := by simp [hp.block]
  obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  obtain ⟨rfl,slot,bound⟩ := arrival_ordinal rows hz get
  obtain ⟨_,pollsScore⟩ := Softmax.Export.arrival_polls hp hX hf get
  have count := Scalar.count rows hz (Object.score s) ka
  simp only [roundAt,Object.pc,cta] at count
  have len := (List.getElem?_eq_some_iff.mp get).1
  have total : V5.okPolls ((Object.score s).loc L c) ((X.tr (c*L.block)).take ka)≤
      V5.okPolls ((Object.score s).loc L c) (X.tr (c*L.block)) := by
    have mono := countP_take_mono (V5.okPoll ((Object.score s).loc L c))
      (X.tr (c*L.block)) (show ka≤(X.tr (c*L.block)).length from len.le)
    rw [List.take_length] at mono
    exact mono
  have enough : j+1+1≤V5.okPolls ((Object.score s).loc L c) ((X.tr (c*L.block)).take ka) := by
    rw [count]
    change j+1+1≤(V5.pollRound 1257 ((X.tr (c*L.block)).take ka)+2-1-s.val)/2
    rw [pollsScore]
    omega
  have guard : DepStep L kernel X
      (.thread (c*L.block,Poll.nth X ((Object.score s).loc L c) (c*L.block) (j+1)),true)
      (.thread (c*L.block,ka),false) :=
    Reach.poll_guard (spin hX) len enough
  have note := Reach.notify_content hX (notification hp hX hf rows init (c := c) (.inl ⟨s,rfl⟩))
    (spin hX) (h := c*L.block) (J := j+1) (by omega) (Relation.TransGen.single guard)
    (fun n' hn' hlt => (ih n' hn' hlt).2.1 s)
  obtain ⟨hS,wit⟩ := note
  obtain ⟨⟨k,r,hk,hid,-,-⟩,pc',sp,getc,hm,ht,hcnt⟩ := Notify.Obj.S_rec
    (notification hp hX hf rows init (c := c) (.inl ⟨s,rfl⟩)) hS
  obtain ⟨_,_,_,_,mem⟩ := Reach.notify_rec hX (List.mem_of_getElem? hk) hid
  have credit := score_commits hp hX hf rows words hy wy cy getc hm
  rw [hcnt] at credit
  have lenc := (List.getElem?_eq_some_iff.mp getc).1
  have before : DepStep L kernel X
      (.thread (KV.leader L X c 7,Poll.nth X ((Object.prob s).loc L c) (KV.leader L X c 7) j),
        true) (.thread (KV.leader L X c 7,Notify.cm X (KV.leader L X c 7)
          ((Object.score s).loc L c) (j+1)),false) :=
    Reach.poll_guard (spin hX) lenc (by omega)
  exact ((Relation.TransGen.single before).tail (Reach.commit_notify getc mem)).tail
    (DepStep.of_witness L wit) |>.tail guard

/-- **The commit of a probability slot's consumer**: the elected lane's later poll of the slot
observes lane zero's arrival, which follows lane zero's score or output poll. The path from the
elected lane's poll `j` of `m` to a notification node `n`, and the arrival it observes. -/
private theorem observe (hX : Consistent L kernel Assumptions.all m X)
    (rows : MbarRows Q L X) (init : Mbar.InitRows L X) {s : Fin 2} {j}
    {n}
    (path : Relation.TransGen (DepStep L kernel X)
      (.thread (KV.leader L X c 7,
        Poll.nth X ((Object.prob s).loc L c) (KV.leader L X c 7) j),true) n)
    (below : j<V5.okPolls ((Object.prob s).loc L c) (X.tr (KV.leader L X c 7)))
    (ih : ∀ n' ∈ Reach.nodes L X, Relation.TransGen (DepStep L kernel X) n' n → Goals L X c n') :
    ∃ ka pc sc, X.get (c*L.block,ka)=some ⟨pc,.arrive ((Object.prob s).loc L c) 0 1 true sc⟩ ∧
      V5.arrivals ((Object.prob s).loc L c) ((X.tr (c*L.block)).take ka)=j ∧
      Witness L X (.thread (c*L.block,ka))
        (KV.leader L X c 7,Poll.nth X ((Object.prob s).loc L c) (KV.leader L X c 7) j) := by
  obtain ⟨hS,wit⟩ := Reach.unit_content hX (probability hX rows init (c := c) s) (spin hX)
    (g := KV.leader L X c 7) (J := j) (by omega) path (fun n' hn' hlt => (ih n' hn' hlt).1 s) 0
  obtain ⟨_,⟨pc,sc,get⟩,cnt⟩ := Unit.Obj.S_rec (probability hX rows init (c := c) s) hS
  exact ⟨_,pc,sc,get,cnt,wit⟩

/-- **Score commits**: lane zero's score polls reach each later commit of the elected lane to
the slot. -/
theorem score_path (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hc : c<L.grid) {s : Fin 2} {h ic pc sp rank j}
    (reach : ToArrival L X c ((Object.score s).loc L c) h)
    (get : X.get (KV.leader L X c 7,ic)=some ⟨pc,.tc (.commit sp)⟩)
    (hm : sp.mbar=(Object.score s).loc L c)
    (mem : rank ∈ X.tcNotified (KV.leader L X c 7,ic))
    (hj : j<((X.tr (KV.leader L X c 7)).take ic).countP (commitsTo ((Object.score s).loc L c)))
    (ih : ∀ n' ∈ Reach.nodes L X, Relation.TransGen (DepStep L kernel X) n'
      (.async (KV.leader L X c 7,ic) (.tcNotify rank),false) → Goals L X c n') :
    Relation.TransGen (DepStep L kernel X)
      (.thread (h,Poll.nth X ((Object.score s).loc L c) h j),true)
      (.async (KV.leader L X c 7,ic) (.tcNotify rank),false) := by
  have hz : c*L.block<L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have cta : c*L.block/L.block=c := by simp [hp.block]
  obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  have credit := score_commits hp hX hf rows words hy wy cy get hm
  have len := (List.getElem?_eq_some_iff.mp get).1
  have total : V5.okPolls ((Object.prob s).loc L c) ((X.tr (KV.leader L X c 7)).take ic)≤
      V5.okPolls ((Object.prob s).loc L c) (X.tr (KV.leader L X c 7)) := by
    have mono := countP_take_mono (V5.okPoll ((Object.prob s).loc L c))
      (X.tr (KV.leader L X c 7)) (show ic≤(X.tr (KV.leader L X c 7)).length from len.le)
    rw [List.take_length] at mono
    exact mono
  have before : DepStep L kernel X
      (.thread (KV.leader L X c 7,Poll.nth X ((Object.prob s).loc L c) (KV.leader L X c 7) j),
        true) (.thread (KV.leader L X c 7,ic),false) :=
    Reach.poll_guard (spin hX) len (by omega)
  have path := (Relation.TransGen.single before).tail (Reach.commit_notify get mem)
  obtain ⟨ka,pc',sc,geta,cnt,wit⟩ := observe hX rows init path (by omega) ih
  obtain ⟨rfl,slot,bound⟩ := arrival_ordinal rows hz geta
  obtain ⟨_,pollsScore⟩ := Softmax.Export.arrival_polls hp hX hf geta
  have count := Scalar.count rows hz (Object.score s) ka
  simp only [roundAt,Object.pc,cta] at count
  have enough : j+1≤V5.okPolls ((Object.score s).loc L c) ((X.tr (c*L.block)).take ka) := by
    rw [count]
    change j+1≤(V5.pollRound 1257 ((X.tr (c*L.block)).take ka)+2-1-s.val)/2
    rw [pollsScore]
    omega
  exact (reach geta enough).tail (DepStep.of_witness L wit) |>.trans path

/-- **Output commits**: lane zero's output polls reach each later done commit of the elected
lane. -/
theorem done_path (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hc : c<L.grid) {h ic pc sp rank j}
    (reach : ToArrival L X c (Object.done.loc L c) h)
    (get : X.get (KV.leader L X c 7,ic)=some ⟨pc,.tc (.commit sp)⟩)
    (hm : sp.mbar=Object.done.loc L c)
    (mem : rank ∈ X.tcNotified (KV.leader L X c 7,ic))
    (hj : j<((X.tr (KV.leader L X c 7)).take ic).countP (commitsTo (Object.done.loc L c)))
    (ih : ∀ n' ∈ Reach.nodes L X, Relation.TransGen (DepStep L kernel X) n'
      (.async (KV.leader L X c 7,ic) (.tcNotify rank),false) → Goals L X c n') :
    Relation.TransGen (DepStep L kernel X)
      (.thread (h,Poll.nth X (Object.done.loc L c) h j),true)
      (.async (KV.leader L X c 7,ic) (.tcNotify rank),false) := by
  have hz : c*L.block<L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have cta : c*L.block/L.block=c := by simp [hp.block]
  obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  have credit := done_commits hp hX hf rows words hy wy get hm
  have len := (List.getElem?_eq_some_iff.mp get).1
  let s : Fin 2 := ⟨(j+1)%2,Nat.mod_lt _ (by omega)⟩
  have count := Scalar.count rows hy (Object.prob s) ic
  simp only [roundAt,Object.pc,cy] at count
  have total : V5.okPolls ((Object.prob s).loc L c) ((X.tr (KV.leader L X c 7)).take ic)≤
      V5.okPolls ((Object.prob s).loc L c) (X.tr (KV.leader L X c 7)) := by
    have mono := countP_take_mono (V5.okPoll ((Object.prob s).loc L c))
      (X.tr (KV.leader L X c 7)) (show ic≤(X.tr (KV.leader L X c 7)).length from len.le)
    rw [List.take_length] at mono
    exact mono
  have room : (j+1)/2+1≤V5.okPolls ((Object.prob s).loc L c)
      ((X.tr (KV.leader L X c 7)).take ic) := by
    rw [count]
    change (j+1)/2+1≤(V5.pollRound 2510 ((X.tr (KV.leader L X c 7)).take ic)+2-1-(j+1)%2)/2
    omega
  have before : DepStep L kernel X
      (.thread (KV.leader L X c 7,Poll.nth X ((Object.prob s).loc L c) (KV.leader L X c 7)
        ((j+1)/2)),true) (.thread (KV.leader L X c 7,ic),false) :=
    Reach.poll_guard (spin hX) len room
  have path := (Relation.TransGen.single before).tail (Reach.commit_notify get mem)
  obtain ⟨ka,pc',sc,geta,cnt,wit⟩ := observe hX rows init path (by omega) ih
  obtain ⟨rfl,slot,bound⟩ := arrival_ordinal rows hz geta
  obtain ⟨pollsDone,_⟩ := Softmax.Export.arrival_polls hp hX hf geta
  have counted := Scalar.count rows hz Object.done ka
  simp only [roundAt,Object.pc,cta] at counted
  have enough : j+1≤V5.okPolls (Object.done.loc L c) ((X.tr (c*L.block)).take ka) := by
    rw [counted]
    change j+1≤(V5.pollRound 2239 ((X.tr (c*L.block)).take ka)+1-1-0)/1
    rw [pollsDone]
    have : s.val=(j+1)%2 := rfl
    omega
  exact (reach geta enough).tail (DepStep.of_witness L wit) |>.trans path

/-- The goals at a node from the goals at the nodes before it. -/
theorem goals_step (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hc : c<L.grid) {n}
    (ih : ∀ n' ∈ Reach.nodes L X, Relation.TransGen (DepStep L kernel X) n' n →
      Goals L X c n') : Goals L X c n := by
  refine ⟨fun s x hx hn j hj => ?_,fun s x hx hn j hj => ?_,fun x hx hn j hj => ?_⟩
  · obtain ⟨_,⟨pc,sc,geta⟩,cnt⟩ := Unit.Obj.S_rec (probability hX rows init (c := c) s) hx
    subst hn
    exact prob_path hp hX hf rows init words hc geta (lt_of_lt_of_eq hj cnt.symm) ih
  · obtain ⟨⟨k,r,hk,hid,-,-⟩,pc,sp,getc,hm,ht,hcnt⟩ := Notify.Obj.S_rec
      (notification hp hX hf rows init (c := c) (.inl ⟨s,rfl⟩)) hx
    obtain ⟨_,_,_,_,mem⟩ := Reach.notify_rec hX (List.mem_of_getElem? hk) hid
    subst hn
    exact score_path hp hX hf rows init words hc (ToArrival.zero hX) getc hm mem (by omega) ih
  · obtain ⟨⟨k,r,hk,hid,-,-⟩,pc,sp,getc,hm,ht,hcnt⟩ := Notify.Obj.S_rec
      (notification hp hX hf rows init (c := c) (.inr rfl)) hx
    obtain ⟨_,_,_,_,mem⟩ := Reach.notify_rec hX (List.mem_of_getElem? hk) hid
    subst hn
    exact done_path hp hX hf rows init words hc (ToArrival.zero hX) getc hm mem (by omega) ih

/-- **The reuse paths of the scalar channels hold at every node.** -/
theorem goals_all (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) :
    ∀ c, c<L.grid → ∀ n ∈ Reach.nodes L X, Goals L X c n := by
  intro c hc n hn
  exact Reach.joint hX (G := fun c n => c<L.grid → Goals L X c n)
    (fun n _ ih c hc => goals_step hp hX hf rows init words hc
      (fun n' hn' hlt => ih n' hn' hlt c hc))
    c n hn hc

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Mbar.ScalarFaults -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.MbarRing MbarRow

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {c : Nat}

/-- **No record of a scalar object faults**: the gate of each arrival or notification is a
reuse path (`goals_all`). -/
theorem fault_free (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hc : c<L.grid) (o : Object) :
    ∀ r ∈ X.objects (o.loc L c), r.fault=none := by
  have all := goals_all hp hX hf rows init words c hc
  have reach (n' : AsyncCopy.Ref × Bool) (hn' : n' ∈ Reach.nodes L X) := all n' hn'
  cases o with
  | prob s =>
    have gate : Unit.Gated L kernel Assumptions.all X ((Object.prob s).loc L c) 1
        (fun _ => c*L.block) 0 := by
      apply Unit.gated_of_paths
      intro a i pc sc he hpos
      exact ⟨KV.leader L X c 7,prob_path hp hX hf rows init words hc he (by omega)
        (fun n' hn' _ => all n' hn')⟩
    exact (probability hX rows init (c := c) s).fault_free hX @gate
  | score s =>
    refine (notification hp hX hf rows init (c := c) (.inl ⟨s,rfl⟩)).fault_free hX
      (Notify.gated_of_paths (K := kernel) (A := Assumptions.all)
        fun {i pc sp rank} he hm ht hrec hpos => ?_)
    obtain ⟨r,hr,hid⟩ := hrec
    obtain ⟨_,_,_,_,mem⟩ := Reach.notify_rec hX hr hid
    exact ⟨c*L.block,score_path hp hX hf rows init words hc (ToArrival.zero hX) he hm mem (by omega)
      (fun n' hn' _ => all n' hn')⟩
  | done =>
    refine (notification hp hX hf rows init (c := c) (.inr rfl)).fault_free hX
      (Notify.gated_of_paths (K := kernel) (A := Assumptions.all)
        fun {i pc sp rank} he hm ht hrec hpos => ?_)
    obtain ⟨r,hr,hid⟩ := hrec
    obtain ⟨_,_,_,_,mem⟩ := Reach.notify_rec hX hr hid
    exact ⟨c*L.block,done_path hp hX hf rows init words hc (ToArrival.zero hX) he hm mem (by omega)
      (fun n' hn' _ => all n' hn')⟩

/-- The recurrent scalar rows of the initialization table are the scalar objects. -/
theorem slot_object (j : Fin 12) (low : 6≤j.val) (high : j.val<11) :
    ∃ o : Object, MbarRow.initOffset j=o.offset := by
  obtain ⟨j,hj⟩ := j
  interval_cases j
  · exact ⟨.score 0,rfl⟩
  · exact ⟨.prob 0,rfl⟩
  · exact ⟨.score 1,rfl⟩
  · exact ⟨.prob 1,rfl⟩
  · exact ⟨.done,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.Bar.AlignedLanes -/

section

public section

/-! # ERR-ALIGNED, divergence at `barrier{.cta}`

The lanes of a warp at the same barrier ordinal are at the same pc. A worker warp has one pc per
ordinal (`Export.worker_bar_pc`). A data warp has one per ordinal not counting the optional
rendezvous at pc 2326, which takes the place of the fourth fixed rendezvous of a round
(`Export.data_bar_pc`); the lanes agree on it by `rescale_follow`. The induction is over the
ordinal: below it the lanes are at equal pcs, so they have made the same numbers of optional
and publication rendezvous. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar
open PTX Protocol.Shared
open PTX.V5.Core (countP_take_succ countP_take_mono)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem clash (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {a ia b ib ca cb}
    (ea : X.get (a,ia) = some ⟨2326, .bar 0 ca .sync⟩)
    (eb : X.get (b,ib) = some ⟨999, .bar 0 cb .sync⟩) (la : a % L.block < 128)
    (lb : b % L.block < 128) (cta : b / L.block = a / L.block)
    (ord : ((X.tr b).take ib).countP (Execution.isBarId 0) =
      ((X.tr a).take ia).countP (Execution.isBarId 0)) : False := by
  have uni := rescale_agree hp hX hf safe ea (fun _ => nofun) (by dsimp only; decide)
    (by dsimp only; decide) la
  have := rescale_follow hp hX hf safe uni la lb cta ea rfl eb (by decide) ord
  omega

private theorem ord_eq {Q' : Event → Bool} {g j n' : Nat} {e : Event}
    (he : X.get (g,j) = some e) (be : Execution.isBar e = true)
    (c : ((X.tr g).take j).countP Execution.isBar = n') :
    ordEv X Execution.isBar Q' g n' = Q' e := by
  rw [← c]
  exact ordEv_eq he be

private theorem count_eq {Q' : Event → Bool} (hqp : ∀ e, Q' e = true → Execution.isBar e = true)
    {x ix y iy n}
    (ox : ((X.tr x).take ix).countP Execution.isBar = n)
    (oy : ((X.tr y).take iy).countP Execution.isBar = n)
    (same : ∀ n' < n, ordEv X Execution.isBar Q' x n' = ordEv X Execution.isBar Q' y n') :
    ((X.tr x).take ix).countP Q' = ((X.tr y).take iy).countP Q' := by
  rw [countP_ordinal hqp, countP_ordinal hqp, ox, oy]
  exact List.countP_congr fun n' mem => by rw [same n' (List.mem_range.mp mem)]

private theorem rescale_isBar (e : Event) (h : rescaleBar e = true) : Execution.isBar e = true := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [rescaleBar, Execution.isBarId, Execution.isBar]

private theorem one_isBar (e : Event) (h : Execution.isBarId 1 e = true) :
    Execution.isBar e = true := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [Execution.isBarId, Execution.isBar]

private theorem data_agree (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) (n : Nat) :
    ∀ {x ix y iy px py kx ky}, x / L.block = y / L.block → x % L.block < 128 →
      y % L.block < 128 →
      X.get (x,ix) = some ⟨px,kx⟩ → X.get (y,iy) = some ⟨py,ky⟩ →
      Execution.isBar ⟨px,kx⟩ = true → Execution.isBar ⟨py,ky⟩ = true →
      ((X.tr x).take ix).countP Execution.isBar = n →
      ((X.tr y).take iy).countP Execution.isBar = n → px = py := by
  have hb : L.block = 256 := hp.block
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x ix y iy px py kx ky cta lx ly hx hy bx by' ox oy
  obtain ⟨ax, nx, dx, rfl⟩ := bar_shape bx
  obtain ⟨ay, ny, dy, rfl⟩ := bar_shape by'
  have early : ∀ n' < n, ∃ jx jy ex ey, X.get (x,jx) = some ex ∧ X.get (y,jy) = some ey ∧
      Execution.isBar ex = true ∧ Execution.isBar ey = true ∧
      ((X.tr x).take jx).countP Execution.isBar = n' ∧
      ((X.tr y).take jy).countP Execution.isBar = n' ∧ ex.pc = ey.pc := by
    intro n' lt
    obtain ⟨jx, ⟨qx, kx'⟩, -, gx, bx', cx⟩ := exists_nthEv (X := X) (p := Execution.isBar) (g := x)
      (k := ix) (n := n') (by omega)
    obtain ⟨jy, ⟨qy, ky'⟩, -, gy, by'', cy⟩ := exists_nthEv (X := X) (p := Execution.isBar)
      (g := y) (k := iy) (n := n') (by omega)
    exact ⟨jx, jy, _, _, gx, gy, bx', by'', cx, cy, ih n' lt cta lx ly gx gy bx' by'' cx cy⟩
  have same {Q' : Event → Bool}
      (id : ∀ e e' : Event, e.pc = e'.pc → Execution.isBarId 0 e = Execution.isBarId 0 e' →
        Execution.isBarId 1 e = Execution.isBarId 1 e' → Q' e = Q' e') :
      ∀ n' < n, ordEv X Execution.isBar Q' x n' = ordEv X Execution.isBar Q' y n' := by
    intro n' lt
    obtain ⟨jx, jy, ex, ey, gx, gy, bex, bey, cx, cy, pcs⟩ := early n' lt
    rw [ord_eq gx bex cx, ord_eq gy bey cy]
    obtain ⟨pe, ke⟩ := ex
    obtain ⟨pf, kf⟩ := ey
    simp only at pcs
    subst pcs
    exact id _ _ rfl (isBarId_of_pc hX hb gx gy bex bey 0) (isBarId_of_pc hX hb gx gy bex bey 1)
  have res : ((X.tr x).take ix).countP rescaleBar = ((X.tr y).take iy).countP rescaleBar :=
    count_eq rescale_isBar ox oy (same fun e e' hpc h0 _ => by simp only [rescaleBar, h0, hpc])
  have one : ((X.tr x).take ix).countP (Execution.isBarId 1) =
      ((X.tr y).take iy).countP (Execution.isBarId 1) :=
    count_eq one_isBar ox oy (same fun e e' _ _ h1 => h1)
  have sx := bar_count_split (g := x) (k := ix) hX hb
  have sy := bar_count_split (g := y) (k := iy) hX hb
  have zero : ((X.tr x).take ix).countP (Execution.isBarId 0) =
      ((X.tr y).take iy).countP (Execution.isBarId 0) := by omega
  have rx := count_rescale hp hX hx
  have ry := count_rescale hp hX hy
  have kx := Export.data_bar_pc hp hX hf hx lx
  have ky := Export.data_bar_pc hp hX hf hy ly
  dsimp only at kx ky
  rw [← cta] at ky
  have teq : ((X.tr x).take ix).countP (Execution.isBarId 0) +
      ((X.tr x).take ix).countP (Execution.isBarId 1) -
      ((X.tr x).take ix).countP (fun e => e.pc == 2326) =
      ((X.tr y).take iy).countP (Execution.isBarId 0) +
      ((X.tr y).take iy).countP (Execution.isBarId 1) -
      ((X.tr y).take iy).countP (fun e => e.pc == 2326) := by
    rw [rx, ry, res, zero, one]
  rw [teq] at kx
  have off : ∀ q, q = 999 ∨ q = 2326 → q ∉ Lib.barOneSites := by
    rintro q (rfl | rfl) <;> decide
  rcases kx with h | ⟨h, h'⟩ <;> rcases ky with g | ⟨g, g'⟩
  · exact h.trans g.symm
  · exfalso
    obtain ⟨ix0, dx0⟩ := zero_sync hX hb hx (off _ (.inl (h.trans g')))
    obtain ⟨iy0, dy0⟩ := zero_sync hX hb hy (off _ (.inr g))
    subst ix0 iy0 dx0 dy0
    rw [h.trans g'] at hx
    rw [g] at hy
    exact clash hp hX hf safe hy hx ly lx cta zero
  · exfalso
    obtain ⟨ix0, dx0⟩ := zero_sync hX hb hx (off _ (.inr h))
    obtain ⟨iy0, dy0⟩ := zero_sync hX hb hy (off _ (.inl (g.trans h')))
    subst ix0 iy0 dx0 dy0
    rw [g.trans h'] at hy
    rw [h] at hx
    exact clash hp hX hf safe hx hy lx ly cta.symm zero.symm
  · exact h.trans g.symm

/-- **Two data lanes of a CTA at the same barrier ordinal are at the same pc.** -/
theorem data_bar_agree (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {x ix y iy px py kx ky}
    (cta : x / L.block = y / L.block) (lx : x % L.block < 128) (ly : y % L.block < 128)
    (hx : X.get (x,ix) = some ⟨px,kx⟩) (hy : X.get (y,iy) = some ⟨py,ky⟩)
    (bx : Execution.isBar ⟨px,kx⟩ = true) (by' : Execution.isBar ⟨py,ky⟩ = true)
    (ord : ((X.tr x).take ix).countP Execution.isBar = ((X.tr y).take iy).countP Execution.isBar) :
    px = py :=
  data_agree hp hX hf safe _ cta lx ly hx hy bx by' rfl ord.symm

private theorem zero_isBar (e : Event) (h : Execution.isBarId 0 e = true) :
    Execution.isBar e = true := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [Execution.isBarId, Execution.isBar]

private theorem ord_same (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {x ix y iy N}
    (cta : x / L.block = y / L.block) (lx : x % L.block < 128) (ly : y % L.block < 128)
    (hxN : N ≤ ((X.tr x).take ix).countP Execution.isBar)
    (hyN : N ≤ ((X.tr y).take iy).countP Execution.isBar) {Q' : Event → Bool}
    (id : ∀ e e' : Event, e.pc = e'.pc → Execution.isBarId 0 e = Execution.isBarId 0 e' →
      Execution.isBarId 1 e = Execution.isBarId 1 e' → Q' e = Q' e') :
    ∀ n' < N, ordEv X Execution.isBar Q' x n' = ordEv X Execution.isBar Q' y n' := by
  intro n' lt
  obtain ⟨jx, ⟨qx, kx⟩, -, gx, bx, cx⟩ := exists_nthEv (X := X) (p := Execution.isBar) (g := x)
    (k := ix) (n := n') (by omega)
  obtain ⟨jy, ⟨qy, ky⟩, -, gy, by', cy⟩ := exists_nthEv (X := X) (p := Execution.isBar)
    (g := y) (k := iy) (n := n') (by omega)
  have pcs := data_bar_agree hp hX hf safe cta lx ly gx gy bx by' (cx.trans cy.symm)
  rw [ord_eq gx bx cx, ord_eq gy by' cy]
  subst pcs
  exact id _ _ rfl (isBarId_of_pc hX hp.block gx gy bx by' 0)
    (isBarId_of_pc hX hp.block gx gy bx by' 1)

private theorem zero_lt_false (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {x ix y iy pc c md}
    (cta : x / L.block = y / L.block) (lx : x % L.block < 128) (ly : y % L.block < 128)
    (hx : X.get (x,ix) = some ⟨pc,.bar 0 c md⟩)
    (ord : ((X.tr x).take ix).countP (Execution.isBarId 0) =
      ((X.tr y).take iy).countP (Execution.isBarId 0))
    (lt : ((X.tr x).take ix).countP Execution.isBar < ((X.tr y).take iy).countP Execution.isBar) :
    False := by
  have hb : L.block = 256 := hp.block
  obtain ⟨j, ⟨q, kq⟩, hj, gj, bj, cj⟩ := exists_nthEv (X := X) (p := Execution.isBar) (g := y)
    (k := iy) (n := ((X.tr x).take ix).countP Execution.isBar) (by omega)
  have bx : Execution.isBar ⟨pc, .bar 0 c md⟩ = true := by simp [Execution.isBar]
  have same := ord_same hp hX hf safe cta lx ly le_rfl lt.le (Q' := Execution.isBarId 0)
    (fun e e' _ h0 _ => h0)
  have c0eq := count_eq (Q' := Execution.isBarId 0) zero_isBar rfl cj same
  have pq := data_bar_agree hp hX hf safe cta lx ly hx gj bx bj cj.symm
  obtain ⟨id', cnt', md', rfl⟩ := bar_shape bj
  have i0 := bar_id_of_pc hX hb hx
  have i1 := bar_id_of_pc hX hb gj
  subst pq
  have hid : id' = 0 := i1.trans i0.symm
  subst hid
  have step := countP_take_succ (p := Execution.isBarId 0) gj (by simp [Execution.isBarId])
  have mono := countP_take_mono (Execution.isBarId 0) (X.tr y) (show j + 1 ≤ iy from hj)
  omega

/-- **Two data lanes of a CTA with the same number of earlier barrier-0 events have the same
number of earlier barrier events.** -/
theorem zero_count_isBar (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {x ix y iy pc pc' c c' md md'}
    (cta : x / L.block = y / L.block) (lx : x % L.block < 128) (ly : y % L.block < 128)
    (hx : X.get (x,ix) = some ⟨pc,.bar 0 c md⟩) (hy : X.get (y,iy) = some ⟨pc',.bar 0 c' md'⟩)
    (ord : ((X.tr x).take ix).countP (Execution.isBarId 0) =
      ((X.tr y).take iy).countP (Execution.isBarId 0)) :
    ((X.tr x).take ix).countP Execution.isBar = ((X.tr y).take iy).countP Execution.isBar := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact zero_lt_false hp hX hf safe cta lx ly hx ord lt
  · exact zero_lt_false hp hX hf safe cta.symm ly lx hy ord.symm gt

private theorem final_lt_false (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {x ix y iy px py}
    (cta : x / L.block = y / L.block) (lx : x % L.block < 128) (ly : y % L.block < 128)
    (hx : X.get (x,ix) = some ⟨px,.bar 0 none .sync⟩)
    (hy : X.get (y,iy) = some ⟨py,.bar 0 none .sync⟩)
    (ox : 2 ≤ ((X.tr x).take ix).countP (Execution.isBarId 0))
    (oy : 2 ≤ ((X.tr y).take iy).countP (Execution.isBarId 0))
    (lt : ((X.tr x).take ix).countP Execution.isBar < ((X.tr y).take iy).countP Execution.isBar) :
    False := by
  obtain ⟨j, ⟨q, kq⟩, hj, gj, bj, cj⟩ := exists_nthEv (X := X) (p := Execution.isBar) (g := y)
    (k := iy) (n := ((X.tr x).take ix).countP Execution.isBar) (by omega)
  have bx : Execution.isBar ⟨px, .bar 0 none .sync⟩ = true := by simp [Execution.isBar]
  have pq := data_bar_agree hp hX hf safe cta lx ly hx gj bx bj cj.symm
  subst pq
  have fin := (Export.final_late hp hX hx).mpr ox
  have first := Export.final_first hp hX hy ((Export.final_late hp hX hy).mpr oy)
  have mem : (⟨px, kq⟩ : Event) ∈ (X.tr y).take iy :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact gj)
  exact List.countP_eq_zero.mp first _ mem fin

/-- **Two data lanes of a CTA agree on the number of barrier-zero events before their
last-generation arrival.** -/
theorem final_ordinal_agree (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {x ix y iy px py}
    (cta : x / L.block = y / L.block) (lx : x % L.block < 128) (ly : y % L.block < 128)
    (hx : X.get (x,ix) = some ⟨px,.bar 0 none .sync⟩)
    (hy : X.get (y,iy) = some ⟨py,.bar 0 none .sync⟩)
    (ox : 2 ≤ ((X.tr x).take ix).countP (Execution.isBarId 0))
    (oy : 2 ≤ ((X.tr y).take iy).countP (Execution.isBarId 0)) :
    ((X.tr x).take ix).countP (Execution.isBarId 0) =
      ((X.tr y).take iy).countP (Execution.isBarId 0) := by
  have eq : ((X.tr x).take ix).countP Execution.isBar =
      ((X.tr y).take iy).countP Execution.isBar := by
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact final_lt_false hp hX hf safe cta lx ly hx hy ox oy lt
    · exact final_lt_false hp hX hf safe cta.symm ly lx hy hx oy ox gt
  have same := ord_same hp hX hf safe cta lx ly le_rfl eq.le (Q' := Execution.isBarId 0)
    (fun e e' _ h0 _ => h0)
  exact count_eq (Q' := Execution.isBarId 0) zero_isBar rfl eq.symm same

private theorem cnt_of_pc (hX : Consistent L kernel Assumptions.all m X) (hb : L.block = 256)
    {i j pc c c' md md'} (hi : X.get i = some ⟨pc,.bar 0 c md⟩)
    (hj : X.get j = some ⟨pc,.bar 0 c' md'⟩) : c = c' := by
  obtain ⟨-, r⟩ := Lib.recorded_bar hX hb hi
  obtain ⟨-, r'⟩ := Lib.recorded_bar hX hb hj
  have disj : ∀ p ∈ BarRow.fullZeroSites, p ∉ BarRow.halfZeroSites := by decide
  rcases r with ⟨h, -⟩ | ⟨-, e, f⟩ | ⟨-, e, hh⟩
  · exact absurd h (by decide)
  · rcases r' with ⟨h', -⟩ | ⟨-, e', f'⟩ | ⟨-, e', hh'⟩
    · exact absurd h' (by decide)
    · exact e.trans e'.symm
    · exact absurd hh' (disj _ f)
  · rcases r' with ⟨h', -⟩ | ⟨-, e', f'⟩ | ⟨-, e', hh'⟩
    · exact absurd h' (by decide)
    · exact absurd hh (disj _ f')
    · exact e.trans e'.symm

/-- **Two data lanes of a CTA agree on the count of their barrier-0 arrival of each ordinal.** -/
theorem alpha_agree (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {x ix y iy pc pc' c c' md md'}
    (cta : x / L.block = y / L.block) (lx : x % L.block < 128) (ly : y % L.block < 128)
    (hx : X.get (x,ix) = some ⟨pc,.bar 0 c md⟩) (hy : X.get (y,iy) = some ⟨pc',.bar 0 c' md'⟩)
    (ord : ((X.tr x).take ix).countP (Execution.isBarId 0) =
      ((X.tr y).take iy).countP (Execution.isBarId 0)) : c = c' := by
  have ordB := zero_count_isBar hp hX hf safe cta lx ly hx hy ord
  have pcs := data_bar_agree hp hX hf safe cta lx ly hx hy (by simp [Execution.isBar])
    (by simp [Execution.isBar]) ordB
  subst pcs
  exact cnt_of_pc hX hp.block hx hy

/-- **The lanes of a warp at the same barrier ordinal are at the same pc.** -/
theorem bar_same_pc (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (safe : ¬ Race L X) {x ix y iy px py kx ky}
    (w : SameWarp L x y) (hx : X.get (x,ix) = some ⟨px,kx⟩) (hy : X.get (y,iy) = some ⟨py,ky⟩)
    (bx : Execution.isBar ⟨px,kx⟩ = true) (by' : Execution.isBar ⟨py,ky⟩ = true)
    (ord : ((X.tr x).take ix).countP Execution.isBar = ((X.tr y).take iy).countP Execution.isBar) :
    px = py := by
  have hb : L.block = 256 := hp.block
  by_cases lx : x % L.block < 128
  · exact data_bar_agree hp hX hf safe w.1.2.2 lx (by have := w.2; omega) hx hy bx by' ord
  · obtain ⟨ax, nx, dx, rfl⟩ := bar_shape bx
    obtain ⟨ay, ny, dy, rfl⟩ := bar_shape by'
    have ly : ¬ y % L.block < 128 := by have := w.2; omega
    have a := Export.worker_bar_pc hp hX words hx (by omega)
    have b := Export.worker_bar_pc hp hX words hy (by omega)
    dsimp only at a b
    rw [a, b, ← bar_count_split hX hb, ← bar_count_split hX hb, ord, w.2]

/-- **No two lanes of a warp diverge at `barrier{.cta}`.** -/
theorem not_divergent (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (safe : ¬ Race L X) :
    ¬ AlignedClass.bar.Divergent L kernel X := by
  rintro ⟨e, f, pe, pf, ke, kf, w, he, hf', bx, by', ord, -, hne⟩
  rcases hne with hne | hne
  · exact hne (bar_same_pc hp hX hf words safe w he hf' bx by' ord)
  · exact hne rfl

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar

end
end

/-! ## Protocol.Bar.CtaMismatch -/

section

public section

/-! # ERR-CTA-BARRIER: no count mismatch on named barrier 0

Barrier 0 serves three groups in turn: all eight warps (the two startup rendezvous), the four
data warps with the count 128 (`Export.barZeroSources`), and all eight warps again for the final
rendezvous. A fault is a pending `bar.sync` lane whose count differs from the open generation's
(`NamedBar.Multi.no_fault_of_mismatch`). With the phased ledger of the data group
(`NamedBar.phased_run`), the data lanes agree on the count of each ordinal (`alpha_agree`), and the
workers' final rendezvous follows every half-CTA rendezvous (`worker_late`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **No count mismatch on a named barrier.** -/
theorem bar_no_mismatch (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (safe : ¬ Race L X) :
    NamedBar.Multi.NoMismatch L X := by
  intro c hc s hrun id g pc k n cnt e hgb he1 hbar hfree hgx hndup hk hn hkn i u t w2 cnt2 lanes2
    g2 e2 hi ha hgen htg hp2 hm2
  have hb256 : L.block = 256 := hp.block
  obtain ⟨-, hsrcs, -⟩ := hX.ctaBar.2 c hc
  obtain ⟨hg2b, he2, pc2, mode2, hb2⟩ := hsrcs _ (List.mem_of_getElem? hi) (g2, e2) hm2
  simp only at hg2b he2 hb2
  have hbar2 : X.IsBarrier e2 id cnt2 pc2 := hX.isBarrier_of_arrival (K := kernel) Fact.out
    ⟨mode2, hb2⟩
  by_cases hid : id = 0
  · subst hid
    have hge : e.1 < L.threads := by rw [he1]; exact NamedBar.cta_thread_lt hc hgb
    have hmodE : e.1 % L.block = g := by
      rw [he1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hgb]
    have hdivE : e.1 / L.block = c := by rw [he1]; exact lane_div hgb
    have hge2 : e2.1 < L.threads := by rw [he2]; exact NamedBar.cta_thread_lt hc hg2b
    have hmodE2 : e2.1 % L.block = g2 := by
      rw [he2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg2b]
    have hdivE2 : e2.1 / L.block = c := by rw [he2]; exact lane_div hg2b
    have htn : CtaBarrier.target L.block none = .ok (CtaBarrier.warps L.block) := by
      simp [CtaBarrier.target]
    have hSrc := Export.barZeroSources hp hX
    have hprot := hSrc.protocol hX hc
    have hl := NamedBar.phased_run (group_sub hp) (Finset.card_range _) (group_ne hp)
      group_target hprot hrun
    have hlive : CtaBarrier.warpLive L.block s.exited (g / 32) :=
      NamedBar.warpLive_of_lane hgb hgx
    have hlast : ¬ e.2 + 1 < (X.tr e.1).length :=
      barrier_unrecorded_last hX hbar (by rw [hdivE]; exact hfree)
    have hord := NamedBar.Multi.pending_ordinal hX hc hrun hgb he1 hbar hfree hgx
    have hse := hSrc e pc cnt ⟨.sync, hbar⟩ hge
    rw [hmodE] at hse
    obtain ⟨hql, hq2, hqw, -, hord2, hle2⟩ := NamedBar.record_ordinal hX hc hrun hi ha hm2
    simp only at hord2
    have hse2 := hSrc e2 pc2 cnt2 ⟨mode2, hb2⟩ hge2
    rw [hmodE2, ← hord2, hqw] at hse2
    have hne : cnt ≠ cnt2 := by
      rintro rfl
      exact hkn (Except.ok.inj (htg.symm.trans hn))
    have hwrange : ∀ {w : Nat}, w ∈ Finset.range 4 ↔ w < 4 := by
      intro w
      simp
    by_cases hD : g < 128
    · -- the pending arrival is a data warp's
      have hwD : g / 32 ∈ Finset.range 4 := hwrange.mpr (by omega)
      have hbal := hl.balD (g / 32) hwD hlive
      simp only [hndup, ↓reduceIte, Nat.add_zero] at hbal
      have hoe : ((X.tr e.1).take e.2).countP (Execution.isBarId 0) =
          (s.slots 0).generation := hord.trans hbal
      by_cases hw2D : w2 ∈ Finset.range 4
      · have hg2 := NamedBar.gen_of_record (group_sub hp) (Finset.card_range _) (group_ne hp)
          group_target hprot ha hp2 (.inl hw2D)
        have hg2d : g2 < 128 := by have := hwrange.mp hw2D; omega
        exact hne (alpha_agree hp hX hf safe (by rw [hdivE, hdivE2]) (by rw [hmodE]; exact hD)
          (by rw [hmodE2]; exact hg2d) hbar hb2 (by omega))
      · have hg2d : 128 ≤ g2 := by
          have := hwrange.not.mp hw2D
          omega
        by_cases hN2 : ((X.tr e2.1).take e2.2).countP (Execution.isBarId 0) < 2
        · have hg2 := NamedBar.gen_of_record (group_sub hp) (Finset.card_range _) (group_ne hp)
            group_target hprot ha hp2 (.inr (by omega))
          have hc1 : cnt = none := by
            rcases hse with h | ⟨-, -, h⟩
            · exact h
            · omega
          have hc2 : cnt2 = none := by
            rcases hse2 with h | ⟨-, -, h⟩
            · exact h
            · omega
          exact hne (hc1.trans hc2.symm)
        · have hge2' : 2 ≤ ((X.tr e2.1).take e2.2).countP (Execution.isBarId 0) := by omega
          by_cases hc128 : cnt = some 128
          · subst hc128
            exact hlast (worker_late hp hX words (g := e2.1) (by rw [hmodE2]; exact hg2d) hb2
              hge2' (by rw [hdivE, hdivE2]) hbar)
          · have hc1 : cnt = none := by
              rcases hse with h | ⟨h, -, -⟩
              · exact h
              · exact absurd h hc128
            have hc2 : cnt2 = none := by
              rcases hse2 with h | ⟨-, h, -⟩
              · exact h
              · exact absurd h hw2D
            exact hne (hc1.trans hc2.symm)
    · -- the pending arrival is a worker's: the open generation is a data generation
      have hgw : 128 ≤ g := by omega
      have hc1 : cnt = none := by
        rcases hse with h | ⟨-, h, -⟩
        · exact h
        · have := hwrange.mp h
          omega
      subst hc1
      have hn8 : n = CtaBarrier.warps L.block :=
        Except.ok.inj (hn.symm.trans htn)
      obtain ⟨hkk, -, hk4⟩ := hl.some_info k hk
      have hk4' : k = 4 := by
        rcases hkk with h | h
        · exact absurd (h.trans hn8.symm) hkn
        · exact h
      obtain ⟨-, hgam⟩ := hk4 hk4'
      have hwr : g / 32 ∈ Finset.range (CtaBarrier.warps L.block) := by
        simp only [Finset.mem_range, CtaBarrier.warps, hb256]
        omega
      have hearly := (hl.early (g / 32) hwr hlive).2 hgam
      have hoe : 2 ≤ ((X.tr e.1).take e.2).countP (Execution.isBarId 0) := by omega
      have hc2 : cnt2 = some 128 := by
        rcases hse2 with h | ⟨h, -, -⟩
        · subst h
          exfalso
          have := Except.ok.inj (htg.symm.trans htn)
          rw [hk4'] at this
          simp [hb256, CtaBarrier.warps] at this
        · exact h
      subst hc2
      have hw2D : w2 ∈ Finset.range 4 := by
        rcases hse2 with h | ⟨-, h, -⟩
        · exact absurd h (by simp)
        · exact h
      have hg2d : g2 < 128 := by have := hwrange.mp hw2D; omega
      have hpass := worker_late hp hX words (g := e.1) (by rw [hmodE]; exact hgw) hbar hoe
        (by rw [hdivE, hdivE2]) hbar2
      have hg2 := NamedBar.gen_of_record (group_sub hp) (Finset.card_range _) (group_ne hp)
        group_target hprot ha hp2 (.inl hw2D)
      obtain ⟨key, hk', hdone⟩ := ctaBarDone_of_returned hX hbar2 hpass
      have hkeq := NamedBar.D_arrival_key hX hSrc (group_sub hp) (Finset.card_range _)
        (group_ne hp) group_target hb2 (by rw [hmodE2]; exact hwrange.mpr (by omega))
        (CtaBarK.arrival hk')
      have hmod : (0 + 16 * ((X.tr e2.1).take e2.2).countP (Execution.isBarId 0)) % 16 = 0 := by
        omega
      have hdiv : (0 + 16 * ((X.tr e2.1).take e2.2).countP (Execution.isBarId 0)) / 16 =
          ((X.tr e2.1).take e2.2).countP (Execution.isBarId 0) := by omega
      unfold CtaBarDone at hdone
      rw [hkeq, hmod, hdiv, hdivE2] at hdone
      have := CtaBarrier.released_generation_lt hrun hdone
      omega
  · -- every other barrier has no count: the counts agree
    have hc1 : cnt = none := by
      rcases Lib.recorded_bar hX hb256 hbar with ⟨-, ⟨-, h, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩⟩
      · exact h
      · exact absurd h0 hid
      · exact absurd h0 hid
    have hc2 : cnt2 = none := by
      rcases Lib.recorded_bar hX hb256 hbar2 with ⟨-, ⟨-, h, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩⟩
      · exact h
      · exact absurd h0 hid
      · exact absurd h0 hid
    subst hc1 hc2
    exact hkn (Except.ok.inj (htg.symm.trans hn))

/-- **No CTA barrier arrival faults.** -/
theorem no_cta_bar_fault (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) (safe : ¬ Race L X) : ¬ CtaBarFault L X :=
  NamedBar.Multi.no_fault_of_mismatch hX (bar_no_mismatch hp hX hf words safe)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Bar

end
end

/-! ## Protocol.Alpha.Agree -/

section

public section

/-! # The first stage of the minimum butterfly agrees between the two halves of a warp

The rescale factor a lane sends at pc 2242 is a function of the words its shuffles of pc 1838
sent and received (`Softmax.Export.alpha_operand`). The shuffles of pc 1838 of two lanes of a warp
that agree modulo 16 are the same shuffles of one ordinal, each lane's received word the other's
sent word (the butterfly's partner), so the words of the rounds before agree up to the order of
the two halves, and the running maximum and the new maximum do not depend on it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX.V5.Core (b32)
open PTX PTX.Proof Softmax.Export

/-- Word lists that agree round by round, each round's pair equal or swapped. -/
inductive Corr : List (Value × Value) → List (Value × Value) → Prop
  | nil : Corr [] []
  | snoc {ps ps' : List (Value × Value)} {p p' : Value × Value} : Corr ps ps' →
      (p = p' ∨ p = (p'.2, p'.1)) → Corr (ps ++ [p]) (ps' ++ [p'])

private theorem corr_mx (m : Value) {p p' : Value × Value} (h : p = p' ∨ p = (p'.2, p'.1)) :
    Lib.mxWord m p.1 p.2 = Lib.mxWord m p'.1 p'.2 := by
  rcases h with rfl | rfl
  · rfl
  · exact Lib.mxWord_swap _ _ _

private theorem corr_m (c : Value) {ps ps' : List (Value × Value)} (h : Corr ps ps') :
    Softmax.Data.mAfter c ps = Softmax.Data.mAfter c ps' := by
  induction h with
  | nil => rfl
  | snoc _ hp ih => rw [Softmax.Data.mAfter_append, Softmax.Data.mAfter_append, ih, corr_mx _ hp]

/-- Agreeing words give the same running maximum and new maximum. -/
theorem Corr.rescale (L : Launch) {ps ps' : List (Value × Value)} (h : Corr ps ps') :
    Softmax.Data.mAfter (Softmax.Data.scaleW L) ps.dropLast =
        Softmax.Data.mAfter (Softmax.Data.scaleW L) ps'.dropLast ∧
      (match ps.getLast? with
        | some p => Lib.mxWord (Softmax.Data.mAfter (Softmax.Data.scaleW L) ps.dropLast) p.1 p.2
        | none => b32 0) =
      (match ps'.getLast? with
        | some p => Lib.mxWord (Softmax.Data.mAfter (Softmax.Data.scaleW L) ps'.dropLast) p.1 p.2
        | none => b32 0) := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | snoc h hp =>
    simp only [List.dropLast_concat, List.getLast?_concat]
    rw [corr_m _ h, corr_mx _ hp]
    exact ⟨rfl, rfl⟩

private theorem count_mono (l : List Event) (a b : Nat) (h : a ≤ b) (p : Event → Bool) :
    (l.take a).countP p ≤ (l.take b).countP p := by
  have := List.take_append_drop a (l.take b)
  rw [List.take_take, Nat.min_eq_left h] at this
  conv => rhs; rw [← this]
  rw [List.countP_append]; omega

/-- Two shuffles of one lane with the same ordinal are the same event. -/
private theorem shfl_index_eq {X : Execution} {g w w' : Nat} {e e' : Event}
    (get : X.get (g, w) = some e) (get' : X.get (g, w') = some e')
    (s : Execution.isShfl e = true) (s' : Execution.isShfl e' = true)
    (cnt : ((X.tr g).take w).countP Execution.isShfl =
      ((X.tr g).take w').countP Execution.isShfl) : w = w' := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have c := count_succ get
    have m := count_mono (X.tr g) (w + 1) w' lt Execution.isShfl
    simp [s] at c
    omega
  · have c := count_succ get'
    have m := count_mono (X.tr g) (w' + 1) w gt Execution.isShfl
    simp [s'] at c
    omega

private theorem partner_lane16 {g : Nat} :
    (g-g%32+(g%32 ^^^ 16))%32=g%32 ^^^ 16 ∧
      (g-g%32+(g%32 ^^^ 16))-(g-g%32+(g%32 ^^^ 16))%32=g-g%32 := by
  have : g%32 ^^^ 16<32 := Nat.xor_lt_two_pow (n:=5) (Nat.mod_lt _ (by decide)) (by decide)
  omega

/-- **The partner of a shuffle of pc 1838** is the shuffle of pc 1838 of the lane 16 away, with
the same ordinal: it sent what this lane received and received what this lane sent. -/
public theorem partner_1838 {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat}
    {a recv ok} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (get : X.get (g, k) = some ⟨1838, .shfl .bfly a 16 31 recv ok⟩)
    (lane : g%L.block<128) :
    ∃ j ok', X.get (g-g%32+(g%32 ^^^ 16), j) = some ⟨1838, .shfl .bfly recv 16 31 a ok'⟩ ∧
      ((X.tr (g-g%32+(g%32 ^^^ 16))).take j).countP Execution.isShfl =
        ((X.tr g).take k).countP Execution.isShfl := by
  have hb : L.block=256 := hp.block
  obtain ⟨j,pc',b',c',r',o',got,count⟩ := decision_partner hp hX hf get (Or.inl rfl) lane
  have lane32 : laneOf L g=g%32 := by unfold laneOf; rw [hb]; omega
  rw [lane32] at got count
  rw [bfly_source _ _ (Nat.mod_lt _ (by decide)) (by decide)] at got count
  dsimp only at got count
  obtain ⟨pl, pw⟩ := partner_lane16 (g := g)
  have low : (g-g%32+(g%32 ^^^ 16))%L.block<128 := by
    have : g%32 ^^^ 16<32 := Nat.xor_lt_two_pow (n:=5) (Nat.mod_lt _ (by decide)) (by decide)
    rw [hb] at lane ⊢; omega
  have cta : (g-g%32+(g%32 ^^^ 16))/L.block=g/L.block := by
    have : g%32 ^^^ 16<32 := Nat.xor_lt_two_pow (n:=5) (Nat.mod_lt _ (by decide)) (by decide)
    rw [hb]; omega
  obtain rfl := partner_pc_late hp hX hf get (Or.inl rfl) low cta got rfl count
  obtain ⟨-, rfl, rfl⟩ := shfl5_shape hp hX got
  obtain ⟨j2,pc2,b2,c2,r2,o2,got2,count2⟩ := decision_partner hp hX hf got (Or.inl rfl) low
  have lane32' : laneOf L (g-g%32+(g%32 ^^^ 16))=(g-g%32+(g%32 ^^^ 16))%32 := by
    unfold laneOf; rw [hb]; omega
  have x16 : g%32 ^^^ 16<32 := Nat.xor_lt_two_pow (n:=5) (Nat.mod_lt _ (by decide)) (by decide)
  rw [lane32', pw, pl, bfly_source _ _ x16 (by decide)] at got2 count2
  dsimp only at got2 count2
  have back : (g%32 ^^^ 16) ^^^ 16 = g%32 := by simp [Nat.xor_assoc]
  have back2 : g-g%32+g%32 = g := by omega
  rw [back, back2] at got2 count2
  have same := shfl_index_eq get got2 rfl rfl (by rw [count2, count])
  subst same
  have : (some (Event.mk 1838 (.shfl .bfly a 16 31 recv ok))) =
      some (Event.mk pc2 (.shfl .bfly r' b2 c2 r2 o2)) := get.symm.trans got2
  obtain ⟨-, k2⟩ := Option.some.inj this |> Event.mk.inj
  obtain ⟨-, rfl, -, -, -⟩ := Kind.shfl.inj k2
  exact ⟨j, o', got, count⟩

private theorem wordOf_not_shfl {e : Event} (h : Execution.isShfl e = false) :
    Softmax.Data.wordOf e = [] := by
  obtain ⟨p, k⟩ := e
  cases k <;> simp_all [Softmax.Data.wordOf, Execution.isShfl]

private theorem wordOf_far {e : Event} (h : e.pc ≠ 1838) : Softmax.Data.wordOf e = [] := by
  obtain ⟨p, k⟩ := e
  cases k <;> simp_all [Softmax.Data.wordOf]

/-- The rounds of two lanes of a warp that agree modulo 16, at shuffles of one ordinal: the
shuffle of pc 1838 of one is the other's or its partner's. -/
private theorem pair_pos {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g g' w w' : Nat}
    {mode a b c recv ok} {e' : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (low : g%L.block<128) (warp : g-g%32=g'-g'%32) (lanes : g%32%16=g'%32%16)
    (get : X.get (g, w) = some ⟨1838, .shfl mode a b c recv ok⟩) (get' : X.get (g', w') = some e')
    (s' : Execution.isShfl e' = true)
    (cnt : ((X.tr g).take w).countP Execution.isShfl =
      ((X.tr g').take w').countP Execution.isShfl) :
    e' = ⟨1838, .shfl .bfly a 16 31 recv ok⟩ ∨
      ∃ ok', e' = ⟨1838, .shfl .bfly recv 16 31 a ok'⟩ := by
  obtain ⟨rfl, rfl, rfl⟩ := shfl5_shape hp hX get
  have split : ∀ l<32, ∀ l'<32, l%16=l'%16 → l'=l ∨ l'=l ^^^ 16 := by decide +kernel
  have l1 : g%32<32 := Nat.mod_lt _ (by decide)
  have l2 : g'%32<32 := Nat.mod_lt _ (by decide)
  rcases split _ l1 _ l2 lanes with same | cross
  · have eq : g' = g := by omega
    subst eq
    have idx := shfl_index_eq get get' rfl s' cnt
    subst idx
    exact .inl (Option.some.inj (get.symm.trans get')).symm
  · have eq : g' = g-g%32+(g%32 ^^^ 16) := by
      have : g%32 ^^^ 16<32 := Nat.xor_lt_two_pow (n:=5) l1 (by decide)
      omega
    subst eq
    obtain ⟨j, ok', got, count⟩ := partner_1838 hp hX hf get low
    have idx := shfl_index_eq got get' rfl s' (by rw [count, cnt])
    subst idx
    exact .inr ⟨ok', (Option.some.inj (got.symm.trans get')).symm⟩

/-- The words two lanes of a warp that agree modulo 16 add at shuffles of one ordinal agree. -/
private theorem pair_corr {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g g' w w' : Nat}
    {e e' : Event} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (low : g%L.block<128) (warp : g-g%32=g'-g'%32)
    (lanes : g%32%16=g'%32%16) (get : X.get (g, w) = some e) (get' : X.get (g', w') = some e')
    (s : Execution.isShfl e = true) (s' : Execution.isShfl e' = true)
    (cnt : ((X.tr g).take w).countP Execution.isShfl =
      ((X.tr g').take w').countP Execution.isShfl) :
    (Softmax.Data.wordOf e = [] ∧ Softmax.Data.wordOf e' = []) ∨
      ∃ p p', Softmax.Data.wordOf e = [p] ∧ Softmax.Data.wordOf e' = [p'] ∧
        (p = p' ∨ p = (p'.2, p'.1)) := by
  have hb : L.block=256 := hp.block
  have low' : g'%L.block<128 := by
    rw [hb] at low ⊢
    have h1 : g%32<32 := Nat.mod_lt _ (by decide)
    have h2 : g'%32<32 := Nat.mod_lt _ (by decide)
    have h3 : (g-g%32)%32=0 := by omega
    have h4 : (g-g%32)%256≤96 := by omega
    have h5 : g'=g-g%32+g'%32 := by omega
    omega
  by_cases h : e.pc = 1838
  · obtain ⟨pc, kind⟩ := e
    change pc = 1838 at h
    subst h
    cases kind <;> simp [Execution.isShfl] at s
    rename_i mode a b c recv ok
    rcases pair_pos hp hX hf low warp lanes get get' s' cnt with rfl | ⟨ok', rfl⟩
    · exact .inr ⟨_, _, rfl, rfl, .inl rfl⟩
    · exact .inr ⟨_, _, rfl, rfl, .inr rfl⟩
  · by_cases h' : e'.pc = 1838
    · exfalso
      obtain ⟨pc, kind⟩ := e'
      change pc = 1838 at h'
      subst h'
      cases kind <;> simp [Execution.isShfl] at s'
      rename_i mode a b c recv ok
      rcases pair_pos hp hX hf low' warp.symm lanes.symm get' get s (by rw [cnt]) with
        rfl | ⟨ok', rfl⟩ <;> exact h rfl
    · exact .inl ⟨wordOf_far h, wordOf_far h'⟩

private theorem corr_extend {ps ps' : List (Value × Value)} {w w' : List (Value × Value)}
    (h : Corr ps ps')
    (hw : (w = [] ∧ w' = []) ∨ ∃ p p', w = [p] ∧ w' = [p'] ∧ (p = p' ∨ p = (p'.2, p'.1))) :
    Corr (ps ++ w) (ps' ++ w') := by
  rcases hw with ⟨rfl, rfl⟩ | ⟨p, p', rfl, rfl, hp⟩
  · simpa using h
  · exact .snoc h hp

private theorem words_nil {X : Execution} {g u : Nat}
    (h : ((X.tr g).take u).countP Execution.isShfl = 0) : Softmax.Data.roundWords X g u = [] := by
  unfold Softmax.Data.roundWords
  rw [List.flatMap_eq_nil_iff]
  intro x hx
  exact wordOf_not_shfl (by simpa using (List.countP_eq_zero.mp h x hx))

/-- **The words of two lanes agree**: the words of the rounds before two shuffle ordinals of equal
count are the same round by round, up to the order of the two halves. -/
private theorem words_corr {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g g' : Nat}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (low : g%L.block<128) (warp : g-g%32=g'-g'%32) (lanes : g%32%16=g'%32%16) :
    ∀ n u u', u+u'=n → u≤(X.tr g).length → u'≤(X.tr g').length →
      ((X.tr g).take u).countP Execution.isShfl=((X.tr g').take u').countP Execution.isShfl →
      Corr (Softmax.Data.roundWords X g u) (Softmax.Data.roundWords X g' u') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u u' hn hu hu' cnt
  rcases u with _ | w
  · rw [words_nil (by simp), words_nil (by simpa using cnt.symm)]
    exact Corr.nil
  rcases u' with _ | w'
  · rw [words_nil (by simpa using cnt), words_nil (by simp)]
    exact Corr.nil
  obtain ⟨e, get⟩ : ∃ e, X.get (g, w) = some e :=
    ⟨_, List.getElem?_eq_getElem (show w < (X.tr g).length by omega)⟩
  obtain ⟨e', get'⟩ : ∃ e', X.get (g', w') = some e' :=
    ⟨_, List.getElem?_eq_getElem (show w' < (X.tr g').length by omega)⟩
  have c1 := count_succ get
  have c2 := count_succ get'
  by_cases se : Execution.isShfl e = true
  · by_cases se' : Execution.isShfl e' = true
    · simp only [se, se', ite_true] at c1 c2
      rw [Softmax.Data.roundWords_succ get, Softmax.Data.roundWords_succ get']
      have base := ih (w + w') (by omega) w w' rfl (by omega) (by omega) (by omega)
      exact corr_extend base (pair_corr hp hX hf low warp lanes get get' se se' (by omega))
    · have no' : Execution.isShfl e' = false := by simpa using se'
      simp only [se, no', ite_true, Bool.false_eq_true, ite_false] at c1 c2
      rw [Softmax.Data.roundWords_succ get', wordOf_not_shfl no', List.append_nil]
      exact ih (w + 1 + w') (by omega) (w + 1) w' rfl hu (by omega) (by omega)
  · have no : Execution.isShfl e = false := by simpa using se
    rw [Softmax.Data.roundWords_succ get, wordOf_not_shfl no, List.append_nil]
    simp only [no, Bool.false_eq_true, ite_false] at c1
    exact ih (w + (w' + 1)) (by omega) w (w' + 1) rfl (by omega) hu' (by omega)

/-- **The first shuffle of the butterfly (pc 2242) sends the same factor from the two lanes of a
warp that agree modulo 16**, at one shuffle ordinal: both rows of the warp reduce the same
maxima. -/
theorem alpha_agree {Q : Params} {L : Launch} {m : Mem0} {X : Execution} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) : StageAgree L X 0 := by
  intro g j a r g' j' a' r' s1 s2 low warp lanes cnt
  have e1 := alpha_operand hp hX s1
  have e2 := alpha_operand hp hX s2
  obtain ⟨_, get1⟩ := s1
  obtain ⟨_, get2⟩ := s2
  have len1 : j ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp get1).1.le
  have len2 : j' ≤ (X.tr g').length := (List.getElem?_eq_some_iff.mp get2).1.le
  have C := words_corr hp hX hf low warp (by simpa using lanes) _ j j' rfl len1 len2 cnt
  obtain ⟨hm, hmx⟩ := C.rescale L
  rw [e1, e2]
  exact congrArg₂ (Softmax.Data.alphaWord (Softmax.Data.scaleW L)) hm hmx

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
end

/-! ## Protocol.Alpha.RoundNi -/

section

/-! # The words a lane sends and receives at pc 1838 are numbers or `-inf`

A lane's sent word is a number or `-inf` (`sent_ni`); the word it received is the sent word of the
lane 16 away (`partner_1838`). So every word of `roundWords` is. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared
open PTX PTX.Proof Softmax.Export Softmax.Data

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Both words of a shuffle of pc 1838 are numbers or `-inf`**, when the score loads return
numbers. -/
public theorem shfl5_ni (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (hS : ∀ g k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x) {g k : Nat} {mode b c sent recv ok}
    (lane : g % L.block < 128)
    (get : X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩) :
    SK.ni.Has sent ∧ SK.ni.Has recv := by
  refine ⟨sent_ni hp hX hf (hS g) get, ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := shfl5_shape hp hX get
  obtain ⟨j, ok', got, -⟩ := partner_1838 hp hX hf get lane
  exact sent_ni hp hX hf (hS _) got

/-- **Every word of the rounds of a lane is a number or `-inf`.** -/
public theorem roundWords_ni (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (hS : ∀ g k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x) {g j : Nat} (lane : g % L.block < 128) :
    ∀ p ∈ roundWords X g j, SK.ni.Has p.1 ∧ SK.ni.Has p.2 := by
  intro p hp'
  obtain ⟨e, he, hw⟩ := List.mem_flatMap.mp hp'
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem he
  have get : X.get (g, i) = some e := by
    show (X.tr g)[i]? = some e
    rw [← hie, List.getElem_take]
    exact List.getElem?_eq_getElem _
  obtain ⟨pc, kind⟩ := e
  cases kind with
  | shfl mode sent b c recv ok =>
    by_cases h : pc = 1838
    · subst h
      simp only [wordOf, List.mem_singleton] at hw
      subst hw
      exact shfl5_ni hp hX hf hS lane get
    · simp [wordOf, h] at hw
  | _ => simp [wordOf] at hw

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Shared

end
