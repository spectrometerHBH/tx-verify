-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Cert.Code0
import Kernels.FlashAttn4Fwd.Proof.Cert.Code1
import Kernels.FlashAttn4Fwd.Proof.Cert.Code2
import Kernels.FlashAttn4Fwd.Proof.Cert.Code3
import Kernels.FlashAttn4Fwd.Proof.Cert.Code4
import Kernels.FlashAttn4Fwd.Proof.Cert.Code6
import Kernels.FlashAttn4Fwd.Proof.Cert.Code8
import Kernels.FlashAttn4Fwd.Proof.Cert.Code9
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live
import Kernels.FlashAttn4Fwd.Proof.Cert.Code5
import Kernels.FlashAttn4Fwd.Proof.Cert.Code7
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxBase
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepArithBase
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepStart

public section

/-! # Softmax statistics-wait and row-sum steps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section

set_option maxRecDepth 100000

section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

theorem lookup_none {ex : List (Nat × Value)} {r : Nat} (h : r ∉ ex.map Prod.fst) :
    ex.lookup r = none := by
  induction ex with
  | nil => rfl
  | cons p ex ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup_cons]
    rw [show (r == k) = false from beq_false_of_ne h.1]
    exact ih h.2

/-- The row's word in stage 1, `128 ||| (x & 127)` (after the normal form of the mask). -/
theorem row_word (x : Nat) : (128 ||| x % 128 / 1 * 1 % 4294967296) = 128 + x % 128 := by
  rw [Nat.div_one, Nat.mul_one, Nat.mod_eq_of_lt (show x % 128 < 4294967296 by omega)]
  exact lor_eq_add (k := 7) (by norm_num) (Nat.mod_lt _ (by norm_num))

/-- The facts at `pc` with extra values `ex` (on the registers `ks`) give the facts at `pc'`
when every register live at `pc'` is live at `pc` and has no extra value. -/
theorem facts_sub {pc pc' : Nat} {d : D} {ex : List (Nat × Value)} {ks : List Nat}
    {R : Nat → Option Value} (hks : ex.map Prod.fst = ks)
    (hl : ∀ r ∈ Ref.Live.live pc', r ∈ Ref.Live.live pc ∧ r ∉ ks)
    (h : Holds R (factsX L g pc d ex)) : Holds R (factsAt L g pc' d) := by
  subst hks
  refine holds_of_pointwise fun r hr => ?_
  obtain ⟨h1, h2⟩ := hl r hr
  have := holds_mem h (List.mem_map.mpr ⟨r, h1, rfl⟩)
  simpa [valueX, lookup_none h2] using this

/-- A segment from the facts at `pc'` started from the facts at `pc` with extra values. -/
theorem Seg.sub {n s b pc pc' : Nat} {d : D} {ex : List (Nat × Value)} {ks : List Nat}
    {G : List (Nat × Value)} (hl : ∀ r ∈ Ref.Live.live pc', r ∈ Ref.Live.live pc ∧ r ∉ ks)
    (hs : Seg kernel asms L g n s (factsAt L g pc' d) b G) (hks : ex.map Prod.fst = ks := by rfl) :
    Seg kernel asms L g n s (factsX L g pc d ex) b G :=
  Seg.weaken_start hs fun _ h => facts_sub hks hl h

/-- A segment from the facts at `pc'` started from the facts at `pc`. -/
theorem Seg.subAt {n s b pc pc' : Nat} {d : D} {G : List (Nat × Value)}
    (hl : ∀ r ∈ Ref.Live.live pc', r ∈ Ref.Live.live pc)
    (hs : Seg kernel asms L g n s (factsAt L g pc' d) b G) :
    Seg kernel asms L g n s (factsAt L g pc d) b G :=
  Seg.weaken_start hs fun _ h => holds_of_pointwise fun r hr =>
    holds_mem h (List.mem_map.mpr ⟨r, hl r hr, rfl⟩)

/-- An item has at least one tile. -/
theorem trips_pos (hpre : Pre P L mem0) : 1 ≤ trips L := by
  have := hpre.skDiv128
  have := hpre.skPos
  simp only [trips, Work.n, Work.sk, skOf_eq hpre]
  omega

/-! The tile indices of the sites around a row sum. -/

theorem tileIdx_statsW1 (i t : Nat) (s : Nat → Value) (m l : Value) :
    tileIdx L ⟨.statsW 1, i, t, s, m, l⟩ = trips L * i := by
  simp [tileIdx, Site.tile0]

theorem tileIdx_statsW2 (i t : Nat) (s : Nat → Value) (m l : Value) :
    tileIdx L ⟨.statsW 2, i, t, s, m, l⟩ = trips L * i + (t + 1) := by
  simp [tileIdx, Site.tile0]

theorem tileIdx_sW (i t : Nat) (s : Nat → Value) (m l : Value) :
    tileIdx L ⟨.sW true, i, t, s, m, l⟩ = trips L * i + (t + 1) := by
  simp [tileIdx, Site.tile0]

theorem tileIdx_lSt (i t : Nat) (s : Nat → Value) (m l : Value) :
    tileIdx L ⟨.lSt, i, t, s, m, l⟩ = trips L * i + (t + 1) := by
  simp [tileIdx, Site.tile0]

/-- Entering a loop trip: the scale, the stage's selection, to the score poll. -/
theorem loop_entry (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i tt : Nat) (s : Nat → Value)
    (m l : Value) :
    Seg kernel asms L g (1 + (1 + 14)) 2709 (factsAt L g 2709 ⟨.sW true, i, tt, s, m, l⟩) 2725
      (factsAt L g 2725 ⟨.sW true, i, tt, s, m, l⟩) := by
  have h1 : Seg kernel asms L g 1 2709 (factsAt L g 2709 ⟨.sW true, i, tt, s, m, l⟩) 2710
      (factsAt L g 2710 ⟨.sW true, i, tt, s, m, l⟩) :=
    fun _ h => ld_scale hpre Flow.code_2709 h
      (by simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some])
      (by table_decide) (by decide +kernel) (by seg_free_pc)
  refine Seg.comp h1 (Seg.cases (decide (3 < warpOf L g) = true) (fun hb => ?_) (fun hb => ?_))
  · have h2 : Seg kernel asms L g 1 2710 (factsAt L g 2710 ⟨.sW true, i, tt, s, m, l⟩) 2711
        (factsX L g 2711 ⟨.sW true, i, tt, s, m, l⟩ [(280, .pred true)]) := by
      intro t h
      simp only [decide_eq_true_eq] at hb
      sm_seg h hpre
    have h3 : Seg kernel asms L g 14 2711
        (factsX L g 2711 ⟨.sW true, i, tt, s, m, l⟩ [(280, .pred true)]) 2725
        (factsAt L g 2725 ⟨.sW true, i, tt, s, m, l⟩) := by
      intro t h
      simp only [decide_eq_true_eq] at hb
      sm_segs h hpre [tidOf, hpre.block]
    exact Seg.comp h2 h3
  · have h2 : Seg kernel asms L g 1 2710 (factsAt L g 2710 ⟨.sW true, i, tt, s, m, l⟩) 2711
        (factsX L g 2711 ⟨.sW true, i, tt, s, m, l⟩ [(280, .pred false)]) := by
      intro t h
      simp only [decide_eq_true_eq] at hb
      sm_seg h hpre
    have h3 : Seg kernel asms L g 14 2711
        (factsX L g 2711 ⟨.sW true, i, tt, s, m, l⟩ [(280, .pred false)]) 2725
        (factsAt L g 2725 ⟨.sW true, i, tt, s, m, l⟩) := by
      intro t h
      simp only [decide_eq_true_eq] at hb
      sm_segs h hpre [tidOf, hpre.block]
    exact Seg.comp h2 h3

/-- Leaving the loop: the statistics word's address, to the store of `l`. -/
theorem lSt_entry (hpre : Pre P L mem0) (hw : warpOf L g < 8) (i tt : Nat) (s : Nat → Value)
    (m l : Value) :
    Seg kernel asms L g (1 + 6) 3729 (factsAt L g 3729 ⟨.lSt, i, tt, s, m, l⟩) 3736
      (factsAt L g 3736 ⟨.lSt, i, tt, s, m, l⟩) := by
  refine Seg.cases (decide (3 < warpOf L g) = true) (fun hb => ?_) (fun hb => ?_)
  · have h2 : Seg kernel asms L g 1 3729 (factsAt L g 3729 ⟨.lSt, i, tt, s, m, l⟩) 3730
        (factsX L g 3730 ⟨.lSt, i, tt, s, m, l⟩ [(287, .pred true)]) := by
      intro t h
      simp only [decide_eq_true_eq] at hb
      sm_seg h hpre
    have h3 : Seg kernel asms L g 6 3730
        (factsX L g 3730 ⟨.lSt, i, tt, s, m, l⟩ [(287, .pred true)]) 3736
        (factsAt L g 3736 ⟨.lSt, i, tt, s, m, l⟩) := by
      intro t h
      simp only [decide_eq_true_eq] at hb
      have hb' : 3 < g % 512 / 32 := by
        simpa only [warpOf, hpre.block] using hb
      have hw' : g % 512 / 32 < 8 := by simpa only [warpOf, hpre.block] using hw
      sm_segs h hpre [tidOf, warpOf, hpre.block, row_word, Nat.zero_or]
    exact Seg.comp h2 h3
  · have h2 : Seg kernel asms L g 1 3729 (factsAt L g 3729 ⟨.lSt, i, tt, s, m, l⟩) 3730
        (factsX L g 3730 ⟨.lSt, i, tt, s, m, l⟩ [(287, .pred false)]) := by
      intro t h
      simp only [decide_eq_true_eq] at hb
      sm_seg h hpre
    have h3 : Seg kernel asms L g 6 3730
        (factsX L g 3730 ⟨.lSt, i, tt, s, m, l⟩ [(287, .pred false)]) 3736
        (factsAt L g 3736 ⟨.lSt, i, tt, s, m, l⟩) := by
      intro t h
      simp only [decide_eq_true_eq] at hb
      have hb' : ¬ 3 < g % 512 / 32 := by
        simpa only [warpOf, hpre.block] using hb
      have hw' : g % 512 / 32 < 8 := by simpa only [warpOf, hpre.block] using hw
      sm_segs h hpre [tidOf, warpOf, hpre.block, row_word, Nat.zero_or]
    exact Seg.comp h2 h3

end

/-- From the successful poll to the row sum. -/
theorem sum0_a {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (i tt : Nat) (s : Nat → Value) (m l : Value) :
    Seg kernel asms L g 1 2575 ((5568, .pred true) :: factsAt L g 2574 ⟨.statsW 1, i, tt, s, m, l⟩)
      2577 (factsAt L g 2577 ⟨.statsW 1, i, tt, s, m, l⟩) := by
  intro t h
  sm_seg h hpre

theorem sum0_b {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 129 2577 (factsAt L g 2577 d) 2706
      (factsAt L g 2706 { d with l := lsum0V L d }) (SumOk0 L g d) :=
  (SegD.outs (pc := 2577) (liveT := Ref.Live.live 2706) (items := sum0Items) (by decide +kernel)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (orules_asms _ _ (by decide +kernel))
    (by decide +kernel)).weaken_end fun _ h => holds_live_congr (by kernel_rfl) h

section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- The end of the row sum, to the branch on `n ≤ 1` (`s'` the branch's successor). -/
theorem sum0_d (hpre : Pre P L mem0) (i : Nat) (s : Nat → Value) (m l : Value) (s' : Site)
    (hs' : s' = .lSt ∨ s' = .sW true) :
    Seg kernel asms L g 1 2706
      (factsAt L g 2706 ⟨.statsW 1, i, 0, s, m, lsum0V L ⟨.statsW 1, i, 0, s, m, l⟩⟩) 2707
      (factsAt L g 2707 ⟨s', i, 0, s, m, lsum0V L ⟨.statsW 1, i, 0, s, m, l⟩⟩) := by
  intro t h
  rcases hs' with rfl | rfl <;>
    sm_segs h hpre [xor_par, tileIdx_statsW1, tileIdx_sW, tileIdx_lSt]

/-- To the first loop trip's counter. -/
theorem sum0_e (hpre : Pre P L mem0) (i : Nat) (s : Nat → Value) (m l : Value) :
    Seg kernel asms L g 1 2708 (factsAt L g 2707 ⟨.sW true, i, 0, s, m, l⟩) 2709
      (factsAt L g 2709 ⟨.sW true, i, 0, s, m, l⟩) := by
  intro t h
  sm_seg h hpre

/-- **The second statistics poll of an item.** -/
theorem step_statsW1 (hpre : Pre P L mem0) {d : D} {t u : TState} {e : Event} {ins : Instr}
    (hs : d.site = .statsW 1) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  have hit := hi.item rfl
  obtain rfl : tt = 0 := hi.tile0 rfl
  rw [facts_eq rfl] at h
  rw [← h.1] at hf
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_mbarWait_32)
  obtain ⟨m', parity, ok, sc, rfl, rfl⟩ := fires_wait hf
  have h1 := At.set (r := 5568) (v := .pred ok) h
    (facts_ne (pc := Ref.Sites.mbarWait_32) (by table_decide))
  cases ok with
  | false =>
    refine step_of_run (d' := ⟨.statsW 1, i, 0, s, m, l⟩) (by simp [next]) hi rfl rfl ⟨2, ?_⟩
    sm_seg h1 hpre
  | true =>
    let d0 : D := ⟨.statsW 1, i, 0, s, m, l⟩
    have hA : SegD kernel asms L g (1 + 129) 2575 ((5568, .pred true) :: factsAt L g 2574 d0)
        2706 (factsAt L g 2706 ⟨.statsW 1, i, 0, s, m, lsum0V L d0⟩) (SumOk0 L g d0) :=
      SegD.seg_comp (sum0_a (g := g) hpre i 0 s m l) (sum0_b d0)
    have hn1 := trips_pos hpre
    by_cases hT : trips L ≤ 1
    · let d' : D := ⟨.lSt, i, 0, s, m, lsum0V L d0⟩
      have hB := Seg.bra (K := kernel) (A := asms) (L := L) (g := g)
        (pick := decide (trips L ≤ 1)) (F := factsAt L g 2707 d') Flow.code_2707
        (List.mem_map.mpr ⟨278, by table_decide, by
          simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some]⟩)
        (fun _ _ => asms_localRule_none)
      rw [ite_eq_left_of_eq_true _ _ (by simp [hT])] at hB
      exact step_of_segD (d' := d') (C := SumOk0 L g d0)
        (fun hC => by
          have h' : StatsOk L g 1 d0 := statsOk_1.mpr hC
          simp [d', d0, next, afterStats, hT, h'])
        (fun hC => by
          have h' : ¬ StatsOk L g 1 d0 := mt statsOk_1.mp hC
          simp [d0, next, h'])
        ⟨hw8, fun _ => hit, fun h => by simp [d'] at h, fun h => by simp [d'] at h,
          fun h => by simp [d', Site.tile0] at h, fun h => by simp [d', Site.inTrip] at h,
          fun _ => by simp only [d']; omega, lsum0V_bytes L d0⟩ rfl rfl
        (SegD.comp_seg hA (Seg.comp (sum0_d hpre i s m l .lSt (.inl rfl))
          (Seg.comp hB (Seg.subAt (by table_decide) (lSt_entry hpre hw8 i 0 s m _))))) h1
    · let d' : D := ⟨.sW true, i, 0, s, m, lsum0V L d0⟩
      have hB := Seg.bra (K := kernel) (A := asms) (L := L) (g := g)
        (pick := decide (trips L ≤ 1)) (F := factsAt L g 2707 d') Flow.code_2707
        (List.mem_map.mpr ⟨278, by table_decide, by
          simp only [valueOf, ctrlValues, PTX.Flow.lookupLit, Option.getD_some]⟩)
        (fun _ _ => asms_localRule_none)
      rw [ite_eq_right_of_eq_false _ _ (by simp [hT])] at hB
      exact step_of_segD (d' := d') (C := SumOk0 L g d0)
        (fun hC => by
          have h' : StatsOk L g 1 d0 := statsOk_1.mpr hC
          simp [d', d0, next, afterStats, hT, h'])
        (fun hC => by
          have h' : ¬ StatsOk L g 1 d0 := mt statsOk_1.mp hC
          simp [d0, next, h'])
        ⟨hw8, fun _ => hit, fun h => by simp [d'] at h, fun h => by simp [d'] at h,
          fun h => by simp [d', Site.tile0] at h, fun _ => by simp only [d']; omega,
          fun h => by simp [d'] at h, lsum0V_bytes L d0⟩ rfl rfl
        (SegD.comp_seg hA (Seg.comp (sum0_d hpre i s m l (.sW true) (.inr rfl))
          (Seg.comp hB (Seg.comp (sum0_e hpre i s m _) (loop_entry hpre hw8 i 0 s m _))))) h1

end

theorem sum1_b {L : Launch} {g : Nat} (d : D) :
    SegD kernel asms L g 133 3590 (factsAt L g 3590 d) 3723
      (factsAt L g 3723 { d with l := lsum1V L d }) (oCond (valueOf L g d) sum1Items) :=
  (SegD.outs (pc := 3590) (liveT := Ref.Live.live 3723) (items := sum1Items) (by decide +kernel)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (orules_asms _ _ (by decide +kernel))
    (by decide +kernel)).weaken_end fun _ h => holds_live_congr (by kernel_rfl) h

section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- From the successful poll to the row sum. -/
theorem sum1_a (hpre : Pre P L mem0) (i tt : Nat) (s : Nat → Value) (m l : Value) :
    Seg kernel asms L g 1 3588 ((5666, .pred true) :: factsAt L g 3587 ⟨.statsW 2, i, tt, s, m, l⟩)
      3590 (factsAt L g 3590 ⟨.statsW 2, i, tt, s, m, l⟩) := by
  intro t h
  sm_segs h hpre

/-- After the row sum: the parities, the trip counter and the loop test (`s'` the branch's
successor); the reference maximum is still the old one, the new one in `%r177`. -/
theorem sum1_c (hpre : Pre P L mem0) (i tt : Nat) (s : Nat → Value) (m l m2 l2 : Value)
    (htr : tt + 1 < trips L) (s' : Site) (hs' : s' = .lSt ∨ s' = .sW true) :
    Seg kernel asms L g 4 3723 (factsAt L g 3723 ⟨.statsW 2, i, tt, s, m, l2⟩) 3727
      (factsX L g 3727 ⟨s', i, tt + 1, s, m2, l2⟩ [(286, .pred (decide (tt + 2 < trips L))),
          (3932, m), (512, mNV L ⟨.statsW 2, i, tt, s, m, l⟩)]) := by
  intro t h
  have hn := trips_lt hpre
  rcases hs' with rfl | rfl <;>
    sm_segs h hpre [xor_par, tileIdx_statsW2, tileIdx_sW, tileIdx_lSt]

end

theorem sum1_d {L : Launch} {g : Nat} (d : D) (s' : Site) (i t : Nat) (w : Nat → Value)
    (l x : Value) :
    SegD kernel asms L g 1 3727
      (factsX L g 3727 ⟨s', i, t, w, mNV L d, l⟩ [(286, x), (3932, d.m), (512, mNV L d)]) 3728
      (factsX L g 3728 ⟨s', i, t, w, mNV L d, l⟩ [(286, x)]) ((mNV L d).bytes = 4) :=
  ((SegD.outs (pc := 3727) (liveT := Ref.Live.live 3728) (items := movM) (by decide +kernel)
    (by decide +kernel) (by kernel_rfl) (by decide +kernel) (orules_asms _ _ (by decide +kernel))
    (by decide +kernel)).weaken_end fun _ h => holds_live_congr (by kernel_rfl) h).iff
    ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **The statistics poll that ends a loop trip.** -/
theorem step_statsW2 (hpre : Pre P L mem0) {d : D} {t u : TState} {e : Event} {ins : Instr}
    (hs : d.site = .statsW 2) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  have hit := hi.item rfl
  have htr : tt + 1 < trips L := hi.trip rfl
  rw [facts_eq rfl] at h
  rw [← h.1] at hf
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_mbarWait_34)
  obtain ⟨m', parity, ok, sc, rfl, rfl⟩ := fires_wait hf
  have h1 := At.set (r := 5666) (v := .pred ok) h
    (facts_ne (pc := Ref.Sites.mbarWait_34) (by table_decide))
  cases ok with
  | false =>
    refine step_of_run (d' := ⟨.statsW 2, i, tt, s, m, l⟩) (by simp [next]) hi rfl rfl ⟨2, ?_⟩
    sm_seg h1 hpre
  | true =>
    let d0 : D := ⟨.statsW 2, i, tt, s, m, l⟩
    have hA : SegD kernel asms L g (1 + 133) 3588 ((5666, .pred true) :: factsAt L g 3587 d0)
        3723 (factsAt L g 3723 ⟨.statsW 2, i, tt, s, m, lsum1V L d0⟩)
        (oCond (valueOf L g d0) sum1Items) :=
      SegD.seg_comp (sum1_a (g := g) hpre i tt s m l) (sum1_b d0)
    by_cases hT : tt + 2 < trips L
    · let d' : D := ⟨.sW true, i, tt + 1, s, mNV L d0, lsum1V L d0⟩
      have hB := Seg.bra (K := kernel) (A := asms) (L := L) (g := g)
        (pick := decide (tt + 2 < trips L))
        (F := factsX L g 3728 d' [(286, .pred (decide (tt + 2 < trips L)))]) Flow.code_3728
        (List.mem_map.mpr ⟨286, by table_decide, by simp [valueX]⟩)
        (fun _ _ => asms_localRule_none)
      rw [ite_eq_left_of_eq_true _ _ (by simp [hT])] at hB
      have hM := sum1_d (L := L) (g := g) d0 (.sW true) i (tt + 1) s (lsum1V L d0)
        (.pred (decide (tt + 2 < trips L)))
      exact step_of_segD (d' := d') (C := SumOk1 L g d0)
        (fun hC => by
          have h' : StatsOk L g 2 d0 := statsOk_2.mpr hC
          simp [d', d0, next, afterStats, hT, h'])
        (fun hC => by
          have h' : ¬ StatsOk L g 2 d0 := mt statsOk_2.mp hC
          simp [d0, next, h'])
        ⟨hw8, fun _ => hit, fun h => by simp [d'] at h, fun h => by simp [d'] at h,
          fun h => by simp [d', Site.tile0] at h, fun _ => by simp only [d']; omega,
          fun h => by simp [d'] at h, lsum1V_bytes L d0⟩ rfl rfl
        ((SegD.comp hA (SegD.seg_comp
          (sum1_c hpre i tt s m l (mNV L d0) (lsum1V L d0) htr _ (.inr rfl))
          (SegD.comp_seg hM (Seg.comp hB (Seg.sub (ks := [286]) (by decide +kernel)
          (loop_entry hpre hw8 i (tt + 1) s _ _)))))).iff Iff.rfl) h1
    · let d' : D := ⟨.lSt, i, tt + 1, s, mNV L d0, lsum1V L d0⟩
      have hB := Seg.bra (K := kernel) (A := asms) (L := L) (g := g)
        (pick := decide (tt + 2 < trips L))
        (F := factsX L g 3728 d' [(286, .pred (decide (tt + 2 < trips L)))]) Flow.code_3728
        (List.mem_map.mpr ⟨286, by table_decide, by simp [valueX]⟩)
        (fun _ _ => asms_localRule_none)
      rw [ite_eq_right_of_eq_false _ _ (by simp [hT])] at hB
      have hM := sum1_d (L := L) (g := g) d0 (.lSt) i (tt + 1) s (lsum1V L d0)
        (.pred (decide (tt + 2 < trips L)))
      exact step_of_segD (d' := d') (C := SumOk1 L g d0)
        (fun hC => by
          have h' : StatsOk L g 2 d0 := statsOk_2.mpr hC
          simp [d', d0, next, afterStats, hT, h'])
        (fun hC => by
          have h' : ¬ StatsOk L g 2 d0 := mt statsOk_2.mp hC
          simp [d0, next, h'])
        ⟨hw8, fun _ => hit, fun h => by simp [d'] at h, fun h => by simp [d'] at h,
          fun h => by simp [d', Site.tile0] at h, fun h => by simp [d', Site.inTrip] at h,
          fun _ => by simp only [d']; omega, lsum1V_bytes L d0⟩ rfl rfl
        ((SegD.comp hA (SegD.seg_comp
          (sum1_c hpre i tt s m l (mNV L d0) (lsum1V L d0) htr _ (.inl rfl))
          (SegD.comp_seg hM (Seg.comp hB (Seg.sub (ks := [286]) (by decide +kernel)
          (lSt_entry hpre hw8 i (tt + 1) s _ _)))))).iff Iff.rfl) h1

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
