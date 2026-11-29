-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Code0
import Kernels.FlashAttn4Fwd.Proof.Cert.Code1
import Kernels.FlashAttn4Fwd.Proof.Cert.Code3
import Kernels.FlashAttn4Fwd.Proof.Cert.Code4
import Kernels.FlashAttn4Fwd.Proof.Cert.Code8
import Kernels.FlashAttn4Fwd.Proof.Cert.Code9
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live
import Kernels.FlashAttn4Fwd.Proof.Cert.Code2
import Kernels.FlashAttn4Fwd.Proof.Cert.Code5
import Kernels.FlashAttn4Fwd.Proof.Cert.Code6
import Kernels.FlashAttn4Fwd.Proof.Cert.Code7
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxBase
public import Lemmas.Flow.BarReg

public section

/-! # Softmax control, barrier-wait, item-transition, and elect steps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow Work

noncomputable section

set_option maxRecDepth 100000

section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState} {e : Event}

/-- `setmaxnreg.inc 176`, then the start barrier. -/
theorem step_setMaxReg {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .setMaxReg)
    (hi : Inv L g d) (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_setMaxReg_4)
  obtain rfl := fires_next (show AdvancesOp (.setMaxReg _ _) from trivial) hf
  have hst := hi.start (.inl rfl)
  refine step_of_run (d' := ⟨.bar0, i, tt, s, m, l⟩) (by simp [next])
    ⟨hi.warp, fun h => by simp [Site.inItem] at h, fun h => by simp at h,
      fun _ => hst, fun h => by simp [Site.tile0] at h, fun h => by simp [Site.inTrip] at h,
      fun h => by simp at h, hi.lBytes⟩ rfl rfl ⟨0, ?_⟩
  sm_seg (At.next h) hpre

/-- The stores of `α` (then the loop trip's named barrier) and of `l` (then the item's last
named barrier). -/
theorem step_word {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .alphaSt ∨ d.site = .lSt)
    (hi : Inv L g d) (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  rcases hs with rfl | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_store_0)
    obtain ⟨a, bs, rfl, rfl⟩ := fires_st rfl hf
    refine step_of_run (d' := ⟨.gen 1, i, tt, s, m, l⟩) (by simp [next])
      (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
      ⟨0, ?_⟩
    rw [afterStore_one h.2.1]
    sm_seg (At.next h) hpre
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_store_1)
    obtain ⟨a, bs, rfl, rfl⟩ := fires_st rfl hf
    have hit := hi.item rfl
    have hla := hi.last (.inl rfl)
    refine step_of_run (d' := ⟨.gen 2, i, tt, s, m, l⟩) (by simp [next])
      ⟨hi.warp, fun _ => hit, fun h => by simp at h, fun h => by simp at h,
        fun h => by simp [Site.tile0] at h, fun h => by simp [Site.inTrip] at h,
        fun _ => hla, hi.lBytes⟩ rfl rfl ⟨0, ?_⟩
    rw [afterStore_one h.2.1]
    sm_seg (At.next h) hpre

/-- The end barrier, then the role test and the exit. -/
theorem step_barEnd {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .barEnd) (hi : Inv L g d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_barArrive_3)
  obtain ⟨rfl, rfl⟩ := fires_barArrive_imm (by decide) (by decide) (by decide) (by decide)
    (by rw [hpre.block]; decide) hf
  have ht := hi.tail (.inr (.inl rfl))
  refine step_of_run (d' := ⟨.exit, i, tt, s, m, l⟩) (by simp [next])
    ⟨hw8, fun h => by simp [Site.inItem] at h, fun _ => ht, fun h => by simp at h,
      fun h => by simp [Site.tile0] at h, fun h => by simp [Site.inTrip] at h,
      fun h => by simp at h, hi.lBytes⟩ rfl rfl ?_
  obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 2 (PTX.next t) = some t1 ∧
      At t1 3752 (factsX L g 3752 ⟨.exit, i, tt, s, m, l⟩ [(290, .pred true)]) := by
    sm_seg (At.next h) hpre
  obtain ⟨t2, hr2, ht2⟩ := run_bra (K := kernel) (A := asms) (L := L) (g := g)
    (show kernel.code[3752]? = _ from Flow.code_3752) true ht1
    (holds_mem ht1.2.2.2.2 (List.mem_map.mpr ⟨290, by table_decide, by simp [valueX]⟩))
    asms_localRule_none
  have hl : Ref.Live.live Site.exit.pc = [] := rfl
  exact ⟨_, t2, run_comp hr1 hr2, ⟨by rw [ht2.1]; rfl, ht2.2.1, ht2.2.2.1, ht2.2.2.2.1,
    by simp [factsAt, hl, Flow.factsFrom]⟩⟩

/-- The loop test and the item register after an item (checkpoint facts). -/
def exItem (L : Launch) (g i : Nat) : List (Nat × Value) :=
  [(288, .pred (PTX.compare .lt .s 32 (rd (workW L g (i + 1))) (rd (totW L)))),
   (3930, .bits 32 (workW L g (i + 1)))]

/-- The checkpoint after an item in terms of the next state: the parities of the polls are
those of the next item's (or the tail's) first statistics poll. -/
theorem item_congr {L : Launch} {g i tt : Nat} {s : Nat → Value} {m l : Value} {site : Site}
    (hsite : site = .statsW 0 ∨ site = .statsW 3) (hla : tt + 1 = trips L) (r : Nat)
    (hr : r ∈ Ref.Live.live 3740) :
    valueX L g ⟨.gen 2, i, tt, s, m, l⟩ (exItem L g i) r =
      valueX L g ⟨site, i + 1, 0, s, m, l⟩ [(288, .pred (PTX.compare .lt .s 32
        (rd (workW L g (i + 1))) (rd (totW L))))] r := by
  rw [show Ref.Live.live 3740 = Ref.Live.live_3740 from rfl] at hr
  simp only [Ref.Live.live_3740, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hsite with rfl | rfl <;>
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [valueX, exItem, valueOf, ctrlValues, floatValues, PTX.Flow.lookupLit,
    Option.getD_some, Option.getD_none, List.lookup_cons, List.lookup_nil, Nat.reduceBEq] <;>
  simp [statsIdx, tileIdx, Site.tile0, ← hla, Nat.mul_add, Nat.add_mul] <;> congr 1 <;> omega

/-- The last named barrier of an item, then the next item's first statistics poll or the
tail's. -/
theorem step_gen2 {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .gen 2) (hi : Inv L g d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  have hit := hi.item rfl
  have hla := hi.last (.inr rfl)
  simp only at hit hla
  have hk : kOf L g < 4 := Nat.mod_lt _ (by decide)
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_barArrive_2)
  have hr : t.regs 1017 = some (b32 (kOf L g + 3 + 4 * stOf L g)) :=
    (reg_of h (by table_decide)).trans rfl
  obtain ⟨-, rfl⟩ := fires_barArrive_reg hr (by simp only [stOf, kOf] at hk ⊢; omega)
    (by decide) (by decide) (by decide) (by rw [hpre.block]; decide) hf
  by_cases hT : i + 1 < items L g
  · let d' : D := ⟨.statsW 0, i + 1, 0, s, m, l⟩
    refine step_of_run (d' := d') (by simp [next, nextItem, hT, d'])
      ⟨hw8, fun _ => hT, fun h => by simp [d'] at h, fun h => by simp [d'] at h,
        fun _ => rfl, fun h => by simp [d', Site.inTrip] at h, fun h => by simp [d'] at h,
        hi.lBytes⟩ rfl rfl ?_
    obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 2 (PTX.next t) = some t1 ∧
        At t1 3740 (factsX L g 3740 ⟨.gen 2, i, tt, s, m, l⟩ (exItem L g i)) := by
      sm_seg (At.next h) hpre
    obtain ⟨t2, hr2, ht2⟩ := run_bra (K := kernel) (A := asms) (L := L) (g := g)
      (show kernel.code[3740]? = _ from Flow.code_3740)
      (PTX.compare .lt .s 32 (rd (workW L g (i + 1))) (rd (totW L))) ht1
      (holds_mem ht1.2.2.2.2 (List.mem_map.mpr ⟨288, by table_decide, by simp [valueX, exItem]⟩))
      asms_localRule_none
    replace ht2 := at_congr ht2 (item_congr (site := d'.site) (by simp [d']) hla)
    rw [loop_branch hpre hit] at ht2
    simp only [hT, decide_true, ↓reduceIte] at ht2
    by_cases hw : 3 < warpOf L g
    · obtain ⟨t3, hr3, ht3⟩ : ∃ t3, run kernel asms L g 1 t2 = some t3 ∧
          At t3 1245 (factsX L g 1245 d' [(146, .pred true)]) := by
        sm_seg ht2 hpre
      obtain ⟨t4, hr4, ht4⟩ : ∃ t4, run kernel asms L g 14 t3 = some t4 ∧
          At t4 (Site.statsW 0).pc (factsAt L g (Site.statsW 0).pc d') := by
        sm_seg ht3 hpre
      exact ⟨_, t4, run_comp (run_comp (run_comp hr1 hr2) hr3) hr4, ht4⟩
    · obtain ⟨t3, hr3, ht3⟩ : ∃ t3, run kernel asms L g 1 t2 = some t3 ∧
          At t3 1245 (factsX L g 1245 d' [(146, .pred false)]) := by
        sm_seg ht2 hpre
      obtain ⟨t4, hr4, ht4⟩ : ∃ t4, run kernel asms L g 14 t3 = some t4 ∧
          At t4 (Site.statsW 0).pc (factsAt L g (Site.statsW 0).pc d') := by
        sm_seg ht3 hpre
      exact ⟨_, t4, run_comp (run_comp (run_comp hr1 hr2) hr3) hr4, ht4⟩
  · let d' : D := ⟨.statsW 3, i + 1, 0, s, m, l⟩
    refine step_of_run (d' := d') (by simp [next, nextItem, hT, d'])
      ⟨hw8, fun h => by simp [d', Site.inItem] at h, fun _ => ⟨by simp [d']; omega, rfl⟩,
        fun h => by simp [d'] at h, fun h => by simp [d', Site.tile0] at h,
        fun h => by simp [d', Site.inTrip] at h, fun h => by simp [d'] at h,
        hi.lBytes⟩ rfl rfl ?_
    obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 2 (PTX.next t) = some t1 ∧
        At t1 3740 (factsX L g 3740 ⟨.gen 2, i, tt, s, m, l⟩ (exItem L g i)) := by
      sm_seg (At.next h) hpre
    obtain ⟨t2, hr2, ht2⟩ := run_bra (K := kernel) (A := asms) (L := L) (g := g)
      (show kernel.code[3740]? = _ from Flow.code_3740)
      (PTX.compare .lt .s 32 (rd (workW L g (i + 1))) (rd (totW L))) ht1
      (holds_mem ht1.2.2.2.2 (List.mem_map.mpr ⟨288, by table_decide, by simp [valueX, exItem]⟩))
      asms_localRule_none
    replace ht2 := at_congr ht2 (item_congr (site := d'.site) (by simp [d']) hla)
    rw [loop_branch hpre hit] at ht2
    simp only [hT, decide_false, Bool.false_eq_true, ↓reduceIte] at ht2
    by_cases hw : 3 < warpOf L g
    · obtain ⟨t3, hr3, ht3⟩ : ∃ t3, run kernel asms L g 1 t2 = some t3 ∧
          At t3 3742 (factsX L g 3742 d' [(289, .pred true)]) := by
        sm_seg ht2 hpre
      obtain ⟨t4, hr4, ht4⟩ : ∃ t4, run kernel asms L g 4 t3 = some t4 ∧
          At t4 (Site.statsW 3).pc (factsAt L g (Site.statsW 3).pc d') := by
        sm_seg ht3 hpre
      exact ⟨_, t4, run_comp (run_comp (run_comp hr1 hr2) hr3) hr4, ht4⟩
    · obtain ⟨t3, hr3, ht3⟩ : ∃ t3, run kernel asms L g 1 t2 = some t3 ∧
          At t3 3742 (factsX L g 3742 d' [(289, .pred false)]) := by
        sm_seg ht2 hpre
      obtain ⟨t4, hr4, ht4⟩ : ∃ t4, run kernel asms L g 4 t3 = some t4 ∧
          At t4 (Site.statsW 3).pc (factsAt L g (Site.statsW 3).pc d') := by
        sm_seg ht3 hpre
      exact ⟨_, t4, run_comp (run_comp (run_comp hr1 hr2) hr3) hr4, ht4⟩

end

section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState} {e : Event}

/-- A failed score poll returns to the poll; a successful one reaches the tile's first load. -/
theorem step_sW {ins : Instr} (hpre : Pre P L mem0) (lp : Bool) (hs : d.site = .sW lp)
    (hi : Inv L g d) (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  rw [facts_eq rfl] at h
  rw [← h.1] at hf
  cases lp
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_mbarWait_31)
    obtain ⟨m', parity, ok, sc, rfl, rfl⟩ := fires_wait hf
    have h1 := At.set (r := 5471) (v := .pred ok) h
      (facts_ne (pc := Ref.Sites.mbarWait_31) (by table_decide))
    cases ok with
    | false =>
      refine step_of_run (d' := ⟨.sW false, i, tt, s, m, l⟩) (by simp [next]) hi rfl rfl ⟨2, ?_⟩
      sm_seg h1 hpre
    | true =>
      refine step_of_run (d' := ⟨.ld false 0, i, tt, s, m, l⟩) (by simp [next])
        (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
        ⟨1, ?_⟩
      sm_seg h1 hpre
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_mbarWait_33)
    obtain ⟨m', parity, ok, sc, rfl, rfl⟩ := fires_wait hf
    have h1 := At.set (r := 5569) (v := .pred ok) h
      (facts_ne (pc := Ref.Sites.mbarWait_33) (by table_decide))
    cases ok with
    | false =>
      refine step_of_run (d' := ⟨.sW true, i, tt, s, m, l⟩) (by simp [next]) hi rfl rfl ⟨2, ?_⟩
      sm_seg h1 hpre
    | true =>
      refine step_of_run (d' := ⟨.ld true 0, i, tt, s, m, l⟩) (by simp [next])
        (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
        ⟨1, ?_⟩
      sm_seg h1 hpre

/-- The first statistics poll of an item: again, or the score poll. -/
theorem step_statsW0 {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .statsW 0) (hi : Inv L g d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  rw [facts_eq rfl] at h
  rw [← h.1] at hf
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_mbarWait_30)
  obtain ⟨m', parity, ok, sc, rfl, rfl⟩ := fires_wait hf
  have h1 := At.set (r := 5470) (v := .pred ok) h
      (facts_ne (pc := Ref.Sites.mbarWait_30) (by table_decide))
  cases ok with
  | false =>
    refine step_of_run (d' := ⟨.statsW 0, i, tt, s, m, l⟩) (by simp [next]) hi rfl rfl ⟨2, ?_⟩
    sm_seg h1 hpre
  | true =>
    refine step_of_run (d' := ⟨.sW false, i, tt, s, m, l⟩) (by simp [next, afterStats, statsOk_0])
      (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
      ⟨2, ?_⟩
    sm_seg h1 hpre

/-- The tail's statistics poll: again, or the end barrier. -/
theorem step_statsW3 {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .statsW 3) (hi : Inv L g d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  rw [facts_eq rfl] at h
  rw [← h.1] at hf
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_mbarWait_35)
  obtain ⟨m', parity, ok, sc, rfl, rfl⟩ := fires_wait hf
  have h1 := At.set (r := 5667) (v := .pred ok) h
      (facts_ne (pc := Ref.Sites.mbarWait_35) (by table_decide))
  cases ok with
  | false =>
    refine step_of_run (d' := ⟨.statsW 3, i, tt, s, m, l⟩) (by simp [next]) hi rfl rfl ⟨2, ?_⟩
    sm_seg h1 hpre
  | true =>
    have ht := hi.tail (.inl rfl)
    refine step_of_run (d' := ⟨.barEnd, i, tt, s, m, l⟩) (by simp [next, afterStats, statsOk_3])
      ⟨hi.warp, fun h => by simp [Site.inItem] at h, fun _ => ht, fun h => by simp at h,
        fun h => by simp [Site.tile0] at h, fun h => by simp [Site.inTrip] at h,
        fun h => by simp at h, hi.lBytes⟩ rfl rfl ⟨1, ?_⟩
    sm_seg h1 hpre

end

/-- After an election that writes the dead register `dr` and the predicate `p`. -/
theorem at_elect {L : Launch} {g : Nat} {d : D} {t : TState} {pc dr p : Nat} {x : Value}
    {b : Bool} (h : At t pc (factsAt L g pc d)) (hd : dr ∉ Ref.Live.live pc)
    (hp : p ∉ Ref.Live.live pc) :
    At (PTX.next (setReg (setReg t dr x) p (.pred b))) (pc + 1)
      ((p, .pred b) :: factsAt L g pc d) := by
  refine At.set ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩ (facts_ne hp)
  exact holds_update h.2.2.2.2 (facts_ne hd)

theorem step_el {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (lp : Bool)
    (hs : d.site = .el lp) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hn := trips_lt hpre
  have hw8 := hi.warp
  cases lp
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_elect_52)
    obtain ⟨mk, inst, ld, rfl, rfl⟩ := fires_elect hf
    have h1 := at_elect (d := ⟨.el false, i, tt, s, m, l⟩) (dr := 1972) (p := 276)
      (x := .bits 32 (BitVec.ofNat 64 ld)) (b := laneOf L g == ld) h (by table_decide)
      (by table_decide)
    cases hb : (laneOf L g == ld)
    · rw [hb] at h1
      have hne : laneOf L g ≠ ld := by simpa using hb
      refine step_of_run (d' := ⟨.statsW 1, i, tt, s, m, l⟩) (by simp [next, hne])
        (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
        ?_
      by_cases hw : 3 < warpOf L g
      · obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 5 _ = some t1 ∧
            At t1 2570 (factsX L g 2570 ⟨.statsW 1, i, tt, s, m, l⟩ [(279, .pred true)]) := by
          sm_seg h1 hpre
        obtain ⟨t2, hr2, ht2⟩ : ∃ t2, run kernel asms L g 4 t1 = some t2 ∧
            At t2 (Site.statsW 1).pc
              (factsAt L g (Site.statsW 1).pc ⟨.statsW 1, i, tt, s, m, l⟩) := by
          sm_seg ht1 hpre
        exact ⟨_, t2, run_comp hr1 hr2, ht2⟩
      · obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 5 _ = some t1 ∧
            At t1 2570 (factsX L g 2570 ⟨.statsW 1, i, tt, s, m, l⟩ [(279, .pred false)]) := by
          sm_seg h1 hpre
        obtain ⟨t2, hr2, ht2⟩ : ∃ t2, run kernel asms L g 4 t1 = some t2 ∧
            At t2 (Site.statsW 1).pc
              (factsAt L g (Site.statsW 1).pc ⟨.statsW 1, i, tt, s, m, l⟩) := by
          sm_seg ht1 hpre
        exact ⟨_, t2, run_comp hr1 hr2, ht2⟩
    · rw [hb] at h1
      have heq : laneOf L g = ld := by simpa using hb
      refine step_of_run (d' := ⟨.p2Arr false, i, tt, s, m, l⟩) (by simp [next, heq])
        (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
        ⟨3, ?_⟩
      sm_seg h1 hpre
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_elect_53)
    obtain ⟨mk, inst, ld, rfl, rfl⟩ := fires_elect hf
    have h1 := at_elect (d := ⟨.el true, i, tt, s, m, l⟩) (dr := 2685) (p := 283)
      (x := .bits 32 (BitVec.ofNat 64 ld)) (b := laneOf L g == ld) h (by table_decide)
      (by table_decide)
    cases hb : (laneOf L g == ld)
    · rw [hb] at h1
      have hne : laneOf L g ≠ ld := by simpa using hb
      refine step_of_run (d' := ⟨.statsW 2, i, tt, s, m, l⟩) (by simp [next, hne])
        (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
        ?_
      by_cases hw : 3 < warpOf L g
      · obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 3 _ = some t1 ∧
            At t1 3583 (factsX L g 3583 ⟨.statsW 2, i, tt, s, m, l⟩ [(285, .pred true)]) := by
          sm_seg h1 hpre
        obtain ⟨t2, hr2, ht2⟩ : ∃ t2, run kernel asms L g 4 t1 = some t2 ∧
            At t2 (Site.statsW 2).pc
              (factsAt L g (Site.statsW 2).pc ⟨.statsW 2, i, tt, s, m, l⟩) := by
          sm_seg ht1 hpre
        exact ⟨_, t2, run_comp hr1 hr2, ht2⟩
      · obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 3 _ = some t1 ∧
            At t1 3583 (factsX L g 3583 ⟨.statsW 2, i, tt, s, m, l⟩ [(285, .pred false)]) := by
          sm_seg h1 hpre
        obtain ⟨t2, hr2, ht2⟩ : ∃ t2, run kernel asms L g 4 t1 = some t2 ∧
            At t2 (Site.statsW 2).pc
              (factsAt L g (Site.statsW 2).pc ⟨.statsW 2, i, tt, s, m, l⟩) := by
          sm_seg ht1 hpre
        exact ⟨_, t2, run_comp hr1 hr2, ht2⟩
    · rw [hb] at h1
      have heq : laneOf L g = ld := by simpa using hb
      refine step_of_run (d' := ⟨.p2Arr true, i, tt, s, m, l⟩) (by simp [next, heq])
        (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
        ⟨3, ?_⟩
      sm_seg h1 hpre

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
