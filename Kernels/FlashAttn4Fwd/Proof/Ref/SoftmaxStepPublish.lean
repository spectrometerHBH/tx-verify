-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Kernels.FlashAttn4Fwd.Proof.Cert.Code0
import Kernels.FlashAttn4Fwd.Proof.Cert.Code1
import Kernels.FlashAttn4Fwd.Proof.Cert.Code2
import Kernels.FlashAttn4Fwd.Proof.Cert.Code3
import Kernels.FlashAttn4Fwd.Proof.Cert.Code7
import Kernels.FlashAttn4Fwd.Proof.Cert.Code8
import Kernels.FlashAttn4Fwd.Proof.Cert.Code9
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live
import Kernels.FlashAttn4Fwd.Proof.Cert.Code4
import Kernels.FlashAttn4Fwd.Proof.Cert.Code5
import Kernels.FlashAttn4Fwd.Proof.Cert.Code6
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStepArithBase

public section

/-! # Softmax P-store and publish steps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section

set_option maxRecDepth 100000
private theorem step_pst0_0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0)     (hs : d.site =
    .pst false 0) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemStore_0)
  obtain ⟨-, rfl⟩ := fires_tcSt (reg_tmem 1097 64 h (by table_decide) rfl) (tmem_lt hw8 64
    (by decide)) hf
  refine step_of_run (d' := ⟨.pst false 1, i, tt, s, m, l⟩) (by simp [next])
    (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
    ⟨8, ?_⟩
  exact (seg_outs (pc := 2530) (liveS := Ref.Live.live 2529 ++ []) (items := pst0a)
    (W := valueOf L g ⟨.pst false 1, i, tt, s, m, l⟩)
    (by decide +kernel) (by decide +kernel) (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by unpacks_ok) (by kernel_rfl)) _ (At.next h)

private theorem step_pst0_1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0)     (hs : d.site =
    .pst false 1) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemStore_1)
  obtain ⟨-, rfl⟩ := fires_tcSt (reg_tmem 1099 80 h (by table_decide) rfl) (tmem_lt hw8 80
    (by decide)) hf
  refine step_of_run (d' := ⟨.pst false 2, i, tt, s, m, l⟩) (by simp [next])
    (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
    ⟨8, ?_⟩
  exact (seg_outs (pc := 2539) (liveS := Ref.Live.live 2538 ++ []) (items := pst0b)
    (W := valueOf L g ⟨.pst false 2, i, tt, s, m, l⟩)
    (by decide +kernel) (by decide +kernel) (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by unpacks_ok) (by kernel_rfl)) _ (At.next h)

private theorem step_pst0_2 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)     (hs : d.site =
    .pst false 2) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemStore_2)
  obtain ⟨-, rfl⟩ := fires_tcSt (reg_tmem 1095 96 h (by table_decide) rfl) (tmem_lt hw8 96
    (by decide)) hf
  refine step_of_run (d' := ⟨.pwait false 0, i, tt, s, m, l⟩) (by simp [next])
    (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
    ⟨0, ?_⟩
  sm_seg (At.next h) hpre

private theorem step_pst0_3 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)     (hs : d.site =
    .pst false 3) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemStore_3)
  obtain ⟨-, rfl⟩ := fires_tcSt (reg_tmem 1098 112 h (by table_decide) rfl) (tmem_lt hw8 112
    (by decide)) hf
  refine step_of_run (d' := ⟨.pwait false 1, i, tt, s, m, l⟩) (by simp [next])
    (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
    ⟨0, ?_⟩
  sm_seg (At.next h) hpre

theorem step_pst0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (c : Fin 4)
    (hs : d.site = .pst false c) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl
  · exact step_pst0_0 hpre hs hi h hc hf
  · exact step_pst0_1 hpre hs hi h hc hf
  · exact step_pst0_2 hpre hs hi h hc hf
  · exact step_pst0_3 hpre hs hi h hc hf

private theorem step_pst1_0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0)     (hs : d.site =
    .pst true 0) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemStore_4)
  obtain ⟨-, rfl⟩ := fires_tcSt (reg_tmem 2060 64 h (by table_decide) rfl) (tmem_lt hw8 64
    (by decide)) hf
  refine step_of_run (d' := ⟨.pst true 1, i, tt, s, m, l⟩) (by simp [next])
    (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
    ⟨8, ?_⟩
  exact (seg_outs (pc := 3545) (liveS := Ref.Live.live 3544 ++ []) (items := pst1a)
    (W := valueOf L g ⟨.pst true 1, i, tt, s, m, l⟩)
    (by decide +kernel) (by decide +kernel) (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by unpacks_ok) (by kernel_rfl)) _ (At.next h)

private theorem step_pst1_1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (_hpre : Pre P L mem0)     (hs : d.site =
    .pst true 1) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemStore_5)
  obtain ⟨-, rfl⟩ := fires_tcSt (reg_tmem 2062 80 h (by table_decide) rfl) (tmem_lt hw8 80
    (by decide)) hf
  refine step_of_run (d' := ⟨.pst true 2, i, tt, s, m, l⟩) (by simp [next])
    (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
    ⟨8, ?_⟩
  exact (seg_outs (pc := 3554) (liveS := Ref.Live.live 3553 ++ []) (items := pst1b)
    (W := valueOf L g ⟨.pst true 2, i, tt, s, m, l⟩)
    (by decide +kernel) (by decide +kernel) (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by unpacks_ok) (by kernel_rfl)) _ (At.next h)

private theorem step_pst1_2 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)     (hs : d.site =
    .pst true 2) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemStore_6)
  obtain ⟨-, rfl⟩ := fires_tcSt (reg_tmem 2058 96 h (by table_decide) rfl) (tmem_lt hw8 96
    (by decide)) hf
  refine step_of_run (d' := ⟨.pwait true 0, i, tt, s, m, l⟩) (by simp [next])
    (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
    ⟨0, ?_⟩
  sm_seg (At.next h) hpre

private theorem step_pst1_3 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)     (hs : d.site =
    .pst true 3) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hw8 := hi.warp
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemStore_7)
  obtain ⟨-, rfl⟩ := fires_tcSt (reg_tmem 2061 112 h (by table_decide) rfl) (tmem_lt hw8 112
    (by decide)) hf
  refine step_of_run (d' := ⟨.pwait true 1, i, tt, s, m, l⟩) (by simp [next])
    (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
    ⟨0, ?_⟩
  sm_seg (At.next h) hpre

theorem step_pst1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {d : D} {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (c : Fin 4)
    (hs : d.site = .pst true c) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl
  · exact step_pst1_0 hpre hs hi h hc hf
  · exact step_pst1_1 hpre hs hi h hc hf
  · exact step_pst1_2 hpre hs hi h hc hf
  · exact step_pst1_3 hpre hs hi h hc hf

section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState} {e : Event}

/-- The two `tcgen05.wait::st`: the P-ready arrival, or the warp barrier. -/
theorem step_pwait {ins : Instr} (hpre : Pre P L mem0) (lp : Bool) (hh : Fin 2)
    (hs : d.site = .pwait lp hh) (hi : Inv L g d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  cases lp <;> rcases fin2_cases hh with rfl | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemWait_0)
    obtain ⟨rfl, -⟩ := fires_tcWaitSt hf
    refine step_of_run (d' := ⟨.pArr false, i, tt, s, m, l⟩) (by simp [next])
      (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
      ⟨1, ?_⟩
    sm_seg (At.next h) hpre
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemWait_1)
    obtain ⟨rfl, -⟩ := fires_tcWaitSt hf
    refine step_of_run (d' := ⟨.warpBar false, i, tt, s, m, l⟩) (by simp [next])
      (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
      ⟨0, ?_⟩
    sm_seg (At.next h) hpre
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemWait_2)
    obtain ⟨rfl, -⟩ := fires_tcWaitSt hf
    refine step_of_run (d' := ⟨.pArr true, i, tt, s, m, l⟩) (by simp [next])
      (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
      ⟨1, ?_⟩
    sm_seg (At.next h) hpre
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_tmemWait_3)
    obtain ⟨rfl, -⟩ := fires_tcWaitSt hf
    refine step_of_run (d' := ⟨.warpBar true, i, tt, s, m, l⟩) (by simp [next])
      (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
      ⟨0, ?_⟩
    sm_seg (At.next h) hpre

/-- The P-ready arrival, then the last store of the tile. -/
private theorem step_pArr_false {ins : Instr} (_hpre : Pre P L mem0) (hs : d.site = .pArr false)
    (hi : Inv L g d) (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_mbarArrive_10)
  obtain rfl := fires_next (by exact trivial) hf
  refine step_of_run (d' := ⟨.pst false 3, i, tt, s, m, l⟩) (by simp [next])
    (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
    ⟨8, ?_⟩
  exact (seg_outs (pc := 2551) (items := pst0c) (liveS := Ref.Live.live 2550 ++ [])
    (W := valueOf L g ⟨.pst false 3, i, tt, s, m, l⟩)
    (by decide +kernel) (by decide +kernel) (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by unpacks_ok) (by kernel_rfl)) _ (At.next h)

private theorem step_pArr_true {ins : Instr} (_hpre : Pre P L mem0) (hs : d.site = .pArr true)
    (hi : Inv L g d) (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_mbarArrive_12)
  obtain rfl := fires_next (by exact trivial) hf
  refine step_of_run (d' := ⟨.pst true 3, i, tt, s, m, l⟩) (by simp [next])
    (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
    ⟨8, ?_⟩
  exact (seg_outs (pc := 3566) (items := pst1c) (liveS := Ref.Live.live 3565 ++ [])
    (W := valueOf L g ⟨.pst true 3, i, tt, s, m, l⟩)
    (by decide +kernel) (by decide +kernel) (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by unpacks_ok) (by kernel_rfl)) _ (At.next h)

theorem step_pArr {ins : Instr} (_hpre : Pre P L mem0) (lp : Bool) (hs : d.site = .pArr lp)
    (hi : Inv L g d) (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  cases lp
  · exact step_pArr_false _hpre hs hi h hc hf
  · exact step_pArr_true _hpre hs hi h hc hf

/-- The warp barrier, then the election. -/
theorem step_warpBar {ins : Instr} (hpre : Pre P L mem0) (lp : Bool) (hs : d.site = .warpBar lp)
    (hi : Inv L g d) (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  cases lp
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_warpBar_0)
    obtain rfl := fires_next (by exact trivial) hf
    refine step_of_run (d' := ⟨.el false, i, tt, s, m, l⟩) (by simp [next])
      (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl
      ⟨0, ?_⟩
    sm_seg (At.next h) hpre
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_warpBar_1)
    obtain rfl := fires_next (by exact trivial) hf
    refine step_of_run (d' := ⟨.el true, i, tt, s, m, l⟩) (by simp [next])
      (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl
      ⟨0, ?_⟩
    sm_seg (At.next h) hpre

/-- The elected lane's arrival on `+160 + 8 st`, then the statistics poll. The address of the
statistics barrier depends on the stage (`setp.gt.s32 p, %r1, 3; selp.b16`): the segment is cut
after the comparison, whose value is decided by the warp. -/
theorem step_p2Arr {ins : Instr} (hpre : Pre P L mem0) (lp : Bool) (hs : d.site = .p2Arr lp)
    (hi : Inv L g d) (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : Step L g d e u := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  have hn := trips_lt hpre
  have hw8 := hi.warp
  cases lp
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_mbarArrive_11)
    obtain rfl := fires_next (by exact trivial) hf
    refine step_of_run (d' := ⟨.statsW 1, i, tt, s, m, l⟩) (by simp [next])
      (inv_move hi rfl rfl rfl rfl (fun _ => rfl) (by simp [Site.inTrip]) (by simp)) rfl rfl ?_
    have h1 := At.next h
    by_cases hw : 3 < warpOf L g
    · obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 3 _ = some t1 ∧
          At t1 2570 (factsX L g 2570 ⟨.statsW 1, i, tt, s, m, l⟩ [(279, .pred true)]) := by
        sm_seg h1 hpre
      obtain ⟨t2, hr2, ht2⟩ : ∃ t2, run kernel asms L g 4 t1 = some t2 ∧
          At t2 (Site.statsW 1).pc
            (factsAt L g (Site.statsW 1).pc ⟨.statsW 1, i, tt, s, m, l⟩) := by
        sm_seg ht1 hpre
      exact ⟨_, t2, run_comp hr1 hr2, ht2⟩
    · obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 3 _ = some t1 ∧
          At t1 2570 (factsX L g 2570 ⟨.statsW 1, i, tt, s, m, l⟩ [(279, .pred false)]) := by
        sm_seg h1 hpre
      obtain ⟨t2, hr2, ht2⟩ : ∃ t2, run kernel asms L g 4 t1 = some t2 ∧
          At t2 (Site.statsW 1).pc
            (factsAt L g (Site.statsW 1).pc ⟨.statsW 1, i, tt, s, m, l⟩) := by
        sm_seg ht1 hpre
      exact ⟨_, t2, run_comp hr1 hr2, ht2⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_mbarArrive_13)
    obtain rfl := fires_next (by exact trivial) hf
    refine step_of_run (d' := ⟨.statsW 2, i, tt, s, m, l⟩) (by simp [next])
      (inv_move hi rfl rfl rfl rfl (by simp [Site.tile0]) (fun _ => rfl) (by simp)) rfl rfl ?_
    have h1 := At.next h
    by_cases hw : 3 < warpOf L g
    · obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 1 _ = some t1 ∧
          At t1 3583 (factsX L g 3583 ⟨.statsW 2, i, tt, s, m, l⟩ [(285, .pred true)]) := by
        sm_seg h1 hpre
      obtain ⟨t2, hr2, ht2⟩ : ∃ t2, run kernel asms L g 4 t1 = some t2 ∧
          At t2 (Site.statsW 2).pc
            (factsAt L g (Site.statsW 2).pc ⟨.statsW 2, i, tt, s, m, l⟩) := by
        sm_seg ht1 hpre
      exact ⟨_, t2, run_comp hr1 hr2, ht2⟩
    · obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel asms L g 1 _ = some t1 ∧
          At t1 3583 (factsX L g 3583 ⟨.statsW 2, i, tt, s, m, l⟩ [(285, .pred false)]) := by
        sm_seg h1 hpre
      obtain ⟨t2, hr2, ht2⟩ : ∃ t2, run kernel asms L g 4 t1 = some t2 ∧
          At t2 (Site.statsW 2).pc
            (factsAt L g (Site.statsW 2).pc ⟨.statsW 2, i, tt, s, m, l⟩) := by
        sm_seg ht1 hpre
      exact ⟨_, t2, run_comp hr1 hr2, ht2⟩

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
