-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Code0
import Kernels.FlashAttn4Fwd.Proof.Cert.Code1
import Kernels.FlashAttn4Fwd.Proof.Cert.Code3
import Kernels.FlashAttn4Fwd.Proof.Cert.Code4
import Kernels.FlashAttn4Fwd.Proof.Cert.Code6
import Kernels.FlashAttn4Fwd.Proof.Cert.Code7
import Kernels.FlashAttn4Fwd.Proof.Cert.Code8
import Kernels.FlashAttn4Fwd.Proof.Cert.Code9
public import Kernels.FlashAttn4Fwd.Proof.Ref.Live
import Kernels.FlashAttn4Fwd.Proof.Cert.Code2
import Kernels.FlashAttn4Fwd.Proof.Cert.Code5
public import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0a0
public import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0a1
public import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0b0
public import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0b1
public import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0c
public import Kernels.FlashAttn4Fwd.Audit.TcLdConsumed0d
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxBase
public import Lemmas.Flow.WaitLdAt

public section

/-! # Tensor-memory load helpers, load-wait step, and arithmetic step interface -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section

/-- The state at the wait of load `c`, after loading `vals`. -/
abbrev atWait (d : D) (lp : Bool) (c : Fin 4) (vals : List Value) : D :=
  { d with site := .ldW lp c, w := loadW d.w c.val vals }

/-- A listed load that passes the data-flow check has the implicit wait. -/
theorem tcLdWait_of {pc : Nat} (hs : Assumptions.tcLdSites.contains pc = true)
    (hc : Assumption.ldConsumedAt kernel pc = true) : asms.any (·.tcLdWait pc) = true :=
  List.any_eq_true.mpr ⟨Assumptions.tcLd, by simp [asms, Assumptions.all],
    by simpa [Assumptions.tcLd, Assumption.tcLdDataflowAt, hc] using hs⟩

/-- The score loads have the implicit wait (the audit's data-flow checks). -/
theorem tcLdWait_ld (lp : Bool) (c : Fin 4) : asms.any (·.tcLdWait (Site.ld lp c).pc) = true := by
  have c0 := List.all_eq_true.mp Assumptions.tcLdSites_consumed_0c
  have d0 := List.all_eq_true.mp Assumptions.tcLdSites_consumed_0d
  cases lp <;> rcases fin4_cases c with rfl | rfl | rfl | rfl
  · exact tcLdWait_of (pc := 1266) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0a0)
  · exact tcLdWait_of (pc := 1283) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0a1)
  · exact tcLdWait_of (pc := 1300) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0b0)
  · exact tcLdWait_of (pc := 1317) (by decide) (by simpa using Assumptions.tcLdSites_consumed_0b1)
  · exact tcLdWait_of (pc := 2728) (by decide) (c0 _ (by simp))
  · exact tcLdWait_of (pc := 2745) (by decide) (c0 _ (by simp))
  · exact tcLdWait_of (pc := 2762) (by decide) (d0 _ (by simp))
  · exact tcLdWait_of (pc := 2779) (by decide) (d0 _ (by simp))

/-- A register write keeps the registers outside its destinations. -/
theorem holds_setRegs_frame {t : TState} {ds : List Nat} {vs : List Value}
    {live : List Nat} {val : Nat → Value} (h : Holds t.regs (Flow.factsFrom live val))
    (hd : ∀ r ∈ live, r ∉ ds) : Holds (setRegs t ds vs).regs (Flow.factsFrom live val) := by
  refine holds_of_pointwise fun r hr => ?_
  rw [setRegs_other t ds vs r (hd r hr)]
  exact holds_mem h (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem ld_step {L : Launch} {g : Nat} {d : D} {t u : TState} {e : Event} {lp : Bool}
    {c : Fin 4} {ds : List Nat} {ta a : Nat} (hs : d.site = .ld lp c) (hi : Inv L g d)
    (h : At t d.site.pc (facts L g d))
    (hw : asms.any (·.tcLdWait d.site.pc) = true)
    (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 32)
    (hds : ds = ldRegs lp c.val) (hnd : ds.Nodup) (hdisj : ∀ r ∈ Ref.Live.live d.site.pc, r ∉ ds)
    (hframe : ∀ vals, Holds t.regs (factsAt L g d.site.pc d) →
      Holds t.regs (factsAt L g d.site.pc (atWait d lp c vals)))
    (hval : ∀ vals : List Value, vals.length = 32 → ∀ p < ds.length,
      valueOf L g (atWait d lp c vals) (ds.getD p 0) = vals.getD p (b32 0))
    (hf : Fires d.site.pc (eventTmpl asms L g t (.tcLd ds ta)) e (some u)) : Step L g d e u := by
  rw [← h.1] at hf hw
  obtain ⟨vals, hl, rfl, rfl⟩ := fires_tcLd_load (fun _ => by simp) hw h.2.1 hr ha hf
  have hx : d.site.extra = [] := by rw [hs]; rfl
  have hF : Holds t.regs (factsAt L g d.site.pc d) := by
    have := h.2.2.2.2
    simpa [facts, factsAt, hx] using this
  have hvl : vals.length = 32 := by
    have : ds.length = 32 := by
      subst hds
      cases lp <;> rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
    omega
  obtain ⟨-, -, hacc, hfl⟩ := setRegs_skel (PTX.next t) ds vals
  refine .inr ⟨atWait d lp c vals, _, by simp [next, hs], .refl, ⟨?_, rfl, ?_, ?_, ?_⟩, ?_⟩
  · show t.pc = _
    rw [h.1, hs]
    cases lp <;> rfl
  · exact hacc.trans h.2.2.1
  · exact hfl.trans h.2.2.2.1
  · show Holds (setRegs (PTX.next t) ds _).regs _
    rw [setRegs_next_regs]
    have hpc : (atWait d lp c vals).site.pc = d.site.pc := by rw [hs]; cases lp <;> rfl
    simp only [facts, hpc, Site.extra, Flow.factsFrom, List.map_append, holds_append]
    refine ⟨holds_setRegs_frame (hframe vals hF) hdisj, ?_⟩
    rw [← hds]
    refine holds_setRegs t ds _ _ hnd (by simp [hl]) fun p hp => ?_
    rw [hval vals hvl p hp]
  · have hsub : d.site.inItem = true := by rw [hs]; rfl
    refine inv_move hi hsub rfl rfl rfl (fun h0 => ?_) (fun h0 => ?_) (by simp)
    · rw [hs]; cases lp <;> simp_all [Site.tile0]
    · rw [hs]; cases lp <;> simp_all [Site.inTrip]

/-- A concrete state of a softmax state: at its site's `pc` and sub-step, with its facts. -/
abbrev AtS (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.sub = d.site.sub ∧ t.acc = [] ∧ t.fault = none ∧
    Holds t.regs (facts L g d)

/-- The instruction of a load's wait is the load. -/
theorem code_ldW (lp : Bool) (c : Fin 4) :
    ∃ ds ta, kernel.code[(Site.ldW lp c).pc]? = some ⟨none, .tcLd ds ta⟩ := by
  cases lp <;> rcases fin4_cases c with rfl | rfl | rfl | rfl
  · exact ⟨_, _, Flow.code_tmemLoad_0⟩
  · exact ⟨_, _, Flow.code_tmemLoad_1⟩
  · exact ⟨_, _, Flow.code_tmemLoad_2⟩
  · exact ⟨_, _, Flow.code_tmemLoad_3⟩
  · exact ⟨_, _, Flow.code_tmemLoad_4⟩
  · exact ⟨_, _, Flow.code_tmemLoad_5⟩
  · exact ⟨_, _, Flow.code_tmemLoad_6⟩
  · exact ⟨_, _, Flow.code_tmemLoad_7⟩

/-- The implicit wait of load `c`: the event is `tcgen05.wait::ld`, and the thread is at the
next instruction with the facts of the wait's state. -/
theorem ldW_at {L : Launch} {g : Nat} {d : D} {t u : TState} {e : Event} {ins : Instr}
    {lp : Bool} {c : Fin 4} (hs : d.site = .ldW lp c) (h : AtS L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) :
    e = ⟨d.site.pc, .tc .waitLd⟩ ∧ At u (d.site.pc + 1) (facts L g d) := by
  obtain ⟨site, i, tt, s, m, l⟩ := d
  simp only at hs h hc hf ⊢
  subst hs
  obtain ⟨ds, ta, hc'⟩ := code_ldW lp c
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have hw : asms.any (·.tcLdWait (Site.ldW lp c).pc) = true := by
    cases lp
    · exact tcLdWait_ld false c
    · exact tcLdWait_ld true c
  exact waitLd_at hw h.1 (by rw [h.2.1]; simp [Site.sub]) h.2.2.1 h.2.2.2.1 h.2.2.2.2 hf

/-- Every event fired at a concrete state of a state at site `s` steps to its successor. -/
@[expose] def StepSpec (s : Site) : Prop :=
  ∀ {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr}, Pre P L mem0 → d.site = s → Inv L g d → AtS L g d t →
    kernel.code[d.site.pc]? = some ins →
    Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u) → Step L g d e u

/-- The four arithmetic steps. -/
structure ArithSteps : Prop where
  ldW3_gen0 : StepSpec (.ldW false 3)
  gen0_pst : StepSpec (.gen 0)
  ldW3_alphaSt : StepSpec (.ldW true 3)
  gen1_pst : StepSpec (.gen 1)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
