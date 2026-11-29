-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Control.Ref
import Kernels.TmlFa4Fwd.Proof.Correction.Control.SchedulerProjection
import Kernels.TmlFa4Fwd.Proof.Correction.Control.Span
import Kernels.TmlFa4Fwd.Proof.Correction.Control.Tensor
import Kernels.TmlFa4Fwd.Proof.Correction.Shape
import Kernels.TmlFa4Fwd.Proof.Correction.Shapes
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code16
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Lemmas.Flow.BallotU
import Lemmas.Flow.LoadFrameU
import Lemmas.Flow.Step.ShapeTc

public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local macro "ctl_val" : tactic => `(tactic| (
  simp only [Control.valueOf, Control.values, finalControlRegs, Control.D.scheduler,
      Control.V.scheduler, valuesStart, valuesRole, valuesTile, valuesRound, valuesRescale,
    valuesFinal, Mma.sbi, Mma.sbW, Mma.w32, lookupLit, Option.getD_some, Option.getD_none]
  try simp (disch := decide) only [sb_addi' ‹Pre _ _ _›]
  try rfl))

set_option hygiene false in
local macro "ctl_addr" : tactic => `(tactic| first
  | (rw [‹Pre _ _ _›.block]; done)
  | (rw [‹Pre _ _ _›.block]; decide)
  | (rw [hat.1]; ld_wait)
  | (rw [hat.1, PTX.Kernels.TmlFa4Fwd.Assumptions.all_tcStWaitLd]; kernel_rfl)
  | exact hat.2.1
  | (refine (PTX.Flow.regs_of_factsFrom hF (by decide +kernel)).trans ?_; ctl_val)
  | with_reducible exact truncBits_lt _
  | with_reducible exact ori_lt _ _
  | with_reducible exact nb0_lt
  | with_reducible exact nb1_lt
  | (try simp only [bl, arrOff, pollOff]
     refine' Epilogue.loc_off ‹Pre _ _ _› (by decide) ?hk ?h8 ?hr
     case hr => exact (PTX.Flow.regs_of_factsFrom hF (by decide +kernel)).trans (by ctl_val)
     case hk => omega
     case h8 => have := ‹Pre _ _ _›.shared; omega)
  | (try simp only [bl, arrOff, pollOff]
     refine Epilogue.loc_off (k := 0) ‹Pre _ _ _› (by decide) ?hk ?h8 ?hr
     case hr => exact (PTX.Flow.regs_of_factsFrom hF (by decide +kernel)).trans (by ctl_val)
     case hk => omega
     case h8 => have := ‹Pre _ _ _›.shared; omega))

set_option hygiene false in
local macro "ctl_step" : tactic => `(tactic|
  site_shape_step
    unfolding [Control.Ev, Correction.Ev, nb0_trunc, nb1_trunc, arrOff, pollOff, pollPar, nbW,
        barK, Site.toE, bl, rdOrUb, votePredR, Epilogue.Ev, Epilogue.partialAt]
    reg_vals [Control.valueOf, Control.values, finalControlRegs, Control.D.scheduler,
        Control.V.scheduler, valuesStart, valuesRole, valuesScan, valuesSelect, valuesSelect2,
      valuesTile, valuesRound, valuesRescale, valuesFinal, fAddrs, valuesLse, Epilogue.partials,
      loopRegsR, Epilogue.lanePreds, lookupLit]
    addr_by (ctl_addr))

set_option hygiene false in
local macro "ctl_arrive" c:term:max r1:num r2:num k1:num o1:num : tactic => `(tactic| (
  intro t ins e o hat hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans $c)
  have ⟨_, _, _, _, regs⟩ := hat
  have hr := regs_of_factsFrom (r := $r1) regs (by dsimp only [live, D.site]; decide +kernel)
  have hb := regs_of_factsFrom (r := $r2) regs (by dsimp only [live, D.site]; decide +kernel)
  have hl := Epilogue.loc_off (g := g) (k := $k1) (off := $o1) hp (by decide) (by decide)
    (by have := hp.shared; omega) (hr := hb.trans (by ctl_val))
  refine shape_arrive (P := Ev p L g _) (n := 1) hf rfl rfl ?_ hl rfl
  simp only [readBits, readValue, readReg, hr, bind, Except.bind, pure, Except.pure]
  rfl))

set_option hygiene false in
local macro "ctl_wait" c:term:max r1:num r2:num k1:num q1:num : tactic => `(tactic| (
  intro t ins e o hat hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans $c)
  have ⟨_, _, _, _, regs⟩ := hat
  have hr := regs_of_factsFrom (r := $r1) regs (by dsimp only [live, D.site]; decide +kernel)
  have hb := regs_of_factsFrom (r := $r2) regs (by dsimp only [live, D.site]; decide +kernel)
  have hl := Epilogue.loc_off (g := g) (k := $k1) (off := 0) hp (by decide) (by decide)
    (by have := hp.shared; omega) (hr := hb.trans (by ctl_val))
  refine shape_wait (P := Ev p L g _) (q := $q1) hf rfl ?_ hl (fun ok => ⟨ok, rfl⟩)
  simp only [readBits, readValue, readReg, hr, bind, Except.bind, pure, Except.pure]
  rfl))

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem shape_rarr (hp : Pre p L m) (v : V) (k : Fin 4) (st a : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.rarr st a, v, k⟩ := by
  fin_cases st <;> fin_cases a
  · ctl_arrive Flow.code_8223 6236 1614 96 0
  · ctl_arrive Flow.code_8224 6236 1628 200 0
  · ctl_arrive Flow.code_8442 6494 1615 104 0
  · ctl_arrive Flow.code_8443 6494 1069 192 0

private theorem shape_farr0 (hp : Pre p L m) (v : V) (k : Fin 4) :
    (code p L g).ShapeAt (Ev p L g) ⟨.farr0, v, k⟩ := by
  ctl_arrive Flow.code_8464 6498 1628 200 0

private theorem shape_farr (hp : Pre p L m) (v : V) (k : Fin 4) (st : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.farr st, v, k⟩ := by
  fin_cases st
  · ctl_arrive Flow.code_8468 6498 1069 192 0
  · ctl_arrive Flow.code_8764 6498 1628 200 0

private theorem shape_fdone (hp : Pre p L m) (v : V) (k : Fin 4) (st a : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.fdone st a, v, k⟩ := by
  fin_cases st <;> fin_cases a
  · ctl_arrive Flow.code_8759 6498 1614 96 0
  · ctl_arrive Flow.code_8760 6498 2390 208 0
  · ctl_arrive Flow.code_9055 6498 1615 104 0
  · ctl_arrive Flow.code_9056 6498 2535 0 216

private theorem shape_fw (hp : Pre p L m) (v : V) (k : Fin 4) (st a : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.fw st a, v, k⟩ := by
  fin_cases st <;> fin_cases a
  · ctl_wait Flow.code_8473 6496 6495 144 0
  · ctl_wait Flow.code_8476 6498 6497 224 1
  · ctl_wait Flow.code_8769 6496 6499 152 0
  · ctl_wait Flow.code_8772 6498 7131 232 1

private theorem shape_rbar (hp : Pre p L m) (v : V) (k : Fin 4) (st : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.rbar st, v, k⟩ := by
  fin_cases st; all_goals ctl_step

private theorem shape_fbar (hp : Pre p L m) (v : V) (k : Fin 4) (st : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.fbar st, v, k⟩ := by
  fin_cases st; all_goals ctl_step

private theorem shape_fence (v : V) (k : Fin 4) (st : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.fence st, v, k⟩ := by
  fin_cases st; all_goals ctl_step

private theorem shape_rwait (v : V) (k : Fin 4) (st : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.rwait st, v, k⟩ := by
  fin_cases st; all_goals ctl_step

private theorem shape_rscale (v : V) (k : Fin 4) (st : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.rscale st, v, k⟩ := by
  fin_cases st
  all_goals
    intro t ins e o hat hi hc hf
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    exact shape_ldAny hf rfl rfl rfl (fun _ _ => .inl ⟨_, _, rfl⟩) (fun _ => .inr ⟨_, rfl⟩)

private theorem shape_fsum (v : V) (k : Fin 4) (st : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.fsum st, v, k⟩ := by
  fin_cases st
  all_goals
    intro t ins e o hat hi hc hf
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    exact shape_ldAny hf rfl rfl rfl (fun _ _ => .inl ⟨_, _, rfl⟩) (fun _ => .inr ⟨_, rfl⟩)

private theorem shape_fmax (v : V) (k : Fin 4) (st : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.fmax st, v, k⟩ := by
  fin_cases st
  all_goals
    intro t ins e o hat hi hc hf
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    exact shape_ldAny hf rfl rfl rfl (fun _ _ => .inl ⟨_, _, rfl⟩) (fun _ => .inr ⟨_, rfl⟩)

private theorem shape_lse (v : V) (k : Fin 4) (h : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.lse h, v, k⟩ := by
  fin_cases h
  all_goals
    intro t ins e o hat hi hc hf
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    exact shape_store hf rfl (fun _ _ => .inl ⟨_, _, rfl⟩) (fun _ => .inr ⟨_, rfl⟩)

private theorem shape_fld (v : V) (k : Fin 4) (st : Fin 2) (j : Fin 16) :
    (code p L g).ShapeAt (Ev p L g) ⟨.fld st j, v, k⟩ := by
  have h : loadOk (.fld st j) (.fwl st j) false = true := by
    fin_cases st
    · exact fld_table0 j
    · exact fld_table1 j
  obtain ⟨_, _, hc, hw, _⟩ := load_of_ok h
  intro t ins e o hat hi hins hf
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  exact shape_tcLd hf (fun _ h => by cases h) (hat.1 ▸ hw)
    (fun _ _ => .inl ⟨_, _, _, rfl⟩) (fun _ => .inr ⟨_, rfl⟩)

private theorem rld_instr (st : Fin 2) (c : Fin 8) :
    ∃ ds ta, kernel.code[(Site.rld st c).pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ ∧
      Assumptions.all.any (·.tcLdWait (Site.rld st c).pc) = true := by
  have h : loadOk (.rld st c) (.rldw st c) true = true := by
    fin_cases st
    · exact rld_table0 c
    · exact rld_table1 c
  obtain ⟨ds, ta, hc, hw, _⟩ := load_of_ok h
  exact ⟨ds, ta, hc, hw⟩

private theorem shape_rld (v : V) (k : Fin 4) (st : Fin 2) (c : Fin 8) :
    (code p L g).ShapeAt (Ev p L g) ⟨.rld st c, v, k⟩ := by
  obtain ⟨_, _, hc, hw⟩ := rld_instr st c
  intro t ins e o hat hi hins hf
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  have hk : k = 0 := hi.elim id False.elim
  subst k
  refine shape_cont hf ⟨nofun, nofun⟩ (fun u h => ?_) (fun _ => .inr ⟨_, rfl⟩)
  obtain ⟨_, _, rfl, _⟩ := fires_tcLd_loadU (fun _ h => by cases h) (hat.1 ▸ hw) hat.2.1 h
  exact .inl ⟨_, _, _, rfl⟩

private theorem shape_rldw (v : V) (k : Fin 4) (st : Fin 2) (c : Fin 8) :
    (code p L g).ShapeAt (Ev p L g) ⟨.rldw st c, v, k⟩ := by
  obtain ⟨_, _, hc, hw⟩ := rld_instr st c
  intro t ins e o hat hi hins hf
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  by_cases hz : t.sub = 0
  · refine shape_cont hf ⟨nofun, nofun⟩ (fun u h => ?_) (fun _ => .inr (.inr ⟨_, rfl⟩))
    obtain ⟨_, _, rfl, _⟩ := fires_tcLd_loadU (fun _ h => by cases h) (hat.1 ▸ hw) hz h
    exact .inr (.inl ⟨_, _, _, rfl⟩)
  · exact shape_tcLdWait hf (hat.1 ▸ hw) hz (.inl rfl) (fun _ => .inr (.inr ⟨_, rfl⟩))

private theorem shape_fwl (v : V) (k : Fin 4) (hp : Pre p L m) (st : Fin 2) (j : Fin 16) :
    (code p L g).ShapeAt (Ev p L g) ⟨.fwl st j, v, k⟩ := by
  intro t ins e o hat hi hins hf
  obtain rfl := Option.some.inj (hins.symm.trans (wait_code st j))
  exact shape_tcWaitLd hf (by rw [hp.block]) rfl

private theorem shape_fst (v : V) (k : Fin 4) (st : Fin 2) (j : Fin 16) (h : Fin 2) :
    (code p L g).ShapeAt (Ev p L g) ⟨.fst st j h, v, k⟩ := by
  obtain ⟨a, hc, hs, _⟩ := vector_store st j h
  intro t ins e o hat hi hins hf
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  exact shape_store hf hs (fun _ _ => .inl ⟨_, _, rfl⟩) (fun _ => .inr ⟨_, rfl⟩)

private theorem store_exec {r : Exec Tmpl}
    (h : ∀ m, r = .ok m → ∃ a vs u, m = .tc (.st a vs .s32x32b) u) :
    (∃ f, ofExec r = .ub f) ∨ ∃ a vs u, ofExec r = .tc (.st a vs .s32x32b) u := by
  cases r with
  | error f => exact .inl ⟨f, rfl⟩
  | ok m => exact .inr (h m rfl)

private theorem store_tmpl {t : TState} {ta : Nat} {ss : List Opnd} :
    (∃ f, tcTmpl L g t (.tcSt ta ss .s32x32b) = .ub f) ∨
    ∃ a vs u, tcTmpl L g t (.tcSt ta ss .s32x32b) = .tc (.st a vs .s32x32b) u := by
  rw [tcTmpl_tcSt_plain (fun _ h => by cases h)]
  apply store_exec
  intro m hr
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hr
  repeat' split at hr
  all_goals cases hr
  exact ⟨_, _, _, rfl⟩

private theorem shape_rst (v : V) (k : Fin 4) (st : Fin 2) (c : Fin 8) :
    (code p L g).ShapeAt (Ev p L g) ⟨.rst st c, v, k⟩ := by
  obtain ⟨ta, ss, hc, hw⟩ := store_code st c
  intro t ins e o hat hi hins hf
  obtain rfl := Option.some.inj (hins.symm.trans hc)
  have hw' : Assumptions.all.any (·.tcStWaitLd t.pc) = false := hat.1 ▸ hw
  simp only [eventTmpl, tcStTmpl, hw', Bool.false_eq_true, ↓reduceIte] at hf
  rcases store_tmpl (L := L) (g := g) (t := t) (ta := ta) (ss := ss) with
    ⟨f, h⟩ | ⟨a, vs, u, h⟩
  · rw [h] at hf
    exact .inr ⟨f, congrArg Event.kind hf.1⟩
  · rw [h] at hf
    exact .inl ⟨a, vs, _, congrArg Event.kind hf.1⟩

private theorem ballot_shape (v : V) (k : Fin 4) (st : Fin 2) :
    (code p L g).ShapeAt (fun d e => (∀ f, e.kind ≠ .ub f) → Ev p L g d e) ⟨.rvote st, v, k⟩ := by
  fin_cases st <;> intro t ins e o hat hi hc hf
  all_goals
    obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
    refine shape_cont (P := fun e => (∀ f, e.kind ≠ .ub f) → ∃ pred b, e.kind = .vote (2 ^ 32 - 1)
        pred b) hf ⟨nofun, nofun⟩ (fun u h _ => ?_) (fun f h => (h f rfl).elim)
    obtain ⟨_, _, rfl, _⟩ := fires_ballotU h
    exact ⟨_, _, rfl⟩

theorem shapeAt (hp : Pre p L m) (d : D) :
    (code p L g).ShapeAt (fun d e => (∀ f, e.kind ≠ .ub f) → Ev p L g d e) d := by
  intro t ins e o hat hi hc hf hu
  by_cases hs : schedulerSite d.site = true
  · have he := Correction.shapeAt hp d.scheduler (scheduler_atD hs hat) hi hc hf
    exact Ev.of_data he
  obtain ⟨s, v, k⟩ := d
  cases s with
  | rbar st => exact shape_rbar hp v k st hat hi hc hf
  | fbar st => exact shape_fbar hp v k st hat hi hc hf
  | rvote st => exact ballot_shape v k st hat hi hc hf hu
  | rarr st a => exact shape_rarr hp v k st a hat hi hc hf
  | farr0 => exact shape_farr0 hp v k hat hi hc hf
  | farr st => exact shape_farr hp v k st hat hi hc hf
  | fdone st a => exact shape_fdone hp v k st a hat hi hc hf
  | fw st a => exact shape_fw hp v k st a hat hi hc hf
  | rwait st => exact shape_rwait v k st hat hi hc hf
  | fence st => exact shape_fence v k st hat hi hc hf
  | fsum st => exact shape_fsum v k st hat hi hc hf
  | fmax st => exact shape_fmax v k st hat hi hc hf
  | rscale st => exact shape_rscale v k st hat hi hc hf
  | lse h => exact shape_lse v k h hat hi hc hf
  | fld st j => exact shape_fld v k st j hat hi hc hf
  | rld st c => exact shape_rld v k st c hat hi hc hf
  | rldw st c => exact shape_rldw v k st c hat hi hc hf
  | rst st c => exact shape_rst v k st c hat hi hc hf
  | fwl st j => exact shape_fwl v k hp st j hat hi hc hf
  | fst st j h => exact shape_fst v k st j h hat hi hc hf
  | _ => exact (hs rfl).elim

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
