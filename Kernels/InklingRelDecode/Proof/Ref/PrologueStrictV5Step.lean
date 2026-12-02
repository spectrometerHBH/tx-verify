-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
import Lemmas.V5.Step.OutRun
import Mathlib.Tactic.IntervalCases
public import Kernels.InklingRelDecode.Proof.Ref.PrologueStrictV5Div
public import Kernels.InklingRelDecode.Proof.Ref.PrologueStrictV5StepEv
public import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5

/-! ## Ref.PrologueStrictV5Step -/

section

public section

/-! # The strict step of the prologue's value machine (pure V5)

`OkP Q L g d`: the window's predicate of a value state. The request words the state has loaded
are the launch's (`cu_seqlens_q[r]`, `cu_seqlens_q[r + 1]`, `seq_lens[r]` with `r` the CTA's
`%ctaid.z`), and every query half is two bytes. It holds at the first state (`okP_init`) and is
kept by the successor on well-formed events (`okP_next`).

`stepForQ`: every value state but the exit, satisfying `OkP`, meets the strict step obligation
under the typed invariant `Inv` for every well-formed event (`WfP`): the post-event state
satisfies the invariant (`inv_event`); the local steps from it never fail at a division (`noDiv`
away from the walks of pcs 41 and 180, `div_ld2` and `div_bar2` on them); so the control step
reaches its successor's concrete state of the invariant (`post_strict`), where the data facts
hold (`dataStep_all`, whose local undefined behaviour is refuted the same way).

The typed invariant holds at the prologue's entry (pc 27): at the startup's `.dp` exit
(`inv_entry`) and at the prologue's first state (`inv_init`), when the Tensor Memory base word is
a 32-bit word. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue Ref.Prologue

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-- **The window's predicate of a value state**: the loaded request words are the launch's and
every query half is two bytes. -/
@[expose] def OkP (Q : Params) (L : Launch) (g : Nat) (d : Data.D) : Prop :=
  (37 ≤ Site.pc d.c.site → d.c.first = b32 (Q.qStart (ctaZ L g))) ∧
  (41 ≤ Site.pc d.c.site → d.c.last = b32 (Q.qStart (ctaZ L g + 1))) ∧
  (130 ≤ Site.pc d.c.site → d.c.seq = b32 (Q.seqK (ctaZ L g))) ∧
  ∀ k : Fin 64, (d.v.q k).bytes = 2

/-! ## The sites' positions -/

/-- The positions of the sites other than the last request load and the barrier of pc 180
avoid the walks to the divisions. -/
@[expose] def farB (s : Site) : Bool :=
  s == .ld 2 || s == .bar2 || decide (Site.pc s ≤ 37) ||
    (decide (130 ≤ Site.pc s) && decide (Site.pc s < 180)) || decide (183 ≤ Site.pc s)

theorem farB_all (s : Site) : farB s = true := by
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem pc_le (s : Site) : Site.pc s ≤ 574 := by
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem site_far {s : Site} (h1 : s ≠ .ld 2) (h2 : s ≠ .bar2) :
    Site.pc s ≤ 37 ∨ (130 ≤ Site.pc s ∧ Site.pc s < 180) ∨ 183 ≤ Site.pc s := by
  have := farB_all s
  simp only [farB, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.and_eq_true] at this
  rcases this with ((((h | h) | h) | h) | h)
  · exact absurd h h1
  · exact absurd h h2
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-! ## The control successor -/

/-- Only the exit hands the thread over. -/
theorem next_none_exit {c : Control.D} {e : Event} (h : Ref.Prologue.next Q L g c e = some none) :
    c.site = .exit := by
  obtain ⟨s, a1, a2, a3, a4, a5⟩ := c
  cases s <;> simp only [Ref.Prologue.next] at h <;> (try split at h) <;>
    (try split at h) <;> simp_all

/-- The successor of a site past the request loads keeps the request words. -/
theorem next_words {c c' : Control.D} {e : Event} (h0 : c.site ≠ .sMax)
    (hl : ∀ k, c.site ≠ .ld k) (h : Ref.Prologue.next Q L g c e = some (some c')) :
    c'.first = c.first ∧ c'.last = c.last ∧ c'.seq = c.seq := by
  obtain ⟨s, a1, a2, a3, a4, a5⟩ := c
  cases s <;> simp only [Ref.Prologue.next] at h <;> (try split at h) <;>
    (try split at h) <;> simp_all <;> (try (obtain rfl := h; simp))

/-- The sites from the first election on. -/
@[expose] def late : Site → Bool
  | .sMax | .ld _ => false
  | _ => true

/-- The successors of the sites from the first election on are from it on. -/
@[expose] def lateB (s : Site) : Bool :=
  !late s || ((PrologueVals.succs s).all late && decide (130 ≤ Site.pc s))

theorem lateB_all (s : Site) : lateB s = true := by
  cases s <;> repeat' (rename_i j; revert j)
  all_goals decide +kernel

theorem late_pc {s : Site} (h : late s = true) : 130 ≤ Site.pc s := by
  have := lateB_all s
  simp only [lateB, h, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at this
  exact this.2

theorem late_of_bare {s : Site} (h : PrologueVals.Bare s) : late s = true := by
  cases s with
  | sMax => simp [PrologueVals.Bare, Data.tags, Data.oldTags, Data.pos, Data.early] at h
  | ld k => simp [PrologueVals.Bare, Data.tags, Data.oldTags, Data.pos, Data.early] at h
  | _ => rfl

/-- The successor of a site from the first election on is from it on. -/
theorem next_late {c c' : Control.D} {e : Event} (hl : late c.site = true)
    (h : Ref.Prologue.next Q L g c e = some (some c')) : late c'.site = true := by
  by_cases hb : PrologueVals.Bare c.site
  · exact late_of_bare (PrologueVals.bare_next Q L g hb h)
  · have hm := (PrologueVals.next_succ Q L g hb h).1
    have := lateB_all c.site
    simp only [lateB, hl, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      List.all_eq_true] at this
    exact this.1 _ hm

/-! ## The window's predicate along the successor -/

theorem loadVal_of {bs : List (Option Byte)} {v : Value} (h : rebuild 3 bs = .ok v) :
    (rebuild 3 bs).toOption.getD (b32 0) = v := by
  rw [h]; rfl

/-- **The window's predicate is kept** by the successor on a well-formed event. -/
theorem okP_next {d d' : Data.D} {e : Event} (hk : OkP Q L g d) (hW : WfP Q L g e)
    (hpc : e.pc = Site.pc d.c.site) (h : PrologueVals.succ Q L g d e = some (some d')) :
    OkP Q L g d' := by
  obtain ⟨c, hn, rfl⟩ := PrologueVals.succ_split h
  obtain ⟨h1, h2, h3, hq⟩ := hk
  have hq' : ∀ k : Fin 64, ((Data.record d e).q k).bytes = 2 := by
    intro k
    unfold Data.record
    split
    · exact hq k
    · rename_i j acc bs hs he
      simp only
      by_cases hkj : k = j
      · subst hkj
        rw [hs] at hpc
        obtain ⟨x, hx⟩ := hW.qry k.val k.isLt hpc acc bs he
        simp only [Function.update_self, Data.loadVal, loadVal_of hx]
        rfl
      · rw [Function.update_of_ne hkj]
        exact hq k
    · exact hq k
  suffices H : (37 ≤ Site.pc c.site → c.first = b32 (Q.qStart (ctaZ L g))) ∧
      (41 ≤ Site.pc c.site → c.last = b32 (Q.qStart (ctaZ L g + 1))) ∧
      (130 ≤ Site.pc c.site → c.seq = b32 (Q.seqK (ctaZ L g))) from
    ⟨H.1, H.2.1, H.2.2, hq'⟩
  clear hq' hq h
  by_cases hl : late d.c.site = true
  · obtain ⟨e1, e2, e3⟩ := next_words (by rintro h; rw [h] at hl; cases hl)
      (fun k h => by rw [h] at hl; cases hl) hn
    have hp := late_pc hl
    have hp' := late_pc (next_late hl hn)
    exact ⟨fun _ => e1 ▸ h1 (by omega), fun _ => e2 ▸ h2 (by omega), fun _ => e3 ▸ h3 hp⟩
  obtain ⟨⟨s, a1, a2, a3, a4, a5⟩, v⟩ := d
  simp only at hl h1 h2 h3 hpc hn ⊢
  cases s with
  | sMax =>
    simp only [Ref.Prologue.next, Option.some.injEq] at hn
    subst hn
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (simp [Site.pc] at h)
  | ld k =>
    simp only [Ref.Prologue.next] at hn
    split at hn
    · rename_i acc bs he
      fin_cases k
      · simp only [Option.some.injEq] at hn
        subst hn
        refine ⟨fun _ => loadVal_of (hW.first hpc acc bs he), fun h => ?_, fun h => ?_⟩ <;>
          (simp [Site.pc] at h)
      · simp only [Option.some.injEq] at hn
        subst hn
        refine ⟨fun _ => h1 (by simp [Site.pc]), fun _ => loadVal_of (hW.last hpc acc bs he),
          fun h => ?_⟩
        all_goals simp [Site.pc] at h
      · simp only [Option.some.injEq] at hn
        subst hn
        exact ⟨fun _ => h1 (by simp [Site.pc]), fun _ => h2 (by simp [Site.pc]),
          fun _ => loadVal_of (hW.seq hpc acc bs he)⟩
    · cases hn
  | _ => simp [late] at hl

/-- **The window's predicate at the first state.** -/
theorem okP_init : OkP Q L g (PrologueVals.machine Q L g w).init := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ => rfl⟩ <;>
    (have h' : _ ≤ 27 := h; omega)

/-! ## The strict step -/

/-- No local step from a post-event state reaches a failing division. -/
theorem post_noDiv (hp : Pre Q L m) (hg : g < L.threads) {d : Data.D} {t u : TState}
    {e : Event} {ins : Instr} (hk : OkP Q L g d) (hW : WfP Q L g e)
    (hat : Ref.Prologue.AtD Q L g w d.c t) (hc : kernel.code[Site.pc d.c.site]? = some ins)
    (hf : Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hu : Inv u) :
    ∀ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u s → Inv s →
      (s.pc = 59 ∨ s.pc = 182) → ¬ LocalUb L g s := by
  obtain ⟨h1, h2, h3, -⟩ := hk
  have hepc := PTX.Proof.fires_event_pc hf
  by_cases hs2 : d.c.site = .ld 2
  · have hpc : Site.pc d.c.site = 41 := by rw [hs2]; rfl
    rw [hpc] at hc hf h1 h2
    exact div_ld2 hp hg hs2 hat hc hf (h1 (by decide)) (h2 (by decide))
      (hW.seq (hepc.trans hpc)) hu
  by_cases hsb : d.c.site = .bar2
  · have hpc : Site.pc d.c.site = 180 := by rw [hsb]; rfl
    rw [hpc] at hc hf h1 h2 h3
    exact div_bar2 hp hg hsb hat hc hf (h1 (by decide)) (h2 (by decide)) (h3 (by decide)) hu
  intro s hr hi
  have hpc := Ref.Prologue.atD_pc hat
  have h27 := PrologueVals.pc_ge d.c.site
  have hle := pc_le d.c.site
  obtain ⟨hup, -⟩ := PrologueVals.event_keep (L := L) (g := g) hpc h27 hle hf
  have := noDiv hu (by have := site_far hs2 hsb; omega) hr
  omega

/-- **The strict step of the prologue's value machine**: from a value state other than the exit
satisfying `OkP`, every well-formed event leads to a successor's concrete state of the typed
invariant, or is dead. -/
theorem stepForQ (hp : Pre Q L m) (hg : g < L.threads) (d : Data.D) (hs : d.c.site ≠ .exit)
    (hk : OkP Q L g d) (e : Event) :
    (PrologueVals.machine Q L g w).StepForQ Inv (WfP Q L g) d e := by
  intro t u ins hat hinv hc hI hW hf
  change kernel.code[Site.pc d.c.site]? = some ins at hc
  change Fires (Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) e (some u) at hf
  have hstep := Ref.Prologue.stepR_all (g := g) (w := w) hp d.c
  obtain ⟨ins0, hc0, hpost⟩ := hstep.post
  obtain rfl : ins0 = ins := Option.some.inj (hc0.symm.trans hc)
  obtain ⟨ins1, hc1, hl, -⟩ := hstep.step.site hinv
  obtain rfl : ins1 = ins0 := Option.some.inj (hc1.symm.trans hc)
  have hpc := Ref.Prologue.atD_pc hat.1
  have hu : Inv u := inv_event hp hat.1 (hpc ▸ hc) hl hI hW (hpc ▸ hf)
  have hdiv := post_noDiv hp hg hk hW hat.1 hc hf hu
  rcases post_strict hpost hat.1 hinv hf hu hdiv with hn | ⟨c', t', hn, hr, hat', hinv', hI'⟩ |
    ⟨hn, hd⟩
  · exact absurd (next_none_exit hn) hs
  · have hsucc : PrologueVals.succ Q L g d e = some (some ⟨c', Data.record d e⟩) := by
      simp [PrologueVals.succ, hn]
    have hstops := SiteMachine.stops_of_atD (C := Ref.Prologue.machine Q L g w)
      (fun c => Ref.Prologue.stepAt_all hp c) hat' hinv'
    rcases PrologueVals.dataStep_all (g := g) (w := w) hp d _ hat hinv hc hf hsucc hr hstops
      hat' hinv' with hD | ⟨s, hrs, hub⟩
    · exact .inl ⟨_, t', hsucc, hr, ⟨hat', hD⟩, hinv', hI'⟩
    · have his := tauStar_inv hrs hu
      exact absurd hub (hdiv s hrs his (localUb_div his hub))
  · refine .inr ⟨?_, hd⟩
    change (Ref.Prologue.next Q L g d.c e).map _ = none
    rw [hn]
    rfl

/-! ## The typed invariant at the prologue's entry -/

theorem mem_of_lookup {l : List (Nat × VTag)} {r : Nat} {tg : VTag} (h : l.lookup r = some tg) :
    (r, tg) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    by_cases hr : r = a
    · subst hr
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · simp only [List.lookup, beq_false_of_ne hr] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem tab27 : tab 27 = [(2022, .bits 64), (2021, .bits 64), (526, .bits 32), (2018, .bits 64),
    (464, .bits 32), (528, .bits 32), (2020, .bits 64), (530, .bits 32), (531, .bits 32),
    (532, .bits 32), (529, .bits 32), (463, .bits 32), (462, .bits 32)] := by
  decide +kernel

/-- **The typed invariant at the startup's `.dp` exit** (pc 27), when the Tensor Memory base word
is a 32-bit word. -/
theorem inv_entry {d : Ref.Startup.D} {t : TState} (h : Ref.Startup.AtD Q L g d t)
    (hs : d.site = .enter .dp) (hw : ∃ x, d.w = .bits 32 x) : Inv t := by
  obtain ⟨hpc, -, -, hf, hC, hR⟩ := h
  have h27 : t.pc = 27 := by rw [hpc, hs]; rfl
  rw [Ref.Startup.Regs, hs] at hR
  obtain ⟨hT, hW, -, hD⟩ := hR
  obtain ⟨-, hTid, hSp, hHc, hHr, hPr, hSb, hBt, -, -⟩ := hC
  obtain ⟨-, hSq, -, hCu, hSeq, -, hQ⟩ := hD
  have e1 : Ref.Startup.regTid = 462 := by kernel_rfl
  have e2 : Ref.Startup.regSplits = 532 := by kernel_rfl
  have e3 : Ref.Startup.regHeadCols = 531 := by kernel_rfl
  have e4 : Ref.Startup.regHeadRows = 530 := by kernel_rfl
  have e5 : Ref.Startup.regPageRows = 529 := by kernel_rfl
  have e6 : Ref.Startup.regStrideBt = 528 := by kernel_rfl
  have e7 : Ref.Startup.regBt = 2020 := by kernel_rfl
  have e8 : Ref.Startup.regTmem = 463 := by kernel_rfl
  have e9 : Ref.Startup.regWarp = 464 := by kernel_rfl
  have e10 : Ref.Startup.regStrideQ = 526 := by kernel_rfl
  have e11 : Ref.Startup.regCu = 2022 := by kernel_rfl
  have e12 : Ref.Startup.regSeq = 2021 := by kernel_rfl
  have e13 : Ref.Startup.regQ = 2018 := by kernel_rfl
  obtain ⟨x, hx⟩ := hw
  refine ⟨by omega, by omega, hf, fun r tg hl => ?_⟩
  rw [h27, tab27] at hl
  have hm := mem_of_lookup hl
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, e11 ▸ hCu, _, rfl⟩
  · exact ⟨_, e12 ▸ hSeq, _, rfl⟩
  · exact ⟨_, e10 ▸ hSq, _, rfl⟩
  · exact ⟨_, e13 ▸ hQ, _, rfl⟩
  · exact ⟨_, e9 ▸ hW, _, rfl⟩
  · exact ⟨_, e6 ▸ hSb, _, rfl⟩
  · exact ⟨_, e7 ▸ hBt, _, rfl⟩
  · exact ⟨_, e4 ▸ hHr, _, rfl⟩
  · exact ⟨_, e3 ▸ hHc, _, rfl⟩
  · exact ⟨_, e2 ▸ hSp, _, rfl⟩
  · exact ⟨_, e5 ▸ hPr, _, rfl⟩
  · exact ⟨_, e8 ▸ hx ▸ hT, _, rfl⟩
  · exact ⟨_, e1 ▸ hTid, _, rfl⟩

/-- **The typed invariant at the prologue's first state**, when the Tensor Memory base word is a
32-bit word. -/
theorem inv_init {t : TState} (h : Ref.Prologue.AtD Q L g w Ref.Prologue.init t)
    (hw : ∃ x, w = .bits 32 x) : Inv t := by
  obtain ⟨R0, hpc, -, -, hf, hR, hF, -⟩ := h
  obtain ⟨-, h462, h463, h464, h532, h531, h530, h529, h528, h2020, -, -, -, h526, h2022, h2021,
    -, h2018⟩ := entry_regs (regs := t.regs) hR hF
  obtain ⟨x, rfl⟩ := hw
  have h27 : t.pc = 27 := hpc
  refine ⟨by omega, by omega, hf, fun r tg hl => ?_⟩
  rw [h27, tab27] at hl
  have hm := mem_of_lookup hl
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, h2022, _, rfl⟩
  · exact ⟨_, h2021, _, rfl⟩
  · exact ⟨_, h526, _, rfl⟩
  · exact ⟨_, h2018, _, rfl⟩
  · exact ⟨_, h464, _, rfl⟩
  · exact ⟨_, h528, _, rfl⟩
  · exact ⟨_, h2020, _, rfl⟩
  · exact ⟨_, h530, _, rfl⟩
  · exact ⟨_, h531, _, rfl⟩
  · exact ⟨_, h532, _, rfl⟩
  · exact ⟨_, h529, _, rfl⟩
  · exact ⟨_, h463, _, rfl⟩
  · exact ⟨_, h462, _, rfl⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueStrict

end

end
