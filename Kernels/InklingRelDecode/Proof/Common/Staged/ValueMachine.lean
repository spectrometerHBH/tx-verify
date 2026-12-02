-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Common.ControlRoles
import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5
public import Kernels.InklingRelDecode.Proof.Ref.PrologueVals
import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsAdr
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrRun
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Der
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Exp
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Sum
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5WordsSteps

/-! ## Common.ValueMachine5 -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (Stops)
open PTX PTX.V5

noncomputable section

/-- The bias inputs handed to the softmax by the prologue. -/
structure SoftEntryValues (e : Softmax.Control.Entry) (R : Nat → Option Value) : Prop where
  prior : R 482 = some e.prior
  quotient : R 484 = some (.bits 32 (Ref.Prologue.div128 (Ref.Prologue.word e.prior)))
  blocks : R 483 = some (.bits 32 (Ref.Prologue.shru
    (Ref.Prologue.positive (Ref.Prologue.addi (Ref.Prologue.word e.prior) (-1023))) 7))
  zeroHalf : R 199 = some (.bits 16 0)

private def softEntryRegCheck (ins : Instr) (pc : Nat) : Bool :=
  if (574 ≤ pc ∧ pc < 2332) ∨ (2560 ≤ pc ∧ pc < 2566) then
    (Ref.Softmax.writesOf ins.op).all fun r => !([482, 484, 483, 199].contains r)
  else true

private theorem softEntryReg_keep {r : Nat} (hr : r ∈ [482, 484, 483, 199]) :
    r ∉ Ref.Softmax.softmaxWrites := by
  intro hw
  obtain ⟨pc, hpc, hm⟩ := List.mem_flatMap.mp hw
  have hzone : (574 ≤ pc ∧ pc < 2332) ∨ (2560 ≤ pc ∧ pc < 2566) := by
    simpa [Ref.Softmax.regionPcs, List.mem_range'_1] using hpc
  cases hc : kernel.code[pc]? with
  | none => simp [Ref.Softmax.instrAt, hc, Ref.Softmax.writesOf, Proof.writesRegs] at hm
  | some ins =>
    have cert : (kernel.code.zipIdx.all fun p => softEntryRegCheck p.1 p.2) = true := by
      decide +kernel
    have hin : (ins, pc) ∈ kernel.code.zipIdx := by
      apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
      exact ⟨Nat.zero_le _, by simpa using hc⟩
    have hcheck := List.all_eq_true.mp cert (ins, pc) hin
    simp only [softEntryRegCheck, hzone, ↓reduceIte] at hcheck
    simp only [Ref.Softmax.instrAt, hc, Option.getD_some] at hm
    have hno := List.all_eq_true.mp hcheck r hm
    simp [hr] at hno

private theorem softEntryValues_frame {e : Softmax.Control.Entry} {R : Nat → Option Value}
    {t : TState} (hf : Ref.Softmax.Frame R t) :
    SoftEntryValues e t.regs ↔ SoftEntryValues e R := by
  have keep : ∀ r ∈ [482, 484, 483, 199], t.regs r = R r :=
    fun r h => hf r (softEntryReg_keep h)
  constructor <;> intro h <;> constructor
  · exact (keep 482 (by simp)).symm.trans h.prior
  · exact (keep 484 (by simp)).symm.trans h.quotient
  · exact (keep 483 (by simp)).symm.trans h.blocks
  · exact (keep 199 (by simp)).symm.trans h.zeroHalf
  · exact (keep 482 (by simp)).trans h.prior
  · exact (keep 484 (by simp)).trans h.quotient
  · exact (keep 483 (by simp)).trans h.blocks
  · exact (keep 199 (by simp)).trans h.zeroHalf

/-- The facts of a softmax value state but the first window's snapshot: the register file at
the prologue hand-off hidden. -/
@[expose] def SoftValAt0 (e : Softmax.Control.Entry) (L : Launch) (g : Nat)
    (d : Softmax.Data.D) (t : TState) : Prop :=
  ∃ R, SoftIn e L g R ∧ SoftEntryValues e R ∧
    (Ref.SoftmaxVals.machine e L g R).AtD d t ∧ Ref.SoftmaxVals.ScorePairs d t.regs ∧
    Ref.SoftmaxVals.SumAt d t.regs ∧ Ref.SoftmaxVals.WordsAt d t.regs ∧
    Ref.SoftmaxVals.DerAt e L g d t.regs ∧ Ref.SoftmaxVals.BlkAt e d t.regs ∧
    Ref.SoftmaxVals.AdrAt e L g d t.regs

/-- **The first window's snapshot**: a state at the shuffle of pc 1838 is a local run from the
event of the wait of the score load (pc 1298) of a value state with its facts. -/
@[expose] def W1At (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (t : TState) : Prop :=
  d.c.site = .shfl5 → ∃ (d0 : Softmax.Data.D) (s : TState) (ev : Event) (u : TState)
    (ins : Instr), d0.c.site = .waitLd ∧ SoftValAt0 e L g d0 s ∧ kernel.code[1298]? = some ins ∧
    Fires 1298 (eventTmpl Assumptions.all L g s ins.op) ev (some u) ∧
    Softmax.Data.succ e L g d0 ev = some (some d) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t

/-- A state that stops without undefined behaviour. -/
@[expose] def RunStop (L : Launch) (g : Nat) (t : TState) : Prop :=
  Stops kernel Assumptions.all L g t ∧ ∀ f, out kernel Assumptions.all L g t ≠ .ev (.ub f)

/-- **The exponent window's snapshot**: a state at the shuffle of pc 2234 is a local run from
the event of the shuffle of pc 1838 of a value state with its facts and its first window's
snapshot. -/
@[expose] def XWin (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d1 : Softmax.Data.D)
    (t1 : TState) : Prop :=
  ∃ (d0 : Softmax.Data.D) (s : TState) (ev : Event) (u : TState) (ins : Instr),
    d0.c.site = .shfl5 ∧ SoftValAt0 e L g d0 s ∧ W1At e L g d0 s ∧
    kernel.code[1838]? = some ins ∧
    Fires 1838 (eventTmpl Assumptions.all L g s ins.op) ev (some u) ∧
    Softmax.Data.succ e L g d0 ev = some (some d1) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1

/-- **A state of the round**: a window's snapshot whose input words are the state's and whose
exponentials the state holds; the snapshot is the state itself or stops cleanly. -/
@[expose] def XRound (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (t : TState) : Prop :=
  ∃ (d1 : Softmax.Data.D) (t1 : TState), XWin e L g d1 t1 ∧
    Softmax.Data.xKey d = Softmax.Data.xKey d1 ∧
    (∀ r ∈ Softmax.Data.xKeys5, t.regs r = t1.regs r) ∧
    ((d.c.site = .shfl6 ∧ t1 = t) ∨ RunStop L g t1)

/-- **The pack's snapshot**: a state at the barrier of pc 999 is a local run from the event of
a state of the round with its facts. -/
@[expose] def XBar (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (t : TState) : Prop :=
  ∃ (dr : Softmax.Data.D) (tr : TState) (ev : Event) (u : TState) (ins : Instr),
    Softmax.Data.inRound dr.c.site = true ∧ SoftValAt0 e L g dr tr ∧ XRound e L g dr tr ∧
    kernel.code[Ref.Softmax.Site.pc dr.c.site]? = some ins ∧
    Fires (Ref.Softmax.Site.pc dr.c.site) (eventTmpl Assumptions.all L g tr ins.op) ev (some u) ∧
    Softmax.Data.succ e L g dr ev = some (some d) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t

/-- A state that is a local run from the event of a value state `d0` with the facts `P`. -/
@[expose] def PrevRun (P : Softmax.Data.D → TState → Prop) (e : Softmax.Control.Entry)
    (L : Launch) (g : Nat) (d : Softmax.Data.D) (t : TState) : Prop :=
  ∃ (d0 : Softmax.Data.D) (s : TState) (ev : Event) (u : TState) (ins : Instr), P d0 s ∧
    kernel.code[Ref.Softmax.Site.pc d0.c.site]? = some ins ∧
    Fires (Ref.Softmax.Site.pc d0.c.site) (eventTmpl Assumptions.all L g s ins.op) ev (some u) ∧
    Softmax.Data.succ e L g d0 ev = some (some d) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t

/-- The sites after a reduction shuffle or the scratch load, whose words the event carried. -/
@[expose] def heldSite : Softmax.Site → Bool
  | .shfl8 | .shfl9 | .shfl10 | .store10 | .shfl11 => true
  | _ => false

/-- **The reduction's snapshots**: a state after a reduction shuffle or the scratch load is a
local run from the event of its predecessor, and the second decision shuffle's predecessor has
its own snapshot. -/
@[expose] def HeldAt (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (t : TState) : Prop :=
  (heldSite d.c.site = true → PrevRun (SoftValAt0 e L g) e L g d t) ∧
  (d.c.site = .shfl12 → PrevRun (fun d0 s => SoftValAt0 e L g d0 s ∧
    (heldSite d0.c.site = true → PrevRun (SoftValAt0 e L g) e L g d0 s)) e L g d t)

/-- **The exponent window's and the pack's snapshots** at the sites of the round, the barrier of
pc 999 and the store of pc 1009 (a local run from the barrier's event), and the reduction's. -/
@[expose] def XAt (e : Softmax.Control.Entry) (L : Launch) (g : Nat) (d : Softmax.Data.D)
    (t : TState) : Prop :=
  (Softmax.Data.inRound d.c.site = true → XRound e L g d t) ∧
  (d.c.site = .bar20 → XBar e L g d t) ∧
  (d.c.site = .tmemSt → ∃ (d2 : Softmax.Data.D) (t2 : TState) (ev : Event) (u : TState)
    (ins : Instr), d2.c.site = .bar20 ∧ SoftValAt0 e L g d2 t2 ∧ XBar e L g d2 t2 ∧
    kernel.code[999]? = some ins ∧
    Fires 999 (eventTmpl Assumptions.all L g t2 ins.op) ev (some u) ∧
    Softmax.Data.succ e L g d2 ev = some (some d) ∧
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) ∧
  HeldAt e L g d t

/-- The softmax value machine with the register file at the prologue hand-off hidden. -/
@[expose, reducible] def softValEx (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := Softmax.Data.D
  init := {}
  pc d := (softEx e L g).pc d.c
  sub d := (softEx e L g).sub d.c
  acc d := (softEx e L g).acc d.c
  AtD d t := SoftValAt0 e L g d t ∧ W1At e L g d t ∧ XAt e L g d t
  atD_pc h := by
    obtain ⟨⟨_, _, _, h, -⟩, -⟩ := h
    exact Ref.Softmax.atD_pc h.1
  atD_fault h := by
    obtain ⟨⟨_, _, _, h, -⟩, -⟩ := h
    exact Ref.Softmax.atD_fault h.1
  guardOk d := (softEx e L g).guardOk d.c
  guardOk_sound h hg := by
    obtain ⟨⟨_, _, _, h, -⟩, -⟩ := h
    exact Ref.Softmax.guardOk_sound h.1 hg
  inv d := (softEx e L g).inv d.c
  next := Softmax.Data.succ e L g

theorem softVal_dataAt {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    Ref.SoftmaxVals.DataAt L d t := by
  obtain ⟨⟨_, _, _, ⟨_, hdata⟩, -⟩, -⟩ := h
  exact hdata

theorem softVal_entryValues {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    SoftEntryValues e t.regs := by
  obtain ⟨⟨_, _, hR, ⟨ha, _⟩, -⟩, -⟩ := h
  exact (softEntryValues_frame ha.2.2.2.2.1).mpr hR

theorem softVal_words {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    Ref.SoftmaxVals.WordsAt d t.regs := by
  obtain ⟨⟨_, _, _, _, _, _, hw, _⟩, -⟩ := h
  exact hw

theorem softVal_sum {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    Ref.SoftmaxVals.SumAt d t.regs := by
  obtain ⟨⟨_, _, _, _, _, hs, _⟩, -⟩ := h
  exact hs

theorem softVal_der {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    Ref.SoftmaxVals.DerAt e L g d t.regs := by
  obtain ⟨⟨_, _, _, _, _, _, _, hd, -⟩, -⟩ := h
  exact hd

theorem softVal_adr {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    ∀ a ∈ Ref.SoftmaxVals.adAt (Ref.Softmax.Site.pc d.c.site), a.holds e L g t.regs := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, hd⟩, -⟩ := h
  exact hd

theorem softVal_blk {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    ∀ a ∈ Ref.SoftmaxVals.bkAt (Ref.Softmax.Site.pc d.c.site), a.holds e t.regs := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, hb, _⟩, -⟩ := h
  exact hb

theorem softVal_at0 {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) : SoftValAt0 e L g d t :=
  h.1

theorem softValAt0_entryValues {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : SoftValAt0 e L g d t) : SoftEntryValues e t.regs := by
  obtain ⟨_, _, hR, ⟨ha, _⟩, -⟩ := h
  exact (softEntryValues_frame ha.2.2.2.2.1).mpr hR

/-- The round's key column at the wait of the score load. -/
theorem softValAt0_1912 {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (hs : d.c.site = .waitLd) (h : SoftValAt0 e L g d t) :
    t.regs 1912 = some (Ref.Softmax.u32 ((e.split + d.c.i * e.splits) * 128)) := by
  obtain ⟨_, _, _, ⟨hA, _⟩, _, _, _, _, hB, -⟩ := h
  have hC := hA.2.2.2.2.2.1
  simp only [Ref.Softmax.Ctl, hs] at hC
  obtain ⟨-, ⟨-, -, -, hN, -, -⟩, -, -⟩ := hC
  rw [show Ref.Softmax.rN = 1913 by kernel_rfl] at hN
  exact Ref.SoftmaxVals.blk_waitLd hs hB hN

theorem softVal_w1 {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) : W1At e L g d t :=
  h.2.1

theorem softVal_x {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) : XAt e L g d t :=
  h.2.2

theorem softVal_plain {e : Softmax.Control.Entry} {L : Launch} {g : Nat}
    {d : Softmax.Data.D} {t : TState} (h : (softValEx e L g).AtD d t) :
    t.sub = 0 ∧ t.acc = [] ∧ t.fault = none := by
  obtain ⟨⟨_, _, _, ⟨ha, _⟩, _⟩, -⟩ := h
  exact ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩

/-- The softmax value machine followed by the epilogue. -/
@[expose, reducible] def softValCode5 (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (softValEx e L g)
    (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g)
    (fun d => epiExit5 d.c)

/-- The native V5 data-role value machine. -/
@[expose, reducible] def dataValCode5 (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (Ref.PrologueVals.machine Q L g w) (fun e => softValCode5 e L g)
    (fun d => dataExit5 Q L g w d.c)

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-- The first window's snapshot after a step: the wait of the score load establishes it. -/
theorem w1At_step {e : Softmax.Control.Entry} {d d' : Softmax.Data.D} {t u t' : TState}
    {ev : Event} {ins : Instr} (hat : SoftValAt0 e L g d t)
    (hc : kernel.code[(softValEx e L g).pc d]? = some ins)
    (hf : Fires ((softValEx e L g).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u))
    (hn : Softmax.Data.succ e L g d ev = some (some d'))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') : W1At e L g d' t' := by
  intro h5
  obtain ⟨c', hnc, rfl⟩ := Ref.SoftmaxVals.succ_inv hn
  have hs : d.c.site = .waitLd := Ref.SoftmaxVals.next_shfl5 hnc h5
  have hpc : (softValEx e L g).pc d = 1298 := by
    show Ref.Softmax.Site.pc d.c.site = 1298
    rw [hs]
    rfl
  rw [hpc] at hc hf
  exact ⟨d, t, ev, u, ins, hs, hat, hc, hf, hn, hr⟩

/-- The exponent window's and the pack's snapshots after a step. -/
theorem xAt_step {e : Softmax.Control.Entry} {R0 : Nat → Option Value} {d d' : Softmax.Data.D}
    {t u t' : TState} {ev : Event} {ins : Instr} (hat : SoftValAt0 e L g d t)
    (hw : W1At e L g d t) (hx : XAt e L g d t)
    (hc : kernel.code[(softValEx e L g).pc d]? = some ins)
    (hf : Fires ((softValEx e L g).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u))
    (hn : Softmax.Data.succ e L g d ev = some (some d'))
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (ha' : Ref.Softmax.AtD e L g R0 d'.c t') : XAt e L g d' t' := by
  obtain ⟨c', hnc, rfl⟩ := Ref.SoftmaxVals.succ_inv hn
  have hp := Ref.SoftmaxVals.next_xPred hnc
  simp only [Ref.SoftmaxVals.xPred, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hp
  obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
  change kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins at hc
  change Fires (Ref.Softmax.Site.pc d.c.site) _ ev (some u) at hf
  obtain ⟨R, -, -, ⟨⟨hpc, -, -, hft, -⟩, -⟩, -⟩ := id hat
  refine ⟨fun hr' => ?_, fun hb => ?_, fun hm => ?_, ?_⟩
  · rcases hp1 with (h | h) | h
    · simp [hr'] at h
    · have hpc' : Ref.Softmax.Site.pc d.c.site = 1838 := by rw [h]; rfl
      rw [hpc'] at hc hf
      refine ⟨_, t', ⟨d, t, ev, u, ins, h, hat, hw, hc, hf, hn, hr⟩, rfl, fun _ _ => rfl,
        .inl ⟨?_, rfl⟩⟩
      simp only [Proof.Softmax.Control.next, h, Option.some.injEq] at hnc
      subst hnc
      rfl
    · obtain ⟨d1, t1, hW, hk, hfr, hst⟩ := hx.1 h
      obtain ⟨R, -, -, ⟨hA, -⟩, -⟩ := id hat
      refine ⟨d1, t1, hW, (Ref.SoftmaxVals.xKey_step h hn hr').trans hk,
        fun r hr2 => (Ref.SoftmaxVals.x_frame h hA hc hf hr ha'.2.2.2.1 r hr2).trans (hfr r hr2),
        .inr ?_⟩
      rcases hst with ⟨h6, rfl⟩ | hst
      · have hpc' : Ref.Softmax.Site.pc d.c.site = 2234 := by rw [h6]; rfl
        rw [hpc'] at hc hf
        exact Ref.SoftmaxVals.fired_stop (by decide +kernel) (hpc.trans hpc') hft hc hf
      · exact hst
  · have h := hp2.resolve_left (fun h' => h' hb)
    exact ⟨d, t, ev, u, ins, h, hat, hx.1 h, hc, hf, hn, hr⟩
  · have h := hp3.resolve_left (fun h' => h' hm)
    have hpc' : Ref.Softmax.Site.pc d.c.site = 999 := by rw [h]; rfl
    rw [hpc'] at hc hf
    exact ⟨d, t, ev, u, ins, h, hat, hx.2.1 h, hc, hf, hn, hr⟩
  · exact ⟨fun _ => ⟨d, t, ev, u, ins, hat, hc, hf, hn, hr⟩,
      fun _ => ⟨d, t, ev, u, ins, ⟨hat, hx.2.2.2.1⟩, hc, hf, hn, hr⟩⟩

theorem softValEx_stepAt {e : Softmax.Control.Entry} {d : Softmax.Data.D}
    (hS : ∀ R0, Ref.Softmax.EntryRegs e L g R0 →
      ∀ d, (Ref.SoftmaxVals.machine e L g R0).StepAt d) :
    (softValEx e L g).StepAt d := by
  refine ⟨fun hi => ?_, ?_⟩
  · exact (softEx_stepAt (d := d.c) (e := e) (L := L) (g := g)
      (fun _ h => Ref.Softmax.stepAt' h d.c)).site hi
  · rintro t ev u ins ⟨hat0, hw0, hx0⟩ hi hc hf
    obtain ⟨R0, hin, hentry, ha, _, hsum, hwords, hder, hblk, hadr⟩ := id hat0
    have hval := (softEntryValues_frame ha.1.2.2.2.2.1).mpr hentry
    have h199 : t.regs 199 = some Softmax.Data.dflt := hval.zeroHalf
    rcases (hS R0 hin.1 d).step ins ha hi hc hf with
      (hn | ⟨d', t', hn, hr, hg⟩) | ⟨hn, hd'⟩
    · exact .inl (.inl hn)
    · rcases Ref.SoftmaxVals.scorePairs_step d ins ha hi hc hf hn with hPairs | hDead
      · rcases Ref.SoftmaxVals.derStep d ins ha hi hin.1 hval.prior hder hc hf hn with
          hDer | hDead
        · rcases Ref.SoftmaxVals.blkStep d ins ha hi hin.1 hblk hc hf hn with hBlk | hDead
          swap
          · obtain ⟨x, f, hrun, hUb⟩ := hDead
            exact .inl (.inr ⟨d', x, hn, hrun, .inr ⟨f, hUb⟩⟩)
          rcases Ref.SoftmaxVals.adrStep d ins ha hi hin.1 hadr hc hf hn with hAdr | hDead
          swap
          · obtain ⟨x, f, hrun, hUb⟩ := hDead
            exact .inl (.inr ⟨d', x, hn, hrun, .inr ⟨f, hUb⟩⟩)
          have hs := SiteMachine.out_eq_steps (hS R0 hin.1) hg
          have hPair := hPairs t' hr ⟨_, hs⟩
          refine .inl (.inr ⟨d', t', hn, hr, ?_⟩)
          rcases hg with ⟨ha', hi'⟩ | hUb
          · exact .inl ⟨⟨⟨R0, hin, hentry, ha', hPair,
              Ref.SoftmaxVals.sumStep d ins ha hsum hc hf hn hr ha',
              Ref.SoftmaxVals.wordsStep d ins ha hwords h199 hc hf hn hr ha',
              hDer t' hr ⟨_, hs⟩, hBlk t' hr ⟨_, hs⟩, hAdr t' hr ⟨_, hs⟩⟩,
              w1At_step hat0 hc hf hn hr,
              xAt_step hat0 hw0 hx0 hc hf hn hr ha'.1⟩, hi'⟩
          · exact .inr hUb
        · obtain ⟨x, f, hrun, hUb⟩ := hDead
          exact .inl (.inr ⟨d', x, hn, hrun, .inr ⟨f, hUb⟩⟩)
      · obtain ⟨x, f, hrun, hUb⟩ := hDead
        exact .inl (.inr ⟨d', x, hn, hrun, .inr ⟨f, hUb⟩⟩)
    · exact .inr ⟨hn, hd'⟩

theorem softVal_handoff5 {e : Softmax.Control.Entry} :
    SiteMachine.Handoff (softValEx e L g)
      (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g)
      (fun d => epiExit5 d.c) := by
  rintro d i t hx ⟨⟨R0, hin, -, ⟨ha, _⟩, -⟩, -⟩ hi
  exact soft_handoff5 d.c i t hx ⟨R0, hin, ha⟩ hi

/-- The hand-off inputs of the row pointer the prologue computes. -/
private theorem entry_inp {c : Prologue.Control.D} {t : TState} {R0p : Nat → Option Value}
    (hEp : Ref.Prologue.Entry Q L g w R0p) (hFp : Ref.Prologue.Frame R0p t)
    (hReq : Ref.Prologue.Request Q L g c t) :
    t.regs 527 = some (V5.Core.b32 (dataEntry5 Q L g w c).stride) ∧
      t.regs 2019 = some (V5.Core.b64 (dataEntry5 Q L g w c).rel) ∧
      t.regs 485 = some (V5.Core.b32 (dataEntry5 Q L g w c).biasOffset) := by
  obtain ⟨-, -, -, -, -, hoff, -⟩ := hReq
  refine ⟨?_, ?_, ?_⟩
  · exact (hFp 527 (by decide +kernel)).trans hEp.strideRel
  · exact (hFp 2019 (by decide +kernel)).trans hEp.rel
  · rw [show Ref.Prologue.regBiasOff = 485 by kernel_rfl] at hoff
    rw [hoff]
    simp only [dataEntry5, V5.Core.b32, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem dataVal_handoff5 (hp : Pre Q L m) (hg : g < L.threads) :
    SiteMachine.Handoff (Ref.PrologueVals.machine Q L g w) (fun e => softValCode5 e L g)
      (fun d => dataExit5 Q L g w d.c) := by
  intro d e t hx ha hi
  obtain ⟨hs, hinv⟩ := data_handoff5 (w := w) hp hg d.c e t hx ha.1 hi
  have hscale : t.regs 525 = some (Softmax.Data.scaleVal L) :=
    Ref.PrologueVals.scale_at ha
  have hdata : Ref.SoftmaxVals.DataAt L ({} : Softmax.Data.D) t := by
    intro p h
    obtain rfl : p = Softmax.Data.entryFact L := List.mem_singleton.mp h
    exact hscale
  have hAt : Ref.Prologue.AtD Q L g w d.c t := ha.1
  have ⟨hs', he⟩ : d.c.site = .exit ∧ e = dataEntry5 Q L g w d.c := by
    change dataExit5 Q L g w d.c = some e at hx
    unfold dataExit5 at hx
    split at hx
    · exact ⟨by assumption, (Option.some.inj hx).symm⟩
    · cases hx
  obtain ⟨R0p, -, -, -, -, hEp, hFp, hRegs⟩ := hAt
  simp only [Ref.Prologue.Regs, hs'] at hRegs
  obtain ⟨-, hReq, -, hPre, hTail⟩ := hRegs.1
  obtain ⟨-, -, hprior, hblocks, hquot, -⟩ := id hReq
  have h1912 := hPre.2.2.1
  rw [show Ref.Prologue.regSplit128 = 1912 by kernel_rfl] at h1912
  have hz := hTail.2.2.2.2
  rw [show Ref.Prologue.regPrior = 482 by kernel_rfl] at hprior
  rw [show Ref.Prologue.regNbias = 483 by kernel_rfl] at hblocks
  rw [show Ref.Prologue.regPast7 = 484 by kernel_rfl] at hquot
  rw [show Ref.Prologue.regZero16 = 199 by kernel_rfl] at hz
  have hValues : SoftEntryValues e t.regs := by
    subst e
    exact ⟨hprior, hquot, hblocks, hz⟩
  obtain ⟨R, hin, ha'⟩ := hs
  have hInit := (softEntryValues_frame ha'.2.2.2.2.1).mp hValues
  obtain ⟨h462, -, h478, -, -, -, h532, h490, -⟩ := Ref.Softmax.input_regs hin.1 ha'.2.2.2.2.1
  have hBlk : Ref.SoftmaxVals.BlkAt e ({} : Softmax.Data.D) t.regs := by
    intro a ha
    simp only [show Ref.Softmax.Site.pc ({} : Softmax.Data.D).c.site = 574 from rfl,
      show Ref.SoftmaxVals.bkAt 574 = [.k0] from rfl, List.mem_singleton] at ha
    subst ha
    refine ⟨h478, h532, ?_⟩
    subst e
    exact h1912
  have hAdr : Ref.SoftmaxVals.AdrAt e L g ({} : Softmax.Data.D) t.regs := by
    have hfr := ha'.2.2.2.2.1
    obtain ⟨h527, h2019, h485⟩ := entry_inp hEp hFp hReq
    have h610 : t.regs 610 = some e.firstWord := by
      rw [hfr 610 Ref.SoftmaxVals.first_fresh]
      have h := hin.2.first
      rwa [show Ref.Epilogue.rFirst = 610 by kernel_rfl] at h
    refine Ref.SoftmaxVals.adr_entry ?_ h610 hinv.1.entry.firstBits (by rw [he]; exact h527)
      (by rw [he]; exact h2019) (by rw [he]; exact h485)
      h490 h532 ⟨_, h1912⟩
    have h666 : t.regs 666 = some (Ref.Softmax.u32 L.sharedBase) :=
      (ha'.2.2.2.2.1 666 Ref.Softmax.smem_fresh).trans hin.1.smem
    have h792 : t.regs 792 = some (Ref.Softmax.u32 (L.sharedBase + 212992)) := by
      have h := hRegs.2
      unfold Ref.Prologue.Final at h
      rw [show Ref.Prologue.regFinal = 792 by kernel_rfl] at h
      exact h
    exact ⟨by rw [hp.block]; exact Nat.mod_lt _ (by norm_num), h462, h666, h792⟩
  exact ⟨⟨⟨R, hin, hInit, ⟨ha', hdata⟩, (fun h => by cases h), (fun _ h => by cases h),
    fun _ h => by simp [Softmax.Data.wF, Softmax.Data.wFS, Softmax.Data.wP, Softmax.Data.wN,
      Softmax.Data.wordF] at h, trivial, hBlk, hAdr⟩, (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
    (fun h => by cases h), (fun h => by cases h)⟩, hinv⟩

/-- The data-role step obligations from the softmax's value-computing steps. -/
theorem dataVal_steps5 (hp : Pre Q L m) (hg : g < L.threads)
    (hSoft : ∀ e R0, Ref.Softmax.EntryRegs e L g R0 →
      ∀ d, (Ref.SoftmaxVals.machine e L g R0).StepAt d) :
    ∀ d, (dataValCode5 Q L g w).StepAt d :=
  SiteMachine.branch_steps (fun d _ => Ref.PrologueVals.stepAt_all hp d)
    (fun e => SiteMachine.branch_steps
      (fun d _ => softValEx_stepAt (d := d) (hSoft e))
      (fun _ d => Ref.Epilogue.stepAt hp d) softVal_handoff5)
    (dataVal_handoff5 hp hg)

/-- Drop the values recorded by the softmax. -/
@[expose] def softValErase5 (e : Softmax.Control.Entry) (L : Launch) (g : Nat) :
    (softValCode5 e L g).D → (softCode5 e L g).D
  | .inl d => .inl d.c
  | .inr d => .inr d

/-- Drop the values recorded by the prologue and softmax. -/
@[expose] def dataValErase5 (Q : Params) (L : Launch) (g : Nat) (w : Value) :
    (dataValCode5 Q L g w).D → (dataCode5 Q L g w).D
  | .inl d => .inl d.c
  | .inr ⟨e, d⟩ => .inr ⟨e, softValErase5 e L g d⟩

theorem softValNext5 {e : Softmax.Control.Entry} (d : (softValCode5 e L g).D) (ev : Event) :
    ((softValCode5 e L g).next d ev).map (Option.map (softValErase5 e L g)) =
      (softCode5 e L g).next (softValErase5 e L g d) ev := by
  rcases d with d | ⟨i, d⟩
  · change ((Softmax.Data.succ e L g d ev).map _).map _ =
      (Softmax.Control.next e L g d.c ev).map _
    unfold Softmax.Data.succ
    rcases Softmax.Control.next e L g d.c ev with _ | _ | c
    · rfl
    · rfl
    · simp only [Option.map_some]
      unfold SiteMachine.enter
      dsimp only
      cases epiExit5 c <;> rfl
  · change (((Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g).next d ev).map _).map _ =
      ((Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g).next d ev).map _
    rcases (Ref.Epilogue.machine (epiEntry5 e (g % L.block)) L g).next d ev with _ | _ | d' <;>
      rfl

theorem dataValNext5 (d : (dataValCode5 Q L g w).D) (ev : Event) :
    ((dataValCode5 Q L g w).next d ev).map (Option.map (dataValErase5 Q L g w)) =
      (dataCode5 Q L g w).next (dataValErase5 Q L g w d) ev := by
  rcases d with d | ⟨e, d⟩
  · change ((Ref.PrologueVals.succ Q L g d ev).map _).map _ =
      (Ref.Prologue.next Q L g d.c ev).map _
    unfold Ref.PrologueVals.succ
    rcases Ref.Prologue.next Q L g d.c ev with _ | _ | c
    · rfl
    · rfl
    · simp only [Option.map_some]
      unfold SiteMachine.enter
      dsimp only
      cases dataExit5 Q L g w c <;> rfl
  · have h := softValNext5 d ev
    change (((softValCode5 e L g).next d ev).map _).map _ =
      ((softCode5 e L g).next (softValErase5 e L g d) ev).map _
    rw [← h]
    rcases (softValCode5 e L g).next d ev with _ | _ | d' <;> rfl

theorem dataVal_init5 :
    dataValErase5 Q L g w (dataValCode5 Q L g w).init = (dataCode5 Q L g w).init := by
  rfl

/-- The startup hands off both the prologue entry registers and the scale parameter. -/
theorem dataVal_enter5 (hp : Pre Q L m) {tm : Nat} {x : BitVec 64} {t : TState}
    (h : Ref.Startup.AtD Q L g ⟨.enter .dp, tm, x, w⟩ t) :
    (dataValCode5 Q L g w).AtD (dataValCode5 Q L g w).init t ∧
      (dataValCode5 Q L g w).inv (dataValCode5 Q L g w).init := by
  obtain ⟨⟨R0, hpc, hsub, hacc, hf, hE, hF, -⟩, hi⟩ := data_enter5 h
  have h525 : t.regs 525 = some (Prologue.Data.scaleVal L) := by
    have hparams : Ref.Startup.DpParams Q L t := h.2.2.2.2.2.2.2.2
    have hscale := hparams.2.2.1
    rw [show Ref.Startup.regScale = 525 by kernel_rfl] at hscale
    exact hscale
  exact ⟨Ref.PrologueVals.atD_init hp hpc hsub hacc hf hE hF h525, hi⟩

/-- The native data and dispatch slots of the value thread. -/
@[expose, reducible] def valueRole5 (Q : Params) (L : Launch) (g : Nat) (r : Role) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  match r with
  | .prologue w => dataValCode5 Q L g w
  | .dispatch w x => workerCode5 Q L g w x

end

end PTX.Kernels.InklingRelDecode.Proof

end
end
