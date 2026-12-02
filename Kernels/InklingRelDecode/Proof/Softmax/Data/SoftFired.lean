-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Staged.DataStart
public import Kernels.InklingRelDecode.Proof.Common.Staged.LateThread
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5

/-! ## Softmax.Data.SoftFired -/

section

/-! # The native value state at a softmax event

`soft_fired5`: the state of the native value thread `lateThread` at an event of the softmax
code, with the native facts (`softValEx`) of the state that performs it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

variable {Q : Params} {L : Launch} {g : Nat}

/-- The two names of a site's pc agree. -/
public theorem site_pc_eq (s : Site) : Ref.Softmax.Site.pc s = s.pc := by
  cases s <;> rfl

/-- The address atoms at the state that performs a softmax event at `pc`. -/
public theorem adr_at {ent : Entry} {y : D} {t : TState} {pc : Nat}
    (ht : (softValEx ent L g).AtD y t) (hpc : y.c.site.pc = pc) :
    ∀ a ∈ Ref.SoftmaxVals.adAt pc, a.holds ent L g t.regs := by
  intro a ha
  exact softVal_adr ht a (by rw [site_pc_eq, hpc]; exact ha)

open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax in
/-- **The native value state at a softmax event**: the value state `y` of the lane, its native
facts at the state `t` that performs the event, and the clean stop of `t`. -/
public theorem soft_fired5 {m : Mem0} {X : Execution} {k : Nat} {ev : Event}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (get : X.get (g, k) = some ev) (clean : ∀ f, ev.kind ≠ .ub f)
    (lo : 574 < ev.pc) (hi : ev.pc < 2331) :
    ∃ (w : Value) (ent : Control.Entry) (y : Data.D) (n : Cls → Nat) (t : TState) (ins : Instr)
      (o : Option TState),
      V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent y.c n)) ∧
      Control.Inv ent (g % L.block) y.c ∧ V5.Frame.stateAt (lateThread Q L) X g k =
        some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl y⟩⟩, n)) ∧
      y.c.site.pc = ev.pc ∧ (softValEx ent L g).AtD y t ∧ kernel.code[ev.pc]? = some ins ∧
      Fires ev.pc (eventTmpl Assumptions.all L g t ins.op) ev o ∧ RunStop L g t := by
  obtain ⟨w, ent, d, n, hsc, hinv, atpc⟩ := at_site_inv hp hX get clean lo hi
  obtain ⟨y, rfl, hs⟩ := lateSoft_of_control hsc
  obtain ⟨t, ins, o, ht, -, hc, fire⟩ :=
    Frame5.fired_siteU (fun g h => lateThread_sound hp h) hX get hs clean
  change (softValEx ent L g).AtD y t at ht
  change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hc
  change Fires (Ref.Softmax.Site.pc y.c.site) (eventTmpl Assumptions.all L g t ins.op) _ o at fire
  obtain ⟨⟨R, hin, -, ⟨ha, -⟩, -⟩, -⟩ := id ht
  obtain ⟨ins', hc', hl, hg⟩ := (stepAt' hin.1 y.c).site hinv
  change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins' at hc'
  obtain rfl := Option.some.inj (hc'.symm.trans hc)
  have hgh := guardOk_sound ha hg
  have hpc : t.pc = Ref.Softmax.Site.pc y.c.site := atD_pc ha
  have hft : t.fault = none := atD_fault ha
  have hout : out kernel Assumptions.all L g t = .ev (eventTmpl Assumptions.all L g t ins'.op) := by
    simp [out, hft, hpc, hc, hgh, hl]
  have h7 : Ref.Softmax.Site.pc y.c.site = ev.pc := (EventFrame.fires_source_pc fire).symm
  refine ⟨w, ent, y, n, t, ins', o, hsc, hinv, hs, atpc.symm, ht, h7 ▸ hc, h7 ▸ fire, ⟨_, hout⟩,
    fun f h => ?_⟩
  rw [hout] at h
  rw [Out.ev.inj h] at fire
  obtain ⟨rfl, -⟩ := fire
  exact clean f rfl

/-- **The native facts at a softmax event** of a followed control state. -/
public theorem softmax_fired5 {m : Mem0} {X : Execution} {k : Nat} {ev : Event} {w : Value}
    {ent : Entry} {d : Control.D} {n : Cls → Nat} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some ev)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n)))
    (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ (y : D) (t : TState) (ins : Instr) (u : Option TState), y.c = d ∧
      (softValEx ent L g).AtD y t ∧ kernel.code[d.site.pc]? = some ins ∧
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u := by
  obtain ⟨y, rfl, hsL⟩ := lateSoft_of_control hs
  obtain ⟨t, ins, u, ht, -, hc, fire⟩ :=
    Frame5.fired_siteU (fun g h => lateThread_sound hp h) hX he hsL hu
  change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hc
  change Fires (Ref.Softmax.Site.pc y.c.site) _ ev u at fire
  rw [site_pc_eq] at hc fire
  exact ⟨y, t, ins, u, rfl, ht, hc, fire⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
