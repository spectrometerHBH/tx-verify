-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Softmax.Data.SoftFired

/-! ## Common.SoftmaxEvent -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

private theorem softmax_ref_at {Q L X g k w ent d n} (hf : Follow Q L X)
    (hg : g < L.threads) (nu : Frame5.NoUbBefore X g k)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n))) :
    Softmax.Ref (g % L.block) d ⟨V5.pollRound 1257 ((X.tr g).take k),
      V5.pollRound 2239 ((X.tr g).take k), ((X.tr g).take k).countP (fun a => a.pc == 1013)⟩ := by
  have ref := ((hf g hg k).2 _ hs (prefix_ub_zero hs nu)).2
  change Softmax.Ref _ d (softCounts n) at ref
  have cnt (c : Cls) : n c = ((X.tr g).take k).countP (cls c) := fcount hs c
  change Softmax.Ref _ d ⟨((X.tr g).take k).countP (cls (.poll 1257)),
    ((X.tr g).take k).countP (cls (.poll 2239)), ((X.tr g).take k).countP (cls (.atPc 1013))⟩
  rw [← cnt (.poll 1257), ← cnt (.poll 2239), ← cnt (.atPc 1013)]
  exact ref

/-- The control invariant and poll ledger at a Softmax event. -/
theorem softmax_event_ref {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some ev) (hu : ∀ f, ev.kind ≠ .ub f)
    (lo : 574 < ev.pc) (hi : ev.pc < 2331) :
    ∃ ent d, Softmax.Control.Inv ent (g % L.block) d ∧ ev.pc = d.site.pc ∧
      Softmax.Ref (g % L.block) d ⟨V5.pollRound 1257 ((X.tr g).take k),
        V5.pollRound 2239 ((X.tr g).take k), ((X.tr g).take k).countP (fun a => a.pc == 1013)⟩ := by
  obtain ⟨w, ent, d, n, hs, hinv, hpc⟩ := at_site_inv hp hX he hu lo hi
  exact ⟨ent, d, hinv, hpc,
    softmax_ref_at hf (V5.Frame.lt_of_get hX he) (Frame5.noUbBefore_of_get hX he) hs⟩

/-- **The native facts at a softmax state that fires an occurring event.** -/
theorem softmax_occ_state {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 574 < ev.pc) (hi : ev.pc < 2331) :
    ∃ (ent : Softmax.Control.Entry) (y : Softmax.Data.D) (t : TState) (ins : Instr)
      (u : Option TState), (∃ w n, V5.Frame.stateAt (thread Q L) X g k =
        some (some (softState w ent y.c n))) ∧ (softValEx ent L g).AtD y t ∧
      Softmax.Control.Inv ent (g%L.block) y.c ∧
      ev.pc = y.c.site.pc ∧ kernel.code[y.c.site.pc]? = some ins ∧
      Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧
      Softmax.Ref (g%L.block) y.c ⟨V5.pollRound 1257 ((X.tr g).take k),
        V5.pollRound 2239 ((X.tr g).take k), ((X.tr g).take k).countP (fun a => a.pc == 1013)⟩ := by
  have hg := he.lt hX
  obtain ⟨s,hs,pc,-,-,-,-,hI,-⟩ := he.site hp hX hf hu
  obtain ⟨w,ent,d,n,rfl⟩ := (pc ▸ state_role s).softmax lo hi
  have ref := softmax_ref_at hf hg (he.noUb hX) hs
  obtain ⟨y, rfl, hsL⟩ := lateSoft_of_control hs
  have hC : ∀ g < L.threads, (lateThread Q L g).Sound := fun _ h => lateThread_sound hp h
  rcases he with he | ⟨hg, rfl, -, t, t1, mm, u, hrun, hl, hout, hfire⟩
  · obtain ⟨t, ins, u, ht, -, hc, fire⟩ := Frame5.fired_siteU hC hX he hsL hu
    change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hc
    change Fires (Ref.Softmax.Site.pc y.c.site) _ ev u at fire
    rw [Softmax.Data.site_pc_eq] at hc fire
    exact ⟨ent, y, t, ins, u, ⟨w, n, hs⟩, ht, hI.1, pc, hc, fire, ref⟩
  have dead : V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t →
      False := by
    rintro ⟨t', f, hl', hout'⟩
    obtain rfl := V5.Core.stop_unique hl hl' ⟨_, hout⟩ ⟨_, hout'⟩
    obtain rfl := Out.ev.inj (hout.symm.trans hout')
    exact hu f (congrArg Event.kind hfire.1)
  rcases Frame5.end_atU hC hg hrun hsL with ⟨_, ins, hl', hat, -, hins, hout'⟩ | hd
  · obtain rfl := V5.Core.stop_unique hl hl' ⟨_, hout⟩ ⟨_, hout'⟩
    obtain rfl := Out.ev.inj (hout.symm.trans hout')
    have hpc : t1.pc = y.c.site.pc :=
      ((lateThread Q L g).atD_pc hat).trans (Softmax.Data.site_pc_eq _)
    change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hins
    rw [Softmax.Data.site_pc_eq] at hins
    exact ⟨ent, y, t1, ins, u, ⟨w, n, hs⟩, hat, hI.1, pc, hins, hpc ▸ hfire, ref⟩
  · exact (dead hd).elim

theorem softmax_occ {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 574 < ev.pc) (hi : ev.pc < 2331) :
    ∃ (ent : Softmax.Control.Entry) (y : Softmax.Data.D) (t : TState) (ins : Instr)
      (u : Option TState), (softValEx ent L g).AtD y t ∧
      Softmax.Control.Inv ent (g%L.block) y.c ∧
      ev.pc = y.c.site.pc ∧ kernel.code[y.c.site.pc]? = some ins ∧
      Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧
      Softmax.Ref (g%L.block) y.c ⟨V5.pollRound 1257 ((X.tr g).take k),
        V5.pollRound 2239 ((X.tr g).take k), ((X.tr g).take k).countP (fun a => a.pc == 1013)⟩ := by
  obtain ⟨ent, y, t, ins, u, -, h⟩ := softmax_occ_state hp hX hf he hu lo hi
  exact ⟨ent, y, t, ins, u, h⟩

theorem softmax_event {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g,k) = some ev)
    (hu : ∀ f, ev.kind ≠ .ub f) (lo : 574 < ev.pc) (hi : ev.pc < 2331) :
    ∃ (ent : Softmax.Control.Entry) (y : Softmax.Data.D) (t : TState) (ins : Instr)
      (u : Option TState), (softValEx ent L g).AtD y t ∧
      Softmax.Control.Inv ent (g%L.block) y.c ∧
      ev.pc = y.c.site.pc ∧ kernel.code[y.c.site.pc]? = some ins ∧
      Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev u ∧
      Softmax.Ref (g%L.block) y.c ⟨V5.pollRound 1257 ((X.tr g).take k),
        V5.pollRound 2239 ((X.tr g).take k), ((X.tr g).take k).countP (fun a => a.pc == 1013)⟩ :=
  softmax_occ hp hX hf (.inl he) hu lo hi

end PTX.Kernels.InklingRelDecode.Proof

end
end
