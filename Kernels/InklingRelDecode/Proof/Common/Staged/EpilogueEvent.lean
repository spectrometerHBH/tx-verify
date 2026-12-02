-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Kernels.InklingRelDecode.Proof.Cert.Shard5
public import Kernels.InklingRelDecode.Proof.Common.Staged.History

/-! ## Common.EpilogueEvent -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- The epilogue's `o_final` poll (pc 2565) from the native entry registers: the final object
at parity zero. -/
theorem epilogue_final_wait {Q L m g t ins ev o} (hp : Pre Q L m)
    (addr : t.regs Ref.Epilogue.rFinal = some (b32 ((L.sharedBase + Ref.Epilogue.oFinal) % 2^32)))
    (par : t.regs Ref.Epilogue.rZero = some (b32 0)) (hc : kernel.code[2565]? = some ins)
    (hf : Fires 2565 (eventTmpl Assumptions.all L g t ins.op) ev o) :
    RowCert.Wait ev (MbarRow.loc L g Iface.oFinal) 0 := by
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard5.code_mbarWait_5)
  rw [Ref.Epilogue.rFinal_eq] at addr
  rw [Ref.Epilogue.rZero_eq] at par
  have range := hp.sharedRange
  have align := hp.sharedAlignment
  have small : L.sharedBase + Iface.oFinal < 2^32 := by
    change L.sharedBase+213328 < 2^32
    unfold sharedBytes at range; omega
  change t.regs 624 = some (b32 ((L.sharedBase+Iface.oFinal)%2^32)) at addr
  rw [Nat.mod_eq_of_lt small] at addr
  have loc : mbarLoc L g t 624 0 = .ok (MbarRow.loc L g Iface.oFinal) := by
    apply V5.Core.mbarLoc_b32 addr small
    unfold Iface.oFinal; omega
  exact Export.V5Ops.fires_wait_exact (by rfl) loc (V5.Core.readBits_b32 (a := 0) par (by decide))
    hf

/-- The epilogue's poll at pc 2565, from a native epilogue state there. -/
theorem epilogue_wait_shape {Q L m g e d t ins ev o} (hp : Pre Q L m)
    (ht : Ref.Epilogue.AtD e L g d t) (pc : d.site.pc = 2565) (hc : kernel.code[2565]? = some ins)
    (hf : Fires 2565 (eventTmpl Assumptions.all L g t ins.op) ev o) :
    RowCert.Wait ev (MbarRow.loc L g Iface.oFinal) 0 := by
  obtain ⟨s,v⟩ := d
  have wait : s = .wait := by
    by_contra ne
    exact Epilogue.final_only s ne pc
  subst wait
  obtain ⟨-,-,-,-,⟨-,-,addr,par⟩⟩ := ht
  exact epilogue_final_wait hp addr par hc hf

/-- The state of a thread at an epilogue event, with the entry it carries. -/
theorem epilogue_occ_entry {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (nu : ∀ f, ev.kind≠.ub f) (lo : 2565≤ev.pc) (hi : ev.pc<2853) :
    ∃ w e d n t ins u, V5.Frame.stateAt (thread Q L) X g k = some (some (epiState w e d n)) ∧
      Ref.Epilogue.AtD (epiEntry e (g%L.block)) L g d t ∧
      Epilogue.Control.Inv (epiEntry e (g%L.block)) (g%L.block) d ∧ ev.pc=d.site.pc ∧
      kernel.code[d.site.pc]?=some ins ∧ Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op)
        ev u := by
  have hg := he.lt hX
  obtain ⟨s,hs,pc,t,ins,u,ht,hI,hc,fire⟩ := he.site hp hX hf nu
  have inv := ((hf g hg k).2 _ hs (prefix_ub_zero hs (he.noUb hX))).1
  obtain ⟨w,e,d,n,rfl⟩ := (pc ▸ state_role s).epilogue lo hi inv
  exact ⟨w,e,d,n,t,ins,u,hs,ht,inv,pc,hc,fire⟩

theorem epilogue_event_entry {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g,k)=some ev)
    (nu : ∀ f, ev.kind≠.ub f) (lo : 2565≤ev.pc) (hi : ev.pc<2853) :
    ∃ w e d n t ins u, V5.Frame.stateAt (thread Q L) X g k = some (some (epiState w e d n)) ∧
      Ref.Epilogue.AtD (epiEntry e (g%L.block)) L g d t ∧
      Epilogue.Control.Inv (epiEntry e (g%L.block)) (g%L.block) d ∧ ev.pc=d.site.pc ∧
      kernel.code[d.site.pc]?=some ins ∧ Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op)
        ev u :=
  epilogue_occ_entry hp hX hf (.inl he) nu lo hi

theorem epilogue_occ {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (nu : ∀ f, ev.kind≠.ub f) (lo : 2565≤ev.pc) (hi : ev.pc<2853) :
    ∃ ent d t ins u, Ref.Epilogue.AtD ent L g d t ∧ ev.pc=d.site.pc ∧
      kernel.code[d.site.pc]?=some ins ∧ Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op)
        ev u := by
  obtain ⟨_,e,d,_,t,ins,u,_,ht,_,pc,hc,fire⟩ := epilogue_occ_entry hp hX hf he nu lo hi
  exact ⟨_,d,t,ins,u,ht,pc,hc,fire⟩

theorem epilogue_event {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : X.get (g,k)=some ev)
    (nu : ∀ f, ev.kind≠.ub f) (lo : 2565≤ev.pc) (hi : ev.pc<2853) :
    ∃ ent d t ins u, Ref.Epilogue.AtD ent L g d t ∧ ev.pc=d.site.pc ∧
      kernel.code[d.site.pc]?=some ins ∧ Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op)
        ev u :=
  epilogue_occ hp hX hf (.inl he) nu lo hi

end PTX.Kernels.InklingRelDecode.Proof

end
end
