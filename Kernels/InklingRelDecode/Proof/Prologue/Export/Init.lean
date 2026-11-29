-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Iface.MbarRows.Base
public import Lemmas.Flow.ElectLead
public import Kernels.InklingRelDecode.Assumptions
import Kernels.InklingRelDecode.Proof.Common.RoleView.Prologue
import Kernels.InklingRelDecode.Proof.Prologue.InitCrossing
import Kernels.InklingRelDecode.Proof.Prologue.Shape
import Lemmas.Kernel.Safety.TableU

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Flow PTX.Frame Control

private theorem crossed {Q L X g w k d} (j : Fin 12) (warp : g%L.block<32)
    (wins : ElectLead L g (X.tr g)) (bound : k≤(X.tr g).length)
    (state : Common.RoleView.AtPrologue Q L X g k w d) (later : initPc j<d.site.pc) :
    ∃ u s, u<k ∧ Common.RoleView.AtPrologue Q L X g u w s ∧ s.site=.init j := by
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    have ne : d≠{} := by
      rintro rfl
      exact (by decide : ∀ j : Fin 12, ¬initPc j<27) j later
    obtain ⟨u,old,ev,eq,prev,get,step⟩ := Common.RoleView.atPrologue_prev bound ne state
    by_cases lo : old.site.pc ≤ initPc j
    · exact ⟨_,_,by omega,prev,crosses_init step (wins ev (List.mem_of_getElem? get))
        warp j lo later⟩
    · obtain ⟨v,s,hv,hs,site⟩ := ih u (by omega) (by omega) prev (by omega)
      exact ⟨v,s,by omega,hs,site⟩

/-- Each initializer has already fired when the elected warp-zero lane reaches a
nonfaulting event at or after the Prologue's publishing barrier at 180. -/
public theorem initialized {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (nu : ∀ f, ev.kind≠.ub f) (lo : 180≤ev.pc) (hi : ev.pc<574)
    (warp : g%L.block<32) (wins : ElectLead L g (X.tr g)) (j : Fin 12) :
    ∃ u<k, X.get (g,u)=some ⟨134+4*j.val,.mbInit (MbarRow.loc L g (MbarRow.initOffset j)) 1⟩ := by
  obtain ⟨w, d, hs, pc⟩ := Common.RoleView.atPrologue_of_pc hp hX he nu (by omega) hi
  have len := (List.getElem?_eq_some_iff.mp he).1
  change k<(X.tr g).length at len
  change ev.pc=d.site.pc at pc
  have bound := (by decide : ∀ j : Fin 12, initPc j<180) j
  obtain ⟨u,s,uk,prev,init⟩ := crossed j warp wins len.le hs (by omega)
  have get := List.getElem?_eq_getElem (l := X.tr g) (i := u) (by omega)
  have clean := noUbBefore_of_get hX he u uk _ get
  obtain ⟨pos, t, ins, o, hat, code, fire⟩ := Common.RoleView.atPrologue_fired hp hX prev get clean
  have kind := init_shape hp hat j init code fire
  change (X.tr g)[u].pc=s.site.pc at pos
  rw [init] at pos
  have eq : (X.tr g)[u]=⟨134+4*j.val,.mbInit (MbarRow.loc L g (MbarRow.initOffset j)) 1⟩ :=
    by generalize (X.tr g)[u]=v at pos kind ⊢; cases v; congr 1
  exact ⟨u,uk,get.trans (congrArg some eq)⟩

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
