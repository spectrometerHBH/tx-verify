-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Lemmas.CtaBarrier.CtaBarrierIdSourceCount
import Kernels.InklingRelDecode.Proof.Common.RoleView.Prologue
import Kernels.InklingRelDecode.Proof.Prologue.BarrierCrossing
import Kernels.InklingRelDecode.Proof.Prologue.FenceCrossing
import Kernels.InklingRelDecode.Flow.Code.Part002
import Lemmas.Flow.TmemOperands
import Lemmas.Flow.RoleTemplates
import Lemmas.Flow.NthEv
import Lemmas.Kernel.Safety.TableU

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Flow PTX.Frame Control

private theorem crossed {Q L X g w k d} (bound : k≤(X.tr g).length)
    (state : Common.RoleView.AtPrologue Q L X g k w d) (later : 180<d.site.pc) :
    ∃ u s, u<k ∧ Common.RoleView.AtPrologue Q L X g u w s ∧ s.site=.bar2 := by
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
    have ne : d≠{} := by rintro rfl; exact (by decide : ¬180<27) later
    obtain ⟨u,old,ev,eq,prev,get,step⟩ := Common.RoleView.atPrologue_prev bound ne state
    by_cases lo : old.site.pc≤180
    · exact ⟨_,_,by omega,prev,crosses_barrier step lo later⟩
    · obtain ⟨v,s,hv,hs,site⟩ := ih u (by omega) (by omega) prev (by omega)
      exact ⟨v,s,by omega,hs,site⟩

public theorem preload_phase {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some e)
    (nu : ∀ f, e.kind≠.ub f) (lo : 180<e.pc) (hi : e.pc<574) :
    3≤((X.tr g).take k).countP (Execution.isBarId 0) := by
  obtain ⟨w, d, hs, pc⟩ := Common.RoleView.atPrologue_of_pc hp hX he nu (by omega) hi
  have len : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  change e.pc=d.site.pc at pc
  obtain ⟨u,s,uk,prev,site⟩ := crossed len.le hs (by omega)
  have get := List.getElem?_eq_getElem (l := X.tr g) (i := u) (by omega)
  have clean := noUbBefore_of_get hX he u uk _ get
  obtain ⟨-, t, ins, o, -, code, fire⟩ := Common.RoleView.atPrologue_fired hp hX prev get clean
  change kernel.code[s.site.pc]?=some ins at code
  rw [site] at code
  obtain rfl := Option.some.inj (Flow.code_180.symm.trans code)
  have kind := fires_barSyncN_imm (id := 0) (n := 128) (by decide) (by decide) (by decide)
    (by decide) (by rw [hp.block]; decide) fire
  have before : 2 ≤ ((X.tr g).take u).countP (Execution.isBarId 0) :=
    Common.RoleView.atPrologue_bar0_ge2 hp hX get clean prev
  have mono := countP_take_mono (Execution.isBarId 0) (X.tr g) uk
  rw [List.take_add_one,get,kind,List.countP_append] at mono
  change ((X.tr g).take u).countP (Execution.isBarId 0) + 1 ≤ _ at mono
  omega

/-- **A lane that issues a preload copy has made its shared proxy fence before**: the fence at
the prologue's pc 179, directly before the lane's first rendezvous of the data warps. -/
public theorem preload_fence {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some e)
    (nu : ∀ f, e.kind≠.ub f) (lo : 180<e.pc) (hi : e.pc<574) :
    ∃ uf, uf<k ∧ X.get (g,uf)=some ⟨179,.fenceProxy (.async (some (.shared .cta))) none⟩ := by
  obtain ⟨w, d, hs, pc⟩ := Common.RoleView.atPrologue_of_pc hp hX he nu (by omega) hi
  have len : k<(X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  change e.pc=d.site.pc at pc
  obtain ⟨u,s,uk,prev,site⟩ := crossed len.le hs (by omega)
  have later : s≠{} := by
    rintro rfl
    cases site
  obtain ⟨uf,old,ev,eq,prevf,getf,step⟩ := Common.RoleView.atPrologue_prev (by omega) later prev
  have fnc : old.site=.fnc0 := barrier_predecessor step site
  have clear := noUbBefore_of_get hX he uf (by omega) _ getf
  obtain ⟨-, t, ins, o, -, code, fire⟩ := Common.RoleView.atPrologue_fired hp hX prevf getf clear
  change kernel.code[old.site.pc]?=some ins at code
  rw [fnc] at code
  obtain rfl := Option.some.inj (Flow.code_179.symm.trans code)
  obtain ⟨shape,_⟩ := fires_fence_proxy fire
  refine ⟨uf,by omega,?_⟩
  have at179 : old.site.pc = 179 := by rw [fnc]; rfl
  rw [getf, shape, at179]
  rfl

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
