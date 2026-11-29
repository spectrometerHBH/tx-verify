-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
import Kernels.InklingRelDecode.Proof.Common.RoleView.Startup

namespace PTX.Kernels.InklingRelDecode.Proof.Startup.Export
open PTX PTX.Flow PTX.Proof

/-- The allocator's result store occupies exactly the first shared word. -/
public theorem alloc_write {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨11,.wr a bs⟩) :
    a.loc = ⟨.shared,g/L.block,L.sharedBase⟩ ∧ a.size=4 := by
  obtain ⟨⟨site, tm, x, w⟩, -, pc, shape⟩ :=
    Common.RoleView.startup_ev_of_lt27 hp hX he (by simp) (by decide : 11 < 27)
  change 11=site.pc at pc
  have sites : site=.alloc ∨ site=.allocWr := by
    cases site <;> first | exact .inl rfl | exact .inr rfl | contradiction |
      (rename_i r; cases r <;> contradiction)
  rcases sites with rfl|rfl
  · cases shape
  · obtain ⟨_,_,eq⟩ := shape
    cases eq
    exact ⟨rfl,rfl⟩

/-- The recorded base word is read at the allocator's four-byte location. -/
public theorem base_address {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨13,.rd a bs⟩) :
    a.loc = ⟨.shared,g/L.block,L.sharedBase⟩ ∧ a.size=4 := by
  obtain ⟨⟨site, tm, x, w⟩, -, pc, shape⟩ :=
    Common.RoleView.startup_ev_of_lt27 hp hX he (by simp) (by decide : 13 < 27)
  change 13=site.pc at pc
  have only : site=.ld0 := by
    cases site <;> first | rfl | contradiction | (rename_i r; cases r <;> contradiction)
  subst site
  obtain ⟨_,_,eq,loc,size,_⟩ := shape
  cases eq
  exact ⟨loc,size⟩

end PTX.Kernels.InklingRelDecode.Proof.Startup.Export
