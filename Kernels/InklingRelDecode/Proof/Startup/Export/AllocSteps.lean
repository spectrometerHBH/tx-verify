-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Common.Occurs
import Kernels.InklingRelDecode.Proof.Common.RoleView.Startup
import Kernels.InklingRelDecode.Proof.Common.Export.TcCount
import Lemmas.Flow.TmemOperands
import Kernels.InklingRelDecode.Proof.Cert.Code5

/-! # The allocation's successor

An allocation request is the startup's first event: lane 0 of its warp then stores the result
(the allocation's second sub-step), another lane reads it back after the barrier. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Startup.Export
open PTX PTX.Flow PTX.Proof

private theorem alloc_start {L g d p grp dst n} (active : ∀ r, d.site ≠ .enter r)
    (ev : Startup.Ev L g d ⟨p,.tc (.resource grp dst (.alloc n))⟩) : d.site = .alloc := by
  obtain ⟨s,t,x,w⟩ := d
  cases s
  case enter r => exact absurd rfl (active r)
  case allocWr => obtain ⟨_,_,h⟩ := ev; cases h
  case ld0 => obtain ⟨_,_,h,_⟩ := ev; cases h
  case shfl => obtain ⟨_,_,h⟩ := ev; cases h
  case bar0 => cases ev
  case bar1 => cases ev
  case alloc => rfl
  case relinq => cases ev

private theorem no_alloc {L g t p grp dst n o}
    (fire : Fires p (eventTmpl Assumptions.all L g t (.tcDealloc .one (.reg 463) (.imm 512)))
      ⟨p,.tc (.resource grp dst (.alloc n))⟩ o) : False := by
  obtain ⟨_,_,_,_,req⟩ := fires_tcDealloc_ops fire rfl
  cases req

private theorem alloc_state {Q L m X g k pc grp dst n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.resource grp dst (.alloc n))⟩) :
    (⟨pc,.tc (.resource grp dst (.alloc n))⟩ : Event) = ⟨11,.tc (.resource .one
      (some ⟨.shared,g/L.block,L.sharedBase⟩) (.alloc 512))⟩ ∧
    ∃ d : Startup.D, Common.RoleView.AtStartup Q L X g k d ∧ d.site = .alloc := by
  have hres := Export.tmem_event_pc hX he rfl
  simp only [Lib.resPcs,List.mem_cons,List.not_mem_nil,or_false] at hres
  have low : pc < 27 := by
    by_contra big
    exfalso
    obtain ⟨t,ins,o,hc,fire⟩ := Common.RoleView.fired_site_of_get hp hX he (by simp)
    rcases hres with rfl|rfl|rfl|rfl
    · omega
    · omega
    · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2851)
      exact no_alloc fire
    · obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2854)
      exact no_alloc fire
  obtain ⟨d, hat, -, ev⟩ := Common.RoleView.startup_ev_of_lt27 hp hX he (by simp) low
  have active := Common.RoleView.atStartup_active hp hX hf he hat
  have is : d.site = .alloc := alloc_start active ev
  obtain ⟨site, tm, x, w⟩ := d
  change site = .alloc at is
  subst is
  exact ⟨ev, ⟨.alloc, tm, x, w⟩, hat, rfl⟩

/-- **An allocation request is the startup's**: its shape is the allocation's. -/
public theorem alloc_event {Q L m X g k pc grp dst n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.resource grp dst (.alloc n))⟩) :
    pc = 11 ∧ grp = .one ∧ dst = some ⟨.shared,g/L.block,L.sharedBase⟩ ∧ n = 512 := by
  have := (alloc_state hp hX hf he).1
  simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq, Tmem.Request.alloc.injEq] at this
  tauto

private theorem alloc_next {Q L m X g k pc grp dst n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.resource grp dst (.alloc n))⟩) :
    ∃ d : Startup.D, Common.RoleView.AtStartup Q L X g (k+1) d ∧
      d.site = if laneOf L g = 0 then .allocWr else .bar0 := by
  obtain ⟨-, ⟨site, tm, x, w⟩, hat, hsite⟩ := alloc_state hp hX hf he
  change site = .alloc at hsite
  subst hsite
  have step : Startup.succ L g ⟨.alloc,tm,x,w⟩ ⟨pc,.tc (.resource grp dst (.alloc n))⟩ =
      some (some ⟨if laneOf L g = 0 then .allocWr else .bar0,tm,x,w⟩) := by
    simp only [Startup.succ]; split_ifs <;> rfl
  refine ⟨_, Common.RoleView.atStartup_succ he hat step ?_, rfl⟩
  intro r; split_ifs <;> nofun

/-- **Lane 0's event after its allocation** is the store of the result word. -/
public theorem alloc_next_wr {Q L m X g k pc grp dst n f} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.resource grp dst (.alloc n))⟩) (hl : laneOf L g = 0)
    (hn : X.get (g,k+1) = some f) (hu : ∀ u, f.kind ≠ .ub u) :
    ∃ bytes, f = ⟨pc,.wr { loc := ⟨.shared,g/L.block,L.sharedBase⟩, size := 4 } bytes⟩ := by
  obtain ⟨d, hat, site⟩ := alloc_next hp hX hf he
  simp only [hl, ↓reduceIte] at site
  have ev := Common.RoleView.atStartup_ev hp hX hn hat hu
  obtain ⟨st,t,x,w⟩ := d
  change st = .allocWr at site
  subst st
  obtain ⟨col,-,rfl⟩ := ev
  obtain ⟨rfl,-⟩ := alloc_event hp hX hf he
  exact ⟨_,rfl⟩

/-- **The instruction after lane 0's allocation request** is at pc 11, the allocation's second
step: the event the lane performs next (in the trace or about to be) is at pc 11. -/
public theorem alloc_next_pc {Q L m X g k pc grp dst n ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k)=some ⟨pc,.tc (.resource grp dst (.alloc n))⟩) (hl : laneOf L g = 0)
    (hn : Occurs L X g (k+1) ev) (hu : ∀ f, ev.kind ≠ .ub f) : ev.pc = 11 := by
  obtain ⟨d, hat, site⟩ := alloc_next hp hX hf he
  simp only [hl, ↓reduceIte] at site
  have hpc := Common.RoleView.atStartup_occurs_pc hp hX hf hat hn hu
  rw [site] at hpc
  exact hpc

/-- **Lane 0 after its allocation is earlier than another lane after its own.** -/
public theorem alloc_earlier {Q L m X h g kh kg ph pg nh ng grh grg dh dg}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hah : X.get (h,kh)=some ⟨ph,.tc (.resource grh dh (.alloc nh))⟩)
    (hlh : (X.tr h).length = kh+1) (hl0 : laneOf L h = 0)
    (hag : X.get (g,kg)=some ⟨pg,.tc (.resource grg dg (.alloc ng))⟩)
    (hlg : (X.tr g).length = kg+1) (hl : laneOf L g ≠ 0) :
    Sched.threadTime (schedule Q L) X h < Sched.threadTime (schedule Q L) X g := by
  obtain ⟨d1, s1, site1⟩ := alloc_next hp hX hf hah
  obtain ⟨d2, s2, site2⟩ := alloc_next hp hX hf hag
  rw [← hlh] at s1
  rw [← hlg] at s2
  simp only [hl0, ↓reduceIte] at site1
  simp only [hl, ↓reduceIte] at site2
  rw [Common.RoleView.atStartup_time_allocWr s1 site1,
    Common.RoleView.atStartup_time_bar0 s2 site2]
  decide

end PTX.Kernels.InklingRelDecode.Proof.Startup.Export
