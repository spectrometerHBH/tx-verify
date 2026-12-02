-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Startup.Machine
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
import Kernels.InklingRelDecode.Proof.Common.RoleView.Loader
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
import Lemmas.V5.Domain.Ops
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
public import Kernels.InklingRelDecode.Proof.Common.WorkerBalance
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands

/-! ## Startup.Export.Mbar -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Startup.Export
open PTX MbarRow RowCert

/-- Neither startup pc range contains an instruction referencing an mbarrier. -/
public theorem mbarRow {Q L m X} (hX : Consistent L kernel Assumptions.all m X) :
    MbarRow.Startup Q L X := by
  intro g k e l _ he atPc hm
  rcases atPc with h | h
  · obtain ⟨_,hs,_⟩ := region_source MbarRow.startup_sites hX he hm (Nat.zero_le _) h
    contradiction
  · obtain ⟨_,hs,_⟩ := region_source MbarRow.startup_sites_1 hX he hm h.1 h.2
    contradiction

end PTX.Kernels.InklingRelDecode.Proof.Startup.Export

end

/-! ## Startup.Export.SiteCount -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Startup.Export

/-- A lane of warp zero that has made no paired Tensor Memory operation is at the allocation. -/
public theorem site_no_ops {b : Nat} {s} (hb : b < 32) (h : resourceCount b s = 0) :
    s = .alloc := by
  have : ¬ 32 ≤ b := by omega
  cases s <;> simp_all [resourceCount]

/-- A lane of warp zero that has made one is between the allocation and the shuffle. -/
public theorem site_one_op {b : Nat} {s} (hb : b < 32) (h : resourceCount b s = 1) :
    s ≠ .alloc ∧ s ≠ .shfl ∧ ∀ r, s ≠ .enter r := by
  have : ¬ 32 ≤ b := by omega
  cases s <;> simp [resourceCount, this] at h ⊢

end PTX.Kernels.InklingRelDecode.Proof.Startup.Export

end
end

/-! ## Startup.Export.AllocSteps -/

section

/-! # The allocation's successor

An allocation request is the startup's first event: lane 0 of its warp then stores the result
(the allocation's second sub-step), another lane reads it back after the barrier. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Startup.Export
open PTX PTX.Proof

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
  obtain ⟨-,-,_,_,_,req⟩ := V5.Domain.fires_tcDealloc_resource fire rfl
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
    · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2851))
      exact no_alloc fire
    · obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2854))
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
    V5.Progress.threadTime (scheduleV Q L) X h < V5.Progress.threadTime (scheduleV Q L) X g := by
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

end

/-! ## Startup.Export.AllocWrite -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Startup.Export
open PTX PTX.Proof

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

end

/-! ## Startup.Export.CollLast -/

section

public section

/-! # What follows a blocking event of the startup

A blocking event of the startup is followed by a state at no collective, except the barrier at
pc 14 and the relinquish at pc 15, which precede the shuffle at pc 17. The machine does not stop
after them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Startup.Export
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

private theorem succ_block {L g} (s : Startup.D) (e : Event) (hne : ∀ r, s.site ≠ .enter r)
    (hb : s.site.pc ∈ Lib.blockPcs) :
    ∃ s', Startup.succ L g s e = some (some s') ∧ (∀ r, s'.site ≠ .enter r) ∧
      (isWarpAt s'.site.pc = true → (s.site.pc, s'.site.pc) ∈ Lib.pairs) := by
  obtain ⟨site, tm, x, w⟩ := s
  cases site <;> simp only [Startup.Site.pc] at hb
  case ld0 | shfl => exact absurd hb (by decide)
  case enter r => exact absurd rfl (hne r)
  all_goals simp only [Startup.succ]
  case alloc =>
    split
    all_goals exact ⟨_, rfl, nofun, fun h =>
      absurd h (by simp only [Startup.Site.pc]; decide +kernel)⟩
  case allocWr | bar0 =>
    exact ⟨_, rfl, nofun, fun h => absurd h (by simp only [Startup.Site.pc]; decide +kernel)⟩
  case bar1 =>
    split
    · exact ⟨_, rfl, nofun, fun h => absurd h (by simp only [Startup.Site.pc]; decide +kernel)⟩
    · exact ⟨_, rfl, nofun, fun _ => by simp only [Startup.Site.pc]; decide⟩
  case relinq => exact ⟨_, rfl, nofun, fun _ => by simp only [Startup.Site.pc]; decide⟩

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : e.pc < 27) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (thread Q L) (CollAt Q L) X g k e :=
  Common.RoleView.startup_block hp hX hf he hu nu hr hb
    (fun s hne hpc => succ_block s e hne (hpc ▸ hb))

/-- A lane at the startup shuffle has made both startup rendezvous. -/
public theorem bars_shfl {Q L m X z} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (nu : NoUbBefore X z (X.tr z).length)
    (hat : Lib.StateAt (thread Q L) X z (X.tr z).length fun σ =>
      (thread Q L z).pc σ = 17) : (X.tr z).countP (Execution.isBarId 0) = 2 :=
  Common.RoleView.startup_bars_shfl hp hX nu hat

end PTX.Kernels.InklingRelDecode.Proof.Startup.Export

end
end

/-! ## Startup.Export.NoUb -/

section

public section

/-! # No undefined behaviour while a thread is in the startup

A thread whose events up to and including the one at hand are all at pcs below 27 (the startup's
code) has no undefined behaviour there (`noUb_early`). The lane's first undefined-behaviour event
(`Frame.noUb_strict_lane`) would fire from a state of the startup, strictly good because the
startup's steps are strict, and the startup's templates are not undefined behaviour
(`safe_site`); the startup dies only on the base word's load, which `BaseRead` excludes
(`live_site`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Startup.Export
open PTX PTX.Proof
open PTX.Kernels.InklingRelDecode
open PTX.Kernels.InklingRelDecode.Proof

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A thread whose events up to and including this one are the startup's has no undefined
behaviour here.** -/
theorem noUb_early (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e)
    (early : ∀ j ≤ k, ∀ e', X.get (g, j) = some e' → e'.pc < 27) (f : Fault) :
    e.kind ≠ .ub f :=
  Common.RoleView.startup_noUb_early hp hX hf base hg he early f

end
end PTX.Kernels.InklingRelDecode.Proof.Startup.Export

end
end
