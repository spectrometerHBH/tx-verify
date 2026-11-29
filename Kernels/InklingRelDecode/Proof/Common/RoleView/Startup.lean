-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Proof.Startup.Machine
public import Kernels.InklingRelDecode.Proof.Startup.Shape
public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Common.Occurs
public import Kernels.InklingRelDecode.Proof.Common.Export.WarpRel
public import Kernels.InklingRelDecode.Proof.Iface.LateValues
public import Kernels.InklingRelDecode.Proof.Lib.Block
import Kernels.InklingRelDecode.Proof.Common.Roles
import Kernels.InklingRelDecode.Proof.Common.BarPc
import Kernels.InklingRelDecode.Proof.Common.Where
import Kernels.InklingRelDecode.Proof.Common.WorkerEvent
import Kernels.InklingRelDecode.Proof.Common.ClsBuild
import Kernels.InklingRelDecode.Proof.Common.DataOrdinal
import Kernels.InklingRelDecode.Proof.Common.OccursSite
import Kernels.InklingRelDecode.Proof.Common.EndTime
import Kernels.InklingRelDecode.Proof.Common.FollowControl
import Kernels.InklingRelDecode.Proof.Common.StartupEvents
import Kernels.InklingRelDecode.Proof.Common.ResourceSites
import Kernels.InklingRelDecode.Proof.Common.Staged.Early
import Kernels.InklingRelDecode.Proof.Common.LaneNoUb
import all Kernels.InklingRelDecode.Proof.Common.Time
import Kernels.InklingRelDecode.Proof.Common.Sound
import Lemmas.Kernel.FrameU

namespace PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
open PTX PTX.Proof PTX.Flow PTX.Frame

private theorem cls_bar (i : Nat) : cls (.bar i) = Execution.isBarId i := by
  funext e
  obtain ⟨pc, k⟩ := e
  cases k <;> rfl

public section

def AtStartup (Q : Params) (L : Launch) (X : Execution) (g k : Nat) (d : Startup.D) : Prop :=
  ∃ c, Frame.stateAt (thread Q L) X g k = some (some (.inl d, c))

theorem startup_ev_of_lt27 {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) (hlt : e.pc < 27) :
    ∃ d : Startup.D, AtStartup Q L X g k d ∧ e.pc = d.site.pc ∧ Startup.Ev L g d e := by
  obtain ⟨s, hs, _⟩ := Frame.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f h => hu f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k (Frame.lt_of_get hX he), fun _ _ => trivial⟩
  have pc := Frame.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨d, n, rfl⟩ := (pc ▸ state_role s).startup hlt
  exact ⟨d, ⟨n, hs⟩, pc, start_ev hp hX he hs hu⟩

theorem atStartup_active {Q L m X g k e d} (_hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hat : AtStartup Q L X g k d) :
    ∀ r, d.site ≠ .enter r := by
  obtain ⟨n, hs⟩ := hat
  have hi := (reached_table hf (Frame.lt_of_get hX he) (Frame.noUbBefore_of_get hX he) hs).1
  have hnone := Code.gatedExit_none.mp hi.2
  intro r hr
  simp [Startup.enterOf, hr] at hnone

theorem fired_site_of_get {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e)
    (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ (t : TState) (ins : Instr) (o : Option TState), kernel.code[e.pc]? = some ins ∧
      Fires e.pc (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨s, hs, _⟩ := Frame.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he (fun _ f h => hu f (congrArg Event.kind h))
    ⟨control_tracked hp hX g k (Frame.lt_of_get hX he), fun _ _ => trivial⟩
  have pcm := Frame.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨t, ins, o, _, _, hc, fire⟩ := Frame.fired_siteU (fun g h => thread_sound hp h) hX he hs hu
  rw [← pcm] at hc fire
  exact ⟨t, ins, o, hc, fire⟩

theorem atStartup_succ {Q L X g k e d d'} (he : X.get (g, k) = some e)
    (hat : AtStartup Q L X g k d)
    (hstep : Startup.succ L g d e = some (some d'))
    (hne : ∀ r, d'.site ≠ .enter r) :
    AtStartup Q L X g (k + 1) d' := by
  obtain ⟨c, hs⟩ := hat
  have hnone : Startup.enterOf d' = none := by
    obtain ⟨site, tm, x, w⟩ := d'
    cases site <;> first | rfl | exact absurd rfl (hne _)
  have hsucc := Frame.stateAt_succ (C := thread Q L) (X := X) (show (X.tr g)[k]? = some e from he)
  rw [hs] at hsucc
  exact ⟨_, hsucc.trans (to_state hstep hnone)⟩

theorem atStartup_ev {Q L m X g k e d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some e)
    (hat : AtStartup Q L X g k d) (hu : ∀ f, e.kind ≠ .ub f) :
    Startup.Ev L g d e := by
  obtain ⟨_, hs⟩ := hat
  exact start_ev hp hX he hs hu

theorem atStartup_occurs_pc {Q L m X g k ev d} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hat : AtStartup Q L X g k d) (hn : Occurs L X g k ev) (hu : ∀ f, ev.kind ≠ .ub f) :
    ev.pc = d.site.pc := by
  obtain ⟨_, hs⟩ := hat
  obtain ⟨s, hs', hpc, -⟩ := hn.site hp hX hf hu
  rw [hs] at hs'
  obtain rfl := Option.some.inj (Option.some.inj hs')
  exact hpc

theorem atStartup_time_allocWr {Q L X g d} (hat : AtStartup Q L X g (X.tr g).length d)
    (h : d.site = .allocWr) : Sched.threadTime (schedule Q L) X g = 4 := by
  obtain ⟨c, hs⟩ := hat
  rw [end_time hs, (siteTime_startup d c).2.1 h]

theorem atStartup_time_bar0 {Q L X g d} (hat : AtStartup Q L X g (X.tr g).length d)
    (h : d.site = .bar0) : Sched.threadTime (schedule Q L) X g = 10 := by
  obtain ⟨c, hs⟩ := hat
  rw [end_time hs, (siteTime_startup d c).2.2 h]

theorem startup_block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : e.pc < 27) (hb : e.pc ∈ Lib.blockPcs)
    (hstep : ∀ s : Startup.D, (∀ r, s.site ≠ .enter r) → s.site.pc = e.pc →
      ∃ s', Startup.succ L g s e = some (some s') ∧ (∀ r, s'.site ≠ .enter r) ∧
        (isWarpAt s'.site.pc = true → (s.site.pc, s'.site.pc) ∈ Lib.pairs)) :
    Lib.BlockFacts (schedule Q L).code (CollAt Q L) X g k e := by
  obtain ⟨σ, hs, -⟩ := event_table hf hX hp he hu
  have pc := Frame.event_pcU (fun g hg => thread_sound hp hg) hX he hs hu
  obtain ⟨s, n, rfl⟩ := (state_role σ).startup (by omega)
  have inv := (reached_table hf (Frame.lt_of_get hX he) nu hs).1
  have hne : ∀ r, s.site ≠ .enter r := fun r h => by
    have := inv
    simp [Code.gatedExit_none] at this
    simp [Startup.enterOf, h] at this
  have step := Frame.stateAt_succ (C := thread Q L) (X := X) (show (X.tr g)[k]? = some e from he)
  rw [hs] at step
  change e.pc = s.site.pc at pc
  obtain ⟨s', hs', hne', hw⟩ := hstep s hne pc.symm
  simp only [thread, Code.roleThread, Code.counted, Code.toMachine, Code.glue, hs', Option.map_some,
    Option.bind_some] at step
  have en0 : Startup.enterOf s' = none := by
    obtain ⟨site, tm', x', w'⟩ := s'
    cases site <;> first | rfl | exact absurd rfl (hne' _)
  have en : (Startup.code Q L g).enter (Code.withStubs (frag Q L g) Startup.Entry.pc)
      (Code.gatedExit Startup.enterOf (sel L g)) s' = .inl s' :=
    Code.enter_none (Code.gatedExit_none.mpr en0)
  simp only [en] at step
  exact Lib.BlockFacts.of_step hs (Lib.not_coll hb pc) step
    (fun h2 => pc ▸ hw (collAt_iff_warp.mp h2))

theorem startup_bars_shfl {Q L m X z} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (nu : NoUbBefore X z (X.tr z).length)
    (hat : Lib.StateAt (schedule Q L).code X z (X.tr z).length fun σ =>
      ((schedule Q L).code z).pc σ = 17) : (X.tr z).countP (Execution.isBarId 0) = 2 := by
  obtain ⟨σ, hs, h17⟩ := hat
  have h17' : ((thread Q L z).pc σ) = 17 := h17
  obtain ⟨s, n, rfl⟩ := (state_role σ).startup (by omega)
  have c := (startup_counts hp hX le_rfl hs nu).first
  have h := fcount hs (.bar 0)
  rw [List.take_length, cls_bar] at h
  have hsite : s.site = .shfl := by
    change s.site.pc = 17 at h17'
    obtain ⟨site, tm, x, w⟩ := s
    cases site
    case shfl => rfl
    case enter r => cases r <;> simp [Startup.Site.pc, Startup.Entry.pc] at h17'
    all_goals exact absurd h17' (by simp only [Startup.Site.pc]; decide)
  rw [hsite] at c
  exact h.symm.trans c

theorem startup_noUb_early {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (base : Iface.BaseRead L X)
    (hg : g < L.threads) (he : X.get (g, k) = some e)
    (early : ∀ j ≤ k, ∀ e', X.get (g, j) = some e' → e'.pc < 27) (f : Fault) :
    e.kind ≠ .ub f := by
  have nu := Frame.noUbBefore_of_get hX he
  refine lane_noUb hp hX hf base hg he (Rest := fun _ => False) ?_ ?_ (fun _ _ _ h => h.elim)
    (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim) f
  case refine_2 =>
    intro σ _ hpc
    exact Or.inl ((state_role σ).startup (by rw [← hpc]; exact early k le_rfl e he))
  intro j d hj hd
  left
  have hk' : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hj' : j < (X.tr g).length := by omega
  obtain ⟨ej, hej⟩ : ∃ ej, X.get (g, j) = some ej := ⟨_, List.getElem?_eq_getElem hj'⟩
  have hu : ∀ f, ej.kind ≠ .ub f := fun f => nu j hj ej hej f
  have pc := Frame.event_pcU (fun g hg => thread_sound hp hg) hX hej hd hu
  have lt := early j hj.le ej hej
  exact (state_role d).startup (by rw [← pc]; exact lt)

end

end PTX.Kernels.InklingRelDecode.Proof.Common.RoleView
