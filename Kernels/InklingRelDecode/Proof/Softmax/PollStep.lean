-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Spec
public import Lemmas.V5.Machine
public import Kernels.InklingRelDecode.Proof.Iface.Objects
import Kernels.InklingRelDecode.Proof.Lib.Word32
import Lemmas.V5.Core.Tmpl
import Mathlib.Tactic.IntervalCases
import Lemmas.Register.EventRegFrame
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Softmax.Sites
public import Kernels.InklingRelDecode.Proof.Softmax.Data.W1Inp
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Assumptions
import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
import Kernels.InklingRelDecode.Proof.Common.Export.V5Ops
import Kernels.InklingRelDecode.Proof.Common.BarPhasedW
import Kernels.InklingRelDecode.Proof.Cert.Shard4
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Core.Exec
public import Kernels.InklingRelDecode.Proof.Softmax.RescaleChoice
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Ev
import Kernels.InklingRelDecode.Proof.Cert.Shard1
import Kernels.InklingRelDecode.Proof.Cert.Shard2
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Lemmas.V5.Cert.SymExec
import Tactics.KernelRfl
import Kernels.InklingRelDecode.Proof.Cert.Shard3

/-! ## Softmax.PollStep -/

section

public section

/-! # The round of the score poll along one event

The count of successful polls at pc 1257 grows by one at a successful poll and stays at any other
event. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX

theorem poll_step {X : Execution} {g k : Nat} {ev : Event} (he : X.get (g, k) = some ev) :
    V5.pollRound 1257 ((X.tr g).take (k + 1)) =
      V5.pollRound 1257 ((X.tr g).take k) + (if V5.okPollAt 1257 ev = true then 1 else 0) := by
  have h : (X.tr g)[k]? = some ev := he
  rw [V5.pollRound, V5.pollRound, List.take_add_one, h, List.countP_append]
  simp

theorem poll_same {X : Execution} {g k : Nat} {ev : Event} (he : X.get (g, k) = some ev)
    (ne : ev.pc ≠ 1257) :
    V5.pollRound 1257 ((X.tr g).take (k + 1)) = V5.pollRound 1257 ((X.tr g).take k) := by
  rw [poll_step he]
  obtain ⟨p, kd⟩ := ev
  have : V5.okPollAt 1257 ⟨p, kd⟩ = false := by
    cases kd <;> simp only [V5.okPollAt]
    rename_i a b ok c d
    cases ok <;> simp
    exact fun h => ne h
  simp [this]

theorem poll_mono {X : Execution} {g k k' : Nat} (h : k ≤ k') :
    V5.pollRound 1257 ((X.tr g).take k) ≤ V5.pollRound 1257 ((X.tr g).take k') :=
  by
  have : (X.tr g).take k = ((X.tr g).take k').take k := by rw [List.take_take, Nat.min_eq_left h]
  rw [V5.pollRound, V5.pollRound, this]
  exact (List.take_sublist _ _).countP_le

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Export.PollKeep -/

section

/-! # An event that is not a score poll keeps the lane's round -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

/-- **An event of another pc leaves the count of successful score polls unchanged.** -/
public theorem poll_keep {X : Execution} {g k : Nat} {ev : Event} (he : X.get (g, k) = some ev)
    (ne : ev.pc ≠ 1257) :
    V5.pollRound 1257 ((X.tr g).take (k + 1)) = V5.pollRound 1257 ((X.tr g).take k) :=
  poll_same he ne

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.EpiChain -/

section

/-! # The epilogue's load and the shuffle before it

The wait for the accumulator load (pc 2608) follows the load (pc 2607) directly, which writes its
words into the registers 1763 to 1826 and keeps the others; the load follows the shuffle of pc
2603 and three local steps that write the registers 1827 to 1830, not 1761. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof PTX.Assumption Lib

variable {L : Launch} {g : Nat}

set_option maxRecDepth 100000

/-- A listed register holds the value at its position, when the registers are distinct. -/
private theorem setRegs_get : ∀ (ds : List Nat) (vs : List Value) (t : TState) (p : Nat) (r : Nat)
    (v : Value), ds.Nodup → ds[p]? = some r → vs[p]? = some v →
      (setRegs t ds vs).regs r = some v
  | [], _, _, _, _, _, _, hr, _ => by simp at hr
  | _ :: _, [], _, _, _, _, _, _, hv => by simp at hv
  | d :: ds, v' :: vs, t, 0, r, v, hnd, hr, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hv
    rw [← hr, ← hv]
    show (setRegs (setReg t d v') ds vs).regs d = some v'
    rw [EventFrame.setRegs_regs_of_not_mem (List.nodup_cons.mp hnd).1]
    simp [setReg]
  | d :: ds, v' :: vs, t, p + 1, r, v, hnd, hr, hv => by
    simp only [List.getElem?_cons_succ] at hr hv
    exact setRegs_get ds vs (setReg t d v') p r v (List.nodup_cons.mp hnd).2 hr hv

public theorem fires_tcWaitLd_next {A : List Assumption} {t u : TState} {pc : Nat} {e : Event}
    (hf : Fires pc (eventTmpl A L g t .tcWaitLd) e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, tcTmpl, ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hf
  by_cases hb : L.block % 32 = 0 <;> simp [hb, Fires] at hf
  exact hf.2

private def ldWin : List (Nat × Nat) := [(2608, 2608)]

private theorem ld_fwd : fwdOk ldWin [] = true := by decide +kernel
private theorem ld_enter : enterOk ldWin 0 = true := by decide +kernel
private theorem ld_zero : inS ldWin 0 = false := by decide +kernel
private theorem ld_events : ∀ q ∈ entryEvents ldWin, q = 2607 ∨ q = 2608 := by decide +kernel
/-- **The wait for the accumulator load comes right after the load**: the state before it is the
state after the load, which wrote the words into the registers 1763 to 1826. -/
public theorem after_ld {X : Execution} {s : TState} (hl : Iface.LaneState L X g s)
    (hpc : s.pc = 2608) :
    ∃ k a vals sh s', X.get (g, k) = some ⟨2607, .tc (.ld a vals sh)⟩ ∧ Iface.LaneState L X g s' ∧
      s'.pc = 2607 ∧ vals.length = 64 ∧ (∀ j, j < 64 → s.regs (1763 + j) = vals[j]?) ∧
      s.regs 1761 = s'.regs 1761 := by
  have hin : inS ldWin s.pc = true := by simp [inS, ldWin, hpc]
  obtain ⟨k, e, t0, hk, hr1, -, hev, hin0, hrt, -⟩ := lane_set ld_fwd ld_enter ld_zero hl hin
  obtain ⟨s', hls, hes⟩ := lane_pre hk hr1
  have hspc := EventFrame.estep_source_pc hes
  have h0 : t0.pc = 2608 := by simp [inS, ldWin] at hin0; omega
  obtain ⟨ins, hc, hnl, hf⟩ := EventFrame.estep_event_source hes
  rcases ld_events e.pc (by simpa [entryEvents] using hev) with h | h
  · have hs' : s'.pc = 2607 := by omega
    rw [hs', (show kernel.code[2607]? = _ from (code_at% 2607))] at hc
    obtain rfl := (Option.some.inj hc).symm
    have hw : Assumptions.all.any (·.tcLdWait s'.pc) = false := by rw [hs']; decide +kernel
    obtain ⟨a, vals, hlen, rfl, ht0⟩ := V5.Core.fires_tcLd (fun s => by simp) hf hw
    have hss : t0 = s := by
      rcases Relation.ReflTransGen.cases_head hrt with h1 | ⟨c1, hc1, -⟩
      · exact h1
      · exact absurd hc1 (no_tau_at_event (by rw [h0]; exact (code_at% 2608)) rfl)
    subst hss
    rw [hs'] at hk
    have hlen' : vals.length = 64 := by simpa using hlen
    refine ⟨k, a, vals, _, s', hk, hls, hs', hlen', fun j hj => ?_, ?_⟩
    · obtain ⟨v, hv⟩ : ∃ v, vals[j]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [ht0, hv]
      refine setRegs_get _ vals _ j _ v (by decide) ?_ hv
      interval_cases j <;> rfl
    · rw [ht0, EventFrame.setRegs_regs_of_not_mem (r := 1761) (by decide)]
      rfl
  · exfalso
    have hs' : s'.pc = 2608 := by omega
    rw [hs', (show kernel.code[2608]? = _ from (code_at% 2608))] at hc
    obtain rfl := (Option.some.inj hc).symm
    have := fires_tcWaitLd_next hf
    rw [this] at h0
    simp [PTX.next] at h0
    omega

private def shWin : List (Nat × Nat) := [(2604, 2607)]

private theorem sh_fwd : fwdOk shWin [1761] = true := by decide +kernel
private theorem sh_enter : enterOk shWin 0 = true := by decide +kernel
private theorem sh_zero : inS shWin 0 = false := by decide +kernel
private theorem sh_events : ∀ q ∈ entryEvents shWin, q = 2603 ∨ q = 2607 := by decide +kernel
private theorem sh_keep : (match kernel.code[2603]? with
    | some ins => [1761].all (fun r => !(EventFrame.eventWrites ins.op).contains r)
    | none => true) = true := by decide +kernel

/-- **The register 1761 is the one before the shuffle of pc 2603** at the load of pc 2607. -/
public theorem before_ld {X : Execution} {s : TState} (hl : Iface.LaneState L X g s)
    (hpc : s.pc = 2607) :
    ∃ s', Iface.LaneState L X g s' ∧ s'.pc = 2603 ∧ s.regs 1761 = s'.regs 1761 := by
  have hin : inS shWin s.pc = true := by simp [inS, shWin, hpc]
  obtain ⟨k, e, t0, hk, hr1, -, hev, hin0, hrt, hkeep⟩ :=
    lane_set sh_fwd sh_enter sh_zero hl hin
  obtain ⟨s', hls, hes⟩ := lane_pre hk hr1
  have hspc := EventFrame.estep_source_pc hes
  obtain ⟨ins, hc, hnl, hf⟩ := EventFrame.estep_event_source hes
  rcases sh_events e.pc (by simpa [entryEvents] using hev) with h | h
  · have hs' : s'.pc = 2603 := by omega
    refine ⟨s', hls, hs', ?_⟩
    rw [hkeep 1761 (by simp), estep_keeps hes ins hc 1761]
    have := sh_keep
    rw [← hs'] at this
    rw [hc] at this
    simpa using List.all_eq_true.mp this 1761 (by simp)
  · exfalso
    have hs' : s'.pc = 2607 := by omega
    rw [hs', (show kernel.code[2607]? = _ from (code_at% 2607))] at hc
    obtain rfl := (Option.some.inj hc).symm
    have hw : Assumptions.all.any (·.tcLdWait s'.pc) = false := by rw [hs']; decide +kernel
    obtain ⟨a, vals, hlen, rfl, ht0⟩ := V5.Core.fires_tcLd (fun s => by simp) hf hw
    rw [ht0, EventFrame.setRegs_pc] at hin0
    simp [inS, shWin, PTX.next, hs'] at hin0
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Ev -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX Control MbarRow RowCert

/-- The three observable mbarrier shapes, indexed by the current loop iteration. -/
@[expose] def ObjectEv (L : Launch) (g i : Nat) (s : Site) (ev : Event) : Prop :=
  match s with
  | .waitS => Wait ev (loc L g (Iface.sReady (slot2 i))) (i/2%2)
  | .waitO => Wait ev (loc L g Iface.oDone) ((i+1)%2)
  | .arrive => Arrive ev (loc L g (Iface.pReady (slot2 i))) 0
  | _ => True

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Export.PredBar -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX Control

set_option maxRecDepth 10000 in
/-- The mandatory rendezvous follows a skipped decision, the store wait, or the setup. -/
public theorem pred_bar20 {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.bar20) :
    (d.site=.shfl12 ∧ ∃ m sent b c recv ok, ev.kind=.shfl m sent b c recv ok ∧
      skipRescale L g sent recv=true) ∨ d.site=.waitStO ∨ (d.site=.shfl6 ∧ dn.i=0) := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | exact .inr (.inr ⟨rfl,‹_›⟩) | exact .inr (.inl rfl) |
    exact .inl ⟨rfl,_,_,_,_,_,_,by assumption,by simpa using ‹skipRescale _ _ _ _ = true›⟩

set_option maxRecDepth 10000 in
/-- The P store follows the rendezvous, in one round. -/
public theorem pred_tmemSt {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.tmemSt) :
    d.site=.bar20 ∧ d.i=dn.i := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | exact ⟨rfl,rfl⟩

set_option maxRecDepth 10000 in
public theorem pred_stO {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.stO) :
    d.site=.bar24 := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | rfl

set_option maxRecDepth 10000 in
public theorem pred_waitStO {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn)) (site : dn.site=.waitStO) :
    d.site=.stO := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals first | (simp at site; done) | rfl

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.TcLag -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX Control

set_option maxRecDepth 100000

private theorem time_loop_TcLag (s : Site) (i : Nat) (v : Carry) (h1 : s ≠ .setMaxReg)
    (h2 : s ≠ .bar0)
    (h3 : ∀ j, s ≠ .pre j) (h4 : s ≠ .epilogue) :
    time ⟨s, i, v⟩ = Lib.Slots.softmax i + s.position := by
  unfold time
  split <;> simp_all

private theorem coll_sites (s : Site) (h : s.pc ∈ Lib.loopTcPcs) :
    s = .ldS ∨ s = .waitLd ∨ s = .ldO ∨ s = .waitLdO ∨ s = .stO ∨ s = .waitStO ∨ s = .tmemSt ∨
      s = .tmemWait := by
  simp only [Lib.loopTcPcs, List.mem_cons, List.not_mem_nil, or_false] at h
  cases s <;> simp (config := {decide := true}) [Site.pc] at h ⊢
  all_goals (rename_i j; have := j.isLt; omega)

/-- The comparison of the two sites, with the clash the rescale decision allows. -/
private def LagGoal (sh sE : Site) (ih iE R RE : Nat) (vh vE : Carry) : Prop :=
  (time ⟨sh, ih, vh⟩ ≤ time ⟨sE, iE, vE⟩ ∧ (sh.pc ∉ Lib.loopTcPcs →
    time ⟨sh, ih, vh⟩ < time ⟨sE, iE, vE⟩)) ∨
    (sE = .ldO ∧ (sh = .bar20 ∨ sh = .tmemSt) ∧ ih = iE ∧ R = RE)

private def SameVec (sh sE : Site) (ih iE R RE : Nat) : Prop :=
  softCount sh ih R 1265 = softCount sE iE RE 1265 ∧
  softCount sh ih R 1298 = softCount sE iE RE 1298 ∧
  softCount sh ih R 2260 = softCount sE iE RE 2260 ∧
  softCount sh ih R 2261 = softCount sE iE RE 2261 ∧
  softCount sh ih R 2328 = softCount sE iE RE 2328 ∧
  softCount sh ih R 2329 = softCount sE iE RE 2329 ∧
  softCount sh ih R 1009 = softCount sE iE RE 1009 ∧
  softCount sh ih R 1010 = softCount sE iE RE 1010

private theorem main_a {sh sE : Site} {ih iE R RE : Nat} {vh vE : Carry}
    (hs : sE = .ldS ∨ sE = .waitLd ∨ sE = .ldO ∨ sE = .waitLdO)
    (h1 : ∀ j, sh ≠ .pre j) (h2 : ∀ j, sh ≠ .nxt j) (h3 : sh ≠ .setMaxReg) (h4 : sh ≠ .bar0)
    (h5 : sh ≠ .epilogue) (vec : SameVec sh sE ih iE R RE)
    (vis : visited sh = true → 1 ≤ R) (visE : visited sE = true → 1 ≤ RE)
    (prevE : needsPrevious sE = true → 0 < iE) : LagGoal sh sE ih iE R RE vh vE := by
  unfold LagGoal
  unfold SameVec at vec
  simp only [Lib.loopTcPcs, List.mem_cons, List.not_mem_nil, or_false]
  cases sh
  case pre j => exact absurd rfl (h1 j)
  case nxt j => exact absurd rfl (h2 j)
  case setMaxReg => exact absurd rfl h3
  case bar0 => exact absurd rfl h4
  case epilogue => exact absurd rfl h5
  all_goals
    rcases hs with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [softCount, afterLdS, afterWaitLd, afterTmemSt,
      afterTmemWait, time, Site.position, Lib.Slots.softmax,
      Lib.Slots.frame, Lib.Slots.stride] at vec vis visE prevE ⊢ <;> omega

private theorem main_b {sh sE : Site} {ih iE R RE : Nat} {vh vE : Carry}
    (hs : sE = .stO ∨ sE = .waitStO ∨ sE = .tmemSt ∨ sE = .tmemWait)
    (h1 : ∀ j, sh ≠ .pre j) (h2 : ∀ j, sh ≠ .nxt j) (h3 : sh ≠ .setMaxReg) (h4 : sh ≠ .bar0)
    (h5 : sh ≠ .epilogue) (vec : SameVec sh sE ih iE R RE)
    (vis : visited sh = true → 1 ≤ R) (visE : visited sE = true → 1 ≤ RE)
    (prevE : needsPrevious sE = true → 0 < iE) : LagGoal sh sE ih iE R RE vh vE := by
  unfold LagGoal
  unfold SameVec at vec
  simp only [Lib.loopTcPcs, List.mem_cons, List.not_mem_nil, or_false]
  cases sh
  case pre j => exact absurd rfl (h1 j)
  case nxt j => exact absurd rfl (h2 j)
  case setMaxReg => exact absurd rfl h3
  case bar0 => exact absurd rfl h4
  case epilogue => exact absurd rfl h5
  all_goals
    rcases hs with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [softCount, afterLdS, afterWaitLd, afterTmemSt,
      afterTmemWait, time, Site.position, Lib.Slots.softmax,
      Lib.Slots.frame, Lib.Slots.stride] at vec vis visE prevE ⊢ <;> omega

/-- A loop collective is at its round's clock. -/
public theorem time_coll {d : D} (h : d.site.pc ∈ Lib.loopTcPcs) : 1266 ≤ time d := by
  obtain ⟨s, i, v⟩ := d
  simp only [Lib.loopTcPcs, List.mem_cons, List.not_mem_nil, or_false] at h
  cases s <;> simp (config := {decide := true}) [Site.pc, time, Site.position,
    Lib.Slots.softmax, Lib.Slots.frame, Lib.Slots.stride] at h ⊢ <;> omega

private theorem main {sh sE : Site} {ih iE R RE : Nat} {vh vE : Carry}
    (hs : sE.pc ∈ Lib.loopTcPcs)
    (h1 : ∀ j, sh ≠ .pre j) (h2 : ∀ j, sh ≠ .nxt j) (h3 : sh ≠ .setMaxReg) (h4 : sh ≠ .bar0)
    (h5 : sh ≠ .epilogue) (vec : SameVec sh sE ih iE R RE)
    (vis : visited sh = true → 1 ≤ R) (visE : visited sE = true → 1 ≤ RE)
    (prevE : needsPrevious sE = true → 0 < iE) : LagGoal sh sE ih iE R RE vh vE := by
  rcases coll_sites _ hs with h | h | h | h | h | h | h | h <;> subst h
  · exact main_a (by simp) h1 h2 h3 h4 h5 vec vis visE prevE
  · exact main_a (by simp) h1 h2 h3 h4 h5 vec vis visE prevE
  · exact main_a (by simp) h1 h2 h3 h4 h5 vec vis visE prevE
  · exact main_a (by simp) h1 h2 h3 h4 h5 vec vis visE prevE
  all_goals exact main_b (by simp) h1 h2 h3 h4 h5 vec vis visE prevE

/-- **A lane of a CTA with the same earlier collective events as a lane at a loop collective is no
later in the round**, unless it has decided the rescale the other way. -/
public theorem soft_lag {dh dE : D} {R RE : Nat} (hE : dE.site.pc ∈ Lib.loopTcPcs)
    (vec : ∀ P ∈ Lib.dataPcs, softCount dh.site dh.i R P = softCount dE.site dE.i RE P)
    (vis : visited dh.site = true → 1 ≤ R) (visE : visited dE.site = true → 1 ≤ RE)
    (prevE : needsPrevious dE.site = true → 0 < dE.i) (ep : dh.site ≠ .epilogue) :
    (time dh ≤ time dE ∧ (dh.site.pc ∉ Lib.loopTcPcs → time dh < time dE)) ∨
      (dE.site = .ldO ∧ (dh.site = .bar20 ∨ dh.site = .tmemSt) ∧ dh.i = dE.i ∧ R = RE) := by
  have late := time_coll hE
  obtain ⟨sh, ih, vh⟩ := dh
  obtain ⟨sE, iE, vE⟩ := dE
  simp only at hE vec vis visE prevE ep late ⊢
  have sv : SameVec sh sE ih iE R RE := by
    simp only [Lib.dataPcs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at vec
    obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, -⟩ := vec
    exact ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩
  cases sh
  case pre j =>
    left
    have := j.isLt
    simp only [time, Site.pc, Lib.loopTcPcs, List.mem_cons, List.not_mem_nil, or_false] at late ⊢
    omega
  case bar0 | setMaxReg =>
    left
    simp only [time, Lib.Slots.reuse, Lib.Slots.enter, Site.pc, Lib.loopTcPcs, List.mem_cons,
      List.not_mem_nil, or_false] at late ⊢
    omega
  case nxt j =>
    have sw : SameVec .waitS sE ih iE R RE := by
      unfold SameVec at sv ⊢
      simpa [softCount, afterLdS, afterWaitLd, afterTmemSt, afterTmemWait] using sv
    rcases main (vh := vh) (vE := vE) hE (by simp) (by simp) (by simp) (by simp) (by simp) sw
      (by simp [visited]) visE prevE with ⟨l, -⟩ | ⟨-, h, -⟩
    · left
      have := j.isLt
      refine ⟨?_, fun _ => ?_⟩ <;>
        simp only [time, Site.position, Lib.Slots.softmax, Lib.Slots.frame, Lib.Slots.stride]
          at l ⊢ <;> omega
    · simp at h
  case epilogue => exact absurd rfl ep
  all_goals
    rcases main (vh := vh) (vE := vE) hE (by simp) (by simp) (by simp) (by simp) (by simp) sv
      vis visE prevE with h | h
    · exact .inl h
    · exact .inr h

/-- A loop collective has made as many events at pc 1010 as its round. -/
public theorem count_1010 {d : D} (R : Nat) (h : d.site.pc ∈ Lib.loopTcPcs) :
    softCount d.site d.i R 1010 = d.i := by
  rcases coll_sites _ h with h | h | h | h | h | h | h | h <;> simp [softCount, h, afterTmemWait]

/-- A loop collective is in a round of the loop. -/
public theorem coll_i_lt {e t} {d : D} (hi : Inv e t d) (h : d.site.pc ∈ Lib.loopTcPcs) :
    d.i < e.limit := by
  obtain ⟨s, i, v⟩ := d
  have := hi.loop
  rcases coll_sites _ h with h | h | h | h | h | h | h | h <;> subst h <;>
    exact this (by simp) (by simp) (by simp) (by simp)

/-- **Every Softmax clock is at most the epilogue's** in a launch of fewer than `2^31` blocks. -/
public theorem time_le_finish {e t} {d : D} (hi : Inv e t d) :
    time d ≤ Lib.Slots.finish ∧ (d.site ≠ .epilogue → time d < Lib.Slots.finish) := by
  have lim := hi.entry.limitEq
  have bnd := hi.bound
  obtain ⟨s, i, v⟩ := d
  simp only at bnd
  refine ⟨?_, fun hne => ?_⟩ <;>
  cases s <;> simp (config := {decide := true}) only [time, Site.position, Lib.Slots.finish,
    Lib.Slots.softmax, Lib.Slots.frame, Lib.Slots.stride, Lib.Slots.enter, Lib.Slots.reuse] at * <;>
    split at lim <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.TcNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX Control

set_option maxRecDepth 100000

private theorem time_loop_TcNext (s : Site) (i : Nat) (v : Carry) (h1 : s ≠ .setMaxReg)
    (h2 : s ≠ .bar0)
    (h3 : ∀ j, s ≠ .pre j) (h4 : s ≠ .epilogue) :
    time ⟨s, i, v⟩ = Lib.Slots.softmax i + s.position := by
  unfold time
  split <;> simp_all

private theorem time_pre (j : Fin 64) (i : Nat) (v : Carry) :
    time ⟨.pre j, i, v⟩ = 293 + 4 * j.val := rfl
private theorem time_bar0 (i : Nat) (v : Carry) : time ⟨.bar0, i, v⟩ = Lib.Slots.reuse := rfl
private theorem time_set (i : Nat) (v : Carry) : time ⟨.setMaxReg, i, v⟩ = Lib.Slots.enter := rfl

private theorem loop_ge (e : Entry) (t i : Nat) (v : Carry) (h : i < 2^31) :
    Lib.Slots.softmax i ≤ time ⟨loopSite e t i, i, v⟩ := by
  unfold loopSite
  split_ifs <;> simp only [time, Site.position, Lib.Slots.softmax, Lib.Slots.frame,
    Lib.Slots.stride, Lib.Slots.finish] <;> omega

private theorem round_lt {e t} {d : D} (hi : Inv e t d) (h : d.site ≠ .epilogue)
    (a : d.site ≠ .setMaxReg) (b : d.site ≠ .bar0) (c : ∀ j, d.site ≠ .pre j) : d.i < 2^31 := by
  have := hi.loop h a b c
  have lim := hi.entry.limitEq
  split at lim <;> omega

/-- **A step of the Softmax control never lowers the clock, and raises it at every collective
`tcgen05` site and half-CTA rendezvous.** -/
public theorem time_next {e L g d dn ev} (hi : Inv e (g % L.block) d)
    (h : Control.next e L g d ev = some (some dn)) :
    time d ≤ time dn ∧ (d.site.pc ∈ Lib.loopTcPcs ∨ d.site.pc ∈ Lib.loopBarPcs →
      time d < time dn) := by
  obtain ⟨s, i, v⟩ := d
  have lim := hi.entry.limitEq
  have bnd := hi.bound
  have pre := hi.pre
  have init := hi.init
  have loop := hi.loop
  simp only at lim bnd pre init loop
  have small : e.limit < 2^31 := by split at lim <;> omega
  cases s <;> simp only [Control.next, advance] at h
  all_goals repeat' split at h
  all_goals try contradiction
  all_goals cases h
  all_goals refine ⟨?_, fun hm => ?_⟩
  all_goals try simp (config := {decide := true}) only [
    reduceCtorEq,
    true_implies, ne_eq, not_false_eq_true, implies_true, time_pre, time_bar0, time_set,
    time_loop_TcNext, Site.pc, Lib.loopTcPcs, Lib.loopBarPcs,
    List.mem_cons, List.not_mem_nil, or_false] at *
  all_goals try simp only [Site.position] at *
  all_goals first
    | omega
    | (refine Nat.le_trans ?_ (loop_ge _ _ _ _ (by omega))
       simp only [Lib.Slots.softmax, Lib.Slots.frame, Lib.Slots.stride]
       omega)
    | (refine Nat.lt_of_lt_of_le ?_ (loop_ge _ _ _ _ (by omega))
       simp only [Lib.Slots.softmax, Lib.Slots.frame, Lib.Slots.stride]
       omega)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.BarCap -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX Control

private theorem site_hit (s : Site) : s.pc ∈ Lib.barOneSites ↔ s = .bar0 := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

private theorem cap2 : Lib.barCap 2 = Lib.Slots.finish + 276 := by simp [Lib.barCap]

private theorem cap1 : Lib.barCap 1 = 289 := by simp [Lib.barCap, Lib.Slots.reuse]

/-- **A Softmax state's clock against the generations of barrier 1.** -/
public theorem bar_cap {e t} {d : D} (hi : Inv e t d) :
    Lib.BarCapAt (time d) d.site.pc (publicationPhase d.site) := by
  refine ⟨fun hb => ?_, fun _ => ?_⟩
  · rw [site_hit] at hb
    rw [hb]
    decide
  have fin := time_le_finish hi
  rw [site_hit]
  obtain ⟨s, i, v⟩ := d
  simp only at fin ⊢
  cases s
  case setMaxReg =>
    have : time (⟨.setMaxReg, i, v⟩ : D) = 285 := rfl
    rw [show publicationPhase .setMaxReg = 1 from rfl, cap1, this]
    simp
  case bar0 =>
    have : time (⟨.bar0, i, v⟩ : D) = 289 := rfl
    rw [show publicationPhase .bar0 = 1 from rfl, cap1, this]
    simp
  all_goals
    rw [show publicationPhase _ = 2 from rfl, cap2]
    refine ⟨by omega, by simp, fun _ => by omega⟩

/-- **A Softmax state is later than the generation it has passed.** -/
public theorem bar_low (d : D) : Lib.BarLow (time d) (publicationPhase d.site) := by
  intro h1 h4
  obtain ⟨s, i, v⟩ := d
  cases s <;> simp (config := {decide := true}) [time, publicationPhase, Lib.barCap,
    Lib.Slots.publish, Lib.Slots.reuse, Lib.Slots.enter, Lib.Slots.softmax, Lib.Slots.finish,
    Lib.Slots.frame, Lib.Slots.stride] at * <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
end

/-! ## Softmax.Export.Scratch -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control

private def stage : Fin 8 → Site
  | 0 => .bar22 | 1 => .shfl7 | 2 => .shfl8 | 3 => .shfl9
  | 4 => .shfl10 | 5 => .store10 | 6 => .bar23 | 7 => .ldL

set_option maxRecDepth 10000 in
private theorem predecessor {ent L g ev} {d dn : D}
    (step : Control.next ent L g d ev=some (some dn))
    (x : Fin 7) (site : dn.site=stage x.succ) : d.site=stage x.castSucc := by
  obtain ⟨s,i,v⟩ := d
  cases s <;> simp only [Control.next,advance,loopSite] at step
  all_goals repeat' split at step
  all_goals cases step
  all_goals fin_cases x <;> first | rfl | contradiction

private theorem prev_event {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ev)
    (clean : ∀ f, ev.kind≠.ub f) (x : Fin 7) (pc : ev.pc=(stage x.succ).pc) :
    ∃ u prev w ent d n, u+1=k ∧ X.get (g,u)=some prev ∧
      V5.Frame.stateAt (thread Q L) X g u=some (some (softState w ent d n)) ∧
      d.site=stage x.castSucc := by
  have nu : ∀ pc f, ev ≠ ⟨pc,.ub f⟩ := fun _ f eq => clean f (congrArg Event.kind eq)
  obtain ⟨s,hs,_⟩ := Frame5.good_stateU (J := fun _ _ => True) (fun g hg => thread_sound hp hg)
    hX he nu ⟨control_tracked hp hX g k (V5.Frame.lt_of_get hX he),fun _ _ => trivial⟩
  have loc := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX he hs clean
  have range : 574<ev.pc ∧ ev.pc<2331 := by rw [pc]; fin_cases x <;> decide
  obtain ⟨w,ent,d,n,rfl⟩ := (loc ▸ state_role s).softmax range.1 range.2
  change ev.pc=d.site.pc at loc
  have only (s : Site) (x : Fin 7) : s.pc=(stage x.succ).pc → s=stage x.succ := by
    revert x
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  have tag := only d.site x (loc.symm.trans pc)
  have late : d≠{} := by rintro rfl; fin_cases x <;> contradiction
  obtain ⟨u,old,cnt,prev,eq,state,get,step⟩ :=
    soft_prev (List.getElem?_eq_some_iff.mp he).1.le late hs
  exact ⟨u,prev,w,ent,old,cnt,eq,get,state,predecessor step x tag⟩

/-- The publishing sync is the immediately preceding event of each scratch load. -/
public theorem read_sync {Q L m X g k a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨2252,.rd a bs⟩) :
    ∃ u, u+1=k ∧ X.get (g,u)=some ⟨2251,.bar 0 (some 128) .sync⟩ := by
  obtain ⟨u,ev,w,ent,d,n,eq,get,hs,site⟩ := prev_event hp hX he (fun _ => nofun) 6 rfl
  have before : u < k := by omega
  obtain ⟨t,ins,o,_,_,hc,fire⟩ := thread_fired hp hX get hs
    (Frame5.noUbBefore_of_get hX he u before ev get)
  change kernel.code[d.site.pc]?=some ins at hc
  change Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev o at fire
  have pc : d.site.pc=2251 := site ▸ rfl
  rw [pc] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2251))
  have shape := Export.V5Ops.fires_barSyncN_imm (id := 0) (n := 128) (by decide) (by decide)
    (by decide) (by decide) (by rw [hp.block]; decide) fire
  exact ⟨u,eq,shape ▸ get⟩

/-- The preceding store has fired in every lane recorded at the publishing sync. -/
public theorem sync_store {Q L m X g k cnt} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g,k)=some ⟨2251,.bar 0 cnt .sync⟩) :
    ∃ u a bs, u+1=k ∧ X.get (g,u)=some ⟨2250,.wr a bs⟩ := by
  obtain ⟨u,ev,w,ent,d,n,eq,get,hs,site⟩ := prev_event hp hX he (fun _ => nofun) 5 rfl
  have before : u < k := by omega
  have good := Frame5.noUbBefore_of_get hX he u before ev get
  obtain ⟨t,ins,o,-,-,hc,fire⟩ := thread_fired hp hX get hs good
  change kernel.code[d.site.pc]?=some ins at hc
  change Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) ev o at fire
  have pc : d.site.pc=2250 := site ▸ rfl
  rw [pc] at hc fire
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2250))
  have loc := EventFrame.fires_source_pc fire
  obtain ⟨a,bs,kind⟩ :=
    Export.V5Ops.fires_st_kind (sp := .shared) (base := 1533) (w := 32) (src := 1534)
      rfl rfl rfl rfl rfl rfl fire good
  obtain ⟨p,kd⟩ := ev
  change p=2250 at loc
  cases loc
  cases kind
  exact ⟨u,a,bs,eq,get⟩

/-- From any publication to a later scratch store of the same lane there
is an intervening counted sync at pc 2241. Walk the four shuffle events
backwards from the store; none of them can be the earlier publication. -/
public theorem scratch_separated {Q L m X g i k a bs c} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (first : X.IsBarrier (g,i) 0 c 2251) (lt : i<k)
    (store : X.get (g,k)=some ⟨2250,.wr a bs⟩) :
    ∃ j, i<j ∧ j<k ∧ X.IsBarrier (g,j) 0 (some 128) 2241 := by
  have backwards (n : Nat) (hn : n<5) {t ev} (get : X.get (g,t)=some ev)
      (cl : ∀ f, ev.kind≠.ub f) (pc : ev.pc=(stage (⟨n,by omega⟩ : Fin 7).succ).pc)
      (it : i<t) : ∃ j, i<j ∧ j<t ∧ X.IsBarrier (g,j) 0 (some 128) 2241 := by
    induction n generalizing t ev with
    | zero =>
      obtain ⟨u,prev,w,ent,d,cnt,rfl,old,state,site⟩ := prev_event hp hX get cl 0 pc
      have clean := Frame5.noUbBefore_of_get hX get u (Nat.lt_succ_self _) prev old
      obtain ⟨_,ins,_,_,_,fetch,fire⟩ := thread_fired hp hX old state clean
      change kernel.code[d.site.pc]?=some ins at fetch
      change Fires d.site.pc _ prev _ at fire
      have pos : d.site.pc=2241 := site ▸ rfl
      rw [pos] at fetch fire
      obtain rfl := Option.some.inj (fetch.symm.trans (code_at% 2241))
      have kind := Export.V5Ops.fires_barSyncN_imm (id := 0) (n := 128) (by decide) (by decide)
        (by decide) (by decide) (by rw [hp.block]; decide) fire
      cases kind
      refine ⟨u,?_,Nat.lt_succ_self _,old⟩
      have ne : i≠u := by
        rintro rfl
        change X.get _=_ at first
        rw [old] at first
        cases first
      omega
    | succ n ih =>
      obtain ⟨u,prev,w,ent,d,cnt,rfl,old,state,site⟩ :=
        prev_event hp hX get cl ⟨n+1,by omega⟩ pc
      have clean := Frame5.noUbBefore_of_get hX get u (Nat.lt_succ_self _) prev old
      have pos := Frame5.event_pcU (fun g hg => thread_sound hp hg) hX old state clean
      change prev.pc=d.site.pc at pos
      rw [site] at pos
      have iu : i<u := by
        have ne : i≠u := by
          rintro rfl
          change X.get _=_ at first
          rw [old] at first
          cases first
          have bounds : ∀ z : Fin 7, z.val<5 → (stage z.castSucc).pc<2251 := by decide
          have := bounds ⟨n+1,by omega⟩ hn
          change 2251=_ at pos
          omega
        omega
      obtain ⟨j,ij,ju,bar⟩ := ih (by omega) old clean pos iu
      exact ⟨j,ij,by omega,bar⟩
  exact backwards 4 (by decide) store (fun _ => nofun) rfl lt

/-- Every scratch store at pc 2250 is a weak store. -/
public theorem scratch_store_weak {L m X h u dst ys}
    (hX : Consistent L kernel Assumptions.all m X)
    (wr : X.get (h,u)=some ⟨2250,.wr dst ys⟩) : ¬ dst.Strong := by
  obtain ⟨_,bad⟩|⟨_,_,_,_,code,fire⟩ := V5.Core.get_source hX wr
  · cases bad
  cases Option.some.inj (code.symm.trans (code_at% 2250))
  exact WeakAccess.fires_write_weak fire rfl

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.ScaleDecl -/

section

/-! # The scale multiplication of pc 601 is not declined

`mul.f32` of the scale register (525, the launch's scale parameter) by a constant. The register is
a datum of the launch (`scaleVal_float`), kept from the state before the setup's first barrier to
pc 601, and the constant is a number. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX.V5.Step (readERealOpnd_reg readEReal_of_valFloat)
open PTX PTX.Proof PTX.Assumption Data Lib

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

private def scWin : List (Nat × Nat) := [(576, 601)]

private theorem sc_keep : keepOk scWin [525] = true := by decide +kernel
private theorem sc_enter : enterOk scWin 0 = true := by decide +kernel
private theorem sc_zero : inS scWin 0 = false := by decide +kernel
private theorem sc_events : ∀ q ∈ entryEvents scWin, q = 575 := by decide +kernel
private theorem sc_ev : (match kernel.code[575]? with
    | some ins => [525].all (fun r => !(EventFrame.eventWrites ins.op).contains r)
    | none => true) = true := by decide +kernel
private theorem sc_code : (match kernel.code[601]? with
    | some ins => match ins.op with
      | .float f => arith2 .mul 1 f (.reg 525) (.f32imm 1069066811)
      | _ => false
    | none => false) = true := by decide +kernel

private theorem sc_site (s : Site) (h : s.pc = 575) : s = .setMaxReg ∨ s = .bar0 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

/-- **The scale multiplication of pc 601 is not declined.** -/
public theorem scale_decl {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hl : Iface.LaneState L X g t) (hpc : t.pc = 601) {i : Instr}
    (hc : kernel.code[t.pc]? = some i) : execIdealFloat L g t i.op ≠ none := by
  have hin : inS scWin t.pc = true := by simp [inS, scWin, hpc]
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, hkeep⟩ :=
    lane_set_keep sc_keep sc_enter sc_zero hl hin
  have h75 := sc_events e.pc (by simpa [entryEvents] using hev)
  have clean : ∀ f, e.kind ≠ .ub f := by
    intro f h
    obtain ⟨_, _, _, fire⟩ := EventFrame.estep_event_source hes
    exact fires_some_not_ub fire e.pc f (by cases e; simp_all)
  obtain ⟨w, ent, d, n, hs, hsite⟩ := at_site hp hX hk clean (by omega) (by omega)
  obtain ⟨y, hyc, hy⟩ := lateSoft_of_control hs
  obtain ⟨sp, _, hat, _, _, hes'⟩ :=
    Frame5.post_event (fun g hg => lateThread_sound hp hg) hX hk hr1 hy
  have h75' : y.c.site.pc = 575 := by rw [hyc, ← hsite, h75]
  have hsp : sp.regs 525 = some (scaleVal L) := by
    have hm : entryFact L ∈ Ref.SoftmaxVals.dF L y := by
      rcases sc_site _ h75' with hy | hy <;>
        simp [Ref.SoftmaxVals.dF, Ref.SoftmaxVals.dFS, hy]
    exact softVal_dataAt hat _ hm
  have ht : t.regs 525 = some (scaleVal L) := by
    obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes'
    have spc := EventFrame.estep_source_pc hes'
    have hkp : (match kernel.code[e.pc]? with
        | some ins => [525].all (fun r => !(EventFrame.eventWrites ins.op).contains r)
        | none => true) = true := by rw [h75]; exact sc_ev
    rw [spc, hci] at hkp
    rw [hkeep 525 (by simp), estep_keeps hes' ins hci 525
      (by simpa using List.all_eq_true.mp hkp 525 (by simp))]
    exact hsp
  rw [hpc] at hc
  have hcc := sc_code
  rw [hc] at hcc
  simp only at hcc
  cases hop : i.op with
  | float f =>
    rw [hop] at hcc
    refine ideal_mul1 (x := (Q.scale : EReal)) (y := (log2eF32 : EReal)) hcc ?_ ?_
      (mulEReal_real _ _)
    · rw [readERealOpnd_reg ht]; exact readEReal_of_valFloat (scaleVal_float hp)
    · exact readEReal_of_valFloat valFloat_log2e
  | _ => rw [hop] at hcc; simp at hcc

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Shape -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
variable {Q : Params} {L : Launch} {m : Mem0} {g i : Nat} {v : Carry} {e : Entry}
  {ev : Event} {o : Option TState} {t : TState} {ins : Instr}

private theorem shared_reg {r a} (hp : Pre Q L m)
    (hv : t.regs r = some (Ref.Softmax.u32 (L.sharedBase+a)))
    (bound : a < sharedBytes) (aligned : a%8=0) :
    mbarLoc L g t r 0 = .ok (MbarRow.loc L g a) := by
  have range := hp.sharedRange
  have align := hp.sharedAlignment
  have ha : L.sharedBase+a < 2^32 := by omega
  rw [Ref.Softmax.u32, Nat.mod_eq_of_lt ha] at hv
  exact V5.Core.mbarLoc_b32 hv ha (by omega)

private theorem poll {pc dst base par a q} (loc : mbarLoc L g t base 0 =
    .ok (MbarRow.loc L g a)) (reg : t.regs par = some (b32 q)) (small : q < 2)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait dst base 0 (.reg par) true .cta))
      ev o) : RowCert.Wait ev (MbarRow.loc L g a) q := by
  have hb := V5.Core.readBits_b32 (L := L) (g := g) reg (by omega)
  obtain ⟨ok,h⟩ := Export.V5Ops.fires_wait_exact (by rfl) loc hb hf
  refine ⟨ok,?_⟩
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt small] using h

theorem object_shape {y : Data.D} (hp : Pre Q L m) (ht : (softValEx e L g).AtD y t)
    (hc : kernel.code[y.c.site.pc]? = some ins)
    (hf : Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev o) :
    ObjectEv L g y.c.i y.c.site ev := by
  obtain ⟨⟨R, hin, -, ⟨ha, -⟩, -⟩, -⟩ := id ht
  have hF := ha.2.2.2.2.1
  have hC := ha.2.2.2.2.2.1
  obtain ⟨⟨s, i, v⟩, w⟩ := y
  change Ref.Softmax.Ctl e L g ⟨s, i, v⟩ t at hC
  change ObjectEv L g i s ev
  change kernel.code[s.pc]? = some ins at hc
  change Fires s.pc (eventTmpl Assumptions.all L g t ins.op) ev o at hf
  cases s <;> try trivial
  case waitS =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1257))
    simp only [Ref.Softmax.Ctl, Ref.Softmax.RoundRegs] at hC
    obtain ⟨-, -, ⟨-, h874, h875⟩, -⟩ := hC
    apply poll (base := 874) (par := 875) _ h875 (by omega) hf
    apply shared_reg hp (a := 213280 + 8*(i%2))
    · rw [h874]; congr 2; omega
    · change 213280 + 8*(i%2) < 213340; omega
    · omega
  case waitO =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2239))
    simp only [Ref.Softmax.Ctl, Ref.Softmax.Late] at hC
    obtain ⟨-, -, -, -, h1532⟩ := hC
    apply poll (base := 623) (par := 1532) _ h1532 (by omega) hf
    have h623 : t.regs 623 = some (Ref.Softmax.u32 (L.sharedBase + 213312)) :=
      (hF 623 (Ref.Softmax.input_fresh (by simp))).trans hin.2.oDone
    exact shared_reg hp h623 (by decide) (by decide)
  case arrive =>
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1013))
    simp only [Ref.Softmax.Ctl, Ref.Softmax.LoopRegs] at hC
    obtain ⟨-, ⟨-, -, hI, -⟩⟩ := hC
    obtain ⟨x, hx, h2446, h1709⟩ := Data.adr_at (pc := 1013) ht rfl .c1709 (by decide +kernel)
    rw [show Ref.Softmax.rI = 2446 by kernel_rfl, h2446] at hI
    have hxi : x = i % 2 ^ 64 := by
      simp only [Option.some.injEq, V5.Core.b64, Value.bits.injEq, true_and] at hI
      have := congrArg BitVec.toNat hI
      simp only [BitVec.toNat_ofNat] at this
      omega
    apply Export.V5Ops.fires_arrive_exact (b := 0) (n := 1) (by rfl) _ (by rfl) (by rfl) hf
    apply shared_reg hp (a := 213296 + 8*(i%2))
    · rw [h1709, hxi]; congr 2; omega
    · unfold sharedBytes; omega
    · omega

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Export.RcpLate -/

section

/-! # The operand of the reciprocal is not a zero

The epilogue sets `p178` to `l == 0 or NaN` (`setp.equ`, pc 2568) and selects `1.0` or the row sum
`l` by it (`selp`, pc 2601): the reciprocal's operand is `1.0`, or a number the comparison found
different from zero. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof PTX.Assumption Data Lib
open PTX.V5.Step (readEReal_of_valFloat)
open Ref.Vals (setpE idealSetp fcmpBase coreSetp)

variable {L : Launch} {g : Nat}

set_option maxRecDepth 100000

/-- A local step performed the instruction's execution. -/
private theorem exec_of_tau {b t : TState} {op : Op} (hc : kernel.code[b.pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = true) (h : Tau kernel Assumptions.all L g b t) :
    execLocalA Assumptions.all L g b op = .ok t := by
  unfold Tau out at h
  cases hf : b.fault with
  | some f => simp [hf] at h
  | none =>
    simp only [hf, hc, guardHolds, hl, pure, Except.pure, ↓reduceIte] at h
    cases hx : execLocalA Assumptions.all L g b op with
    | error f => simp [hx] at h
    | ok u =>
      simp only [hx, Out.tau.injEq] at h
      rw [h]

private theorem ofDatum_none {d : Exec FVal} (h : readEReal.ofDatum d = none) :
    ∃ b, d = .ok (.nan b) := by
  rcases d with e | c
  · simp [readEReal.ofDatum] at h
  · rcases c with n | q | n | b <;> simp [readEReal.ofDatum, pure, Except.pure] at h ⊢

private theorem readEReal_none_nan {v : Value} (h : readEReal .f32 v = none) :
    ∃ b, classify .f32 v = .ok (.nan b) := by
  cases v with
  | float f x =>
    by_cases hf : f = .f32
    · simp [readEReal, hf, pure, Except.pure] at h
    · simp only [readEReal, hf, ↓reduceIte] at h
      exact ofDatum_none h
  | _ => exact ofDatum_none (by simpa [readEReal] using h)

/-- **A comparison with zero that is false** reads a number (no NaN, no fault). -/
private theorem setp_false_real {v : Value} {fz : Bool}
    (h : setpE (.unord .eq) fz v (.bits 32 (BitVec.ofNat 64 0)) = .ok false) :
    ∃ x : EReal, readEReal .f32 v = some (.ok x) := by
  rcases hv : readEReal .f32 v with _ | e | x
  · exfalso
    obtain ⟨b, hb⟩ := readEReal_none_nan hv
    unfold setpE idealSetp at h
    simp only [fcmpBase, hv, bindRead] at h
    unfold coreSetp at h
    simp [hb, bind, Except.bind] at h
    have hz : classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) := by rfl
    rw [hz] at h
    cases fz <;> cases b <;> simp [FloatInstr.lane, FloatInstr.rule, FloatInstr.compare,
      FloatInstr.flushIn, FCmp.eval, FVal.isNaN, FloatInstr.srcFmt, Layout.flush, pure,
      Except.pure] at h
  · exfalso
    unfold setpE idealSetp at h
    simp [fcmpBase, hv, bindRead] at h
  · exact ⟨x, rfl⟩

/-- **A comparison with zero that is false** reads a number other than zero. -/
private theorem setp_false_ne {v : Value} {x : EReal}
    (h : setpE (.unord .eq) false v (.bits 32 (BitVec.ofNat 64 0)) = .ok false)
    (hx : readEReal .f32 v = some (.ok x)) : x ≠ 0 := by
  have hz : readEReal .f32 (.bits 32 (BitVec.ofNat 64 0)) = some (.ok 0) := by rfl
  unfold setpE idealSetp at h
  simp only [fcmpBase, hx, hz, bindRead] at h
  intro h0
  subst h0
  simp [erealCompare, pure, Except.pure] at h

private abbrev selectRcp : IntInstr :=
  ⟨.selp, .float .f32, false, [some 1762], [.f32imm 1065353216, .reg 1915, .reg 178]⟩

public abbrev sumCompareOp : FloatInstr :=
  { op := .setp (.unord .eq) none, ty := ⟨.f32, 1⟩, dsts := [some 178],
    srcs := [.reg 1915, .f32imm 0] }

/-- The decoded comparison writes the V5 comparison result, including its Core NaN case. -/
public theorem sumCompare {t : TState} {v : Value} (hpc : t.pc = 2568)
    (hr : t.regs 1915 = some v) :
    execLocalA Assumptions.all L g t (.float sumCompareOp) =
      (Ref.Vals.setpE (.unord .eq) false v (.bits 32 (BitVec.ofNat 64 0))).map
        fun r => PTX.next (setReg t 178 (.pred r)) := by
  change execLocalA Assumptions.all L g t (.float Ref.Epilogue.setpF) = _
  have hform : FloatForm.ofOp (.float Ref.Epilogue.setpF) = some (.setp .f32) := rfl
  rw [Ref.Epilogue.execLocalA_split (by rw [hpc]; decide) (by omega) (by omega) (by omega)
    (fun _ h => Op.noConfusion h)]
  have hi : Assumptions.idealArith.localRule L g t (.float Ref.Epilogue.setpF) =
      execIdealFloat L g t (.float Ref.Epilogue.setpF) := by
    simp [Assumptions.idealArith, idealReal, hform]
  have ha : Assumptions.approx.localRule L g t (.float Ref.Epilogue.setpF) = none := rfl
  rw [hi, ha]
  have hx : execIdealFloat L g t (.float Ref.Epilogue.setpF) =
      (idealSetp (.unord .eq) v (.bits 32 (BitVec.ofNat 64 0))).map
        (Except.map fun r => PTX.next (setReg t 178 (.pred r))) := by
    simp only [execIdealFloat, idealSetp, fcmpBase, readERealOpnd,
      readReg, hr, Ref.Epilogue.zero32, V5.Step.bindRead_map, pure, Except.pure]
    rfl
  rw [hx]
  unfold setpE
  cases h : idealSetp (.unord .eq) v (.bits 32 (BitVec.ofNat 64 0)) with
  | some r => rfl
  | none =>
    simp only [Option.map_none, Option.getD_none]
    rw [V5.Cert.execLocal_float rfl]
    simp [execFloat, Ref.Epilogue.setpF, Ref.Vals.setpI, Ref.Vals.ty1, coreSetp, boolCombine,
      readValue, readReg, readBits, hr, FloatFmt.bytes, floatLane, Ref.Epilogue.classify_zero32,
      pure, Except.pure, bind, Except.bind]
    cases classify .f32 v with
    | error e => rfl
    | ok x =>
      dsimp only
      rw [show Ref.Epilogue.setpF.lane [x, .zero false] =
        (Ref.Vals.setpI (.unord .eq) false).lane [x, .zero false] from rfl]
      obtain ⟨r, hr⟩ := Ref.Epilogue.setpF_lane x
      rw [show (Ref.Vals.setpI (.unord .eq) false).lane [x, .zero false] =
        some (.pred r) from hr]
      rfl

/-- **The selection of pc 2601** picks `1.0` or the row sum by the predicate. -/
private theorem selp_tau {b t : TState} (hpc : b.pc = 2601)
    (hc : kernel.code[b.pc]? =
      some ⟨none, .int selectRcp⟩)
    (h : Tau kernel Assumptions.all L g b t) :
    ∃ pick, b.regs 178 = some (.pred pick) ∧
      (pick = true → t.regs 1762 = some (.bits 32 (BitVec.ofNat 64 1065353216))) ∧
      (pick = false → ∃ v, b.regs 1915 = some v ∧ t.regs 1762 = some v) := by
  have hx := exec_of_tau hc rfl h
  have hemu : Assumptions.emuSites.contains b.pc = false := by rw [hpc]; decide
  rw [Ref.Softmax.execLocalA_plain hemu rfl] at hx
  simp only [selectRcp, execLocal, Op.rule, IntInstr.rule, execMove, readReg] at hx
  cases hp : b.regs 178 with
  | none => simp [hp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hx
  | some pv =>
    cases pv with
    | pred pick =>
      refine ⟨pick, rfl, fun hq => ?_, fun hq => ?_⟩
      · subst hq
        simp [hp, readValue, readBits, DType.width, bind, Except.bind,
          pure, Except.pure, Value.bytes] at hx
        subst hx
        simp [next, setReg]
      · subst hq
        cases hq' : b.regs 1915 with
        | none => simp [hp, hq', readValue, readReg, bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hx
        | some v =>
          simp [hp, hq', readValue, readReg, DType.width, bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw] at hx
          by_cases h4 : v.bytes = 4
          · simp only [h4, ↓reduceIte] at hx
            have e : next (setReg b 1762 v) = t := Except.ok.inj hx
            subst e
            exact ⟨v, rfl, by simp [next, setReg]⟩
          · simp only [h4, ↓reduceIte] at hx
            cases hx
    | _ => simp [hp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
        Except.pure] at hx

/-- **The comparison of pc 2568** writes its outcome, when the row sum is defined. -/
private theorem setp_tau {c w : TState} (hpc : c.pc = 2568)
    (hc : kernel.code[c.pc]? = some ⟨none, .float Ref.Epilogue.setpF⟩)
    (hd : ∃ v, c.regs 1915 = some v) (h : Tau kernel Assumptions.all L g c w) :
    ∃ v, c.regs 1915 = some v ∧ ∃ r, setpE (.unord .eq) false v (.bits 32 (BitVec.ofNat 64 0)) =
      .ok r ∧ w.regs 178 = some (.pred r) := by
  obtain ⟨v, hv⟩ := hd
  have hx := exec_of_tau hc rfl h
  rw [sumCompare hpc hv] at hx
  cases hr : setpE (.unord .eq) false v (.bits 32 (BitVec.ofNat 64 0)) with
  | error f => simp [hr, Except.map] at hx
  | ok r =>
    simp only [hr, Except.map, Except.ok.injEq] at hx
    subst w
    exact ⟨v, hv, r, hr, by simp [next, setReg]⟩

private def rLo : List (Nat × Nat) := [(576, 948), (1013, 1261), (2560, 2565)]
private def rHi : List (Nat × Nat) := [(2603, 2603), (2609, 2846)]
private def rP : List (Nat × Nat) := [(2569, 2602)]
private def rS : List (Nat × Nat) := [(2569, 2603), (2674, 2846)]

private theorem rlo_fwd : fwdOk rLo [] = true := by decide +kernel
private theorem rhi_fwd : fwdOk rHi [] = true := by decide +kernel
private theorem rp_enter : enterOk rP 2569 = true := by decide +kernel
private theorem rs_fwd : fwdOk rS [178, 1915] = true := by decide +kernel
private theorem ce_late : ∀ q ∈ entryEvents ceWin, q ≤ 2565 ∨ 2603 ≤ q := by decide +kernel
private theorem code_2568 : kernel.code[2568]? =
    some ⟨none, .float Ref.Epilogue.setpF⟩ :=
  code_at% 2568
private theorem code_2601 : kernel.code[2601]? =
    some ⟨none, .int selectRcp⟩ :=
  code_at% 2601
private theorem no_write : 1915 ∉ writesRegs (.float Ref.Epilogue.setpF) := by
  decide +kernel

private theorem pred_scan : scanCode (fun pc ins =>
    ((Lib.succs pc ins.op) ++ (if ins.guard.isSome then [pc + 1] else [])).all fun q =>
      !(q == 2569 || q == 2602 || q == 2603) || (pc + 1 == q)) kernel.code 0 = true := by
  decide +kernel

private theorem pred_pc {b t : TState} (h : Tau kernel Assumptions.all L g b t)
    (hq : t.pc = 2569 ∨ t.pc = 2602 ∨ t.pc = 2603) : b.pc + 1 = t.pc := by
  obtain ⟨ins, hc, -, hk⟩ := win_cases h
  have hsc := scanCode_get pred_scan hc
  rw [Nat.zero_add] at hsc
  rcases hk with ⟨-, hp, -⟩ | ⟨-, hp, -⟩
  · omega
  · have := List.all_eq_true.mp hsc t.pc (by simp [hp])
    simp at this
    omega

/-- **The operand of the reciprocal at pc 2602 reads as a number other than zero.** -/
public theorem rcp_late_ex {X : Execution} {t : TState} (hl : Iface.LaneState L X g t)
    (hpc : t.pc = 2602) :
    ∃ y : EReal, readERealOpnd t .f32 (.reg 1762) = some (.ok y) ∧ y ≠ 0 := by
  have hin : inS ceWin t.pc = true := by simp [inS, ceWin, hpc]
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, -⟩ := lane_set ce_fwd ce_enter ce_zero hl hin
  have hpost := post_pc hes
  have hspc := EventFrame.estep_source_pc hes
  simp only [inS, ceWin, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq] at hin0
  have h65 : e.pc = 2565 := by
    rcases ce_late e.pc hev with h | h
    · by_contra hne
      have h1 : inS rLo t0.pc = true := by simp only [inS, rLo]; simp; omega
      have := (win_keep rlo_fwd hrt h1).1
      simp only [inS, rLo] at this; simp at this; omega
    · exfalso
      have h1 : inS rHi t0.pc = true := by simp only [inS, rHi]; simp; omega
      have := (win_keep rhi_fwd hrt h1).1
      simp only [inS, rHi] at this; simp at this; omega
  have ht0 : t0.pc = 2566 := by
    rcases (by omega : t0.pc = 2565 ∨ t0.pc = 2566) with h | h
    · exfalso
      rcases Relation.ReflTransGen.cases_head hrt with h0 | ⟨c, hc, -⟩
      · subst h0; omega
      · exact PhaseFacts.no_tau_evAt (by rw [h]; decide +kernel) hc
    · exact h
  have hu : inS rP t0.pc = false := by simp [inS, rP]; omega
  have hv : inS rP t.pc = true := by simp [inS, rP, hpc]
  obtain ⟨w, hw1, hw2, hwpc, hwin⟩ := first_entry rp_enter hrt hu hv
  rcases Relation.ReflTransGen.cases_tail hw1 with h0 | ⟨c, hc1, hcw⟩
  · subst h0; omega
  rcases Relation.ReflTransGen.cases_tail hw2 with h0 | ⟨b, hb1, hbt⟩
  · subst h0; omega
  have hcpc : c.pc = 2568 := by have := pred_pc hcw (Or.inl hwpc); omega
  have hbpc : b.pc = 2601 := by have := pred_pc hbt (Or.inr (Or.inl hpc)); omega
  have hw' : inS rS w.pc = true := by simp [inS, rS, hwpc]
  obtain ⟨-, hkeep⟩ := win_keep rs_fwd hb1 hw'
  have hb178 : b.regs 178 = w.regs 178 := hkeep 178 (by simp)
  have hb1915 : b.regs 1915 = w.regs 1915 := hkeep 1915 (by simp)
  have hc2568 : kernel.code[c.pc]? =
      some ⟨none, .float Ref.Epilogue.setpF⟩ := by
    rw [hcpc]; exact code_2568
  have hb2601 : kernel.code[b.pc]? = some ⟨none, .int selectRcp⟩ := by
    rw [hbpc]; exact code_2601
  obtain ⟨pick, hpick, hT, hF⟩ := selp_tau hbpc hb2601 hbt
  rw [hb178] at hpick
  have hcw1915 : w.regs 1915 = c.regs 1915 := by
    obtain ⟨ins, hci, -, hk⟩ := win_cases hcw
    obtain rfl : ins = ⟨none, .float Ref.Epilogue.setpF⟩ :=
      Option.some.inj (hci.symm.trans hc2568)
    rcases hk with ⟨hg, -⟩ | ⟨-, -, hk'⟩
    · simp at hg
    · exact hk' 1915 no_write (fun h => by rw [show c.pc = 2568 from hcpc] at h; cases h)
  cases pick with
  | true =>
    have h1 := hT rfl
    have h2 : readEReal .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) = some (.ok 1) :=
      readEReal_of_valFloat floatWordOne
    refine ⟨1, ?_, one_ne_zero⟩
    simp only [readERealOpnd, readReg, h1, pure, Except.pure, h2]
  | false =>
    obtain ⟨v, hv, ht⟩ := hF rfl
    have hcv : c.regs 1915 = some v := by rw [← hcw1915, ← hb1915]; exact hv
    obtain ⟨v', hv', r, hr, hw178⟩ := setp_tau hcpc hc2568 ⟨v, hcv⟩ hcw
    rw [hcv] at hv'
    obtain rfl := Option.some.inj hv'
    rw [hpick] at hw178
    obtain rfl : false = r := Value.pred.inj (Option.some.inj hw178)
    obtain ⟨x, hx⟩ := setp_false_real hr
    refine ⟨x, ?_, setp_false_ne hr hx⟩
    simp only [readERealOpnd, readReg, ht, pure, Except.pure, hx]

/-- **The operand of the reciprocal at pc 2602 is not a zero** (`Iface.LateValues.rcp`). -/
public theorem rcp_late {X : Execution} {t : TState} (hl : Iface.LaneState L X g t)
    (hpc : t.pc = 2602) :
    ∀ x : EReal, readERealOpnd t .f32 (.reg 1762) = some (.ok x) → x ≠ 0 := fun x hx => by
  obtain ⟨y, hy, h0⟩ := rcp_late_ex hl hpc
  obtain rfl := Except.ok.inj (Option.some.inj (hy.symm.trans hx))
  exact h0

/-- **The state at pc 2603 comes from the state at pc 2602 by a local step.** -/
public theorem rcp_pred {X : Execution} {t : TState} (hl : Iface.LaneState L X g t)
    (hpc : t.pc = 2603) :
    ∃ c, Iface.LaneState L X g c ∧ c.pc = 2602 ∧ Tau kernel Assumptions.all L g c t := by
  have hin : inS ceWin t.pc = true := by simp [inS, ceWin, hpc]
  obtain ⟨k, e, t0, hk, hr1, ⟨s, hes⟩, hev, hin0, hrt, -⟩ := lane_set ce_fwd ce_enter ce_zero hl hin
  rcases Relation.ReflTransGen.cases_tail hrt with h0 | ⟨c, hc1, hct⟩
  · exfalso
    subst h0
    have hpost := post_pc hes
    have hspc := EventFrame.estep_source_pc hes
    have h3 : s.pc = 2603 := by
      rcases ce_late e.pc (by simpa [entryEvents] using hev) with h | h <;> omega
    obtain ⟨ins, hci, -, hf⟩ := EventFrame.estep_event_source hes
    rw [h3, (show kernel.code[2603]? = _ from (code_at% 2603))] at hci
    obtain rfl := (Option.some.inj hci).symm
    obtain ⟨_, _, _, _, _, -, -, ht⟩ := fires_shfl_register hf
    have := congrArg TState.pc ht
    simp [PTX.next, setReg, h3, hpc] at this
  · exact ⟨c, ⟨k + 1, t0, hr1, hc1⟩, by have := pred_pc hct (Or.inr (Or.inr hpc)); omega, hct⟩

/-- A zero reads as a number. -/
private theorem sk_fl_zero (b : Bool) : SK.fl.Has ((FVal.zero b).toValue .f32) := by
  cases b
  · exact ⟨V5.Core.clean_float 0, 0, V5.Core.readEReal_float 0⟩
  · have e : (FVal.zero true).toValue .f32 = .bits 32 (BitVec.ofNat 64 0x80000000) := rfl
    rw [e]
    have hz : classify .f32 (.bits 32 (BitVec.ofNat 64 0x80000000)) = .ok (.zero true) :=
      classify_bits (fmt := .f32) (n := 0x80000000) (x := .zero true) (by decide)
        (by decide)
    have hc : V5.Core.Clean (.bits 32 (BitVec.ofNat 64 0x80000000)) := by
      refine ⟨rfl, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro _ _ h; cases h; decide
    refine ⟨hc, 0, ?_⟩
    change readEReal.ofDatum (classify .f32 (.bits 32 (BitVec.ofNat 64 0x80000000))) = _
    rw [hz]
    rfl

private theorem classify_inf {va : Value} {x : EReal} (hx : readEReal .f32 va = some (.ok x))
    (h : x = ⊤ ∨ x = ⊥) : ∃ n, classify .f32 va = .ok (.inf n) := by
  have h' : readEReal.ofDatum (classify .f32 va) = some (.ok x) := by
    cases va with
    | float f r =>
      by_cases hf : f = .f32
      · subst hf
        simp only [readEReal, ↓reduceIte, pure, Except.pure, Option.some.injEq,
          Except.ok.injEq] at hx
        subst hx
        rcases h with h | h <;> simp at h
      · simpa [readEReal, hf] using hx
    | _ => simpa [readEReal] using hx
  revert h'
  rcases hc : classify .f32 va with e | c
  · simp [readEReal.ofDatum]
  · cases c <;> simp [readEReal.ofDatum, pure, Except.pure]
    all_goals (rcases h with rfl | rfl <;> simp)

/-- **The reciprocal at pc 2602 is a number**: at pc 2603 the register 1761 holds one. -/
public theorem rcp_word {X : Execution} {t : TState} (hl : Iface.LaneState L X g t)
    (hpc : t.pc = 2603) : ∃ v, t.regs 1761 = some v ∧ SK.fl.Has v := by
  obtain ⟨c, hlc, hcpc, hT⟩ := rcp_pred hl hpc
  obtain ⟨y, hy, hy0⟩ := rcp_late_ex hlc hcpc
  obtain ⟨va, hva⟩ : ∃ va, c.regs 1762 = some va := by
    cases hr : c.regs 1762 with
    | none => simp [readERealOpnd, readReg, hr, throw, throwThe, MonadExceptOf.throw] at hy
    | some va => exact ⟨va, rfl⟩
  have hy' : readEReal .f32 va = some (.ok y) := by
    simpa [readERealOpnd, readReg, hva, pure, Except.pure] using hy
  have hc : kernel.code[c.pc]? = some ⟨none, .float Ref.Epilogue.rcpF⟩ := by
    rw [hcpc]; exact (code_at% 2602)
  have hx := exec_of_tau hc rfl hT
  obtain ⟨hA, hD⟩ := Lib.approx_2602 (L := L) (g := g) hcpc
  have hform : ApproxForm.ofOp (.float Ref.Epilogue.rcpF) = some (.rcp .f32) := rfl
  by_cases hb : y = ⊤ ∨ y = ⊥
  · obtain ⟨n, hn⟩ := classify_inf hy' hb
    have hdecline : execApproxExact c (.float Ref.Epilogue.rcpF) = none := by
      simp [execApproxExact, readFinite, hy, hb, bindRead]
    obtain ⟨b, hLane⟩ : ∃ b, Ref.Epilogue.rcpF.lane [.inf n] = some (.val (.zero b)) := by
      cases n <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩
    rw [hD _ hform hdecline, Ref.Epilogue.core_rcp hva hn hLane] at hx
    obtain rfl := Except.ok.inj hx
    exact ⟨_, by simp [PTX.next, setReg], sk_fl_zero b⟩
  · have hz : y.toReal ≠ 0 := fun h => by
      rcases EReal.toReal_eq_zero_iff.mp h with h | h | h
      exacts [hy0 h, hb (.inl h), hb (.inr h)]
    have hApprox : execApproxExact c (.float Ref.Epilogue.rcpF) =
        some (.ok (PTX.next (setReg c 1761 (.float .f32 (1 / y.toReal))))) := by
      simp [execApproxExact, readFinite, hy, hb, bindRead, hz,
        pure, Except.pure]
    rw [hA _ hform _ hApprox] at hx
    obtain rfl := Except.ok.inj hx
    exact ⟨.float .f32 (1 / y.toReal), by simp [PTX.next, setReg], Proof.has_float_fl _⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.Mbar -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX Control MbarRow RowCert

private theorem sites (s : Softmax.Site) :
    (s.pc = 1013 → s = .arrive) ∧ (s.pc = 1257 → s = .waitS) ∧ (s.pc = 2239 → s = .waitO) := by
  cases s <;> first | decide | (rename_i j; revert j; decide +kernel)

private theorem source {L m X g k ev l} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (g,k) = some ev) (atPc : SoftmaxAt L g ev.pc) (hm : RowCert.MbarOf ev l) :
    ev.pc = 1013 ∨ ev.pc = 1257 ∨ ev.pc = 2239 := by
  rcases atPc.2 with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · obtain ⟨s,hs,hpc,_⟩ := region_source softmax_sites hX he hm lo hi
    have h : ∀ x ∈ softmaxSites, x.pc = 1013 ∨ x.pc = 1257 ∨ x.pc = 2239 := by decide
    exact hpc ▸ h s hs
  · obtain ⟨_,h,_⟩ := region_source softmax_sites_1 hX he hm lo hi
    cases h

/-- **A Softmax poll that occurs** (in the trace, or the lane's next event) polls the object
its round selects, at the parity its round selects. -/
public theorem wait_occ {Q L m X g k ev} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (he : Occurs L X g k ev)
    (nu : ∀ f, ev.kind ≠ .ub f) (pcs : ev.pc = 1257 ∨ ev.pc = 2239) :
    (ev.pc = 1257 ∧ ∃ ok, ev.kind = .wait (loc L g (Iface.sReady (slot2 (roundAt X g k 1257))))
        (roundAt X g k 1257 / 2 % 2) ok true .cta) ∨
    (ev.pc = 2239 ∧ ∃ ok, ev.kind = .wait (loc L g Iface.oDone) (roundAt X g k 2239 % 2) ok true
        .cta) := by
  obtain ⟨ent,⟨⟨s,i,v⟩,vv⟩,t,ins,u,ht,inv,eq,hc,fire,ref⟩ :=
    softmax_occ hp hX hf he nu (by omega) (by omega)
  have shape := object_shape hp ht hc fire
  change ev.pc = s.pc at eq
  obtain ⟨ledger,ow⟩ := ref
  rcases pcs with h|h
  · obtain rfl := (sites s).2.1 (eq ▸ h)
    have ct := congrArg Cnt.s ledger
    change roundAt X g k 1257 = i at ct
    obtain ⟨ok,hk⟩ := shape
    exact .inl ⟨h,ok,ct ▸ hk⟩
  · obtain rfl := (sites s).2.2 (eq ▸ h)
    have ct := congrArg Cnt.o ledger
    change roundAt X g k 2239 = i-1 at ct
    have pos : 0 < i := ow rfl
    have par : roundAt X g k 2239 % 2 = (i+1)%2 := by omega
    obtain ⟨ok,hk⟩ := shape
    exact .inr ⟨h,ok,par ▸ hk⟩

public theorem mbarRow {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : MbarRow.Softmax Q L X := by
  intro g k ev l _ he hat hm
  have pcs := source hX he hat hm
  have nu : ∀ f, ev.kind ≠ .ub f := by
    have obj := objectKind hm
    intro f h; rw [h] at obj; exact obj.elim
  rcases pcs with h|h|h
  · obtain ⟨ent,⟨⟨s,i,v⟩,vv⟩,t,ins,u,ht,inv,eq,hc,fire,ref⟩ :=
      softmax_event hp hX hf he nu (by omega) (by omega)
    have shape := object_shape hp ht hc fire
    change ev.pc = s.pc at eq
    obtain ⟨ledger,ow⟩ := ref
    obtain rfl := (sites s).1 (eq ▸ h)
    have lead := inv.lead rfl
    have short := hat.1
    have zero : g%L.block = 0 := by omega
    have ct := congrArg Cnt.p ledger
    change _ = (if g%L.block%128=0 then i else 0) at ct
    simp only [lead,↓reduceIte] at ct
    have arr : RowCert.Arrive ev _ 0 := shape
    have hl : l = loc L g (Iface.pReady (slot2 i)) := by
      obtain ⟨pc,kd⟩ := ev
      change kd = _ at arr
      cases arr
      exact hm
    subst l
    exact .pArrive h zero (ct ▸ rfl) arr
  · rcases wait_occ hp hX hf (.inl he) nu (.inl h) with ⟨_,ok,hk⟩ | ⟨h',_⟩
    · obtain ⟨pc,kd⟩ := ev
      change kd = _ at hk
      cases hk
      subst hm
      exact .sWait h rfl ⟨ok,rfl⟩
    · omega
  · rcases wait_occ hp hX hf (.inl he) nu (.inr h) with ⟨h',_⟩ | ⟨_,ok,hk⟩
    · omega
    · obtain ⟨pc,kd⟩ := ev
      change kd = _ at hk
      cases hk
      subst hm
      exact .oWait h rfl ⟨ok,rfl⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.EpiDecl -/

section

/-! # The epilogue's products are not declined

A state of a lane at the products (pcs 2642 to 2673) comes from the state after the wait of pc 2608
through the 33 packs. The words the load of pc 2607 returned and the reciprocal (register 1761) are
numbers, so the packs' outputs are pairs of numbers and the products are defined. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof PTX.Assumption Data Lib
open Ref.Epilogue (PackInput packBefore)

variable {L : Launch} {g : Nat}

set_option maxRecDepth 100000

private def epWin : List (Nat × Nat) := [(2609, 2673)]
private def epTail : List (Nat × Nat) := [(2642, 2846)]
private def epR : List Nat := (List.range 33).map (2346 + ·)

private theorem ep_keep : keepOk epWin [] = true := by decide +kernel
private theorem ep_enter : enterOk epWin 0 = true := by decide +kernel
private theorem ep_zero : inS epWin 0 = false := by decide +kernel
private theorem ep_events : ∀ q ∈ entryEvents epWin, q = 2608 := by decide +kernel
private theorem tl_fwd : fwdOk epTail epR = true := by decide +kernel

/-- **The products of pcs 2642 to 2673 are not declined**, when the load's words and the
reciprocal at pc 2603 are numbers. -/
public theorem epi_decl {X : Execution} {t : TState}
    (hO : ∀ k a vals sh, X.get (g, k) = some ⟨2607, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (hR : ∀ s, Iface.LaneState L X g s → s.pc = 2603 → ∃ v, s.regs 1761 = some v ∧ SK.fl.Has v)
    (hl : Iface.LaneState L X g t) (h1 : 2642 ≤ t.pc) (h2 : t.pc ≤ 2673) {i : Instr}
    (hc : kernel.code[t.pc]? = some i) : execIdealFloat L g t i.op ≠ none := by
  have hin : inS epWin t.pc = true := by simp only [inS, epWin]; simp; omega
  obtain ⟨k, e, t0, hk, hr1, -, hev, hin0, hrt, -⟩ :=
    lane_set_keep ep_keep ep_enter ep_zero hl hin
  obtain ⟨s, hls, hes⟩ := lane_pre hk hr1
  have h08 := ep_events e.pc (by simpa [entryEvents] using hev)
  have hspc := EventFrame.estep_source_pc hes
  have hpost := post_pc hes
  have hs08 : s.pc = 2608 := by omega
  have ht09 : t0.pc = 2609 := by simp only [inS, epWin] at hin0; simp at hin0; omega
  obtain ⟨k', a, vals, sh, s', hget, hls', hs'pc, hlen, hwords, h61⟩ := after_ld hls hs08
  obtain ⟨s'', hls'', hs''pc, heq⟩ := before_ld hls' hs'pc
  obtain ⟨v1, hv1, hf1⟩ := hR s'' hls'' hs''pc
  have hkeep : ∀ r, t0.regs r = s.regs r := fun r => by
    obtain ⟨ins, hci, -, -⟩ := EventFrame.estep_event_source hes
    rw [hs08, (show kernel.code[2608]? = _ from (code_at% 2608))] at hci
    obtain rfl := (Option.some.inj hci).symm
    exact estep_keeps hes _ (by rw [hs08, (show kernel.code[2608]? = _ from (code_at% 2608))]) r
      (by simp [EventFrame.eventWrites, writesRegs])
  have hex : ∀ r, (r = 1761 ∨ (1763 ≤ r ∧ r < 1827)) →
      ∃ w, t0.regs r = some w ∧ SK.fl.Has w := by
    intro r hr
    rcases hr with rfl | ⟨hr1, hr2⟩
    · exact ⟨v1, by rw [hkeep, h61, heq]; exact hv1, hf1⟩
    · have hlt : r - 1763 < vals.length := by omega
      obtain ⟨w, hw⟩ : ∃ w, vals[r - 1763]? = some w :=
        ⟨vals[r - 1763], List.getElem?_eq_getElem hlt⟩
      refine ⟨w, ?_, hO k' a vals sh hget w (List.mem_of_getElem? hw)⟩
      rw [hkeep, show r = 1763 + (r - 1763) by omega, hwords _ (by omega)]
      simpa using hw
  let V := fun r => (t0.regs r).getD (.bits 32 0)
  have input : ∀ r, PackInput r → t0.regs r = some (V r) ∧ SK.fl.Has (V r) := by
    intro r h
    obtain ⟨w, hr, hf⟩ := hex r h
    simp [V, hr, hf]
  have hft : t0.fault = none := by
    rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨c1, hc1, -⟩
    · omega
    · obtain ⟨-, -, hf, -⟩ := win_cases hc1
      exact hf
  obtain ⟨t1, hpc, _, pairs, htail⟩ := packBefore ht09 hft
    (fun r hr => (input r hr).1) (fun r hr => (input r hr).2.1.1) hrt h1
  have hu : inS epTail t1.pc = true := by simp [inS, epTail, hpc]
  obtain ⟨-, hk2⟩ := win_keep tl_fwd htail hu
  refine epi_decl_core (fun r hr => (input r hr).2) (fun j hj => ?_) h1 h2 hc
  have hm : 2346 + j ∈ epR := by
    simp only [epR, List.mem_map, List.mem_range]
    exact ⟨j, hj, rfl⟩
  exact (hk2 _ hm).trans (pairs j hj)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.BiasAt -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX.V5.Core (b32 b64)
open PTX PTX.Proof Control

public theorem bias_pre_load :
    ∀ j : Fin 64, Lib.globalLoad (680 + 2 * j.val) (2141 + j.val) 16 = true := by
  decide +kernel

public theorem bias_nxt_load : ∀ j : Fin 64,
    Lib.globalLoad (1124 + 2 * j.val) (2211 + j.val) 16 = true := by
  decide +kernel

private theorem pre_mem : ∀ j : Fin 64, Ref.SoftmaxVals.AA.pre j.val ∈
    Ref.SoftmaxVals.adAt (680 + 2 * j.val) ∧
    Ref.SoftmaxVals.AA.c1957 ∈ Ref.SoftmaxVals.adAt (680 + 2 * j.val) := by
  decide +kernel

private theorem nxt_mem : ∀ j : Fin 64, Ref.SoftmaxVals.AA.nxt j.val ∈
    Ref.SoftmaxVals.adAt (1124 + 2 * j.val) ∧
    Ref.SoftmaxVals.AA.c1957 ∈ Ref.SoftmaxVals.adAt (1124 + 2 * j.val) := by
  decide +kernel

private theorem pre_blk : ∀ j : Fin 64, Ref.SoftmaxVals.bkAt (680 + 2 * j.val) = [.k0] := by
  decide +kernel

private theorem nxt_blk : ∀ j : Fin 64, Ref.SoftmaxVals.BA.kn1 ∈
    Ref.SoftmaxVals.bkAt (1124 + 2 * j.val) := by
  decide +kernel

private theorem u32_inj {x y : Nat} (h : some (Ref.Softmax.u32 x) = some (Ref.Softmax.u32 y)) :
    x % 2 ^ 32 = y % 2 ^ 32 := by
  simp only [Ref.Softmax.u32, V5.Core.b32, Option.some.injEq, Value.bits.injEq, true_and] at h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  omega

private theorem b64_inj {x y : Nat} (h : some (V5.Core.b64 x) = some (V5.Core.b64 y)) :
    x % 2 ^ 64 = y % 2 ^ 64 := by
  simp only [V5.Core.b64, Option.some.injEq, Value.bits.injEq, true_and] at h
  simpa only [BitVec.toNat_ofNat] using congrArg BitVec.toNat h

private theorem rsx_mod {x y : Nat} (h : x % 2 ^ 32 = y % 2 ^ 32) :
    Ref.Softmax.sx x = Lib.sx y := by
  unfold Ref.Softmax.sx Lib.sx
  rw [h]

/-- The native row pointer is the legacy one. -/
private theorem bb_eq {e : Entry} {t : Nat} (hfw : Ref.SoftmaxVals.fwN e % 2 ^ 32 =
    e.firstToken % 2 ^ 32) (hbo : e.biasOffset < 2 ^ 32) :
    Ref.SoftmaxVals.bbN e t % 2 ^ 64 = biasBase e t := by
  unfold Ref.SoftmaxVals.bbN Ref.SoftmaxVals.v2210 Ref.SoftmaxVals.v2209
    Ref.SoftmaxVals.v2208 Ref.SoftmaxVals.v2206 biasBase
  rw [rsx_mod (x := Ref.SoftmaxVals.fwN e + token t) (y := e.firstToken + token t) (by omega),
    rsx_mod (x := e.stride) (y := e.stride) rfl,
    rsx_mod (x := 1280 + 2 ^ 32 - e.biasOffset % 2 ^ 32) (y := 1280 + 2 ^ 32 - e.biasOffset)
      (by omega)]
  generalize Lib.sx (e.firstToken + token t) * Lib.sx e.stride = P
  omega

/-- The address register of a bias load from the native facts of its state. -/
private theorem addr_reg {e : Entry} {L : Launch} {g : Nat} {R : Nat → Option Value}
    {r c j : Nat} (hfw : Ref.SoftmaxVals.fwN e % 2 ^ 32 = e.firstToken % 2 ^ 32)
    (hbo : e.biasOffset < 2 ^ 32)
    (ha : ∃ x b, R c = some (Ref.Softmax.u32 x) ∧ R 1957 = some (V5.Core.b64 b) ∧
      R r = some (V5.Core.b64 (Ref.Softmax.sx x * 2 + b + 2 * j)))
    (hb : R 1957 = some (V5.Core.b64 (Ref.SoftmaxVals.bbN e (g % L.block)))) {B : Nat}
    (hc : R c = some (Ref.Softmax.u32 (B * 128))) :
    R r = some (b64 ((sx (B * 128) * 2 + biasBase e (g % L.block) + 2 * j) % 2 ^ 64)) := by
  obtain ⟨x, b, h1, h2, h3⟩ := ha
  rw [h3]
  have hx := rsx_mod (u32_inj (h1.symm.trans hc))
  have hbb := b64_inj (h2.symm.trans hb)
  rw [← bb_eq (t := g % L.block) hfw hbo] at ⊢
  simp only [V5.Core.b64, Option.some.injEq]
  change Value.bits 64 (BitVec.ofNat 64 _) = Value.bits 64 (BitVec.ofNat 64 _)
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, hx]
  omega

private theorem mem_sites (s : Site) : s ∈ allSites := by
  cases s <;> simp [allSites]

private theorem site_inj {s s' : Site} (h : s.pc = s'.pc) : s = s' :=
  List.inj_on_of_nodup_map sites_nodup (mem_sites s) (mem_sites s') h

private theorem sx_offset {bo : Nat} (h : bo * 128 < 2 ^ 31) :
    sx (1280 + 2 ^ 32 - bo * 128) + bo * 128 = 1280 + 2 ^ 64 ∨
      (sx (1280 + 2 ^ 32 - bo * 128) + bo * 128 = 1280 ∧ bo * 128 ≤ 1280) := by
  unfold Lib.sx
  omega

private theorem head_small : ∀ t : Nat, t < 256 → headInGroup t < 6 := by decide +kernel

/-- **A bias byte is an input byte.** -/
private theorem bias_input {Q L m} (hp : Pre Q L m) {e : Entry} {t B j z y : Nat}
    (hz : z < Q.b) (hy : y < kvHeads) (ht : t < 256) (hfirst : e.firstToken = Q.qStart z)
    (hstride : e.stride = Q.strideRel) (hrel : e.rel = Q.relBase) (hhead : e.head = y * 6)
    (hoff : e.biasOffset = Q.blocks z * 128) (hnb : e.nbias = Q.nBias z)
    (hvalid : validRow e t = true) (hqlen : e.qlen = Q.qLen z) (hB : B < Q.blocks z)
    (hnbB : e.nbias ≤ B) (hj : j < 64) :
    token t < Q.qLen z ∧ y * 6 + headInGroup t < heads ∧
      B * 128 + 64 * (t / 16 % 2) + j + relPad - Q.blocks z * 128 < relPad ∧
      (sx (B * 128) * 2 + biasBase e t + 2 * j) % 2 ^ 64 = Q.relBase + 2 * ((Q.qStart z
        + token t) * Q.strideRel + (y * 6 + headInGroup t) * relPad + (B * 128 + 64 * (t / 16 % 2)
        + j + relPad - Q.blocks z * 128)) := by
  have tok : token t < Q.qLen z := by
    simp only [validRow, tokenFits, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    have := hvalid.2.1
    omega
  have hig := head_small t ht
  have hsc := hp.scalarsRange
  have hrange := Lib.token_lt hp hz tok
  have hnt := hp.nTokRange
  have hseq := hp.seqRange z hz
  have hb := Lib.blocks_le_nBias (hp.qLenLe z hz) (hp.qLenSeq z hz)
  have hbl : Q.blocks z * 128 < 2 ^ 31 := by unfold Params.blocks; omega
  have hcol : Q.nBias z * 128 ≤ B * 128 + 64 * (t / 16 % 2) + j := by omega
  have hhd : y * 6 + headInGroup t < heads := by
    have : y < 2 := hy
    unfold heads; omega
  have hcr : B * 128 + 64 * (t / 16 % 2) + j + relPad - Q.blocks z * 128 < relPad := by
    unfold relPad; omega
  have hlt := hp.readsRange _ (.inr (.inl ⟨z, hz, token t, tok, y * 6 + headInGroup t, hhd,
    B * 128 + 64 * (t / 16 % 2) + j + relPad - Q.blocks z * 128, hcr, 1, by norm_num, rfl⟩))
  have key : (sx (B * 128) * 2 + biasBase e t + 2 * j) % 2 ^ 64 = Q.relBase + 2 * ((Q.qStart z
      + token t) * Q.strideRel + (y * 6 + headInGroup t) * relPad + (B * 128 + 64 * (t / 16 % 2)
      + j + relPad - Q.blocks z * 128)) := by
    unfold biasBase
    rw [hfirst, hstride, hrel, hhead, hoff, Lib.sx_small (by omega : B * 128 < 2 ^ 31),
      Lib.sx_small (by omega : Q.qStart z + token t < 2 ^ 31), Lib.sx_small hsc.2.1,
      Nat.mod_eq_of_lt (show (y * 6 + headInGroup t) * 1280 < 2 ^ 32 by
        have : y * 6 + headInGroup t < 12 := hhd
        omega)]
    have sxd := sx_offset hbl
    unfold relPad at hlt ⊢
    generalize (Q.qStart z + token t) * Q.strideRel = P at *
    generalize sx (1280 + 2 ^ 32 - Q.blocks z * 128) = S at *
    generalize Q.blocks z = nb at *
    generalize y * 6 + headInGroup t = hh at *
    rcases sxd with sxd | sxd <;> omega
  exact ⟨tok, hhd, hcr, key⟩

private theorem first_token {Q L m z} (hp : Pre Q L m) (hz : z < Q.b) :
    (Lib.word (b32 (Q.qStart z))).toNat = Q.qStart z := by
  have := Lib.qStart_mono hp (r := z) (r' := Q.b) hz.le le_rfl
  have := hp.cuEnd
  have := hp.nTokRange
  simp only [Lib.word, Ref.Mma.wordBits, b32, truncBits, Option.getD_some, BitVec.toNat_ofNat]
  omega

/-- **A bias load of the Softmax region reads the two bytes of an element of `Rel`**, the one of
the block `x + R * splits` (preloads, `R = 0`) or `x + (R + 1) * splits` (the loop's loads), `R`
the polls of `s_ready` before it. -/
public theorem bias_at {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : Occurs L X g k ⟨pc,.rd a bs⟩)
    (site : (∃ j : Fin 64, pc = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc = 1124 + 2 * j.val) :
    ∃ z x y j B : Nat, z = (L.ctaidOf (g / L.block)).get .z ∧ x = (L.ctaidOf (g / L.block)).get .x ∧
      y = (L.ctaidOf (g / L.block)).get .y ∧ z < Q.b ∧ j < 64 ∧ B < Q.blocks z ∧
      Q.nBias z ≤ B ∧ token (g % L.block) < Q.qLen z ∧ y * 6 + headInGroup (g % L.block) < heads ∧
      B * 128 + 64 * (g % L.block / 16 % 2) + j + relPad - Q.blocks z * 128 < relPad ∧
      ((pc = 680 + 2 * j ∧ B = x + V5.pollRound 1257 ((X.tr g).take k) * Q.splits) ∨
        (pc = 1124 + 2 * j ∧ B = x + (V5.pollRound 1257 ((X.tr g).take k) + 1) * Q.splits)) ∧
      a.loc = ⟨.global, 0, Q.relBase + 2 * ((Q.qStart z + token (g % L.block)) * Q.strideRel +
        (y * 6 + headInGroup (g % L.block)) * relPad +
        (B * 128 + 64 * (g % L.block / 16 % 2) + j + relPad - Q.blocks z * 128))⟩ ∧
      a.size = 2 := by
  have hg := he.lt hX
  have hk : k ≤ (X.tr g).length := he.le
  have range : 574 < pc ∧ pc < 2331 := by
    rcases site with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> have := j.isLt <;> omega
  obtain ⟨ent, y, t, ins, u, ⟨w, n, hs⟩, ht, inv, pce, hc, fire, ref⟩ :=
    softmax_occ_state hp hX hf he (by simp) range.1 range.2
  have hA := Softmax.Data.adr_at ht rfl
  have hBk := softVal_blk ht
  obtain ⟨⟨R, -, -, ⟨⟨-, hsub, -, -, -, hCtl, -⟩, -⟩, -⟩, -⟩ := ht
  generalize y.c = d at *
  have nums := reached_numbers hp hX hg hk hs
  have words := reached_words hp hX hg hk hs
  have lim : ent.limit = Q.numIters ((L.ctaidOf (g/L.block)).get .z)
      ((L.ctaidOf (g/L.block)).get .x) := reached_limit hp hX hg hk hs
  obtain ⟨-, first, qlen⟩ := nums
  obtain ⟨d1, h1, seq, last⟩ := words
  have first' : d1.first = b32 (Q.qStart ((L.ctaidOf (g/L.block)).get .z)) := by
    rw [h1] at first; exact first
  obtain ⟨hnb, hoff⟩ := entry_nbias hp hg first' last seq
  rw [← h1] at hnb hoff
  obtain ⟨hx, hy, hz⟩ := Lib.coordinate_bounds hp hg
  have hsplit : ent.split = (L.ctaidOf (g/L.block)).get .x := by rw [h1]; rfl
  have hsplits : ent.splits = Q.splits := by rw [h1]; rfl
  have hhead : ent.head = (L.ctaidOf (g/L.block)).get .y * 6 := by rw [h1]; rfl
  have hstride : ent.stride = Q.strideRel := by rw [h1]; rfl
  have hrel : ent.rel = Q.relBase := by rw [h1]; rfl
  have hfirst : ent.firstToken = Q.qStart ((L.ctaidOf (g/L.block)).get .z) := by
    unfold Entry.firstToken
    rw [first]
    exact first_token hp hz
  have ok := inv.entry
  have hblocks : ent.blocks < 2 ^ 31 → ent.blocks = Q.numIters ((L.ctaidOf (g/L.block)).get .z)
      ((L.ctaidOf (g/L.block)).get .x) := by
    intro h
    rw [← lim, ok.limitEq]
    split_ifs
    · rfl
  have htid : g % L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by norm_num)
  have hfw : Ref.SoftmaxVals.fwN ent % 2 ^ 32 = ent.firstToken % 2 ^ 32 := by
    unfold Ref.SoftmaxVals.fwN
    rw [hfirst, first]
    simp only [Control.bitsOf]
    exact Nat.mod_mod_of_dvd _ (by decide)
  have hy2 : (L.ctaidOf (g/L.block)).get .y < kvHeads := hy
  have nu := he.noUb hX
  have sc := congrArg Softmax.Cnt.s ref.ledger
  change V5.pollRound 1257 ((X.tr g).take k) = d.i + d.site.afterS.toNat at sc
  rcases site with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hsite : d.site = .pre j := site_inj (by rw [← pce]; exact hj)
    obtain ⟨hi0, hen⟩ := inv.pre j hsite
    simp only [preEnabled, Bool.and_eq_true, decide_eq_true_eq] at hen
    obtain ⟨hvalid, hpos, hlt31, hnbs⟩ := hen
    have pcs : d.site.pc = 680 + 2 * j.val := pce.symm.trans hj
    rw [Softmax.Data.site_pc_eq] at hBk
    rw [pcs] at hA hBk
    have h1912 := hBk .k0 (by rw [pre_blk j]; exact List.mem_singleton_self _)
    have reg := addr_reg (j := j.val) hfw ok.offsetWord (hA _ (pre_mem j).1)
      (hA _ (pre_mem j).2) (B := ent.split + d.i * ent.splits) (by
        rw [h1912.2.2, hi0]; simp)
    rw [pcs] at hc fire
    obtain ⟨loc, size⟩ := Lib.global_load_loc (base := 2141 + j.val) (w := 16) hc (bias_pre_load j)
      hsub reg (Nat.mod_lt _ (by norm_num)) fire rfl
    have hB : ent.split + d.i * ent.splits < Q.blocks ((L.ctaidOf (g/L.block)).get .z) := by
      have := Lib.blk_lt (r := (L.ctaidOf (g/L.block)).get .z)
        (s := (L.ctaidOf (g/L.block)).get .x) (i := d.i) hp.splitsPos
        (by rw [← hblocks hlt31]; omega)
      rw [hsplit, hsplits]
      exact this
    obtain ⟨tok, hh, hc, key⟩ := bias_input hp (e := ent) (t := g % L.block)
      (B := ent.split + d.i * ent.splits) (j := j.val) (z := (L.ctaidOf (g/L.block)).get .z)
      (y := (L.ctaidOf (g/L.block)).get .y) hz hy2 htid hfirst hstride hrel hhead
      hoff hnb hvalid qlen hB (by omega) j.isLt
    refine ⟨_, _, _, j.val, _, rfl, rfl, rfl, hz, j.isLt, hB, (by rw [← hnb]; omega), tok, hh, hc,
      .inl ⟨hj, ?_⟩, ?_, size⟩
    · rw [hsplit, hsplits, ← hsplits, sc, hsite, hi0]; simp [Site.afterS]
    · rw [loc, key]
  · have hsite : d.site = .nxt j := site_inj (by rw [← pce]; exact hj)
    have hen := inv.nxt j hsite
    simp only [nextEnabled, Bool.and_eq_true, decide_eq_true_eq] at hen
    obtain ⟨hvalid, hnext, hlt31, hnbs⟩ := hen
    have pcs : d.site.pc = 1124 + 2 * j.val := pce.symm.trans hj
    rw [Softmax.Data.site_pc_eq] at hBk
    rw [pcs] at hA hBk
    obtain ⟨x, h502, h503⟩ := hBk .kn1 (nxt_blk j)
    simp only [Ref.Softmax.Ctl, hsite] at hCtl
    have h502' := hCtl.2.2.2.2.2.2
    rw [show Ref.Softmax.rN1 = 502 by kernel_rfl, h502] at h502'
    have hx := u32_inj h502'
    have reg := addr_reg (j := j.val) hfw ok.offsetWord (hA _ (nxt_mem j).1)
      (hA _ (nxt_mem j).2) (B := ent.splits + (ent.split + d.i * ent.splits)) (by
        have hx128 : x * 128 % 2 ^ 32 =
            (ent.splits + (ent.split + d.i * ent.splits)) * 128 % 2 ^ 32 := by
          unfold Ref.Softmax.block at hx
          rw [Nat.mul_mod, hx, ← Nat.mul_mod]
          ring_nf
        rw [h503]
        simp only [Ref.Softmax.u32, hx128])
    rw [pcs] at hc fire
    obtain ⟨loc, size⟩ := Lib.global_load_loc (base := 2211 + j.val) (w := 16) hc (bias_nxt_load j)
      hsub reg (Nat.mod_lt _ (by norm_num)) fire rfl
    have hB : ent.splits + (ent.split + d.i * ent.splits) <
        Q.blocks ((L.ctaidOf (g/L.block)).get .z) := by
      have := Lib.blk_lt (r := (L.ctaidOf (g/L.block)).get .z)
        (s := (L.ctaidOf (g/L.block)).get .x) (i := d.i + 1) hp.splitsPos
        (by rw [← hblocks hlt31]; omega)
      rw [Nat.succ_mul] at this
      rw [hsplit, hsplits]
      omega
    obtain ⟨tok, hh, hc, key⟩ := bias_input hp (e := ent) (t := g % L.block)
      (B := ent.splits + (ent.split + d.i * ent.splits)) (j := j.val)
      (z := (L.ctaidOf (g/L.block)).get .z) (y := (L.ctaidOf (g/L.block)).get .y)
      hz hy2 htid hfirst hstride hrel hhead hoff hnb hvalid qlen hB (by omega) j.isLt
    refine ⟨_, _, _, j.val, _, rfl, rfl, rfl, hz, j.isLt, hB, (by rw [← hnb]; omega), tok, hh, hc,
      .inr ⟨hj, ?_⟩, ?_, size⟩
    · rw [hsplit, hsplits, sc, hsite]; simp [Site.afterS]; ring
    · rw [loc, key]

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end

/-! ## Softmax.Export.BiasVal -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control

private theorem bias_sites :
    (∀ j : Fin 64, Assumptions.inputReadSites.contains (680 + 2 * j.val) = true) ∧
      ∀ j : Fin 64, Assumptions.inputReadSites.contains (1124 + 2 * j.val) = true := by
  decide +kernel

/-- **A bias load returns the element of the relative logits it reads**: the one of the block
`x + R * splits` (preloads) or `x + (R + 1) * splits` (the loop's loads), `R` the polls of
`s_ready` before it, at the column `j` of the lane's half, as a `bf16` number. -/
public theorem bias_val {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (site : (∃ j : Fin 64, pc = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc = 1124 + 2 * j.val) :
    ∃ z x y j B : Nat, z = (L.ctaidOf (g / L.block)).get .z ∧ x = (L.ctaidOf (g / L.block)).get .x ∧
      y = (L.ctaidOf (g / L.block)).get .y ∧ j < 64 ∧ Q.nBias z ≤ B ∧
      ((pc = 680 + 2 * j ∧ B = x + V5.pollRound 1257 ((X.tr g).take k) * Q.splits) ∨
        (pc = 1124 + 2 * j ∧ B = x + (V5.pollRound 1257 ((X.tr g).take k) + 1) * Q.splits)) ∧
      rebuild 3 bs = .ok (Value.float .bf16 (Q.rel (Q.qStart z + token (g % L.block))
        (y * 6 + headInGroup (g % L.block))
        (B * 128 + 64 * (g % L.block / 16 % 2) + j + relPad - Q.blocks z * 128))) := by
  obtain ⟨z, x, y, j, B, hz, hx, hy, hzb, hj, hB, hn, ht, hh, hc, hsel, loc, size⟩ :=
    bias_at hp hX hf (.inl he) site
  have ro := LaunchReads.of_forall (hX.asm _ (show Assumptions.inputReadOnly ∈
    Assumptions.all by simp [Assumptions.all]))
  refine ⟨z, x, y, j, B, hz, hx, hy, hj, hn, hsel, LaunchReads.value hX ro he ?_
    (by rw [size]; rfl) (fun _ _ => trivial) (fun i hi => ?_) (by decide : 0 < 2) rfl⟩
  · rcases site with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact bias_sites.1 j
    · exact bias_sites.2 j
  · rw [loc]
    exact hp.relInput z hzb _ ht _ hh _ hc i hi
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.BiasEv -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof Control

private theorem token_eq : ∀ r < 64, r * 43 / 256 = r / 6 := by decide

private theorem bias_key {Q : Params} {L : Launch} {g R B j : Nat}
    (hz : Q.nBias ((L.ctaidOf (g / L.block)).get .z) ≤ B)
    (hB : B * 128 = 128 * (Q.splits * R + (L.ctaidOf (g / L.block)).get .x)) :
    Lib.laneBias Q L g R j = Q.rel (Q.qStart ((L.ctaidOf (g / L.block)).get .z) +
      token (g % L.block)) ((L.ctaidOf (g / L.block)).get .y * 6 + headInGroup (g % L.block))
      (B * 128 + 64 * (g % L.block / 16 % 2) + j + relPad -
        Q.blocks ((L.ctaidOf (g / L.block)).get .z) * 128) := by
  have hr : Control.row (g % L.block) < 64 := by unfold Control.row; omega
  have ht : token (g % L.block) = Control.row (g % L.block) / 6 := by
    unfold token; exact token_eq _ hr
  have hh : headInGroup (g % L.block) = Control.row (g % L.block) % 6 := by
    unfold headInGroup; rw [ht]; omega
  have key : Lib.laneKey Q L g R j = B * 128 + 64 * (g % L.block / 16 % 2) + j := by
    unfold Lib.laneKey; omega
  have en : Q.nBias ((L.ctaidOf (g / L.block)).get .z) * 128 ≤ Lib.laneKey Q L g R j := by
    rw [key]; omega
  have sr : Lib.softRow (g % L.block) = Control.row (g % L.block) := rfl
  unfold Lib.laneBias bias
  rw [ite_eq_left_iff.mpr (fun h => absurd en h)]
  simp only [Lib.laneHead, sr, ht, hh, key, relCol]
  congr 2
  omega

/-- **A bias load returns the specification's bias of its key** (the lane's thread, column and
round). -/
public theorem bias_ev {Q L m X g} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) : Lib.BiasEv Q L g X := by
  intro k pc a bs j hj he
  constructor
  · intro hpc
    obtain ⟨z, x, y, j', B, rfl, rfl, rfl, hj', hn, hsel, hv⟩ :=
      bias_val hp hX hf he (.inl ⟨⟨j, hj⟩, hpc⟩)
    rcases hsel with ⟨h1, hB⟩ | ⟨h1, -⟩
    · have : j' = j := by omega
      subst this
      rw [hv, bias_key hn (by rw [hB]; ring)]
    · omega
  · intro hpc
    obtain ⟨z, x, y, j', B, rfl, rfl, rfl, hj', hn, hsel, hv⟩ :=
      bias_val hp hX hf he (.inr ⟨⟨j, hj⟩, hpc⟩)
    rcases hsel with ⟨h1, -⟩ | ⟨h1, hB⟩
    · omega
    · have : j' = j := by omega
      subst this
      rw [hv, bias_key hn (by rw [hB]; ring)]

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Export.BiasHalf -/

section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX PTX.Proof

/-- **A bias load returns a bf16 number**: the element of the relative logits it reads. -/
public theorem bias_half {Q L m X g k pc a bs} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g,k) = some ⟨pc,.rd a bs⟩)
    (site : (∃ j : Fin 64, pc = 680 + 2 * j.val) ∨ ∃ j : Fin 64, pc = 1124 + 2 * j.val) :
    ∃ x, rebuild 3 bs = .ok (Value.float .bf16 x) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv⟩ := bias_val hp hX hf he site
  exact ⟨_, hv⟩

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end

/-! ## Softmax.Data.W1Preds -/

section

public section

/-! # The predicates and the bit words the first window's exact path needs

The two predicates of the lane's half (registers 1 and 2) are predicates for every thread of the
CTA (they read the thread index only), and the entry's register 484 is a 32-bit word. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (lookupD)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

@[expose] def isPredB : Value → Bool
  | .pred _ => true
  | _ => false

theorem pred_ctl : ∀ t < 256, isPredB (Gen.en_v591 (fun r => if r = 462 then b32 t else b32 0)) =
    true ∧ isPredB (Gen.en_v592 (fun r => if r = 462 then b32 t else b32 0)) = true := by
  decide +kernel

theorem isPredB_pred {v : Value} (h : isPredB v = true) : ∃ q, v = .pred q := by
  cases v <;> simp [isPredB] at h
  exact ⟨_, rfl⟩

theorem derV_12 (ht : g % L.block < 256) :
    (∃ q, derV e L g 1 = .pred q) ∧ ∃ q, derV e L g 2 = .pred q := by
  have h1 : derV e L g 1 = Gen.en_v591 (lookupD (G0 e L g)) := by
    simp [derV, G6, G5, G4, G3, G2, G1, lookupD, Gen.io_facts3, Gen.ie_facts1, Gen.ng_facts1,
      Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1, List.lookup]
  have h2 : derV e L g 2 = Gen.en_v592 (lookupD (G0 e L g)) := by
    simp [derV, G6, G5, G4, G3, G2, G1, lookupD, Gen.io_facts3, Gen.ie_facts1, Gen.ng_facts1,
      Gen.e8_facts1, Gen.dv_facts1, Gen.en_facts1, List.lookup]
  have h462 : lookupD (G0 e L g) 462 = b32 (g % L.block) := by simp [G0, lookupD]
  have c1 : Gen.en_v591 (lookupD (G0 e L g)) =
      Gen.en_v591 (fun r => if r = 462 then b32 (g % L.block) else b32 0) := by
    simp only [Gen.en_v591, Gen.en_v590, Gen.en_v589, h462, ↓reduceIte]
  have c2 : Gen.en_v592 (lookupD (G0 e L g)) =
      Gen.en_v592 (fun r => if r = 462 then b32 (g % L.block) else b32 0) := by
    simp only [Gen.en_v592, Gen.en_v588, Gen.en_v587, h462, ↓reduceIte]
  obtain ⟨p1, p2⟩ := pred_ctl _ ht
  rw [h1, h2, c1, c2]
  exact ⟨isPredB_pred p1, isPredB_pred p2⟩

theorem w1V_12 {d : D} (hs : d.c.site = .waitLd) :
    w1V e L g d 1 = derV e L g 1 ∧ w1V e L g d 2 = derV e L g 2 := by
  have go : ∀ r, r ∈ kW1 → r ∈ keysC → r ∉ waitControlRegs →
      r ≠ 498 → r ≠ 1914 → r ≠ 482 → r ≠ 484 → r ≠ 483 → r ≠ 199 →
      w1V e L g d r = derV e L g r := by
    intro r hr h' h hr1 hr2 hr3 hr4 hr5 hr6
    rw [w1V_eq hs hr]
    unfold lookupD baseF
    simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
    simp [dF, dFS, startF, pF, wF, wFS, hs, inRound, derF, lookup_factsFrom, h, h']
    simp only [List.lookup, beq_false_of_ne hr1, beq_false_of_ne hr2, beq_false_of_ne hr3,
      beq_false_of_ne hr4, beq_false_of_ne hr5, beq_false_of_ne hr6, Option.getD_none]
  exact ⟨go 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide),
    go 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)⟩

theorem w1V_484 {d : D} (hs : d.c.site = .waitLd) :
    ∃ w x, w1V e L g d 484 = .bits w x := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 484 ∉ waitControlRegs := by decide +kernel
  simp [dF, dFS, startF, hs, inRound, h, List.lookup]

/-! ## Branch conditions

Register 96 tests the key block against the first relative-bias block. Register 97 tests
whether the block ends before the words past the first token. -/

theorem w1V_483 {d : D} (hs : d.c.site = .waitLd) : w1V e L g d 483 = b32 e.nbias := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 483 ∈ waitControlRegs := by decide +kernel
  simp [h]
  simp [valueOf, scalarValue]

theorem w1V_1913 {d : D} (hs : d.c.site = .waitLd) :
    w1V e L g d 1913 = u32 (e.split + d.c.i * e.splits) := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 1913 ∈ waitControlRegs := by decide +kernel
  simp [h]
  simp [valueOf, scalarValue]

theorem w1V_482 {d : D} (hs : d.c.site = .waitLd) : w1V e L g d 482 = e.prior := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 482 ∉ waitControlRegs := by decide +kernel
  simp [dF, dFS, startF, hs, inRound, h, List.lookup]

theorem vP_96 (V : Nat → Value) : vP V 96 = Gen.w1p_v1299 V := by
  refine V'_out runP runP_ok (P := fun r v => r = 96 → v = Gen.w1p_v1299 V)
    (fun p hp => ?_) (show 96 ∈ runP.outs by decide +kernel) rfl
  change p ∈ Gen.w1p_facts1 V at hp
  simp only [Gen.w1p_facts1, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first | (intro h; dsimp only at h; omega) | (intro _; rfl)

theorem vA_97 (V : Nat → Value) : vA V 97 = Gen.w1a_v1464 (vP V) := by
  refine V'_out runA runA_ok (P := fun r v => r = 97 → v = Gen.w1a_v1464 (vP V))
    (fun p hp => ?_) (show 97 ∈ runA.outs by decide +kernel) rfl
  change p ∈ Gen.w1a_facts6 (vP V) at hp
  simp only [Gen.w1a_facts6, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first | (intro h; dsimp only at h; omega) | (intro _; rfl)

theorem pick96_iff {d : D} (hs : d.c.site = .waitLd)
    (hn : (e.split + d.c.i * e.splits : ℤ) < 2 ^ 31) (hb : (e.nbias : ℤ) < 2 ^ 31) :
    pick96 (w1V e L g d) = decide (((e.split + d.c.i * e.splits : Nat) : ℤ) < e.nbias) := by
  have n1 : e.split + d.c.i * e.splits < 2 ^ 32 := by omega
  unfold pick96
  rw [vP_96]
  have hN := w1V_1913 (e := e) (L := L) (g := g) hs
  have hB := w1V_483 (e := e) (L := L) (g := g) hs
  unfold u32 at hN hB
  rw [Nat.mod_eq_of_lt n1, b32_iw n1] at hN
  rw [b32_iw (by omega : e.nbias < 2 ^ 32)] at hB
  rw [Gen.w1p_bias_word _ _ _ hN hB]
  simp only [predBool, compare, trunc_idem]
  rw [toSigned_w (by omega) (by omega), toSigned_w (by omega) (by omega)]

/-- **Register 97**: the block lies entirely before the words past the first token. -/
theorem pick97_iff {d : D} (hs : d.c.site = .waitLd) {P0 : ℤ} (hp : e.prior = w32 P0)
    (hb : (e.split + d.c.i * e.splits) * 128 + 127 < 2 ^ 31) (h0 : 0 ≤ P0) (h1 : P0 < 2 ^ 31) :
    pick97 (w1V e L g d) =
      decide ((((e.split + d.c.i * e.splits) * 128 : Nat) : ℤ) + 127 ≤ P0) := by
  have n1 : (e.split + d.c.i * e.splits) * 128 < 2 ^ 32 := by omega
  unfold pick97
  rw [vA_97]
  unfold Gen.w1a_v1464 Gen.w1a_v1463
  have p1912 : vP (w1V e L g d) 1912 = w1V e L g d 1912 :=
    V'_notin runP runP_ok _ (by decide +kernel)
  have p482 : vP (w1V e L g d) 482 = w1V e L g d 482 :=
    V'_notin runP runP_ok _ (by decide +kernel)
  rw [p1912, p482, w1V_1912 hs, w1V_482 hs, hp]
  unfold u32
  rw [Nat.mod_eq_of_lt n1, b32_iw n1]
  have addTail (x : ℤ) :
      Gen.valOrZero (Gen.addColumns (w32 x) (Gen.immWord 127)) = w32 (x + 127) :=
    add_imm_w 127 x
  have compareTail (x y : ℤ) :
      Gen.valOrZero (Gen.compareWords .le .s (w32 x) (w32 y)) =
        .pred (compare .le .s 32 (truncBits 32 (BitVec.ofInt 64 x))
          (truncBits 32 (BitVec.ofInt 64 y))) := by
    simp [Gen.valOrZero, Gen.compareWords, Gen.word32, w32, trunc_idem, Ref.Vals.okVal,
      bind, Except.bind, pure, Except.pure]
  rw [addTail, compareTail]
  simp only [predBool, compare]
  rw [toSigned_w (by omega) (by omega), toSigned_w (by omega) (by omega)]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Snap -/

section

/-! # The first window's result from its native snapshot

At the shuffle of pc 1838 the native value machine records the wait of the score load (pc 1298)
the window ran from (`W1At`). The registers the window reads (`kW1`) hold, at the wait, the
canonical values `w1V` (`w1_inputs`); the window (`w1_fin`) and the uniqueness of the stop then
give the sent word, register 1520, as `vFin (w1V ..) 1520` (`w1_snap`). Register 1912 (the
round's key column) is read from the native facts (`softValAt0_1912`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Cert (At Holds)
open RegisterFacts (factsFrom holds_mem holds_of_pointwise lookupD mem_factsFrom)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

private theorem w1V_ctl {d : D} (hs : d.c.site = .waitLd) {r : Nat} (hr : r ∈ kW1)
    (hc : r ∈ waitControlRegs) : w1V e L g d r = valueOf e L g d.c r := by
  rw [w1V_eq hs hr]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  simp [hc]

theorem w1V_484' {d : D} (hs : d.c.site = .waitLd) :
    w1V e L g d 484 = .bits 32 (pastDiv (Lib.word e.prior)) := by
  rw [w1V_eq hs (by decide +kernel)]
  unfold lookupD baseF
  simp only [lookup_append_eq, waitControlFacts, lookup_factsFrom]
  have h : 484 ∉ waitControlRegs := by decide +kernel
  simp [dF, dFS, startF, hs, inRound, h, List.lookup]

private theorem keysC_12 : 1 ∈ keysC ∧ 2 ∈ keysC ∧ 1960 ∈ keysC := by decide +kernel

private theorem keysC_cst : ∀ r, 1961 ≤ r → r < 1993 → r ∈ keysC := by decide +kernel

/-- **The registers the first window reads** hold their canonical values at a native state of the
wait of the score load, given the round's key column (register 1912). -/
theorem w1_inputs {d : D} {s : TState} (hs : d.c.site = .waitLd)
    (hat : SoftValAt0 e L g d s)
    (h1912 : s.regs 1912 = some (u32 ((e.split + d.c.i * e.splits) * 128))) :
    Holds s.regs (factsFrom kW1 (w1V e L g d)) := by
  have hEV := softValAt0_entryValues hat
  obtain ⟨R0, hin, -, ⟨hA, -⟩, hP, -, hW, hDer, -⟩ := hat
  have hDS : Holds s.regs (factsFrom keysC (derV e L g)) := by
    refine loopSnap_holds ?_
    simpa [Ref.SoftmaxVals.DerAt, hs] using hDer
  have hC := hA.2.2.2.2.2.1
  simp only [Ref.Softmax.Ctl, hs] at hC
  obtain ⟨⟨-, -, -, hCol⟩, ⟨-, -, -, hN, -, -⟩, -, -⟩ := hC
  have hFr := hA.2.2.2.2.1
  refine holds_of_pointwise fun r hr => ?_
  have hr' := hr
  simp only [kW1, List.mem_append, List.mem_cons, List.mem_range'_1, List.not_mem_nil,
    or_false] at hr'
  rcases hr' with ((((h | h | h | h | h | h | h) | ⟨h1, h2⟩) | h | h) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · subst h
    rw [(w1V_12 hs).1]
    exact holds_mem hDS (mem_factsFrom keysC_12.1)
  · subst h
    rw [(w1V_12 hs).2]
    exact holds_mem hDS (mem_factsFrom keysC_12.2.1)
  · subst h
    rw [w1V_482 hs]
    exact hEV.prior
  · subst h
    rw [w1V_ctl hs hr (by decide +kernel)]
    have h0 := hFr 483 (Ref.Softmax.input_fresh (by simp))
    have h1 : R0 483 = some (b32 e.nbias) := by
      rw [show (483 : Nat) = Ref.Softmax.rNbias by kernel_rfl]
      exact hin.1.nbias
    rw [h0, h1]
    simp [valueOf, scalarValue]
  · subst h
    rw [w1V_484' hs]
    exact hEV.quotient
  · subst h
    rw [w1V_1912 hs]
    exact h1912
  · subst h
    rw [w1V_ctl hs hr (by decide +kernel)]
    have h1 : s.regs 1913 = some (Ref.Softmax.u32 (Ref.Softmax.block e d.c.i)) := by
      rw [show (1913 : Nat) = Ref.Softmax.rN by kernel_rfl]
      exact hN
    rw [h1]
    simp [valueOf, scalarValue, Ref.Softmax.block, Ref.Softmax.u32, u32]
  · rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (pack_mem (canon d) h1 h2)]
    refine hW (r, _) ?_
    have hw : wF d = packF d.v.cur ++ wordF nxtReg d.v.ld 64 := by
      simp only [wF, wFS, hs]
      rfl
    rw [hw]
    refine List.mem_append_left _ ?_
    have : r = 1916 + (r - 1916) := by omega
    simp only [packF, List.mem_map, List.mem_range]
    exact ⟨r - 1916, by omega, by rw [← this]; rfl⟩
  · subst h
    rw [w1V_1956 hs]
    rw [show (1956 : Nat) = Ref.Softmax.rCol by kernel_rfl]
    exact hCol
  · subst h
    rw [w1V, lookupD_mem (base_once (canon d) (by simp)) (step_mem (canon d))]
    exact holds_mem hDS (mem_factsFrom keysC_12.2.2)
  · rw [w1V_cst hs h1 h2]
    exact holds_mem hDS (mem_factsFrom (keysC_cst r h1 h2))
  · rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (score_mem (canon d) h1 h2)]
    have := hP hs (r - 2447) (by omega)
    rwa [show 2447 + (r - 2447) = r by omega] at this

private theorem kXin_fin : ∀ r ∈ kXin, r ∈ kFin := by decide +kernel

/-- **The first window's result** from its native snapshot: the registers `kXin` of the stop are
the window's result on the canonical values. -/
public theorem w1_snapK {d : D} {t : TState} (h5 : d.c.site = .shfl5) (hW : W1At e L g d t)
    (hst : V5.Core.Stops kernel Assumptions.all L g t)
    (hnub : ∀ f, out kernel Assumptions.all L g t ≠ .ev (.ub f)) :
    ∀ r ∈ kXin, t.regs r = some (vFin (w1V e L g d) r) := by
  obtain ⟨d0, s, ev, u, ins, hs0, hat, hc, hf, hn, hr⟩ := hW h5
  obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1298))
  have hu : u = PTX.next s := Softmax.Export.fires_tcWaitLd_next hf
  subst hu
  have hV : w1V e L g d = w1V e L g d0 := by
    obtain ⟨c', hnc, rfl⟩ := succ_inv hn
    simp only [Control.next, hs0, Option.some.injEq] at hnc
    subst hnc
    simp [w1V, canon, m0, record, hs0]
  have hin := w1_inputs hs0 hat (softValAt0_1912 hs0 hat)
  obtain ⟨-, -, -, ⟨⟨hpc, hsub, hacc, hft, -⟩, -⟩, -⟩ := hat
  have hAt : At (PTX.next s) 1299 (factsFrom kW1 (w1V e L g d0)) := by
    refine ⟨?_, by simp [PTX.next, hsub], by simp [PTX.next, hacc], by simp [PTX.next, hft], ?_⟩
    · simp only [PTX.next, hpc, hs0]
      rfl
    · exact hin
  rw [hV]
  rcases w1_fin (L := L) (g := g) (w1V e L g d0) _ hAt with ⟨u', hr', hu'⟩ | hd
  · have hst' : V5.Core.Stops kernel Assumptions.all L g u' :=
      ⟨_, V5.Core.out_event hu'.2.2.2.1 (hu'.1.symm ▸ (code_at% 1838)) rfl rfl⟩
    obtain rfl := V5.Core.stop_unique hr hr' hst hst'
    exact fun r hr => holds_mem hu'.2.2.2.2 (mem_factsFrom (kXin_fin r hr))
  · obtain ⟨f, hf'⟩ := V5.Core.Machine.Dead.all hd hr hst
    exact (hnub f hf').elim

/-- **The word a lane sends at pc 1838** from the native snapshot of the first window. -/
public theorem w1_snap {d : D} {t : TState} (h5 : d.c.site = .shfl5) (hW : W1At e L g d t)
    (hst : V5.Core.Stops kernel Assumptions.all L g t)
    (hnub : ∀ f, out kernel Assumptions.all L g t ≠ .ev (.ub f)) :
    t.regs 1520 = some (vFin (w1V e L g d) 1520) :=
  w1_snapK h5 hW hst hnub 1520 (by unfold kXin; exact List.Mem.head _)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
