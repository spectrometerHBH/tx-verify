-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
public import Kernels.InklingRelDecode.Proof.Common.ControlRoles
public import Kernels.InklingRelDecode.Proof.Dispatch.Meta
public import Kernels.InklingRelDecode.Proof.Loader.Ref
import Kernels.InklingRelDecode.Proof.Ref.PrologueV5
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5
import Kernels.InklingRelDecode.Proof.Ref.StartupV5
public import Kernels.InklingRelDecode.Proof.Softmax.Sites

/-! ## Common.Sound -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A startup state that enters no role is no exit of the native startup. -/
theorem exit_of_enterOf {d : Startup.D} (h : Startup.enterOf d = none) :
    Ref.Startup.exit d = none := by
  obtain ⟨site, tm, x, w⟩ := d
  cases site <;> simp_all [Startup.enterOf, Ref.Startup.exit]

/-- The hand-off of the native startup to the roles and stubs. -/
theorem thread_handoff5 (hp : Pre Q L m) :
    V5.SiteMachine.Handoff (Ref.Startup.machine Q L g).toDeferred (fragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) := by
  intro d j t hx hat hinv
  obtain ⟨site, tm, x, w⟩ := d
  cases site <;> simp [T5.gatedExit, Startup.enterOf] at hx
  rename_i r
  cases r
  · simp only [sel] at hx
    subst hx
    exact data_enter5 hat
  · simp only [sel] at hx
    subst hx
    exact worker_start5 hp hat

/-- The thread's first state is a concrete state of the startup's. -/
theorem thread_start (hp : Pre Q L m) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      (thread Q L g).AtD (thread Q L g).init t ∧ (thread Q L g).inv (thread Q L g).init := by
  obtain ⟨t, ht, ha, hi⟩ := Ref.Startup.start (g := g) hp
  have hx : Startup.enterOf (Startup.init L g) = none := by unfold Startup.init; split <;> rfl
  refine ⟨t, ht, ?_⟩
  rw [thread_init_eq]
  exact ⟨ha, hi, T5.gatedExit_none.mpr hx⟩

/-- **The thread machine is sound.** -/
theorem thread_sound (hp : Pre Q L m) (hg : g < L.threads) : (thread Q L g).Sound := by
  obtain ⟨t0, ht0, hg0⟩ := Ref.Startup.start (g := g) hp
  apply V5.SiteMachine.counted_sound
  apply V5.SiteMachine.branch_sound
    ⟨t0, ht0, V5.SiteMachine.good_of_atD (C := (Ref.Startup.machine Q L g).toDeferred) hg0.1 hg0.2⟩
  · intro d hx
    apply V5.SiteMachine.StepAt.toDeferred
    exact Ref.Startup.stepAt hp d (exit_of_enterOf (T5.gatedExit_none.mp hx))
  · rintro (i | r) d
    · cases i with
      | dispatch => exact worker_steps5 hp d
      | prologue =>
        exact data_steps5 hp hg (fun d _ => Ref.Prologue.stepAt_all hp d)
          (fun _ _ hE => Ref.Softmax.stepAt' hE) d
    · exact T5.stop_steps (by cases r <;> decide +kernel) d
  · exact thread_handoff5 hp

/-- The concrete state that fires an event of the thread machine. -/
theorem thread_fired {X : Execution} {k : Nat} {e : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) {d : (thread Q L g).D}
    (he : X.get (g, k) = some e) (hs : V5.Frame.stateAt (thread Q L) X g k = some (some d))
    (hu : ∀ f, e.kind ≠ .ub f) :
    ∃ t ins o, (thread Q L g).AtD d t ∧ (thread Q L g).inv d ∧
      kernel.code[(thread Q L g).pc d]? = some ins ∧
      Fires ((thread Q L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o :=
  Frame5.fired_siteU (fun _ hg => thread_sound hp hg) hX he hs hu

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.Where -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {g : Nat}

abbrev workerState {Q L g} (w : Value) (x : BitVec 64) (r : Worker)
    (d : (workerFrag5 Q L g w x r).D) (n : Cls → Nat) : (thread Q L g).D :=
  (.inr ⟨.inl (.dispatch w x), .inr ⟨r, d⟩⟩, n)

abbrev softState {Q L g} (w : Value) (e : Softmax.Control.Entry) (s : Softmax.Control.D)
    (n : Cls → Nat) : (thread Q L g).D := (.inr ⟨.inl (.prologue w),.inr ⟨e,.inl s⟩⟩,n)

abbrev epiState {Q L g} (w : Value) (e : Softmax.Control.Entry) (s : Epilogue.Control.D)
    (n : Cls → Nat) : (thread Q L g).D := (.inr ⟨.inl (.prologue w),.inr ⟨e,.inr ⟨(),s⟩⟩⟩,n)

abbrev proState {Q L g} (w : Value) (s : Prologue.Control.D) (n : Cls → Nat) :
    (thread Q L g).D := (.inr ⟨.inl (.prologue w),.inl s⟩,n)

/-- Interior PC intervals exclude shared handoff PCs. -/
structure Placement (d : (thread Q L g).D) (p : Nat) : Prop where
  worker : 2344 < p → p < 2557 → p ≠ 2422 →
    ∃ w x r s n, d = workerState w x r s n
  softmax : 574 < p → p < 2331 → ∃ w e s n, d = softState w e s n
  prologue : 27 < p → p < 574 → ∃ w s n, d = proState w s n

  epilogue : 2565 ≤ p → p < 2853 → (thread Q L g).inv d → ∃ w e s n, d = epiState w e s n

  startup : p < 27 → ∃ s n, d = (.inl s,n)

  dispatchRead : p=2340 → ∃ w x r n, d=(.inr ⟨.inl (.dispatch w x),.inl ⟨.read,r⟩⟩,n)

private theorem apart (p : Nat) (worker : ¬ (2344 < p ∧ p < 2557 ∧ p ≠ 2422))
    (soft : ¬ (574 < p ∧ p < 2331)) (pro : ¬ (27 < p ∧ p < 574))
    (epi : ¬ (2565 ≤ p ∧ p < 2853)) (d : (thread Q L g).D)
    (hs : p < 27 → ∃ s n, d = (.inl s,n))
    (hd : p=2340 → ∃ w x r n, d=(.inr ⟨.inl (.dispatch w x),.inl ⟨.read,r⟩⟩,n)) :
    Placement d p :=
  ⟨fun a b c => (worker ⟨a,b,c⟩).elim,fun a b => (soft ⟨a,b⟩).elim,
    fun a b => (pro ⟨a,b⟩).elim,fun a b _ => (epi ⟨a,b⟩).elim,hs,hd⟩

theorem state_role (d : (thread Q L g).D) : Placement d ((thread Q L g).pc d) := by
  obtain ⟨s,n⟩ := d
  rcases s with ⟨s,tm,x,w⟩ | ⟨r,s⟩
  · apply apart s.pc
    case hs => exact fun _ => ⟨_,_,rfl⟩
    case hd =>
      intro eq; exfalso; revert eq
      cases s <;> first | decide | (rename_i r; cases r <;> decide)
    all_goals cases s <;> first | decide | (rename_i r; cases r <;> decide)
  · rcases r with r | r
    · cases r with
      | prologue w =>
        rcases s with s|⟨e,s|⟨⟨⟩,s⟩⟩
        · have range := s.site.pc_range
          apply Placement.mk (p := s.site.pc)
          · omega
          · omega
          · exact fun _ _ => ⟨w,s,n,rfl⟩
          · omega
          · omega
          · omega
        · have range := s.site.pc_range
          have lower : 574 ≤ s.site.pc := by
            rcases range with h|h
            · exact h.1
            · rw [h]; decide
          apply Placement.mk (p := s.site.pc)
          · rcases range with h|h
            · omega
            · rw [h]; change 2344 < 2565 → 2565 < 2557 → _; omega
          · exact fun _ _ => ⟨w,e,s,n,rfl⟩
          · omega
          · intro lo _ inv
            rcases range with h|h
            · omega
            · have no : epiExit s = none := inv.2
              simp [epiExit,h] at no
          · omega
          · rcases range with h|h
            · omega
            · rw [h]; intro eq; cases eq
        · have range := s.site.pc_range
          apply Placement.mk (p := s.site.pc)
          · omega
          · omega
          · omega
          · exact fun _ _ _ => ⟨w,e,s,n,rfl⟩
          · omega
          · omega
      | dispatch w x =>
        rcases s with ⟨s,i⟩ | ⟨r,s⟩
        · apply apart s.pc
          case hs => intro h; exact False.elim ((by cases s <;> decide : ¬ s.pc < 27) h)
          case hd => cases s <;> intro eq <;> first | exact ⟨w,x,i,n,rfl⟩ | cases eq
          all_goals cases s <;> decide
        · have bounds : 2337 ≤ (workerFrag5 Q L g w x r).pc s ∧
              (workerFrag5 Q L g w x r).pc s < 2565 := by
            cases r with
            | mma =>
              change 2337 ≤ Ref.Mma.Site.pc s.site ∧ Ref.Mma.Site.pc s.site < 2565
              generalize s.site = site
              cases site <;> first | decide | (rename_i j; fin_cases j <;> decide)
            | loader =>
              change 2337 ≤ Ref.Loader.Site.pc s.site ∧ Ref.Loader.Site.pc s.site < 2565
              generalize s.site = site
              cases site <;> first | decide | (rename_i j; fin_cases j <;> decide) |
                (rename_i j b; fin_cases j <;> cases b <;> decide)
          apply Placement.mk (p := (workerFrag5 Q L g w x r).pc s)
          · exact fun _ _ _ => ⟨w,x,r,s,n,rfl⟩
          · omega
          · omega
          · omega
          · omega
          · intro eq
            exfalso
            cases r <;> first | change Ref.Mma.Site.pc s.site = 2340 at eq |
              change Ref.Loader.Site.pc s.site = 2340 at eq
            all_goals generalize s.site=z at eq; revert eq
            all_goals cases z <;> repeat' first | decide +kernel | (rename_i j; revert j)
    · cases r with
      | dp => exact apart 27 (by decide) (by decide) (by decide) (by decide) _ (by omega) (by omega)
      | worker =>
        exact apart 2337 (by decide) (by decide) (by decide) (by decide) _ (by omega) (by omega)

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.WorkerInvNext -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

private theorem enter_worker_inv {Q L g w x} (d : Dispatch.D)
    (ok : d.site=.exitDealloc → g%L.block<32) :
    (workerCode5 Q L g w x).inv (V5.SiteMachine.enter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry d) := by
  obtain ⟨s,r⟩ := d
  cases s <;> first | exact ⟨ok,rfl⟩ | exact ⟨rfl,rfl⟩ | exact ⟨nofun,rfl⟩

private theorem return_worker_inv {Q L g w x i} (d : (workerFrag5 Q L g w x i).D)
    (ok : (workerFrag5 Q L g w x i).inv d) :
    (workerCode5 Q L g w x).inv (V5.SiteMachine.backEnter (dispatchHead5 Q L g w x)
      (workerFrag5 Q L g w x) workerEntry (workerBack5 Q L g w x) i d) := by
  cases i <;> obtain ⟨s,rest⟩ := d <;> cases s <;> first | exact ⟨ok,rfl⟩ | exact ⟨nofun,rfl⟩

theorem worker_inv_next {Q L g w x d dn ev} (hi : (workerCode5 Q L g w x).inv d)
    (move : (workerCode5 Q L g w x).next d ev=some (some dn)) : (workerCode5 Q L g w x).inv dn := by
  rcases d with d|⟨i,d⟩
  · change (Dispatch.next L g d ev).map _ = _ at move
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp move
    obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
    exact enter_worker_inv _ (Dispatch.inv_next step)
  · change ((workerFrag5 Q L g w x i).next d ev).map _ = _ at move
    obtain ⟨_,step,h⟩ := Option.map_eq_some_iff.mp move
    obtain ⟨sn,rfl,rfl⟩ := Option.map_eq_some_iff.mp h
    apply return_worker_inv
    cases i with
    | loader => exact Loader.inv_next step
    | mma => exact Mma.inv_next hi.1 step

end PTX.Kernels.InklingRelDecode.Proof

end
end
