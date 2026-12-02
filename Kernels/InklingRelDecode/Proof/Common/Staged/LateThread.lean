-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.ControlSound
public import Kernels.InklingRelDecode.Proof.Common.Staged.Follow
public import Kernels.InklingRelDecode.Proof.Common.Staged.ValueMachine
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsAlpha
import Kernels.InklingRelDecode.Proof.Ref.StartupV5

/-! ## Common.LateThread -/

section

public section

/-! # The value thread machine without the softmax's launch constants

`lateThread` is the native V5 value thread machine the strict windows of a data lane run on (the
softmax's and the epilogue's, `Softmax/Soft/Window.lean`, `Epilogue/Strict/Lane.lean`): the
startup, then the native value slot its exit selects (`lateFragV`). The step map to the control
thread (`lateThread_stepMap`) gives the followed states (`lateFollowed`). -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX.V5.Core (b32)
open PTX PTX.Proof Softmax

noncomputable section

variable {Q : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The native value slots: the data role's value machine, the workers and the stubs. -/
@[expose, reducible] def lateFragV (Q : Params) (L : Launch) (g : Nat) :
    Role ⊕ Startup.Entry → V5.SiteMachine .deferred kernel Assumptions.all L g :=
  T5.withStubs (valueRole5 Q L g) Startup.Entry.pc

/-- The value thread machine for the strict late window. -/
@[expose, reducible]
def lateThread (Q : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g :=
  (V5.SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred (lateFragV Q L g)
    (T5.gatedExit Startup.enterOf (sel L g))).counted cls

theorem lateThread_init_eq :
    (lateThread Q L g).init = (.inl (Startup.init L g), fun _ => 0) := by
  have hn : Startup.enterOf (Startup.init L g) = none := by
    unfold Startup.init
    split <;> rfl
  simp only [lateThread, V5.SiteMachine.counted, V5.SiteMachine.branch]
  rw [V5.SiteMachine.enter_none (T5.gatedExit_none.mpr hn)]

/-- The hand-off of the native value thread machine from the startup to the roles. -/
theorem lateThread_handoff5 (hp : Pre Q L m) :
    V5.SiteMachine.Handoff (Ref.Startup.machine Q L g).toDeferred (lateFragV Q L g)
      (T5.gatedExit Startup.enterOf (sel L g)) := by
  intro d j t hx hat hinv
  obtain ⟨site, tm, x, w⟩ := d
  cases site <;> simp [T5.gatedExit, Startup.enterOf] at hx
  rename_i r
  cases r
  · simp only [sel] at hx
    subst hx
    exact dataVal_enter5 hp hat
  · simp only [sel] at hx
    subst hx
    exact worker_start5 hp hat

/-- **The value thread machine without the constants is sound.** -/
theorem lateThread_sound (hp : Pre Q L m) (hg : g < L.threads) : (lateThread Q L g).Sound := by
  obtain ⟨t0, hr, ha, hi⟩ := Ref.Startup.start (g := g) hp
  apply V5.SiteMachine.counted_sound
  apply V5.SiteMachine.branch_sound
    ⟨t0, hr, V5.SiteMachine.good_of_atD (C := (Ref.Startup.machine Q L g).toDeferred) ha hi⟩
  · intro d hx
    exact (Ref.Startup.stepAt hp d (exit_of_enterOf (T5.gatedExit_none.mp hx))).toDeferred
  · rintro ((⟨w⟩ | ⟨w, x⟩) | r) d
    · have steps := dataVal_steps5 (w := w) hp hg (fun _ _ hE => Ref.SoftmaxVals.stepAt hE
        (Ref.SoftmaxVals.alpha_run (L := L) (g := g))) d
      exact ⟨steps.site, steps.step⟩
    · exact worker_steps5 hp d
    · exact T5.stop_steps (by cases r <;> decide +kernel) d
  · exact lateThread_handoff5 hp

/-- Read the native value predicate at a softmax event of the value trace. -/
theorem softVal_fired_at {X : Execution} {k : Nat} {w : Value} {ent : Control.Entry}
    {y : Data.D} {n : Cls → Nat} {ev : Event} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (he : X.get (g, k) = some ev)
    (hs : V5.Frame.stateAt (lateThread Q L) X g k =
      some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl y⟩⟩, n)))
    (hu : ∀ f, ev.kind ≠ .ub f) :
    ∃ t ins o, (softValEx ent L g).AtD y t ∧ kernel.code[y.c.site.pc]? = some ins ∧
      Fires y.c.site.pc (eventTmpl Assumptions.all L g t ins.op) ev o := by
  obtain ⟨t, ins, o, ht, -, hc, hf⟩ :=
    Frame5.fired_siteU (fun g hg => lateThread_sound hp hg) hX he hs hu
  have hpc : Ref.Softmax.Site.pc y.c.site = y.c.site.pc := by
    cases y.c.site <;> rfl
  change kernel.code[Ref.Softmax.Site.pc y.c.site]? = some ins at hc
  change Fires (Ref.Softmax.Site.pc y.c.site) (eventTmpl Assumptions.all L g t ins.op) ev o at hf
  rw [hpc] at hc hf
  exact ⟨t, ins, o, ht, hc, hf⟩

/-- Drop the recorded words in a data slot. -/
@[expose] def eraseLateSlot (Q : Params) (L : Launch) (g : Nat) :
    (j : Role ⊕ Startup.Entry) → (lateFragV Q L g j).D → (fragV Q L g j).D
  | .inl (.prologue w) => dataValErase5 Q L g w
  | .inl (.dispatch _ _) => id
  | .inr _ => id

/-- Drop the recorded words while retaining the role and event counts. -/
@[expose] def lateErase (Q : Params) (L : Launch) (g : Nat) :
    (lateThread Q L g).D → (thread Q L g).D
  | (.inl d, n) => (.inl d, n)
  | (.inr ⟨j, d⟩, n) => (.inr ⟨j, eraseLateSlot Q L g j d⟩, n)

private theorem slotErase_init (j : Role ⊕ Startup.Entry) :
    eraseLateSlot Q L g j (lateFragV Q L g j).init = (fragV Q L g j).init := by
  rcases j with (⟨w⟩ | ⟨w, x⟩) | r <;> rfl

private theorem slotErase_next (j : Role ⊕ Startup.Entry) (d : (lateFragV Q L g j).D)
    (ev : Event) :
    ((lateFragV Q L g j).next d ev).map (Option.map (eraseLateSlot Q L g j)) =
      (fragV Q L g j).next (eraseLateSlot Q L g j d) ev := by
  rcases j with (⟨w⟩ | ⟨w, x⟩) | r
  · exact dataValNext5 d ev
  · change ((workerCode5 Q L g w x).next d ev).map _ = (workerCode5 Q L g w x).next d ev
    rcases (workerCode5 Q L g w x).next d ev with _ | _ | d' <;> rfl
  · rfl

theorem lateThread_stepMap : Frame5.StepMap (lateThread Q L) (thread Q L) (lateErase Q L) where
  init g := by
    rw [thread_init_eq]
    have hn : Startup.enterOf (Startup.init L g) = none := by
      unfold Startup.init
      split <;> rfl
    have hx : T5.gatedExit Startup.enterOf (sel L g) (Startup.init L g) = none :=
      T5.gatedExit_none.mpr hn
    simp only [lateThread, V5.SiteMachine.counted, V5.SiteMachine.branch, lateErase]
    rw [V5.SiteMachine.enter_none hx]
  next g s ev := by
    obtain ⟨d | ⟨j, d⟩, n⟩ := s
    · simp only [lateThread, thread, threadN, V5.SiteMachine.counted, V5.SiteMachine.branch,
        lateErase]
      rcases Startup.succ L g d ev with _ | _ | d'
      · rfl
      · rfl
      · simp only [Option.map_some]
        unfold V5.SiteMachine.enter
        cases (T5.gatedExit Startup.enterOf (sel L g) d') with
        | none => rfl
        | some r =>
          simp [lateErase]
          exact slotErase_init r
    · have h := slotErase_next j d ev
      change ((lateFragV Q L g j).next d ev |>.map _ |>.map _ |>.map _) =
        ((fragV Q L g j).next (eraseLateSlot Q L g j d) ev |>.map _ |>.map _)
      rw [← h]
      rcases (lateFragV Q L g j).next d ev with _ | _ | d' <;> rfl

/-- Lift a followed Softmax control state to the native value state of the same site. -/
theorem lateSoft_of_control {X : Execution} {k : Nat} {w : Value} {ent : Control.Entry}
    {d : Control.D} {n : Cls → Nat}
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (softState w ent d n))) :
    ∃ y : Data.D, y.c = d ∧ V5.Frame.stateAt (lateThread Q L) X g k =
      some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inl y⟩⟩, n)) := by
  have hm := Frame5.stateAt_map (lateThread_stepMap (Q := Q) (L := L)) X g k
  rw [hs] at hm
  rcases hn : V5.Frame.stateAt (lateThread Q L) X g k with _ | _ | ⟨s | ⟨j, s⟩, cnt⟩
  · rw [hn] at hm
    cases hm
  · rw [hn] at hm
    cases hm
  · rw [hn] at hm
    cases hm
  · rw [hn] at hm
    rcases j with (⟨word⟩ | ⟨word, x⟩) | r
    · rcases s with d0 | ⟨entry, y | ⟨u, z⟩⟩
      · cases hm
      · cases hm
        exact ⟨y, rfl, rfl⟩
      · cases hm
    · cases hm
    · cases hm

/-- **The value thread machine without the constants follows the lane.** -/
theorem lateFollowed {X : Execution} (hf : Follow Q L X) (hg : g < L.threads) (k : Nat) :
    V5.Frame.FollowedAt (lateThread Q L) (fun g σ => guardedTable Q L g (lateErase Q L g σ)) X g
      k := by
  have hm := Frame5.stateAt_map (lateThread_stepMap (Q := Q) (L := L)) X g k
  refine ⟨fun h => ?_, fun d hd => ?_⟩
  · rw [h] at hm
    exact (hf g hg k).1 hm.symm
  · exact (hf g hg k).2 _ (Frame5.stateAt_map_some lateThread_stepMap hd)


/-! ## The first state of the epilogue -/

private theorem v5_enter_inr {P : V5.SiteMachine .deferred kernel Assumptions.all L g} {ι : Type}
    {R : ι → V5.SiteMachine .deferred kernel Assumptions.all L g} {exit : P.D → Option ι}
    {d : P.D} {i : ι} {r : (R i).D} (h : V5.SiteMachine.enter P R exit d = .inr ⟨i, r⟩) :
    r = (R i).init := by
  unfold V5.SiteMachine.enter at h
  split at h
  · simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact (eq_of_heq h).symm
  · cases h

private theorem v5_next_inr {P : V5.SiteMachine .deferred kernel Assumptions.all L g} {ι : Type}
    {R : ι → V5.SiteMachine .deferred kernel Assumptions.all L g} {exit : P.D → Option ι}
    {i : ι} {d : (R i).D} {e : Event} {x : (V5.SiteMachine.branch P R exit).D}
    (h : (V5.SiteMachine.branch P R exit).next (.inr ⟨i, d⟩) e = some (some x)) :
    ∃ d', (R i).next d e = some (some d') ∧ x = .inr ⟨i, d'⟩ := by
  rw [V5.SiteMachine.branch_next_inr] at h
  rcases h' : (R i).next d e with _ | _ | d' <;> rw [h'] at h <;> simp at h
  exact ⟨d', rfl, h.symm⟩

private theorem v5_next_inl {P : V5.SiteMachine .deferred kernel Assumptions.all L g} {ι : Type}
    {R : ι → V5.SiteMachine .deferred kernel Assumptions.all L g} {exit : P.D → Option ι}
    {d : P.D} {e : Event} {x : (V5.SiteMachine.branch P R exit).D}
    (h : (V5.SiteMachine.branch P R exit).next (.inl d) e = some (some x)) :
    ∃ d', P.next d e = some (some d') ∧ x = V5.SiteMachine.enter P R exit d' := by
  change (P.next d e).map (Option.map (V5.SiteMachine.enter P R exit)) = _ at h
  rcases h' : P.next d e with _ | _ | d' <;> rw [h'] at h <;> simp at h
  exact ⟨d', rfl, h.symm⟩

/-- The epilogue's state entered from the softmax's slot is its first state. -/
private theorem soft_init {ent : Softmax.Control.Entry} {z : Epilogue.Control.D}
    (h : (softValCode5 ent L g).init = .inr ⟨(), z⟩) : z = {} := by
  change V5.SiteMachine.enter (softValEx ent L g)
    (fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g % L.block)) L g)
    (fun d => epiExit5 d.c) (softValEx ent L g).init = _ at h
  exact v5_enter_inr h

private theorem lateData_init {w : Value} {ent : Softmax.Control.Entry} {z : Epilogue.Control.D}
    (h : (dataValCode5 Q L g w).init = .inr ⟨ent, .inr ⟨(), z⟩⟩) : z = {} :=
  soft_init (v5_enter_inr (P := Ref.PrologueVals.machine Q L g w)
    (R := fun e => softValCode5 e L g) (exit := fun d => dataExit5 Q L g w d.c)
    (d := (Ref.PrologueVals.machine Q L g w).init) (i := ent) h).symm

theorem first_epi {σ : (lateThread Q L g).D} {e : Event} {w : Value}
    {ent : Softmax.Control.Entry} {z : Epilogue.Control.D} {n : Cls → Nat}
    (hn : (lateThread Q L g).next σ e =
      some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inr ⟨(), z⟩⟩⟩, n)))
    (hpc : (lateThread Q L g).pc σ < 2565) : z = {} := by
  obtain ⟨σ0, n0⟩ := σ
  rw [V5.SiteMachine.counted_next] at hn
  rcases hx : (V5.SiteMachine.branch (Ref.Startup.machine Q L g).toDeferred (lateFragV Q L g)
    (T5.gatedExit Startup.enterOf (sel L g))).next σ0 e with _ | _ | x <;> rw [hx] at hn
  · cases hn
  · cases hn
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, -⟩ := hn
  rcases σ0 with s | ⟨j, d⟩
  · obtain ⟨s', -, hs'⟩ := v5_next_inl hx
    have h2 : (dataValCode5 Q L g w).init = .inr ⟨ent, .inr ⟨(), z⟩⟩ := (v5_enter_inr hs'.symm).symm
    exact lateData_init h2
  · obtain ⟨d', hd', hx'⟩ := v5_next_inr hx
    simp only [Sum.inr.injEq, Sigma.mk.injEq] at hx'
    obtain ⟨rfl, hx'⟩ := hx'
    have hx'' := (eq_of_heq hx').symm
    subst hx''
    rcases d with p | ⟨ent0, sd | ⟨u, z0⟩⟩
    · obtain ⟨p', -, hp'⟩ := v5_next_inl (P := Ref.PrologueVals.machine Q L g w)
        (R := fun e => softValCode5 e L g) (exit := fun d => dataExit5 Q L g w d.c) hd'
      have h3 := (v5_enter_inr hp'.symm).symm
      exact soft_init h3
    · obtain ⟨d2, hd2, hx2⟩ := v5_next_inr (P := Ref.PrologueVals.machine Q L g w)
        (R := fun e => softValCode5 e L g) (exit := fun d => dataExit5 Q L g w d.c) hd'
      obtain ⟨rfl, hx3⟩ := Sigma.mk.inj (Sum.inr.inj hx2)
      obtain rfl := (eq_of_heq hx3).symm
      obtain ⟨s', -, hs'⟩ := v5_next_inl (P := softValEx ent L g)
        (R := fun _ : Unit => Ref.Epilogue.machine (epiEntry5 ent (g % L.block)) L g)
        (exit := fun d => epiExit5 d.c) hd2
      exact v5_enter_inr hs'.symm
    · exfalso
      change Epilogue.Site.pc z0.site < 2565 at hpc
      cases z0 with | mk s v => cases s <;> simp [Epilogue.Site.pc, Epilogue.storePc] at hpc; omega

/-- The state before an event of the value thread machine. -/
theorem lateThread_prev {X : Execution} {k : Nat} {e : Event} {x : (lateThread Q L g).D}
    (he : (X.tr g)[k]? = some e)
    (hs : V5.Frame.stateAt (lateThread Q L) X g (k + 1) = some (some x)) :
    ∃ σ, V5.Frame.stateAt (lateThread Q L) X g k = some (some σ) ∧
      (lateThread Q L g).next σ e = some (some x) := by
  rw [V5.Frame.stateAt_succ he] at hs
  rcases h : V5.Frame.stateAt (lateThread Q L) X g k with _ | _ | σ <;> rw [h] at hs
  · cases hs
  · cases hs
  · exact ⟨σ, rfl, hs⟩

/-- **The lane enters the epilogue at its first state**: an epilogue state of the value thread
machine whose previous event is an ordinary event before pc 2565 is the epilogue's first state. -/
theorem epi_first_state (hp : Pre Q L m) {X : Execution}
    (hX : Consistent L kernel Assumptions.all m X) {i : Nat} {w : Value}
    {ent : Softmax.Control.Entry} {z : Epilogue.Control.D} {n : Cls → Nat} {e' : Event}
    (hs : V5.Frame.stateAt (lateThread Q L) X g (i + 1) =
      some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inr ⟨(), z⟩⟩⟩, n)))
    (he' : X.get (g, i) = some e') (hpc : e'.pc < 2565) (hu : ∀ f, e'.kind ≠ .ub f) :
    z = {} := by
  obtain ⟨σ, hσ, hn⟩ := lateThread_prev he' hs
  have h1 : e'.pc = (lateThread Q L g).pc σ :=
    Frame5.event_pcU (C := lateThread Q L) (fun g hg => lateThread_sound hp hg) hX he' hσ hu
  dsimp only at hn
  exact first_epi hn (by omega)

/-- **The lane is at the first state of the epilogue before its event `i`**: the value thread
machine's state there and the entry's facts the epilogue's window needs; from the lane's state
after its first `i` events, local steps reach a concrete state of the machine's state whose row
sum (register 1915) and LSE word (register 524) are `.f32` data. -/
structure EpiAt (Q : Params) (L : Launch) (X : Execution) (g i : Nat) : Prop where
  state : ∃ w ent n, V5.Frame.stateAt (lateThread Q L) X g i =
    some (some (.inr ⟨.inl (.prologue w), .inr ⟨ent, .inr ⟨(), {}⟩⟩⟩, n)) ∧
    ent.base = b32 0 ∧ ent.outBase % 4 = 0 ∧ ent.lseBase % 4 = 0
  start : ∀ d t0, V5.Frame.stateAt (lateThread Q L) X g i = some (some d) →
    Run kernel Assumptions.all L g {} ((X.tr g).take i) (some t0) →
    ∃ t1, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t1 ∧
      (lateThread Q L g).AtD d t1 ∧ (lateThread Q L g).inv d ∧
      (∃ x, t1.regs 1915 = some x ∧ Ref.Epilogue.D32 x) ∧
      (∃ x, t1.regs 524 = some x ∧ Ref.Epilogue.D32 x)

end
end PTX.Kernels.InklingRelDecode.Proof

end
end
