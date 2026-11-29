-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Control.Machine
public import Kernels.TmlFa4Fwd.Proof.Correction.RefDef
import Kernels.TmlFa4Fwd.Proof.Correction.RefStep
import Kernels.TmlFa4Fwd.Proof.Correction.RefNext
import Lemmas.Flow.MemTmpl

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX.Flow

/-- The protocol reference invariant uses the ledger, round count and scheduler inputs. -/
@[expose] def Ref (p : Params) (L : Launch) (g : Nat) (dn : D × (Cnt → Nat)) : Prop :=
  RefCounts p L g (dn.1.scheduler, dn.2)

/-- Reads and shuffles of scheduler control words have reference sources. -/
@[expose] def Expect (d : D) (e : Event) : Prop :=
  match d.site with
  | .word _ | .q0 | .q1 | .uk | .down _ | .up _ _ | .total _ | .pre _ | .tiles _ =>
    ExpectD d.scheduler e
  | _ => True

/-- Project the strict value invariant onto the protocol ledger. -/
theorem Ref.of_data {p L g d n} (h : Correction.Ref p L g (d, n)) : Ref p L g (erase d, n) := by
  obtain ⟨r, l, hr⟩ := h.counts
  exact ⟨r, l, hr.cnt, hr.st, hr.lse, hr.sub, hr.pre, hr.loop, hr.tail⟩

/-- The rescale ballot carries the condition and result, even when the value machine's scale
word is unavailable. The other shapes already depend only on scheduler control words. -/
@[expose] def Ev (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .rvote _ => ∃ pred b, e.kind = .vote (2 ^ 32 - 1) pred b
  | _ => Correction.Ev p L g d.scheduler e

theorem Ev.of_data {p L g d e} (h : Correction.Ev p L g d e) : Ev p L g (erase d) e := by
  obtain ⟨s, v, k⟩ := d
  cases s with
  | rvote st => obtain ⟨b, he⟩ := h; exact ⟨_, b, he⟩
  | _ => exact h

theorem Ev.data_or_vote {p L g d e} (h : Ev p L g d e) :
    Correction.Ev p L g d.scheduler e ∨ ∃ pred b, e.kind = .vote (2 ^ 32 - 1) pred b := by
  obtain ⟨s, v, k⟩ := d
  cases s with
  | rvote st => exact .inr h
  | _ => exact .inl h

noncomputable section

variable {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event} {n : Cnt → Nat}

/-- Sites at which changing a payload preserves the protocol step. -/
@[expose] def payloadSite (s : Site) : Prop :=
  (∃ st, s = .rscale st ∨ s = .fsum st ∨ s = .fmax st ∨ s = .rvote st) ∨
    (∃ st c, s = .rld st c) ∨ ∃ st j, s = .fld st j

set_option hygiene false in
local macro "event_effect " h:term : tactic =>
  `(tactic| (rw [show e = ⟨e.pc, _⟩ from congrArg (Event.mk e.pc) $h]; rfl))

/-- A data-machine step representing a defined control step. Its input may differ only at
a data instruction, preserving event counts and the scheduler collectives. -/
@[expose] def Represents (p : Params) (L : Launch) (g : Nat) (d d' : D) (e : Event) : Prop :=
  ∃ (a : Correction.D) (ev : Event), Correction.Ev p L g d.scheduler ev ∧
    (∀ f, ev.kind ≠ .ub f) ∧ Correction.succ p L g d.scheduler ev = some (some a) ∧
    a.site = d'.site ∧ (erase a).v = d'.v ∧ a.k = d'.k ∧
    (∀ c, cls L g c ev = cls L g c e) ∧
    (ev = e ∨ (payloadSite d.site ∧
      ev.counts = e.counts ∧ Execution.isShfl ev = Execution.isShfl e ∧
      isFullVote ev = isFullVote e))

private theorem transport {a : Correction.D} {e' : Event} (_hJ : Ref p L g (d, n))
    (he : Correction.Ev p L g d.scheduler e') (hu : ∀ f, e'.kind ≠ .ub f)
    (hs : Correction.succ p L g d.scheduler e' = some (some a)) (hd : erase a = d')
    (hb : ∀ c, cls L g c e' = cls L g c e)
    (hm : e' = e ∨ (payloadSite d.site ∧
      e'.counts = e.counts ∧ Execution.isShfl e' = Execution.isShfl e ∧
      isFullVote e' = isFullVote e)) :
    Represents p L g d d' e :=
  ⟨a, e', he, hu, hs, congrArg D.site hd, congrArg D.v hd, congrArg D.k hd, hb, hm⟩

private def sampleBytes := (fv 0).toBytes.map some
private theorem sample_rd : rebuild 3 sampleBytes = .ok (fv 0) :=
  PTX.Proof.rebuild_scalar (by decide) rfl

private theorem sample_ld (sz : Nat) : ∃ f, flN sz (List.replicate sz (fv 0)) = some f := by
  have h : (List.range sz).all (fun i =>
      (fl32 ((List.replicate sz (fv 0)).getD i (.pred false))).isSome) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    have hlt := List.mem_range.mp hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, hlt, ↓reduceIte,
      Option.getD_some]
    rfl
  unfold flN
  rw [ite_eq_left h]
  exact ⟨_, rfl⟩

set_option hygiene false in
local macro "stat_ref " dst:term:max " using " set:term:max : tactic =>
  `(tactic| (
    simp only [succ] at hn
    split at hn
    · rename_i a bs hkind
      cases hn
      refine transport (a := ⟨$dst, $set v.scheduler 0 st, 0⟩) hJ
        (e' := ⟨e.pc, .rd a sampleBytes⟩) (.inl ⟨_, _, rfl⟩)
        (fun f h => by cases h) ?_ ?_ (fun c => by cases c <;> simp only [cls, hkind])
        (.inr ⟨.inl ⟨st, by simp⟩, by event_effect hkind, by event_effect hkind, by event_effect
            hkind⟩)
      · simp only [D.scheduler, Correction.succ, sample_rd, real32, scale32, max32_fv, fv] <;> rfl
      · fin_cases st <;> rfl
    · cases hn))

theorem represents (hJ : Ref p L g (d, n)) (he : Ev p L g d e) (hu : ∀ f, e.kind ≠ .ub f)
    (hn : succ p L g d e = some (some d')) : Represents p L g d d' e := by
  have direct (hev : Correction.Ev p L g d.scheduler e)
      (hs : (Correction.succ p L g d.scheduler e).map (Option.map erase) = some (some d')) :
      Represents p L g d d' e := by
    obtain ⟨x, hx, hm⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨a, rfl, ha⟩ := Option.map_eq_some_iff.mp hm
    exact transport hJ hev hu hx ha (fun _ => rfl) (.inl rfl)
  obtain ⟨s, v, k⟩ := d
  cases s with
  | rscale st => stat_ref (.rvote st) using setS
  | fsum st => stat_ref (.fmax st) using setRs
  | fmax st => stat_ref (.farr st) using setRm
  | rvote st =>
    obtain ⟨pred, b, hk⟩ := he
    let pred' := Assumption.erealCompare .lt ((sOf v.scheduler st).real : EReal) (1 : ℝ)
    let ev : Event := ⟨e.pc, .vote (2 ^ 32 - 1) pred' b⟩
    have h := hn
    simp only [succ, Correction.succ, D.scheduler, hk, Option.map_some, Option.some.injEq] at h
    exact transport hJ (e' := ev) ⟨b, rfl⟩ (fun _ he => by cases he) rfl h
      (fun c => by cases c <;> simp only [cls, hk, ev])
      (.inr ⟨.inl ⟨_, .inr (.inr (.inr rfl))⟩, by event_effect hk, by event_effect hk,
          by event_effect hk⟩)
  | rld st c =>
    obtain ⟨_, _, hQ⟩ := hJ
    have hk : k = 0 := hQ.sub rfl
    subst k
    simp only [succ] at hn
    split at hn
    · rename_i a vals sh heq
      cases hn
      obtain ⟨f, hf⟩ := sample_ld 16
      let ev : Event := ⟨e.pc, .tc (.ld a (List.replicate 16 (fv 0)) sh)⟩
      refine transport (d := ⟨.rld st c, v, 0⟩) (a := ⟨.rldw st c, {v.scheduler with xs := f}, 1⟩)
        ⟨_, _, hQ⟩ (e' := ev) (.inl ⟨_, _, _, rfl⟩) (fun _ h => by cases h)
        ?_ rfl (fun c => by cases c <;> simp only [cls, heq, ev])
        (.inr ⟨.inr (.inl ⟨_, _, rfl⟩), by event_effect heq, by event_effect heq, by event_effect
            heq⟩)
      simp only [D.scheduler, Correction.succ, ev, ↓reduceIte, hf]
    · cases hn
  | fld st j =>
    simp only [succ] at hn
    split at hn
    · rename_i a vals sh heq
      cases hn
      obtain ⟨f, hf⟩ := sample_ld 8
      let ev : Event := ⟨e.pc, .tc (.ld a (List.replicate 8 (fv 0)) sh)⟩
      refine transport (a := ⟨.fwl st j, {v.scheduler with ys := f}, 0⟩) hJ (e' :=
          ev) (.inl ⟨_, _, _, rfl⟩) (fun _ h => by cases h)
        ?_ rfl (fun c => by cases c <;> simp only [cls, heq, ev])
        (.inr ⟨.inr (.inr ⟨_, _, rfl⟩), by event_effect heq, by event_effect heq, by event_effect
            heq⟩)
      simp only [D.scheduler, Correction.succ, ev, hf]
    · cases hn
  | fdone st i =>
    apply direct he
    fin_cases st <;> fin_cases i
    · exact hn
    · exact hn
    · exact hn
    · change (if 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) then some (some _) else some none).map _ = _
      rw [ite_eq_left ⟨le_refl _, le_refl _⟩]
      exact hn
  | lse i =>
    apply direct he
    fin_cases i
    · change (if 0 ≤ (0 : ℝ) then some (some _) else some none).map _ = _
      rw [ite_eq_left (le_refl _)]
      exact hn
    · exact hn
  | _ => exact direct he hn

theorem ref_init : Ref p L g ((code p L g).init, fun _ => 0) :=
  Ref.of_data Correction.ref_init

/-- A strict step can use a representative data event when it has the same ledger effect. -/
private theorem transport_ref {a : Correction.D} {e' : Event} (hJ : Ref p L g (d, n))
    (he : Correction.Ev p L g d.scheduler e') (hu : ∀ f, e'.kind ≠ .ub f)
    (hs : Correction.succ p L g d.scheduler e' = some (some a)) (hd : erase a = d')
    (hb : ∀ c, cls L g c e' = cls L g c e) :
    Ref p L g (d', Code.bump (cls L g) n e) := by
  obtain ⟨r, l, hr⟩ := hJ
  obtain ⟨r', l', h⟩ := counts_step hr he hu hs
  have hh : Code.bump (cls L g) n e' = Code.bump (cls L g) n e := by
    funext c
    simp only [Code.bump, hb]
  rw [hh] at h
  cases hd
  exact ⟨r', l', h.cnt, h.st, h.lse, h.sub, h.pre, h.loop, h.tail⟩

theorem ref_kept (hJ : Ref p L g (d, n)) (he : Ev p L g d e) (hu : ∀ f, e.kind ≠ .ub f)
    (hn : succ p L g d e = some (some d')) : Ref p L g (d', Code.bump (cls L g) n e) := by
  obtain ⟨a, ev, hev, hu', hs, hsite, hv, hk, hb, _⟩ :=
    represents hJ he hu hn
  exact transport_ref hJ hev hu' hs (by cases d'; cases hsite; cases hv; cases hk; rfl) hb

theorem scheduler_ref {p L g d n} (h : Ref p L g (d, n)) :
    Correction.Ref p L g (d.scheduler, n) := by
  refine ⟨h, fun st _ => ?_⟩
  fin_cases st <;> exact le_refl (0 : ℝ)

/-- A protocol successor cannot stop on the shape, sign, or payload of a statistics or TMEM
read. Scheduler control words retain their existing reference-source contract. -/
theorem not_stop {p L g d e n} (hJ : Ref p L g (d, n)) (hE : Expect d e) :
    succ p L g d e ≠ some none := by
  have base (hs : ExpectD d.scheduler e) :
      ((Correction.succ p L g d.scheduler e).map (Option.map erase)) ≠ some none := by
    intro h
    obtain ⟨s, hs', hx⟩ := Option.map_eq_some_iff.mp h
    cases s with
    | none => exact Correction.not_stop (scheduler_ref hJ) hs hs'
    | some s => cases hx
  obtain ⟨s, v, k⟩ := d
  cases s with
  | rscale st | fsum st | fmax st | rld st c | fld st j =>
    simp only [succ]
    split <;> intro h <;> cases h
  | fdone st i =>
    fin_cases st <;> fin_cases i
    · exact base trivial
    · exact base trivial
    · exact base trivial
    · exact fun h => by cases h
  | lse i =>
    fin_cases i
    · exact fun h => by cases h
    · exact base trivial
  | word | down | up | total | vote | pre | tiles | q0 | q1 | uk => exact base hE
  | _ => exact base trivial

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
