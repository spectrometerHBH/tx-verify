-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Control.Machine

public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
open PTX.Flow

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-- A live value-machine transition retains exactly the control successor. -/
@[expose] def Projects {p : Params} {L : Launch} {g : Nat} (d : Softmax.D) : Prop :=
  ∀ e a, Softmax.succ p L g d e = some (some a) →
    succ p L g (erase d) e = some (some (erase a))

set_option hygiene false in
local macro "project_step" : tactic => `(tactic| (
  intro ev a hn
  simp only [succ, erase, D.scheduler, V.scheduler, D.site, D.v, D.k]
  simp only [Softmax.succ, D.scheduler, V.scheduler, word32, afterTiles, afterTotal, loopHead,
      scanExit, passStart, afterFirst, afterBias, afterPlain, plainEntry, afterRound,
      Softmax.D.ite] at hn ⊢
  repeat' split at hn
  all_goals simp_all (config := {maxSteps := 40000}) only [Option.map_some, Option.map_none,
      Option.some.injEq, reduceCtorEq, not_true_eq_false, false_implies, D.scheduler, V.scheduler,
    ↓reduceIte, Bool.false_eq_true, not_false_eq_true, Option.some_ne_none]
  all_goals first | rfl | (subst a; rfl)))

private theorem erase_branch (b : Bool) (u v : Softmax.D) :
    erase (Softmax.D.ite b u v) = if b then erase u else erase v := by
  cases b <;> rfl

private theorem erase_round {p L g} (d : Softmax.D) (r : Rd) :
    erase (afterRound p L g (erase d).scheduler r) = erase (afterRound p L g d r) := by
  obtain ⟨s, v, k, acc⟩ := d
  cases r <;> simp only [afterRound, afterFirst, afterPlain, afterBias, plainEntry,
      erase_branch] <;> rfl

private theorem proj_sched {p L g} {s : Site} (v : Softmax.V) (k : Fin 4) (acc : List Value)
    (hs : s = .setmax ∨ s = .bar1 ∨ (∃ x, s = .word x) ∨ (∃ x, s = .down x) ∨
      (∃ x y, s = .up x y) ∨ (∃ x, s = .total x) ∨ (∃ x, s = .vote x) ∨ (∃ x, s = .pre x) ∨
      (∃ x, s = .tiles x) ∨ s = .q0 ∨ s = .q1 ∨ s = .uk ∨ s = .wq) :
    Projects (p := p) (L := L) (g := g) ⟨s, v, k, acc⟩ := by
  rcases hs with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> project_step

private theorem proj_mid {p L g} {s : Site} (v : Softmax.V) (k : Fin 4) (acc : List Value)
    (hs : (∃ x, s = .ws x) ∨ (∃ x y, s = .sld x y) ∨ (∃ x, s = .sldw x) ∨ (∃ x, s = .wb x) ∨
      (∃ x y, s = .bld x y) ∨ (∃ x, s = .fence x) ∨ (∃ x, s = .bsync x) ∨ (∃ x, s = .barr x) ∨
      (∃ x, s = .stat x) ∨ (∃ x, s = .narr x) ∨ (∃ x y, s = .pst x y)) :
    Projects (p := p) (L := L) (g := g) ⟨s, v, k, acc⟩ := by
  rcases hs with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> project_step

private theorem proj_tail {p L g} {s : Site} (v : Softmax.V) (k : Fin 4) (acc : List Value)
    (hs : (∃ x y, s = .pwst x y) ∨ (∃ x, s = .parr x) ∨ (∃ x, s = .pws x) ∨ (∃ x, s = .pel x) ∨
      (∃ x, s = .parr2 x) ∨ (∃ x, s = .fin x) ∨ s = .finarr ∨ (∃ x, s = .wend x) ∨
      (∃ x, s = .barEnd x) ∨ (∃ x, s = .exit x)) :
    Projects (p := p) (L := L) (g := g) ⟨s, v, k, acc⟩ := by
  rcases hs with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> project_step

theorem projects {p L g} (d : Softmax.D) : Projects (p := p) (L := L) (g := g) d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases s with
  | pwend r =>
    intro e a h
    generalize hd : (⟨.pwend r, v, k, acc⟩ : Softmax.D) = d at *
    have hs : d.site = .pwend r := hd ▸ rfl
    have he : ∃ m q ok ac sc, e.kind = .wait m q ok ac sc := by
      simp only [Softmax.succ, hs] at h
      split at h
      · exact ⟨_, _, _, _, _, ‹_›⟩
      · cases h
    obtain ⟨m, q, ok, ac, sc, he⟩ := he
    subst d
    cases ok <;> simp only [Softmax.succ, he, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at h
    all_goals subst a
    · simp only [succ, erase, D.scheduler, Softmax.succ, he, Bool.false_eq_true, ↓reduceIte,
        Option.map_some]; rfl
    · simpa only [succ, erase, D.scheduler, Softmax.succ, he, ↓reduceIte, Option.map_some,
        Option.some.injEq] using (erase_round (p := p) (L := L) (g := g) ⟨.pwend r, v, k, acc⟩ r)
  | setmax | bar1 | word _ | down _ | up _ _ | total _ | vote _ | pre _ | tiles _ | q0 | q1
  | uk | wq => exact proj_sched v k acc (by simp)
  | ws _ | sld _ _ | sldw _ | wb _ | bld _ _ | fence _ | bsync _ | barr _ | stat _ | narr _
  | pst _ _ => exact proj_mid v k acc (by simp)
  | pwst _ _ | parr _ | pws _ | pel _ | parr2 _ | fin _ | finarr | wend _ | barEnd _ | exit _ =>
    exact proj_tail v k acc (by simp)

end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
