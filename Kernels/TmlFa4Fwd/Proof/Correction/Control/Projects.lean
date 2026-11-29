-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Control.Machine

public section
namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
open PTX.Flow

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-- A live value-machine transition retains exactly the control successor. -/
@[expose] def Projects {p : Params} {L : Launch} {g : Nat} (d : Correction.D) : Prop :=
  ∀ e a, Correction.succ p L g d e = some (some a) →
    succ p L g (erase d) e = some (some (erase a))

set_option hygiene false in
local macro "project_step" : tactic => `(tactic| (
  intro ev a hn
  simp only [succ, erase, D.scheduler, V.scheduler, D.site, D.v, D.k]
  simp only [Correction.succ, D.scheduler, V.scheduler, blocks, word32, afterTiles, afterTotal,
      loopHead, scanExit, passStart, real32, scale32, max32, enterRounds, roundEnd, afterVote,
      afterFinal, afterLse, Correction.D.ite] at hn ⊢
  repeat' split at hn
  all_goals simp_all (config := {maxSteps := 40000}) only [Option.map_some, Option.map_none,
      Option.some.injEq, reduceCtorEq, not_true_eq_false, false_implies, D.scheduler, V.scheduler,
    ↓reduceIte, Bool.false_eq_true, not_false_eq_true, Option.some_ne_none]
  all_goals first | rfl | (subst a; rfl)))

private theorem proj_sched {p L g} {s : Site} (v : Correction.V) (k : Fin 4)
    (hs : s = .setmax ∨ s = .bar1 ∨ (∃ x, s = .arr x) ∨ (∃ x, s = .word x) ∨
      (∃ x, s = .down x) ∨ (∃ x y, s = .up x y) ∨ (∃ x, s = .total x) ∨ (∃ x, s = .vote x) ∨
      (∃ x, s = .pre x) ∨ (∃ x, s = .tiles x) ∨ s = .q0 ∨ s = .q1 ∨ s = .uk ∨ s = .free) :
    Projects (p := p) (L := L) (g := g) ⟨s, v, k⟩ := by
  rcases hs with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> project_step

private theorem proj_rescale {p L g} {s : Site} (v : Correction.V) (k : Fin 4)
    (hs : (∃ x, s = .rbar x) ∨ (∃ x, s = .rscale x) ∨ (∃ x, s = .rvote x) ∨
      (∃ x y, s = .rld x y) ∨ (∃ x y, s = .rldw x y) ∨ (∃ x y, s = .rst x y) ∨
      (∃ x, s = .rwait x) ∨ (∃ x y, s = .rarr x y)) :
    Projects (p := p) (L := L) (g := g) ⟨s, v, k⟩ := by
  rcases hs with ⟨_, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, _, rfl⟩
  · project_step
  · fin_cases x <;> project_step
  · fin_cases x <;> project_step
  · project_step
  · project_step
  · project_step
  · project_step
  · project_step

private theorem proj_final {p L g} {s : Site} (v : Correction.V) (k : Fin 4)
    (hs : s = .farr0 ∨ (∃ x, s = .fbar x) ∨ (∃ x, s = .fsum x) ∨ (∃ x, s = .fmax x) ∨
      (∃ x, s = .farr x) ∨ (∃ x y, s = .fw x y) ∨ (∃ x y, s = .fld x y) ∨
      (∃ x y, s = .fwl x y) ∨ (∃ x y z, s = .fst x y z)) :
    Projects (p := p) (L := L) (g := g) ⟨s, v, k⟩ := by
  rcases hs with rfl | ⟨_, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · project_step
  · project_step
  · fin_cases x <;> project_step
  · fin_cases x <;> project_step
  · project_step
  · project_step
  · project_step
  · project_step
  · project_step

private theorem proj_tail {p L g} {s : Site} (v : Correction.V) (k : Fin 4)
    (hs : (∃ x, s = .fence x) ∨ (∃ x y, s = .fdone x y) ∨ (∃ x, s = .lse x) ∨
      (∃ x, s = .wend x) ∨ (∃ x, s = .barEnd x) ∨ (∃ x, s = .exit x)) :
    Projects (p := p) (L := L) (g := g) ⟨s, v, k⟩ := by
  rcases hs with ⟨_, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · project_step
  · fin_cases x <;> fin_cases y <;> project_step
  · fin_cases x <;> project_step
  · project_step
  · project_step
  · project_step

theorem projects {p L g} (d : Correction.D) : Projects (p := p) (L := L) (g := g) d := by
  obtain ⟨s, v, k⟩ := d
  cases s with
  | nb x0 =>
    fin_cases x0
    · project_step
    · intro e a h
      cases h
      change some (some (erase (enterRounds p L g _))) = some (some (erase (enterRounds p L g _)))
      unfold enterRounds Correction.D.ite
      split <;> rename_i h
      all_goals split
      all_goals first | rfl | exact (False.elim (by contradiction))
  | setmax | bar1 | arr _ | word _ | down _ | up _ _ | total _ | vote _ | pre _ | tiles _
  | q0 | q1 | uk | free => exact proj_sched v k (by simp)
  | rbar _ | rscale _ | rvote _ | rld _ _ | rldw _ _ | rst _ _ | rwait _ | rarr _ _ =>
    exact proj_rescale v k (by simp)
  | farr0 | fbar _ | fsum _ | fmax _ | farr _ | fw _ _ | fld _ _ | fwl _ _ | fst _ _ _ =>
    exact proj_final v k (by simp)
  | fence _ | fdone _ _ | lse _ | wend _ | barEnd _ | exit _ =>
    exact proj_tail v k (by simp)

end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Control
