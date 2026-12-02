-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.PrologueV5
import Mathlib.Tactic.FinCases
public import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5Pre
import Kernels.InklingRelDecode.Proof.Ref.PrologueValsV5Query

public section

/-! # The prologue as a native V5 value machine: the step obligation and the hand-offs

`Ref.PrologueVals.machine Q L g w` (`Ref/PrologueVals.lean`), the Flow-free replacement of the
legacy `Prologue.Data.code`, lies over the native control machine `Ref.Prologue.machine`
(`over`, `erases`, `Ref/PrologueValsV5Base.lean`). Every state has its data step (`dataStep_all`):

* the carry sites keep their data facts (`dataStep_carry`);
* the block-table loads compute the rows of the pages (`dataStep_lb`), the first two elections of
  a block the columns of its half tiles (`dataStep_pel`, `Ref/PrologueValsV5Pre.lean`);
* the gate, the last election and copy of a block, the query loads and the last element of a
  query store compute the query halves and words (`Ref/PrologueValsV5Steps.lean`).

So every state meets the site-machine step obligation (`stepAt_all`). The first state is the
startup's `.dp` exit with the scale constant in register 525 (`atD_init`, `inv_init`); the scale
constant is held at every state, the exit among them (`scale_at`), for the softmax's entry. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.V5 PTX.V5.Core
open Proof.Prologue Proof.Prologue.Data Ref.Prologue

noncomputable section

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-- **Every value state has its data step.** -/
theorem dataStep_all (hp : Pre Q L m) (d : Data.D) :
    DataStepS Q L g w d := by
  cases hcs : carrySite d.c.site
  · obtain ⟨c, v⟩ := d
    obtain ⟨s, a1, a2, a3, a4, a5⟩ := c
    simp only at hcs
    cases s with
    | lb k h => exact dataStep_lb k h _ rfl
    | pel k j =>
      by_cases hj : j.val < 2
      · exact dataStep_pel k j hj _ rfl
      · obtain rfl : j = 3 := by
          revert hcs hj; fin_cases j <;> simp [carrySite, compute, qside]
        exact dataStep_pel3 hp k _ rfl
    | bar2 => exact dataStep_bar2 hp _ rfl
    | ptc k j =>
      obtain rfl : j = 3 := by revert hcs; fin_cases j <;> simp [carrySite, compute, qside]
      exact dataStep_ptc3 hp k _ rfl
    | ldq j => exact dataStep_ldq hp j _ rfl
    | stq i j =>
      obtain rfl : j = 3 := by revert hcs; fin_cases j <;> simp [carrySite, compute, qside]
      exact dataStep_stq3 hp i _ rfl
    | exit =>
      intro t e u d' t' ins _ _ _ _ hn
      cases hn
    | _ => simp [carrySite, compute, qside] at hcs
  · exact dataStep_carry d hcs

/-- **Every value state meets the site-machine step obligation.** -/
theorem stepAt_all (hp : Pre Q L m) (d : Data.D) : (machine Q L g w).StepAt d :=
  (over Q L g w).stepAt (fun c => Ref.Prologue.stepAt_all hp c)
    (DataStepS.toOver hp (dataStep_all hp d))

/-- The scale fact is a data fact of every site. -/
theorem scale_mem (s : Site) : Tag.scale ∈ tags s := List.mem_append_left _ (List.mem_cons_self ..)

/-- **The scale constant** is in register 525 at every concrete state, the exit among them. -/
theorem scale_at {d : Data.D} {t : TState} (h : (machine Q L g w).AtD d t) :
    t.regs 525 = some (scaleVal L) :=
  h.2 .scale (scale_mem d.c.site)

/-- The scale fact of a concrete state (the legacy `Prologue.Data.scaleFact`). -/
theorem scaleFact_at {d : Data.D} {t : TState} (h : (machine Q L g w).AtD d t) :
    t.regs (scaleFact L).1 = some (scaleFact L).2 :=
  scale_at h

/-- **Entry hand-off**: a thread at pc 27 with no pending access or fault, whose registers meet
the entry contract and the frame and hold the scale constant in register 525, is at the value
machine's first state. -/
theorem atD_init (hp : Pre Q L m) {R0 : Nat → Option Value} {t : TState} (hpc : t.pc = 27)
    (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none) (hR : Entry Q L g w R0)
    (hF : Frame R0 t) (hs : t.regs 525 = some (scaleVal L)) :
    (machine Q L g w).AtD (machine Q L g w).init t := by
  refine ⟨Ref.Prologue.atD_init hpc hsub hacc hf hR hF, ?_⟩
  obtain ⟨-, -, -, -, -, h531, h530, h529, -⟩ := entry_regs (regs := t.regs) hR hF
  obtain ⟨-, -, -, hpr, hhr, hhc⟩ := hp.scalarsRange
  have hu : ∀ n, n < 2 ^ 31 → b32 n = u32 n := fun n hn => by
    simp only [u32, Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]
  intro τ hτ
  simp only [tags, oldTags, pos, early, qTags, List.append_nil, ↓reduceIte,
    List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl | rfl | rfl
  · exact hs
  · change t.regs 529 = some (u32 Q.pageRows)
    rw [← hu _ hpr]
    exact h529
  · change t.regs 530 = some (u32 Q.headRows)
    rw [← hu _ hhr]
    exact h530
  · change t.regs 531 = some (u32 Q.headCols)
    rw [← hu _ hhc]
    exact h531

/-- The first state satisfies the invariant. -/
theorem inv_init : (machine Q L g w).inv (machine Q L g w).init :=
  Ref.Prologue.inv_init (Q := Q) (w := w)

/-- **Exit**: at `.exit` (pc 574) the value machine hands the thread over. -/
theorem next_exit {d : Data.D} {ev : Event} (hd : d.c.site = .exit) :
    (machine Q L g w).next d ev = some none := by
  change (Ref.Prologue.next Q L g d.c ev).map _ = _
  rw [show Ref.Prologue.next Q L g d.c ev = some none from
    Ref.Prologue.next_exit (Q := Q) (L := L) (g := g) (w := w) hd]
  rfl

/-- **Soundness** of the value machine from a start. -/
theorem sound (hp : Pre Q L m)
    (hstart : ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      (machine Q L g w).Good (some (machine Q L g w).init) t) :
    (machine Q L g w).Sound :=
  ⟨hstart, stepAt_all hp⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals

end
