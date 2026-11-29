-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Protocol.RingRegion

@[expose] public section

/-! # Declarative memory-arena conflict ordering

A kernel's memory (shared or global) is partitioned into a finite family of disjoint regions
`reg : Idx → Loc → Prop` (e.g. input ring slots, output staging buffers, mbarrier arrays,
read-only inputs). When every region satisfies `ConflictsOrdered` (either read-only, single-writer,
or epoch-ordered via `ConflictsOrdered.of_ring`), the union of all regions is conflict-ordered. -/

namespace PTX.V5
open PTX PTX.AsyncCopy

variable {L : Launch} {X : Execution}

/-- A read-only region has no conflicting accesses. -/
theorem conflictsOrdered_readOnly {R : Loc → Prop}
    (hro : ∀ ref a w l, X.Intent ref a w → a.Covers l → R l → w = false) :
    ConflictsOrdered L X R := by
  intro e f a b l hcon ha hb hl
  obtain ⟨_, we, wf, he, hf, hw, -⟩ := hcon
  have hwe := hro e a we l he ha hl
  have hwf := hro f b wf l hf hb hl
  rcases hw with rfl | rfl <;> simp_all

/-- A write-once / unique-owner region where every byte is written by at most one access and
never read concurrently (e.g. disjoint output slices) has no conflicting accesses. -/
theorem conflictsOrdered_uniqueWrite {R : Loc → Prop}
    (hwo : ∀ ref a w l, X.Intent ref a w → a.Covers l → R l → w = true)
    (huniq : ∀ e f a b l, X.Intent e a true → a.Covers l → X.Intent f b true → b.Covers l →
      R l → e = f) :
    ConflictsOrdered L X R := by
  intro e f a b l hcon ha hb hl
  obtain ⟨hne, we, wf, he, hf, -, -⟩ := hcon
  have hwe := hwo e a we l he ha hl
  have hwf := hwo f b wf l hf hb hl
  subst hwe; subst hwf
  exact (hne (huniq e f a b l he ha hf hb hl)).elim

/-- Combining conflict ordering across an indexed family of regions. -/
theorem conflictsOrdered_iUnion {ι : Type} {R : ι → Loc → Prop}
    (hall : ∀ i, ConflictsOrdered L X (R i)) :
    ConflictsOrdered L X (fun l => ∃ i, R i l) := by
  intro e f a b l hcon ha hb ⟨i, hi⟩
  exact hall i e f a b l hcon ha hb hi

/-- Combining conflict ordering across a union of two regions. -/
theorem conflictsOrdered_union {R1 R2 : Loc → Prop}
    (h1 : ConflictsOrdered L X R1) (h2 : ConflictsOrdered L X R2) :
    ConflictsOrdered L X (fun l => R1 l ∨ R2 l) := by
  intro e f a b l hcon ha hb h
  rcases h with h | h
  · exact h1 e f a b l hcon ha hb h
  · exact h2 e f a b l hcon ha hb h

end PTX.V5
