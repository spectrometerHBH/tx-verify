-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Tab
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5TagCheck

/-! ## Ref.SoftmaxStrictV5Facts -/

section

public section

/-! # Reading the softmax's register table (pure V5)

* `okIns_of`: every instruction of the domain checks (`ok_from`).
* `TabOk pc t`: the registers of `t` have the tags of position `pc`; `envAt` of such a state is
  typed (`envTyped_envAt`), and the lookup of a listed register in `envAt` is its tag
  (`lookup_envAt`).
* `tag_back`, `even_back`: a tag (an even word) at `pc'` whose interval does not start there
  holds at every earlier position `pc` from which `pc'` is reached across the inside of a software
  `exp2` block at most (`tableOk`: intervals start at listed positions, none inside a block, and a
  register's intervals are disjoint). `mem_regList`: a tagged register is in `regList`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5.Cert

noncomputable section

/-! ## The instructions check -/

private theorem okFrom_at : ∀ {pc : Nat} {l : List Instr}, okFrom pc l = true →
    ∀ (k : Nat) (ins : Instr), l[k]? = some ins → inDom (pc + k) = true → pc + k ≤ 2565 →
      okIns (pc + k) ins = true
  | _, [], _, _, _, h, _, _ => by simp at h
  | pc, i :: l, h, k, ins, hk, hd, hle => by
    simp only [okFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true, Nat.blt_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rw [Nat.add_zero] at hd ⊢
      rcases h1 with h1 | h1
      · rw [h1] at hd; cases hd
      · exact h1
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      rcases h2 with h2 | h2
      · omega
      · have := okFrom_at h2 k ins hk (by rw [show pc + 1 + k = pc + (k + 1) by omega]; exact hd)
          (by omega)
        rwa [show pc + 1 + k = pc + (k + 1) by omega] at this

theorem dom_range {pc : Nat} (hd : inDom pc = true) : 574 ≤ pc ∧ pc ≤ 2565 := by
  simp only [inDom, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hd
  omega

/-- **Every instruction of the domain checks.** -/
theorem okIns_of {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hd : inDom pc = true) : okIns pc ins = true := by
  obtain ⟨h1, h2⟩ := dom_range hd
  have he : 574 + (pc - 574) = pc := by omega
  have hk : (kernel.code.drop 574)[pc - 574]? = some ins := by
    rw [List.getElem?_drop, he]; exact hc
  have := okFrom_at ok_from (pc - 574) ins hk (by rw [he]; exact hd) (by omega)
  rwa [he] at this

/-! ## Typed states -/

/-- **The registers of `t` have the tags of position `pc`.** -/
@[expose] def TabOk (pc : Nat) (t : TState) : Prop :=
  ∀ r tg, tagAt r pc = some tg → ∃ v, t.regs r = some v ∧ tg.sat v

theorem lookup_envAt_some {pc r : Nat} {rs : List Nat} {tg : VTag}
    (h : (envAt pc rs).lookup r = some tg) : tagAt r pc = some tg := by
  induction rs with
  | nil => simp [envAt] at h
  | cons x rs ih =>
    simp only [envAt, List.filterMap_cons] at h ih
    cases hx : tagAt x pc with
    | none => rw [hx] at h; exact ih h
    | some tx =>
      rw [hx] at h
      simp only [Option.map_some, List.lookup_cons] at h
      by_cases hr : r = x
      · subst hr; simp only [beq_self_eq_true] at h; rw [hx]; exact h
      · simp only [beq_eq_false_iff_ne.mpr hr] at h; exact ih h

theorem lookup_envAt {pc r : Nat} {rs : List Nat} {tg : VTag} (hm : r ∈ rs)
    (h : tagAt r pc = some tg) : (envAt pc rs).lookup r = some tg := by
  induction rs with
  | nil => cases hm
  | cons x rs ih =>
    simp only [envAt, List.filterMap_cons] at ih ⊢
    by_cases hr : r = x
    · subst hr; rw [h]; simp
    · have hm' : r ∈ rs := by simpa [hr] using hm
      cases hx : tagAt x pc with
      | none => exact ih hm'
      | some tx =>
        simp only [Option.map_some, List.lookup_cons, beq_eq_false_iff_ne.mpr hr]
        exact ih hm'

theorem envTyped_envAt {pc : Nat} {rs : List Nat} {t : TState} (h : TabOk pc t) :
    EnvTyped (envAt pc rs) t := fun r tg hl => h r tg (lookup_envAt_some hl)

/-! ## The table's structure -/

/-- The intervals of a register are increasing and disjoint. -/
private def Chain (l : List Ivl) : Prop :=
  (∀ e ∈ l, e.2.1 < e.2.2) ∧ (l.zip l.tail).all (fun p => Nat.ble p.1.2.2 p.2.2.1) = true

private theorem chain_tail {a : Ivl} {l : List Ivl} (h : Chain (a :: l)) : Chain l := by
  refine ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), ?_⟩
  have h2 := h.2
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h2
    exact h2.2

private theorem chain_after {a : Ivl} {l : List Ivl} (h : Chain (a :: l)) :
    ∀ e ∈ l, a.2.2 ≤ e.2.1 := by
  induction l generalizing a with
  | nil => intro e he; cases he
  | cons b l ih =>
    intro e he
    have h2 := h.2
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      Nat.ble_eq] at h2
    rcases List.mem_cons.mp he with rfl | he
    · exact h2.1
    · have hb : Chain (b :: l) := chain_tail h
      have := ih (a := b) hb e he
      have hb' := h.1 b (by simp)
      omega

private theorem find_cover {l : List Ivl} (hc : Chain l) {e : Ivl} (he : e ∈ l) {pc : Nat}
    (hcov : inIvl pc e.2.1 e.2.2 = true) :
    l.find? (fun e => inIvl pc e.2.1 e.2.2) = some e := by
  induction l with
  | nil => cases he
  | cons a l ih =>
    by_cases ha : inIvl pc a.2.1 a.2.2 = true
    · simp only [List.find?_cons, ha]
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · have := chain_after hc e he
        simp only [inIvl, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ha hcov
        omega
    · simp only [List.find?_cons, ha]
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd hcov ha
      · exact ih (chain_tail hc) he

private theorem lookup_mem {α : Type} {l : List (Nat × α)} {r : Nat} {x : α}
    (h : l.lookup r = some x) : (r, x) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    by_cases hr : r = p.1
    · subst hr
      rw [List.lookup_cons, beq_self_eq_true] at h
      cases h; exact List.mem_cons_self
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hr] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem entry_mem {r : Nat} {x : List Ivl × List (Nat × Nat)}
    (h : (regBuckets.getD (r / 64) []).lookup r = some x) :
    ∃ b ∈ regBuckets, (r, x.1, x.2) ∈ b := by
  have hb : regBuckets.getD (r / 64) [] ∈ regBuckets ∨ regBuckets.getD (r / 64) [] = [] := by
    rw [List.getD_eq_getElem?_getD]
    cases hg : regBuckets[r / 64]? with
    | none => right; rfl
    | some b => left; exact List.mem_of_getElem? hg
  have hm : (r, x) ∈ regBuckets.getD (r / 64) [] := lookup_mem h
  rcases hb with hb | hb
  · exact ⟨_, hb, hm⟩
  · rw [hb] at hm; cases hm

private theorem entry_ok {r : Nat} :
    (∀ e ∈ (regEntry r).1, (startsAt e.2.1).contains r = true ∧ emuIn e.2.1 = false) ∧
    (∀ e ∈ (regEntry r).2, (startsAt e.1).contains r = true ∧ emuIn e.1 = false) ∧
    Chain (regEntry r).1 := by
  unfold regEntry
  cases hl : (regBuckets.getD (r / 64) []).lookup r with
  | none =>
    refine ⟨fun _ h => ?_, fun _ h => ?_, fun _ h => ?_, rfl⟩ <;> simp at h
  | some x =>
    obtain ⟨b, hb, hx⟩ := entry_mem hl
    have h := table_ok
    simp only [tableOk, List.all_eq_true] at h
    have h' := h b hb _ hx
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Nat.blt_eq] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    refine ⟨fun e he => ⟨(h1 e he).1.1, (h1 e he).1.2⟩,
      fun e he => ⟨(h2 e he).1.1, (h2 e he).1.2⟩, fun e he => (h1 e he).2, ?_⟩
    simpa using h3

/-- **A tag whose interval does not start at `pc'` holds at an earlier position** `pc` from
which `pc'` is reached across the inside of a software `exp2` block at most. -/
theorem tag_back {r pc pc' : Nat} {tg : VTag} (h : tagAt r pc' = some tg)
    (hs : (startsAt pc').contains r = false) (hlt : pc < pc')
    (hin : ∀ q, pc < q → q < pc' → emuIn q = true) : tagAt r pc = some tg := by
  obtain ⟨hst, -, hch⟩ := entry_ok (r := r)
  unfold tagAt at h ⊢
  obtain ⟨e, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have he := List.mem_of_find?_eq_some hf
  have hcov := List.find?_some hf
  obtain ⟨hsr, hem⟩ := hst e he
  refine Option.map_eq_some_iff.mpr ⟨e, ?_, rfl⟩
  have hne : e.2.1 ≠ pc' := fun h => by rw [h, hs] at hsr; cases hsr
  have hcov' : inIvl pc e.2.1 e.2.2 = true := by
    simp only [inIvl, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcov ⊢
    refine ⟨?_, by omega⟩
    by_contra hc
    have := hin e.2.1 (by omega) (by omega)
    rw [hem] at this; cases this
  exact find_cover hch he hcov'

/-- **An even word whose interval does not start at `pc'` is even at an earlier position.** -/
theorem even_back {r pc pc' : Nat} (h : evenAt r pc' = true)
    (hs : (startsAt pc').contains r = false) (hlt : pc < pc')
    (hin : ∀ q, pc < q → q < pc' → emuIn q = true) : evenAt r pc = true := by
  obtain ⟨-, hst, -⟩ := entry_ok (r := r)
  unfold evenAt at h ⊢
  obtain ⟨e, he, hcov⟩ := List.any_eq_true.mp h
  obtain ⟨hsr, hem⟩ := hst e he
  have hne : e.1 ≠ pc' := fun h => by rw [h, hs] at hsr; cases hsr
  refine List.any_eq_true.mpr ⟨e, he, ?_⟩
  simp only [inIvl, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hcov ⊢
  refine ⟨?_, by omega⟩
  by_contra hc
  have := hin e.1 (by omega) (by omega)
  rw [hem] at this; cases this

/-- A register with a tag or an even word is in `regList`. -/
theorem mem_regList {r pc : Nat} (h : tagAt r pc ≠ none ∨ evenAt r pc = true) :
    r ∈ regList := by
  unfold tagAt evenAt regEntry at h
  cases hl : (regBuckets.getD (r / 64) []).lookup r with
  | none => rw [hl] at h; simp at h
  | some x =>
    obtain ⟨b, hb, hx⟩ := entry_mem hl
    exact List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨_, hx, rfl⟩⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end
