-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.V5.Step.Combinators
import Tactics.KernelRfl
public import Lemmas.V5.Core.Tmpl
public import Lemmas.Hw.Isa.Tmpl
public import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Facts
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Lane
import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5ShapeCheck

/-! ## Ref.SoftmaxStrictV5ShFacts -/

section

public section

/-! # The shape table's facts (pure V5)

`shIns_of`: every instruction of the domain passes the shape check (`sh_from`). `sh_back`: a
shape whose interval does not start at a position holds at an earlier one (`sh_table_ok`).
`sh_next` and `sh_keep`: the shapes after a step whose writes have the shapes of the next
position and whose other registers are kept, and after a branch. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5.Cert

noncomputable section

/-! ## The instructions check -/

private theorem shFrom_at : ∀ {pc : Nat} {l : List Instr}, shFrom pc l = true →
    ∀ (k : Nat) (ins : Instr), l[k]? = some ins → inDom (pc + k) = true → pc + k ≤ 2565 →
      shIns (pc + k) ins = true
  | _, [], _, _, _, h, _, _ => by simp at h
  | pc, i :: l, h, k, ins, hk, hd, hle => by
    simp only [shFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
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
      · have := shFrom_at h2 k ins hk (by rw [show pc + 1 + k = pc + (k + 1) by omega]; exact hd)
          (by omega)
        rwa [show pc + 1 + k = pc + (k + 1) by omega] at this

/-- **Every instruction of the domain passes the shape check.** -/
theorem shIns_of {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hd : inDom pc = true) : shIns pc ins = true := by
  obtain ⟨h1, h2⟩ := dom_range hd
  have he : 574 + (pc - 574) = pc := by omega
  have hk : (kernel.code.drop 574)[pc - 574]? = some ins := by
    rw [List.getElem?_drop, he]; exact hc
  have := shFrom_at sh_from (pc - 574) ins hk (by rw [he]; exact hd) (by omega)
  rwa [he] at this

/-! ## The shape table's structure -/

/-- A shape interval. -/
abbrev SIvl := Bool × Nat × Nat

private def Chain (l : List SIvl) : Prop :=
  (∀ e ∈ l, e.2.1 < e.2.2) ∧ (l.zip l.tail).all (fun p => Nat.ble p.1.2.2 p.2.2.1) = true

private theorem chain_tail {a : SIvl} {l : List SIvl} (h : Chain (a :: l)) : Chain l := by
  refine ⟨fun e he => h.1 e (List.mem_cons_of_mem _ he), ?_⟩
  have h2 := h.2
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h2
    exact h2.2

private theorem chain_after {a : SIvl} {l : List SIvl} (h : Chain (a :: l)) :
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

private theorem find_cover {l : List SIvl} (hc : Chain l) {e : SIvl} (he : e ∈ l) {pc : Nat}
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

private theorem entry_mem {r : Nat} {x : List SIvl}
    (h : (shBuckets.getD (r / 64) []).lookup r = some x) :
    ∃ b ∈ shBuckets, (r, x) ∈ b := by
  have hb : shBuckets.getD (r / 64) [] ∈ shBuckets ∨ shBuckets.getD (r / 64) [] = [] := by
    rw [List.getD_eq_getElem?_getD]
    cases hg : shBuckets[r / 64]? with
    | none => right; rfl
    | some b => left; exact List.mem_of_getElem? hg
  have hm : (r, x) ∈ shBuckets.getD (r / 64) [] := lookup_mem h
  rcases hb with hb | hb
  · exact ⟨_, hb, hm⟩
  · rw [hb] at hm; cases hm

private theorem entry_ok {r : Nat} :
    (∀ e ∈ shEntry r, (startsAt e.2.1).contains r = true ∧ emuIn e.2.1 = false) ∧
    Chain (shEntry r) := by
  unfold shEntry
  cases hl : (shBuckets.getD (r / 64) []).lookup r with
  | none =>
    refine ⟨fun _ h => ?_, fun _ h => ?_, rfl⟩ <;> simp at h
  | some x =>
    obtain ⟨b, hb, hx⟩ := entry_mem hl
    have h := sh_table_ok
    simp only [shTableOk, List.all_eq_true] at h
    have h' := h b hb _ hx
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Nat.blt_eq] at h'
    obtain ⟨h1, h3⟩ := h'
    refine ⟨fun e he => ⟨(h1 e he).1.1, (h1 e he).1.2⟩, fun e he => (h1 e he).2, ?_⟩
    simpa using h3

/-- **A shape whose interval does not start at `pc'` holds at an earlier position** `pc` from
which `pc'` is reached across the inside of a software `exp2` block at most. -/
theorem sh_back {r pc pc' : Nat} {k : Bool} (h : shAt r pc' = some k)
    (hs : (startsAt pc').contains r = false) (hlt : pc < pc')
    (hin : ∀ q, pc < q → q < pc' → emuIn q = true) : shAt r pc = some k := by
  obtain ⟨hst, hch⟩ := entry_ok (r := r)
  unfold shAt at h ⊢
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

/-- A register with a shape is in `shRegList`. -/
theorem mem_shRegList {r pc : Nat} (h : shAt r pc ≠ none) : r ∈ shRegList := by
  unfold shAt shEntry at h
  cases hl : (shBuckets.getD (r / 64) []).lookup r with
  | none => rw [hl] at h; simp at h
  | some x =>
    obtain ⟨b, hb, hx⟩ := entry_mem hl
    exact List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨_, hx, rfl⟩⟩

/-- The shape check of an ordinary local instruction (`shIns` off branches). -/
@[expose] def shPlain (pc : Nat) (op : Op) : Bool :=
  (startsAt (pc + spanAt pc op)).all (fun r =>
      (wsAt pc (envAt pc (srcRegs op)) op).contains r || shKeep r pc (pc + spanAt pc op)) &&
    (wsAt pc (envAt pc (srcRegs op)) op).all (fun w => match shAt w (pc + spanAt pc op) with
      | none => true
      | some k => (shOut pc op).contains (w, k) || (!k && tagD32 (tagAt w (pc + spanAt pc op))))

theorem shPlain_of {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hd : inDom pc = true) (hl : ins.op.isLocal = true) (hb : ∀ tgt u, ins.op ≠ .bra tgt u)
    (hx : ∀ i ts u, ins.op ≠ .brx i ts u) : shPlain pc ins.op = true := by
  have h := shIns_of hc hd
  unfold shIns at h
  simp only [hl, ↓reduceIte] at h
  exact h

/-- A tag of `tagD32` holds of `D32` values only. -/
theorem tagD32_sat {tg : VTag} {v : Value} (h : tagD32 (some tg) = true) (hs : tg.sat v) :
    Ref.Epilogue.D32 v := by
  unfold tagD32 at h
  split at h
  · rename_i heq
    cases heq
    obtain ⟨x, rfl⟩ := hs
    exact Ref.Epilogue.d32_float x
  · rename_i heq
    cases heq
    obtain ⟨x, rfl⟩ := hs
    exact Ref.Epilogue.d32_bits x
  · cases h

/-! ## The shapes across steps -/

/-- **The shapes after a step** whose writes have the shapes of the next position and whose
other registers are kept. -/
theorem sh_next {pc pc' : Nat} {t u : TState} {ws : List Nat}
    (hlt : pc < pc') (hin : ∀ q, pc < q → q < pc' → emuIn q = true) (hs : ShOk pc t)
    (hw : ∀ w ∈ ws, ∀ k, shAt w pc' = some k → ∃ v, u.regs w = some v ∧ ShV k v)
    (hfr : ∀ r, r ∉ ws → u.regs r = t.regs r)
    (hst : (startsAt pc').all (fun r => ws.contains r || shKeep r pc pc') = true) :
    ShOk pc' u := by
  intro r k h
  by_cases hr : r ∈ ws
  · exact hw r hr k h
  rw [hfr r hr]
  cases hsr : (startsAt pc').contains r with
  | true =>
    have hk := List.all_eq_true.mp hst r (List.contains_iff_mem.mp hsr)
    have hc : ws.contains r = false := by simpa using hr
    simp only [hc, Bool.false_or, shKeep, h, beq_iff_eq] at hk
    exact hs r k hk
  | false => exact hs r k (sh_back h hsr hlt hin)

/-- **The shapes at a branch target.** -/
theorem sh_keep {pc pc' : Nat} {t u : TState} (hs : ShOk pc t) (hr : u.regs = t.regs)
    (hk : shRegList.all (shKeep · pc pc') = true) : ShOk pc' u := by
  intro r k h
  have hkr := List.all_eq_true.mp hk r (mem_shRegList (pc := pc') (by rw [h]; simp))
  simp only [shKeep, h, beq_iff_eq] at hkr
  rw [hr]
  exact hs r k hkr

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end
