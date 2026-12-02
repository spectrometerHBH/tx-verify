-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Kernels.InklingRelDecode.Proof.Softmax.Data.Facts

/-! ## Softmax.Data.Rescale -/

section

public section

/-! # The facts of the rescale window

From the load of the accumulator (pc 2260) to the store of the rescaled words (pc 2328) the data
facts of a state are the generated run's (`Gen/SoftmaxRescale.lean`), as functions of the round's
words and the loaded words (`rsV`). The round's facts are among them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

noncomputable section
variable {L : Launch}

theorem alphaVal_m (c m mx : Value) : Lib.alphaVal c m mx 1914 = m := by
  simp [Lib.alphaVal, Lib.alphaIn, Function.update]

theorem alphaVal_mx (c m mx : Value) : Lib.alphaVal c m mx 1522 = mx := by
  simp [Lib.alphaVal, Lib.alphaIn, Function.update]

theorem alphaVal_c (c m mx : Value) : Lib.alphaVal c m mx 498 = c := by
  simp [Lib.alphaVal, Lib.alphaIn, Function.update]

/-- The destination registers of the accumulator load (pc 2260). -/
@[expose] def ovRegs : List Nat := (List.range 64).map (1547 + ·)

theorem zip_mem (v : Vals) {vals : List Value} (hl : vals.length = 64) {r : Nat} (h1 : 1547 ≤ r)
    (h2 : r < 1611) : (r, rsV L {v with ov := vals} r) ∈ ovRegs.zip vals := by
  have hr : r - 1547 < 64 := by omega
  rw [List.mem_iff_getElem?]
  refine ⟨r - 1547, ?_⟩
  simp [ovRegs, rsV, h1, h2, hl, hr]

/-- **The facts after the load**: the round's facts and the loaded words. -/
theorem rs0_of_load (v : Vals) {vals : List Value} (hl : vals.length = 64) :
    ∀ x ∈ Ref.SoftmaxVals.rsFacts0 (rsV L {v with ov := vals}),
      x ∈ ([(498, scaleW L), (1914, v.m)] ++ alphaFacts L v) ++ ovRegs.zip vals := by
  intro x hx
  simp only [Ref.SoftmaxVals.rsFacts0, List.mem_map, List.mem_append, List.mem_cons,
    List.mem_range, List.not_mem_nil, or_false] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  rcases hr with ((rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl
  all_goals first
    | exact List.mem_append_right _ (zip_mem v hl (by omega) (by omega))
    | (apply List.mem_append_left
       simp [rsV, alphaFacts, alphaVal_c, alphaVal_m, alphaVal_mx])

/-- The round's facts are among those of the start of the rescale run. -/
theorem round_sub_rs0 (v : Vals) :
    ∀ x ∈ [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v,
      x ∈ Ref.SoftmaxVals.rsFacts0 (rsV L v) := by
  rintro ⟨r, w⟩ hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, alphaFacts,
    Prod.mk.injEq] at hx
  rcases hx with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Ref.SoftmaxVals.rsFacts0, rsV, alphaVal_c, alphaVal_m, alphaVal_mx]

/-- The round's facts are among those of the end of the rescale run. -/
theorem round_sub_rs2 (v : Vals) :
    ∀ x ∈ [(498, scaleW L), (1914, v.m)] ++ alphaFacts L v,
      x ∈ Ref.SoftmaxVals.rsFacts2 (rsV L v) := by
  rintro ⟨r, w⟩ hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, alphaFacts,
    Prod.mk.injEq] at hx
  rcases hx with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Ref.SoftmaxVals.rsFacts2, rsV, alphaVal_c, alphaVal_m, alphaVal_mx]

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.Round -/

section

public section

/-! # The words of the rounds, from the shuffles of pc 1838

The running maximum and the round's new maximum of the value machine as functions of the words the
thread's shuffles of pc 1838 sent and received (`roundWords`): the running maximum after the
rounds before is the fold of `mNext` over them. `RoundInv` is what the value state keeps of the
words, and `round_step` that it survives every step of the machine. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Core (b32)
open PTX PTX.Proof Control

noncomputable section

/-- What a value state keeps of the words of the rounds before. -/
@[expose] def RoundInv (L : Launch) (ps : List (Value × Value)) (y : D) : Prop :=
  (early y.c.site = true → ps = []) ∧
  (inRound y.c.site = false → y.v.m = mAfter (scaleW L) ps) ∧
  (inRound y.c.site = true → ∃ ps0 p, ps = ps0 ++ [p] ∧ y.v.m = mAfter (scaleW L) ps0 ∧
    y.v.mx = Lib.mxWord y.v.m p.1 p.2)

theorem round_init (L : Launch) : RoundInv L [] ({} : D) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun h => ?_⟩
  cases h

private theorem site_1838 (s : Site) (h : s.pc = 1838) : s = .shfl5 := by
  revert h
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem round_early (s : Site) (h : early s = true) : inRound s = false := by
  cases s <;> simp_all [early, inRound]

/-- **The words survive a step.** -/
theorem round_step {e : Entry} {L : Launch} {g : Nat} {ps : List (Value × Value)} {old y : D}
    {ev : Event} (inv : RoundInv L ps old) (hn : succ e L g old ev = some (some y))
    (pc : ev.pc = old.c.site.pc) (kind : old.c.site = .shfl5 → ∃ m a b c r ok,
      ev.kind = .shfl m a b c r ok) : RoundInv L (ps ++ wordOf ev) y := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  obtain ⟨s5, out, inn, back⟩ := next_shape hnc
  obtain ⟨e1, e2, e3⟩ := inv
  by_cases h5 : old.c.site = .shfl5
  · obtain ⟨m, a, b, c, r, ok, hk⟩ := kind h5
    have hpc : ev.pc = 1838 := by rw [pc, h5]; rfl
    obtain ⟨p, k⟩ := ev
    change p = 1838 at hpc
    subst hpc
    change k = _ at hk
    subst hk
    have s6 := s5 h5
    have e2' := e2 (by rw [h5]; rfl)
    refine ⟨fun h => ?_, fun h => ?_, fun _ => ⟨ps, (a, r), rfl, ?_, ?_⟩⟩
    · rw [s6] at h; cases h
    · rw [s6] at h; cases h
    · simpa [record, h5] using e2'
    · simp [record, h5, e2']
  · have w : wordOf ev = [] := by
      obtain ⟨p, k⟩ := ev
      change p = old.c.site.pc at pc
      have : p ≠ 1838 := fun h => h5 (site_1838 _ (pc ▸ h))
      cases k <;> simp [wordOf, this]
    rw [w, List.append_nil]
    by_cases hr : inRound old.c.site = true
    · obtain ⟨ps0, p, hps, hm, hmx⟩ := e3 hr
      rcases inn hr with hr' | ⟨hb, hs⟩
      · have keep : (record L old ev c'.site).m = old.v.m ∧
            (record L old ev c'.site).mx = old.v.mx := by
          have nb : c'.site ≠ .bar20 := fun h => by rw [h] at hr'; cases hr'
          cases hs : old.c.site <;> simp_all [record, inRound]
          split <;> simp_all
        refine ⟨fun h => ?_, fun h => ?_, fun _ => ⟨ps0, p, hps, ?_, ?_⟩⟩
        · rw [e1 (back h)] at hps; simp at hps
        · rw [hr'] at h; cases h
        · exact keep.1.trans hm
        · exact keep.2.trans (hmx.trans (by rw [keep.1]))
      · have upd : (record L old ev c'.site).m = Lib.mNext (scaleW L) old.v.m old.v.mx := by
          rcases hs with hs | hs | hs <;> simp [record, hs, hb]
        refine ⟨fun h => ?_, fun _ => ?_, fun h => ?_⟩
        · rw [hb] at h; cases h
        · rw [upd, hps, mAfter_append]
          simp [hm, hmx]
        · rw [hb] at h; cases h
    · have hr0 : inRound old.c.site = false := by simpa using hr
      have n1 := out h5 hr0
      have back' : early c'.site = true → ps = [] := fun h => e1 (back h)
      refine ⟨back', fun h => ?_, fun h => by rw [n1] at h; cases h⟩
      by_cases hearly : early old.c.site = true
      · have ps0 := e1 hearly
        subst ps0
        have hm : old.v.m = b32 4286578688 := by simpa [mAfter] using e2 hr0
        simp only [mAfter, List.foldl_nil]
        cases hs : old.c.site <;> simp only [early, hs, Bool.false_eq_true] at hearly
        · simp [record, hs, hm]
        · simp only [record, hs]; split <;> simp_all [PTX.V5.Core.b32, V5.Core.b32]
        · simp only [record, hs]; split <;> (try split_ifs) <;>
            simp_all [PTX.V5.Core.b32, V5.Core.b32]
      · have keep : (record L old ev c'.site).m = old.v.m := by
          refine record_m ev _ (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_)
            (fun j h => ?_) <;> simp_all [early, inRound]
        simpa [keep] using e2 hr0

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsTab -/

section

public section

/-! # The bias words by position

On every path from the barrier of pc 575 or the last preload (pc 806) to a loop site (`wtab true`),
and from the barrier of pc 1012 or the arrival of pc 1013 to one (`wtab false`), the thread moves
the defaults into the registers of the loads (the loads may be skipped), packs the words and sets
the defaults of the loop's loads. `wKeys` lists, for each position, the registers whose facts
(`wV1`, and `wV2` once the defaults of the loop's words are set) hold there; `wSpec` the
positions of the moves. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- Record the result of one decoded bias-word operation. -/
@[expose] def WSp.upd (sp : WSp) (V : Nat → Value) (r : Nat) : Value :=
  if r = sp.dst then Ref.Vals.okVal (.bits 32 0) (sp.out V) else V r

/-- Compare the decoded move with the operation selected by the bias table. -/
@[expose] def WSp.codeB (sp : WSp) (pc : Nat) : Bool :=
  match kernel.code[pc]?, sp.op with
  | some ⟨none, .move actual⟩, .move expected => decide (actual = expected)
  | _, _ => false

theorem WSp.code_of {sp : WSp} {pc : Nat} (h : sp.codeB pc = true) :
    kernel.code[pc]? = some ⟨none, sp.op⟩ := by
  unfold WSp.codeB at h
  split at h <;> simp_all

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
