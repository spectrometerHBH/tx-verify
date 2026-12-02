-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Softmax.Data.RoundNumbers

/-! ## Softmax.Data.ExpLib -/

section

public section

/-! # Words that read as numbers: the selection, the sums and the pack of the exponents

Closure lemmas for the rest of the exponent window and the probability pack: a register select of
two numbers, the sum of two numbers and of two pairs of numbers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (addI ex2E floatE fmaI mulE okVal)
open PTX.V5.Step (addEReal_coe erealValue_coe mulEReal_coe)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- **A number times a number plus a number is a number.** -/
theorem fma_fl_has {fz : Bool} {d a b c : Value} (ha : (Kd.s .fl).Has a) (hb : (Kd.s .fl).Has b)
    (hc : (Kd.s .fl).Has c) : (Kd.s .fl).Has (okVal d (floatE (fmaI .rn fz) [a, b, c])) := by
  obtain ⟨-, r, hr⟩ := ha
  obtain ⟨-, s, hs⟩ := hb
  obtain ⟨-, u, hu⟩ := hc
  have hw : (mulEReal (r : EReal) (s : EReal)).bind (addEReal · (u : EReal)) =
      some (((r * s + u : ℝ)) : EReal) := by
    rw [mulEReal_coe]; exact addEReal_coe ..
  rw [Lib.okVal_ok (Lib.fmaE_reads hr hs hu hw), erealValue_coe]
  exact has_float_fl _

/-- **The sum of two numbers is a number.** -/
theorem add_fl_has {fz : Bool} {d a b : Value} (ha : (Kd.s .fl).Has a) (hb : (Kd.s .fl).Has b) :
    (Kd.s .fl).Has (okVal d (floatE (addI fz) [a, b])) := by
  obtain ⟨-, r, hr⟩ := ha
  obtain ⟨-, s, hs⟩ := hb
  rw [Lib.okVal_ok (Lib.addE_reads hr hs (addEReal_coe r s)), erealValue_coe]
  exact has_float_fl _

/-- **The sum of two pairs of numbers is a pair of numbers** (`add.f32x2`). -/
theorem add2N_fl_has {d a b : Value} (ha : (Kd.pr .fl).Has a) (hb : (Kd.pr .fl).Has b) :
    (Kd.pr .fl).Has (Ref.Vals.okVal d (Gen.exponentPairAdd a b)) := by
  obtain ⟨-, ha0, ha1⟩ := ha
  obtain ⟨-, hb0, hb1⟩ := hb
  obtain ⟨-, x0, hx0⟩ := ha0
  obtain ⟨-, x1, hx1⟩ := ha1
  obtain ⟨-, y0, hy0⟩ := hb0
  obtain ⟨-, y1, hy1⟩ := hb1
  have e : Gen.exponentPairAdd a b = .ok (.pair (erealValue .f32 ((x0 + y0 : ℝ) : EReal))
      (erealValue .f32 ((x1 + y1 : ℝ) : EReal))) := by
    simp only [Gen.exponentPairAdd, V5.Step.idealPair, Proof.pairRead_of_reads hx0 hx1,
      Proof.pairRead_of_reads hy0 hy1, bindRead, addEReal_coe, V5.Step.idealOr, Option.getD_some]
  rw [Proof.okVal_ok e]
  exact pair_has (SK.has_erealValue (k := .fl) ⟨_, rfl⟩) (SK.has_erealValue (k := .fl)
    ⟨_, rfl⟩)


theorem exponentMul_eq (x y : Value) :
    Gen.exponentMul x y = mulE false x y := by
  have h : V5.Step.idealBin mulEReal x y = Ref.Vals.idealMul x y := rfl
  unfold Gen.exponentMul mulE V5.Step.idealOr
  rw [h]
  cases Ref.Vals.idealMul x y <;> rfl


end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpKinds -/

section

public section

/-! # The exponent window's first run gives numbers or `-inf`

From the running maximum (a number or `-inf`, a number where the rescale test holds), the round's
maximum used (a number), the negated scale (a number), the scale (positive) and the 64 masked
scores (numbers or `-inf`), the run of pcs 1847 to 1912 writes the 64 shifted scores, each a
number or `-inf`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- The registers of the 64 masked scores the window reads. -/
@[expose] def scoreRegs : List Nat := runE1.live.filter fun r => decide (1400 ≤ r ∧ r < 1523)

/-- **What the exponent window reads**: the running maximum `m` (1914), the maximum used by the
round (1523), the rescale test (168), the scale (498), the negated scale (499) and the scores. -/
structure ExpIn (V : Nat → Value) : Prop where
  m : (Kd.s .ni).Has (V 1914)
  mu : (Kd.s .fl).Has (V 1523)
  pm : Ref.Vals.predOf (V 168) = true → (Kd.s .fl).Has (V 1914)
  sc : (Kd.s .pw).Has (V 498)
  ng : (Kd.s .fl).Has (V 499)
  s : ∀ r ∈ scoreRegs, (Kd.s .ni).Has (V r)

/-- The registers the first window leaves for the exponent window: the word it sends, the 64
masked scores and the two predicates of its mask. -/
@[expose] def kXin : List Nat := 1520 :: (scoreRegs ++ [179, 180])

theorem selectFloat_has {x y p : Value}
    (hx : Ref.Vals.predOf p = true → (Kd.s .fl).Has x) (hy : (Kd.s .fl).Has y) :
    (Kd.s .fl).Has (Ref.Vals.okVal (.bits 32 0) (Gen.selectFloat x y p)) := by
  cases p
  case pred b =>
    cases b
    · have h4 : y.bytes = 4 := (SK.clean (k := .fl) hy).1
      simpa [Gen.selectFloat, h4, bind, Except.bind, pure, Except.pure, Ref.Vals.okVal] using hy
    · have h := hx rfl
      have h4 : x.bytes = 4 := (SK.clean (k := .fl) h).1
      simpa [Gen.selectFloat, h4, bind, Except.bind, pure, Except.pure, Ref.Vals.okVal] using h
  all_goals exact zero_has

private theorem fma_out {V : Nat → Value} {s : Nat} {c : Value}
    (h : ExpIn V) (hs : s ∈ scoreRegs) (hc : (Kd.s .fl).Has c) :
    (Kd.s .ni).Has (Ref.Vals.okVal (.bits 32 0)
      (Ref.Vals.floatE (Ref.Vals.fmaI .rn false) [V s, V 498, c])) := by
  exact fma_has (h.s s hs) h.sc hc

/-- The maximum used and the shifted scores. -/
theorem e1_has {V : Nat → Value} (h : ExpIn V) :
    ∀ p ∈ Gen.ex1_facts3 V, (Kd.s .ni).Has p.2 := by
  have h47 : (Kd.s .fl).Has (Gen.ex1_v1847 V) :=
    selectFloat_has h.pm h.mu
  have h48 : (Kd.s .fl).Has (Gen.ex1_v1848 V) := by
    rw [Gen.ex1_v1848, exponentMul_eq]
    exact mul_fl_has h47 h.ng
  intro p hp
  simp only [Gen.ex1_facts3, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals exact fma_out h (by decide) h48

/-! ### The second run -/

/-- The registers of the shifted scores (the first run's outputs). -/
@[expose] def xRegs : List Nat := runE1.outs

/-- The outputs of the sixteen software instances. -/
@[expose] def swOuts : List Nat := (List.range 16).map (1271 + ·)

/-- The kind of a word of the second run: a pair of numbers in the registers 1994 to 2017, else
a number. -/
@[expose] def ExpTy (r : Nat) (v : Value) : Prop :=
  if 1994 ≤ r ∧ r < 2018 then (Kd.pr .fl).Has v else (Kd.s .fl).Has v

theorem expTy_pr {r : Nat} {v : Value} (h : 1994 ≤ r ∧ r < 2018) (hv : (Kd.pr .fl).Has v) :
    ExpTy r v := by simp only [ExpTy, h, and_self, ite_true]; exact hv

theorem expTy_s {r : Nat} {v : Value} (h : ¬ (1994 ≤ r ∧ r < 2018)) (hv : (Kd.s .fl).Has v) :
    ExpTy r v := by simp only [ExpTy, h, ite_false]; exact hv

theorem exponent_real {x : Value} (h : (Kd.s .ni).Has x) :
    (Kd.s .fl).Has (Ref.Vals.okVal (.bits 32 0) (Ref.Vals.ex2E true x)) := by
  exact ex2_has h

theorem exponent_pair_sum {x y : Value} (hx : (Kd.pr .fl).Has x) (hy : (Kd.pr .fl).Has y) :
    (Kd.pr .fl).Has (Ref.Vals.okVal (.bits 32 0) (Gen.exponentPairAdd x y)) := by
  exact add2N_fl_has hx hy

theorem exponent_scalar_sum {x y : Value} (hx : (Kd.s .fl).Has x) (hy : (Kd.s .fl).Has y) :
    (Kd.s .fl).Has (Ref.Vals.okVal (.bits 32 0)
      (Ref.Vals.floatE (Ref.Vals.addI false) [x, y])) := by
  exact add_fl_has hx hy

/-- **The exponentials, their sums and the row sum are numbers**, when the shifted scores are
numbers or `-inf` and the outputs of the software instances are numbers. -/
theorem e2_has {W : Nat → Value} (hx : ∀ r ∈ xRegs, (Kd.s .ni).Has (W r))
    (hy : ∀ r ∈ swOuts, (Kd.s .fl).Has (W r)) : ∀ p ∈ Gen.ex2_facts5 W, ExpTy p.1 p.2 := by
  intro p hp
  simp only [Gen.ex2_facts5, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals dsimp only
  all_goals first
    | (refine expTy_pr (by decide) ?_
       repeat' first
        | exact hx _ (by decide)
        | apply exponent_real | apply join_fl_has)
    | (refine expTy_s (by decide) ?_
       repeat' first
        | exact hx _ (by decide)
        | apply exponent_real | apply join_fl_has | apply exponent_pair_sum
        | apply exponent_scalar_sum | apply split1_has | apply split2_has
        | refine selectFloat_has
            (fun _ => hy _ (by decide)) ?_)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpWindow -/

section

public section

/-! # The exponent window on a register file

From the registers the window reads (`kE0`, under values `V` that satisfy `ExpIn`) the three
stretches of pcs 1847 to 2233 (the shifted scores, the sixteen software instances, the
exponentials and sums) reach pc 2234 with the registers `kE3` under `vE3 V`: the exponentials
packed in pairs (registers 1994 to 2017), the sixteen selected singles (508 to 523) and the row
sum (1529) are numbers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (lookup_some valueEx)
open PTX PTX.Proof PTX.Assumption

noncomputable section
variable {L : Launch} {g : Nat}

/-- A run's value at a register it writes is typed when its facts are. -/
theorem V'_out (r : RunData) (ok : r.Ok) {P : Nat → Value → Prop} {W : Nat → Value}
    (h : ∀ p ∈ r.fs1 W, P p.1 p.2) {x : Nat} (hx : x ∈ r.outs) : P x (r.V' W x) := by
  unfold RunData.V' valueEx
  obtain ⟨v, hv⟩ := lookup_some (F := r.fs1 W) (r := x) (by rw [ok.h1 W]; exact hx)
  rw [hv]
  exact h _ (mem_of_lookupK hv)

theorem swY_fl {v : Value} (h : SK.ni.Has v) : (Kd.s .fl).Has (swY v) := by
  obtain ⟨x, hx, -⟩ := ni_read h
  simp only [swY, hx]
  exact has_float_fl _

/-- The registers the window starts from. -/
@[expose] def kE0 : List Nat := runE1.live ++ [179, 180]
@[expose] def vE1 (V : Nat → Value) : Nat → Value := runE1.V' V
@[expose] def kE1 : List Nat := runE1.K' kE0
@[expose] def vE2 (V : Nat → Value) : Nat → Value := swVs (vE1 V) 16
@[expose] def kE2 : List Nat := swKs kE1 16
@[expose] def vE3 (V : Nat → Value) : Nat → Value := runE2.V' (vE2 V)
@[expose] def kE3 : List Nat := runE2.K' kE2

theorem kE_ok : runE1.live.all (fun r => kE0.contains r) = true ∧
    (List.range 16).all (fun i => kE1.contains (swX (swPc i))) = true ∧
    runE2.live.all (fun r => kE2.contains r) = true ∧
    (List.range 16).all (fun i => runE1.outs.contains (swX (swPc i))) = true ∧
    xRegs.all (fun r => (List.range 16).all fun j => r != swR (swPc j)) = true ∧
    (List.range 16).all (fun i => swR (swPc i) == 1271 + i) = true := by
  decide +kernel

theorem vE1_has {V : Nat → Value} (h : ExpIn V) {x : Nat} (hx : x ∈ xRegs) :
    (Kd.s .ni).Has (vE1 V x) := V'_out runE1 runE1_ok (P := fun _ => (Kd.s .ni).Has) (e1_has h) hx

theorem vE2_x {V : Nat → Value} (h : ExpIn V) {r : Nat} (hx : r ∈ xRegs) :
    (Kd.s .ni).Has (vE2 V r) := by
  obtain ⟨-, -, -, -, k4, -⟩ := kE_ok
  have hn := List.all_eq_true.mp k4 r hx
  rw [vE2, swVs_other fun j hj => by simpa using List.all_eq_true.mp hn j (by simpa using hj)]
  exact vE1_has h hx

theorem vE2_y {V : Nat → Value} (h : ExpIn V) {r : Nat} (hr : r ∈ swOuts) :
    (Kd.s .fl).Has (vE2 V r) := by
  simp only [swOuts, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  obtain ⟨-, -, -, k3, -, k5⟩ := kE_ok
  have e : swR (swPc i) = 1271 + i := by
    simpa using List.all_eq_true.mp k5 i (by simpa using hi)
  rw [← e, vE2, swVs_out hi (le_refl 16)]
  refine swY_fl ?_
  have hx : swX (swPc i) ∈ xRegs := by
    simpa [xRegs] using List.all_eq_true.mp k3 i (by simpa using hi)
  exact vE1_has h hx

/-- The words the window leaves are numbers (pairs of numbers in the registers 1994 to 2017). -/
theorem exp_typed {V : Nat → Value} (h : ExpIn V) {r : Nat} (hr : r ∈ runE2.outs) :
    ExpTy r (vE3 V r) :=
  V'_out runE2 runE2_ok (P := ExpTy) (e2_has (fun _ hr => vE2_x h hr) (fun _ hr => vE2_y h hr)) hr

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
