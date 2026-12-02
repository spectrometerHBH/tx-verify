-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun
public import Lemmas.V5.Step.Combinators
public import Lemmas.Arith.CeilDiv
public import Lemmas.V5.ThreadKit
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.V5.Step.OutRun
public import Lemmas.Arith.Real.Rescale
public import Lemmas.Exec.Order.WarpBarOrdinal
public import Mathlib.Algebra.BigOperators.Intervals

import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common

public section

/-! # Helpers of the softmax trace: list positions and readings of numbers

Flow-free restatements of the facts the softmax trace layer reads its values with: the
position of a selected entry among the selected entries (old `Flow.FilterIndex`), and the
outcomes of the floating primitives of `Ref/ValueOps` on operands that read as numbers (old
`Flow.{ArithCore, FmaPairCore, Ex2Core, SetpCore, FloatOutcome, Recip}`), the numbers of the
constants `0f3F800000`, `0f00000000` and `0fC1000000`, and the scale word (old
`SoftmaxStepArithBase`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Assumption PTX.V5.Core

noncomputable section

theorem filter_getElem_countP {α : Type} {p : α → Bool} :
    ∀ {l : List α} {k : Nat} {x : α}, l[k]? = some x → p x = true →
      (l.filter p)[(l.take k).countP p]? = some x
  | [], _, _, h, _ => by simp at h
  | a :: l, 0, x, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [hp]
  | a :: l, k + 1, x, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    have ih := filter_getElem_countP h hp
    by_cases ha : p a = true
    · simp only [List.filter_cons, ha, ↓reduceIte, List.take_succ_cons, List.countP_cons,
        List.getElem?_cons_succ]
      exact ih
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, List.take_succ_cons,
        List.countP_cons, Nat.add_zero]
      exact ih

theorem filter_append_getElem {α : Type} {p : α → Bool} {l l' : List α} {o : Nat}
    (h : o < l.countP p) : ((l ++ l').filter p)[o]? = (l.filter p)[o]? := by
  rw [List.filter_append, List.getElem?_append_left]
  rw [← List.countP_eq_length_filter]
  exact h

/-! ### Readings of numbers -/

theorem erealValue_coe' (x : ℝ) : erealValue .f32 (x : EReal) = .float .f32 x := by
  unfold erealValue
  rw [ite_eq_right (EReal.coe_ne_top x), ite_eq_right (EReal.coe_ne_bot x)]
  rfl

theorem pairRead_of {v : Value} {x0 x1 : ℝ} (h0 : valFloat .f32 (splitValue 64 v).1 = .ok x0)
    (h1 : valFloat .f32 (splitValue 64 v).2 = .ok x1) :
    pairRead v = some (.ok ((x0 : EReal), (x1 : EReal))) := by
  simp only [pairRead, PTX.V5.Step.readEReal_of_valFloat h0,
    PTX.V5.Step.readEReal_of_valFloat h1, pure, Except.pure]

/-- **A product of numbers** is the number of the exact product. -/
theorem mulE_fin {fz : Bool} {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) : mulE fz va vb = .ok (.float .f32 (x * y)) := by
  simp only [mulE, idealMul, PTX.V5.Step.readEReal_of_valFloat hx,
    PTX.V5.Step.readEReal_of_valFloat hy, bindRead, PTX.V5.Step.mulEReal_coe, Option.map_some,
    erealValue_coe', pure, Except.pure]

/-- **A difference of numbers** is the number of the exact difference. -/
theorem subE_fin {fz : Bool} {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) : subE fz va vb = .ok (.float .f32 (x - y)) := by
  have h : addEReal (x : EReal) (-(y : EReal)) = some ((x - y : ℝ) : EReal) := by
    rw [← EReal.coe_neg, PTX.V5.Step.addEReal_coe, sub_eq_add_neg]
  simp only [subE, idealSub, PTX.V5.Step.readEReal_of_valFloat hx,
    PTX.V5.Step.readEReal_of_valFloat hy, bindRead, h, Option.map_some, erealValue_coe', pure,
    Except.pure]

/-- **A packed sum of numbers** is the pair of the exact sums. -/
theorem add2E_fin {va vb : Value} {x0 x1 y0 y1 : ℝ}
    (hx0 : valFloat .f32 (splitValue 64 va).1 = .ok x0)
    (hx1 : valFloat .f32 (splitValue 64 va).2 = .ok x1)
    (hy0 : valFloat .f32 (splitValue 64 vb).1 = .ok y0)
    (hy1 : valFloat .f32 (splitValue 64 vb).2 = .ok y1) :
    add2E va vb = .ok (.pair (.float .f32 (x0 + y0)) (.float .f32 (x1 + y1))) := by
  simp only [add2E, idealAdd2, pairRead_of hx0 hx1, pairRead_of hy0 hy1, bindRead,
    PTX.V5.Step.addEReal_coe, erealValue_coe', pure, Except.pure]

/-- **A packed fused multiply-add of numbers** is the pair of the exact results. -/
theorem fma2E_fin {va vb vc : Value} {x0 x1 y0 y1 z0 z1 : ℝ}
    (hx0 : valFloat .f32 (splitValue 64 va).1 = .ok x0)
    (hx1 : valFloat .f32 (splitValue 64 va).2 = .ok x1)
    (hy0 : valFloat .f32 (splitValue 64 vb).1 = .ok y0)
    (hy1 : valFloat .f32 (splitValue 64 vb).2 = .ok y1)
    (hz0 : valFloat .f32 (splitValue 64 vc).1 = .ok z0)
    (hz1 : valFloat .f32 (splitValue 64 vc).2 = .ok z1) :
    fma2E va vb vc =
      .ok (.pair (.float .f32 (x0 * y0 + z0)) (.float .f32 (x1 * y1 + z1))) := by
  simp only [fma2E, idealFma2, pairRead_of hx0 hx1, pairRead_of hy0 hy1, pairRead_of hz0 hz1,
    bindRead, PTX.V5.Step.mulEReal_coe, Option.bind_some, PTX.V5.Step.addEReal_coe,
    erealValue_coe', pure, Except.pure]

/-- **The power of two of a number** is the exact one. -/
theorem ex2E_fin {fz : Bool} {va : Value} {x : ℝ} (hx : valFloat .f32 va = .ok x) :
    ex2E fz va = .ok (.float .f32 (Real.rpow 2 x)) := by
  simp [ex2E, ex2Val, finiteVal_of hx, bindRead, pure, Except.pure]

/-- **A comparison of numbers** is the comparison of the reals. -/
theorem setpE_fin {c : FCmp} {cmp : Cmp} {fz : Bool} {va vb : Value} {x y : ℝ}
    (hc : c = .ord cmp ∨ c = .unord cmp) (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) :
    setpE c fz va vb = .ok (erealCompare cmp (x : EReal) (y : EReal)) := by
  have hbase : fcmpBase c = some cmp := by rcases hc with rfl | rfl <;> rfl
  simp only [setpE, idealSetp, hbase, PTX.V5.Step.readEReal_of_valFloat hx,
    PTX.V5.Step.readEReal_of_valFloat hy, bindRead, pure, Except.pure]

/-- **An addition of numbers** is the number of the exact sum. -/
theorem floatE_add_fin {fz : Bool} {va vb : Value} {x y : ℝ} (hx : valFloat .f32 va = .ok x)
    (hy : valFloat .f32 vb = .ok y) : floatE (addI fz) [va, vb] = .ok (.float .f32 (x + y)) := by
  simp only [floatE, idealVal, PTX.V5.Step.readEReal_of_valFloat hx,
    PTX.V5.Step.readEReal_of_valFloat hy, bindRead, PTX.V5.Step.addEReal_coe, Option.map_some,
    erealValue_coe', pure, Except.pure]

theorem f32Value_one : f32Value 1065353216 = some 1 := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  norm_num

/-- `0f3F800000` reads as `1`. -/
theorem valFloat_one : valFloat .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) = .ok 1 := by
  have := valFloat_b32 (n := 1065353216) f32Value_one (by norm_num)
  simpa [b32] using this

/-- `0f00000000` reads as `0`. -/
theorem valFloat_zero : valFloat .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok 0 := valFloat_z0

/-- The number of `0fC1000000`, the threshold of the lazy rescale. -/
theorem neg8 : valFloat .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) = .ok (-8) := by
  have h : f32Value 3238002688 = some (-8) := by
    simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
      Layout.magnitude, Layout.bias, Layout.width, FVal.num]
    norm_num
  simpa [b32] using valFloat_b32 h (by norm_num)

/-- The scale parameter's word reads as a number (`Pre.paramScale`). -/
theorem scale_read {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    ∃ x, valFloat .f32 (scaleV L) = .ok x := by
  obtain ⟨bits, hb, hp, hv⟩ := hpre.paramScale
  cases hq : f32Value bits with
  | none => simp [hq] at hv
  | some q =>
    refine ⟨q, ?_⟩
    have hs : scaleV L = b32 bits := by
      simp only [scaleV, hp, Option.getD_some, truncBits, BitVec.toNat_ofNat, b32]
      congr 2
      omega
    rw [hs]
    exact valFloat_b32 hq (by omega)

/-- The scale parameter's word reads as `sc L`. -/
theorem scale_ok {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    valFloat .f32 (scaleV L) = .ok (sc L) := by
  obtain ⟨x, hx⟩ := scale_read hpre
  rw [hx, sc, rd32, hx]
  rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

open PTX

/-- The scale word reads as `sc L` (`scale_ok`). -/
abbrev ScaleOk (L : Launch) : Prop := valFloat .f32 (scaleV L) = .ok (sc L)

/-- The words of a state are single-precision payloads. -/
@[expose] def WordsF32 (w : Nat → Value) : Prop := ∀ k < 128, ∃ y, w k = .float .f32 y

end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxRealsSums =====
/-! # The real numbers of a softmax row as sums

The value table's terms (`SoftmaxReals`) in the form the value facts state them
(`SoftValues`), with reference exponent `c = sc · m`:

* a probability is `2 ^ (sc · s j - c)` (`p0_eq`, `p1_eq`, with `c = sc · mN` in a loop tile);
* the rescale factor is `2 ^ (c - c')` for the old and new references, and the reference does
  not decrease (`alpha_eq`, `Numeric.lazy_rescale` with threshold `-8`);
* the row sums are the sums of the probabilities over the 128 columns, after the rescaled old
  row sum in a loop tile (`lsum0_eq`, `lsum1_eq`): the `add.rn.f32x2` trees reassociated. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- A first tile's probability. -/
theorem p0_eq (L : Launch) (d : D) (j : Nat) :
    p0 L d j = (2 : ℝ) ^ (sc L * d.s j - sc L * d.mR) := by
  show (2 : ℝ) ^ (d.s j * sc L + negM L d.mR) = _
  unfold negM
  congr 1
  ring

/-- A loop tile's probability. -/
theorem p1_eq (L : Launch) (d : D) (j : Nat) :
    p1 L d j = (2 : ℝ) ^ (sc L * d.s j - sc L * mN L d) := by
  show (2 : ℝ) ^ (d.s j * sc L + negM L (mN L d)) = _
  unfold negM
  congr 1
  ring

/-- The rescale factor of a loop tile, and the reference does not decrease. -/
theorem alpha_eq (L : Launch) (d : D) :
    alpha L d = (2 : ℝ) ^ (sc L * d.mR - sc L * mN L d) ∧ sc L * d.mR ≤ sc L * mN L d :=
  Numeric.lazy_rescale (sc L) d.mR (mx d.mR d.s) (-8) (by norm_num)

/-- The first tile's row sum. -/
theorem lsum0_eq (L : Launch) (d : D) : lsum0 L d = ∑ j ∈ Finset.range 128, p0 L d j := by
  simp only [lsum0, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- A loop tile's row sum. -/
theorem lsum1_eq (L : Launch) (d : D) :
    lsum1 L d = d.lR * alpha L d + ∑ j ∈ Finset.range 128, p1 L d j := by
  simp only [lsum1, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxRef =====
/-! # The reference maximum and row sum of each tile

With `n` tiles per item and scores `S u k` of tile `u` (global over the items, `u = n i + T`),
the softmax's reference maximum `refM` and row sum `rowL` follow the code's recurrence: the first
tile of an item takes its row maximum (`rmax0`) and the sum of its probabilities; a loop tile
moves the reference by the lazy rescale (`mNr`, as `mN`) and rescales the previous sum. The
recurrence is defined for every tile, so tiles that never ran continue it.

The scores of a thread's trace prefix `es` (`tsc`) are the words its loads returned, its load of
ordinal `4 u + c` holding columns `32 c …` of tile `u` (`loadValsAt`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The lazy rescale of reference `m` against scores `s` (`mN`). -/
@[expose] def mNr (sc m : ℝ) (s : Nat → ℝ) : ℝ := if sc * (m - mx m s) ≥ -8 then m else mx m s

/-- The reference maximum of tile `u`. -/
@[expose] def refM (sc : ℝ) (n : Nat) (S : Nat → Nat → ℝ) : Nat → ℝ
  | 0 => rmax0 (S 0)
  | u + 1 => if (u + 1) % n = 0 then rmax0 (S (u + 1)) else mNr sc (refM sc n S u) (S (u + 1))

/-- The probabilities of tile `u`, summed. -/
@[expose] def pSum (sc : ℝ) (n : Nat) (S : Nat → Nat → ℝ) (u : Nat) : ℝ :=
  ∑ k ∈ Finset.range 128, (2 : ℝ) ^ (sc * S u k - sc * refM sc n S u)

/-- The row sum after tile `u`. -/
@[expose] def rowL (sc : ℝ) (n : Nat) (S : Nat → Nat → ℝ) : Nat → ℝ
  | 0 => pSum sc n S 0
  | u + 1 => if (u + 1) % n = 0 then pSum sc n S (u + 1) else
      rowL sc n S u * (2 : ℝ) ^ (sc * refM sc n S u - sc * refM sc n S (u + 1)) +
        pSum sc n S (u + 1)

theorem refM_first {sc : ℝ} {n : Nat} {S : Nat → Nat → ℝ} {u : Nat} (h : u % n = 0) :
    refM sc n S u = rmax0 (S u) := by
  cases u with
  | zero => rfl
  | succ u => simp [refM, h]

theorem refM_loop {sc : ℝ} {n : Nat} {S : Nat → Nat → ℝ} {u : Nat} (h : (u + 1) % n ≠ 0) :
    refM sc n S (u + 1) = mNr sc (refM sc n S u) (S (u + 1)) := by
  simp [refM, h]

theorem rowL_first {sc : ℝ} {n : Nat} {S : Nat → Nat → ℝ} {u : Nat} (h : u % n = 0) :
    rowL sc n S u = pSum sc n S u := by
  cases u with
  | zero => rfl
  | succ u => simp [rowL, h]

theorem rowL_loop {sc : ℝ} {n : Nat} {S : Nat → Nat → ℝ} {u : Nat} (h : (u + 1) % n ≠ 0) :
    rowL sc n S (u + 1) = rowL sc n S u *
      (2 : ℝ) ^ (sc * refM sc n S u - sc * refM sc n S (u + 1)) + pSum sc n S (u + 1) := by
  simp [rowL, h]

/-- The reference does not decrease in a loop tile. -/
theorem refM_mono {sc : ℝ} {n : Nat} {S : Nat → Nat → ℝ} {u : Nat} (h : (u + 1) % n ≠ 0) :
    sc * refM sc n S u ≤ sc * refM sc n S (u + 1) := by
  rw [refM_loop h]
  exact (Numeric.lazy_rescale sc (refM sc n S u) (mx (refM sc n S u) (S (u + 1))) (-8)
    (by norm_num)).2

/-- The scores of the first tile's row maximum are its first 128. -/
theorem rmax0_congr {s s' : Nat → ℝ} (h : ∀ k < 128, s k = s' k) : rmax0 s = rmax0 s' := by
  simp (disch := omega) only [rmax0, h]

/-- A loop tile's row maximum reads its first 128 scores. -/
theorem mx_congr {m : ℝ} {s s' : Nat → ℝ} (h : ∀ k < 128, s k = s' k) : mx m s = mx m s' := by
  simp (disch := omega) only [mx, h]

theorem mNr_congr {sc m : ℝ} {s s' : Nat → ℝ} (h : ∀ k < 128, s k = s' k) :
    mNr sc m s = mNr sc m s' := by
  simp only [mNr, mx_congr h]

/-- The recurrence reads the first 128 scores of the tiles up to `u`. -/
theorem refM_congr {sc : ℝ} {n : Nat} {S S' : Nat → Nat → ℝ} :
    ∀ {u : Nat}, (∀ u' ≤ u, ∀ k < 128, S u' k = S' u' k) → refM sc n S u = refM sc n S' u
  | 0, h => rmax0_congr (h 0 le_rfl)
  | u + 1, h => by
    have ih := refM_congr (sc := sc) (n := n) (u := u) fun u' hu' k hk => h u' (by omega) k hk
    simp only [refM, ih, rmax0_congr (h (u + 1) le_rfl), mNr_congr (h (u + 1) le_rfl)]

theorem pSum_congr {sc : ℝ} {n : Nat} {S S' : Nat → Nat → ℝ} {u : Nat}
    (h : ∀ u' ≤ u, ∀ k < 128, S u' k = S' u' k) : pSum sc n S u = pSum sc n S' u := by
  unfold pSum
  rw [refM_congr h]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h u le_rfl k (Finset.mem_range.mp hk)]

theorem rowL_congr {sc : ℝ} {n : Nat} {S S' : Nat → Nat → ℝ} :
    ∀ {u : Nat}, (∀ u' ≤ u, ∀ k < 128, S u' k = S' u' k) → rowL sc n S u = rowL sc n S' u
  | 0, h => pSum_congr h
  | u + 1, h => by
    have ih := rowL_congr (sc := sc) (n := n) (u := u) fun u' hu' k hk => h u' (by omega) k hk
    have hr := refM_congr (sc := sc) (n := n) (u := u) fun u' hu' k hk => h u' (by omega) k hk
    simp only [rowL, ih, hr, refM_congr h, pSum_congr h]

/-- The values the thread's load of ordinal `o` (of the stage's score columns) returned. -/
@[expose] def loadValsAt (L : Launch) (g : Nat) (es : List Event) (o : Nat) : List Value :=
  match (es.filter (tcLdAt (tmem L g 0) (tmem L g 128)))[o]? with
  | some ⟨_, .tc (.ld _ vals _)⟩ => vals
  | _ => []

/-- The scores of the trace prefix `es`: column `k` of tile `u` is word `k % 32` of the load of
ordinal `4 u + k / 32`. -/
@[expose] def tsc (L : Launch) (g : Nat) (es : List Event) (u k : Nat) : ℝ :=
  rd32 ((loadValsAt L g es (4 * u + k / 32)).getD (k % 32) (b32 0))

/-- Every load of `es` returned 32 single-precision numbers. -/
@[expose] def LoadsF32 (es : List Event) : Prop :=
  ∀ x ∈ es, ∀ pc a vals, x = ⟨pc, .tc (.ld a vals .s32x32b)⟩ →
    vals.length = 32 ∧ ∀ v ∈ vals, ∃ y, v = .float .f32 y

theorem LoadsF32.of_snoc {es : List Event} {e : Event} (h : LoadsF32 (es ++ [e])) :
    LoadsF32 es := fun x hx => h x (List.mem_append_left _ hx)

theorem loadValsAt_snoc {L : Launch} {g : Nat} {es : List Event} {e : Event} {o : Nat}
    (h : o < tcLdsIn (tmem L g 0) (tmem L g 128) es) :
    loadValsAt L g (es ++ [e]) o = loadValsAt L g es o := by
  unfold loadValsAt
  rw [filter_append_getElem h]

/-- The scores of loaded tiles do not change when the trace grows. -/
theorem tsc_snoc {L : Launch} {g : Nat} {es : List Event} {e : Event} {u k : Nat}
    (h : 4 * u + 4 ≤ tcLdsIn (tmem L g 0) (tmem L g 128) es) (hk : k < 128) :
    tsc L g (es ++ [e]) u k = tsc L g es u k := by
  unfold tsc
  rw [loadValsAt_snoc (by omega)]

theorem tsc_snoc_le {L : Launch} {g : Nat} {es : List Event} {e : Event} {u : Nat}
    (h : 4 * u + 4 ≤ tcLdsIn (tmem L g 0) (tmem L g 128) es) :
    ∀ u' ≤ u, ∀ k < 128, tsc L g (es ++ [e]) u' k = tsc L g es u' k :=
  fun _ hu' _ hk => tsc_snoc (by omega) hk

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax

-- ===== from SoftmaxReadings =====
/-! # The real readings of the computed values

On words that are single-precision payloads and a reference maximum (and row sum) that is one,
the values the code computes (`SoftmaxReals`: `p0V`, `p1V`, `mNV`, `alphaV`, `lsum0V`, `lsum1V`)
are the real terms of the ideal arithmetic (`p0`, `p1`, `mN`, `alpha`, `lsum0`, `lsum1`): no
operation declines, so each outcome is the ideal one. The hypotheses are the finiteness facts
the loaded words have in a consistent execution (`Safety.LoadFloats`, `StatsFloats`); the
scale word reads as `sc L` (`scale_ok`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem rd32_float (x : ℝ) : rd32 (.float .f32 x) = x := by
  rw [rd32, valFloat_float]
  rfl

/-- The pair of two scale words splits into them. -/
theorem scale_split (L : Launch) :
    splitValue 64 (joinValue (scaleV L) (scaleV L)) = (scaleV L, scaleV L) := by
  have hb : (truncBits 32 ((L.params (param "8")).getD 0)).toNat < 2 ^ 32 := by
    simp only [truncBits, BitVec.toNat_ofNat]; omega
  simp only [scaleV]
  generalize truncBits 32 ((L.params (param "8")).getD 0) = b at hb
  simp only [joinValue, splitValue, truncBits, and_self, show 2 * 32 ≤ 64 by norm_num,
    ↓reduceIte, Prod.mk.injEq, Value.bits.injEq, true_and]
  have key : b ||| b <<< 32 = BitVec.ofNat 64 (b.toNat * 2 ^ 32 + b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      Nat.or_comm, lor_eq_add (k := 32) (by omega) hb]
    omega
  have hX : b.toNat * 4294967296 + b.toNat < 18446744073709551616 := by omega
  have h1 : (b.toNat * 4294967296 + b.toNat) % 4294967296 = b.toNat := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hb
  have h2 : (b.toNat * 4294967296 + b.toNat) / 4294967296 = b.toNat := by
    rw [Nat.mul_comm, Nat.mul_add_div (by norm_num)]; omega
  have h3 : b.toNat % 18446744073709551616 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have h4 : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [key]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ofNat, Nat.reduceDiv, Nat.reducePow, Nat.mod_eq_of_lt hX, h1, h2,
      h3, h4]

theorem half_eq {w : Nat → Value} (hw : WordsF32 w) {j : Nat} (hj : j < 128) :
    half w j = w j := by
  unfold half
  split
  · obtain ⟨a, ha⟩ := hw j hj
    obtain ⟨b, hb⟩ := hw (j + 1) (by omega)
    rw [ha, hb]; rfl
  · obtain ⟨a, ha⟩ := hw (j - 1) (by omega)
    obtain ⟨b, hb⟩ := hw j hj
    rw [ha, hb]; rfl

theorem half_read' {w : Nat → Value} (hw : WordsF32 w) :
    ∀ j < 128, ∃ x, valFloat .f32 (half w j) = .ok x := by
  intro j hj
  obtain ⟨y, hy⟩ := hw j hj
  exact ⟨y, by rw [half_eq hw hj, hy]; exact valFloat_float⟩

variable {L : Launch}

/-- The negated scaled maximum of a number. -/
theorem negMV_read (hsc : ScaleOk L) (x : ℝ) :
    negMV L (.float .f32 x) = .float .f32 (negM L x) := by
  unfold negMV negM
  rw [mulE_fin (hsc) valFloat_float, okVal, subE_fin valFloat_zero valFloat_float]
  rfl

/-- The exponent argument of a column of payload words, with a maximum that is a number. -/
theorem argV_read (hsc : ScaleOk L) (x : ℝ) {w : Nat → Value} (hw : WordsF32 w)
    {j : Nat} (hj : j < 128) :
    argV L (.float .f32 x) w j = .float .f32 (rd32 (w j) * sc L + negM L x) := by
  have hs := scale_split L
  unfold argV argPairV
  rw [negMV_read hsc]
  split
  · obtain ⟨a, ha⟩ := hw j hj
    obtain ⟨b, hb⟩ := hw (j + 1) (by omega)
    rw [ha, hb, fma2E_fin (x0 := a) (x1 := b) valFloat_float valFloat_float
      (by rw [hs]; exact hsc) (by rw [hs]; exact hsc) valFloat_float
      valFloat_float, okVal, rd32_float]
    rfl
  · obtain ⟨a, ha⟩ := hw (j - 1) (by omega)
    obtain ⟨b, hb⟩ := hw j hj
    rw [ha, hb, fma2E_fin (x0 := a) (x1 := b) valFloat_float valFloat_float
      (by rw [hs]; exact hsc) (by rw [hs]; exact hsc) valFloat_float
      valFloat_float, okVal, rd32_float]
    rfl

/-- The probability of a column of payload words, with a maximum that is a number. -/
theorem pV_read (hsc : ScaleOk L) (x : ℝ) {w : Nat → Value} (hw : WordsF32 w)
    {j : Nat} (hj : j < 128) :
    pV L (.float .f32 x) w j =
      .float .f32 (Real.rpow 2 (rd32 (w j) * sc L + negM L x)) := by
  unfold pV
  rw [argV_read hsc x hw hj]
  split
  · rw [rd32_float]; rfl
  · rw [ex2E_fin valFloat_float]; rfl

/-- **A first tile's probability** is `p0` on payload words and a maximum that is a number. -/
theorem p0V_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) {j : Nat} (hj : j < 128) : p0V L d j = .float .f32 (p0 L d j) := by
  have hsel : mSel d.m = .float .f32 x := by rw [hm]; exact mSel_read valFloat_float
  rw [p0V, hsel, pV_read hsc x hw hj, p0, D.s, half_eq hw hj, D.mR, hm, rd32_float]

theorem split_pair (a b : Value) : splitValue 64 (.pair a b) = (a, b) := rfl

/-- The pair of two numbers. -/
theorem join_float (a b : ℝ) :
    joinValue (.float .f32 a) (.float .f32 b) = .pair (.float .f32 a) (.float .f32 b) := rfl

/-- A packed sum of pairs of numbers. -/
theorem add2V_float (x0 x1 y0 y1 : ℝ) :
    add2V (.pair (.float .f32 x0) (.float .f32 x1)) (.pair (.float .f32 y0) (.float .f32 y1)) =
      .pair (.float .f32 (x0 + y0)) (.float .f32 (x1 + y1)) := by
  rw [add2V, add2E_fin valFloat_float valFloat_float valFloat_float valFloat_float]
  rfl

/-- **The first tile's row sum** is `lsum0` on payload words and a maximum that is a number. -/
theorem lsum0V_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : lsum0V L d = .float .f32 (lsum0 L d) := by
  have hp : ∀ j < 128, p0V L d j = .float .f32 (p0 L d j) := fun j hj => p0V_read hsc hm hw hj
  unfold lsum0V sum0PairV
  simp (disch := decide) only [hp, join_float, add2V_float, split_pair]
  rw [floatE_add_fin valFloat_float valFloat_float]
  rfl


/-- The first packed sum of a loop tile's row sum, from the pair `{l · α, 0}`. -/
theorem add2V_float0 (x0 y0 y1 : ℝ) :
    add2V (.pair (.float .f32 x0) (.bits 32 (BitVec.ofNat 64 0)))
      (.pair (.float .f32 y0) (.float .f32 y1)) =
      .pair (.float .f32 (x0 + y0)) (.float .f32 (0 + y1)) := by
  rw [add2V, add2E_fin (va := .pair (.float .f32 x0) (.bits 32 (BitVec.ofNat 64 0)))
    (vb := .pair (.float .f32 y0) (.float .f32 y1)) valFloat_float valFloat_zero valFloat_float
    valFloat_float]
  rfl

/-- The scaled distance of a reference maximum that is a number from a loop tile's maximum. -/
theorem gapV_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : gapV L d.m d.w = .float .f32 (gap L d) := by
  have hmx := mxV_read (m := d.m) (x := x) (by rw [hm]; exact valFloat_float) (half_read' hw)
  unfold gapV gap
  rw [hmx, mSel_read valFloat_float, hm, subE_fin valFloat_float valFloat_float, okVal,
    mulE_fin (hsc) valFloat_float, okVal, D.mR, hm, rd32_float]

theorem keepV_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : keepV L d.m d.w = decide (gap L d ≥ -8) := by
  unfold keepV
  rw [gapV_read hsc hm hw, setpE_fin (cmp := .ge) (.inl rfl) valFloat_float neg8]
  simp only [okPred, Assumption.erealCompare, ge_iff_le, EReal.coe_le_coe_iff]

/-- **A loop tile's new reference maximum** is `mN`. -/
theorem mNV_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : mNV L d = .float .f32 (mN L d) := by
  have hmx := mxV_read (m := d.m) (x := x) (by rw [hm]; exact valFloat_float) (half_read' hw)
  unfold mNV mN
  rw [keepV_read hsc hm hw]
  by_cases hg : gap L d ≥ -8
  · simp only [hg, decide_true, ↓reduceIte, D.mR, hm, rd32_float]
  · have hmx' : mxV (.float .f32 x) d.w = .float .f32 (mx x d.s) := by rw [← hm]; exact hmx
    simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, D.mR, hm, rd32_float, hmx']

/-- **A loop tile's exponent maximum** is `mN`. -/
theorem mExpV_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : mExpV L d = .float .f32 (mN L d) := by
  have hmx := mxV_read (m := d.m) (x := x) (by rw [hm]; exact valFloat_float) (half_read' hw)
  unfold mExpV mN
  rw [keepV_read hsc hm hw]
  by_cases hg : gap L d ≥ -8
  · simp only [hg, decide_true, ↓reduceIte, D.mR, hm, rd32_float]
  · have hmx' : mxV (.float .f32 x) d.w = .float .f32 (mx x d.s) := by rw [← hm]; exact hmx
    simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte, D.mR, hm, rd32_float, hmx']
    exact mSel_read valFloat_float

/-- **A loop tile's rescale factor** reads as `alpha`. -/
theorem alphaV_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) : valFloat .f32 (alphaV L d) = .ok (alpha L d) := by
  unfold alphaV alpha
  rw [keepV_read hsc hm hw]
  by_cases hg : gap L d ≥ -8
  · simp only [hg, decide_true, ↓reduceIte]
    exact valFloat_one
  · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [gapV_read hsc hm hw, ex2E_fin valFloat_float]
    exact valFloat_float

/-- **A loop tile's probability** is `p1`. -/
theorem p1V_read (hsc : ScaleOk L) {d : D} {x : ℝ} (hm : d.m = .float .f32 x)
    (hw : WordsF32 d.w) {j : Nat} (hj : j < 128) : p1V L d j = .float .f32 (p1 L d j) := by
  rw [p1V, mExpV_read hsc hm hw, pV_read hsc _ hw hj, p1, D.s, half_eq hw hj]

/-- **A loop tile's row sum** is `lsum1` on payload words, a reference maximum and a row sum
that are numbers. -/
theorem lsum1V_read (hsc : ScaleOk L) {d : D} {x y : ℝ} (hm : d.m = .float .f32 x)
    (hl : d.l = .float .f32 y) (hw : WordsF32 d.w) : lsum1V L d = .float .f32 (lsum1 L d) := by
  have hp : ∀ j < 128, p1V L d j = .float .f32 (p1 L d j) := fun j hj => p1V_read hsc hm hw hj
  have hla : okVal (.bits 32 0) (mulE false d.l (alphaV L d)) = .float .f32 (y * alpha L d) := by
    rw [hl, mulE_fin valFloat_float (alphaV_read hsc hm hw)]; rfl
  have hj0 : joinValue (.float .f32 (y * alpha L d)) (.bits 32 (BitVec.ofNat 64 0)) =
      .pair (.float .f32 (y * alpha L d)) (.bits 32 (BitVec.ofNat 64 0)) := rfl
  unfold lsum1V sum1PairV
  rw [hla, hj0]
  simp (disch := decide) only [hp, join_float, add2V_float0, add2V_float, split_pair]
  rw [floatE_add_fin valFloat_float valFloat_float, lsum1, D.lR, hl, rd32_float]
  rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
