-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Ref.EpiPack
public import Kernels.InklingRelDecode.Proof.Softmax.Data.ArithDecline
public import Kernels.InklingRelDecode.Proof.Softmax.Data.DerivedProof
public import Kernels.InklingRelDecode.Proof.Softmax.Data.ExpExecution

/-! ## Softmax.Data.NumLib -/

section

public section

/-! # Words that read as numbers: closure under the operations of the first window

A word of kind `Kd.s .fl` reads as an `f32` number, one of kind `Kd.s .ni` as a number or `-inf`
(never `+inf`, never NaN), and one of kind `Kd.pr k` is two such halves
(`Proof/Lib/FloatKinds.lean`). A window value is a term of `okVal (.bits 32 0) (E ..)` of
the operations `E`; each lemma here says that `E` on words of a kind gives a word of a kind, so a
term is typed by applying them (the outcome of a faulting instruction is the default `.bits 32 0`,
which reads as zero, so the claims need no condition). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (maxE okVal)
open PTX.V5.Step (erealValue_coe readEReal_of_valFloat)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- Multiplying negative infinity by a positive finite value keeps negative infinity. -/
theorem mul_inf_pos {y : ℝ} (hy : 0 < y) : mulEReal ⊥ (y : EReal) = some ⊥ := by
  simp [mulEReal, hy.ne', EReal.bot_mul_coe_of_pos hy]

/-- A word that reads as a `bf16` number (a payload, or the 16-bit zero of an absent bias). -/
@[expose] def Bf16 (v : Value) : Prop := ∃ r : ℝ, readEReal .bf16 v = some (.ok (r : EReal))

/-- A 32-bit word whose two halves read as `bf16` numbers. -/
@[expose] def Bf16Pair (v : Value) : Prop := Bf16 (splitValue 32 v).1 ∧ Bf16 (splitValue 32 v).2

/-- **The outcome of `cvt.f32.bf16`** (`bf16Exact`): the number of the half as an `.f32` extended
real, the fault of a value the reading rejects, Core's value for a NaN. -/
@[expose] def widenBfE : List Value → Exec Value
  | [h] => match readEReal .bf16 h with
    | some (.error e) => .error e
    | some (.ok x) => .ok (erealValue .f32 x)
    | none => do
      let x ← classify .bf16 h
      let y ← widenElem {dst := .float .f32, src := .float .bf16, d := 0, srcs := [.reg 0]}
        .f32 FloatFmt.f32.layout false x
      pure (y.toValue .f32)
  | _ => .error .noRule

theorem widen_has {d h : Value} (hh : Bf16 h) : (Kd.s .fl).Has (okVal d (widenBfE [h])) := by
  obtain ⟨r, hr⟩ := hh
  have e : widenBfE [h] = .ok (erealValue .f32 (r : EReal)) := by simp [widenBfE, hr]
  rw [Lib.okVal_ok e, erealValue_coe]
  exact has_float_fl r

theorem fma2_has {a b c : Value} (ha : (Kd.pr .fl).Has a) (hb : (Kd.pr .fl).Has b)
    (hc : (Kd.pr .fl).Has c) : (Kd.pr .fl).Has (okVal (.bits 64 0) (Gen.biasFma a b c)) := by
  obtain ⟨-, ha0, ha1⟩ := ha
  obtain ⟨-, hb0, hb1⟩ := hb
  obtain ⟨-, hc0, hc1⟩ := hc
  obtain ⟨x0, hx0⟩ := SK.reads_fl (k := .fl) rfl ha0
  obtain ⟨x1, hx1⟩ := SK.reads_fl (k := .fl) rfl ha1
  obtain ⟨y0, hy0⟩ := SK.reads_fl (k := .fl) rfl hb0
  obtain ⟨y1, hy1⟩ := SK.reads_fl (k := .fl) rfl hb1
  obtain ⟨z0, hz0⟩ := SK.reads_fl (k := .fl) rfl hc0
  obtain ⟨z1, hz1⟩ := SK.reads_fl (k := .fl) rfl hc1
  have hw (x y z : ℝ) :
      (mulEReal (x : EReal) y).bind (addEReal · z) = some ((x * y + z : ℝ) : EReal) := by
    rw [V5.Step.mulEReal_coe]
    exact V5.Step.addEReal_coe _ _
  rw [Lib.okVal_ok (Lib.fma2E_reads (Lib.pairRead_of_reads hx0 hx1)
    (Lib.pairRead_of_reads hy0 hy1) (Lib.pairRead_of_reads hz0 hz1) (hw ..) (hw ..)),
    V5.Step.erealValue_coe, V5.Step.erealValue_coe]
  exact pair_has (has_float_fl _) (has_float_fl _)

theorem max2_has {a b d : Value} (ha : (Kd.s .ni).Has a)
    (hb : (Kd.s .ni).Has b) :
    (Kd.s .ni).Has (okVal d (maxE [a, b])) := by
  obtain ⟨r, hr, hk⟩ := maxE_maxSpec .ni (.inr rfl) [a, b] (.inl rfl)
    (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption)
  rw [Lib.okVal_ok hr]
  exact hk

theorem max3_has {a b c d : Value} (ha : (Kd.s .ni).Has a) (hb : (Kd.s .ni).Has b)
    (hc : (Kd.s .ni).Has c) : (Kd.s .ni).Has (okVal d (maxE [a, b, c])) := by
  obtain ⟨r, hr, hk⟩ := maxE_maxSpec .ni (.inr rfl) [a, b, c] (.inr rfl)
    (by intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> assumption)
  rw [Lib.okVal_ok hr]
  exact hk

theorem split1_has {k : SK} {w : Value} (h : (Kd.pr k).Has w) :
    (Kd.s k).Has (splitValue 64 w).1 := h.2.1

theorem split2_has {k : SK} {w : Value} (h : (Kd.pr k).Has w) :
    (Kd.s k).Has (splitValue 64 w).2 := h.2.2

theorem join_fl_has {a b : Value} (ha : (Kd.s .fl).Has a) (hb : (Kd.s .fl).Has b) :
    (Kd.pr .fl).Has (joinValue a b) :=
  join_has (ka := .fl) (kb := .fl) (a := a) (b := b) ha hb

theorem join_ni_has {a b : Value} (ha : (Kd.s .ni).Has a) (hb : (Kd.s .ni).Has b) :
    (Kd.pr .ni).Has (joinValue a b) :=
  join_has (ka := .ni) (kb := .ni) (a := a) (b := b) ha hb

theorem pr_mono {v : Value} (h : (Kd.pr .fl).Has v) : (Kd.pr .ni).Has v :=
  ⟨h.1, SK.mono (a := .fl) (b := .ni) (by decide) h.2.1,
    SK.mono (a := .fl) (b := .ni) (by decide) h.2.2⟩

theorem zero_has : (Kd.s .fl).Has (.bits 32 0) := by
  refine ⟨⟨rfl, (fun _ _ _ h => by cases h), fun w x h => ?_⟩, 0, ?_⟩
  · cases h; simp
  · have hz := classify_bits (fmt := .f32) (n := 0) (x := .zero false) (by decide) (by decide)
    change readEReal.ofDatum (classify .f32 (.bits 32 (BitVec.ofNat 64 0))) = some (.ok 0)
    change classify .f32 (.bits 32 (BitVec.ofNat 64 0)) = .ok (.zero false) at hz
    rw [hz]; rfl

theorem one_has : (Kd.s .fl).Has (.bits 32 1065353216) :=
  ⟨⟨rfl, (fun _ _ _ h => by cases h), fun w x h => by cases h; simp⟩, 1,
    readEReal_of_valFloat floatWordOne⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.DeclLib -/

section

public section

/-! # The scalar arithmetic on registers of a kind is not declined

A scalar `sub` or `mul` whose registers hold values of the kinds below reads both operands as
extended reals whose difference or product is defined (`Decline.lean`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (mulI subI)
open PTX.V5.Step (readERealOpnd_reg)
open PTX PTX.Proof PTX.Assumption

/-- A register that holds a value of a kind up to `ni` reads as an extended real of that kind. -/
theorem rd_sk {t : TState} {r : Nat} {v : Value} {k : SK} (hk : k.le .ni = true)
    (h : t.regs r = some v) (hv : k.Has v) :
    ∃ x, readERealOpnd t .f32 (.reg r) = some (.ok x) ∧ k.Lane x := by
  obtain ⟨x, hx, lx⟩ := SK.lane_of hk hv
  exact ⟨x, by rw [readERealOpnd_reg h, hx], lx⟩

/-- **A difference of a number or `-inf` and a number is not declined.** -/
theorem decl_sub {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hva : SK.ni.Has va)
    (hvb : SK.fl.Has vb) :
    execIdealFloat L g t (.float { subI fz with dsts := [some d], srcs := [.reg a, .reg b] })
      ≠ none := by
  obtain ⟨x, hx, lx⟩ := rd_sk (k := .ni) rfl ha hva
  obtain ⟨y, hy, ly⟩ := rd_sk (k := .fl) rfl hb hvb
  obtain ⟨s, rfl⟩ := ly
  refine ideal_sub1 (by simp [arith2]) hx hy ?_
  rcases lx with ⟨r, rfl⟩ | rfl
  · rw [← EReal.coe_neg]
    simp [addEReal]
  · rw [← EReal.coe_neg]
    simp [addEReal]

/-- **A product of a positive number and a number or `-inf` is not declined.** -/
theorem decl_mul_pw {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hva : SK.pw.Has va)
    (hvb : SK.ni.Has vb) :
    execIdealFloat L g t (.float { mulI fz with dsts := [some d], srcs := [.reg a, .reg b] })
      ≠ none := by
  obtain ⟨x, hx, ⟨r, hr, rfl⟩⟩ := rd_sk (k := .pw) rfl ha hva
  obtain ⟨y, hy, ly⟩ := rd_sk (k := .ni) rfl hb hvb
  refine ideal_mul1 (by simp [arith2]) hx hy ?_
  rcases ly with ⟨s, rfl⟩ | rfl
  · exact mulEReal_real r s
  · simp [mulEReal, hr.ne', EReal.coe_ne_top, EReal.coe_ne_bot, EReal.coe_eq_zero]

/-- **A product of two numbers is not declined.** -/
theorem decl_mul_fl {L : Launch} {g : Nat} {t : TState} {fz : Bool} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hva : SK.fl.Has va)
    (hvb : SK.fl.Has vb) :
    execIdealFloat L g t (.float { mulI fz with dsts := [some d], srcs := [.reg a, .reg b] })
      ≠ none := by
  obtain ⟨x, hx, ⟨r, rfl⟩⟩ := rd_sk (k := .fl) rfl ha hva
  obtain ⟨y, hy, ⟨s, rfl⟩⟩ := rd_sk (k := .fl) rfl hb hvb
  exact ideal_mul1 (by simp [arith2]) hx hy (mulEReal_real r s)

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.EpiKinds -/

section

public section

/-! # The epilogue's products are not declined

The 33 packs of pcs 2609 to 2641 pair the 64 words the accumulator load returned (registers 1763 to
1826, numbers) and the reciprocal (register 1761, a number) into registers 2346 to 2378, pairs of
numbers. The 32 products of pcs 2642 to 2673 multiply the pair of the reciprocal by each
pair of words: the product of two pairs of numbers is defined. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode.Proof.Lib

noncomputable section

open Ref.Epilogue (PackInput packValue packSources packSources_input)

theorem epi_scan : scanCode (fun pc ins =>
    !(decide (2642 ≤ pc) && decide (pc ≤ 2673)) || match ins.op with
      | .float f => arith2 .mul 2 f (.reg 2378) (.reg (2377 - (pc - 2642)))
      | _ => false) kernel.code 0 = true := by
  decide +kernel

/-- A register of the packs' outputs holds a pair of numbers. -/
theorem epi_pair {W : Nat → Value} (hW : ∀ r, PackInput r → SK.fl.Has (W r))
    (j : Nat) : (Kd.pr .fl).Has (packValue W j) :=
  join_has (hW _ (packSources_input j).1) (hW _ (packSources_input j).2)

theorem mul_pair {L : Launch} {g : Nat} {t : TState} {a b : Nat} {va vb : Value}
    {f : FloatInstr} (ra : t.regs a = some va) (rb : t.regs b = some vb)
    (ha : (Kd.pr .fl).Has va) (hb : (Kd.pr .fl).Has vb)
    (h : arith2 .mul 2 f (.reg a) (.reg b) = true) : execIdealFloat L g t (.float f) ≠ none := by
  obtain ⟨-, ⟨-, x0, hx0⟩, ⟨-, x1, hx1⟩⟩ := ha
  obtain ⟨-, ⟨-, y0, hy0⟩, ⟨-, y1, hy1⟩⟩ := hb
  exact ideal_mul2 h (by rw [V5.Step.readERealPair_reg ra]; exact Lib.pairRead_of_reads hx0 hx1)
    (by rw [V5.Step.readERealPair_reg rb]; exact Lib.pairRead_of_reads hy0 hy1)
    (mulEReal_real _ _) (mulEReal_real _ _)

/-- **The products of pcs 2642 to 2673 are not declined**, at a state whose registers 2346 to 2378
hold the packs' outputs. -/
theorem epi_decl_core {L : Launch} {g : Nat} {t : TState} {W : Nat → Value}
    (hW : ∀ r, PackInput r → SK.fl.Has (W r))
    (hregs : ∀ j < 33, t.regs (2346 + j) = some (packValue W j))
    (h1 : 2642 ≤ t.pc) (h2 : t.pc ≤ 2673) {i : Instr} (hc : kernel.code[t.pc]? = some i) :
    execIdealFloat L g t i.op ≠ none := by
  have hs := scanCode_get epi_scan hc
  rw [Nat.zero_add] at hs
  rcases Bool.or_eq_true_iff.1 hs with hs | hs
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hs
    omega
  cases hop : i.op with
  | float f =>
    rw [hop, show 2377 - (t.pc - 2642) = 2346 + (31 - (t.pc - 2642)) by omega] at hs
    exact mul_pair (a := 2378) (b := 2346 + (31 - (t.pc - 2642))) (hregs 32 (by omega))
      (hregs _ (by omega)) (epi_pair hW 32) (epi_pair hW _) hs
  | _ => rw [hop] at hs; simp at hs

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Kinds -/

section

public section

/-! # The first window sends a number or `-inf`

Whatever the path (no bias, bias, bias and mask), register 1520 at pc 1838 is a word that reads as a
real number or `-inf`, when the 32 bias packs (`1916 + m`) have `bf16` halves, the 32 score pairs
(`2447 + m`) are pairs of numbers and `1960` is the pair of `1/scale` (`W1In`). The proof types the
generated values (`Gen.w1*_v*`) of the end facts of each run by `NumLib`'s closure lemmas. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Step (erealValue_coe)
open RegisterFacts (valueEx)
open PTX PTX.Proof PTX.Assumption

noncomputable section

/-- **What the first window reads as numbers**: the bias packs, the pairs of scores and the pair of
`1 / scale`. -/
structure W1In (V : Nat → Value) : Prop where
  bias : ∀ r, 1916 ≤ r → r < 1948 → Bf16Pair (V r)
  score : ∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .fl).Has (V r)
  step : (Kd.pr .fl).Has (V 1960)

/-- A run's value at a register that its facts type is typed when the start value is. -/
theorem V'_has (r : RunData) {W : Nat → Value} {x : Nat} {K : Kd}
    (h : ∀ p ∈ r.fs1 W, p.1 = x → K.Has p.2) (hx : K.Has (W x)) : K.Has (r.V' W x) := by
  unfold RunData.V' valueEx
  cases hl : (r.fs1 W).lookup x with
  | none => exact hx
  | some v => exact h _ (mem_of_lookupK hl) rfl

/-- A run leaves the registers it does not write. -/
theorem V'_pass (r : RunData) (ok : r.Ok) {lo hi : Nat}
    (hout : r.outs.all (fun k => decide (k < lo ∨ hi ≤ k)) = true) (W : Nat → Value) {x : Nat}
    (h1 : lo ≤ x) (h2 : x < hi) : r.V' W x = W x := by
  unfold RunData.V' valueEx
  have : (r.fs1 W).lookup x = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    have hk : p.1 ∈ r.outs := by rw [← ok.h1 W]; exact List.mem_map_of_mem hp
    have := List.all_eq_true.mp hout _ hk
    simp only [decide_eq_true_eq] at this
    have hne : x ≠ p.1 := by omega
    simpa using hne
  rw [this]
  rfl

private theorem widenBias_has {d v : Value} (h : Bf16 v) :
    (Kd.s .fl).Has (Ref.Vals.okVal d (Gen.widenBias v)) := by
  obtain ⟨r, hr⟩ := h
  have he : Gen.widenBias v = .ok (erealValue .f32 (r : EReal)) := by
    simp only [Gen.widenBias, hr]
  rw [he]
  change (Kd.s .fl).Has (erealValue .f32 (r : EReal))
  rw [erealValue_coe]
  exact has_float_fl r

private theorem biasFma_has {a b c : Value} (ha : (Kd.pr .fl).Has a) (hb : (Kd.pr .fl).Has b)
    (hc : (Kd.pr .fl).Has c) :
    (Kd.pr .fl).Has (Ref.Vals.okVal (.bits 64 0) (Gen.biasFma a b c)) := by
  exact fma2_has ha hb hc

/-- The pairs the bias run writes are pairs of numbers. -/
theorem a_has (V : Nat → Value) (h : W1In V) :
    ∀ p ∈ Gen.w1a_facts6 V, 2447 ≤ p.1 → p.1 < 2479 → (Kd.pr .fl).Has p.2 := by
  intro p hp
  simp only [Gen.w1a_facts6, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals first
    | (intro h1 h2; dsimp only at h1 h2; exfalso; omega)
    | (intro _ _; dsimp only; repeat' first
        | (apply h.score <;> omega)
        | exact h.step
        | (apply (h.bias _ _ _).1 <;> omega)
        | (apply (h.bias _ _ _).2 <;> omega)
        | apply biasFma_has | apply join_fl_has | apply widenBias_has)

private theorem maskScore_has {x p : Value} (h : (Kd.s .fl).Has x) :
    (Kd.s .ni).Has (Gen.valOrZero (Gen.maskScore x p)) := by
  have hx : (Kd.s .ni).Has x := SK.mono (a := .fl) (b := .ni) (by decide) h
  have hz : (Kd.s .ni).Has (.bits 32 0) := SK.mono (a := .fl) (b := .ni) (by decide) zero_has
  cases p <;> try exact hz
  rename_i keep
  cases keep
  · exact Or.inr rfl
  · have hb := (SK.clean (k := .ni) (v := x) hx).1
    simpa [Gen.maskScore, pure, Except.pure, Ref.Vals.okVal, hb] using hx

/-- The pairs the mask run writes are pairs of numbers or `-inf`. -/
theorem c_has (V : Nat → Value) (hs : ∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .fl).Has (V r)) :
    ∀ p ∈ Gen.w1c_facts5 V, 2447 ≤ p.1 → p.1 < 2479 → (Kd.pr .ni).Has p.2 := by
  intro p hp
  simp only [Gen.w1c_facts5, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (rcases hp with rfl | hp)
  all_goals
    intro _ _
    dsimp only
    repeat' first
      | apply join_ni_has | apply maskScore_has | apply split1_has | apply split2_has
      | (apply hs <;> omega)

private theorem scoreMax2_has {a b d : Value} (ha : (Kd.s .ni).Has a) (hb : (Kd.s .ni).Has b) :
    (Kd.s .ni).Has (Ref.Vals.okVal d (Ref.Vals.maxE [a, b])) := by
  exact max2_has ha hb

private theorem scoreMax3_has {a b c d : Value}
    (ha : (Kd.s .ni).Has a) (hb : (Kd.s .ni).Has b) (hc : (Kd.s .ni).Has c) :
    (Kd.s .ni).Has (Ref.Vals.okVal d (Ref.Vals.maxE [a, b, c])) := by
  exact max3_has ha hb hc

/-- The maximum run of pairs of numbers or `-inf` gives a number or `-inf`. -/
theorem m_has (W : Nat → Value) (h : ∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .ni).Has (W r)) :
    (Kd.s .ni).Has (runM.V' W 1520) := by
  show (Kd.s .ni).Has (Gen.w1m_v1837 W)
  repeat' first
    | (apply h <;> omega)
    | apply split1_has | apply split2_has | apply scoreMax3_has | apply scoreMax2_has

theorem a_range (V : Nat → Value) (h : W1In V) :
    ∀ x, 2447 ≤ x → x < 2479 → (Kd.pr .fl).Has (runA.V' V x) := fun x h1 h2 =>
  V'_has runA (fun p hp hx => a_has V h p hp (hx ▸ h1) (hx ▸ h2)) (h.score x h1 h2)

theorem c_range (V : Nat → Value) (hs : ∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .fl).Has (V r)) :
    ∀ x, 2447 ≤ x → x < 2479 → (Kd.pr .ni).Has (runC.V' V x) := fun x h1 h2 =>
  V'_has runC (fun p hp hx => c_has V hs p hp (hx ▸ h1) (hx ▸ h2)) (pr_mono (hs x h1 h2))

/-- **The registers the last run starts from are pairs of numbers or `-inf`**, on every path. -/
theorem w1_file (V : Nat → Value) (h : W1In V) :
    ∃ W, (∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .ni).Has (W r)) ∧ vFin V = runM.V' W := by
  have oP1 : runP.outs.all (fun k => decide (k < 1916 ∨ 1948 ≤ k)) = true := by decide +kernel
  have oP2 : runP.outs.all (fun k => decide (k < 1960 ∨ 1961 ≤ k)) = true := by decide +kernel
  have oP3 : runP.outs.all (fun k => decide (k < 2447 ∨ 2479 ≤ k)) = true := by decide +kernel
  have oB : runB.outs.all (fun k => decide (k < 2447 ∨ 2479 ≤ k)) = true := by decide +kernel
  have oT : runT.outs.all (fun k => decide (k < 2447 ∨ 2479 ≤ k)) = true := by decide +kernel
  have hP : W1In (vP V) :=
    { bias := fun x h1 h2 => by
        unfold vP; rw [V'_pass runP runP_ok oP1 V h1 h2]; exact h.bias x h1 h2
      score := fun x h1 h2 => by
        unfold vP; rw [V'_pass runP runP_ok oP3 V h1 h2]; exact h.score x h1 h2
      step := by
        unfold vP; rw [V'_pass runP runP_ok oP2 V (x := 1960) (by omega) (by omega)]
        exact h.step }
  have hA := a_range (vP V) hP
  by_cases h96 : pick96 V = true
  · exact ⟨vP V, fun x h1 h2 => pr_mono (hP.score x h1 h2), by funext r; simp [vFin, h96, vS]⟩
  by_cases h97 : pick97 V = true
  · refine ⟨runT.V' (vA V), fun x h1 h2 => pr_mono ?_, by funext r; simp [vFin, h96, h97, vU]⟩
    rw [V'_pass runT runT_ok oT _ h1 h2]; exact hA x h1 h2
  · refine ⟨runT.V' (runC.V' (runB.V' (vA V))), fun x h1 h2 => ?_,
      by funext r; simp [vFin, h96, h97, vM]⟩
    rw [V'_pass runT runT_ok oT _ h1 h2]
    exact c_range _ (fun y g1 g2 => by
      rw [V'_pass runB runB_ok oB _ g1 g2]; exact hA y g1 g2) x h1 h2

/-- **The word the first window sends is a number or `-inf`**, on every path. -/
theorem w1_ni (V : Nat → Value) (h : W1In V) : (Kd.s .ni).Has (vFin V 1520) := by
  obtain ⟨W, hW, e⟩ := w1_file V h
  rw [e]
  exact m_has W hW

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
