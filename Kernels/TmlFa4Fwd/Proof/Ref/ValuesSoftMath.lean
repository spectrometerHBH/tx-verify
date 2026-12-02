-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Lemmas.V5.Cert.TypedRun
public import Lemmas.V5.Core.Values
import Tactics.KernelRfl
import Tactics.PccClose
import Mathlib.Tactic.Ring

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Assumption
noncomputable section
theorem add2E_pp {va vb : Value} {a b c d : ℝ}
    (ha : pairRead va = some (.ok ((a : EReal), (b : EReal))))
    (hb : pairRead vb = some (.ok ((c : EReal), (d : EReal)))) :
    add2E va vb = .ok (.pair (.float .f32 (a + c)) (.float .f32 (b + d))) := by
  unfold add2E
  simp only [idealAdd2, ha, hb, bindRead, addEReal, EReal.coe_ne_top, EReal.coe_ne_bot,
    false_and, or_self, ↓reduceIte, ← EReal.coe_add, erealValue_coe, pure, Except.pure]
theorem joinValue_fl (a : ℝ) (v : Value) :
    joinValue (.float .f32 a) v = .pair (.float .f32 a) v := by
  cases v <;> rfl
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section
theorem negS_eq (p : Params) : negS p = .float .f32 (-abiFloat p.scaleLog2Bits) := by
  simp [negS, scl, abiFloat]
end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Assumption
noncomputable section
/-- The extended real of a Bias half: its value, or `-∞` for the masked pattern. -/
@[expose] def ev (b : Bool) (r : ℝ) : EReal := if b then (r : EReal) else ⊥
theorem erealValue_bot' : erealValue .f32 ⊥ = .bits 32 (BitVec.ofNat 64 0xFF800000) := by
  unfold erealValue; simp only [bot_ne_top, ↓reduceIte]; rfl
theorem widenE_hv (b : Bool) (r : ℝ) :
    widenE (Softmax.hv16 b r) = .ok (erealValue .f32 (ev b r)) := by
  cases b
  · have hc : classify .bf16 (.bits 16 (BitVec.ofNat 64 0xFF80)) = .ok (.inf true) :=
      classify_bits (fmt := .bf16) (by decide) (by decide)
    unfold widenE
    simp only [Softmax.hv16, Bool.false_eq_true, ↓reduceIte, finiteVal, readEReal, hc,
      readEReal.ofDatum, bindRead, pure, Except.pure, ev, coreWiden, bind, Except.bind]
    simp only [or_true, ↓reduceIte, erealValue_bot']
    rfl
  · unfold widenE
    simp [Softmax.hv16, ev, finiteVal, readEReal, bindRead, erealValue, EReal.coe_ne_top,
      EReal.coe_ne_bot, pure, Except.pure, Except.map]
theorem erealValue_ev (b : Bool) (r : ℝ) :
    erealValue .f32 (ev b r) =
      if b then .float .f32 r else .bits 32 (BitVec.ofNat 64 0xFF800000) := by
  cases b
  · simp only [ev, Bool.false_eq_true, ↓reduceIte, erealValue_bot']
  · simp [ev, erealValue, EReal.coe_ne_top, EReal.coe_ne_bot]
theorem fma2E_ev {va vb vc : Value} {x0 x1 ib s0 s1 : EReal} {ibr r0 r1 : ℝ}
    (ha : pairRead va = some (.ok (x0, x1))) (hb : pairRead vb = some (.ok (ib, ib)))
    (hc : pairRead vc = some (.ok (s0, s1))) (hib : ib = (ibr : EReal)) (h0 : ibr ≠ 0)
    (hs0 : s0 = (r0 : EReal)) (hs1 : s1 = (r1 : EReal)) :
    fma2E va vb vc = .ok (.pair (erealValue .f32 (x0 * ib + s0))
      (erealValue .f32 (x1 * ib + s1))) := by
  subst hib hs0 hs1
  have hm : ∀ x : EReal, mulEReal x (ibr : EReal) = some (x * ibr) := by
    intro x
    simp [mulEReal, h0, EReal.coe_ne_top, EReal.coe_ne_bot]
  have ha' : ∀ y : EReal, ∀ r : ℝ, addEReal y (r : EReal) = some (y + r) := by
    intro y r
    simp [addEReal, EReal.coe_ne_top, EReal.coe_ne_bot]
  unfold fma2E
  simp only [idealFma2, ha, hb, hc, bindRead, hm, Option.bind_some, ha', pure, Except.pure]
theorem split_pair (a b : Value) : splitValue 64 (.pair a b) = (a, b) := rfl
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
namespace PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX PTX.Assumption
noncomputable section
/-- A 32-bit word holding a finite pattern reads as its number. -/
theorem readEReal_word {bits : Nat} {s : ℚ} (hb : bits < 2 ^ 32) (hd : f32Value bits = some s) :
    readEReal .f32 (.bits 32 (truncBits 32 (BitVec.ofNat 64 bits))) =
      some (.ok ((s : ℝ) : EReal)) := by
  have ht : truncBits 32 (BitVec.ofNat 64 bits) = BitVec.ofNat 64 bits := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat]
    omega
  rw [ht]
  simp only [f32Value, FloatFmt.decode, Option.bind_eq_some_iff] at hd
  obtain ⟨x, hx, hn⟩ := hd
  have hc : classify .f32 (.bits 32 (BitVec.ofNat 64 bits)) = .ok x :=
    classify_bits (fmt := .f32) (by omega) hx
  cases x <;> simp only [FVal.num, Option.some.injEq, reduceCtorEq] at hn
  · subst hn
    simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure, Rat.cast_zero,
      EReal.coe_zero]
  · subst hn
    simp only [readEReal, hc, readEReal.ofDatum, pure, Except.pure]
theorem orshl_toNat {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x ||| y <<< 32).toNat = x.toNat + y.toNat * 2 ^ 32 := by
  have hand : x &&& y <<< 32 = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases h : i < 32
    · simp [h]
    · have : x.getLsbD i = false := by
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [this]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : y.toNat * 2 ^ 32 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
/-- Splitting a joined pair of 32-bit words. -/
theorem split_join_w32 {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    splitValue 64 (joinValue (.bits 32 x) (.bits 32 y)) = (.bits 32 x, .bits 32 y) := by
  simp only [joinValue, and_self, show 2 * 32 ≤ 64 by omega, ↓reduceIte, splitValue,
    Nat.reduceDiv, Nat.reduceMul, Prod.mk.injEq, Value.bits.injEq, true_and]
  constructor
  · simp only [truncBits]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, orshl_toNat hx hy]
    omega
  · simp only [truncBits]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, orshl_toNat hx hy]
    omega
/-- The pair of a scale word read as two numbers. -/
theorem pairRead_word {bits : Nat} {s : ℚ} (hb : bits < 2 ^ 32) (hd : f32Value bits = some s) :
    pairRead (joinValue (.bits 32 (truncBits 32 (BitVec.ofNat 64 bits)))
      (.bits 32 (truncBits 32 (BitVec.ofNat 64 bits)))) =
      some (.ok (((s : ℝ) : EReal), ((s : ℝ) : EReal))) := by
  have hl : (truncBits 32 (BitVec.ofNat 64 bits)).toNat < 2 ^ 32 := by
    simp only [truncBits, BitVec.toNat_ofNat]; omega
  simp only [pairRead, split_join_w32 hl hl, readEReal_word hb hd, pure, Except.pure]
end
end PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
/-- **The scale words of `Pre`**: both are finite positive patterns below `2 ^ 32`, whose numbers
are `abiFloat` of their bits. -/
theorem scales_of {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    p.scaleLog2Bits < 2 ^ 32 ∧ p.invScaleBits < 2 ^ 32 ∧
      (∃ s : ℚ, f32Value p.scaleLog2Bits = some s ∧ abiFloat p.scaleLog2Bits = s ∧ 0 < s) ∧
      (∃ t : ℚ, f32Value p.invScaleBits = some t ∧ abiFloat p.invScaleBits = t ∧ 0 < t) := by
  obtain ⟨s, t, hs, ht, hs0, ht0⟩ := hp.scales
  have h1 := (hp.values (12, p.scaleLog2Bits) (by simp [Params.scalarWords])).1
  have h2 := (hp.values (14, p.invScaleBits) (by simp [Params.scalarWords])).1
  exact ⟨h1, h2, ⟨s, hs, by simp [abiFloat, hs], hs0⟩, ⟨t, ht, by simp [abiFloat, ht], ht0⟩⟩
/-- The scale word `σ` (`scaleLog2Bits`) as the data tables hold it. -/
theorem scale_word {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    readEReal .f32 (w32 (paramW p.scaleLog2Bits)) =
      some (.ok ((abiFloat p.scaleLog2Bits : ℝ) : EReal)) ∧ 0 < abiFloat p.scaleLog2Bits := by
  obtain ⟨h1, -, ⟨s, hs, hsa, hs0⟩, -⟩ := scales_of hp
  rw [hsa]
  exact ⟨readEReal_word h1 hs, by exact_mod_cast hs0⟩
/-- The pair of scale words `(σ, σ)` (register 8692 and the joined 7132 pair). -/
theorem scale_pairF {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    pairRead (joinValue (w32 (paramW p.scaleLog2Bits))
      (w32 (paramW p.scaleLog2Bits))) =
      some (.ok (((abiFloat p.scaleLog2Bits : ℝ) : EReal),
        ((abiFloat p.scaleLog2Bits : ℝ) : EReal))) := by
  obtain ⟨h1, -, ⟨s, hs, hsa, -⟩, -⟩ := scales_of hp
  rw [hsa]
  exact pairRead_word h1 hs
/-- The pair of inverse-scale words `(ι, ι)` (register 7896). -/
theorem invScale_pair {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    pairRead (joinValue (w32 (paramW p.invScaleBits))
      (w32 (paramW p.invScaleBits))) =
      some (.ok (((abiFloat p.invScaleBits : ℝ) : EReal),
        ((abiFloat p.invScaleBits : ℝ) : EReal))) ∧
      0 < abiFloat p.invScaleBits := by
  obtain ⟨-, h2, -, ⟨t, ht, hta, ht0⟩⟩ := scales_of hp
  rw [hta]
  exact ⟨pairRead_word h2 ht, by exact_mod_cast ht0⟩
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.Assumption PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
noncomputable section
set_option maxRecDepth 100000
/-- `neg.f32` of the scale word is the negated scale (the Core rule). -/
theorem negE_scale {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    negE (w32 (paramW p.scaleLog2Bits)) = .ok (negS p) := by
  obtain ⟨s, -, hs, -, hs0, -⟩ := hp.scales
  have h32 := (hp.values (12, p.scaleLog2Bits) (by simp [Params.scalarWords])).1
  have hcl : classify .f32 (.bits 32 (truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits))) =
      .ok (FVal.fin s) := by
    have hx : (truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits)).toNat = p.scaleLog2Bits := by
      simp only [truncBits, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : p.scaleLog2Bits < 2 ^ 64), Nat.mod_eq_of_lt h32,
        Nat.mod_eq_of_lt (by omega : p.scaleLog2Bits < 2 ^ 64)]
    have hs' := hs
    rw [← hx] at hs'
    simp only [f32Value, FloatFmt.decode, Option.bind_eq_some_iff] at hs'
    obtain ⟨w, hw, hn⟩ := hs'
    have hb : (Value.bits 32 (truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits))).bytes =
      FloatFmt.f32.bytes := rfl
    cases w with
    | zero _ =>
      simp only [FVal.num, Option.some.injEq] at hn; subst hn; exact absurd hs0 (lt_irrefl 0)
    | fin q =>
      simp only [FVal.num, Option.some.injEq] at hn
      subst hn
      simp [classify, Value.bitPattern, hb, hw, pure, Except.pure]
    | inf _ => simp [FVal.num] at hn
    | nan _ => simp [FVal.num] at hn
  have hneg : negS p = .float .f32 ((-s : ℚ) : ℝ) := by simp [negS, scl, hs]
  rw [hneg]
  simp [negE, coreFloat, floatLane, hcl, FloatInstr.lane, FloatInstr.rule, FloatInstr.ieee,
    FloatInstr.flushIn, FVal.negate, FVal.toValue, bind, Except.bind, pure, Except.pure]
end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S10
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step PTX.Kernels.TmlFa4Fwd.Proof.SoftOps
open PTX.Assumption
noncomputable section
variable {L : Launch} {g : Nat}
theorem lookup_const {tg : VTag} {r : Nat} : ∀ {l : List Nat}, r ∈ l →
    (l.map (·, tg)).lookup r = some tg
  | a :: l, h => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases hb : r = a
    · simp [hb]
    · have : (r == a) = false := by simpa using hb
      rw [this]
      exact lookup_const (List.mem_of_ne_of_mem hb h)
end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data.S10
