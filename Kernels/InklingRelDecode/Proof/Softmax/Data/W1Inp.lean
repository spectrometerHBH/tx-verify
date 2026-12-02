-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Step.OutRun
import Mathlib.Tactic.IntervalCases
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
public import Kernels.InklingRelDecode.Proof.Softmax.Data.ExponentTail
public import Kernels.InklingRelDecode.Proof.Softmax.Data.WindowValues

/-! ## Softmax.Data.W1Inp -/

section

public section

/-! # What the first window reads, from the words of the value state

A value state is *typed* (`VTyp`) when the bias words it holds are `bf16` payloads or the default
zero and the scores the load returned are numbers. Then at the wait of the score load the facts the
first window reads (`w1V`) are numbers: the packs have `bf16` halves, the pairs of scores are pairs
of numbers, and register 1960 is the pair of `1 / scale` (`W1In`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (lookupD)
open PTX.V5.Core (b32)
open PTX PTX.Proof Control PTX.Assumption

noncomputable section

/-- A bias word: a `bf16` payload, or the 16-bit zero of a block with no bias. -/
@[expose] def Bw (x : Value) : Prop := (∃ r : ℝ, x = .float .bf16 r) ∨ x = dflt

/-- **A typed value state**: its bias words are `Bw`, its scores numbers. -/
structure VTyp (v : Vals) : Prop where
  cur : ∀ j, Bw (v.cur j)
  ld : ∀ j, Bw (v.ld j)
  s : ∀ x ∈ v.s, SK.fl.Has x

theorem bw_bf16 {x : Value} (h : Bw x) : Bf16 x := by
  rcases h with ⟨r, rfl⟩ | rfl
  · exact ⟨r, by simp [readEReal, pure, Except.pure]⟩
  · have hz := classify_bits (fmt := .bf16) (n := 0) (x := .zero false) (by decide) (by decide)
    change classify .bf16 (.bits 16 (BitVec.ofNat 64 0)) = .ok (.zero false) at hz
    exact ⟨0, by
      change readEReal.ofDatum (classify .bf16 (.bits 16 (BitVec.ofNat 64 0))) = _
      rw [hz]; rfl⟩

theorem bw_bytes {x : Value} (h : Bw x) : x.bytes = 2 := by
  rcases h with ⟨r, rfl⟩ | rfl <;> rfl

/-- **The pack of two bias words splits back into them.** -/
theorem packV_split {x y : Value} (hx : Bw x) (hy : Bw y) : splitValue 32 (packV x y) = (x, y) := by
  have e : packV x y = joinValue x y := by
    simp [packV, pack32E, bw_bytes hx, bw_bytes hy, Ref.Vals.okVal]
  rw [e]
  rcases hx with ⟨r, rfl⟩ | rfl <;> rcases hy with ⟨s, rfl⟩ | rfl
  · rfl
  · rfl
  · rfl
  · decide

theorem packV_bf16 {x y : Value} (hx : Bw x) (hy : Bw y) : Bf16Pair (packV x y) := by
  unfold Bf16Pair
  rw [packV_split hx hy]
  exact ⟨bw_bf16 hx, bw_bf16 hy⟩

theorem getD_has {P : Value → Prop} {l : List Value} {d : Value} (h : ∀ x ∈ l, P x) (hd : P d)
    (i : Nat) : P (l.getD i d) := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact hd

theorem lookup_of_mem {F : List (Nat × Value)} {r : Nat} {v : Value}
    (hn : (F.map Prod.fst).count r = 1) (h : (r, v) ∈ F) : F.lookup r = some v := by
  induction F with
  | nil => simp at h
  | cons p F ih =>
    by_cases hr : p.1 = r
    · have h0 : (F.map Prod.fst).count r = 0 := by
        rw [List.map_cons, List.count_cons] at hn; simp [hr] at hn; omega
      rcases List.mem_cons.mp h with h | h'
      · subst h; simp [List.lookup]
      · have hm : r ∈ F.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) h'
        exact absurd (List.count_pos_iff.mpr hm) (by omega)
    · have hb : (r == p.1) = false := beq_false_of_ne (fun h => hr h.symm)
      have hn' : (F.map Prod.fst).count r = 1 := by
        rw [List.map_cons, List.count_cons, show (p.1 == r) = false by simpa using hr] at hn
        simpa using hn
      rcases List.mem_cons.mp h with h | h'
      · exact absurd (congrArg Prod.fst h).symm hr
      · simp only [List.lookup, hb]
        exact ih hn' h'

theorem lookupD_mem {F : List (Nat × Value)} {r : Nat} {v : Value}
    (hn : (F.map Prod.fst).count r = 1) (h : (r, v) ∈ F) : lookupD F r = v := by
  simp [lookupD, lookup_of_mem hn h]

variable {e : Entry} {L : Launch} {g : Nat}

theorem kBase_once : (List.range' 1916 32 ++ List.range' 2447 32 ++ [1960]).all
    (fun r => kBase.count r == 1) = true := by decide +kernel

/-- The facts of the wait of the score load, as a state of it. -/
abbrev atWait (d : D) : D := ⟨{d.c with site := .waitLd}, d.v⟩

theorem base_once (d : D) {r : Nat} (h : r ∈ List.range' 1916 32 ++ List.range' 2447 32 ++ [1960]) :
    ((baseF e L g (atWait d)).map Prod.fst).count r = 1 := by
  rw [w1_keys (e := e) (L := L) (g := g) (d := atWait d) rfl]
  simpa using List.all_eq_true.mp kBase_once r h

theorem pack_mem (d : D) {r : Nat} (h1 : 1916 ≤ r) (h2 : r < 1948) :
    (r, packV (d.v.cur (2 * (r - 1916))) (d.v.cur (2 * (r - 1916) + 1))) ∈
      baseF e L g (atWait d) := by
  have : r = 1916 + (r - 1916) := by omega
  have hm : (r, packV (d.v.cur (2 * (r - 1916))) (d.v.cur (2 * (r - 1916) + 1))) ∈
      packF d.v.cur := by
    simp only [packF, List.mem_map, List.mem_range]
    exact ⟨r - 1916, by omega, by rw [← this]⟩
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ (show _ ∈ packF d.v.cur from hm)))))

theorem score_mem (d : D) {r : Nat} (h1 : 2447 ≤ r) (h2 : r < 2479) :
    (r, joinValue (d.v.s.getD (2 * (r - 2447)) (b32 0)) (d.v.s.getD (2 * (r - 2447) + 1) (b32 0))) ∈
      baseF e L g (atWait d) := by
  have : r = 2447 + (r - 2447) := by omega
  have hm : (r, joinValue (d.v.s.getD (2 * (r - 2447)) (b32 0))
      (d.v.s.getD (2 * (r - 2447) + 1) (b32 0))) ∈ pF (atWait d) := by
    simp only [pF, spF, ite_true, List.mem_map, List.mem_range]
    exact ⟨r - 2447, by omega, by rw [← this]⟩
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_left _ hm)))

theorem step_mem (d : D) :
    (1960, derV e L g 1960) ∈ baseF e L g (atWait d) := by
  have hm : (1960, derV e L g 1960) ∈ derF e L g (atWait d).c.site := by
    simp only [derF, RegisterFacts.factsFrom, keysC, List.mem_map, List.mem_append]
    exact ⟨1960, by simp, rfl⟩
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hm))

/-- **The facts the first window reads are numbers**, for a typed value state. -/
theorem w1_in {Q : Params} {m : Mem0} (hp : Pre Q L m) {d : D} (hv : VTyp d.v) :
    W1In (w1V e L g d) := by
  refine ⟨fun r h1 h2 => ?_, fun r h1 h2 => ?_, ?_⟩
  · rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (pack_mem (canon d) h1 h2)]
    exact packV_bf16 (hv.cur _) (hv.cur _)
  · rw [w1V, lookupD_mem (base_once (canon d) (by simp; omega)) (score_mem (canon d) h1 h2)]
    exact join_fl_has (getD_has hv.s zero_has _) (getD_has hv.s zero_has _)
  · have hs := scaleVal_float (L := L) hp
    have h0 : Q.scale ≠ 0 := hp.scalePos.ne'
    rw [w1V, lookupD_mem (base_once (canon d) (by simp)) (step_mem (canon d)), derV_1960 hs h0]
    exact join_fl_has (has_float_fl _) (has_float_fl _)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.ExpTyped -/

section

public section

/-! # The exponent window's inputs are typed

The registers the exponent window reads are typed (`ExpIn`) when the value state is: the running
maximum and the round's maximum are numbers or `-inf`, the bias words and the scores are numbers.
The maximum used is a number, the scale positive, and the rescale test (`p168`) fails when the
running maximum is `-inf`, so a maximum that passes the test is a number. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open Ref.Vals (mulE setpE subE)
open PTX.V5.Step (readEReal_of_valFloat)
open PTX.V5.Core (b32)
open PTX PTX.Proof PTX.Assumption PTX.Kernels.InklingRelDecode

set_option maxRecDepth 100000
noncomputable section

theorem f32Value_m8 : f32Value 3238002688 = some (-8) := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  norm_num

/-- The threshold of the rescale test reads as `-8`. -/
theorem read_m8 : readEReal .f32 (.bits 32 (BitVec.ofNat 64 3238002688)) =
    some (.ok (((-8 : ℝ)) : EReal)) := by
  have := V5.Core.valFloat_b32 f32Value_m8 (by norm_num)
  have h2 := readEReal_of_valFloat (by simpa [b32] using this)
  simpa [b32] using h2

/-- **The rescale test fails when the running maximum is `-inf`.** -/
theorem alpha_pm_false {c mx : Value} (hc : (Kd.s .pw).Has c) (hmx : (Kd.s .ni).Has mx) :
    Ref.Vals.predOf (Lib.alphaVal c (b32 4286578688) mx 168) = false := by
  have hs := sel_mx_has hmx
  simp [Lib.alphaVal, Function.update, Lib.alphaIn, Ref.Vals.opndVal]
  generalize (if Ref.Vals.predOf
      (.pred (Ref.Vals.okPred (setpE (.ord .eq) false mx (.bits 32 4286578688)))) = true
    then Value.bits 32 0 else mx) = s at hs ⊢
  obtain ⟨-, r, hr⟩ := hs
  have e1 : subE false (b32 4286578688) s = .ok (erealValue .f32 ⊥) :=
    Lib.subE_reads (x := ⊥) (y := r) V5.Core.readEReal_negInf hr
      (by rw [← EReal.coe_neg]; exact V5.Step.addEReal_bot_coe _)
  obtain ⟨-, q, hq, hqr⟩ := hc
  have e2 : mulE false c (erealValue .f32 ⊥) = .ok (erealValue .f32 ⊥) :=
    Lib.mulE_reads hqr (by rw [V5.Step.erealValue_bot]; exact V5.Core.readEReal_negInf)
      (Proof.mulEReal_coe_bot_pos hq)
  have e3 := Lib.setpE_reads (c := .ord .ge) (fz := false) (cmp := .ge) (Or.inl rfl)
    (va := erealValue .f32 ⊥)
    (by rw [V5.Step.erealValue_bot]; exact V5.Core.readEReal_negInf) read_m8
  rw [Lib.okVal_ok e1, Lib.okVal_ok e2]
  simp only [e3]
  simp [Ref.Vals.okPred, Ref.Vals.predOf, erealCompare]

/-- **A running maximum that passes the rescale test is a number.** -/
theorem alpha_pm {c m mx : Value} (hc : (Kd.s .pw).Has c) (hm : (Kd.s .ni).Has m)
    (hmx : (Kd.s .ni).Has mx) (h : Ref.Vals.predOf (Lib.alphaVal c m mx 168) = true) :
    (Kd.s .fl).Has m := by
  rcases hm with hf | rfl
  · exact hf
  · have hn := alpha_pm_false hc hmx
    change Ref.Vals.predOf (Lib.alphaVal c V5.Core.negInf32 mx 168) = false at hn
    rw [hn] at h
    exact absurd h (by decide)

/-- **The maximum the rescale run uses is a number.** -/
theorem alpha_mu {c m mx : Value} (hmx : (Kd.s .ni).Has mx) :
    (Kd.s .fl).Has (Lib.alphaVal c m mx 1523) := by
  have hs := sel_mx_has hmx
  simp [Lib.alphaVal, Function.update, Lib.alphaIn, Ref.Vals.opndVal]
  exact hs

/-- The words of the last run are numbers or `-inf`. -/
theorem m_facts_has (W : Nat → Value)
    (h : ∀ r, 2447 ≤ r → r < 2479 → (Kd.pr .ni).Has (W r)) :
    ∀ p ∈ runM.fs1 W, (Kd.s .ni).Has p.2 := by
  intro p hp
  simp only [runM, Gen.w1m_facts3, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' rcases hp with rfl | hp
  all_goals dsimp only
  all_goals repeat' first
    | (apply h <;> omega)
    | apply split1_has | apply split2_has | exact m_has W h

theorem scoreRegs_runM : ∀ r ∈ scoreRegs, r ∈ runM.outs := by decide +kernel

/-- **The 64 masked scores are numbers or `-inf`.** -/
theorem w1_scores (V : Nat → Value) (h : W1In V) : ∀ r ∈ scoreRegs, (Kd.s .ni).Has (vFin V r) := by
  obtain ⟨W, hW, e⟩ := w1_file V h
  intro r hr
  rw [e]
  exact V'_out runM runM_ok (P := fun _ => (Kd.s .ni).Has) (m_facts_has W hW) (scoreRegs_runM r hr)

theorem scoreRegs_cls : ∀ r ∈ scoreRegs,
    ¬(r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) ∧ r ≠ 499 := by decide +kernel

variable {e : Control.Entry} {L : Launch} {g : Nat}

/-- **The registers the exponent window reads are typed** when the scores it reads are. -/
theorem xV_expIn_s {Q : Params} {m : Mem0} (hp : Pre Q L m) {d : D}
    (hs : ∀ r ∈ scoreRegs, (Kd.s .ni).Has (xV e L g d r))
    (hm : (Kd.s .ni).Has (m0 d)) (hmx : (Kd.s .ni).Has d.v.mx) : ExpIn (xV e L g d) := by
  have hsc := scaleW_has hp
  have hx : ∀ r, (r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) → xV e L g d r =
      Lib.alphaVal (scaleW L) (m0 d) d.v.mx r := fun r h => by simp [xV, h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hx 1914 (by simp), alphaVal_m]
    exact hm
  · rw [hx 1523 (by simp)]
    exact alpha_mu hmx
  · intro h
    rw [hx 168 (by simp)] at h
    rw [hx 1914 (by simp), alphaVal_m]
    exact alpha_pm hsc hm hmx h
  · rw [hx 498 (by simp), alphaVal_c]
    exact hsc
  · have e499 : xV e L g d 499 = derV e L g 499 := by simp [xV]
    rw [e499, derV_499 (scaleVal_float hp)]
    exact has_float_fl _
  · exact hs

/-- **The registers the exponent window reads are typed** at a state whose words are. -/
theorem xV_expIn {Q : Params} {m : Mem0} (hp : Pre Q L m) {d : D} (hv : VTyp d.v)
    (hm : (Kd.s .ni).Has (m0 d)) (hmx : (Kd.s .ni).Has d.v.mx) : ExpIn (xV e L g d) := by
  refine xV_expIn_s hp (fun r hr => ?_) hm hmx
  obtain ⟨h1, h2⟩ := scoreRegs_cls r hr
  simp only [xV, h1, h2]
  exact w1_scores _ (w1_in hp hv) r hr

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.NiStep -/

section

public section

/-! # The running maxima of the value state are numbers or `-inf`

The running maximum, the round's new maximum and the maximum before the last update are numbers or
`-inf` (`NiVals`) at the first state, and the step of the machine keeps them when the words of the
shuffle of pc 1838 are. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control PTX.Assumption

noncomputable section

/-- **The maxima of a value state are numbers or `-inf`.** -/
structure NiVals (v : Vals) : Prop where
  m : (Kd.s .ni).Has v.m
  mx : (Kd.s .ni).Has v.mx
  mp : (Kd.s .ni).Has v.mp

theorem ni_init : NiVals ({} : Vals) :=
  ⟨init_has, SK.mono (a := .fl) (b := .ni) (by decide) zero_has, init_has⟩

/-- **The step keeps the maxima numbers**, given the words of the shuffle of pc 1838. -/
theorem ni_step {L : Launch} {d : D} {ev : Event} {s : Site} (hv : NiVals d.v)
    (h5 : d.c.site = .shfl5 → ∀ m a b c r ok, ev.kind = .shfl m a b c r ok →
      (Kd.s .ni).Has a ∧ (Kd.s .ni).Has r) : NiVals (record L d ev s) := by
  obtain ⟨hm, hmx, hmp⟩ := hv
  unfold record
  split
  · rename_i _ _ _ _ _ _ _ _ hs hk
    have h := h5 hs _ _ _ _ _ _ hk
    exact ⟨hm, mxWord_has hm h.1 h.2, hmp⟩
  all_goals (try dsimp only)
  all_goals (try split)
  all_goals first
    | exact ⟨hm, hmx, hmp⟩
    | exact ⟨init_has, hmx, hmp⟩
    | exact ⟨mNext_has hm hmx, hmx, hm⟩

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.VTypStep -/

section

public section

/-! # A typed value state stays typed

The step of the value machine keeps the typing of its words (`VTyp`) when the bias word a load
returns is a bias word and the scores the score load returns are numbers. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

noncomputable section

theorem bw_dflt : Bw dflt := Or.inr rfl

theorem bw_update {f : Nat → Value} (hf : ∀ j, Bw (f j)) {i : Nat} {x : Value} (hx : Bw x)
    (j : Nat) : Bw (Function.update f i x j) := by
  by_cases h : j = i
  · subst h; simpa using hx
  · simpa [Function.update, h] using hf j

/-- **The step keeps the words typed**, given the events that load words. -/
theorem vtyp_step {L : Launch} {d : D} {ev : Event} {s : Site} (hv : VTyp d.v)
    (hb : (∃ j, d.c.site = .pre j ∨ d.c.site = .nxt j) → ∀ a bs, ev.kind = .rd a bs →
      Bw (Lib.loadWord bs))
    (hs : d.c.site = .ldS → ∀ a vals sh, ev.kind = .tc (.ld a vals sh) → ∀ x ∈ vals,
      SK.fl.Has x) : VTyp (record L d ev s) := by
  obtain ⟨hc, hl, hsc⟩ := hv
  unfold record
  split
  all_goals (try dsimp only)
  all_goals (try split)
  all_goals first
    | exact ⟨hc, hl, hsc⟩
    | exact ⟨fun _ => bw_dflt, fun _ => bw_dflt, hsc⟩
    | exact ⟨hc, fun _ => bw_dflt, hsc⟩
    | exact ⟨hl, fun _ => bw_dflt, hsc⟩
    | exact ⟨hc, hl, hs ‹_› _ _ _ ‹_›⟩
    | (have hw := hb ⟨_, .inl ‹d.c.site = _›⟩ _ _ ‹_›
       first
        | exact ⟨bw_update hl hw, fun _ => bw_dflt, hsc⟩
        | exact ⟨hc, bw_update hl hw, hsc⟩)
    | (have hw := hb ⟨_, .inr ‹d.c.site = _›⟩ _ _ ‹_›
       exact ⟨hc, bw_update hl hw, hsc⟩)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.WordsTy -/

section

public section

/-! # The types of the bias words along their paths

The table of the bias words (`WordsTab`) at the level of types: at every position of a path the
registers it lists hold a half (a word of two halves for the packs). The local steps keep this
without the table's values, so it holds at every state a lane reaches from the state after an
event that has it, not only at the first stop. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PhaseFacts (evAtB inIvs noBrx no_tau_evAt pcsOf pcsOf_contains tabAt tabScan_at)
open PTX PTX.Proof PTX.Kernels.InklingRelDecode.Proof.Lib
open Iface (Half16 Word32)

set_option maxRecDepth 100000
noncomputable section
variable {L : Launch} {g : Nat}

/-- What register `r` of the table holds: a word for a pack, a half for the others. -/
@[expose] def TyK (r : Nat) (v : Value) : Prop := if 1916 ≤ r ∧ r < 1948 then Word32 v else Half16 v

/-- The registers the table lists at the position of `t` are defined and typed. -/
@[expose]
def TyAt (k : WK) (t : TState) : Prop := ∀ r ∈ wKeys k t.pc, ∃ v, t.regs r = some v ∧ TyK r v

/-- A state of the path's region (or at an event) with the typed registers. -/
@[expose] def TyGood (k : WK) (t : TState) : Prop :=
  (inIvs (wIvs k) t.pc || evAtB kernel t.pc) = true ∧ TyAt k t

theorem word32_join {x y : Value} (hx : Half16 x) (hy : Half16 y) : Word32 (joinValue x y) := by
  rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, rfl, .inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩⟩
  · exact .inr ⟨_, _, rfl, .inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩⟩
  · exact .inr ⟨_, _, rfl, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩⟩

theorem bw_half {x : Value} (h : Bw x) : Half16 x := by
  rcases h with ⟨r, rfl⟩ | rfl
  · exact .inr ⟨r, rfl⟩
  · exact .inl ⟨0, rfl⟩

theorem tyk_half {r : Nat} {v : Value} (hr : ¬(1916 ≤ r ∧ r < 1948)) (h : Half16 v) :
    TyK r v := by
  simpa [TyK, hr] using h

/-- The pack of two bias words is a word of two halves. -/
theorem packV_word32 {x y : Value} (hx : Bw x) (hy : Bw y) : Word32 (packV x y) := by
  have e : packV x y = joinValue x y := by
    simp [packV, pack32E, bw_bytes hx, bw_bytes hy, Ref.Vals.okVal]
  rw [e]
  exact word32_join (bw_half hx) (bw_half hy)

/-- **A skipped guard or a local step from a position without a move keeps the types.** -/
theorem ty_plain {k : WK} {t t1 : TState} (hp : inIvs (wIvs k) t.pc = true)
    (hs : wSpec t.pc = none) (hT : TyAt k t) (h : Tau kernel Assumptions.all L g t t1) :
    TyGood k t1 := by
  obtain ⟨ins, hc, hat⟩ := tabScan_at (wtab_scan k) hp
  simp only [tabAt, wSpecB, hs, Option.isSome_none, Bool.false_or] at hat
  have hem : Assumptions.emuSites.contains t.pc = false := by
    have : t.pc ∈ pcsOf (wIvs k) := List.contains_iff_mem.mp (by rw [pcsOf_contains]; exact hp)
    simpa using List.all_eq_true.mp (wtab_emu k) t.pc this
  obtain ⟨ins', hc', -, hk⟩ := win_cases h
  have e : ins' = ins := Option.some.inj (hc'.symm.trans hc)
  rw [e] at hk
  have skip : (inIvs (wIvs k) (t.pc + 1) || evAtB kernel (t.pc + 1)) = true ∧
      ∀ r ∈ wKeys k (t.pc + 1), r ∈ wKeys k t.pc := by
    by_cases hl : ins.op.isLocal = true
    · simp only [hl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hat
      obtain ⟨-, -, ⟨hq, hk⟩, -⟩ := hat
      exact ⟨hq, fun r hr => List.contains_iff_mem.mp (hk r hr).1⟩
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hat
      obtain ⟨-, ⟨hq, hk⟩, -⟩ := hat
      exact ⟨hq, fun r hr => List.contains_iff_mem.mp (hk r hr)⟩
  rcases hk with ⟨-, hpc, hr⟩ | ⟨hl, hpc, hr⟩
  · refine ⟨by rw [hpc]; exact skip.1, fun r hr' => ?_⟩
    rw [hpc] at hr'
    obtain ⟨v, hv, ht⟩ := hT r (skip.2 r hr')
    exact ⟨v, by rw [hr, hv], ht⟩
  · simp only [hl, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hat
    obtain ⟨hbr, ⟨hq1, -⟩, hq2, -⟩ := hat
    have hpc' : t1.pc = nextPc ins.op t.pc ∨ t1.pc = t.pc + 1 := by
      cases hop : ins.op <;> simp_all [Lib.succs, nextPc, noBrx]
    have go : ∀ q, t1.pc = q → ((inIvs (wIvs k) q || evAtB kernel q) = true ∧
        ∀ r ∈ wKeys k q, (wKeys k t.pc).contains r = true ∧
          (!(writesRegs ins.op).contains r) = true) → TyGood k t1 := by
      intro q hq ⟨hin, hk⟩
      refine ⟨by rw [hq]; exact hin, fun r hr' => ?_⟩
      rw [hq] at hr'
      obtain ⟨hr1, hr2⟩ := hk r hr'
      obtain ⟨v, hv, ht⟩ := hT r (List.contains_iff_mem.mp hr1)
      have hnw : r ∉ writesRegs ins.op := fun h => by simp [h] at hr2
      exact ⟨v, by rw [hr r hnw (fun h => by rw [hem] at h; cases h), hv], ht⟩
    rcases hpc' with h1 | h1
    · exact go _ h1 hq1
    · exact go _ h1 hq2

/-- **A local step of a move item** writes its outcome. -/
theorem item_tau {pc d : Nat} {srcs : List Nat} {f : List Value → Exec Value} {op : Op}
    {t t1 : TState} (hc : kernel.code[pc]? = some ⟨none, op⟩) (hl : op.isLocal = true)
    (hpc : t.pc = pc) (hR : (∀ W, (∀ r ∈ srcs, t.regs r = some (W r)) →
      execLocalA Assumptions.all L g t op =
        (f (srcs.map W)).map fun v => PTX.next (setReg t d v)))
    {W : Nat → Value} (hW : ∀ r ∈ srcs, t.regs r = some (W r))
    (h : Tau kernel Assumptions.all L g t t1) :
    ∃ v, f (srcs.map W) = .ok v ∧ t1 = PTX.next (setReg t d v) := by
  have hx := hR W hW
  unfold Tau out at h
  cases hf : t.fault with
  | some f => simp [hf] at h
  | none =>
    simp only [hf, hpc, hc, guardHolds, hl, hx, pure, Except.pure] at h
    cases hv : f (srcs.map W) with
    | error e => simp [hv, Except.map] at h
    | ok v =>
      simp only [hv, Except.map, ↓reduceIte, Out.tau.injEq] at h
      exact ⟨v, rfl, h.symm⟩

/-- The source registers of a move are no packs. -/
theorem wSpec_reads {pc : Nat} {sp : WSp} (h : wSpec pc = some sp) :
    ∀ r ∈ sp.srcs, ¬(1916 ≤ r ∧ r < 1948) := by
  intro r hr
  unfold wSpec at h
  split_ifs at h
  all_goals
    obtain rfl := Option.some.inj h
    simp [WSp.srcs, nxtReg] at hr
    try split_ifs at hr
    all_goals omega

/-- The destination of a move is a pack exactly for the packs. -/
theorem wSpec_dst {pc : Nat} {sp : WSp} (h : wSpec pc = some sp) {d : Nat}
    (hd : [sp.dst] = [d]) : (1916 ≤ d ∧ d < 1948) ↔ ∃ a b, sp = .pk d a b := by
  unfold wSpec at h
  split_ifs at h
  all_goals
    obtain rfl := Option.some.inj h
    simp [WSp.dst, nxtReg] at hd
    subst hd
    simp [nxtReg]
    try split_ifs
    all_goals omega

/-- **A move item keeps the types**: the table's registers at the next position are the item's
destination, typed by its outcome, or were there. -/
theorem ty_fn {k : WK} {t t1 : TState} {op : Op} {d : Nat} {srcs : List Nat}
    {f : List Value → Exec Value} (hc : kernel.code[t.pc]? = some ⟨none, op⟩)
    (hl : op.isLocal = true) (hR : (∀ W, (∀ r ∈ srcs, t.regs r = some (W r)) →
      execLocalA Assumptions.all L g t op =
        (f (srcs.map W)).map fun v => PTX.next (setReg t d v)))
    (hrd : ∀ r ∈ srcs, r ∈ wKeys k t.pc)
    (hcov : ∀ r ∈ wKeys k (t.pc + 1), r = d ∨ r ∈ wKeys k t.pc)
    (hin : (inIvs (wIvs k) (t.pc + 1) || evAtB kernel (t.pc + 1)) = true)
    (hout : ∀ (W : Nat → Value) v, (∀ r ∈ srcs, TyK r (W r)) → f (srcs.map W) = .ok v → TyK d v)
    (hT : TyAt k t) (h : Tau kernel Assumptions.all L g t t1) : TyGood k t1 := by
  have hty : ∀ r ∈ srcs, ∃ v, t.regs r = some v ∧ TyK r v := fun r hr => hT r (hrd r hr)
  have hW : ∀ r ∈ srcs, t.regs r = some ((fun r => (t.regs r).getD dflt) r) := fun r hr => by
    obtain ⟨v, hv, -⟩ := hty r hr
    simp [hv]
  obtain ⟨v, hv, rfl⟩ := item_tau hc hl rfl hR hW h
  have hvt : TyK d v := hout _ v (fun r hr => by
    obtain ⟨w, hw, ht⟩ := hty r hr
    simpa [hw] using ht) hv
  refine ⟨by simpa [next, setReg] using hin, fun r hr => ?_⟩
  simp only [next, setReg] at hr ⊢
  rcases hcov r hr with rfl | hk
  · exact ⟨v, by simp, hvt⟩
  · obtain ⟨w, hw, ht⟩ := hT r hk
    by_cases hd : r = d
    · subst hd; exact ⟨v, by simp, hvt⟩
    · exact ⟨w, by simp [Function.update_of_ne hd, hw], ht⟩

/-- **A move of the path keeps the types.** -/
theorem ty_move {k : WK} {t t1 : TState} {sp : WSp} (hp : inIvs (wIvs k) t.pc = true)
    (hs : wSpec t.pc = some sp) (hT : TyAt k t) (h : Tau kernel Assumptions.all L g t t1) :
    TyGood k t1 := by
  obtain ⟨hc0, hk0⟩ := wok_of k hs
  simp only [wOkC, hs, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc0
  simp only [wOk, hs, hp, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true] at hk0
  obtain ⟨⟨hint, hcode⟩, -⟩ := hc0
  obtain ⟨⟨⟨hrd, hcov⟩, hin⟩, -⟩ := hk0
  have hc := sp.code_of hcode
  have hR := wMove_exec (L := L) (g := g) (t := t) sp hint
  have hrd' : ∀ r ∈ sp.srcs, r ∈ wKeys k t.pc := fun r hr =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hrd r hr)
  have hcov' : ∀ r ∈ wKeys k (t.pc + 1), r ∈ [sp.dst] ∨ r ∈ wKeys k t.pc := fun r hr => by
    have := List.all_eq_true.mp hcov r hr
    simpa using this
  have hrp := wSpec_reads hs
  have hcv : ∀ {d : Nat}, [sp.dst] = [d] → ∀ r ∈ wKeys k (t.pc + 1),
      r = d ∨ r ∈ wKeys k t.pc := fun {d} hw r hr => by
    simpa [hw] using hcov' r hr
  cases sp with
  | mv d s =>
    have hd : ¬(1916 ≤ d ∧ d < 1948) := fun hh => by
      obtain ⟨a, b, e⟩ := (wSpec_dst hs (d := d) rfl).mp hh
      cases e
    have hsn := hrp s (by simp [WSp.srcs])
    refine ty_fn (d := d) (srcs := [s]) (f := mv16E) hc rfl hR hrd'
      (hcv rfl) (by simpa using hin) (fun W v hW he => ?_) hT h
    have h1 := hW s (by simp)
    simp only [TyK, hd, hsn, ↓reduceIte] at h1 ⊢
    simp only [mv16E, List.map_cons, List.map_nil] at he
    split_ifs at he
    exact (Except.ok.inj he) ▸ h1
  | mi d =>
    have hd : ¬(1916 ≤ d ∧ d < 1948) := fun hh => by
      obtain ⟨a, b, e⟩ := (wSpec_dst hs (d := d) rfl).mp hh
      cases e
    refine ty_fn (d := d) (srcs := []) (f := fun _ => .ok dflt) hc rfl hR hrd'
      (hcv rfl) (by simpa using hin) (fun W v hW he => ?_) hT h
    have he' : Except.ok dflt = Except.ok v := he
    obtain rfl := Except.ok.inj he'
    simp only [TyK, hd, ↓reduceIte]
    exact .inl ⟨0, rfl⟩
  | pk d a b =>
    have hd : 1916 ≤ d ∧ d < 1948 := (wSpec_dst hs (d := d) rfl).mpr ⟨a, b, rfl⟩
    have hna := hrp a (by simp [WSp.srcs])
    have hnb := hrp b (by simp [WSp.srcs])
    refine ty_fn (d := d) (srcs := [a, b]) (f := pack32E) hc rfl hR hrd'
      (hcv rfl) (by simpa using hin) (fun W v hW he => ?_) hT h
    have h1 := hW a (by simp)
    have h2 := hW b (by simp)
    simp only [TyK, hna, hnb, ↓reduceIte] at h1 h2
    simp only [TyK, hd, and_self, ↓reduceIte]
    simp only [pack32E, List.map_cons, List.map_nil] at he
    split_ifs at he
    obtain rfl := Except.ok.inj he
    exact word32_join h1 h2

/-- **A local step keeps the types of the table's registers.** -/
theorem ty_step {k : WK} {t t1 : TState} (hg : TyGood k t)
    (h : Tau kernel Assumptions.all L g t t1) : TyGood k t1 := by
  obtain ⟨hin, hT⟩ := hg
  rcases Bool.or_eq_true_iff.mp hin with hp | he
  · cases hs : wSpec t.pc with
    | none => exact ty_plain hp hs hT h
    | some sp => exact ty_move hp hs hT h
  · exact absurd h (no_tau_evAt he)

/-- **Every state the local steps reach from a typed state is typed.** -/
theorem ty_reach {k : WK} {u t : TState} (hu : TyGood k u)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) : TyGood k t := by
  induction h with
  | refl => exact hu
  | tail _ ht ih => exact ty_step ih ht

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
