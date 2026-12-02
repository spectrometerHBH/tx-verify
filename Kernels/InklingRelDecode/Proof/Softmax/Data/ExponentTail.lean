-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Softmax.Data.WindowFields

/-! ## Softmax.Data.E2Kinds -/

section

public section

/-! # Kinds at the exponent sums

The same checked instruction list that computes the second exponent window establishes the
shapes of the operands of its unrounded sums. Every such sum reads either two real scalars or
two pairs of real scalars. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.V5.Step (addEReal_coe)
open PTX PTX.Proof PTX.Assumption
open Gen (ExpSumStep expSumUpdate expSumValue exponentSums exponentPrefix)

noncomputable section

private def outputKinds (K : Nat → Kd) : ExpSumStep → Option (List (Nat × Kd))
  | .exp2 d a => if K a = .s .ni then some [(d, .s .fl)] else none
  | .expSelect d a b _ | .expAdd d a b =>
    if K a = .s .fl ∧ K b = .s .fl then some [(d, .s .fl)] else none
  | .pack d a b =>
    if K a = .s .fl ∧ K b = .s .fl then some [(d, .pr .fl)] else none
  | .expPairAdd d a b =>
    if K a = .pr .fl ∧ K b = .pr .fl then some [(d, .pr .fl)] else none
  | .unpack lo hi a =>
    if K a = .pr .fl then some [(lo, .s .fl), (hi, .s .fl)] else none

private def install (K : Nat → Kd) (out : List (Nat × Kd)) (r : Nat) : Kd :=
  (out.lookup r).getD (K r)

private def kindsRun (K : Nat → Kd) : List ExpSumStep → Option (Nat → Kd)
  | [] => some K
  | m :: ms => (outputKinds K m).bind fun out => kindsRun (install K out) ms

private def eInput (K : Nat → Kd) (dom : List Nat) (a : Nat) (pair : Bool) : Bool :=
  dom.contains a && decide (K a = if pair then .pr .fl else .s .fl)

private def eDecl (K : Nat → Kd) (dom : List Nat) : Op → Bool
  | .float f => !Iface.declineOp (.float f) ||
    match f.srcs with
    | [.reg a, .reg b] =>
      (arith2 .add 2 f (.reg a) (.reg b) && eInput K dom a true && eInput K dom b true) ||
      (arith2 .add 1 f (.reg a) (.reg b) && eInput K dom a false && eInput K dom b false)
    | _ => false
  | _ => true

private def expKeys (dom : List Nat) (m : ExpSumStep) : List Nat :=
  m.destinations ++ dom.filter (fun r => !m.destinations.contains r)

private theorem update_keys (m : ExpSumStep) (F : List (Nat × Value)) :
    (expSumUpdate F m).map Prod.fst = expKeys (F.map Prod.fst) m := by
  simp only [expSumUpdate, expKeys, List.map_append, List.filter_map, Function.comp_def]
  cases m <;> rfl

private theorem keys_run (F : List (Nat × Value)) (items : List ExpSumStep) :
    (items.foldl expSumUpdate F).map Prod.fst = items.foldl expKeys (F.map Prod.fst) := by
  induction items generalizing F with
  | nil => rfl
  | cons m ms ih => simp only [List.foldl_cons, ih, update_keys]

private theorem outputKinds_sound {K : Nat → Kd} {m : ExpSumStep} {out : List (Nat × Kd)}
    {V : Nat → Value} (hk : outputKinds K m = some out) (hv : ∀ r, (K r).Has (V r)) :
    List.Forall₂ (fun (p : Nat × Value) q => p.1 = q.1 ∧ q.2.Has p.2) (m.values V) out := by
  cases m <;> simp only [outputKinds] at hk <;> split at hk <;> try (cases hk; done)
  all_goals obtain rfl := (Option.some.inj hk).symm
  case exp2 d a h =>
    exact .cons ⟨rfl, exponent_real (h ▸ hv a)⟩ .nil
  case expSelect d a b p h =>
    exact .cons ⟨rfl, selectFloat_has (fun _ => h.1 ▸ hv a) (h.2 ▸ hv b)⟩ .nil
  case pack d a b h =>
    exact .cons ⟨rfl, join_fl_has (h.1 ▸ hv a) (h.2 ▸ hv b)⟩ .nil
  case expPairAdd d a b h =>
    exact .cons ⟨rfl, exponent_pair_sum (h.1 ▸ hv a) (h.2 ▸ hv b)⟩ .nil
  case unpack lo hi a h =>
    exact .cons ⟨rfl, split1_has (h ▸ hv a)⟩ (.cons ⟨rfl, split2_has (h ▸ hv a)⟩ .nil)
  case expAdd d a b h =>
    exact .cons ⟨rfl, exponent_scalar_sum (h.1 ▸ hv a) (h.2 ▸ hv b)⟩ .nil

private theorem lookup_paired {F : List (Nat × Value)} {T : List (Nat × Kd)}
    (h : List.Forall₂ (fun (p : Nat × Value) q => p.1 = q.1 ∧ q.2.Has p.2) F T) (r : Nat) :
    match F.lookup r, T.lookup r with
    | some v, some k => k.Has v
    | none, none => True
    | _, _ => False := by
  induction h with
  | nil => trivial
  | @cons p q F T h pq ih =>
    simp only [List.lookup, h.1]
    cases he : (r == q.1)
    · simpa only [he] using ih
    · simpa only [he] using h.2

private theorem lookup_keep {F : List (Nat × Value)} {ds : List Nat} {r : Nat}
    (hr : r ∉ ds) : (F.filter (fun p => !ds.contains p.1)).lookup r = F.lookup r := by
  induction F with
  | nil => rfl
  | cons p F ih =>
    by_cases hd : ds.contains p.1 = true
    · have hn : r ≠ p.1 := fun e => hr (e ▸ List.contains_iff_mem.mp hd)
      simp only [List.filter_cons, hd, Bool.not_true, Bool.false_eq_true, ite_false,
        List.lookup, beq_false_of_ne hn, ih]
    · simp only [List.filter_cons, Bool.eq_false_iff.mpr hd, Bool.not_false, ite_true]
      obtain ⟨a, v⟩ := p
      simp only [List.lookup, ih]

private theorem kinds_update {K : Nat → Kd} {m : ExpSumStep} {out : List (Nat × Kd)}
    {F : List (Nat × Value)} (hk : outputKinds K m = some out)
    (hv : ∀ r, (K r).Has (expSumValue F r)) :
    ∀ r, (install K out r).Has (expSumValue (expSumUpdate F m) r) := by
  intro r
  have h := lookup_paired (outputKinds_sound hk hv) r
  cases hk' : out.lookup r <;> cases hV : (m.values (expSumValue F)).lookup r <;>
    simp only [hk', hV] at h
  · have hd : r ∉ m.destinations := by
      have hkeys : (m.values (expSumValue F)).map Prod.fst = m.destinations := by cases m <;> rfl
      rw [← hkeys]
      rintro hm
      obtain ⟨p, hp, hr⟩ := List.mem_map.mp hm
      have bad := List.lookup_eq_none_iff.mp hV p hp
      simp [hr] at bad
    simpa only [install, expSumValue, expSumUpdate, List.lookup_append, hV, hk',
      Option.none_or, Option.getD_none, lookup_keep hd] using hv r
  · simp only [install, expSumValue, expSumUpdate, List.lookup_append, hV, hk',
      Option.some_or, Option.getD_some]
    exact h

private theorem kinds_run_sound {K K' : Nat → Kd} {F : List (Nat × Value)}
    {items : List ExpSumStep} (hk : kindsRun K items = some K')
    (hv : ∀ r, (K r).Has (expSumValue F r)) :
    ∀ r, (K' r).Has (expSumValue (items.foldl expSumUpdate F) r) := by
  induction items generalizing K F with
  | nil =>
    obtain rfl := Option.some.inj hk
    exact hv
  | cons m ms ih =>
    obtain ⟨out, he, hk'⟩ := Option.bind_eq_some_iff.mp hk
    exact ih hk' (kinds_update he hv)

private theorem kinds_take {K K' : Nat → Kd} {items : List ExpSumStep}
    (hk : kindsRun K items = some K') (j : Nat) :
    ∃ K'', kindsRun K (items.take j) = some K'' := by
  induction items generalizing K j with
  | nil => exact ⟨K, by simp [kindsRun]⟩
  | cons m ms ih =>
    cases j with
    | zero => exact ⟨K, rfl⟩
    | succ j =>
      obtain ⟨out, he, hk'⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨K2, h2⟩ := ih hk' j
      exact ⟨K2, by simp only [List.take_succ_cons, kindsRun, he, Option.bind_some, h2]⟩

@[expose] def kE20 (r : Nat) : Kd :=
  if r ∈ xRegs then .s .ni else if r ∈ swOuts then .s .fl else .no

private theorem kinds_ok : (kindsRun kE20 exponentSums).isSome = true := by decide +kernel

private def sitesCheck : Bool :=
  (List.range 145).all fun j =>
    let items := exponentSums.take j
    match kernel.code[2089 + j]? with
    | some i =>
      eDecl ((kindsRun kE20 items).getD kE20) (items.foldl expKeys runE2.live) i.op
    | none => false

private theorem sites_ok : sitesCheck = true := by decide +kernel

private theorem held {R : Nat → Option Value} {F : List (Nat × Value)} {r : Nat} {v : Value}
    (hF : V5.Cert.Holds R F) (h : (r, v) ∈ F) : R r = some v := by
  induction F with
  | nil => cases h
  | cons p F ih =>
    obtain ⟨k, x⟩ := p
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact hF.1
    · exact ih hF.2 h

private theorem read_source {K : Nat → Kd} {t : TState} {F : List (Nat × Value)}
    {r : Nat} {pair : Bool} (hF : V5.Cert.Holds t.regs F)
    (hk : ∀ r, (K r).Has (expSumValue F r)) (hr : eInput K (F.map Prod.fst) r pair = true) :
    ∃ v, t.regs r = some v ∧ (if pair then Kd.pr .fl else Kd.s .fl).Has v := by
  simp only [eInput, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hr
  refine ⟨expSumValue F r, ?_, hr.2 ▸ hk r⟩
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hr.1
  have hl : (F.lookup r).isSome = true := List.lookup_isSome_iff.mpr ⟨p, hp, by simp [he]⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hl
  rw [expSumValue, hv, Option.getD_some]
  exact held hF (RegisterFacts.mem_of_lookup hv)

/-- Unrounded sums have real operands at every certified prefix. -/
theorem e2_decl_core {L : Launch} {g : Nat} {t : TState} {W : Nat → Value} {j : Nat}
    (hW : ∀ r, (kE20 r).Has (W r)) (hj : j < 145)
    (hat : V5.Cert.At t (2089 + j) (exponentPrefix W j))
    {i : Instr} (hc : kernel.code[t.pc]? = some i) (hd : Iface.declineOp i.op = true) :
    execIdealFloat L g t i.op ≠ none := by
  obtain ⟨K', hK'⟩ := Option.isSome_iff_exists.mp kinds_ok
  obtain ⟨K1, h1⟩ := kinds_take hK' j
  have hinit : ∀ r, (kE20 r).Has (expSumValue (Gen.ex2_facts0 W) r) := by
    intro r
    change (kE20 r).Has (expSumValue (runE2.fs0 W) r)
    rw [runE2_ok.h0]
    by_cases hr : r ∈ runE2.live
    · simpa only [expSumValue, lookup_factsFrom, ite_eq_left hr, Option.getD_some] using hW r
    · rw [expSumValue, lookup_factsFrom, ite_eq_right hr, Option.getD_none]
      simp only [kE20]
      split
      · exact SK.mono (a := .fl) (b := .ni) (by decide) zero_has
      · split <;> first | exact zero_has | trivial
  have hk := kinds_run_sound h1 hinit
  have hs := List.all_eq_true.mp sites_ok j (List.mem_range.mpr hj)
  have hkeys : (exponentPrefix W j).map Prod.fst =
      (exponentSums.take j).foldl expKeys runE2.live := by
    rw [exponentPrefix, keys_run]
    rfl
  rw [← hat.1, hc] at hs
  obtain ⟨guard, op⟩ := i
  obtain ⟨f, rfl⟩ : ∃ f, op = .float f := by
    change Iface.declineOp op = true at hd
    cases op <;> first | exact ⟨_, rfl⟩ | (simp [Iface.declineOp] at hd)
  simp only [h1, Option.getD_some, ← hkeys, eDecl, hd, Bool.not_true, Bool.false_or] at hs
  rcases hsr : f.srcs with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, tl⟩⟩⟩ <;> rw [hsr] at hs <;>
    try (simp at hs)
  cases s1 <;> cases s2 <;> try (simp at hs; done)
  rename_i a b
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hs
  rcases hs with ⟨⟨h2, ha⟩, hb⟩ | ⟨⟨h2, ha⟩, hb⟩
  · obtain ⟨aV, ra, hpa⟩ := read_source hat.2.2.2.2 hk ha
    obtain ⟨bV, rb, hpb⟩ := read_source hat.2.2.2.2 hk hb
    have hpa' : (Kd.pr .fl).Has aV := hpa
    have hpb' : (Kd.pr .fl).Has bV := hpb
    obtain ⟨x0, hx0⟩ := SK.reads_fl (k := .fl) rfl hpa'.2.1
    obtain ⟨x1, hx1⟩ := SK.reads_fl (k := .fl) rfl hpa'.2.2
    obtain ⟨y0, hy0⟩ := SK.reads_fl (k := .fl) rfl hpb'.2.1
    obtain ⟨y1, hy1⟩ := SK.reads_fl (k := .fl) rfl hpb'.2.2
    exact ideal_add2 h2
      (by rw [V5.Step.readERealPair_reg ra]; exact Proof.pairRead_of_reads hx0 hx1)
      (by rw [V5.Step.readERealPair_reg rb]; exact Proof.pairRead_of_reads hy0 hy1)
      (by rw [addEReal_coe]; simp) (by rw [addEReal_coe]; simp)
  · obtain ⟨aV, ra, hpa⟩ := read_source hat.2.2.2.2 hk ha
    obtain ⟨bV, rb, hpb⟩ := read_source hat.2.2.2.2 hk hb
    obtain ⟨x, hx, ⟨r, rfl⟩⟩ := rd_sk (k := .fl) rfl ra hpa
    obtain ⟨y, hy, ⟨s, rfl⟩⟩ := rd_sk (k := .fl) rfl rb hpb
    exact ideal_add1 h2 hx hy (by rw [addEReal_coe]; simp)

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end

/-! ## Softmax.Data.W1Step -/

section

public section

/-! # Register coverage at the score wait

The score-wait facts cover the first window's control and launch inputs, score pairs, bias
words and bias packs. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open RegisterFacts (factsFrom_keys)
open PTX PTX.Proof Control

set_option maxRecDepth 100000
noncomputable section
variable {e : Entry} {L : Launch} {g : Nat}

/-- The registers that have a fact at the wait of the score load. -/
@[expose] def kBase : List Nat :=
  waitControlRegs ++ [498, 1914] ++ ([482, 484, 483, 199] ++ (keysC ++
    ((List.range 32).map (2447 + ·) ++ (packK ++ (List.range 64).map nxtReg))))

theorem kW1_sub : kW1.all (fun r => kBase.contains r) = true := by decide +kernel

theorem w1_keys {d : D} (hs : d.c.site = .waitLd) :
    (baseF e L g d).map Prod.fst = kBase := by
  have hw : (wF d).map Prod.fst = packK ++ (List.range 64).map nxtReg := by
    have : wF d = packF d.v.cur ++ wordF nxtReg d.v.ld 64 := by
      simp only [wF, hs]
      rfl
    rw [this]
    simp [packF, wordF, packK, List.map_map, Function.comp_def]
  simp only [baseF, waitControlFacts, List.map_append, factsFrom_keys, dF, dFS_keys, hs, derF,
    pF, ite_true, spF_keys, hw, kBase, startF]
  rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
