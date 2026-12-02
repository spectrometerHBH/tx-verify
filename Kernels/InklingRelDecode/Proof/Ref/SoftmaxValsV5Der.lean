-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5

/-! ## Ref.SoftmaxValsV5Der -/

section

public section

/-! # The derived constants over the softmax value machine (`Ref/SoftmaxValsV5Der.lean`)

The derived constants' facts `DerAt` (`Ref/SoftmaxVals.lean`) after every step of the value
machine `machine e L g R0` (`derStep`):

* the entry barrier (pc 575) starts a run from pc 576 with its inputs (`BarStart`): its first
  stop is the first preload (pc 680) or a loop site;
* the preloads keep the registers `derPreKeys` (the closed pcs `preIvs`); the last preload starts
  a run from pc 807 over the first preload's registers;
* the sites of the loop keep the registers `derLoopKeys` (the closed pcs `loopIvs`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost Plain writesOf insAt)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- **The derived constants' step** of a state: from a state with its facts, every stop of the
successor holds the successor's facts, or the run after the event is dead. -/
@[expose] def DerStep (e : Entry) (L : Launch) (g : Nat) (R0 : Nat → Option Value) (d : D) :
    Prop :=
  ∀ ⦃t ev u d'⦄ (ins : Instr), (machine e L g R0).AtD d t →
    Control.Inv e (g % L.block) d.c → Ref.Softmax.EntryRegs e L g R0 →
    t.regs 482 = some e.prior → DerAt e L g d t.regs →
    kernel.code[(machine e L g R0).pc d]? = some ins →
    Fires ((machine e L g R0).pc d) (eventTmpl Assumptions.all L g t ins.op) ev (some u) →
    succ e L g d ev = some (some d') →
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → DerAt e L g d' t'.regs) ∨
    Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u

theorem preSnap_congr {R R' : Nat → Option Value} (h : PreSnap e L g R)
    (hk : ∀ r ∈ derPreKeys, R' r = R r) : PreSnap e L g R' := by
  obtain ⟨s0, s1, h0, hr, hpc, hR⟩ := h
  exact ⟨s0, s1, h0, hr, hpc, fun r hr' => (hk r hr').trans (hR r hr')⟩

theorem loopSnap_congr {R R' : Nat → Option Value} (h : LoopSnap e L g R)
    (hk : ∀ r ∈ derLoopKeys, R' r = R r) : LoopSnap e L g R' := by
  obtain ⟨s0, s1, h0, hr, hpc, hR⟩ := h
  exact ⟨s0, s1, h0, hr, hpc, fun r hr' => (hk r hr').trans (hR r hr')⟩

/-! ## Sites that keep the constants -/

/-- **The step of a site whose run keeps `keep`**, the successor's facts following from the
state's on `keep`. -/
theorem der_keep {d : D} {ins : Instr} (ivs : List (Nat × Nat)) (keep : List Nat)
    (hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins) (hev : evB ins.op = true)
    (hc : Closed ivs keep = true) (h1 : okPc ivs (Ref.Softmax.Site.pc d.c.site + 1) = true)
    (hw : keep.all (fun r => !(writesOf ins.op).contains r) = true)
    (hsub : ∀ ev d', succ e L g d ev = some (some d') → ∀ R R' : Nat → Option Value,
      DerAt e L g d R → (∀ r ∈ keep, R' r = R r) → DerAt e L g d' R') :
    DerStep e L g R0 d := by
  intro t ev u d' ins' hat _ _ _ hD hc' hf hn
  obtain rfl : ins' = ins := Option.some.inj (hc'.symm.trans hcode)
  obtain ⟨⟨hpc, hs, ha, hft, -⟩, -⟩ := hat
  have hev' : EvPost t (writesOf ins'.op) u := callbackFrame_fires (ev_of hev ⟨hs, ha, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, -, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  · refine .inl fun t' hr _ => hsub ev d' hn _ _ hD fun r hr' => ?_
    have hok : okPc ivs u.pc = true := by
      rw [hupc, hpc]; exact h1
    have hnw : r ∉ writesOf ins'.op := by
      have := List.all_eq_true.mp hw r hr'
      simpa using this
    rw [closed_run hc hok hus hua hr r hr', hreg r hnw]

private theorem pre_der_checks : ∀ j : Fin 64,
    (Ref.Softmax.slook (680 + 2 * j.val)).isSome = true ∧
    evB (insAt (680 + 2 * j.val)).op = true ∧ okPc preIvs (680 + 2 * j.val + 1) = true ∧
    (derPreKeys.all fun r => !(writesOf (insAt (680 + 2 * j.val)).op).contains r) = true := by
  decide +kernel

private theorem pre_der_closed : Closed preIvs derPreKeys = true := by decide +kernel

theorem der_pre {d : D} {j : Fin 64} (hs : d.c.site = .pre j) (h : j.val + 1 < 64) :
    DerStep e L g R0 d := by
  obtain ⟨h1, h2, h3, h5⟩ := pre_der_checks j
  have hpc : Ref.Softmax.Site.pc d.c.site = 680 + 2 * j.val := by rw [hs]; rfl
  refine der_keep preIvs derPreKeys (by rw [hpc]; exact Ref.Softmax.code_at h1) h2
    pre_der_closed (by rw [hpc]; exact h3) h5 ?_
  intro ev d' hn R R' hD hk
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  simp only [Control.next, hs, h, ↓reduceDIte, Option.some.injEq] at hnc
  subst hnc
  unfold DerAt at hD ⊢
  rw [hs] at hD
  exact preSnap_congr hD hk

/-- The sites of the loop. -/
@[expose] def derLoopB : Site → Bool
  | .setMaxReg | .bar0 | .pre _ | .epilogue => false
  | _ => true

/-- The sites before the loop. -/
@[expose] def derPreB : Site → Bool
  | .setMaxReg | .bar0 | .pre _ => true
  | _ => false

private theorem next_noPre {c c' : Control.D} {ev : Event} (hl : derLoopB c.site = true)
    (h : Control.next e L g c ev = some (some c')) : derPreB c'.site = false := by
  have hloop : ∀ t i, derPreB (Control.loopSite e t i) = false := by
    intro t i
    unfold Control.loopSite
    split_ifs <;> rfl
  unfold Control.next at h
  cases hs : c.site <;> rw [hs] at h hl <;> simp only [derLoopB] at hl <;> (try cases hl) <;>
    dsimp only at h
  all_goals
    repeat' split at h
    all_goals first
      | (simp at h; done)
      | (simp only [Option.some.injEq] at h; subst h; first | rfl | exact hloop _ _)

theorem der_loop_succ {d d' : D} {ev : Event} {R : Nat → Option Value}
    (hl : derLoopB d.c.site = true) (hn : succ e L g d ev = some (some d'))
    (h : LoopSnap e L g R) : DerAt e L g d' R := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hp := next_noPre hl hnc
  unfold DerAt
  split <;> simp_all [derPreB]

/-- The local pcs of the loop. -/
@[expose] def loopIvs : List (Nat × Nat) := [(943, 1388), (2560, 6)]

/-- The checks of a site of the loop. -/
@[expose] def loopOk (pc : Nat) : Bool :=
  (Ref.Softmax.slook pc).isSome && evB (insAt pc).op && okPc loopIvs (pc + 1) &&
    derLoopKeys.all (fun r => !(writesOf (insAt pc).op).contains r)

/-- The pcs of the sites of the loop. -/
@[expose] def loopPcs : List Nat :=
  [1257, 1261, 1265, 1298, 1838, 2234, 2239, 2241, 2242, 2244, 2246, 2248, 2250, 2251, 2252,
    2253, 2255, 2260, 2261, 2326, 2328, 2329, 999, 1009, 1010, 1012, 1013] ++
    (List.range 64).map (1124 + 2 * ·)

private theorem loop_closed : Closed loopIvs derLoopKeys = true := by decide +kernel

private theorem loop_oks : loopPcs.all loopOk = true := by decide +kernel

theorem der_loop {d : D} {s : Site} (hs : d.c.site = s) (hl : derLoopB s = true) :
    DerStep e L g R0 d := by
  have hm : Ref.Softmax.Site.pc s ∈ loopPcs := by
    cases s with
    | nxt j =>
      simp only [loopPcs, Ref.Softmax.Site.pc, List.mem_append, List.mem_map, List.mem_range]
      exact .inr ⟨j.val, j.isLt, rfl⟩
    | _ => simp_all [derLoopB, loopPcs, Ref.Softmax.Site.pc]
  have hok := List.all_eq_true.mp loop_oks _ hm
  simp only [loopOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  subst hs
  refine der_keep loopIvs derLoopKeys (Ref.Softmax.code_at h1) h2 loop_closed h3 h4 ?_
  intro ev d' hn R R' hD hk
  have hD' : LoopSnap e L g R := by
    unfold DerAt at hD
    split at hD <;> simp_all [derLoopB]
  exact der_loop_succ hl hn (loopSnap_congr hD' hk)

/-! ## The starts of the runs -/

theorem der_setMaxReg {d : D} (hs : d.c.site = .setMaxReg) : DerStep e L g R0 d := by
  intro t ev u d' ins _ _ _ _ _ _ _ hn
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  simp only [Control.next, hs, Option.some.injEq] at hnc
  subst hnc
  exact .inl fun _ _ _ => trivial

theorem der_epilogue {d : D} (hs : d.c.site = .epilogue) : DerStep e L g R0 d := by
  intro t ev u d' ins _ _ _ _ _ _ _ hn
  obtain ⟨c', hnc, -⟩ := succ_inv hn
  simp [Control.next, hs] at hnc

/-- The facts at a stop of a loop site. -/
theorem der_loop_stop {d' : D} {s0 t' : TState} (hl : loopB d'.c.site)
    (h0 : LoopStart e L g s0) (hr : RunTo L g s0 t') (hpc : t'.pc = Ref.Softmax.Site.pc d'.c.site) :
    DerAt e L g d' t'.regs := by
  unfold DerAt
  rcases hl with h | h | h <;> rw [h] at hpc ⊢
  · exact ⟨s0, t', h0, hr, by rw [hpc]; decide, fun _ _ => rfl⟩
  · exact ⟨s0, t', h0, hr, by rw [hpc]; decide, fun _ _ => rfl⟩
  · trivial

theorem loopSite_loopB (n i : Nat) : loopB (Control.loopSite e n i) := by
  simp only [loopB, Control.loopSite]
  split_ifs <;> simp

theorem der_bar0 {d : D} (hs : d.c.site = .bar0) : DerStep e L g R0 d := by
  intro t ev u d' ins hat hi hE h482 _ hc hf hn
  have hpc : t.pc = 575 := by rw [hat.1.1, hs]; rfl
  have hcode : kernel.code[Ref.Softmax.Site.pc d.c.site]? =
      some ⟨none, .barSync (.imm 1) false⟩ :=
    hs ▸ (by kernel_rfl : kernel.code[575]? = some ⟨none, .barSync (.imm 1) false⟩)
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hu : u = PTX.next t := Option.some.inj hf.2
  subst u
  have h525 := hat.2 (entryFact L) (by change _ ∈ dFS L d.c.site d.v; rw [hs]; simp [dFS])
  obtain ⟨h462, h481, -⟩ := Ref.Softmax.input_regs hE hat.1.2.2.2.2.1
  have hb : BarStart e L g (PTX.next t) :=
    ⟨by simp [PTX.next, hpc], hat.1.2.1, hat.1.2.2.1, hat.1.2.2.2.1, h462, h481, h482, h525⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g)
      (PTX.next t)
  · exact .inr hdead
  refine .inl fun t' hr hst => ?_
  have hgood : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr, h⟩
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hstop := control_stop_pc hE hat.1 hi hc hf hnc hr hst hgood
  simp only [Control.next, hs, Option.some.injEq] at hnc
  subst c'
  by_cases hp : Control.preEnabled e (g % L.block) = true
  · simp only [hp, ↓reduceIte] at hstop
    unfold DerAt
    simp only [hp, ↓reduceIte]
    exact ⟨_, t', hb, ⟨hr, hst, hgood⟩, hstop, fun _ _ => rfl⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hstop
    refine der_loop_stop (d' := ⟨_, _⟩) ?_ (.inl hb) ⟨hr, hst, hgood⟩ ?_
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact loopSite_loopB _ _
    · simpa only [hp, Bool.false_eq_true, ↓reduceIte] using hstop

private theorem pre63_der_facts : (Ref.Softmax.slook 806).isSome = true ∧
    evB (insAt 806).op = true ∧
    (derPreKeys.all fun r => !(writesOf (insAt 806).op).contains r) = true := by
  decide +kernel

theorem der_pre63 {d : D} (hs : d.c.site = .pre 63) : DerStep e L g R0 d := by
  obtain ⟨hcode, hev, hw⟩ := pre63_der_facts
  intro t ev u d' ins hat hi hE _ hD hc hf hn
  have hpc0 : Ref.Softmax.Site.pc d.c.site = 806 := by rw [hs]; rfl
  have hc0 := hc
  have hf0 := hf
  change kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins at hc
  rw [hpc0, Ref.Softmax.code_at hcode] at hc
  obtain rfl := (Option.some.inj hc).symm
  change Fires (Ref.Softmax.Site.pc d.c.site) _ ev (some u) at hf
  rw [hpc0] at hf
  obtain ⟨⟨hpc, hs0, ha0, hft, -⟩, -⟩ := id hat
  have hev' : EvPost t (writesOf (insAt 806).op) u :=
    callbackFrame_fires (ev_of hev ⟨hs0, ha0, hft⟩) hf
  rcases hev' with ⟨f, hfu⟩ | ⟨hupc, hus, hua, hfu, hreg⟩
  · exact .inr ⟨u, f, .refl, by simp [out, hfu]⟩
  by_cases hdead : Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u
  · exact .inr hdead
  refine .inl fun t' hr hst => ?_
  have hgood : ∀ f, out kernel Assumptions.all L g t' ≠ .ev (.ub f) :=
    fun f h => hdead ⟨t', f, hr, h⟩
  have hPre : PreSnap e L g t.regs := by
    unfold DerAt at hD
    rw [hs] at hD
    exact hD
  have hst0 : LoopStart e L g u := by
    refine .inr ⟨by rw [hupc, hpc, hpc0], hus, hua, hfu, preSnap_congr hPre fun r hr' => ?_⟩
    have := List.all_eq_true.mp hw r hr'
    exact hreg r (by simpa using this)
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hstop := control_stop_pc hE hat.1 hi hc0 hf0 hnc hr hst hgood
  simp only [Control.next, hs, Option.some.injEq] at hnc
  subst c'
  exact der_loop_stop (d' := ⟨_, _⟩) (loopSite_loopB _ _) hst0 ⟨hr, hst, hgood⟩ hstop

/-! ## Steps -/

/-- **The derived constants' step of every state.** -/
theorem derStep (d : D) : DerStep e L g R0 d := by
  obtain ⟨⟨s, i, h⟩, v⟩ := d
  cases s with
  | setMaxReg => exact @der_setMaxReg e L g R0 _ rfl
  | bar0 => exact @der_bar0 e L g R0 _ rfl
  | pre j =>
    rcases Nat.lt_or_ge (j.val + 1) 64 with hj | hj
    · exact @der_pre e L g R0 _ _ rfl hj
    · obtain rfl : j = 63 := Fin.ext (by omega)
      exact @der_pre63 e L g R0 _ rfl
  | epilogue => exact @der_epilogue e L g R0 _ rfl
  | _ => exact der_loop rfl rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end
