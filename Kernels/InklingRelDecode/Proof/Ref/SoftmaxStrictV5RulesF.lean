-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.EpiFloatV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Shape

/-! ## Ref.SoftmaxStrictV5RulesF -/

section

public section

/-! # The transfers of 64-bit data are sound (pure V5)

The pack of two `D32` registers into a `D64` (`fpackRule`) and the transfers of `D64` registers
(`p64Rule`: the packed `fma.rn` and `add`, the unpack) are sound under `SiteS`, which gives the
shapes of the instruction's position. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.V5.Cert PTX.V5.Core
open Ref.Epilogue (D32 D64 d32_toValue d32_erealValue d64_halves readPairV_d64)

noncomputable section

variable {L : Launch} {g : Nat}

/-- A `D32` is an `.f32` datum. -/
theorem d32_datum {v : Value} (h : D32 v) : FloatDatum .f32 v := by
  obtain ⟨⟨c, hc⟩, hb, -⟩ := h
  cases v with
  | nan f =>
    right
    simp only [classify] at hc
    split_ifs at hc with hf
    rw [hf]
  | _ =>
    left
    refine ⟨hb, ?_⟩
    simp only [classify] at hc
    split at hc
    · simp_all
    · cases hc

/-- A rule sound under a fact is sound under a stronger one. -/
theorem sound_mono {pc : Nat} {ins : Instr} {r : TypedLocalRule} {P Q : TState → Prop}
    (h : r.Sound Assumptions.all L g pc ins P) (hq : ∀ t, Q t → P t) :
    r.Sound Assumptions.all L g pc ins Q :=
  fun t hp hf hi ht => h t hp hf (hq t hi) ht

/-- The shape of a register at the instruction's position. -/
theorem site_sh {t : TState} {r : Nat} {k : Bool} (hi : SiteS L g t) (h : shAt r t.pc = some k) :
    ∃ v, t.regs r = some v ∧ ShV k v :=
  hi.2 r k h

/-! ## The pack -/

/-- **The pack of two `D32` registers** succeeds and writes its destination. -/
theorem fpack_sound {pc : Nat} {ins : Instr} {r : TypedLocalRule}
    (hemu : Assumptions.emuSites.contains pc = false)
    (hr : fpackRule (shAt · pc) ins.op = some r) :
    r.Sound Assumptions.all L g pc ins (SiteS L g) := by
  obtain ⟨gd, op⟩ := ins
  simp only at hr
  unfold fpackRule at hr
  split at hr
  · rename_i d a b
    split_ifs at hr with h1
    cases hr
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    intro t hp hf hi _
    subst hp
    obtain ⟨x, hx, hdx⟩ := site_sh hi h1.1
    obtain ⟨y, hy, hdy⟩ := site_sh hi h1.2
    have hrule : MoveInstr.rule ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩ =
        some .threadMove := rfl
    have he := Ref.Epilogue.exec_pack (L := L) (g := g) (t := t) hrule rfl rfl rfl rfl hx hy
      hdx.2.1 hdy.2.1
    refine ⟨_, (plain_exec hemu (fun _ h => Op.noConfusion h)
      (fun _ h => Op.noConfusion h)).trans he, by simp [PTX.next, setReg], by
        simpa [PTX.next, setReg] using hf, fun _ _ h => by simp at h, fun r hr => ?_⟩
    have hne : r ≠ d := by simpa [TypedLocalRule.writes] using hr
    simp [PTX.next, setReg, Function.update_of_ne hne]
  · cases hr

/-! ## The unpack -/

/-- **The unpack of a `D64` register** succeeds and writes two data. -/
theorem unpack64_sound {pc lo hi a : Nat} {gd : Option (Nat × Bool)}
    (hemu : Assumptions.emuSites.contains pc = false) (ha : shAt a pc = some true) :
    TypedLocalRule.Sound Assumptions.all L g pc
      ⟨gd, .move ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩⟩
      { length := 1, needs := [], outputs := [(lo, .floatData .f32), (hi, .floatData .f32)] }
      (SiteS L g) := by
  intro t hp hf hsi _
  subst hp
  obtain ⟨v, hv, hdv⟩ := site_sh hsi ha
  have he := Ref.Epilogue.exec_unpack (L := L) (g := g) (t := t)
    (m := ⟨.unpack, .int .b 64, [some lo, some hi], [.reg a]⟩) rfl rfl rfl rfl rfl hv hdv
  have hd := split_d32 hdv
  refine ⟨_, (plain_exec hemu (fun _ h => Op.noConfusion h)
    (fun _ h => Op.noConfusion h)).trans he, by simp [PTX.next, setReg], by
      simpa [PTX.next, setReg] using hf, fun r tg h => ?_, fun r hr => ?_⟩
  · simp only [List.lookup_cons, List.lookup_nil] at h
    by_cases hrh : r = hi
    · subst hrh
      refine ⟨(splitValue 64 v).2, by simp [PTX.next, setReg], ?_⟩
      split at h <;> (try split at h) <;> cases h <;> exact d32_datum hd.2
    · have hrl : r = lo := by
        split at h
        · exact beq_iff_eq.mp ‹_›
        · split at h
          · exact absurd (beq_iff_eq.mp ‹_›) hrh
          · cases h
      subst hrl
      have htg : tg = .floatData .f32 := by simp at h; exact h.symm
      subst htg
      exact ⟨(splitValue 64 v).1, by simp [PTX.next, setReg, Function.update_of_ne hrh],
        d32_datum hd.1⟩
  · simp only [TypedLocalRule.writes, List.map_cons, List.map_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [PTX.next, setReg, Function.update_of_ne hr.1, Function.update_of_ne hr.2]

/-! ## The packed `fma.rn` -/

theorem roundVal_f32_total (m : FloatRound) (v : FVal) :
    ∃ r, FloatFmt.f32.layout.roundVal m.mode false v = some r := by
  apply Option.isSome_iff_exists.mp
  cases v with
  | fin q =>
    cases m <;>
      simp [Layout.roundVal, Layout.roundFtz, FloatRound.mode, FloatFmt.layout,
        Layout.round, RoundMode.applies, RoundMode.away] <;>
      split_ifs <;> rfl
  | _ => rfl

/-- Core's packed `fma.rn` of three registers whose halves are data writes a pair of data. -/
theorem packedFma_core {t : TState} {d a b c : Nat} {va vb vc : Value} {x0 x1 y0 y1 z0 z1 : FVal}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) (hc : t.regs c = some vc)
    (ha0 : classify .f32 (splitValue 64 va).1 = .ok x0)
    (ha1 : classify .f32 (splitValue 64 va).2 = .ok x1)
    (hb0 : classify .f32 (splitValue 64 vb).1 = .ok y0)
    (hb1 : classify .f32 (splitValue 64 vb).2 = .ok y1)
    (hc0 : classify .f32 (splitValue 64 vc).1 = .ok z0)
    (hc1 : classify .f32 (splitValue 64 vc).2 = .ok z1) :
    ∃ v, execLocal L g t (.float (packedFma d (.reg a) (.reg b) (.reg c))) =
      .ok (PTX.next (setReg t d v)) ∧ (VTag.floatDataPair).sat v := by
  have hva : readValue L g t 64 (.reg a) = .ok va := by simp [readValue, readReg, ha, pure,
    Except.pure]
  have hvb : readValue L g t 64 (.reg b) = .ok vb := by simp [readValue, readReg, hb, pure,
    Except.pure]
  have hvc : readValue L g t 64 (.reg c) = .ok vc := by simp [readValue, readReg, hc, pure,
    Except.pure]
  obtain ⟨r0, h0⟩ := roundVal_f32_total .rn ((x0.mul y0).add .rn z0)
  obtain ⟨r1, h1⟩ := roundVal_f32_total .rn ((x1.mul y1).add .rn z1)
  refine ⟨.pair (r0.toValue .f32) (r1.toValue .f32), ?_,
    _, _, rfl, toValue_datum _, toValue_datum _⟩
  rw [show execLocal L g t (.float (packedFma d (.reg a) (.reg b) (.reg c))) =
    execFloat L g t (packedFma d (.reg a) (.reg b) (.reg c)) from rfl]
  have lane (x y z r : FVal)
      (hr : FloatFmt.f32.layout.roundVal .rn false ((x.mul y).add .rn z) = some r) :
      (packedFma d (.reg a) (.reg b) (.reg c)).lane [x, y, z] = some (.val r) := by
    have hRule : (packedFma d (.reg a) (.reg b) (.reg c)).rule = some .threadFloat := rfl
    rw [FloatInstr.lane, hRule]
    simp [packedFma, FloatInstr.ieee, FloatInstr.arith,
      FloatInstr.flushIn, FloatRound.mode, hr, guard]
  have hl0 := lane _ _ _ _ h0
  have hl1 := lane _ _ _ _ h1
  unfold packedFma at hl0 hl1
  simp only [execFloat, packedFma, boolCombine, FloatFmt.bytes, floatLane,
    hva, hvb, hvc, ha0, ha1, hb0, hb1, hc0, hc1, hl0, hl1, List.map, List.zip, List.zipWith,
    List.length_cons, List.length_nil, List.isEmpty_nil, List.mapM_cons, List.mapM_nil,
    List.range_succ, List.range_zero, List.nil_append, List.cons_append, Nat.reduceAdd,
    Nat.reduceMul, Nat.reduceEqDiff, bind, Except.bind, pure, Except.pure, ↓reduceIte]

/-- The ideal packed `fma` of three `D64` registers declines or writes a pair of data. -/
theorem fma2_ideal {t : TState} {d a b c : Nat} {va vb vc : Value} (ha : t.regs a = some va)
    (hb : t.regs b = some vb) (hc : t.regs c = some vc) (hda : D64 va) (hdb : D64 vb)
    (hdc : D64 vc) :
    execIdealFloat L g t (.float (packedFma d (.reg a) (.reg b) (.reg c))) = none ∨
      ∃ v, execIdealFloat L g t (.float (packedFma d (.reg a) (.reg b) (.reg c))) =
        some (.ok (PTX.next (setReg t d v))) ∧ (VTag.floatDataPair).sat v := by
  simp only [execIdealFloat, packedFma, V5.Step.readERealPair_reg ha,
    V5.Step.readERealPair_reg hb, V5.Step.readERealPair_reg hc]
  rcases readPairV_d64 hda with h0 | ⟨⟨x0, x1⟩, h0⟩
  · simp [h0, bindRead]
  rcases readPairV_d64 hdb with h1 | ⟨⟨y0, y1⟩, h1⟩
  · simp [h0, h1, bindRead]
  rcases readPairV_d64 hdc with h2 | ⟨⟨z0, z1⟩, h2⟩
  · simp [h0, h1, h2, bindRead]
  simp only [h0, h1, h2, bindRead]
  split
  · exact .inr ⟨_, rfl, _, _, rfl, erealValue_datum _, erealValue_datum _⟩
  · exact .inl rfl

/-- **The packed `fma.rn` of three `D64` registers** succeeds and writes a pair of data. -/
theorem fma2_sound {pc d a b c : Nat} {gd : Option (Nat × Bool)}
    (hemu : Assumptions.emuSites.contains pc = false) (h6 : pc ≠ 600) (h8 : pc ≠ 807)
    (h2 : pc ≠ 2562) (ha : shAt a pc = some true) (hb : shAt b pc = some true)
    (hc : shAt c pc = some true) :
    (TypedLocalRule.write [] d .floatDataPair).Sound Assumptions.all L g pc
      ⟨gd, .float (packedFma d (.reg a) (.reg b) (.reg c))⟩ (SiteS L g) := by
  apply write_sound
  intro t hp _ hi _
  left
  subst hp
  obtain ⟨va, hva, hda⟩ := site_sh hi ha
  obtain ⟨vb, hvb, hdb⟩ := site_sh hi hb
  obtain ⟨vc, hvc, hdc⟩ := site_sh hi hc
  simp only
  rw [exec_dispatch hemu]
  have hF : FloatForm.ofOp (.float (packedFma d (.reg a) (.reg b) (.reg c))) =
      some .fmaRnF32x2 := by simp [FloatForm.ofOp, packedFma]
  have h1 : Assumptions.idealArith.localRule L g t
      (.float (packedFma d (.reg a) (.reg b) (.reg c))) =
      execIdealFloat L g t (.float (packedFma d (.reg a) (.reg b) (.reg c))) :=
    idealReal_localRule_of hF (by simp)
  rcases fma2_ideal (L := L) (g := g) hva hvb hvc hda hdb hdc with hn | ⟨v, he, hv⟩
  · obtain ⟨n1, n2, n3⟩ := singles_none (L := L) (g := g) (t := t)
      (op := .float (packedFma d (.reg a) (.reg b) (.reg c))) h6 h8 h2
    have n4 : Assumptions.approx.localRule L g t
        (.float (packedFma d (.reg a) (.reg b) (.reg c))) = none :=
      approxExact_localRule_none fun f h => by rw [approx_none_of_float hF] at h; cases h
    have n5 : Assumptions.bf16Exact.localRule L g t
        (.float (packedFma d (.reg a) (.reg b) (.reg c))) = none := rfl
    obtain ⟨x0, hx0⟩ := (d64_halves hda).1
    obtain ⟨x1, hx1⟩ := (d64_halves hda).2
    obtain ⟨y0, hy0⟩ := (d64_halves hdb).1
    obtain ⟨y1, hy1⟩ := (d64_halves hdb).2
    obtain ⟨z0, hz0⟩ := (d64_halves hdc).1
    obtain ⟨z1, hz1⟩ := (d64_halves hdc).2
    obtain ⟨v, he, hv⟩ := packedFma_core (L := L) (g := g) (d := d) hva hvb hvc hx0 hx1 hy0 hy1
      hz0 hz1
    rw [h1, hn, n4, n1, n2, n3, n5]
    exact ⟨v, he, hv⟩
  · rw [h1, he]
    exact ⟨v, rfl, hv⟩

/-! ## The packed `add` -/

/-- **`add.f32x2` without a rounding modifier of two `D64` registers** writes a pair of data. -/
theorem add2_sound {pc d a b : Nat} {gd : Option (Nat × Bool)}
    (hemu : Assumptions.emuSites.contains pc = false) (hdp : declinePc pc = true)
    (hc : kernel.code[pc]? = some ⟨gd, .float (decl2F d a b)⟩)
    (ha : shAt a pc = some true) (hb : shAt b pc = some true) :
    (TypedLocalRule.write [] d .floatDataPair).Sound Assumptions.all L g pc
      ⟨gd, .float (decl2F d a b)⟩ (SiteS L g) := by
  apply write_sound
  intro t hp _ hi _
  left
  subst hp
  obtain ⟨va, hva, hda⟩ := site_sh hi ha
  obtain ⟨vb, hvb, hdb⟩ := site_sh hi hb
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (hi.1.1.1.1 hdp _ hc)
  rw [exec_ideal hemu (f := .addRnF32x2) rfl (by simp) he]
  rw [V5.Step.execIdeal_add2 rfl rfl rfl rfl hva hvb] at he
  have hr : ∀ r, V5.Step.idealPair addEReal va vb = some r →
      ∃ v, r = .ok v ∧ (VTag.floatDataPair).sat v := by
    intro r hr
    simp only [V5.Step.idealPair] at hr
    rcases readPairV_d64 hda with h1 | ⟨⟨x0, x1⟩, h1⟩
    · rw [h1] at hr; cases hr
    rcases readPairV_d64 hdb with h2 | ⟨⟨y0, y1⟩, h2⟩
    · rw [h1, h2] at hr; cases hr
    rw [h1, h2] at hr
    simp only [bindRead] at hr
    split at hr
    · cases hr
      exact ⟨_, rfl, _, _, rfl, erealValue_datum _, erealValue_datum _⟩
    · cases hr
  cases hi2 : V5.Step.idealPair addEReal va vb with
  | none => rw [hi2] at he; cases he
  | some r =>
    rw [hi2] at he
    obtain ⟨v, rfl, hv⟩ := hr r hi2
    cases he
    exact ⟨v, rfl, hv⟩

/-! ## The transfers of `D64` registers -/

/-- **The transfers of `D64` registers are sound.** -/
theorem p64_sound {pc : Nat} {ins : Instr} {r : TypedLocalRule}
    (hc : kernel.code[pc]? = some ins) (hemu : Assumptions.emuSites.contains pc = false)
    (h6 : pc ≠ 600) (h8 : pc ≠ 807) (h2 : pc ≠ 2562)
    (hdp : declineOp ins.op = true → declinePc pc = true)
    (hr : p64Rule (shAt · pc) ins.op = some r) :
    r.Sound Assumptions.all L g pc ins (SiteS L g) := by
  obtain ⟨gd, op⟩ := ins
  simp only at hr hdp
  unfold p64Rule at hr
  split at hr
  · rename_i f
    split at hr
    · rename_i d a b c _ _
      split_ifs at hr with h1
      cases hr
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨⟨rfl, ha⟩, hb⟩, hc'⟩ := h1
      exact fma2_sound hemu h6 h8 h2 ha hb hc'
    · rename_i d a b _ _
      split_ifs at hr with h1
      cases hr
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨rfl, ha⟩, hb⟩ := h1
      exact add2_sound hemu (hdp rfl) hc ha hb
    · cases hr
  · rename_i lo hi a
    split_ifs at hr with h1
    cases hr
    exact unpack64_sound hemu (beq_iff_eq.mp h1)
  · cases hr

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end
