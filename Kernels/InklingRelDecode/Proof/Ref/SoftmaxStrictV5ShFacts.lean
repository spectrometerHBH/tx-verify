-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Regs
public import Kernels.InklingRelDecode.Proof.Ref.EpiFloatExecV5
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5Blk
public import Kernels.InklingRelDecode.Proof.Ref.Mma
public import Kernels.InklingRelDecode.Proof.Ref.Softmax
import Kernels.InklingRelDecode.Proof.Ref.PrologueKit
import Lemmas.V5.Step.Combinators
import Tactics.KernelRfl
public import Lemmas.V5.Core.Tmpl
public import Lemmas.Isa.Tmpl
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxV5Ev
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5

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

/-! ## Ref.SoftmaxStrictV5Typed -/

section

public section

/-! # The typed invariant of the softmax's concrete states (pure V5)

`Inv L t`: the thread is at a position of the softmax (`inDom`) at no sub-step, with no pending
access and no fault, its registers have the tags (`TabOk`), even words (`EvOk`) and shapes
(`ShOk`) of the table at that position, and the scale (and at pc 600 the dividend) of `Val`.

`tau_inv`: a local step from a state of the invariant whose lane facts hold (`LaneR`) keeps the
invariant, given the soundness of the table's transfers (`RulesOk`). `tau_ok`: such a state at a
local instruction takes a local step (so a local step is never undefined behaviour there). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame

noncomputable section

variable {L : Launch} {g : Nat}

/-- The even words of position `pc`. -/
@[expose] def EvOk (pc : Nat) (t : TState) : Prop := ∀ r, evenAt r pc = true → EvenReg t r

/-- **The typed invariant** of the softmax's concrete states. -/
@[expose] def Inv (L : Launch) (t : TState) : Prop :=
  inDom t.pc = true ∧ t.fault = none ∧ t.sub = 0 ∧ t.acc = [] ∧ TabOk t.pc t ∧ EvOk t.pc t ∧
    Val L t ∧ ShOk t.pc t

/-! ## Code facts -/

/-- The facts of one instruction the invariant's steps read: no branch to pc 600, a branch's
guard is a predicate, a span of one but at a software `exp2` block, no write of the scale
register 525, and the only instruction before pc 600 is the local move of pc 599. -/
@[expose] def factIns (pc : Nat) (ins : Instr) : Bool :=
  if ins.op.isLocal then
    match ins.op with
    | .bra tgt _ => tgt != 600 && !Assumptions.emuSites.contains pc &&
        checkGuard (envAt pc (ins.guard.map Prod.fst).toList) ins.guard
    | op => !(wsAt pc (envAt pc (srcRegs op)) op).contains 525 &&
        (spanAt pc op == 1 || (Assumptions.emuSites.contains pc && spanAt pc op == 11))
  else !(eventWrites ins.op).contains 525 && pc != 599 && (pc != 2565 || ins.guard.isNone)

/-- The facts of the code from position `pc` on. -/
@[expose] def factFrom : Nat → List Instr → Bool
  | _, [] => true
  | pc, ins :: rest =>
    (!inDom pc || factIns pc ins) && (Nat.blt 2565 pc || factFrom (pc + 1) rest)

set_option maxRecDepth 100000 in
theorem fact_from : factFrom 574 (kernel.code.drop 574) = true := by decide +kernel

private theorem factFrom_at : ∀ {pc : Nat} {l : List Instr}, factFrom pc l = true →
    ∀ (k : Nat) (ins : Instr), l[k]? = some ins → inDom (pc + k) = true → pc + k ≤ 2565 →
      factIns (pc + k) ins = true
  | _, [], _, _, _, h, _, _ => by simp at h
  | pc, i :: l, h, k, ins, hk, hd, hle => by
    simp only [factFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not,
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
      · have := factFrom_at h2 k ins hk (by rw [show pc + 1 + k = pc + (k + 1) by omega]; exact hd)
          (by omega)
        rwa [show pc + 1 + k = pc + (k + 1) by omega] at this

theorem factIns_of {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hd : inDom pc = true) : factIns pc ins = true := by
  obtain ⟨h1, h2⟩ := dom_range hd
  have he : 574 + (pc - 574) = pc := by omega
  have hk : (kernel.code.drop 574)[pc - 574]? = some ins := by
    rw [List.getElem?_drop, he]; exact hc
  have := factFrom_at fact_from (pc - 574) ins hk (by rw [he]; exact hd) (by omega)
  rwa [he] at this

theorem emu_inside {pc : Nat} (h : Assumptions.emuSites.contains pc = true) :
    ∀ q, pc < q → q < pc + 11 → emuIn q = true := by
  intro q h1 h2
  have : ∃ i < 16, pc = 1913 + 11 * i := by
    simp only [Assumptions.emuSites, List.contains_iff_mem, List.mem_map, List.mem_range] at h
    obtain ⟨i, hi, rfl⟩ := h
    exact ⟨i, hi, rfl⟩
  obtain ⟨i, hi, rfl⟩ := this
  simp only [emuIn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  omega

theorem code_599 : kernel.code[599]? =
    some ⟨none, .move ⟨.scalar, .int .b 32, [some 804], [.f32imm 1065353216]⟩⟩ := by
  kernel_rfl

/-! ## Local steps -/

theorem subAcc {t u : TState} {op : Op} (hs : t.sub = 0) (ha : t.acc = [])
    (h : execLocalA Assumptions.all L g t op = .ok u) : u.sub = 0 ∧ u.acc = [] := by
  unfold execLocalA at h
  split at h
  · rename_i v hv
    obtain ⟨a, ham, hr⟩ := List.exists_of_findSome?_eq_some hv
    obtain ⟨_, -, -, hsub, hacc, -⟩ := Ref.Softmax.hooks_ok t a u hs ha ham (h ▸ hr)
    exact ⟨hsub, hacc⟩
  · have fr := Ref.Softmax.localFrameOfRule h
    exact ⟨fr.sub.trans hs, fr.acc.trans ha⟩

private theorem out_tau {t u : TState} {ins : Instr} (hf : t.fault = none)
    (hc : kernel.code[t.pc]? = some ins) (hg : ins.guard = none) (hl : ins.op.isLocal = true)
    (he : execLocalA Assumptions.all L g t ins.op = .ok u) :
    out kernel Assumptions.all L g t = .tau u := by
  simp [out, hf, hc, hg, guardHolds, pure, Except.pure, hl, he]

private theorem run_one {t u : TState}
    (h : PTX.V5.Core.run kernel Assumptions.all L g 1 t = some u) :
    out kernel Assumptions.all L g t = .tau u := by
  simp only [PTX.V5.Core.run, Option.bind] at h
  cases ht : tauStep kernel Assumptions.all L g t with
  | none => rw [ht] at h; cases h
  | some v =>
    rw [ht] at h
    cases h
    unfold tauStep at ht
    split at ht
    · rename_i w hw; cases ht; exact hw
    · cases ht

/-- The registers of a state reached from a typed one keep their tags. -/
theorem tab_next {pc pc' : Nat} {t u : TState} {ws : List Nat}
    (hlt : pc < pc') (hin : ∀ q, pc < q → q < pc' → emuIn q = true) (ht : TabOk pc t)
    (hev : EvOk pc t)
    (hw : EnvTyped (envAt pc' ws) u) (hfr : ∀ r, r ∉ ws → u.regs r = t.regs r)
    (hst : (startsAt pc').all (fun r => ws.contains r || keep r pc pc') = true)
    (hwe : ∀ w ∈ ws, evenAt w pc' = true → EvenReg u w) :
    TabOk pc' u ∧ EvOk pc' u := by
  have hst' : ∀ r, r ∉ ws → (startsAt pc').contains r = true → keep r pc pc' = true := by
    intro r hr hs
    have := List.all_eq_true.mp hst r (List.contains_iff_mem.mp hs)
    simpa [hr] using this
  refine ⟨fun r tg h => ?_, fun r h => ?_⟩
  · by_cases hr : r ∈ ws
    · exact hw r tg (lookup_envAt hr h)
    · rw [hfr r hr]
      cases hs : (startsAt pc').contains r with
      | true =>
        have hk := hst' r hr hs
        simp only [keep, h, Bool.and_eq_true] at hk
        have hk1 := hk.1
        cases h0 : tagAt r pc with
        | none => rw [h0] at hk1; cases hk1
        | some tg0 =>
        rw [h0] at hk1
        have hsub : tg0.sub tg = true := hk1
        obtain ⟨v, hv, hsat⟩ := ht r tg0 h0
        exact ⟨v, hv, VTag.sub_sound hsub hsat⟩
      | false => exact ht r tg (tag_back h hs hlt hin)
  · by_cases hr : r ∈ ws
    · exact hwe r hr h
    · obtain ⟨x, hx, he⟩ := (show EvenReg t r from by
        cases hs : (startsAt pc').contains r with
        | true =>
          have hk := hst' r hr hs
          simp only [keep, h, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hk
          exact hev r hk.2
        | false => exact hev r (even_back h hs hlt hin))
      exact ⟨x, (hfr r hr).trans hx, he⟩

/-- The registers at a branch target keep their tags and even words. -/
private theorem tab_keep {pc pc' : Nat} {t u : TState} (ht : TabOk pc t) (hev : EvOk pc t)
    (hr : u.regs = t.regs) (hk : regList.all (fun r => keep r pc pc') = true) :
    TabOk pc' u ∧ EvOk pc' u := by
  have hk' : ∀ r, (tagAt r pc' ≠ none ∨ evenAt r pc' = true) → keep r pc pc' = true :=
    fun r h => List.all_eq_true.mp hk r (mem_regList h)
  refine ⟨fun r tg h => ?_, fun r h => ?_⟩
  · have hkr := hk' r (.inl (by rw [h]; simp))
    simp only [keep, h, Bool.and_eq_true] at hkr
    have hk1 := hkr.1
    cases h0 : tagAt r pc with
    | none => rw [h0] at hk1; cases hk1
    | some tg0 =>
      rw [h0] at hk1
      obtain ⟨v, hv, hsat⟩ := ht r tg0 h0
      exact ⟨v, by rw [hr]; exact hv, VTag.sub_sound hk1 hsat⟩
  · have hkr := hk' r (.inr h)
    simp only [keep, h, Bool.and_eq_true, Bool.not_true, Bool.false_or] at hkr
    obtain ⟨x, hx, he⟩ := hev r hkr.2
    exact ⟨x, by rw [hr]; exact hx, he⟩

private theorem exec_599 {t : TState} (hpc : t.pc = 599) :
    execLocalA Assumptions.all L g t
      (.move ⟨.scalar, .int .b 32, [some 804], [.f32imm 1065353216]⟩) =
      .ok (PTX.next (setReg t 804 (.bits 32 (BitVec.ofNat 64 1065353216)))) := by
  rw [Ref.Prologue.execLocalA_plain (by rw [hpc]; decide) rfl]
  rfl

private theorem span_of {pc : Nat} {op : Op} {ins : Instr} :
    typedPathSpan (rulesAt pc op) [(pc, ins)] = spanAt pc op := by
  unfold typedPathSpan rulesAt spanAt
  split <;> simp [typedPathSpan, List.lookup]

/-- **A local step keeps the typed invariant.** -/
theorem tau_inv (hR : RulesOk L g) {t t' : TState} (hi : Inv L t) (hl : LaneR L g t)
    (ht : Tau kernel Assumptions.all L g t t') : Inv L t' := by
  obtain ⟨hd, hf, hs, ha, htab, hev, hval, hsh⟩ := hi
  unfold Tau out at ht
  rw [hf] at ht
  cases hc : kernel.code[t.pc]? with
  | none => rw [hc] at ht; cases ht
  | some ins =>
  rw [hc] at ht
  simp only at ht
  have hok := okIns_of hc hd
  have hshi := shIns_of hc hd
  have hfa := factIns_of hc hd
  cases hg : guardHolds t ins.guard with
  | error f => rw [hg] at ht; cases ht
  | ok b =>
  rw [hg] at ht
  have hgs : b = false → ins.guard.isNone = false := by
    intro hb; subst hb
    cases hgi : ins.guard with
    | none => rw [hgi] at hg; simp [guardHolds, pure, Except.pure] at hg
    | some _ => rfl
  -- a skipped guard
  have skip_case : b = false → (inDom (t.pc + 1) = true ∧
      (startsAt (t.pc + 1)).all (keep · t.pc (t.pc + 1)) = true) →
      (startsAt (t.pc + 1)).all (shKeep · t.pc (t.pc + 1)) = true → Inv L (skip t) := by
    intro hb ⟨hd1, hk1⟩ hs1
    obtain ⟨h1, h2⟩ := tab_next (pc := t.pc) (pc' := t.pc + 1) (t := t) (u := skip t) (ws := [])
      (by omega) (fun q h1 h2 => by omega) htab hev (fun _ _ h => by simp [envAt] at h)
      (fun _ _ => rfl) (by simpa using hk1) (fun _ h => by cases h)
    have h3 := sh_next (pc := t.pc) (pc' := t.pc + 1) (t := t) (u := skip t) (ws := [])
      (by omega) (fun q h1 h2 => by omega) hsh (fun _ h => by cases h) (fun _ _ => rfl)
      (by simpa using hs1)
    refine ⟨hd1, by simpa [skip] using hf, rfl, rfl, h1, h2, ⟨hval.1, fun h600 => ?_⟩, h3⟩
    have h599 : t.pc = 599 := by simp [skip] at h600; omega
    rw [h599, code_599] at hc
    cases hc
    exact absurd (hgs hb) (by simp)
  by_cases hloc : ins.op.isLocal = true
  · by_cases hb : ∃ tgt uni, ins.op = .bra tgt uni
    · -- a branch
      obtain ⟨tgt, uni, hbra⟩ := hb
      unfold okIns at hok
      simp only [hloc, ↓reduceIte] at hok
      simp only [hbra, Bool.and_eq_true, Bool.or_eq_true] at hok
      unfold shIns at hshi
      simp only [hloc, ↓reduceIte] at hshi
      simp only [hbra, Bool.and_eq_true, Bool.or_eq_true] at hshi
      unfold factIns at hfa
      simp only [hloc, ↓reduceIte] at hfa
      simp only [hbra, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
        Bool.not_true] at hfa
      cases b with
      | false =>
        cases ht
        rcases hok.2 with h | h
        · exact absurd h (by rw [hgs rfl]; decide)
        · refine skip_case rfl h ?_
          rcases hshi.2 with h' | h'
          · exact absurd h' (by rw [hgs rfl]; decide)
          · exact h'
      | true =>
        simp only [hloc, ↓reduceIte] at ht
        rw [hbra, Ref.Prologue.execLocalA_plain (by simpa using hfa.1.2) rfl] at ht
        have he : execLocal L g t (.bra tgt uni) = .ok { t with pc := tgt } := rfl
        rw [he] at ht
        cases ht
        obtain ⟨h1, h2⟩ := tab_keep (pc' := tgt) (u := { t with pc := tgt }) htab hev rfl
          hok.1.2
        exact ⟨hok.1.1, hf, hs, ha, h1, h2, ⟨hval.1, fun h => absurd h hfa.1.1⟩,
          sh_keep hsh rfl hshi.1⟩
    by_cases hx : ∃ i ts uni, ins.op = .brx i ts uni
    · obtain ⟨i, ts, uni, hbx⟩ := hx
      unfold okIns at hok
      simp only [hloc, ↓reduceIte] at hok
      simp [hbx] at hok
    have hnb : ∀ tgt uni, ins.op ≠ .bra tgt uni := fun tgt uni h => hb ⟨tgt, uni, h⟩
    have hok' : okPlain t.pc ins = true := by
      have : okIns t.pc ins = okPlain t.pc ins := by
        unfold okIns; simp only [hloc, ↓reduceIte]; split
        · exact absurd ‹ins.op = Op.bra _ _› (hnb _ _)
        · exact (hx ⟨_, _, _, ‹ins.op = Op.brx _ _ _›⟩).elim
        · rfl
      rw [← this]; exact hok
    have hshp := shPlain_of hc hd hloc hnb fun i ts uni h => hx ⟨i, ts, uni, h⟩
    have hfa' : (!(wsAt t.pc (envAt t.pc (srcRegs ins.op)) ins.op).contains 525 &&
        (spanAt t.pc ins.op == 1 || (Assumptions.emuSites.contains t.pc &&
          spanAt t.pc ins.op == 11))) = true := by
      unfold factIns at hfa; simp only [hloc, ↓reduceIte] at hfa
      exact hfa
    clear hok hfa hshi
    obtain ⟨gd, op⟩ := ins
    simp only at hnb hloc hfa' hok' hshp hc ht hg hgs skip_case ⊢
    simp only [okPlain, Bool.and_eq_true] at hok'
    obtain ⟨⟨⟨⟨hgn, hdn⟩, hchk⟩, hst⟩, hwe⟩ := hok'
    have hgn' : gd = none := Option.isNone_iff_eq_none.mp hgn
    subst hgn'
    simp only [guardHolds, pure, Except.pure, Except.ok.injEq] at hg
    subst hg
    simp only [hloc, ↓reduceIte] at ht
    cases hex : execLocalA Assumptions.all L g t op with
    | error f => rw [hex] at ht; cases ht
    | ok u =>
    rw [hex] at ht
    simp only [Out.tau.injEq] at ht
    subst ht
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_true,
      beq_iff_eq] at hfa'
    have hsite : SiteS L g t := ⟨⟨hl, hval, hs, ha⟩, hsh⟩
    obtain ⟨u', hrun, hpc', hfu', hty', hfr'⟩ :=
      runPath_typedIdealGo_rules_sound (K := kernel) (A := Assumptions.all) (L := L) (g := g)
        (siteInv := SiteS L g) (path := [(t.pc, ⟨none, op⟩)]) (t := t)
        (Step.checkCodeTable_cons hc Step.checkCodeTable_nil) hchk
        (fun p ins' rule hm hlk => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          unfold rulesAt at hlk
          split at hlk
          · rename_i r hr
            simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hlk
            subst hlk
            exact hR.1 hc hd hr
          · simp at hlk)
        (fun p ins' hm hlk s hsp => by
          simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          have hnr : ruleAt t.pc op = none := by
            unfold rulesAt at hlk
            cases hr : ruleAt t.pc op with
            | none => rfl
            | some r => rw [hr] at hlk; simp at hlk
          exact hR.2 hc hd hloc hnr hnb s hsp)
        (fun n v hn hv => by
          obtain rfl : n = 0 := by simpa using hn
          simp only [PTX.V5.Core.run, Option.some.injEq] at hv
          subst hv; exact hsite)
        rfl hf (envTyped_envAt htab)
    have hu : u' = u := by
      have h1 := run_one hrun
      have h2 := out_tau (L := L) (g := g) hf hc rfl hloc hex
      rw [h1] at h2; cases h2; rfl
    subst hu
    rw [span_of] at hpc'
    obtain ⟨hsu, hau⟩ := subAcc hs ha hex
    have hlt : t.pc < t.pc + spanAt t.pc op := by
      rcases hfa'.2 with h | ⟨-, h⟩ <;> omega
    have hin : ∀ q, t.pc < q → q < t.pc + spanAt t.pc op → emuIn q = true := by
      rcases hfa'.2 with h | ⟨he, h⟩
      · intro q h1 h2; omega
      · rw [h]; exact emu_inside he
    obtain ⟨h1, h2⟩ := tab_next hlt hin htab hev hty' hfr' hst (fun w hw he => by
      have := List.all_eq_true.mp hwe w hw
      simp only [he, Bool.not_true, Bool.false_or, beq_iff_eq] at this
      exact evenOut_sound hc rfl hd
        (fun r hr => hev r (by simpa using (List.mem_filter.mp hr).2)) hex this)
    simp only [shPlain, Bool.and_eq_true] at hshp
    have h3 := sh_next hlt hin hsh (fun w hw k hk => by
      have := List.all_eq_true.mp hshp.2 w hw
      simp only [hk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, List.contains_iff_mem] at this
      rcases this with hm | ⟨rfl, ht⟩
      · exact shOut_sound hsh hex w k hm
      · cases htg : tagAt w (t.pc + spanAt t.pc op) with
        | none => rw [htg] at ht; cases ht
        | some tg =>
          obtain ⟨v, hv, hsat⟩ := h1 w tg htg
          exact ⟨v, hv, tagD32_sat (htg ▸ ht) hsat⟩) hfr' hshp.1
    refine ⟨hpc' ▸ hdn, hfu', hsu, hau, hpc' ▸ h1, hpc' ▸ h2, ⟨?_, fun h600 => ?_⟩, hpc' ▸ h3⟩
    · rw [hfr' 525 (by simpa using hfa'.1)]; exact hval.1
    · have h599 : t.pc = 599 := by
        rcases hfa'.2 with h | ⟨he, h⟩
        · omega
        · rw [h] at hpc'
          have : ∃ i < 16, t.pc = 1913 + 11 * i := by
            simp only [Assumptions.emuSites, List.contains_iff_mem, List.mem_map,
              List.mem_range] at he
            obtain ⟨i, hi, h⟩ := he
            exact ⟨i, hi, h.symm⟩
          omega
      rw [h599, code_599] at hc
      cases hc
      rw [exec_599 h599] at hex
      cases hex
      simp [PTX.next, setReg]
  · -- an event
    cases b with
    | true => simp only [hloc, Bool.false_eq_true, ↓reduceIte] at ht; cases ht
    | false =>
      cases ht
      simp only [okIns, hloc, Bool.false_eq_true, ↓reduceIte, okEvent, Bool.or_eq_true,
        beq_iff_eq, Bool.and_eq_true] at hok
      unfold shIns at hshi
      simp only [hloc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq,
        Bool.and_eq_true] at hshi
      rcases hok with h2565 | ⟨⟨⟨⟨⟨hd1, -⟩, hk⟩, -⟩, -⟩, -⟩
      · unfold factIns at hfa
        simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hfa
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at hfa
        rcases hfa.2 with h | h
        · exact absurd h2565 (by simpa using h)
        · rw [hgs rfl] at h; cases h
      · rcases hk with hk | hk
        · exact absurd hk (by rw [hgs rfl]; decide)
        · refine skip_case rfl ⟨hd1, hk⟩ ?_
          rcases hshi with h' | ⟨⟨h' | h', -⟩, -⟩
          · unfold factIns at hfa
            simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hfa
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at hfa
            rcases hfa.2 with h | h
            · exact absurd h' (by simpa using h)
            · rw [hgs rfl] at h; cases h
          · exact absurd h' (by rw [hgs rfl]; decide)
          · exact h'

/-- A guard whose register has the predicate tag evaluates. -/
theorem guard_ok {t : TState} {pc : Nat} {gd : Option (Nat × Bool)} (ht : TabOk pc t)
    (h : checkGuard (envAt pc (gd.map Prod.fst).toList) gd = true) :
    ∃ b, guardHolds t gd = .ok b := by
  cases gd with
  | none => exact ⟨true, rfl⟩
  | some pn =>
    obtain ⟨p, neg⟩ := pn
    simp only [checkGuard, beq_iff_eq] at h
    obtain ⟨v, hv, b, rfl⟩ := envTyped_envAt ht p .pred h
    exact ⟨b != neg, by simp [guardHolds, readReg, hv, bind, Except.bind, pure, Except.pure]⟩

/-- **A state of the invariant at a local instruction takes a local step**: its next outcome is
no undefined behaviour. -/
theorem tau_ok (hR : RulesOk L g) {t : TState} (hi : Inv L t) (hl : LaneR L g t) {ins : Instr}
    (hc : kernel.code[t.pc]? = some ins) (hloc : ins.op.isLocal = true) :
    ∃ u, out kernel Assumptions.all L g t = .tau u := by
  obtain ⟨hd, hf, hs, ha, htab, hev, hval, hsh⟩ := hi
  have hok := okIns_of hc hd
  have hfa := factIns_of hc hd
  by_cases hb : ∃ tgt uni, ins.op = .bra tgt uni
  · obtain ⟨tgt, uni, hbra⟩ := hb
    unfold factIns at hfa
    simp only [hloc, ↓reduceIte] at hfa
    simp only [hbra, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hfa
    obtain ⟨b, hg⟩ := guard_ok htab hfa.2
    cases b with
    | false => exact ⟨skip t, by simp [out, hf, hc, hg]⟩
    | true =>
      refine ⟨{ t with pc := tgt }, ?_⟩
      have he : execLocalA Assumptions.all L g t ins.op = .ok { t with pc := tgt } := by
        rw [hbra, Ref.Prologue.execLocalA_plain (by simpa using hfa.1.2) rfl]
        rfl
      simp [out, hf, hc, hg, hloc, he]
  by_cases hx : ∃ i ts uni, ins.op = .brx i ts uni
  · obtain ⟨i, ts, uni, hbx⟩ := hx
    unfold okIns at hok
    simp only [hloc, ↓reduceIte] at hok
    simp [hbx] at hok
  have hnb : ∀ tgt uni, ins.op ≠ .bra tgt uni := fun tgt uni h => hb ⟨tgt, uni, h⟩
  have hok' : okPlain t.pc ins = true := by
    have : okIns t.pc ins = okPlain t.pc ins := by
      unfold okIns; simp only [hloc, ↓reduceIte]; split
      · exact absurd ‹ins.op = Op.bra _ _› (hnb _ _)
      · exact (hx ⟨_, _, _, ‹ins.op = Op.brx _ _ _›⟩).elim
      · rfl
    rw [← this]; exact hok
  obtain ⟨gd, op⟩ := ins
  simp only at hnb hloc hok' hc ⊢
  simp only [okPlain, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨hgn, -⟩, hchk⟩, -⟩, -⟩ := hok'
  have hgn' : gd = none := Option.isNone_iff_eq_none.mp hgn
  subst hgn'
  have hsite : SiteS L g t := ⟨⟨hl, hval, hs, ha⟩, hsh⟩
  obtain ⟨u', hrun, -⟩ :=
    runPath_typedIdealGo_rules_sound (K := kernel) (A := Assumptions.all) (L := L) (g := g)
      (siteInv := SiteS L g) (path := [(t.pc, ⟨none, op⟩)]) (t := t)
      (Step.checkCodeTable_cons hc Step.checkCodeTable_nil) hchk
      (fun p ins' rule hm hlk => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        unfold rulesAt at hlk
        split at hlk
        · rename_i r hr
          simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hlk
          subst hlk
          exact hR.1 hc hd hr
        · simp at hlk)
      (fun p ins' hm hlk s hsp => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        have hnr : ruleAt t.pc op = none := by
          unfold rulesAt at hlk
          cases hr : ruleAt t.pc op with
          | none => rfl
          | some r => rw [hr] at hlk; simp at hlk
        exact hR.2 hc hd hloc hnr hnb s hsp)
      (fun n v hn hv => by
        obtain rfl : n = 0 := by simpa using hn
        simp only [PTX.V5.Core.run, Option.some.injEq] at hv
        subst hv; exact hsite)
      rfl hf (envTyped_envAt htab)
  exact ⟨u', run_one hrun⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.SoftmaxStrictV5Rules -/

section

public section

/-! # The transfers of the softmax's table are sound (pure V5)

`rules_ok`: `RulesOk L g` (`Ref/SoftmaxStrictV5Lane.lean`) for a nonzero scale (`ScaleOk`).

A decidable scan of the domain (`scan_ok`) pins every instruction with a transfer to one of the
shapes of `RulesC`/`RulesD` (`shapeB`), or to a software `exp2` site, a single reading, a pack
of `fpackPcs` or a transfer of 64-bit data (`p64Rule`, `RulesF`), and every instruction without
one away from those and from the bf16 conversions (`bfFree`). Each shape is then the lemma of its
kind; the lemmas under `SiteR` hold under the stronger `SiteS`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.Assumption PTX.V5.Cert PTX.V5.Core

noncomputable section

variable {L : Launch} {g : Nat}

/-! ## The pcs of the lane facts -/

theorem lane_pcs {pc : Nat} {i : Instr} (hd : inDom pc = true)
    (hemu : Assumptions.emuSites.contains pc = false) (hc : kernel.code[pc]? = some i) :
    (declineOp i.op = true → declinePc pc = true) ∧ (packOp i.op = true → packPc pc = true) ∧
      ((halfSrcs i.op).isSome = true → halfPc pc = true) := by
  have hr := inDom_range hd
  have hb : ((574 ≤ pc && pc < 2331) || (2560 ≤ pc && pc < 2853)) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [declinePc, hb, hemu, hc, h, Bool.true_and, Bool.not_false]
  · simp only [packPc, hb, hemu, hc, h, Bool.true_and, Bool.not_false]
  · simp only [halfPc, hb, hemu, hc, h, Bool.true_and, Bool.not_false]

/-- The transfer at a pc of no special kind. -/
theorem ruleAt_plain {pc : Nat} {op : Op} (hemu : Assumptions.emuSites.contains pc = false)
    (h6 : pc ≠ 600) (h8 : pc ≠ 807) (h2 : pc ≠ 2562) (hfp : fpackPcs.contains pc = false)
    (hp : p64Rule (shAt · pc) op = none) :
    ruleAt pc op = match op with
      | .float f => floatRule f
      | op => moveRule op := by
  have hs : (pc == 600 || pc == 807 || pc == 2562) = false := by simp [h6, h8, h2]
  simp only [ruleAt, ruleAtWith, hemu, hfp, hs, hp, Bool.false_eq_true, ↓reduceIte]
  cases op <;> rfl

/-- **The shapes of the transfers are sound.** -/
theorem shape_sound {pc : Nat} {ins : Instr} {r : TypedLocalRule}
    (hc : kernel.code[pc]? = some ins) (hd : inDom pc = true)
    (hemu : Assumptions.emuSites.contains pc = false) (h6 : pc ≠ 600) (h8 : pc ≠ 807)
    (h2 : pc ≠ 2562) (hfp : fpackPcs.contains pc = false) (hp : p64Rule (shAt · pc) ins.op = none)
    (hsh : shapeB ins = true)
    (hr : ruleAt pc ins.op = some r) : r.Sound Assumptions.all L g pc ins (SiteR L g) := by
  rw [ruleAt_plain hemu h6 h8 h2 hfp hp] at hr
  obtain ⟨hdp, hpp, hhp⟩ := lane_pcs hd hemu hc
  obtain ⟨gd, op⟩ := ins
  cases gd with
  | some _ => simp [shapeB] at hsh
  | none =>
  cases op with
  | float f =>
    simp only [shapeB] at hsh
    split at hsh
    · rename_i d a b _ _
      rcases Bool.or_eq_true _ _ ▸ hsh with h1 | h1
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
        obtain ⟨⟨ho, ha⟩, hb⟩ := h1
        rcases ho with (rfl | rfl) | rfl
        · replace hr : floatRule (decl1F .add d a b) = some r := hr
          rw [show floatRule (decl1F .add d a b) = some (TypedLocalRule.write
            ((regsOf [a, b]).map (·, .floatData .f32)) d (.floatData .f32)) from rfl] at hr
          cases hr
          exact decline1_sound (Or.inl rfl) ha hb hemu (hdp rfl) hc
        · replace hr : floatRule (decl1F .sub d a b) = some r := hr
          rw [show floatRule (decl1F .sub d a b) = some (TypedLocalRule.write
            ((regsOf [a, b]).map (·, .floatData .f32)) d (.floatData .f32)) from rfl] at hr
          cases hr
          exact decline1_sound (Or.inr (Or.inl rfl)) ha hb hemu (hdp rfl) hc
        · replace hr : floatRule (decl1F .mul d a b) = some r := hr
          rw [show floatRule (decl1F .mul d a b) = some (TypedLocalRule.write
            ((regsOf [a, b]).map (·, .floatData .f32)) d (.floatData .f32)) from rfl] at hr
          cases hr
          exact decline1_sound (Or.inr (Or.inr rfl)) ha hb hemu (hdp rfl) hc
      · split at h1
        · rename_i a' b' _
          obtain rfl := beq_iff_eq.mp h1
          replace hr : floatRule (decl2F d a' b') = some r := hr
          rw [show floatRule (decl2F d a' b') = some (TypedLocalRule.write
            [(a', .floatDataPair), (b', .floatDataPair)] d .floatDataPair) from rfl] at hr
          cases hr
          exact decline2_sound hemu (hdp rfl) hc
        · cases h1
    · rename_i d a _ _
      obtain rfl := beq_iff_eq.mp hsh
      replace hr : floatRule (ex2F d a) = some r := hr
      rw [show floatRule (ex2F d a) = some (TypedLocalRule.write
        ((regsOf [.reg a]).map (·, .floatData .f32)) d (.floatData .f32)) from rfl] at hr
      cases hr
      exact ex2_sound hemu
    · cases hsh
  | cvt c =>
    simp only [shapeB] at hsh
    split at hsh
    · rename_i a b _
      obtain ⟨d, rfl⟩ : ∃ d, c = bf16PackInstr d a b := ⟨c.d, beq_iff_eq.mp hsh⟩
      replace hr : moveRule (.cvt (bf16PackInstr d a b)) = some r := hr
      rw [show moveRule (.cvt (bf16PackInstr d a b)) =
        some (TypedLocalRule.write [] d (.dat 4)) from rfl] at hr
      cases hr
      exact pack_sound hemu (hpp rfl) hc
    · rename_i a _
      obtain ⟨d, rfl⟩ : ∃ d, c = bf16Widen d (.reg a) := ⟨c.d, beq_iff_eq.mp hsh⟩
      replace hr : moveRule (.cvt (bf16Widen d (.reg a))) = some r := hr
      rw [show moveRule (.cvt (bf16Widen d (.reg a))) =
        some (TypedLocalRule.write [] d (.floatData .f32)) from rfl] at hr
      cases hr
      exact widen_sound hemu (hhp rfl) hc
    · cases hsh
  | move m =>
    simp only [shapeB] at hsh
    split at hsh
    · rename_i lo hj a _ _
      obtain rfl := beq_iff_eq.mp hsh
      replace hr : moveRule (.move (unpack32 lo hj a)) = some r := hr
      rw [show moveRule (.move (unpack32 lo hj a)) = some
        { length := 1, needs := [], outputs := [], clobbers := [lo, hj] } from rfl] at hr
      cases hr
      exact unpack_sound hemu (hhp rfl) hc
    · rename_i d a b _ _
      obtain rfl := beq_iff_eq.mp hsh
      replace hr : moveRule (.move (pack32 d a b)) = some r := hr
      rw [show moveRule (.move (pack32 d a b)) = some
        { length := 1, needs := [], outputs := [], clobbers := [d] } from rfl] at hr
      cases hr
      exact pack32_sound hemu (hhp rfl) hc
    · cases hsh
  | _ => simp [shapeB] at hsh

/-! ## The transfers are sound -/

/-- **The transfers of the table are sound** (`RulesOk`), for a nonzero scale and sound packs of
two data into a pair. -/
theorem rules_ok {L : Launch} {g : Nat} (hsc : ScaleOk L) : RulesOk L g := by
  refine ⟨fun {pc ins r} hc hd hr => ?_, fun {pc ins} hc hd _ hr _ => ?_⟩
  · have mono : r.Sound Assumptions.all L g pc ins (SiteR L g) →
        r.Sound Assumptions.all L g pc ins (SiteS L g) := fun h => sound_mono h fun _ h => h.1
    have h := scanIns_of hc hd
    simp only [scanIns, hr] at h
    by_cases he : Assumptions.emuSites.contains pc = true
    · have hr' : ruleAt pc ins.op = emuRule pc := by
        simp only [ruleAt, ruleAtWith, he, ↓reduceIte]
      exact mono (emu_sound he (hr' ▸ hr))
    have he' : Assumptions.emuSites.contains pc = false := by simpa using he
    simp only [he', Bool.false_eq_true, ↓reduceIte] at h
    by_cases h6 : pc = 600
    · subst h6
      simp only [beq_self_eq_true, ↓reduceIte] at h
      obtain rfl := isF_eq h
      replace hr : some (TypedLocalRule.write ((regsOf [.reg 804, .reg 525]).map
        (·, .floatData .f32)) 805 (.floatData .f32)) = some r := hr
      cases hr
      exact mono (single600_sound hsc)
    by_cases h8 : pc = 807
    · subst h8
      simp only [beq_self_eq_true, ↓reduceIte, show (807 == 600) = false from rfl,
        Bool.false_eq_true] at h
      obtain rfl := isF_eq h
      replace hr : some (TypedLocalRule.write ((regsOf [.reg 498]).map
        (·, .floatData .f32)) 499 (.floatData .f32)) = some r := hr
      cases hr
      exact mono single807_sound
    by_cases h2 : pc = 2562
    · subst h2
      simp only [beq_self_eq_true, ↓reduceIte, show (2562 == 600) = false from rfl,
        show (2562 == 807) = false from rfl, Bool.false_eq_true] at h
      obtain rfl := isF_eq h
      replace hr : some (TypedLocalRule.write ((regsOf [.reg 1915]).map
        (·, .floatData .f32)) 1759 (.floatData .f32)) = some r := hr
      cases hr
      exact mono single2562_sound
    have n6 : (pc == 600) = false := by simpa using h6
    have n8 : (pc == 807) = false := by simpa using h8
    have n2 : (pc == 2562) = false := by simpa using h2
    simp only [n6, n8, n2, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h
    have hs : (pc == 600 || pc == 807 || pc == 2562) = false := by simp [n6, n8, n2]
    by_cases hf : fpackPcs.contains pc = true
    · have hr' : ruleAt pc ins.op = fpackRule (shAt · pc) ins.op := by
        simp only [ruleAt, ruleAtWith, he', hs, hf, Bool.false_eq_true, ↓reduceIte]
      exact fpack_sound he' (hr' ▸ hr)
    have hf' : fpackPcs.contains pc = false := by simpa using hf
    obtain ⟨hdp, -, -⟩ := lane_pcs hd he' hc
    cases hp : p64Rule (shAt · pc) ins.op with
    | some r' =>
      have hr' : ruleAt pc ins.op = some r' := by
        simp only [ruleAt, ruleAtWith, he', hs, hf', hp, Bool.false_eq_true, ↓reduceIte]
      rw [hr'] at hr
      cases hr
      exact p64_sound hc he' h6 h8 h2 hdp hp
    | none =>
    rcases h with (h | h) | h
    · exact absurd h hf
    · simp [hp] at h
    · exact mono (shape_sound hc hd he' h6 h8 h2 hf' hp h hr)
  · have h := scanIns_of hc hd
    simp only [scanIns, hr, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨he, h6⟩, h8⟩, h2⟩, hb⟩ := h
    exact op_rules he h6 h8 h2 hb

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.SoftmaxStrictV5Entry -/

section

public section

/-! # The typed invariant at the entry of the softmax's strict window (pure V5)

At pc 574, the first position of the window, the table names the predicates 3 and 177, the
16-bit word 199, the 32-bit words `entryWords`, the 64-bit words 2019, 2023 and 2024 (2019 an
even one), and no shape (`entryTag`, `tag_574`, `even_574`, `sh_574`, by kernel decision over
the table's registers). `EntryTags L t` is what the window needs of the registers there, with
the scale parameter in register 525; `entry_inv`: a state at pc 574 at no sub-step, with no
pending access and no fault, whose registers satisfy `EntryTags`, satisfies `Inv`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5.Core PTX.V5.Cert

noncomputable section

/-- The 32-bit words of the window's entry. -/
@[expose] def entryWords : List Nat :=
  [462, 463, 464, 478, 481, 482, 483, 484, 485, 486, 487, 490, 491, 525, 527, 532, 533, 610,
    666, 792, 1912]

/-- The tags of the table at pc 574. -/
@[expose] def entryTag (r : Nat) : Option VTag :=
  if r ∈ [3, 177] then some .pred
  else if r = 199 then some (.bits 16)
  else if r ∈ entryWords then some (.bits 32)
  else if r ∈ [2019, 2023, 2024] then some (.bits 64)
  else none

theorem tag_574_list : ∀ r ∈ regList, tagAt r 574 = entryTag r := by decide +kernel

theorem even_574_list : ∀ r ∈ regList, evenAt r 574 = (r == 2019) := by decide +kernel

theorem sh_574_list : ∀ r ∈ shRegList, shAt r 574 = none := by decide +kernel

/-- The tag of a register at pc 574 is its `entryTag`. -/
theorem tag_574 {r : Nat} {tg : VTag} (h : tagAt r 574 = some tg) : entryTag r = some tg := by
  rw [← tag_574_list r (mem_regList (Or.inl (by rw [h]; simp)))]; exact h

/-- The only even word at pc 574 is register 2019. -/
theorem even_574 {r : Nat} (h : evenAt r 574 = true) : r = 2019 := by
  have := even_574_list r (mem_regList (Or.inr h))
  rw [h] at this
  exact (beq_iff_eq.mp this.symm)

/-- No register has a shape at pc 574. -/
theorem sh_574 (r : Nat) : shAt r 574 = none := by
  by_cases h : shAt r 574 = none
  · exact h
  · exact sh_574_list r (mem_shRegList h)

/-- **What the window needs of the registers at its entry.** -/
structure EntryTags (L : Launch) (t : TState) : Prop where
  pred : ∀ r ∈ [3, 177], ∃ b, t.regs r = some (.pred b)
  half : ∃ x, t.regs 199 = some (.bits 16 x)
  word : ∀ r ∈ entryWords, ∃ x, t.regs r = some (.bits 32 x)
  wide : ∀ r ∈ [2019, 2023, 2024], ∃ x, t.regs r = some (.bits 64 x)
  even : ∃ x : BitVec 64, t.regs 2019 = some (.bits 64 x) ∧ x.toNat % 2 = 0
  scale : t.regs 525 = some (Softmax.Data.scaleVal L)

theorem tabOk_entry {L : Launch} {t : TState} (h : EntryTags L t) : TabOk 574 t := by
  intro r tg ht
  have he := tag_574 ht
  unfold entryTag at he
  split_ifs at he with h1 h2 h3 h4 <;> cases he
  · obtain ⟨b, hb⟩ := h.pred r h1; exact ⟨_, hb, b, rfl⟩
  · subst h2; obtain ⟨x, hx⟩ := h.half; exact ⟨_, hx, x, rfl⟩
  · obtain ⟨x, hx⟩ := h.word r h3; exact ⟨_, hx, x, rfl⟩
  · obtain ⟨x, hx⟩ := h.wide r h4; exact ⟨_, hx, x, rfl⟩

/-- **The typed invariant at the window's entry.** -/
theorem entry_inv {L : Launch} {t : TState} (hpc : t.pc = 574) (hf : t.fault = none)
    (hs : t.sub = 0) (ha : t.acc = []) (h : EntryTags L t) : Inv L t := by
  refine ⟨by rw [hpc]; decide, hf, hs, ha, hpc ▸ tabOk_entry h, ?_, ⟨h.scale, ?_⟩, ?_⟩
  · intro r hr
    rw [hpc] at hr
    rw [even_574 hr]
    exact h.even
  · intro h600; rw [hpc] at h600; cases h600
  · intro r k hk
    rw [hpc, sh_574] at hk
    cases hk

/-- A 32-bit word `b32 n` is a 32-bit word. -/
theorem bits32_of_b32 {t : TState} {r n : Nat} (h : t.regs r = some (b32 n)) :
    ∃ x, t.regs r = some (.bits 32 x) := ⟨_, h⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.SoftmaxStrictV5Ev -/

section

public section

/-! # The typed invariant across the softmax's events (pure V5)

`SWf ev`: what the window assumes of the lane's events (the native form of the legacy `LWf`): the
words of the `tcgen05.ld`s are `D32`, the warp broadcasts of 1261 and 2603 return a word, the
shared load of 2252 and the butterfly shuffles return `D32` data, and the bias loads rebuild.

`ev_inv`: an event of the window whose guard holds (pc 2565 excepted), fired from a state of the
invariant under `SWf`, continues in a state of the invariant. A guarded event whose guard fails is
a local skip, kept by `tau_inv`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.EventFrame
open Ref.Epilogue (D32)

noncomputable section

variable {L : Launch} {g : Nat}

/-- **The events the window assumes well-formed.** -/
structure SWf (e : Event) : Prop where
  /-- The words the `tcgen05.ld`s (pcs 1265, 2260, 2607) return are `D32`. -/
  tc : ∀ a vals sh, e.pc ∈ [1265, 2260, 2607] → e.kind = .tc (.ld a vals sh) →
    ∀ v ∈ vals, D32 v
  /-- The warp broadcasts of the pcs 1261 and 2603 return a 32-bit word. -/
  idx : e.pc = 1261 ∨ e.pc = 2603 → ∀ m av bv cv recv ok,
    e.kind = .shfl m av bv cv recv ok → ∃ x, recv = b32 x
  /-- The shared load of the row sums (pc 2252) returns a `D32` datum. -/
  ld : e.pc = 2252 → ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ D32 v
  /-- The loads of the bias words (the preloads and the loop's) return a datum. -/
  bias : e.pc % 2 = 0 → (680 ≤ e.pc ∧ e.pc ≤ 806 ∨ 1124 ≤ e.pc ∧ e.pc ≤ 1250) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v
  /-- The butterfly shuffles of the maxima and the sums return `D32` data. -/
  bfly : e.pc ∈ [1838, 2234, 2242, 2244, 2246, 2248, 2253, 2255] →
    ∀ m av bv cv recv ok, e.kind = .shfl m av bv cv recv ok → D32 recv

/-! ## The window's event forms -/

/-- The destination of a full shuffle of one register without a validity predicate. -/
@[expose] def shflD (w : WarpInstr) : Option Nat :=
  match w.rule, w.kind, w.dsts, w.srcs, w.mask with
  | some .threadShfl, .shfl _, [some d], [_, _, _], some _ => some d
  | _, _, _, _, _ => none

/-- The destination of a weak load of one register through a register address. -/
@[expose] def loadD (a : MemAccess) : Option Nat :=
  match a.rule, a.locSpace?, a.addr.base, a.kind, a.sem, a.nc, a.dsts with
  | some .threadAccess, some _, .reg _ _, .load, .weak, false, [some d] => some d
  | _, _, _, _, _, _, _ => none

/-- A position of the bias loads. -/
@[expose] def biasPc (pc : Nat) : Bool :=
  pc % 2 == 0 && (680 ≤ pc && pc ≤ 806 || 1124 ≤ pc && pc ≤ 1250)

/-- **The event forms of the window**, with the positions `SWf` speaks of. -/
@[expose] def evOk (pc : Nat) : Op → Bool
  | .setMaxReg .. | .barSync .. | .barSyncN .. | .tcWaitLd | .tcWaitSt | .tcSt .. => true
  | .mbarWait .. => true
  | .mbarArrive _ _ _ _ cl _ _ st => !cl && st.isNone
  | .tcLd _ _ sh red => red.isNone && [1265, 2260].contains pc &&
      match sh with
      | .packed16 _ => false
      | _ => true
  | .warp w => (shflD w).isSome &&
      (pc == 1261 || [1838, 2234, 2242, 2244, 2246, 2248, 2253, 2255].contains pc)
  | .mem a => match a.kind with
    | .store => a.srcs.length == 1
    | .load => (loadD a).isSome && (pc == 2252 || (biasPc pc && a.space == some .global))
    | _ => false
  | _ => false

/-- The event forms of the code from position `pc` on. -/
@[expose] def evFrom : Nat → List Instr → Bool
  | _, [] => true
  | pc, ins :: rest =>
    (!inDom pc || ins.op.isLocal || pc == 2565 || evOk pc ins.op) &&
      (Nat.blt 2565 pc || evFrom (pc + 1) rest)

set_option maxRecDepth 100000 in
theorem ev_from : evFrom 574 (kernel.code.drop 574) = true := by decide +kernel

private theorem evFrom_at : ∀ {pc : Nat} {l : List Instr}, evFrom pc l = true →
    ∀ (k : Nat) (ins : Instr), l[k]? = some ins → inDom (pc + k) = true → pc + k ≤ 2565 →
      (ins.op.isLocal || pc + k == 2565 || evOk (pc + k) ins.op) = true
  | _, [], _, _, _, h, _, _ => by simp at h
  | pc, i :: l, h, k, ins, hk, hd, hle => by
    simp only [evFrom, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      rw [Nat.add_zero] at hd ⊢
      rcases h1 with ((h1 | h1) | h1) | h1
      · rw [hd] at h1; cases h1
      · simp [h1]
      · simp [h1]
      · simp [h1]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      rcases h2 with h2 | h2
      · omega
      · have := evFrom_at h2 k ins hk (by rw [show pc + 1 + k = pc + (k + 1) by omega]; exact hd)
          (by omega)
        rwa [show pc + 1 + k = pc + (k + 1) by omega] at this

theorem evOk_of {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hd : inDom pc = true) (hl : ins.op.isLocal = false) (h2565 : pc ≠ 2565) :
    evOk pc ins.op = true := by
  obtain ⟨h1, h2⟩ := dom_range hd
  have he : 574 + (pc - 574) = pc := by omega
  have hk : (kernel.code.drop 574)[pc - 574]? = some ins := by
    rw [List.getElem?_drop, he]; exact hc
  have := evFrom_at ev_from (pc - 574) ins hk (by rw [he]; exact hd) (by omega)
  rw [he] at this
  simpa [hl, h2565] using this

/-! ## The continuations -/

/-- **A good continuation of an event** of `op` at `pc` from `t`: at the next position, no
pending access, no fault, the registers outside the writes kept, the written ones of the event's
tags (`evTags`), and the words of a `tcgen05.ld` `D32`. -/
@[expose] def EvGood (pc : Nat) (op : Op) (t u : TState) : Prop :=
  u.pc = t.pc + 1 ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = none ∧
    (∀ r, r ∉ eventWrites op → u.regs r = t.regs r) ∧ EnvTyped (evTags pc op) u ∧
    ∀ ds ta sh red, op = .tcLd ds ta sh red → ∀ w ∈ eventWrites op, ∃ v, u.regs w = some v ∧
      D32 v

private theorem good_next {pc : Nat} {op : Op} {t : TState} (hs : t.sub = 0) (ha : t.acc = [])
    (hf : t.fault = none) (hev : evTags pc op = [])
    (htc : ∀ ds ta sh red, op ≠ .tcLd ds ta sh red) : EvGood pc op t (next t) :=
  ⟨rfl, hs, ha, hf, fun _ _ => rfl, (by rw [hev]; intro r tg h; cases h),
    fun ds ta sh red h => absurd h (htc ds ta sh red)⟩

theorem setRegs_get (t : TState) :
    ∀ (ds : List Nat) (vs : List Value), ds.length = vs.length →
      ∀ r ∈ ds, ∃ v ∈ vs, (setRegs t ds vs).regs r = some v
  | [], _, _, r, h => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | d :: ds, v :: vs, hl, r, hr => by
    simp only [setRegs]
    by_cases hm : r ∈ ds
    · obtain ⟨x, hx, he⟩ := setRegs_get (setReg t d v) ds vs (by simpa using hl) r hm
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩
    · have hrd : r = d := by simpa [hm] using hr
      subst hrd
      refine ⟨v, List.mem_cons_self, ?_⟩
      rw [setRegs_regs_of_not_mem hm]
      simp [setReg]

/-- The continuation of a shuffle. -/
theorem fires_shflD {t : TState} {w : WarpInstr} {d pc : Nat} {e : Event} {u : TState}
    (hw : shflD w = some d) (hf : Fires pc (warpTmpl L g t w) e (some u)) :
    w.dsts = [some d] ∧ (∃ m, w.kind = .shfl m) ∧
      ∃ m av bv cv recv ok, e = ⟨pc, .shfl m av bv cv recv ok⟩ ∧ u = next (setReg t d recv) := by
  unfold shflD at hw
  split at hw
  · rename_i m d' a b c mask h1 h2 h3 h4 h5
    cases hw
    unfold warpTmpl at hf
    rw [h1, h2, h3, h4, h5] at hf
    simp only [List.head?_nil, Option.join_none] at hf
    refine ⟨h3, ⟨m, h2⟩, ?_⟩
    unfold shflTmpl at hf
    split at hf
    · split_ifs at hf
      · simp only [Fires] at hf
        obtain ⟨recv, ok, rfl, hu⟩ := hf
        exact ⟨_, _, _, _, recv, ok, rfl, Option.some.inj hu⟩
      all_goals simp [Fires] at hf
    all_goals simp [Fires] at hf
  · cases hw

/-- The continuation of a weak load of one register. -/
theorem fires_loadD {t : TState} {a : MemAccess} {d pc : Nat} {e : Event} {u : TState}
    (hd : loadD a = some d) (hf : Fires pc (memTmpl Assumptions.all L g t a) e (some u)) :
    a.dsts = [some d] ∧ a.kind = .load ∧ ∃ x bs, e = ⟨pc, .rd x bs⟩ ∧ u = afterLoad t [d] bs := by
  unfold loadD at hd
  split at hd
  · rename_i sp base w h1 h2 h3 h4 h5 h6 h7
    cases hd
    refine ⟨h7, h4, ?_⟩
    have hr : a.regs = [d] := by simp [MemAccess.regs, h7]
    rw [memTmpl_load h1 h2 h3 h4 h5, h6, hr] at hf
    unfold loadTmpl at hf
    split at hf
    · simp only [Fires, reduceCtorEq, and_false] at hf
    · simp only [Bool.false_eq_true, ↓reduceIte, Fires] at hf
      obtain ⟨bs, -, rfl, hu⟩ := hf
      exact ⟨_, bs, rfl, Option.some.inj hu⟩
  · cases hd

private theorem pred_typed {t : TState} {p : Nat} {b : Bool} :
    EnvTyped [(p, .pred)] (next (setReg t p (.pred b))) := by
  intro r tg h
  simp only [List.lookup_cons, List.lookup_nil] at h
  split at h
  · rename_i hr
    obtain rfl := beq_iff_eq.mp hr
    cases h
    exact ⟨_, by simp [next, setReg], b, rfl⟩
  · cases h

private theorem lookup_map {ds : List Nat} {x tg : VTag} {r : Nat}
    (h : (ds.map (·, x)).lookup r = some tg) : r ∈ ds ∧ tg = x := by
  induction ds with
  | nil => cases h
  | cons d ds ih =>
    simp only [List.map_cons, List.lookup_cons] at h
    split at h
    · rename_i hr
      obtain rfl := beq_iff_eq.mp hr
      exact ⟨List.mem_cons_self, (Option.some.inj h).symm⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

private theorem load_typed {pc d : Nat} {a : MemAccess} {u : TState} {v : Value}
    (hds : a.dsts = [some d]) (hv : u.regs d = some v) (hD : FloatDatum .f32 v) :
    EnvTyped (evTags pc (.mem a)) u := by
  intro r tg hl
  simp only [evTags, hds] at hl
  split at hl
  · rename_i heq
    simp only [List.cons.injEq, Option.some.injEq, and_true] at heq
    subst heq
    simp only [List.lookup_cons, List.lookup_nil] at hl
    split at hl
    · rename_i hr
      obtain rfl := beq_iff_eq.mp hr
      cases hl
      exact ⟨v, hv, hD⟩
    · cases hl
  · cases hl

/-- **The continuation of a window event is good.** -/
theorem ev_good {t u : TState} {op : Op} {ev : Event} (hs : t.sub = 0) (ha : t.acc = [])
    (hf0 : t.fault = none) (hok : evOk t.pc op = true)
    (hf : Fires t.pc (eventTmpl Assumptions.all L g t op) ev (some u)) (hw : SWf ev) :
    EvGood t.pc op t u := by
  have hpc : ev.pc = t.pc := fires_source_pc hf
  cases op
  case setMaxReg inc n =>
    simp only [eventTmpl, SetMaxNReg.tmpl] at hf
    split at hf
    · obtain ⟨_, -, hu⟩ := hf
      cases hu
      exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
    · simp [Fires] at hf
  case barSync a al =>
    obtain rfl := fires_async_next (op := .barSync a al) trivial hf
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case barSyncN a b al =>
    obtain rfl := fires_async_next (op := .barSyncN a b al) trivial hf
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case tcWaitLd =>
    obtain rfl := fires_async_next (op := .tcWaitLd) trivial hf
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case tcWaitSt =>
    obtain rfl := fires_async_next (op := .tcWaitSt) trivial hf
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case tcSt ta ss sh =>
    obtain ⟨_, _, -, rfl⟩ := fires_tcSt hf rfl
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case mbarArrive base off tx count cl rel sc st =>
    simp only [evOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      Option.isNone_iff_eq_none] at hok
    obtain ⟨rfl, rfl⟩ := hok
    have hm : CallbackFrame (· = next t) (eventTmpl Assumptions.all L g t
        (.mbarArrive base off tx count false rel sc none)) := by
      refine Ref.Softmax.frame_widen ?_
      simp only [tmaTmpl]
      apply ofExec_frame
      split <;>
      · apply allOk_bind; intro m
        apply allOk_bind; intro x
        apply allOk_bind; intro n
        rfl
    obtain rfl := callbackFrame_fires hm hf
    exact good_next hs ha hf0 rfl (fun _ _ _ _ h => by cases h)
  case mbarWait p base off par acq sc =>
    have hm : CallbackFrame (fun u => ∃ b, u = next (setReg t p (.pred b)))
        (eventTmpl Assumptions.all L g t (.mbarWait p base off par acq sc)) := by
      refine Ref.Softmax.frame_widen ?_
      simp only [tmaTmpl]
      apply ofExec_frame
      apply allOk_bind; intro m
      apply allOk_bind; intro q
      exact fun ok => ⟨ok, rfl⟩
    obtain ⟨b, rfl⟩ := callbackFrame_fires hm hf
    refine ⟨rfl, hs, ha, hf0, fun r hr => ?_, pred_typed, fun _ _ _ _ h => by cases h⟩
    have : r ≠ p := fun h => hr (by simp [eventWrites, h])
    simp [next, setReg, Function.update_of_ne this]
  case tcLd ds ta sh red =>
    simp only [evOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
    obtain ⟨⟨rfl, hpcs⟩, hsh⟩ := hok
    have hsh' : ∀ s, sh ≠ .packed16 s := by rintro s rfl; simp at hsh
    obtain ⟨a, vals, hlen, rfl, rfl⟩ := fires_tcLd hsh' hf rfl
    have hD : ∀ v ∈ vals, D32 v :=
      hw.tc a vals sh (by simp only [List.contains_iff_mem] at hpcs; simp at hpcs ⊢; omega) rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := Ref.Softmax.setRegs_fields (next t) ds vals
    refine ⟨h1, h2.trans hs, h3.trans ha, h4.trans hf0,
      fun r hr => h5 r (fun h => hr (by simp [eventWrites, h])), ?_, ?_⟩
    · intro r tg hl
      obtain ⟨hr, rfl⟩ := lookup_map hl
      obtain ⟨v, hv, he⟩ := setRegs_get (next t) ds vals hlen.symm r hr
      exact ⟨v, he, d32_datum (hD v hv)⟩
    · intro ds' ta' sh' red' h w hw'
      cases h
      simp only [eventWrites, Option.map_none, Option.toList_none, List.append_nil] at hw'
      obtain ⟨v, hv, he⟩ := setRegs_get (next t) ds vals hlen.symm w hw'
      exact ⟨v, he, hD v hv⟩
  case warp w =>
    simp only [evOk, Bool.and_eq_true, Option.isSome_iff_exists, Bool.or_eq_true,
      beq_iff_eq] at hok
    obtain ⟨⟨d, hd⟩, hpcs⟩ := hok
    obtain ⟨hds, ⟨m, hk⟩, m', av, bv, cv, recv, ok, rfl, rfl⟩ :=
      fires_shflD (L := L) (g := g) hd hf
    have hew : eventWrites (.warp w) = [d] := by simp [eventWrites, Proof.writesRegs, hds]
    refine ⟨rfl, hs, ha, hf0, fun r hr => ?_, ?_, fun _ _ _ _ h => by cases h⟩
    · rw [hew] at hr
      simp [next, setReg, Function.update_of_ne (show r ≠ d by simpa using hr)]
    · intro r tg hl
      simp only [evTags, hk, hds, List.lookup_cons, List.lookup_nil] at hl
      split at hl
      · rename_i hr
        obtain rfl := beq_iff_eq.mp hr
        cases hl
        refine ⟨recv, by simp [next, setReg], ?_⟩
        by_cases h1261 : t.pc = 1261
        · obtain ⟨x, rfl⟩ := hw.idx (.inl h1261) _ _ _ _ _ _ rfl
          simp only [h1261, beq_self_eq_true, ↓reduceIte]
          exact ⟨_, rfl⟩
        · have hb : t.pc ∈ [1838, 2234, 2242, 2244, 2246, 2248, 2253, 2255] := by
            rcases hpcs with h | h
            · exact absurd h h1261
            · simpa using h
          simp only [show (t.pc == 1261) = false by simpa using h1261, Bool.false_eq_true,
            ↓reduceIte]
          exact d32_datum (hw.bfly hb _ _ _ _ _ _ rfl)
      · cases hl
  case mem a =>
    simp only [evOk] at hok
    split at hok
    · rename_i hk
      obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
      obtain ⟨o, ho⟩ : ∃ o, a.srcs = [o] := by
        match h : a.srcs, hok with
        | [o], _ => exact ⟨o, rfl⟩
      have hu : afterStore t a.srcs = next t := by
        cases t; simp_all [afterStore, next]
      rw [hu]
      exact good_next hs ha hf0 (by simp [evTags, hk]) (fun _ _ _ _ h => by cases h)
    · rename_i hk
      simp only [Bool.and_eq_true, Option.isSome_iff_exists, Bool.or_eq_true,
        beq_iff_eq] at hok
      obtain ⟨⟨d, hd⟩, hpcs⟩ := hok
      obtain ⟨hds, -, x, bs, rfl, rfl⟩ := fires_loadD hd hf
      have hew : eventWrites (.mem a) = [d] := by
        simp [eventWrites, Proof.writesRegs, MemAccess.regs, hds]
      have kept : ∀ {v : Value} r, r ∉ eventWrites (.mem a) →
          ({ setReg t d v with pc := t.pc + 1, sub := 0, acc := [] } : TState).regs r =
            t.regs r := by
        intro v r hr
        rw [hew] at hr
        simp [setReg, Function.update_of_ne (show r ≠ d by simpa using hr)]
      rcases hpcs with h2252 | ⟨hb, hsp⟩
      · obtain ⟨v, hv, hD⟩ := hw.ld h2252 x bs rfl
        rw [afterLoad_ok hs ha hv]
        exact ⟨rfl, rfl, rfl, hf0, kept, load_typed hds (by simp [setReg]) (d32_datum hD),
          fun _ _ _ _ h => by cases h⟩
      · simp only [biasPc, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
          at hb
        obtain ⟨v, hv⟩ := hw.bias hb.1 hb.2 x bs rfl
        rw [afterLoad_ok hs ha hv]
        refine ⟨rfl, rfl, rfl, hf0, kept, ?_, fun _ _ _ _ h => by cases h⟩
        have : evTags t.pc (.mem a) = [] := by simp [evTags, hsp]
        rw [this]; intro r tg h; cases h
    · simp at hok
  all_goals simp [evOk] at hok

private theorem tcLd_of {op : Op} (h : (match op with | .tcLd .. => true | _ => false) = true) :
    ∃ ds ta sh red, op = .tcLd ds ta sh red := by
  split at h
  · exact ⟨_, _, _, _, rfl⟩
  · cases h

/-- **An event keeps the typed invariant**: an event of the window (pc 2565 excepted) whose guard
holds, fired from a state of the invariant with a well-formed event, continues in a state of the
invariant. -/
theorem ev_inv {t u : TState} {ins : Instr} {ev : Event} (hi : Inv L t)
    (hc : kernel.code[t.pc]? = some ins) (hloc : ins.op.isLocal = false)
    (h2565 : t.pc ≠ 2565)
    (hf : Fires t.pc (eventTmpl Assumptions.all L g t ins.op) ev (some u)) (hw : SWf ev) :
    Inv L u := by
  obtain ⟨hd, hf0, hs, ha, htab, hev, hval, hsh⟩ := hi
  have hok := okIns_of hc hd
  have hshi := shIns_of hc hd
  have hfa := factIns_of hc hd
  simp only [okIns, hloc, Bool.false_eq_true, ↓reduceIte, okEvent, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true] at hok
  unfold shIns at hshi
  simp only [hloc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true] at hshi
  unfold factIns at hfa
  simp only [hloc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfa
  rcases hok with h | ⟨⟨⟨⟨⟨hd1, -⟩, -⟩, hent⟩, hnev⟩, hst⟩
  · exact absurd h h2565
  rcases hshi with h | ⟨⟨-, hshw⟩, hshs⟩
  · exact absurd h h2565
  obtain ⟨hpc, hsu, hau, hfu, hfr, hty, htc⟩ :=
    ev_good hs ha hf0 (evOk_of hc hd hloc h2565) hf hw
  obtain ⟨h1, h2⟩ := tab_next (pc := t.pc) (pc' := t.pc + 1) (by omega)
    (fun q h1 h2 => by omega) htab hev (envEntails_sound hent hty) hfr hst
    (fun w hw he => by
      have := List.all_eq_true.mp hnev w hw
      simp [he] at this)
  have h3 := sh_next (pc := t.pc) (pc' := t.pc + 1) (by omega) (fun q h1 h2 => by omega) hsh
    (fun w hw k hk => by
      have := List.all_eq_true.mp hshw w hw
      rw [hk] at this
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.or_eq_true] at this
      obtain ⟨rfl, h | h⟩ := this
      · cases htg : tagAt w (t.pc + 1) with
        | none => rw [htg] at h; cases h
        | some tg =>
          obtain ⟨v, hv, hsat⟩ := h1 w tg htg
          exact ⟨v, hv, tagD32_sat (htg ▸ h) hsat⟩
      · obtain ⟨ds, ta, sh, red, hop⟩ := tcLd_of h
        exact htc ds ta sh red hop w hw) hfr hshs
  refine ⟨hpc ▸ hd1, hfu, hsu, hau, hpc ▸ h1, hpc ▸ h2, ⟨?_, fun h600 => ?_⟩, hpc ▸ h3⟩
  · rw [hfr 525 (by simpa using hfa.1.1)]
    exact hval.1
  · have := hfa.1.2
    omega

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

/-! ## Ref.SoftmaxValsV5Exp -/

section

public section

/-! # The round keeps the exponent window's registers (`Ref/SoftmaxValsV5Exp.lean`)

From the shuffle of pc 2234 to the barrier of pc 999 the events of the round's sites and the code
between them (the round's local pcs and the pack of pcs 949 to 998, `xIvs`) write none of the
registers the exponent window leaves (`xKeys5`): `x_frame`. The words the window's inputs are made
of (`xKey`) do not change between the sites of the round (`xKey_step`). A state that performs the
event of an unguarded event instruction stops without undefined behaviour (`fired_stop`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX PTX.V5 PTX.V5.Core PTX.EventFrame
open PTX.Kernels.InklingRelDecode.Proof.Softmax PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX.Kernels.InklingRelDecode.Proof.Ref.Softmax (EvPost writesOf insAt slook)

noncomputable section

variable {e : Entry} {L : Launch} {g : Nat} {R0 : Nat → Option Value}

/-- The local pcs of the round after its sites, and the update and pack (pcs 949 to 998). -/
@[expose] def xIvs : List (Nat × Nat) := [(2235, 96), (949, 50)]

/-- The pcs of the sites of the round. -/
@[expose] def xPcs : List Nat :=
  [2234, 2239, 2241, 2242, 2244, 2246, 2248, 2250, 2251, 2252, 2253, 2255, 2260, 2261, 2326,
    2328, 2329]

/-- The checks of a site of the round. -/
@[expose] def xOk (pc : Nat) : Bool :=
  (slook pc).isSome && evB (insAt pc).op && okPc xIvs (pc + 1) &&
    xKeys5.all (fun r => !(writesOf (insAt pc).op).contains r)

private theorem x_closed : Closed xIvs xKeys5 = true := by decide +kernel
private theorem x_oks : xPcs.all xOk = true := by decide +kernel

theorem xPc_mem {s : Site} (h : inRound s = true) : Ref.Softmax.Site.pc s ∈ xPcs := by
  cases s <;> first | (simp [inRound] at h; done) | decide +kernel

theorem fault_run {u t' : TState} {f : Fault} (hu : u.fault = some f)
    (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') : t' = u := by
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, hc, -⟩
  · exact h.symm
  · unfold Tau out at hc
    simp [hu] at hc

/-- **The round keeps the exponent window's registers**: from a state of a site of the round, a
fault-free state the local steps reach after its event holds the state's `xKeys5`. -/
theorem x_frame {d : D} {t u t' : TState} {ev : Event} {ins : Instr}
    (hr : inRound d.c.site = true) (hat : Ref.Softmax.AtD e L g R0 d.c t)
    (hc : kernel.code[Ref.Softmax.Site.pc d.c.site]? = some ins)
    (hf : Fires (Ref.Softmax.Site.pc d.c.site) (eventTmpl Assumptions.all L g t ins.op) ev
      (some u))
    (hrun : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hft : t'.fault = none) : ∀ r ∈ xKeys5, t'.regs r = t.regs r := by
  have hok := List.all_eq_true.mp x_oks _ (xPc_mem hr)
  simp only [xOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
  obtain rfl : ins = insAt _ := Option.some.inj (hc.symm.trans (Ref.Softmax.code_at h1))
  obtain ⟨hpc, hs, ha, hft0, -⟩ := hat
  rcases callbackFrame_fires (ev_of h2 ⟨hs, ha, hft0⟩) hf with ⟨f, hfu⟩ |
    ⟨hupc, hus, hua, -, hreg⟩
  · obtain rfl := fault_run hfu hrun
    rw [hft] at hfu
    cases hfu
  · intro r hr'
    have hok : okPc xIvs u.pc = true := by rw [hupc, hpc]; exact h3
    have hnw : r ∉ writesOf (insAt (Ref.Softmax.Site.pc d.c.site)).op := by
      simpa using List.all_eq_true.mp h4 r hr'
    rw [closed_run x_closed hok hus hua hrun r hr', hreg r hnw]

theorem next_i_round {c c' : Control.D} {ev : Event} (hr : inRound c.site = true)
    (hn : Control.next e L g c ev = some (some c')) : c'.i = c.i := by
  cases hs : c.site <;> simp only [inRound, hs, Bool.false_eq_true] at hr <;>
    simp only [Control.next, hs] at hn <;> (try split at hn) <;> (try split at hn) <;>
    simp only [Option.some.injEq, reduceCtorEq] at hn <;> (try subst hn) <;> simp_all

/-- **The words of the window's inputs do not change** between the sites of the round. -/
theorem xKey_step {d d' : D} {ev : Event} (hr : inRound d.c.site = true)
    (hn : succ e L g d ev = some (some d')) (hr' : inRound d'.c.site = true) :
    xKey d' = xKey d := by
  obtain ⟨c', hnc, rfl⟩ := succ_inv hn
  have hi := next_i_round hr hnc
  have h1 : c'.site ≠ .bar20 ∧ c'.site ≠ .tmemSt := by
    constructor <;> intro h <;> simp [h, inRound] at hr'
  have h2 : d.c.site ≠ .bar20 ∧ d.c.site ≠ .tmemSt := by
    constructor <;> intro h <;> simp [h, inRound] at hr
  simp only [xKey, m0, h1.1, h1.2, h2.1, h2.2, or_self, ↓reduceIte, hi]
  unfold record
  split <;> simp_all [inRound]

/-- The predecessors of the sites of the round, the barrier of pc 999 and the store of pc 1009:
the shuffle of pc 1838 or a site of the round, a site of the round, the barrier. -/
@[expose] def xPred (s z : Site) : Bool :=
  (!inRound z || decide (s = .shfl5) || inRound s) && (decide (z ≠ .bar20) || inRound s) &&
    (decide (z ≠ .tmemSt) || decide (s = .bar20))

theorem next_xPred {c c' : Control.D} {ev : Event} (h : Control.next e L g c ev = some (some c')) :
    xPred c.site c'.site = true := by
  have hloop : ∀ s t i, xPred s (Control.loopSite e t i) = true := by
    intro s t i
    unfold Control.loopSite
    split_ifs <;> simp [xPred, inRound]
  cases hs : c.site <;> simp only [Control.next, hs] at h <;> (try split at h) <;>
    (try split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> (try subst h) <;>
    first | rfl | exact hloop _ _ _

/-- **A state that performs the event of an unguarded event instruction** stops, without
undefined behaviour. -/
theorem fired_stop {pc : Nat} {t u : TState} {ev : Event} {ins : Instr} (he : evAt pc = true)
    (hpc : t.pc = pc) (hft : t.fault = none) (hc : kernel.code[pc]? = some ins)
    (hf : Fires pc (eventTmpl Assumptions.all L g t ins.op) ev (some u)) :
    Stops kernel Assumptions.all L g t ∧
      ∀ f, out kernel Assumptions.all L g t ≠ .ev (.ub f) := by
  simp only [evAt, hc, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at he
  have hout : out kernel Assumptions.all L g t = .ev (eventTmpl Assumptions.all L g t ins.op) := by
    simp [out, hft, hpc, hc, he.1, he.2, guardHolds, pure, Except.pure]
  refine ⟨⟨_, hout⟩, fun f h => ?_⟩
  rw [hout] at h
  rw [Out.ev.inj h] at hf
  simp [Fires] at hf

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

end
end
