-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
public import Kernels.TmlFa4Fwd.Proof.Ref.CorrectionControlV5
import Kernels.TmlFa4Fwd.Proof.Lib.CodeLookup
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
import Kernels.TmlFa4Fwd.Proof.Cert.Paths6
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Lemmas.V5.Step.OutRun
import Lemmas.V5.Step.Combinators
import Lemmas.V5.SiteStep.Sync
import Tactics.PccClose
import Lemmas.Hw.Register.RegisterFrame
import Lemmas.Exec.Assumption.Facts
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Mem

/-! # Pure-PCC v5.3 data proof for the `Correction` role

Proves `Data.shape` (`Ev`) and `Data.stepAt` for `Correction.Data.code` by layering
`DataAt` over `Correction.Control.code` (`Control.stepAt`, `Control.shape`) via
`Data.erases` and `OutRun` (`idealBin`, `idealPair`, `exec_rcp_recipV`, `exec_lg2_nonneg`,
`execLocal_selp_of`), with zero `Lemmas/Flow` imports. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Correction
open Cert Cert.Shard6 Cert.Paths6

noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Shard lookup, semantic register anchors, and floating-point step helpers -/

private def sAt (pc : Nat) : Option Instr := CodeLookup.shard6Instr pc

private theorem sAt_kernel {pc : Nat} {ins : Instr} (h : sAt pc = some ins) :
    kernel.code[pc]? = some ins :=
  shard_code Shard6.shardCode_ok ((CodeLookup.shard6Instr_eq pc) ▸ h)

private def dstOfInstr (ins : Instr) : Nat :=
  match ins.op with
  | .move m => match m.dsts with | some r :: _ => r | _ => 0
  | .int i => match i.dsts with | some r :: _ => r | _ => 0
  | .float f => match f.dsts with | some r :: _ => r | _ => 0
  | .cvt c => c.d
  | .warp w => match w.dsts with | some r :: _ => r | _ => 0
  | .mem m => match m.dsts with | some r :: _ => r | _ => 0
  | _ => 0

private theorem dstRegAt_eq {pc r : Nat} (h : (sAt pc).map dstOfInstr = some r) :
    dstRegAt pc = r := by
  unfold dstRegAt
  cases hi : sAt pc with
  | none => simp [hi] at h
  | some ins =>
    rw [sAt_kernel hi]
    simp only [hi, Option.map_some, Option.some.injEq] at h
    exact h

private theorem rScaleReg_eq : rScaleRegAt 0 = 1651 ∧ rScaleRegAt 1 = 1652 :=
  ⟨dstRegAt_eq (pc := 8007) (by decide +kernel), dstRegAt_eq (pc := 8226) (by decide +kernel)⟩

private theorem rScalePred_eq : rScalePredAt 0 = 731 ∧ rScalePredAt 1 = 733 :=
  ⟨dstRegAt_eq (pc := 8008) (by decide +kernel), dstRegAt_eq (pc := 8227) (by decide +kernel)⟩

private theorem rPairReg_eq : rPairRegAt 0 = 9003 ∧ rPairRegAt 1 = 9134 :=
  ⟨dstRegAt_eq (pc := 8021) (by decide +kernel), dstRegAt_eq (pc := 8240) (by decide +kernel)⟩

private theorem fSumReg_eq : fSumRegAt 0 = 6512 ∧ fSumRegAt 1 = 1653 :=
  ⟨dstRegAt_eq (pc := 8466) (by decide +kernel), dstRegAt_eq (pc := 8762) (by decide +kernel)⟩

private theorem fMaxReg_eq : fMaxRegAt 0 = 6513 ∧ fMaxRegAt 1 = 1654 :=
  ⟨dstRegAt_eq (pc := 8467) (by decide +kernel), dstRegAt_eq (pc := 8763) (by decide +kernel)⟩

private theorem fNePred_eq : fNePredAt 0 = 739 ∧ fNePredAt 1 = 740 :=
  ⟨dstRegAt_eq (pc := 8469) (by decide +kernel), dstRegAt_eq (pc := 8765) (by decide +kernel)⟩

private theorem fRecipReg_eq : fRecipRegAt 0 = 6515 ∧ fRecipRegAt 1 = 6795 :=
  ⟨dstRegAt_eq (pc := 8471) (by decide +kernel), dstRegAt_eq (pc := 8767) (by decide +kernel)⟩

private theorem fRecipPair_eq : fRecipPairAt 0 = 9259 ∧ fRecipPairAt 1 = 9391 :=
  ⟨dstRegAt_eq (pc := 8479) (by decide +kernel), dstRegAt_eq (pc := 8775) (by decide +kernel)⟩

private theorem lseReg_eq : dstRegAt 9064 = 1655 ∧ dstRegAt 9078 = 1656 :=
  ⟨dstRegAt_eq (by decide +kernel), dstRegAt_eq (by decide +kernel)⟩

private theorem scaleLog2Reg_eq : dstRegAt 8447 = 7134 :=
  dstRegAt_eq (by decide +kernel)

private theorem not_swExp2_of_ge {pc : Nat} (h : 7746 ≤ pc) : pc ∉ Assumptions.swExp2Sites := by
  intro hm
  have hlt : ∀ q ∈ Assumptions.swExp2Sites, q < 7746 := by decide
  exact Nat.not_lt.mpr h (hlt pc hm)

private theorem not_lg2_of_ne {pc : Nat} (h1 : pc ≠ 9061) (h2 : pc ≠ 9075) :
    Assumptions.lg2Sites.contains pc = false := by
  have hall : Assumptions.lg2Sites = [9061, 9075] := rfl
  simp [hall, h1, h2]

private theorem segFree_numeric {pc : Nat} (h : 7746 ≤ pc) :
    PTX.V5.Core.SegFreePc Assumptions.numeric pc :=
  Assumptions.numeric_segSites.pc (not_swExp2_of_ge h)

private theorem floatForm_none_of_approx {op : Op} {f : Assumption.ApproxForm}
    (h : Assumption.ApproxForm.ofOp op = some f) : Assumption.FloatForm.ofOp op = none := by
  cases op with
  | float fi =>
    simp only [Assumption.ApproxForm.ofOp] at h
    split_ifs at h
    rcases hop : fi.op <;> simp [hop] at h <;> simp [Assumption.FloatForm.ofOp, hop]
  | _ => simp [Assumption.ApproxForm.ofOp] at h

/-- At a correction pc the approximate reciprocal is read as its exact function. -/
private theorem approxAt_rcp_corr {L : Launch} {g : Nat} {t : TState} (hpc : 7746 ≤ t.pc) :
    ApproxAt Assumptions.all (.rcp .f32) L g t := by
  intro op hf e he
  rw [Assumptions.execLocalA_all_eq_numeric, ((segFree_numeric hpc).at rfl).exec]
  have hi : Assumptions.idealArith.localRule L g t op = none :=
    Assumption.idealReal_localRule_none fun f hf' => by
      rw [floatForm_none_of_approx hf] at hf'; cases hf'
  have ha : Assumptions.approx.localRule L g t op = Assumption.execApproxExact t op :=
    Assumption.approxExact_localRule_of hf (by decide)
  have hl : Assumptions.lg2Operands op = none := by
    cases op <;> try rfl
    rename_i i
    cases he : i.op <;> simp [Assumptions.lg2Operands, he]
    simp [Assumption.ApproxForm.ofOp, he] at hf
  have hL : Assumptions.lg2.localRule L g t op = none := by simp [Assumptions.lg2, hl]
  have hB : Assumptions.bf16Convert.localRule L g t op = none := by
    cases op <;> try rfl
    cases hf
  simp only [execLocalRule, Assumptions.numeric, List.findSome?_cons, hi, ha, he]

/-- At a correction pc an ideal floating form is read by the ideal rule. -/
private theorem idealAt_float_corr {L : Launch} {g : Nat} {t : TState} {op : Op}
    {form : Assumption.FloatForm} (hpc : 7746 ≤ t.pc)
    (hmem : form ∈ Assumptions.arithScope.float)
    (hf : Assumption.FloatForm.ofOp op = some form) {r : Exec TState}
    (hr : Assumption.execIdealFloat L g t op = some r) :
    execLocalA Assumptions.all L g t op = r := by
  rw [Assumptions.execLocalA_all_eq_numeric]
  exact Assumption.idealAt_head hmem (segFree_numeric hpc).tail op hf r hr

private theorem tau_of_execLocalA {L : Launch} {g : Nat} {t u : TState} {op : Op}
    (hcode : kernel.code[t.pc]? = some ⟨none, op⟩) (hflt : t.fault = none)
    (hloc : op.isLocal = true) (he : execLocalA Assumptions.all L g t op = .ok u) :
    Tau kernel Assumptions.all L g t u := by
  have hstep := localStep_or_dead (A := Assumptions.all) (L := L) (g := g) hcode rfl hflt hloc
  rwa [he] at hstep

/-- The packed pair of two 32-bit halves (`mov.b64 d, {a, b}`). -/
private abbrev packPair (lo hi : Value) : Value := joinValue lo hi

private theorem tau_pack64 {L : Launch} {g d a b : Nat} {va vb : Value} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .move ⟨.pack, .int .b 64, [some d],
      [.reg a, .reg b]⟩⟩)
    (hflt : t.fault = none) (ha : t.regs a = some va) (hb : t.regs b = some vb)
    (hva : va.bytes = 4) (hvb : vb.bytes = 4) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t d (packPair va vb))) := by
  refine tau_of_execLocalA hcode hflt rfl ?_
  rw [Assumptions.execLocalA_all_eq_numeric,
    Assumptions.execLocalA_eq_nil (not_swExp2_of_ge hpc) rfl]
  simp [execLocalA_nil, execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, readValue,
    readReg, ha, hb, hva, hvb, bind, Except.bind, pure, Except.pure, setReg]

private theorem tau_unpack64 {L : Launch} {g d0 d1 a : Nat} {v0 v1 : Value} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .move ⟨.unpack, .int .b 64,
      [some d0, some d1], [.reg a]⟩⟩)
    (hflt : t.fault = none) (ha : t.regs a = some (.pair v0 v1))
    (hv0 : v0.bytes = 4) (hv1 : v1.bytes = 4) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg (setReg t d0 v0) d1 v1)) := by
  refine tau_of_execLocalA hcode hflt rfl ?_
  rw [Assumptions.execLocalA_all_eq_numeric,
    Assumptions.execLocalA_eq_nil (not_swExp2_of_ge hpc) rfl]
  simp [execLocalA_nil, execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, Value.bytes,
    readValue, readReg, ha, hv0, hv1, splitValue, bind, Except.bind, pure, Except.pure, setReg]

private theorem packPair_fv (x y : ℝ) : packPair (fv x) (fv y) = fp x y := rfl

private theorem packPair_sc (s : Sc) : packPair s.val s.val = s.pair := by
  cases s <;> rfl

private theorem sc_val_bytes (s : Sc) : s.val.bytes = 4 := by
  cases s <;> rfl

private theorem one_read :
    Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 1065353216)) =
      some (.ok ((1 : ℝ) : EReal)) := by
  have hv : valFloat .f32 (b32 1065353216) = .ok ((1 : ℚ) : ℝ) :=
    valFloat_b32 (by decide +kernel) (by decide)
  simpa [b32] using readEReal_of_valFloat hv

private theorem sc_read (s : Sc) :
    Assumption.readEReal .f32 s.val = some (.ok ((s.real : ℝ) : EReal)) := by
  cases s with
  | num x => exact readEReal_float x
  | one => exact one_read

private theorem pairRead_sc (s : Sc) :
    readPairV s.pair = some (.ok (((s.real : ℝ) : EReal), ((s.real : ℝ) : EReal))) := by
  cases s with
  | num x =>
    have h := readEReal_float x
    simp only [f32] at h
    simp [Sc.real, fv, readPairV, splitValue, h, pure, Except.pure]
  | one =>
    have hsp : splitValue 64 (.bits 64 (BitVec.ofNat 64 4575657222473777152)) =
        (Sc.one.val, Sc.one.val) := rfl
    simp [Sc.pair, readPairV, hsp, sc_read .one, pure, Except.pure]

private theorem readPairV_fp (x y : ℝ) :
    readPairV (fp x y) = some (.ok ((x : EReal), (y : EReal))) := by
  have hx := readEReal_float x
  have hy := readEReal_float y
  simp only [f32] at hx hy
  simp [fv, readPairV, splitValue, hx, hy, pure, Except.pure]

/-- `mul.rn.f32x2 d, a, b`. -/
private abbrev mul2Instr (d a b : Nat) : FloatInstr :=
  { op := .mul, ty := ⟨.f32, 2⟩, rnd := some .rn, dsts := [some d], srcs := [.reg a, .reg b] }

private theorem tau_mul_f32x2_sc {L : Launch} {g d a b : Nat} {x y : ℝ} {s : Sc} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (mul2Instr d a b)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some (fp x y)) (hb : t.regs b = some s.pair) :
    Tau kernel Assumptions.all L g t
      (PTX.next (setReg t d (fp (s.mul x) (s.mul y)))) := by
  refine tau_of_execLocalA hcode hflt rfl ?_
  refine idealAt_float_corr (form := .mulF32x2) hpc (by decide) rfl ?_
  rw [execIdeal_mul2 rfl rfl rfl rfl ha hb]
  have hr : idealPair Assumption.mulEReal (fp x y) s.pair =
      some (.ok (fp (s.mul x) (s.mul y))) := by
    simp only [idealPair, readPairV_fp, pairRead_sc, Assumption.bindRead, mulEReal_coe,
      erealValue_coe, Sc.mul_eq, fp, fv, f32]
  rw [hr]; rfl

private theorem tau_mul_f32x2_fp {L : Launch} {g d a b : Nat} {x y r : ℝ} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (mul2Instr d a b)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some (fp x y)) (hb : t.regs b = some (fp r r)) :
    Tau kernel Assumptions.all L g t
      (PTX.next (setReg t d (fp (x * r) (y * r)))) :=
  tau_mul_f32x2_sc (s := .num r) hpc hcode hflt ha hb

private theorem afterLoad_ok {t : TState} {d : Nat} {bs : List (Option Byte)} {v : Value}
    (hsub : t.sub = 0) (hacc : t.acc = []) (hrb : rebuild 3 bs = .ok v) :
    afterLoad t [d] bs = PTX.next (setReg t d v) := by
  simp [afterLoad, hsub, hacc, hrb, setRegs, PTX.next, setReg]

private theorem afterLoad_err {t : TState} {d : Nat} {bs : List (Option Byte)} {f : Fault}
    (hsub : t.sub = 0) (hacc : t.acc = []) (hrb : rebuild 3 bs = .error f) :
    (afterLoad t [d] bs).fault = some f := by
  simp [afterLoad, hsub, hacc, hrb]

private theorem setReg_regs_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (setReg t d v).regs r = t.regs r := by
  simp [setReg, Function.update_of_ne h]

private theorem stops_of_site {L : Launch} {g : Nat} {t : TState} {ins : Instr}
    (hcode : kernel.code[t.pc]? = some ins) (hflt : t.fault = none)
    (hgd : ins.guard = none) (hnonloc : ins.op.isLocal = false) :
    Stops kernel Assumptions.all L g t := by
  refine ⟨eventTmpl Assumptions.all L g t ins.op, ?_⟩
  simp [out, hcode, hflt, hgd, guardHolds, hnonloc, pure, Except.pure]

private theorem shape_ballot_pred {L : Launch} {g pc dst p : Nat} {pv : Bool}
    {t : TState} {e : Event} {o : Option TState}
    (hb32 : L.block % 32 = 0) (hp : t.regs p = some (.pred pv))
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.vote .ballot false, some (.int .b 32), [some dst], [.reg p],
        some (.imm (-1))⟩)) e o) :
    ∃ b, e.kind = .vote (2 ^ 32 - 1) pv b := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  have hmask : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 := by decide
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, voteTmpl, hm, readPred, readReg, hp, hmask,
    hb32, Bool.bne_false, and_self, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    Fires] at hf
  obtain ⟨b, he, _⟩ := hf
  exact ⟨b, congrArg Event.kind he⟩

/-- Every non-UB event fired by the correction data machine obeys its `Ev` shape. -/
public theorem shape {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : Data.AtD p L g d t)
    (hinv : (Data.code p L g).inv d)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o)
    (hub : ∀ f, e.kind ≠ .ub f) :
    Ev p L g d e := by
  obtain ⟨s, v, k⟩ := d
  cases s with
  | rvote st =>
    have hb32 : L.block % 32 = 0 := by rw [hp.block]
    have hpred : t.regs (rScalePredAt st) =
        some (.pred (Assumption.erealCompare .lt ((sOf v st).real : EReal) (1 : ℝ))) := hat.2.2
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_vote_9)
      exact shape_ballot_pred hb32 (by simpa [rScalePred_eq.1] using hpred) hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_vote_10)
      exact shape_ballot_pred hb32 (by simpa [rScalePred_eq.2] using hpred) hf
  | _ => exact Control.shape hp hat.1 hinv hc hf hub

/-- `SiteMachine.Over.DataStep` whose dead alternative is a local fault (`FaultEnd`). -/
private def DataStepL (C' : SiteMachine .deferred kernel Assumptions.all L g)
    (DataAt : C'.D → TState → Prop) (d : C'.D) : Prop :=
  ∀ {t e u d'} ins, C'.AtD d t → C'.inv d → kernel.code[C'.pc d]? = some ins →
    Fires (C'.pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
    C'.next d e = some (some d') →
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → DataAt d' t') ∨ FaultEnd kernel Assumptions.all L g u

/-! ## 3. Lifting `Control.stepAt` + `DataStep` to `Data.stepAt` -/

private theorem stepAt_over {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {d : D}
    (hstop : ∀ {t e u} ins, (Data.code p L g).AtD d t → (Data.code p L g).inv d →
      kernel.code[d.site.pc]? = some ins →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      (Data.code p L g).next d e = none → Core.Machine.Dead (K := kernel) (A := Assumptions.all)
        (L := L) (g := g) u)
    (hD : DataStepL (Data.code p L g) (DataAt p L g) d) :
    StepAtL (Data.code p L g) d where
  site := by
    intro hi
    exact (Control.stepAtL hp hg (Control.erase d)).site hi
  step := by
    intro t e u ins ht hi hc hf
    rcases hn : (Data.code p L g).next d e with _ | _ | d'
    · exact .inr ⟨rfl, hstop ins ht hi hc hf hn⟩
    · exact .inl (.inl rfl)
    · have hx := (Data.erases p L g).next hn
      rcases (Control.stepAtL hp hg (Control.erase d)).step ins ht.1 hi hc hf with
        (hy | ⟨c', t', hy, hl, hgc⟩) | ⟨hy, -⟩
      · rw [hx] at hy; cases hy
      · rw [hx] at hy; cases hy
        rcases hD ins ht hi hc hf hn with hF2 | ⟨s, hs, hub⟩
        · have hs1 : Stops kernel Assumptions.all L g t' :=
            ⟨_, SiteMachine.out_eq_steps (Control.stepAt hp hg) hgc.good⟩
          rcases hgc with ⟨ha, hi'⟩ | hub
          · exact .inl (.inr ⟨d', t', rfl, hl, .inl ⟨⟨ha, hF2 t' hl hs1⟩, hi'⟩⟩)
          · exact .inl (.inr ⟨d', t', rfl, hl, .inr hub⟩)
        · exact .inl (.inr ⟨d', s, rfl, hs, .inr hub⟩)
      · rw [hx] at hy; cases hy

private theorem stop_from_control {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {d : D}
    (himp : ∀ e, (Data.code p L g).next d e = none →
      (Control.code p L g).next (Control.erase d) e = none) :
    ∀ {t e u} ins, (Data.code p L g).AtD d t → (Data.code p L g).inv d →
      kernel.code[d.site.pc]? = some ins →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      (Data.code p L g).next d e = none →
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  intro t e u ins ht hi hc hf hn
  have hnc := himp e hn
  rcases (Control.stepAtL hp hg (Control.erase d)).step ins ht.1 hi hc hf with
    (hx | ⟨_, _, hx, -⟩) | ⟨-, hd⟩
  · rw [hnc] at hx; cases hx
  · rw [hnc] at hx; cases hx
  · exact hd

/-! ## 4. Closed-set frame preservation and floating-point step lemmas -/

private theorem lg2_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (hr : Assumptions.lg2.localRule L g t op = some (.ok t')) : PTX.Proof.LocalFrame op t t' := by
  cases op with
  | float f =>
    unfold Assumptions.lg2 at hr
    dsimp only [bind, Option.bind] at hr
    cases hl : Assumptions.lg2Operands (.float f) with
    | none => rw [hl] at hr; cases hr
    | some p =>
      obtain ⟨d, a⟩ := p
      rw [hl] at hr; dsimp only at hr
      have hd : d ∈ PTX.Proof.writesRegs (.float f) := by
        unfold Assumptions.lg2Operands at hl
        rcases f with ⟨fop, ty, stys, cty, rnd, md, ftz, sat, relu, oob, nm, xs, am, dsts, srcs⟩
        cases fop <;> try cases hl
        cases dsts with
        | nil => cases hl
        | cons d0 ds =>
          cases d0 <;> try cases hl
          cases ds <;> try cases hl
          cases srcs with
          | nil => cases hl
          | cons s0 ss =>
            cases s0 <;> try cases hl
            cases ss <;> try cases hl
            dsimp only at hl
            split at hl <;> try cases hl
            simp [PTX.Proof.writesRegs]
      split at hr
      · cases hr
      · cases hrf : Assumption.readFinite t .f32 a with
        | none => simp [Assumption.bindRead, hrf] at hr
        | some ex =>
          cases ex with
          | error _ => simp [Assumption.bindRead, hrf] at hr
          | ok x =>
            simp only [Assumption.bindRead, hrf] at hr
            split at hr
            · simp only [pure, Except.pure, Option.some.injEq, Except.ok.injEq] at hr
              subst hr
              refine ⟨.inl rfl, rfl, rfl, rfl, fun r hne => ?_⟩
              exact Function.update_of_ne (fun h => hne (by subst h; exact hd)) _ _
            · cases hr
  | _ => cases hr

private theorem bf16_frame {L : Launch} {g : Nat} {t t' : TState} {op : Op}
    (hr : Assumptions.bf16Convert.localRule L g t op = some (.ok t')) :
    PTX.Proof.LocalFrame op t t' := by
  cases op with
  | cvt c =>
    unfold Assumptions.bf16Convert at hr
    dsimp only [bind, Option.bind] at hr
    cases hb : Assumptions.biasWidenOperands (.cvt c) with
    | some p =>
      obtain ⟨d, a⟩ := p
      rw [hb] at hr; dsimp only at hr
      have hd : d = c.d := by
        unfold Assumptions.biasWidenOperands at hb
        dsimp only at hb
        split at hb
        · split_ifs at hb; cases hb; rfl
        · cases hb
      split at hr
      · cases hr
      · cases hrf : Assumption.readFinite t .bf16 a with
        | none => simp [Assumption.bindRead, hrf] at hr
        | some ex =>
          cases ex with
          | error _ => simp [Assumption.bindRead, hrf] at hr
          | ok x =>
            simp only [Assumption.bindRead, hrf, pure, Except.pure, Option.some.injEq,
              Except.ok.injEq] at hr
            subst hr hd
            refine ⟨.inl rfl, rfl, rfl, rfl, fun r hne => ?_⟩
            exact Function.update_of_ne (fun h => hne (by subst h; simp [PTX.Proof.writesRegs])) _ _
    | none =>
      rw [hb] at hr; dsimp only at hr
      cases hp : Assumptions.probPackOperands (.cvt c) with
      | none => rw [hp] at hr; cases hr
      | some p =>
        obtain ⟨d, a, b⟩ := p
        rw [hp] at hr; dsimp only at hr
        have hd : d = c.d := by
          unfold Assumptions.probPackOperands at hp
          dsimp only at hp
          split at hp
          · split_ifs at hp; cases hp; rfl
          · cases hp
        split at hr
        · cases hr
        · cases hrf1 : Assumption.readFinite t .f32 a with
          | none => simp [Assumption.bindRead, hrf1] at hr
          | some ex1 =>
            cases ex1 with
            | error _ => simp [Assumption.bindRead, hrf1] at hr
            | ok x =>
              cases hrf2 : Assumption.readFinite t .f32 b with
              | none => simp [Assumption.bindRead, hrf1, hrf2] at hr
              | some ex2 =>
                cases ex2 with
                | error _ => simp [Assumption.bindRead, hrf1, hrf2] at hr
                | ok y =>
                  simp only [Assumption.bindRead, hrf1, hrf2, pure, Except.pure, Option.some.injEq,
                    Except.ok.injEq] at hr
                  subst hr hd
                  refine ⟨.inl rfl, rfl, rfl, rfl, fun r hne => ?_⟩
                  exact Function.update_of_ne
                    (fun h => hne (by subst h; simp [PTX.Proof.writesRegs])) _ _
  | _ => cases hr

private theorem rulesFrame_all : PTX.Proof.RulesFrame Assumptions.all := by
  intro a ha L g t op t' hr
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PTX.Proof.idealReal_frame hr
  · exact PTX.Proof.approxExact_frame hr
  · exact lg2_frame hr
  · exact bf16_frame hr
  all_goals cases hr

private theorem segFreePc_all {pc : Nat} (h : 7746 ≤ pc) :
    PTX.V5.Core.SegFreePc Assumptions.all pc := by
  intro a ha L g t hpc
  simp only [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | simp [Assumptions.swExp2, hpc, not_swExp2_of_ge h]

/-- One local step at a correction pc keeps the registers its instruction does not write and
moves to the next pc, the branch target, or a `brx` target. -/
private theorem tau_frame {L : Launch} {g : Nat} {a b : TState}
    (hstep : Tau kernel Assumptions.all L g a b) (hge : 7746 ≤ a.pc) :
    ∃ ins, kernel.code[a.pc]? = some ins ∧ a.fault = none ∧ b.fault = none ∧
      (∀ r, r ∉ PTX.Proof.writesRegs ins.op → b.regs r = a.regs r) ∧
      (b.pc = PTX.Proof.nextPc ins.op a.pc ∨ b.pc = a.pc + 1 ∨
        PTX.Proof.BrxTarget ins.op b.pc) := by
  unfold Tau out at hstep
  cases hf : a.fault with
  | some f => simp only [hf, reduceCtorEq] at hstep
  | none =>
    cases hc : kernel.code[a.pc]? with
    | none => simp only [hf, hc, reduceCtorEq] at hstep
    | some ins =>
      refine ⟨ins, rfl, rfl, ?_⟩
      cases hg : guardHolds a ins.guard with
      | error f => simp only [hf, hc, hg, reduceCtorEq] at hstep
      | ok bv =>
        cases bv with
        | false =>
          simp only [hf, hc, hg, Out.tau.injEq] at hstep
          subst hstep
          exact ⟨hf, fun _ _ => rfl, .inr (.inl rfl)⟩
        | true =>
          by_cases hl : ins.op.isLocal = true
          · cases he : execLocalA Assumptions.all L g a ins.op with
            | error f => simp only [hf, hc, hg, hl, he, ↓reduceIte, reduceCtorEq] at hstep
            | ok u =>
              simp only [hf, hc, hg, hl, he, ↓reduceIte, Out.tau.injEq] at hstep
              subst hstep
              have hfr := PTX.Proof.execLocalA_frame rulesFrame_all he (segFreePc_all hge)
              refine ⟨hfr.fault.trans hf, hfr.regs, ?_⟩
              rcases hfr.pc with h1 | h1
              · exact .inl h1
              · exact .inr (.inr h1)
          · simp only [hf, hc, hg, hl, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hstep

private theorem tau_preserves_notWritten {L : Launch} {g : Nat} {t u : TState} {keep : List Nat}
    (hstep : Tau kernel Assumptions.all L g t u) (hge : 7746 ≤ t.pc)
    (hno : ∀ ins, kernel.code[t.pc]? = some ins →
      keep.all (fun r => !(PTX.Proof.writesRegs ins.op).contains r) = true) :
    ∀ r ∈ keep, u.regs r = t.regs r := by
  obtain ⟨ins, hc, -, -, hregs, -⟩ := tau_frame hstep hge
  intro r hr
  refine hregs r fun hm => ?_
  have h1 := List.all_eq_true.mp (hno _ hc) r hr
  simp [hm] at h1

private def stopAtPc (pc : Nat) : Bool :=
  decide (7746 ≤ pc) &&
  match sAt pc with
  | some ⟨none, op⟩ => !op.isLocal
  | _ => false

private def closedStepOk (pcs keep : List Nat) (pc : Nat) : Bool :=
  decide (7746 ≤ pc) &&
  match sAt pc with
  | some ⟨_, op⟩ =>
    op.isLocal && keep.all (fun r => !(PTX.Proof.writesRegs op).contains r) &&
    (pcs.contains (pc + 1) || stopAtPc (pc + 1)) &&
    match op with
    | .bra tgt _ => pcs.contains tgt || stopAtPc tgt
    | .brx .. => false
    | _ => true
  | none => false

private theorem stopAtPc_spec {pc : Nat} (h : stopAtPc pc = true) :
    7746 ≤ pc ∧ ∃ ins, kernel.code[pc]? = some ins ∧ ins.guard = none ∧
      ins.op.isLocal = false := by
  simp only [stopAtPc, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hge, hbody⟩ := h
  cases hs : sAt pc with
  | none => simp [hs] at hbody
  | some ins =>
    rcases ins with ⟨gd, op⟩
    cases gd with
    | some _ => simp [hs] at hbody
    | none =>
      simp only [hs, Bool.not_eq_eq_eq_not, Bool.not_true] at hbody
      exact ⟨hge, ⟨none, op⟩, sAt_kernel hs, rfl, hbody⟩

/-- A state at a stop pc (an unguarded event instruction) takes no local step. -/
private theorem not_tau_of_stop {L : Launch} {g : Nat} {a b : TState}
    (hstop : 7746 ≤ a.pc ∧ ∃ ins, kernel.code[a.pc]? = some ins ∧ ins.guard = none ∧
      ins.op.isLocal = false) :
    ¬ Tau kernel Assumptions.all L g a b := by
  obtain ⟨-, ins, hc, hgd, hnl⟩ := hstop
  intro hstep
  unfold Tau out at hstep
  cases hf : a.fault with
  | some f => rw [hf] at hstep; cases hstep
  | none =>
    simp only [hf, hc, hgd, guardHolds, hnl, Bool.false_eq_true, ↓reduceIte, pure,
      Except.pure] at hstep
    cases hstep

/-- The successor pc of a closed step stays in the closed set or at a stop pc. -/
private theorem closed_step {L : Launch} {g : Nat} {a b : TState} {pcs keep : List Nat}
    (hck : closedStepOk pcs keep a.pc = true) (hstep : Tau kernel Assumptions.all L g a b) :
    (∀ r ∈ keep, b.regs r = a.regs r) ∧
      (pcs.contains b.pc = true ∨
        (7746 ≤ b.pc ∧ ∃ ins, kernel.code[b.pc]? = some ins ∧ ins.guard = none ∧
          ins.op.isLocal = false)) := by
  simp only [closedStepOk, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨hge, hbody⟩ := hck
  obtain ⟨ins, hc, -, -, hregs, hpc⟩ := tau_frame hstep hge
  cases hs : sAt a.pc with
  | none => rw [hs] at hbody; cases hbody
  | some ins' =>
    obtain rfl := Option.some.inj ((sAt_kernel hs).symm.trans hc)
    rcases ins' with ⟨gd, op⟩
    rw [hs] at hbody
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨⟨⟨-, hwr⟩, hnext⟩, hbra⟩ := hbody
    refine ⟨fun r hr => hregs r fun hm => ?_, ?_⟩
    · have h1 := List.all_eq_true.mp hwr r hr
      simp [hm] at h1
    · have hmem : ∀ q, (pcs.contains q || stopAtPc q) = true → (pcs.contains q = true ∨
          (7746 ≤ q ∧ ∃ ins, kernel.code[q]? = some ins ∧ ins.guard = none ∧
            ins.op.isLocal = false)) := by
        intro q hq
        rcases Bool.or_eq_true_iff.mp hq with h | h
        · exact .inl h
        · exact .inr (stopAtPc_spec h)
      have hb1 : b.pc = a.pc + 1 ∨ ∃ tgt u, op = .bra tgt u ∧ b.pc = tgt := by
        rcases hpc with h1 | h1 | h1
        · cases op <;> simp only [PTX.Proof.nextPc] at h1
          all_goals first | exact .inl h1 | exact .inr ⟨_, _, rfl, h1⟩
        · exact .inl h1
        · cases op <;> simp only [PTX.Proof.BrxTarget] at h1
          simp at hbra
      rcases hb1 with h1 | ⟨tgt, u, rfl, h1⟩
      · rw [h1]; exact hmem _ hnext
      · rw [h1]; exact hmem _ hbra

private theorem rtg_preserves_closed {L : Launch} {g : Nat} {u t' : TState} {pcs keep : List Nat}
    (hok : pcs.all (closedStepOk pcs keep) = true)
    (hu : pcs.contains u.pc = true ∨
      (7746 ≤ u.pc ∧ ∃ ins, kernel.code[u.pc]? = some ins ∧ ins.guard = none ∧
        ins.op.isLocal = false))
    (hrt : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') :
    ∀ r ∈ keep, t'.regs r = u.regs r := by
  revert hu
  induction hrt using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ _; rfl
  | head hab _ ih =>
    intro hu
    rcases hu with hmem | hstop
    · have hck := List.all_eq_true.mp hok _ (List.contains_iff_mem.mp hmem)
      obtain ⟨hreg, hb⟩ := closed_step hck hab
      intro r hr
      exact (ih hb r hr).trans (hreg r hr)
    · exact absurd hab (not_tau_of_stop hstop)

private theorem rtg_after_single {L : Launch} {g : Nat} {a b c : TState}
    (hstop : stopAtPc c.pc = true)
    (hab : Tau kernel Assumptions.all L g a b)
    (hac : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a c) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) b c := by
  rcases Relation.ReflTransGen.cases_head hac with rfl | ⟨b', hab', hrest⟩
  · exact absurd hab (not_tau_of_stop (stopAtPc_spec hstop))
  · rw [tau_det hab hab']; exact hrest

private theorem rtg_eq_of_stop_pc {L : Launch} {g : Nat} {a b : TState}
    (hstop : stopAtPc a.pc = true)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a b) : a = b := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨b', hab', -⟩
  · rfl
  · exact absurd hab' (not_tau_of_stop (stopAtPc_spec hstop))

private theorem rtg_after_prefix {L : Launch} {g : Nat} {a b c : TState}
    (hstop : stopAtPc c.pc = true)
    (h1 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a b)
    (h2 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a c) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) b c := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | head hab _ ih => exact ih (rtg_after_single hstop hab h2)

private def notWrittenBy (op : Op) (r : Nat) : Bool := !(PTX.Proof.writesRegs op).contains r

private def splitStepOk (keep : List Nat) (allowed : List Nat) (pc : Nat) : Bool :=
  decide (7746 ≤ pc) && decide (pc ≤ 9205) &&
  match sAt pc with
  | none => false
  | some ins =>
    keep.all (notWrittenBy ins.op) &&
    match ins.op with
    | .bra tgt _ => allowed.contains (pc + 1) && allowed.contains tgt
    | .brx .. => false
    | _ => allowed.contains (pc + 1)

private theorem split_step {L : Launch} {g : Nat} {a b : TState} {keep allowed : List Nat}
    (hok : splitStepOk keep allowed a.pc = true) (hstep : Tau kernel Assumptions.all L g a b) :
    b.fault = none ∧ (∀ r ∈ keep, b.regs r = a.regs r) ∧ allowed.contains b.pc = true := by
  simp only [splitStepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hge, -⟩, hbody⟩ := hok
  obtain ⟨ins, hc, -, hfb, hregs, hpc⟩ := tau_frame hstep hge
  cases hs : sAt a.pc with
  | none => rw [hs] at hbody; cases hbody
  | some ins' =>
    obtain rfl := Option.some.inj ((sAt_kernel hs).symm.trans hc)
    rw [hs] at hbody
    simp only [Bool.and_eq_true] at hbody
    obtain ⟨hwr, hnext⟩ := hbody
    refine ⟨hfb, fun r hr => hregs r fun hm => ?_, ?_⟩
    · have h1 := List.all_eq_true.mp hwr r hr
      simp [notWrittenBy, hm] at h1
    · rcases hins : ins'.op with _ | _ | _ <;> rw [hins] at hnext hpc
      all_goals first
        | (rcases hpc with h1 | h1 | h1
           · simp only [PTX.Proof.nextPc] at h1; rw [h1]
             first | exact hnext | exact (Bool.and_eq_true _ _ ▸ hnext).2
           · rw [h1]; first | exact hnext | exact (Bool.and_eq_true _ _ ▸ hnext).1
           · simp only [PTX.Proof.BrxTarget] at h1)
        | (simp at hnext)

private theorem rtg_split_closed {L : Launch} {g midPc : Nat}
    {keep pcs : List Nat} {a c : TState}
    (hclose : pcs.all (fun pc => splitStepOk keep (midPc :: pcs) pc) = true)
    (ha : pcs.contains a.pc = true)
    (hc : pcs.contains c.pc = false)
    (hflt : a.fault = none)
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a c) :
    ∃ b, Relation.ReflTransGen (Tau kernel Assumptions.all L g) a b ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) b c ∧
      b.pc = midPc ∧ b.fault = none ∧ ∀ r ∈ keep, b.regs r = a.regs r := by
  revert ha hflt
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro ha _; rw [ha] at hc; cases hc
  | head hstep hrest ih =>
    rename_i a b
    intro ha _
    have hok := List.all_eq_true.mp hclose a.pc (List.contains_iff_mem.mp ha)
    obtain ⟨hfltb, hreg, hmem⟩ := split_step hok hstep
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hmem
    rcases hmem with hbmid | hbpcs
    · exact ⟨b, .single hstep, hrest, hbmid, hfltb, hreg⟩
    · obtain ⟨d, h1, h2, hdpc, hdflt, hdreg⟩ := ih hbpcs hfltb
      exact ⟨d, .head hstep h1, h2, hdpc, hdflt, fun r hr => (hdreg r hr).trans (hreg r hr)⟩

/-! ## 5. Data-step lemmas per site -/

/-- `setp.lt.f32 d, a, 0f3F800000`. -/
private abbrev setpLtInstr (d a : Nat) : FloatInstr :=
  { op := .setp (.ord .lt) none, ty := ⟨.f32, 1⟩, dsts := [some d],
    srcs := [.reg a, .f32imm 1065353216] }

/-- `setp.ne.f32 d, a, 0f00000000`. -/
private abbrev setpNeInstr (d a : Nat) : FloatInstr :=
  { op := .setp (.ord .ne) none, ty := ⟨.f32, 1⟩, dsts := [some d], srcs := [.reg a, .f32imm 0] }

private theorem zero_read :
    Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 0)) = some (.ok ((0 : ℝ) : EReal)) := by
  have hv : valFloat .f32 (b32 0) = .ok ((0 : ℚ) : ℝ) :=
    valFloat_b32 (by decide +kernel) (by decide)
  simpa [b32] using readEReal_of_valFloat hv

private theorem tau_setp_f32_lt_one {L : Launch} {g d a : Nat} {s : Sc} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (setpLtInstr d a)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some s.val) :
    Tau kernel Assumptions.all L g t
      (PTX.next (setReg t d (.pred (Assumption.erealCompare .lt (s.real : EReal) (1 : ℝ))))) := by
  refine tau_of_execLocalA hcode hflt rfl ?_
  refine idealAt_float_corr (form := .setp .f32) hpc (by decide) rfl ?_
  simp [Assumption.execIdealFloat, Assumption.readERealOpnd, readReg, ha, sc_read, one_read,
    Assumption.bindRead, pure, Except.pure]

private theorem tau_setp_f32_ne_zero {L : Launch} {g d a : Nat} {x : ℝ} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (setpNeInstr d a)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some (fv x)) :
    Tau kernel Assumptions.all L g t
      (PTX.next (setReg t d (.pred (Assumption.erealCompare .ne (x : EReal) (0 : ℝ))))) := by
  refine tau_of_execLocalA hcode hflt rfl ?_
  refine idealAt_float_corr (form := .setp .f32) hpc (by decide) rfl ?_
  have hx := readEReal_float x
  simp only [f32] at hx
  simp [Assumption.execIdealFloat, Assumption.readERealOpnd, readReg, ha, fv, hx, zero_read,
    Assumption.bindRead, pure, Except.pure]

private theorem tau_selp_f32 {L : Launch} {g d p : Nat} {a b : Opnd} {va vb : Value} {bv : Bool}
    {t : TState} (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .int ⟨.selp, .float .f32, false, [some d],
      [a, b, .reg p]⟩⟩)
    (hflt : t.fault = none) (hp : t.regs p = some (.pred bv))
    (ha : readValue L g t 32 a = .ok va) (hb : readValue L g t 32 b = .ok vb)
    (hwa : va.bytes = 4) (hwb : vb.bytes = 4)
    (hloc : (Op.int ⟨.selp, .float .f32, false, [some d], [a, b, .reg p]⟩).isLocal = true) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t d (if bv then va else vb))) := by
  refine tau_of_execLocalA hcode hflt hloc ?_
  rw [Assumptions.execLocalA_all_eq_numeric,
    Assumptions.execLocalA_eq_nil (not_swExp2_of_ge hpc) rfl, execLocalA_nil]
  exact execLocal_selp_of hp ha hb hwa hwb

private theorem fRecip_eq_inv_recipV (x : ℝ) : fRecip x = (recipV x)⁻¹ := by
  unfold fRecip recipV
  by_cases h : x = 0 <;> simp [h]

private theorem tau_rcp_of {L : Launch} {g d a : Nat} {x : ℝ} {va : Value} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (rcpInstr true d a)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some va) (hx : valFloat .f32 va = .ok (recipV x)) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t d (fv (fRecip x)))) := by
  refine tau_of_execLocalA hcode hflt rfl ?_
  rw [exec_rcp_fin (approxAt_rcp_corr hpc) ha hx (recipV_ne_zero x), fRecip_eq_inv_recipV,
    one_div]
  rfl

private theorem tau_rcp_recipV {L : Launch} {g d a : Nat} {x : ℝ} {t : TState}
    (hpc : 7746 ≤ t.pc)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (rcpInstr true d a)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some (fv (recipV x))) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t d (fv (fRecip x)))) :=
  tau_rcp_of hpc hcode hflt ha (valFloat_fl _)

private theorem lg2_rules_none {L : Launch} {g d a : Nat} {t : TState} :
    Assumptions.idealArith.localRule L g t (.float (lg2Instr true d a)) = none ∧
    Assumptions.approx.localRule L g t (.float (lg2Instr true d a)) = none ∧
    Assumptions.bf16Convert.localRule L g t (.float (lg2Instr true d a)) = none ∧
    Assumptions.swExp2.localRule L g t (.float (lg2Instr true d a)) = none :=
  ⟨Assumption.idealReal_localRule_none fun f hf => by simp [Assumption.FloatForm.ofOp] at hf,
   Assumption.approxExact_localRule_none fun f hf => by simp [Assumption.ApproxForm.ofOp] at hf,
   rfl, rfl⟩

private theorem tau_lg2_nonneg {L : Launch} {g d a : Nat} {x : ℝ} {t : TState}
    (hpc : t.pc = 9061 ∨ t.pc = 9075)
    (hcode : kernel.code[t.pc]? = some ⟨none, .float (lg2Instr true d a)⟩)
    (hflt : t.fault = none) (ha : t.regs a = some (fv x)) (hx : 0 ≤ x) :
    Tau kernel Assumptions.all L g t (PTX.next (setReg t d (lg2V (Real.logb 2) x))) := by
  refine tau_of_execLocalA hcode hflt rfl ?_
  have hge : 7746 ≤ t.pc := by rcases hpc with h | h <;> omega
  have hmem : Assumptions.lg2Sites.contains t.pc = true := by
    rcases hpc with h | h <;> simp [h, Assumptions.lg2Sites]
  have hmem' : t.pc ∈ Assumptions.lg2Sites := List.contains_iff_mem.mp hmem
  obtain ⟨h1, h2, h4, h5⟩ := lg2_rules_none (L := L) (g := g) (d := d) (a := a) (t := t)
  have hrd : Assumption.readERealOpnd t .f32 (.reg a) = some (.ok (x : EReal)) := by
    have hx' := readEReal_float x
    simp only [f32] at hx'
    simp [Assumption.readERealOpnd, readReg, ha, fv, hx', pure, Except.pure]
  refine exec_lg2_nonneg ha (fun hpos => ?_) (fun h0 => ?_) hx
  · rw [Assumptions.execLocalA_all_eq_numeric, ((segFree_numeric hge).at rfl).exec]
    simp [execLocalRule, Assumptions.numeric, h1, h2, Assumptions.lg2,
      Assumptions.lg2Operands, Assumption.readFinite, hrd, Assumption.bindRead, hpos,
      EReal.coe_ne_top, EReal.coe_ne_bot, pure, Except.pure, f32, hmem']
  · rw [Assumptions.execLocalA_all_eq_numeric, ((segFree_numeric hge).at rfl).exec]
    apply execLocalRule_of_none
    intro r hr
    simp only [Assumptions.numeric, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · simp [Assumptions.lg2, Assumptions.lg2Operands, Assumption.readFinite, hrd,
        Assumption.bindRead, h0, pure, Except.pure]
    · exact h4
    · exact h5

private theorem scale_read {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    0 < scaleR p ∧
    Assumption.readEReal .f32 (w32 (paramW p.scaleLog2Bits)) =
      some (.ok ((scaleR p : ℝ) : EReal)) := by
  obtain ⟨s, -, hs, -, hspos, -⟩ := hp.scales
  have hlt : p.scaleLog2Bits < 2 ^ 32 :=
    (hp.values (12, p.scaleLog2Bits) (by simp [Params.scalarWords])).1
  have hsr : scaleR p = (s : ℝ) := by simp [scaleR, hs]
  refine ⟨by rw [hsr]; exact_mod_cast hspos, ?_⟩
  have htr : truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits) = BitVec.ofNat 64 p.scaleLog2Bits := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 by decide), Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega)]
  have hv := readEReal_of_valFloat (valFloat_b32 hs (by omega))
  simpa [w32, paramW, htr, hsr, b32] using hv

private theorem ln2F_read :
    Assumption.readEReal .f32 (.bits 32 (BitVec.ofNat 64 1060205080)) =
      some (.ok ((ln2F : ℝ) : EReal)) := by
  have hv : valFloat .f32 (b32 1060205080) = .ok (((1453635 / 2097152 : ℚ)) : ℝ) :=
    valFloat_b32 (by decide +kernel) (by decide)
  have h := readEReal_of_valFloat hv
  simp only [b32] at h
  rw [h]
  norm_num [ln2F]

private abbrev fmaInstr (d a b c : Nat) : FloatInstr :=
  { op := .fma, ty := ⟨.f32, 1⟩, rnd := some .rn, dsts := [some d],
    srcs := [.reg a, .reg b, .reg c] }

private abbrev mulImmInstr (d a : Nat) (k : Nat) : FloatInstr :=
  { op := .mul, ty := ⟨.f32, 1⟩, dsts := [some d], srcs := [.reg a, .f32imm k] }

private theorem erealRead (e : EReal) :
    Assumption.readEReal .f32 (Assumption.erealValue .f32 e) = some (.ok e) := by
  unfold Assumption.erealValue
  split_ifs with h1 h2
  · subst h1; rfl
  · subst h2; rfl
  · simp only [Assumption.readEReal, ite_true, pure, Except.pure, EReal.coe_toReal h1 h2]

private theorem lg2V_read (rs : ℝ) :
    Assumption.readEReal .f32 (lg2V (Real.logb 2) rs) =
      some (.ok (if rs = 0 then ⊥ else ((Real.logb 2 rs : ℝ) : EReal))) := by
  by_cases h0 : rs = 0
  · simp only [lg2V, h0, ↓reduceIte, readEReal_negInf]
  · simp only [lg2V, h0, ↓reduceIte, readEReal_float]

private theorem scale_mul_ne_top {s : ℝ} (hs : 0 < s) (x : Mx) : (s : EReal) * x.1 ≠ ⊤ := by
  rcases x with ⟨x, hnt⟩
  induction x using EReal.rec with
  | bot => rw [EReal.coe_mul_bot_of_pos hs]; exact bot_ne_top
  | top => exact absurd rfl hnt
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _

private theorem mulE_coe_left {s : ℝ} (hs : s ≠ 0) (x : EReal) :
    Assumption.mulEReal (s : EReal) x = some (s * x) := by
  unfold Assumption.mulEReal
  split_ifs with h
  · exfalso
    rcases h with ⟨h, -⟩ | ⟨-, h | h⟩
    · exact hs (EReal.coe_eq_zero.mp h)
    · exact EReal.coe_ne_top _ h
    · exact EReal.coe_ne_bot _ h
  · rfl

private theorem mulE_coe_right {s : ℝ} (hs : s ≠ 0) (x : EReal) :
    Assumption.mulEReal x (s : EReal) = some (x * s) := by
  unfold Assumption.mulEReal
  split_ifs with h
  · exfalso
    rcases h with ⟨-, h | h⟩ | ⟨h, -⟩
    · exact EReal.coe_ne_top _ h
    · exact EReal.coe_ne_bot _ h
    · exact hs (EReal.coe_eq_zero.mp h)
  · rfl

private theorem addE_of_ne_top {x y : EReal} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    Assumption.addEReal x y = some (x + y) := by
  unfold Assumption.addEReal
  split_ifs with h
  · exfalso
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact hx h
    · exact hy h
  · rfl

private theorem lse_seq_val {p : Params} {rs : ℝ} {rm : Mx} :
    (if Assumption.erealCompare .ne (rs : EReal) (0 : ℝ) = true then
      Assumption.erealValue .f32
        (((scaleR p : EReal) * rm.1 + (if rs = 0 then ⊥ else ((Real.logb 2 rs : ℝ) : EReal))) *
          (ln2F : ℝ))
     else Value.bits 32 (BitVec.ofNat 64 4286578688)) = lseSel p rs rm := by
  by_cases h0 : rs = 0
  · simp [lseSel, h0, Assumption.erealCompare]
  · simp [lseSel, h0, lseOf, Assumption.erealCompare]

private theorem tau_lse_seq {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) {t : TState} {dLg dFma dMul dSel rSum rMax rPred : Nat}
    {rs : ℝ} {rm : Mx}
    (hpc : t.pc = 9061 ∨ t.pc = 9075) (hflt : t.fault = none) (hrs : 0 ≤ rs)
    (hcLg : kernel.code[t.pc]? = some ⟨none, .float (lg2Instr true dLg rSum)⟩)
    (hcFma : kernel.code[t.pc + 1]? = some ⟨none, .float (fmaInstr dFma 7134 rMax dLg)⟩)
    (hcMul : kernel.code[t.pc + 2]? = some ⟨none, .float (mulImmInstr dMul dFma 1060205080)⟩)
    (hcSel : kernel.code[t.pc + 3]? = some ⟨none, .int ⟨.selp, .float .f32, false, [some dSel],
      [.reg dMul, .f32imm 4286578688, .reg rPred]⟩⟩)
    (hsum : t.regs rSum = some (fv rs))
    (hmax : t.regs rMax = some (mxVal rm))
    (hsc : t.regs 7134 = some (w32 (paramW p.scaleLog2Bits)))
    (hpred : t.regs rPred = some (.pred (Assumption.erealCompare .ne (rs : EReal) (0 : ℝ))))
    (hne1 : dLg ≠ 7134 ∧ dLg ≠ rMax ∧ dLg ≠ rPred)
    (hne2 : dFma ≠ rPred) (hne3 : dMul ≠ rPred) :
    ∃ t4, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t4 ∧
      t4.pc = t.pc + 4 ∧ t4.fault = none ∧
      t4.regs dSel = some (lseSel p rs rm) ∧
      ∀ r, r ≠ dLg → r ≠ dFma → r ≠ dMul → r ≠ dSel → t4.regs r = t.regs r := by
  obtain ⟨hspos, hscR⟩ := scale_read hp
  have hge : 7746 ≤ t.pc := by rcases hpc with h | h <;> omega
  let fmaE : EReal :=
    (scaleR p : EReal) * rm.1 + (if rs = 0 then ⊥ else ((Real.logb 2 rs : ℝ) : EReal))
  have hlg_ne_top : (if rs = 0 then ⊥ else ((Real.logb 2 rs : ℝ) : EReal)) ≠ ⊤ := by
    split_ifs
    · exact bot_ne_top
    · exact EReal.coe_ne_top _
  have h1 := tau_lg2_nonneg (L := L) (g := g) hpc hcLg hflt hsum hrs
  have h2 := tau_of_execLocalA (L := L) (g := g)
    (t := PTX.next (setReg t dLg (lg2V (Real.logb 2) rs))) hcFma hflt rfl
    (idealAt_float_corr (form := .fma .f32) (by simp only [PTX.next, setReg]; omega)
      (by decide) rfl
      (by
        simp only [Assumption.execIdealFloat]
        rw [readERealOpnd_reg (v := w32 (paramW p.scaleLog2Bits))
            (by simp [PTX.next, setReg_regs_ne hne1.1.symm, hsc]),
          readERealOpnd_reg (v := mxVal rm)
            (by simp [PTX.next, setReg_regs_ne hne1.2.1.symm, hmax]),
          readERealOpnd_reg (v := lg2V (Real.logb 2) rs) (by simp [PTX.next, setReg]), hscR,
          erealRead, lg2V_read]
        simp only [Assumption.bindRead, mulE_coe_left hspos.ne', Option.bind_some,
          addE_of_ne_top (scale_mul_ne_top hspos rm) hlg_ne_top, Option.map_some]
        rfl))
  have h3 := tau_of_execLocalA (L := L) (g := g)
    (t := PTX.next (setReg (PTX.next (setReg t dLg (lg2V (Real.logb 2) rs))) dFma
      (Assumption.erealValue .f32 fmaE))) hcMul hflt rfl
    (idealAt_float_corr (form := .mul .f32) (by simp only [PTX.next, setReg]; omega)
      (by decide) rfl
      (by
        simp only [Assumption.execIdealFloat]
        rw [readERealOpnd_reg (v := Assumption.erealValue .f32 fmaE) (by simp [PTX.next, setReg])]
        simp only [Assumption.readERealOpnd, erealRead, ln2F_read, Assumption.bindRead,
          mulE_coe_right (show (ln2F : ℝ) ≠ 0 by norm_num [ln2F]), Option.map_some]
        rfl))
  have h4 := tau_selp_f32 (L := L) (g := g)
    (t := PTX.next (setReg (PTX.next (setReg (PTX.next (setReg t dLg (lg2V (Real.logb 2) rs)))
      dFma (Assumption.erealValue .f32 fmaE))) dMul
      (Assumption.erealValue .f32 (fmaE * (ln2F : ℝ)))))
    (bv := Assumption.erealCompare .ne (rs : EReal) ((0 : ℝ) : EReal))
    (by simp only [PTX.next, setReg]; omega) hcSel hflt
    (by simp [PTX.next, setReg_regs_ne hne3.symm, setReg_regs_ne hne2.symm,
      setReg_regs_ne hne1.2.2.symm, hpred])
    (readValue_reg (v := Assumption.erealValue .f32 (fmaE * (ln2F : ℝ)))
      (by simp [PTX.next, setReg])) rfl
    (by simp [Assumption.erealValue]; split_ifs <;> rfl) rfl rfl
  refine ⟨_, .head h1 (.head h2 (.head h3 (.head h4 .refl))), ?_, hflt, ?_, ?_⟩
  · simp only [PTX.next, setReg]
  · simp only [PTX.next, setReg, Function.update_self]
    rw [lse_seq_val]
  · intro r h1' h2' h3' h4'
    simp only [PTX.next, setReg_regs_ne h4', setReg_regs_ne h3', setReg_regs_ne h2',
      setReg_regs_ne h1']

/-! ### Rescale `DataStep` (`rscale`, `rvote`, `rld`, `rldw`, `rst`) -/

private theorem flN_get {n : Nat} {vals : List Value} {f : Nat → ℝ} (h : flN n vals = some f)
    {i : Nat} (hi : i < n) : vals[i]? = some (fv (f i)) := by
  unfold flN at h
  split_ifs at h with hall
  cases h
  have hmem := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  have hg : vals.getD i (.pred false) = (vals[i]?).getD (.pred false) := by
    simp [List.getD_eq_getElem?_getD]
  show vals[i]? = some (fv ((fl32 (vals.getD i (.pred false))).getD 0))
  rw [hg] at hmem ⊢
  cases hget : vals[i]? with
  | none => simp [hget, fl32] at hmem
  | some v =>
    simp only [hget, Option.getD_some] at hmem ⊢
    cases v with
    | float fmt x => cases fmt <;> simp [fl32] at hmem ⊢
    | _ => simp [fl32] at hmem

private theorem setRegs_get_nodup {t : TState} {ds : List Nat} {vals : List Value}
    (hnd : ds.Nodup) (hlen : vals.length = ds.length) {i : Nat} (hi : i < ds.length) :
    (setRegs t ds vals).regs ds[i] = vals[i]? := by
  induction ds generalizing t vals i with
  | nil => simp at hi
  | cons d ds ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vals =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnd
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem?_cons_zero, setRegs]
        have hnot : d ∉ ds := hnd.1
        have hfr : ∀ (t' : TState) (l : List Nat) (vs : List Value),
            d ∉ l → (setRegs t' l vs).regs d = t'.regs d := by
          intro t' l vs hn
          induction l generalizing t' vs with
          | nil => rfl
          | cons x xs ih' =>
            cases vs with
            | nil => rfl
            | cons w ws =>
              have hne : d ≠ x := fun he => hn (by subst he; exact .head _)
              exact (ih' _ _ (fun hm => hn (.tail _ hm))).trans (setReg_regs_ne hne)
        rw [hfr _ _ _ hnot]; simp [setReg]
      | succ i =>
        simp only [List.getElem_cons_succ, List.getElem?_cons_succ, setRegs]
        exact ih hnd.2 hlen (by simpa using hi)

private theorem setRegs_regs_notMem {t : TState} {ds : List Nat} {vals : List Value} {r : Nat}
    (h : r ∉ ds) : (setRegs t ds vals).regs r = t.regs r := by
  induction ds generalizing t vals with
  | nil => rfl
  | cons d ds ih =>
    cases vals with
    | nil => rfl
    | cons v vals =>
      simp only [setRegs]
      have hne : r ≠ d := fun he => h (by subst he; exact .head _)
      rw [ih (fun hm => h (.tail _ hm)), setReg_regs_ne hne]

/-! ### Sites (DA) -/

/-! ### Data worker A: `rscale`, `rvote`, `rld`, `rst` -/

private theorem da_fires_load32_cont {L : Launch} {g pc b bw d : Nat} {sp : Space}
    {t u : TState} {a : MemAccess} {e : Event}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hd : a.regs = [d])
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    ∃ acc bs, e = ⟨pc, .rd acc bs⟩ ∧ u = afterLoad t [d] bs := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc, hd] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
  cases heff : effAddr L g t sp b a.addr.off with
  | error f => simp only [heff, Fires] at hf; cases hf.2
  | ok loc =>
    simp only [heff] at hf
    cases ha : elemAcc loc (a.elem.width / 8) ([d] : List Nat).length t.sub with
    | error f => simp only [ha, Fires] at hf; cases hf.2
    | ok acc =>
      simp only [ha, Fires] at hf
      obtain ⟨bs, -, he, ho⟩ := hf
      exact ⟨acc, bs, he, Option.some.inj ho⟩

private theorem da_fires_ballot_cont {L : Launch} {g pc dst p : Nat}
    {t u : TState} {e : Event} (hb32 : L.block % 32 = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.warp ⟨.vote .ballot false, some (.int .b 32), [some dst], [.reg p],
        some (.imm (-1))⟩)) e (some u)) :
    ∃ pred b, e = ⟨pc, .vote (2 ^ 32 - 1) pred b⟩ ∧
      u = PTX.next (setReg t dst (.bits 32 (BitVec.ofNat 64 b.toNat))) := by
  have hm : readBits L g t 32 (.imm (-1)) = .ok (truncBits 32 (BitVec.ofInt 64 (-1))) := rfl
  simp only [eventTmpl, warpTmpl, WarpInstr.rule, voteTmpl, hm, hb32] at hf
  cases hr : readReg t p with
  | error f => simp only [readPred, hr, Fires] at hf; cases hf.2
  | ok pv =>
    cases pv with
    | pred b =>
      simp only [readPred, hr, Bool.bne_false, Fires] at hf
      obtain ⟨bal, he, ho⟩ := hf
      exact ⟨b, bal, he, Option.some.inj ho⟩
    | _ => simp only [readPred, hr, Fires] at hf; cases hf.2

private theorem da_tcTmpl_tcLd_cases {L : Launch} {g ta : Nat} {ds : List Nat} {t : TState} :
    (∃ f, tcTmpl L g t (.tcLd ds ta .s32x32b none) = .ub f) ∨
    ∃ a, tcTmpl L g t (.tcLd ds ta .s32x32b none) =
      .tcLd a ds.length .s32x32b (fun vals => setRegs (PTX.next t) ds vals) := by
  simp only [tcTmpl]
  by_cases hb : L.block % 32 = 0
  · simp only [hb, ↓reduceIte]
    by_cases hcnt : TcShape.s32x32b.countOk ds.length = true
    · simp only [hcnt, ↓reduceIte]
      cases hrb : readBits L g t 32 (.reg ta) with
      | error f => exact .inl ⟨f, by simp [bind, Except.bind, ofExec]⟩
      | ok a =>
        by_cases hok : tcDataAddressOk L g .s32x32b a.toNat = true
        · refine .inr ⟨a.toNat, ?_⟩
          simp [hok, bind, Except.bind, pure, Except.pure, ofExec, ldResult]
        · exact .inl ⟨.noRule, by
            simp [hok, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩
    · exact .inl ⟨.noRule, by
        simp [hcnt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩
  · exact .inl ⟨.noRule, by
      simp [hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩

private theorem da_fires_tcLd_wait0_cont {L : Launch} {g pc ta : Nat} {ds : List Nat}
    {t u : TState} {e : Event}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = true) (hsub : t.sub = 0)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e (some u)) :
    ∃ a vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals .s32x32b)⟩ ∧
      u = { setRegs (PTX.next t) ds vals with pc := t.pc, sub := 1 } := by
  rw [tc_ld_load_tmpl hw hsub] at hf
  rcases da_tcTmpl_tcLd_cases (L := L) (g := g) (ta := ta) (ds := ds) (t := t) with
    ⟨f, h⟩ | ⟨a, h⟩
  · rw [h] at hf; simp [Tmpl.thenWaitLd, Fires] at hf
  · rw [h] at hf; simp only [Tmpl.thenWaitLd, Fires] at hf
    obtain ⟨vals, hlen, he, ho⟩ := hf
    exact ⟨a, vals, hlen, he, Option.some.inj ho⟩

private theorem da_fires_ofExec_cont {pc : Nat} {r : Exec Tmpl} {e : Event} {u : TState}
    (hf : Fires pc (ofExec r) e (some u)) : ∃ m, r = .ok m ∧ Fires pc m e (some u) := by
  cases r with
  | error f => simp [ofExec, Fires] at hf
  | ok m => exact ⟨m, rfl, hf⟩

private theorem da_fires_tcSt_noWait_cont {L : Launch} {g pc ta : Nat} {ss : List Opnd}
    {t u : TState} {e : Event}
    (hw : Assumptions.all.any (·.tcStWaitLd t.pc) = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcSt ta ss .s32x32b)) e (some u)) :
    u = PTX.next t := by
  rw [eventTmpl_tcSt_noWait hw] at hf
  simp only [tcTmpl] at hf
  obtain ⟨m, hm, hfm⟩ := da_fires_ofExec_cont hf
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hm
  split_ifs at hm
  · cases hr : readBits L g t 32 (.reg ta) with
    | error f => simp [hr] at hm
    | ok a =>
      simp only [hr] at hm
      split_ifs at hm
      · cases hvs : ss.mapM (readValue L g t 32) with
        | error f => simp [hvs] at hm
        | ok vs =>
          simp only [hvs] at hm
          split_ifs at hm
          · cases hm; exact Option.some.inj hfm.2

/-- Static facts on the rescale `tcgen05.ld` sites: shape, wait hook, nodup destinations
disjoint from the scale register, a stop pc. -/
private def da_rldCheck (st : Fin 2) (c : Fin 8) : Bool :=
  let pc := (Site.rld st c).pc
  stopAtPc pc &&
  match sAt pc with
  | some ⟨none, .tcLd ds _ .s32x32b none⟩ =>
    Assumptions.all.any (·.tcLdWait pc) && ds.length == 16 && decide ds.Nodup &&
      !ds.contains (rScaleRegAt st) && !ds.contains (rPairRegAt st)
  | _ => false

private theorem da_rldCheck_all : ∀ (st : Fin 2) (c : Fin 8), da_rldCheck st c = true := by
  decide +kernel

private theorem da_rld_code (st : Fin 2) (c : Fin 8) :
    ∃ ds ta, kernel.code[(Site.rld st c).pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ ∧
      Assumptions.all.any (·.tcLdWait (Site.rld st c).pc) = true ∧ ds.length = 16 ∧
      ds.Nodup ∧ rScaleRegAt st ∉ ds ∧ rPairRegAt st ∉ ds ∧
      stopAtPc (Site.rld st c).pc = true ∧
      ∀ i, tcDstRegAt (rldPc st c) i = ds.getD i 0 := by
  have hck := da_rldCheck_all st c
  unfold da_rldCheck at hck
  cases h : sAt (Site.rld st c).pc with
  | none => simp [h] at hck
  | some ins =>
    rcases ins with ⟨gd, op⟩
    cases gd with
    | some _ => simp [h] at hck
    | none =>
      cases op with
      | tcLd ds ta sh red =>
        cases sh <;> cases red <;> simp only [h, Bool.false_eq_true, Bool.and_false] at hck
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hck
        obtain ⟨hs, ⟨⟨⟨hw, hl⟩, hnd⟩, h1⟩, h2⟩ := hck
        have hk := sAt_kernel h
        refine ⟨ds, ta, hk, hw, hl, hnd, by simpa using h1, by simpa using h2, hs, fun i => ?_⟩
        simp only [tcDstRegAt]
        rw [show Decoded.kernel.code[rldPc st c]? = _ from hk]
      | _ => simp [h] at hck

private def da_rstCheck (st : Fin 2) (c : Fin 8) : Bool :=
  let pc := (Site.rst st c).pc
  (c.val == 7 || stopAtPc (pc + 1) && pc + 1 == (Site.rld st (c + 1)).pc) &&
  match sAt pc with
  | some ⟨none, .tcSt _ _ .s32x32b⟩ => !(Assumptions.all.any (·.tcStWaitLd pc))
  | _ => false

private theorem da_rstCheck_all : ∀ (st : Fin 2) (c : Fin 8), da_rstCheck st c = true := by
  decide +kernel

private theorem da_rst_code (st : Fin 2) (c : Fin 8) :
    ∃ ta ss, kernel.code[(Site.rst st c).pc]? = some ⟨none, .tcSt ta ss .s32x32b⟩ ∧
      Assumptions.all.any (·.tcStWaitLd (Site.rst st c).pc) = false ∧
      (c.val ≠ 7 → stopAtPc ((Site.rst st c).pc + 1) = true ∧
        (Site.rst st c).pc + 1 = (Site.rld st (c + 1)).pc) := by
  have hck := da_rstCheck_all st c
  unfold da_rstCheck at hck
  cases h : sAt (Site.rst st c).pc with
  | none => simp [h] at hck
  | some ins =>
    rcases ins with ⟨gd, op⟩
    cases gd with
    | some _ => simp [h] at hck
    | none =>
      cases op with
      | tcSt ta ss sh =>
        cases sh <;> simp only [h, Bool.false_eq_true, Bool.and_false] at hck
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          Bool.not_eq_true'] at hck
        obtain ⟨h7, hw⟩ := hck
        refine ⟨ta, ss, sAt_kernel h, hw, fun hc => ?_⟩
        rcases h7 with h7 | ⟨hs, hp⟩
        · exact absurd h7 hc
        · exact ⟨hs, hp⟩
      | _ => simp [h] at hck

private theorem da_scale32_some {val : Value} {f : Sc → D} {d' : D}
    (h : scale32 val f = some (some d')) : ∃ s : Sc, val = s.val ∧ d' = f s := by
  unfold scale32 at h
  split at h
  · exact ⟨.num _, rfl, (Option.some.inj (Option.some.inj h)).symm⟩
  · split_ifs at h with hx
    · subst hx; exact ⟨.one, rfl, (Option.some.inj (Option.some.inj h)).symm⟩
    · simp at h
  · cases h

private theorem da_fin2 (st : Fin 2) : st = 0 ∨ st = 1 := by
  fin_cases st <;> simp

private theorem da_sOf_setS (v : V) (x : Sc) (st : Fin 2) : sOf (setS v x st) st = x := by
  fin_cases st <;> rfl

private theorem da_sOf_setB (v : V) (b : BitVec 64) (st : Fin 2) :
    sOf (setB v b st) st = sOf v st := by
  fin_cases st <;> rfl

private theorem dataStep_rscale {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (v : V)
    (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.rscale st, v, k⟩ := by
  intro t e u d' ins ht hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hsub : t.sub = 0 := ht.1.2.1
  have hacc : t.acc = [] := ht.1.2.2.1
  have hflt : t.fault = none := ht.1.2.2.2.1
  rcases da_fin2 st with rfl | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_92)
    obtain ⟨acc, bs, rfl, rfl⟩ := da_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    simp only [Data.code, Correction.succ] at hn
    cases hrb : rebuild 3 bs with
    | error f => rw [hrb] at hn; cases hn
    | ok val =>
      rw [hrb] at hn
      obtain ⟨sc, rfl, rfl⟩ := da_scale32_some hn
      rw [afterLoad_ok hsub hacc hrb]
      have hpc0 : t.pc = 8007 := ht.1.1
      have hpc : (PTX.next (setReg t 1651 sc.val)).pc = 8008 := by
        simp [PTX.next, setReg, hpc0]
      have htau := tau_setp_f32_lt_one (L := L) (g := g) (d := 731) (a := 1651) (s := sc)
        (t := PTX.next (setReg t 1651 sc.val)) (by omega)
        (by rw [hpc]; exact sAt_kernel (by rfl)) hflt (by simp [PTX.next, setReg])
      refine .inl (SiteMachine.Over.DataStep.of_run (.single htau)
        (stops_of_site (by rw [show ∀ x y, (PTX.next (setReg x 731 y)).pc = x.pc + 1 from
            fun _ _ => rfl, hpc]; exact Shard6.code_vote_9)
          hflt rfl rfl) ?_)
      simp only [DataAt, da_sOf_setS, rScaleReg_eq.1, rScalePred_eq.1]
      exact ⟨by simp [PTX.next, setReg], by simp [PTX.next, setReg]⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_93)
    obtain ⟨acc, bs, rfl, rfl⟩ := da_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    simp only [Data.code, Correction.succ] at hn
    cases hrb : rebuild 3 bs with
    | error f => rw [hrb] at hn; cases hn
    | ok val =>
      rw [hrb] at hn
      obtain ⟨sc, rfl, rfl⟩ := da_scale32_some hn
      rw [afterLoad_ok hsub hacc hrb]
      have hpc0 : t.pc = 8226 := ht.1.1
      have hpc : (PTX.next (setReg t 1652 sc.val)).pc = 8227 := by
        simp [PTX.next, setReg, hpc0]
      have htau := tau_setp_f32_lt_one (L := L) (g := g) (d := 733) (a := 1652) (s := sc)
        (t := PTX.next (setReg t 1652 sc.val)) (by omega)
        (by rw [hpc]; exact sAt_kernel (by rfl)) hflt (by simp [PTX.next, setReg])
      refine .inl (SiteMachine.Over.DataStep.of_run (.single htau)
        (stops_of_site (by rw [show ∀ x y, (PTX.next (setReg x 733 y)).pc = x.pc + 1 from
            fun _ _ => rfl, hpc]; exact Shard6.code_vote_10)
          hflt rfl rfl) ?_)
      simp only [DataAt, da_sOf_setS, rScaleReg_eq.2, rScalePred_eq.2]
      exact ⟨by simp [PTX.next, setReg], by simp [PTX.next, setReg]⟩

private theorem da_sOf_xs (v : V) (xs : Nat → ℝ) (st : Fin 2) :
    sOf { v with xs := xs } st = sOf v st := by
  rcases da_fin2 st with rfl | rfl <;> rfl

private theorem dataStep_rvote {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (st : Fin 2) (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.rvote st, v, k⟩ := by
  have hb32 : L.block % 32 = 0 := by rw [hp.block]
  intro t e u d' ins ht hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hsc : t.regs (rScaleRegAt st) = some (sOf v st).val := ht.2.1
  rcases da_fin2 st with rfl | rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_vote_9)
    obtain ⟨pred, bal, rfl, rfl⟩ := da_fires_ballot_cont hb32 hf
    simp only [Data.code, Correction.succ, Option.some.injEq] at hn
    subst hn
    have hpc0 : t.pc = 8009 := ht.1.1
    refine .inl fun t' hrt _ => ?_
    have hkeep := rtg_preserves_closed (keep := [1651]) (pcs := [8010, 8011, 8222])
      (by decide +kernel) (.inl (by simp [PTX.next, setReg, hpc0])) hrt
    have h1 : t'.regs 1651 = some (sOf v 0).val := by
      rw [hkeep 1651 (by simp)]; simpa [PTX.next, setReg, rScaleReg_eq.1] using hsc
    simp only [afterVote, D.ite]
    split
    · simp [DataAt]
    · simpa [DataAt, da_sOf_setB, rScaleReg_eq.1] using h1
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_vote_10)
    obtain ⟨pred, bal, rfl, rfl⟩ := da_fires_ballot_cont hb32 hf
    simp only [Data.code, Correction.succ, Option.some.injEq] at hn
    subst hn
    have hpc0 : t.pc = 8228 := ht.1.1
    refine .inl fun t' hrt _ => ?_
    have hkeep := rtg_preserves_closed (keep := [1652]) (pcs := [8229, 8230, 8441])
      (by decide +kernel) (.inl (by simp [PTX.next, setReg, hpc0])) hrt
    have h1 : t'.regs 1652 = some (sOf v 1).val := by
      rw [hkeep 1652 (by simp)]; simpa [PTX.next, setReg, rScaleReg_eq.2] using hsc
    simp only [afterVote, D.ite]
    split
    · simp [DataAt]
    · simpa [DataAt, da_sOf_setB, rScaleReg_eq.2] using h1

private theorem dataStep_rld {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (c : Fin 8) (v : V)
    (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.rld st c, v, k⟩ := by
  intro t e u d' ins ht hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨ds, ta, hcode, hw, hlen, hnd, hns, hnp, hstop, hdst⟩ := da_rld_code st c
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hpc0 : t.pc = (Site.rld st c).pc := ht.1.1
  obtain ⟨a, vals, hvl, rfl, rfl⟩ := da_fires_tcLd_wait0_cont (hpc0 ▸ hw) ht.1.2.1 hf
  simp only [Data.code, Correction.succ] at hn
  cases hfl : flN 16 vals with
  | none => simp [hfl] at hn
  | some xs =>
    simp only [hfl, ↓reduceIte, Option.some.injEq] at hn
    subst hn
    refine .inl fun t' hrt _ => ?_
    obtain rfl := rtg_eq_of_stop_pc (by show stopAtPc t.pc = true; rw [hpc0]; exact hstop) hrt
    have hs : t.regs (rScaleRegAt st) = some (sOf v st).val := ht.2.1
    have hpr : c.val > 0 → t.regs (rPairRegAt st) = some (sOf v st).pair := ht.2.2
    simp only [DataAt, da_sOf_xs]
    refine ⟨?_, fun hc0 => ?_, fun i => ?_⟩
    · exact (setRegs_regs_notMem hns).trans hs
    · exact (setRegs_regs_notMem hnp).trans (hpr hc0)
    · have hi16 : i.val < ds.length := by rw [hlen]; exact i.2
      rw [hdst, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi16, Option.getD_some]
      exact (setRegs_get_nodup hnd (hvl.trans rfl) hi16).trans (flN_get hfl i.2)

private theorem dataStep_rst {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (c : Fin 8) (v : V)
    (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.rst st c, v, k⟩ := by
  intro t e u d' ins ht hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨ta, ss, hcode, hw, hnext⟩ := da_rst_code st c
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hpc0 : t.pc = (Site.rst st c).pc := ht.1.1
  obtain rfl := da_fires_tcSt_noWait_cont (hpc0 ▸ hw) hf
  simp only [Data.code, Correction.succ] at hn
  by_cases h7 : c.val = 7
  · simp only [h7, ↓reduceIte, Option.some.injEq] at hn
    subst hn
    exact .inl fun _ _ _ => by simp [DataAt]
  · simp only [h7, ↓reduceIte, Option.some.injEq] at hn
    subst hn
    obtain ⟨hs, -⟩ := hnext h7
    refine .inl fun t' hrt _ => ?_
    obtain rfl := rtg_eq_of_stop_pc
      (by show stopAtPc (t.pc + 1) = true; rw [hpc0]; exact hs) hrt
    have h1 : t.regs (rScaleRegAt st) = some (sOf v st).val := ht.2.1
    have h2 : t.regs (rPairRegAt st) = some (sOf v st).pair := ht.2.2.1
    simp only [DataAt]
    exact ⟨h1, fun _ => h2⟩

/-! ### Sites (DB) -/

/-! ### `rldw`: pack, scale, unpack the 16 loaded rescale values -/

private def db_dst (pc : Nat) : Nat := ((sAt pc).map dstOfInstr).getD 0

private def db_tcD (pc i : Nat) : Nat :=
  match sAt pc with
  | some ins =>
    match ins.op with
    | .tcLd ds _ _ _ => ds.getD i 0
    | _ => 0
  | none => 0

private def db_tcS (pc i : Nat) : Nat :=
  match sAt pc with
  | some ins =>
    match ins.op with
    | .tcSt _ ss _ => match ss.getD i (.imm 0) with | .reg r => r | _ => 0
    | _ => 0
  | none => 0

private theorem db_dst_eq {pc : Nat} (h : (sAt pc).isSome = true) :
    dstRegAt pc = db_dst pc := by
  obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h
  exact dstRegAt_eq (by simp [hi, db_dst])

private theorem db_tcD_eq {pc : Nat} (i : Nat) (h : (sAt pc).isSome = true) :
    tcDstRegAt pc i = db_tcD pc i := by
  obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h
  unfold tcDstRegAt db_tcD
  rw [sAt_kernel hi, hi]
  rfl

private theorem db_tcS_eq {pc : Nat} (i : Nat) (h : (sAt pc).isSome = true) :
    tcSrcRegAt pc i = db_tcS pc i := by
  obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h
  unfold tcSrcRegAt db_tcS
  rw [sAt_kernel hi, hi]
  rfl

private abbrev db_off (c : Fin 8) : Nat := if c.val = 0 then 10 else 9
private abbrev db_P (st : Fin 2) (c : Fin 8) (i : Nat) : Nat := db_dst (rldPc st c + 1 + i)
private abbrev db_S (st : Fin 2) (c : Fin 8) (k : Nat) : Nat := db_tcD (rldPc st c) k
private abbrev db_M (st : Fin 2) (c : Fin 8) (i : Nat) : Nat :=
  db_dst (rldPc st c + db_off c + i)
private abbrev db_D (st : Fin 2) (c : Fin 8) (k : Nat) : Nat := db_tcS (rstPc st c) k
private abbrev db_rSc (st : Fin 2) : Nat := db_dst (Site.pc (.rscale st))
private abbrev db_rPr (st : Fin 2) : Nat := db_dst (if st.val = 0 then 8021 else 8240)

private abbrev db_pk (d a b : Nat) : MoveInstr := ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩
private abbrev db_unp (d0 d1 a : Nat) : MoveInstr :=
  ⟨.unpack, .int .b 64, [some d0, some d1], [.reg a]⟩

private def db_mvAt (pc : Nat) : Option MoveInstr :=
  match sAt pc with
  | some ⟨none, .move m⟩ => some m
  | _ => none

private def db_flAt (pc : Nat) : Option FloatInstr :=
  match sAt pc with
  | some ⟨none, .float f⟩ => some f
  | _ => none

private theorem db_mvAt_code {pc : Nat} {m : MoveInstr} (h : db_mvAt pc = some m) :
    kernel.code[pc]? = some ⟨none, .move m⟩ := by
  unfold db_mvAt at h
  split at h
  · rename_i hs; cases h; exact sAt_kernel hs
  · cases h

private theorem db_flAt_code {pc : Nat} {f : FloatInstr} (h : db_flAt pc = some f) :
    kernel.code[pc]? = some ⟨none, .float f⟩ := by
  unfold db_flAt at h
  split at h
  · rename_i hs; cases h; exact sAt_kernel hs
  · cases h

private theorem db_misc : ∀ (st : Fin 2) (c : Fin 8),
    7746 ≤ rldPc st c ∧ rstPc st c = rldPc st c + db_off c + 16 ∧
    stopAtPc (rstPc st c) = true ∧ (sAt (rldPc st c)).isSome = true ∧
    (sAt (rstPc st c)).isSome = true ∧ (sAt (Site.pc (.rscale st))).isSome = true ∧
    (sAt (if st.val = 0 then 8021 else 8240)).isSome = true := by
  decide +kernel

private theorem db_pk_code : ∀ (st : Fin 2) (c : Fin 8), ∀ i, i < 8 →
    db_mvAt (rldPc st c + 1 + i) =
      some (db_pk (db_P st c i) (db_S st c (14 - 2 * i)) (db_S st c (15 - 2 * i))) := by
  decide +kernel

private theorem db_P_ne_S : ∀ (st : Fin 2) (c : Fin 8), ∀ i, i < 8 → ∀ m, m < 16 →
    db_P st c i ≠ db_S st c m := by
  decide +kernel

private theorem db_P_inj : ∀ (st : Fin 2) (c : Fin 8), ∀ i, i < 8 → ∀ j, j < 8 → i ≠ j →
    db_P st c i ≠ db_P st c j := by
  decide +kernel

private theorem db_P_ne : ∀ (st : Fin 2) (c : Fin 8), ∀ i, i < 8 →
    db_P st c i ≠ db_rSc st ∧ db_P st c i ≠ db_rPr st := by
  decide +kernel

private theorem db_sc_code : ∀ st : Fin 2,
    db_mvAt (rldPc st 0 + 9) = some (db_pk (db_rPr st) (db_rSc st) (db_rSc st)) ∧
    db_rPr st ≠ db_rSc st := by
  decide +kernel

private theorem db_mul_code : ∀ (st : Fin 2) (c : Fin 8), ∀ i, i < 8 →
    db_flAt (rldPc st c + db_off c + i) =
      some (mul2Instr (db_M st c i) (db_P st c (7 - i)) (db_rPr st)) := by
  decide +kernel

private theorem db_M_ne : ∀ (st : Fin 2) (c : Fin 8), ∀ i, i < 8 →
    (∀ j, j < 8 → db_M st c i ≠ db_P st c j) ∧ db_M st c i ≠ db_rSc st ∧
    db_M st c i ≠ db_rPr st := by
  decide +kernel

private theorem db_M_inj : ∀ (st : Fin 2) (c : Fin 8), ∀ i, i < 8 → ∀ j, j < 8 → i ≠ j →
    db_M st c i ≠ db_M st c j := by
  decide +kernel

private theorem db_unp_code : ∀ (st : Fin 2) (c : Fin 8), ∀ i, i < 8 →
    db_mvAt (rldPc st c + db_off c + 8 + i) =
      some (db_unp (db_D st c (14 - 2 * i)) (db_D st c (15 - 2 * i)) (db_M st c (7 - i))) := by
  decide +kernel

private theorem db_D_ne : ∀ (st : Fin 2) (c : Fin 8), ∀ k, k < 16 →
    (∀ j, j < 8 → db_D st c k ≠ db_M st c j) ∧ db_D st c k ≠ db_rSc st ∧
    db_D st c k ≠ db_rPr st := by
  decide +kernel

private theorem db_D_inj : ∀ (st : Fin 2) (c : Fin 8), ∀ k, k < 16 → ∀ l, l < 16 → k ≠ l →
    db_D st c k ≠ db_D st c l := by
  decide +kernel

private abbrev db_RT (L : Launch) (g : Nat) : TState → TState → Prop :=
  Relation.ReflTransGen (Tau kernel Assumptions.all L g)

private theorem db_regs_eq {t : TState} {d : Nat} {v : Value} :
    (PTX.next (setReg t d v)).regs d = some v := by
  simp [PTX.next, setReg]

private theorem db_regs_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (PTX.next (setReg t d v)).regs r = t.regs r := setReg_regs_ne h

private theorem db_packs {L : Launch} {g : Nat} (st : Fin 2) (c : Fin 8) (xs : Nat → ℝ)
    (t0 : TState) (hpc : t0.pc = rldPc st c + 1) (hflt : t0.fault = none)
    (hxs : ∀ k, k < 16 → t0.regs (db_S st c k) = some (fv (xs k))) :
    ∀ n, n ≤ 8 → ∃ t1, db_RT L g t0 t1 ∧ t1.pc = rldPc st c + 1 + n ∧ t1.fault = none ∧
      (∀ i, i < n → t1.regs (db_P st c i) = some (fp (xs (14 - 2 * i)) (xs (15 - 2 * i)))) ∧
      (∀ r, (∀ i, i < n → r ≠ db_P st c i) → t1.regs r = t0.regs r) := by
  intro n hn
  induction n with
  | zero => exact ⟨t0, .refl, hpc, hflt, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨tk, hrt, hpck, hfk, hpk, hfr⟩ := ih (by omega)
    have hcode := db_mvAt_code (db_pk_code st c k (by omega))
    rw [← hpck] at hcode
    have hs0 : tk.regs (db_S st c (14 - 2 * k)) = some (fv (xs (14 - 2 * k))) := by
      rw [hfr _ (fun i hi => (db_P_ne_S st c i (by omega) _ (by omega)).symm)]
      exact hxs _ (by omega)
    have hs1 : tk.regs (db_S st c (15 - 2 * k)) = some (fv (xs (15 - 2 * k))) := by
      rw [hfr _ (fun i hi => (db_P_ne_S st c i (by omega) _ (by omega)).symm)]
      exact hxs _ (by omega)
    have hge : 7746 ≤ tk.pc := by have := (db_misc st c).1; omega
    have hstep := tau_pack64 (L := L) (g := g) hge hcode hfk hs0 hs1 rfl rfl
    refine ⟨_, hrt.tail hstep, by simp [PTX.next, setReg, hpck]; omega, hfk, fun i hi => ?_,
      fun r hr => ?_⟩
    · by_cases heq : i = k
      · subst heq; exact db_regs_eq
      · rw [db_regs_ne (db_P_inj st c i (by omega) k (by omega) heq)]
        exact hpk i (by omega)
    · rw [db_regs_ne (hr k (by omega))]
      exact hfr r (fun i hi => hr i (by omega))

private theorem db_muls {L : Launch} {g : Nat} (st : Fin 2) (c : Fin 8) (xs : Nat → ℝ) (s : Sc)
    (t0 : TState) (hpc : t0.pc = rldPc st c + db_off c) (hflt : t0.fault = none)
    (hpr : t0.regs (db_rPr st) = some s.pair)
    (hpk : ∀ i, i < 8 →
      t0.regs (db_P st c i) = some (fp (xs (14 - 2 * i)) (xs (15 - 2 * i)))) :
    ∀ n, n ≤ 8 → ∃ t1, db_RT L g t0 t1 ∧ t1.pc = rldPc st c + db_off c + n ∧
      t1.fault = none ∧
      (∀ i, i < n →
        t1.regs (db_M st c i) = some (fp (s.mul (xs (2 * i))) (s.mul (xs (2 * i + 1))))) ∧
      (∀ r, (∀ i, i < n → r ≠ db_M st c i) → t1.regs r = t0.regs r) := by
  intro n hn
  induction n with
  | zero => exact ⟨t0, .refl, hpc, hflt, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨tk, hrt, hpck, hfk, hml, hfr⟩ := ih (by omega)
    have hcode := db_flAt_code (db_mul_code st c k (by omega))
    rw [← hpck] at hcode
    have ha : tk.regs (db_P st c (7 - k)) = some (fp (xs (2 * k)) (xs (2 * k + 1))) := by
      rw [hfr _ (fun i hi => ((db_M_ne st c i (by omega)).1 _ (by omega)).symm)]
      have h1 : 14 - 2 * (7 - k) = 2 * k := by omega
      have h2 : 15 - 2 * (7 - k) = 2 * k + 1 := by omega
      rw [hpk _ (by omega), h1, h2]
    have hb : tk.regs (db_rPr st) = some s.pair := by
      rw [hfr _ (fun i hi => ((db_M_ne st c i (by omega)).2.2).symm)]
      exact hpr
    have hge : 7746 ≤ tk.pc := by have := (db_misc st c).1; omega
    have hstep := tau_mul_f32x2_sc (L := L) (g := g) hge hcode hfk ha hb
    refine ⟨_, hrt.tail hstep, by simp [PTX.next, setReg, hpck]; omega, hfk, fun i hi => ?_,
      fun r hr => ?_⟩
    · by_cases heq : i = k
      · subst heq; exact db_regs_eq
      · rw [db_regs_ne (db_M_inj st c i (by omega) k (by omega) heq)]
        exact hml i (by omega)
    · rw [db_regs_ne (hr k (by omega))]
      exact hfr r (fun i hi => hr i (by omega))

private theorem db_unps {L : Launch} {g : Nat} (st : Fin 2) (c : Fin 8) (xs : Nat → ℝ) (s : Sc)
    (t0 : TState) (hpc : t0.pc = rldPc st c + db_off c + 8) (hflt : t0.fault = none)
    (hml : ∀ i, i < 8 →
      t0.regs (db_M st c i) = some (fp (s.mul (xs (2 * i))) (s.mul (xs (2 * i + 1))))) :
    ∀ n, n ≤ 8 → ∃ t1, db_RT L g t0 t1 ∧ t1.pc = rldPc st c + db_off c + 8 + n ∧
      t1.fault = none ∧
      (∀ k, 16 - 2 * n ≤ k → k < 16 → t1.regs (db_D st c k) = some (fv (s.mul (xs k)))) ∧
      (∀ r, (∀ k, 16 - 2 * n ≤ k → k < 16 → r ≠ db_D st c k) → t1.regs r = t0.regs r) := by
  intro n hn
  induction n with
  | zero => exact ⟨t0, .refl, hpc, hflt, fun _ h h' => by omega, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨tk, hrt, hpck, hfk, hun, hfr⟩ := ih (by omega)
    have hcode := db_mvAt_code (db_unp_code st c k (by omega))
    rw [← hpck] at hcode
    have ha : tk.regs (db_M st c (7 - k)) =
        some (.pair (fv (s.mul (xs (14 - 2 * k)))) (fv (s.mul (xs (15 - 2 * k))))) := by
      rw [hfr _ (fun j _ _ => ((db_D_ne st c j (by omega)).1 _ (by omega)).symm)]
      have h1 : 2 * (7 - k) = 14 - 2 * k := by omega
      have h2 : 14 - 2 * k + 1 = 15 - 2 * k := by omega
      rw [hml _ (by omega), h1, h2]
    have hge : 7746 ≤ tk.pc := by have := (db_misc st c).1; omega
    have hstep := tau_unpack64 (L := L) (g := g) hge hcode hfk ha rfl rfl
    have hd01 := db_D_inj st c (14 - 2 * k) (by omega) (15 - 2 * k) (by omega) (by omega)
    refine ⟨_, hrt.tail hstep, by simp [PTX.next, setReg, hpck]; omega, hfk, fun j hj1 hj2 => ?_,
      fun r hr => ?_⟩
    · simp only [PTX.next, setReg]
      by_cases e1 : j = 15 - 2 * k
      · subst e1; simp
      · have n1 := db_D_inj st c j hj2 (15 - 2 * k) (by omega) e1
        by_cases e0 : j = 14 - 2 * k
        · subst e0; simp [n1]
        · have n0 := db_D_inj st c j hj2 (14 - 2 * k) (by omega) e0
          simp only [Function.update_of_ne n1, Function.update_of_ne n0]
          exact hun j (by omega) hj2
    · have n1 := hr (15 - 2 * k) (by omega) (by omega)
      have n0 := hr (14 - 2 * k) (by omega) (by omega)
      simp only [PTX.next, setReg, Function.update_of_ne n1, Function.update_of_ne n0]
      exact hfr r (fun j hj1 hj2 => hr j (by omega) hj2)

private theorem db_rld_code (st : Fin 2) (c : Fin 8) :
    ∃ ds ta, kernel.code[rldPc st c]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ ∧
      Assumptions.all.any (·.tcLdWait (rldPc st c)) = true := by
  have hck : (match sAt (rldPc st c) with
      | some ⟨none, .tcLd _ _ .s32x32b none⟩ => Assumptions.all.any (·.tcLdWait (rldPc st c))
      | _ => false) = true := by
    revert st c; decide +kernel
  cases h : sAt (rldPc st c) with
  | none => simp [h] at hck
  | some ins =>
    cases ins with
    | mk gd op =>
      cases gd with
      | some _ => simp [h] at hck
      | none =>
        cases op with
        | tcLd ds ta sh red =>
          cases sh <;> cases red <;> simp only [h, Bool.false_eq_true] at hck
          exact ⟨ds, ta, sAt_kernel h, hck⟩
        | _ => simp [h] at hck

/-- The `rldw` local run: from the post-wait state to the `rst` store, with the scale, its pair,
and the 16 scaled products in the store's source registers. -/
private theorem db_rldw_run {L : Launch} {g : Nat} (st : Fin 2) (c : Fin 8) (xs : Nat → ℝ)
    (s : Sc) (u : TState) (hpc : u.pc = rldPc st c + 1) (hflt : u.fault = none)
    (hsc : u.regs (db_rSc st) = some s.val)
    (hpr : c.val ≠ 0 → u.regs (db_rPr st) = some s.pair)
    (hxs : ∀ k, k < 16 → u.regs (db_S st c k) = some (fv (xs k))) :
    ∃ t4, db_RT L g u t4 ∧ t4.pc = rstPc st c ∧ t4.fault = none ∧
      t4.regs (db_rSc st) = some s.val ∧ t4.regs (db_rPr st) = some s.pair ∧
      ∀ k, k < 16 → t4.regs (db_D st c k) = some (fv (s.mul (xs k))) := by
  obtain ⟨t1, hrt1, hpc1, hf1, hpk1, hfr1⟩ := db_packs (L := L) (g := g) st c xs u hpc hflt hxs 8
    le_rfl
  have hsc1 : t1.regs (db_rSc st) = some s.val := by
    rw [hfr1 _ (fun i hi => ((db_P_ne st c i hi).1).symm)]; exact hsc
  obtain ⟨t2, hrt2, hpc2, hf2, hpr2, hpk2, hsc2⟩ : ∃ t2, db_RT L g t1 t2 ∧
      t2.pc = rldPc st c + db_off c ∧ t2.fault = none ∧
      t2.regs (db_rPr st) = some s.pair ∧
      (∀ i, i < 8 → t2.regs (db_P st c i) = some (fp (xs (14 - 2 * i)) (xs (15 - 2 * i)))) ∧
      t2.regs (db_rSc st) = some s.val := by
    by_cases hc0 : c.val = 0
    · have hc0' : c = 0 := Fin.ext hc0
      subst hc0'
      have hcode := db_mvAt_code (db_sc_code st).1
      rw [show rldPc st 0 + 9 = t1.pc by rw [hpc1]] at hcode
      have hge : 7746 ≤ t1.pc := by have := (db_misc st 0).1; omega
      have hstep := tau_pack64 (L := L) (g := g) hge hcode hf1 hsc1 hsc1 (sc_val_bytes s)
        (sc_val_bytes s)
      refine ⟨_, .single hstep, by
        have : db_off 0 = 10 := rfl
        simp only [PTX.next, setReg, hpc1]; omega, hf1, ?_, fun i hi => ?_, ?_⟩
      · rw [db_regs_eq, packPair_sc]
      · rw [db_regs_ne ((db_P_ne st 0 i hi).2)]; exact hpk1 i hi
      · rw [db_regs_ne (db_sc_code st).2.symm]; exact hsc1
    · refine ⟨t1, .refl, by
        have : db_off c = 9 := by simp [db_off, hc0]
        rw [hpc1]; omega, hf1, ?_, hpk1, hsc1⟩
      rw [hfr1 _ (fun i hi => ((db_P_ne st c i hi).2).symm)]; exact hpr hc0
  obtain ⟨t3, hrt3, hpc3, hf3, hml3, hfr3⟩ :=
    db_muls (L := L) (g := g) st c xs s t2 hpc2 hf2 hpr2 hpk2 8 le_rfl
  obtain ⟨t4, hrt4, hpc4, hf4, hun4, hfr4⟩ :=
    db_unps (L := L) (g := g) st c xs s t3 (by rw [hpc3]) hf3 hml3 8 le_rfl
  refine ⟨t4, hrt1.trans (hrt2.trans (hrt3.trans hrt4)), ?_, hf4, ?_, ?_,
    fun k hk => hun4 k (by omega) hk⟩
  · rw [hpc4, (db_misc st c).2.1]
  · rw [hfr4 _ (fun j _ hj => ((db_D_ne st c j hj).2.1).symm),
      hfr3 _ (fun i hi => ((db_M_ne st c i hi).2.1).symm)]
    exact hsc2
  · rw [hfr4 _ (fun j _ hj => ((db_D_ne st c j hj).2.2).symm),
      hfr3 _ (fun i hi => ((db_M_ne st c i hi).2.2).symm)]
    exact hpr2

private theorem db_rldw_core {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (c : Fin 8)
    (v : V) (k : Fin 4) {t e u} {d' : D} {ins : Instr}
    (hat : (Data.code p L g).AtD ⟨.rldw st c, v, k⟩ t)
    (hc : kernel.code[(Data.code p L g).pc ⟨.rldw st c, v, k⟩]? = some ins)
    (hf : Fires ((Data.code p L g).pc ⟨.rldw st c, v, k⟩)
      (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hn : (Data.code p L g).next ⟨.rldw st c, v, k⟩ e = some (some d')) :
    d' = D.mk' (.rst st c) v ∧ ∃ t4, db_RT L g u t4 ∧ Stops kernel Assumptions.all L g t4 ∧
      t4.regs (rScaleRegAt st) = some (sOf v st).val ∧
      t4.regs (rPairRegAt st) = some (sOf v st).pair ∧
      ∀ k, k < 16 →
        t4.regs (tcSrcRegAt (rstPc st c) k) = some (fv ((sOf v st).mul (v.xs k))) := by
  have hk : k = 1 := by
    by_contra h
    simp [Data.code, succ, h] at hn
  subst hk
  have hd' : d' = D.mk' (.rst st c) v := by
    simp [Data.code, succ] at hn; exact hn.symm
  refine ⟨hd', ?_⟩
  obtain ⟨ds, ta, hcode, hw⟩ := db_rld_code st c
  have hpc : t.pc = rldPc st c := hat.1.1
  have hsub : t.sub = 1 := hat.1.2.1
  have hflt : t.fault = none := hat.1.2.2.2.1
  have hpcd : (Data.code p L g).pc ⟨.rldw st c, v, 1⟩ = rldPc st c := rfl
  rw [hpcd, hcode] at hc
  obtain rfl := Option.some.inj hc
  rw [tc_ld_wait_tmpl (hpc ▸ hw) (by omega)] at hf
  obtain rfl := Option.some.inj hf.2
  obtain ⟨hsc, hpr, hxs⟩ := hat.2
  have hm := db_misc st c
  have eSc : rScaleRegAt st = db_rSc st := db_dst_eq hm.2.2.2.2.2.1
  have ePr : rPairRegAt st = db_rPr st := db_dst_eq hm.2.2.2.2.2.2
  obtain ⟨t4, hrt, hpc4, hf4, h1, h2, h3⟩ := db_rldw_run (L := L) (g := g) st c v.xs
    (sOf v st) { PTX.next t with sub := 0 } (by simp [PTX.next, hpc]) hflt
    (by rw [← eSc]; exact hsc) (fun h => by rw [← ePr]; exact hpr (Nat.pos_of_ne_zero h))
    (fun k hk => by have h := hxs ⟨k, hk⟩; rwa [db_tcD_eq k hm.2.2.2.1] at h)
  obtain ⟨-, ins4, hc4, hgd, hnl⟩ := stopAtPc_spec hm.2.2.1
  refine ⟨t4, hrt, stops_of_site (by rw [hpc4]; exact hc4) hf4 hgd hnl, by rw [eSc]; exact h1,
    by rw [ePr]; exact h2, fun k hk => by rw [db_tcS_eq k hm.2.2.2.2.1]; exact h3 k hk⟩

private theorem dataStep_rldw {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (c : Fin 8)
    (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.rldw st c, v, k⟩ := by
  intro t e u d' ins hat _ hc hf hn
  obtain ⟨rfl, t4, hrt, hs, h1, h2, h3⟩ := db_rldw_core st c v k hat hc hf hn
  exact .inl (SiteMachine.Over.DataStep.of_run hrt hs
    ⟨h1, h2, fun i => ⟨h3 (2 * i.val) (by omega), h3 (2 * i.val + 1) (by omega)⟩⟩)

/-! ### Sites (DC) -/

private theorem dc_rtg_after {L : Launch} {g : Nat} {a b c : TState}
    (hab : Tau kernel Assumptions.all L g a b)
    (hac : Relation.ReflTransGen (Tau kernel Assumptions.all L g) a c)
    (hs : Stops kernel Assumptions.all L g c) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) b c := by
  rcases Relation.ReflTransGen.cases_head hac with rfl | ⟨b', hab', hrest⟩
  · exact absurd hab (not_tau_of_stops hs)
  · rw [tau_det hab hab']; exact hrest

private theorem dc_fires_ofExec_cont {pc : Nat} {r : Exec Tmpl} {e : Event} {u : TState}
    (hf : Fires pc (ofExec r) e (some u)) : ∃ m, r = .ok m ∧ Fires pc m e (some u) := by
  cases r with
  | error f => simp [ofExec, Fires] at hf
  | ok m => exact ⟨m, rfl, hf⟩

private theorem dc_all_clusterScopeMbar (pc : Nat) :
    Assumptions.all.any (·.clusterScopeMbar pc) = false := by
  simp [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, Assumptions.idealArith,
    Assumptions.approx, Assumptions.lg2, Assumptions.bf16Convert, Assumptions.swExp2,
    Assumptions.pollAgree, Assumptions.commitOrder, Assumptions.tcLdDataflow,
    Assumptions.delayedTmem, Assumptions.inputReadOnly, Assumption.segmentExact,
    Assumption.pollAgreeAt, Assumption.commitOrderAt, Assumption.tcLdDataflowAt]

private theorem dc_fires_load32_cont {L : Launch} {g pc b bw d : Nat} {sp : Space}
    {t u : TState} {a : MemAccess} {e : Event}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hd : a.regs = [d])
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    ∃ acc bs, e = ⟨pc, .rd acc bs⟩ ∧ u = afterLoad t [d] bs := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc, hd] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
  cases heff : effAddr L g t sp b a.addr.off with
  | error f => simp only [heff, Fires] at hf; cases hf.2
  | ok loc =>
    simp only [heff] at hf
    cases ha : elemAcc loc (a.elem.width / 8) ([d] : List Nat).length t.sub with
    | error f => simp only [ha, Fires] at hf; cases hf.2
    | ok acc =>
      simp only [ha, Fires] at hf
      obtain ⟨bs, -, he, ho⟩ := hf
      exact ⟨acc, bs, he, Option.some.inj ho⟩

private theorem dc_fires_mbarArrive_cont {L : Launch} {g pc r : Nat} {off : Int}
    {tx cnt : Opnd} {rel : Bool} {sc : MbarScope} {stDst : Option Nat}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive r off tx cnt false rel sc stDst)) e (some u)) :
    u = PTX.next (mbarStateDest t stDst) := by
  simp only [eventTmpl, tmaTmpl, Bool.false_eq_true, ↓reduceIte, widenMbarScope,
    dc_all_clusterScopeMbar] at hf
  obtain ⟨m, hm, hfm⟩ := dc_fires_ofExec_cont hf
  simp only [bind, Except.bind, pure, Except.pure] at hm
  cases hloc : mbarLoc L g t r off with
  | error f => simp [hloc] at hm
  | ok l =>
    simp only [hloc] at hm
    cases htx : readBits L g t 32 tx with
    | error f => simp [htx] at hm
    | ok txv =>
      simp only [htx] at hm
      cases hc : readBits L g t 32 cnt with
      | error f => simp [hc] at hm
      | ok cv =>
        simp only [hc, Except.ok.injEq] at hm; subst hm
        exact Option.some.inj hfm.2

private theorem dc_fires_barSyncN_cont {L : Launch} {g pc : Nat} {id cnt : Opnd} {al : Bool}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.barSyncN id cnt al)) e (some u)) :
    u = PTX.next t := by
  simp only [eventTmpl, barTmpl] at hf
  cases hi : readBits L g t 32 id with
  | error f => simp only [hi, Fires] at hf; cases hf.2
  | ok iv =>
    simp only [hi] at hf
    by_cases h16 : 16 ≤ iv.toNat
    · simp only [h16, ↓reduceIte, Fires] at hf; cases hf.2
    · simp only [h16, ↓reduceIte] at hf
      cases hc : readBits L g t 32 cnt with
      | error f => simp only [hc, Fires] at hf; cases hf.2
      | ok cv =>
        simp only [hc] at hf
        by_cases hok : cv.toNat % 32 = 0 ∧ (BarMode.sync = BarMode.arrive → cv.toNat ≠ 0)
        · simp only [hok, Fires] at hf; exact Option.some.inj hf.2
        · simp only [hok, ↓reduceIte, Fires] at hf; cases hf.2

private theorem dc_mbarStateDest_regs_ne {t : TState} (stDst : Option Nat) {r : Nat}
    (h : ∀ d, stDst = some d → r ≠ d) :
    (mbarStateDest t stDst).regs r = t.regs r := by
  cases stDst with
  | none => rfl
  | some d => exact Function.update_of_ne (h d rfl) none t.regs

/-- The `farr` reciprocal chain `setp.ne; selp; rcp` from `pc`. -/
private theorem dc_rcp_chain {L : Launch} {g pc dp ds dr sum : Nat} {x : ℝ} {t : TState}
    (hpc : t.pc = pc) (hge : 7746 ≤ pc) (hflt : t.fault = none)
    (h1 : kernel.code[pc]? = some ⟨none, .float (setpNeInstr dp sum)⟩)
    (h2 : kernel.code[pc + 1]? = some ⟨none, .int ⟨.selp, .float .f32, false, [some ds],
      [.reg sum, .f32imm 1065353216, .reg dp]⟩⟩)
    (h3 : kernel.code[pc + 2]? = some ⟨none, .float (rcpInstr true dr ds)⟩)
    (hsum : t.regs sum = some (fv x)) (hdp : sum ≠ dp) (hds : dp ≠ ds) (hdr : dp ≠ dr) :
    ∃ t3 : TState, t3.pc = pc + 3 ∧ t3.fault = none ∧
      t3.regs dr = some (fv (fRecip x)) ∧
      t3.regs dp = some (.pred (Assumption.erealCompare .ne (x : EReal) (0 : ℝ))) ∧
      (∀ r, r ≠ dp → r ≠ ds → r ≠ dr → t3.regs r = t.regs r) ∧
      ∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' →
        Stops kernel Assumptions.all L g t' →
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) t3 t' := by
  set b0 := Assumption.erealCompare .ne (x : EReal) (0 : ℝ) with hb0
  have s1 := tau_setp_f32_ne_zero (L := L) (g := g) (hpc ▸ hge) (hpc ▸ h1) hflt hsum
  set t1 := PTX.next (setReg t dp (.pred b0)) with ht1
  have hp1 : t1.pc = pc + 1 := by simp [t1, PTX.next, setReg, hpc]
  have s2 := tau_selp_f32 (L := L) (g := g) (d := ds) (p := dp) (a := .reg sum)
    (b := .f32imm 1065353216) (va := fv x) (vb := .bits 32 (BitVec.ofNat 64 1065353216))
    (bv := b0) (t := t1) (by omega) (hp1 ▸ h2) (by simpa [t1, PTX.next, setReg] using hflt)
    (by simp [t1, PTX.next, setReg])
    (by simp [t1, PTX.next, setReg, Function.update_of_ne hdp, readValue, readReg, hsum,
      pure, Except.pure])
    rfl rfl rfl rfl
  set va : Value := if b0 then fv x else .bits 32 (BitVec.ofNat 64 1065353216) with hva
  set t2 := PTX.next (setReg t1 ds va) with ht2
  have hp2 : t2.pc = pc + 2 := by simp [t2, PTX.next, setReg, hp1]
  have hx : valFloat .f32 va = .ok (recipV x) := by
    by_cases h0 : x = 0
    · have hb : b0 = false := by simp [b0, Assumption.erealCompare, h0]
      have hv : valFloat .f32 (b32 1065353216) = .ok ((1 : ℚ) : ℝ) :=
        valFloat_b32 (by decide +kernel) (by decide)
      simp only [va, hb, Bool.false_eq_true, ↓reduceIte]
      simpa [b32, recipV, h0] using hv
    · have hb : b0 = true := by simp [b0, Assumption.erealCompare, h0]
      simp only [va, hb, ↓reduceIte, recipV_of_ne h0]
      rfl
  have s3 := tau_rcp_of (L := L) (g := g) (d := dr) (a := ds) (x := x) (va := va) (t := t2)
    (by omega) (hp2 ▸ h3) (by simpa [t2, t1, PTX.next, setReg] using hflt)
    (by simp [t2, PTX.next, setReg]) hx
  refine ⟨PTX.next (setReg t2 dr (fv (fRecip x))), by simp [PTX.next, setReg, hp2],
    by simpa [t2, t1, PTX.next, setReg] using hflt, by simp [PTX.next, setReg], ?_, ?_, ?_⟩
  · simp [t2, t1, PTX.next, setReg, Function.update_of_ne hds, Function.update_of_ne hdr]
  · intro r hr1 hr2 hr3
    simp [t2, t1, PTX.next, setReg, Function.update_of_ne hr1, Function.update_of_ne hr2,
      Function.update_of_ne hr3]
  · intro t' h hs
    exact dc_rtg_after s3 (dc_rtg_after s2 (dc_rtg_after s1 h hs) hs) hs

private theorem dc_real32 {v : Value} {f : ℝ → D} {d' : D}
    (h : real32 v f = some (some d')) : ∃ x, v = fv x ∧ d' = f x := by
  unfold real32 at h
  split at h
  · exact ⟨_, rfl, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h

private theorem dc_max32 {v : Value} {f : Mx → D} {d' : D}
    (h : max32 v f = some (some d')) : ∃ x : Mx, v = mxVal x ∧ d' = f x := by
  unfold max32 at h
  split at h
  · rename_i hx
    exact ⟨_, hx.choose_spec, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h

private theorem dataStep_fbar {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (v : V)
    (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fbar st, v, k⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  fin_cases st
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_19)
    have hu := dc_fires_barSyncN_cont hf; subst hu
    simp only [Data.code, succ, Option.some.injEq] at hn; subst hn
    exact .inl fun _ _ _ => trivial
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_bar_20)
    have hu := dc_fires_barSyncN_cont hf; subst hu
    simp only [Data.code, succ, Option.some.injEq] at hn; subst hn
    refine .inl fun t' hrt _ => ?_
    have hpc : (PTX.next t).pc = 8762 := by simp [PTX.next, hat.1.1, Control.erase, Site.pc]
    obtain rfl := rtg_eq_of_stop_pc (by rw [hpc]; decide +kernel) hrt
    exact hat.2

private theorem dataStep_fsum {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (v : V)
    (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fsum st, v, k⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hsub : t.sub = 0 := hat.1.2.1
  have hacc : t.acc = [] := hat.1.2.2.1
  fin_cases st
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_94)
    obtain ⟨acc, bs, rfl, rfl⟩ := dc_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f => simp [Data.code, succ, hrb] at hn
    | ok val =>
      simp only [Data.code, succ, hrb] at hn
      obtain ⟨x, rfl, rfl⟩ := dc_real32 hn
      rw [afterLoad_ok hsub hacc hrb]
      refine .inl fun t' hrt _ => ?_
      have hpc : (PTX.next (setReg t 6512 (fv x))).pc = 8467 := by
        simp [PTX.next, setReg, hat.1.1, Control.erase, Site.pc]
      obtain rfl := rtg_eq_of_stop_pc (by rw [hpc]; decide +kernel) hrt
      show (PTX.next (setReg t 6512 (fv x))).regs (fSumRegAt 0) = _
      simp [fSumReg_eq.1, PTX.next, setReg, setRs]
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_96)
    obtain ⟨acc, bs, rfl, rfl⟩ := dc_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f => simp [Data.code, succ, hrb] at hn
    | ok val =>
      simp only [Data.code, succ, hrb] at hn
      obtain ⟨x, rfl, rfl⟩ := dc_real32 hn
      rw [afterLoad_ok hsub hacc hrb]
      refine .inl fun t' hrt _ => ?_
      have hpc : (PTX.next (setReg t 1653 (fv x))).pc = 8763 := by
        simp [PTX.next, setReg, hat.1.1, Control.erase, Site.pc]
      obtain rfl := rtg_eq_of_stop_pc (by rw [hpc]; decide +kernel) hrt
      obtain ⟨h1, h2, h3⟩ := hat.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [fSumReg_eq.1] at h1 ⊢
        rw [PTX.next, setReg_regs_ne (by decide)]; exact h1
      · rw [fMaxReg_eq.1] at h2 ⊢
        rw [PTX.next, setReg_regs_ne (by decide)]; exact h2
      · rw [fNePred_eq.1] at h3 ⊢
        rw [PTX.next, setReg_regs_ne (by decide)]; exact h3
      · simp [fSumReg_eq.2, PTX.next, setReg, setRs]

private theorem dataStep_fmax {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (v : V)
    (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fmax st, v, k⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hsub : t.sub = 0 := hat.1.2.1
  have hacc : t.acc = [] := hat.1.2.2.1
  fin_cases st
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_95)
    obtain ⟨acc, bs, rfl, rfl⟩ := dc_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f => simp [Data.code, succ, hrb] at hn
    | ok val =>
      simp only [Data.code, succ, hrb] at hn
      obtain ⟨x, rfl, rfl⟩ := dc_max32 hn
      rw [afterLoad_ok hsub hacc hrb]
      refine .inl fun t' hrt _ => ?_
      have hpc : (PTX.next (setReg t 6513 (mxVal x))).pc = 8468 := by
        simp [PTX.next, setReg, hat.1.1, Control.erase, Site.pc]
      obtain rfl := rtg_eq_of_stop_pc (by rw [hpc]; decide +kernel) hrt
      have h1 := hat.2
      refine ⟨?_, ?_⟩
      · change t.regs (fSumRegAt 0) = _ at h1
        rw [fSumReg_eq.1] at h1 ⊢
        rw [PTX.next, setReg_regs_ne (by decide)]; exact h1
      · simp [fMaxReg_eq.1, PTX.next, setReg, setRm]
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_97)
    obtain ⟨acc, bs, rfl, rfl⟩ := dc_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
    cases hrb : rebuild 3 bs with
    | error f => simp [Data.code, succ, hrb] at hn
    | ok val =>
      simp only [Data.code, succ, hrb] at hn
      obtain ⟨x, rfl, rfl⟩ := dc_max32 hn
      rw [afterLoad_ok hsub hacc hrb]
      refine .inl fun t' hrt _ => ?_
      have hpc : (PTX.next (setReg t 1654 (mxVal x))).pc = 8764 := by
        simp [PTX.next, setReg, hat.1.1, Control.erase, Site.pc]
      obtain rfl := rtg_eq_of_stop_pc (by rw [hpc]; decide +kernel) hrt
      obtain ⟨h1, h2, h3, h4⟩ := hat.2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [fSumReg_eq.1] at h1 ⊢
        rw [PTX.next, setReg_regs_ne (by decide)]; exact h1
      · rw [fMaxReg_eq.1] at h2 ⊢
        rw [PTX.next, setReg_regs_ne (by decide)]; exact h2
      · rw [fNePred_eq.1] at h3 ⊢
        rw [PTX.next, setReg_regs_ne (by decide)]; exact h3
      · rw [fSumReg_eq.2] at h4 ⊢
        rw [PTX.next, setReg_regs_ne (by decide)]; exact h4
      · simp [fMaxReg_eq.2, PTX.next, setReg, setRm]

private theorem dataStep_farr {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (v : V)
    (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.farr st, v, k⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  have hflt : t.fault = none := hat.1.2.2.2.1
  fin_cases st
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_26)
    have hu := dc_fires_mbarArrive_cont hf; subst hu
    simp only [Data.code, succ, Option.some.injEq] at hn; subst hn
    obtain ⟨h1, h2⟩ := hat.2
    change t.regs (fSumRegAt 0) = _ at h1
    change t.regs (fMaxRegAt 0) = _ at h2
    rw [fSumReg_eq.1] at h1; rw [fMaxReg_eq.1] at h2
    have hfr : ∀ r, r ≠ 9258 → (PTX.next (mbarStateDest t (some 9258))).regs r = t.regs r :=
      fun r hr => dc_mbarStateDest_regs_ne (some 9258) (fun d hd => by cases hd; exact hr)
    obtain ⟨t3, hpc3, -, hr3, hp3, hfr3, hrun⟩ := dc_rcp_chain (L := L) (g := g) (pc := 8469)
      (dp := 739) (ds := 6514) (dr := 6515) (sum := 6512) (x := v.rs0)
      (by simp [PTX.next, mbarStateDest, hat.1.1, Control.erase, Site.pc]) (by decide)
      (by simpa [PTX.next, mbarStateDest] using hflt) (sAt_kernel rfl) (sAt_kernel rfl)
      (sAt_kernel rfl) ((hfr 6512 (by decide)).trans h1) (by decide) (by decide) (by decide)
    refine .inl fun t' hrt hs => ?_
    have hk := rtg_preserves_closed (pcs := [8472]) (keep := [6512, 6513, 739, 6515])
      (by decide +kernel) (.inl (by rw [hpc3]; decide)) (hrun t' hrt hs)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fSumReg_eq.1, hk 6512 (by decide), hfr3 6512 (by decide) (by decide) (by decide),
        hfr 6512 (by decide)]; exact h1
    · rw [fMaxReg_eq.1, hk 6513 (by decide), hfr3 6513 (by decide) (by decide) (by decide),
        hfr 6513 (by decide)]; exact h2
    · rw [fNePred_eq.1, hk 739 (by decide)]; exact hp3
    · rw [fRecipReg_eq.1, hk 6515 (by decide)]; exact hr3
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_29)
    have hu := dc_fires_mbarArrive_cont hf; subst hu
    simp only [Data.code, succ, Option.some.injEq] at hn; subst hn
    obtain ⟨h1, h2, h3, h4, h5⟩ := hat.2
    rw [fSumReg_eq.1] at h1; rw [fMaxReg_eq.1] at h2; rw [fNePred_eq.1] at h3
    rw [fSumReg_eq.2] at h4; rw [fMaxReg_eq.2] at h5
    have hfr : ∀ r, r ≠ 9390 → (PTX.next (mbarStateDest t (some 9390))).regs r = t.regs r :=
      fun r hr => dc_mbarStateDest_regs_ne (some 9390) (fun d hd => by cases hd; exact hr)
    obtain ⟨t3, hpc3, -, hr3, -, hfr3, hrun⟩ := dc_rcp_chain (L := L) (g := g) (pc := 8765)
      (dp := 740) (ds := 6794) (dr := 6795) (sum := 1653) (x := v.rs1)
      (by simp [PTX.next, mbarStateDest, hat.1.1, Control.erase, Site.pc]) (by decide)
      (by simpa [PTX.next, mbarStateDest] using hflt) (sAt_kernel rfl) (sAt_kernel rfl)
      (sAt_kernel rfl) ((hfr 1653 (by decide)).trans h4) (by decide) (by decide) (by decide)
    refine .inl fun t' hrt hs => ?_
    have hk := rtg_preserves_closed (pcs := [8768])
      (keep := [6512, 6513, 739, 1653, 1654, 6795])
      (by decide +kernel) (.inl (by rw [hpc3]; decide)) (hrun t' hrt hs)
    have hk' : ∀ r ∈ ([6512, 6513, 739, 1653, 1654] : List Nat),
        t'.regs r = t.regs r := by
      intro r hr
      have hm : r ∈ ([6512, 6513, 739, 1653, 1654, 6795] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
      rw [hk r hm, hfr3 r (by fin_cases hr <;> decide) (by fin_cases hr <;> decide)
        (by fin_cases hr <;> decide), hfr r (by fin_cases hr <;> decide)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [fSumReg_eq.1, hk' 6512 (by decide)]; exact h1
    · rw [fMaxReg_eq.1, hk' 6513 (by decide)]; exact h2
    · rw [fNePred_eq.1, hk' 739 (by decide)]; exact h3
    · rw [fSumReg_eq.2, hk' 1653 (by decide)]; exact h4
    · rw [fMaxReg_eq.2, hk' 1654 (by decide)]; exact h5
    · rw [fRecipReg_eq.2, hk 6795 (by decide)]; exact hr3

/-! ### Sites (DD) -/

private theorem dd_fires_ofExec_cont {pc : Nat} {r : Exec Tmpl} {e : Event} {u : TState}
    (hf : Fires pc (ofExec r) e (some u)) : ∃ m, r = .ok m ∧ Fires pc m e (some u) := by
  cases r with
  | error f => simp [ofExec, Fires] at hf
  | ok m => exact ⟨m, rfl, hf⟩

private theorem dd_all_clusterScopeMbar (pc : Nat) :
    Assumptions.all.any (·.clusterScopeMbar pc) = false := by
  simp [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, Assumptions.idealArith,
    Assumptions.approx, Assumptions.lg2, Assumptions.bf16Convert, Assumptions.swExp2,
    Assumptions.pollAgree, Assumptions.commitOrder, Assumptions.tcLdDataflow,
    Assumptions.delayedTmem, Assumptions.inputReadOnly, Assumption.segmentExact,
    Assumption.pollAgreeAt, Assumption.commitOrderAt, Assumption.tcLdDataflowAt]

private theorem dd_fires_mbarWait_cont {L : Launch} {g pc dst r : Nat} {off : Int} {par : Opnd}
    {acq : Bool} {sc : MbarScope} {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarWait dst r off par acq sc)) e (some u)) :
    ∃ l pv ok, e = ⟨pc, .wait l (pv % 2) ok acq sc⟩ ∧
      u = PTX.next (setReg t dst (.pred ok)) := by
  simp only [eventTmpl, tmaTmpl, widenMbarScope, dd_all_clusterScopeMbar] at hf
  obtain ⟨m, hm, hfm⟩ := dd_fires_ofExec_cont hf
  simp only [bind, Except.bind, pure, Except.pure] at hm
  cases hloc : mbarLoc L g t r off with
  | error f => simp [hloc] at hm
  | ok l =>
    simp only [hloc] at hm
    cases hp : readBits L g t 32 par with
    | error f => simp [hp] at hm
    | ok pv =>
      simp only [hp, Except.ok.injEq] at hm; subst hm
      obtain ⟨ok, he, ho⟩ := hfm
      exact ⟨l, pv.toNat, ok, he, Option.some.inj ho⟩

private theorem dd_exec_bra {L : Launch} {g : Nat} {t : TState} {tgt : Nat} {uni : Bool}
    (hpc : 7746 ≤ t.pc) :
    execLocalA Assumptions.all L g t (.bra tgt uni) = .ok { t with pc := tgt } := by
  rw [Assumptions.execLocalA_all_eq_numeric,
    Assumptions.execLocalA_eq_nil (not_swExp2_of_ge hpc) rfl]
  simp [execLocalA_nil, execLocal, Op.rule, execBranch, pure, Except.pure]

private theorem dd_tau_bra_true {L : Launch} {g : Nat} {t : TState} {r tgt : Nat} {uni : Bool}
    (hc : kernel.code[t.pc]? = some ⟨some (r, false), .bra tgt uni⟩) (hflt : t.fault = none)
    (hr : t.regs r = some (.pred true)) (hpc : 7746 ≤ t.pc) :
    Tau kernel Assumptions.all L g t { t with pc := tgt } := by
  unfold Tau out
  simp [hflt, hc, guardHolds, readReg, hr, dd_exec_bra hpc, Op.isLocal, pure, Except.pure,
    bind, Except.bind]

private theorem dd_tau_bra_false {L : Launch} {g : Nat} {t : TState} {r tgt : Nat} {uni : Bool}
    (hc : kernel.code[t.pc]? = some ⟨some (r, false), .bra tgt uni⟩) (hflt : t.fault = none)
    (hr : t.regs r = some (.pred false)) :
    Tau kernel Assumptions.all L g t (skip t) := by
  unfold Tau out
  simp [hflt, hc, guardHolds, readReg, hr, pure, Except.pure, bind, Except.bind]

private theorem dd_tau_bra {L : Launch} {g : Nat} {t : TState} {tgt : Nat} {uni : Bool}
    (hc : kernel.code[t.pc]? = some ⟨none, .bra tgt uni⟩) (hflt : t.fault = none)
    (hpc : 7746 ≤ t.pc) :
    Tau kernel Assumptions.all L g t { t with pc := tgt } := by
  unfold Tau out
  simp [hflt, hc, guardHolds, dd_exec_bra hpc, Op.isLocal, pure, Except.pure]

/-- The poll loop after a wait at `w`: `@P bra w+3; bra w`. -/
private theorem dd_poll {L : Launch} {g : Nat} {u : TState} {w P : Nat} (ok : Bool)
    (hc1 : kernel.code[w + 1]? = some ⟨some (P, false), .bra (w + 3) true⟩)
    (hc2 : kernel.code[w + 2]? = some ⟨none, .bra w true⟩)
    (hpc : u.pc = w + 1) (hflt : u.fault = none) (hP : u.regs P = some (.pred ok))
    (hw : 7746 ≤ w) :
    ∃ u', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u u' ∧ u'.regs = u.regs ∧
      u'.fault = none ∧ u'.pc = (if ok then w + 3 else w) := by
  cases ok
  · have h1 := dd_tau_bra_false (L := L) (g := g) (hpc ▸ hc1) hflt hP
    have h2 := dd_tau_bra (L := L) (g := g) (t := skip u)
      (by simp only [skip, hpc]; exact hc2) hflt (by simp only [skip, hpc]; omega)
    exact ⟨_, .head h1 (.single h2), rfl, hflt, rfl⟩
  · have h1 := dd_tau_bra_true (L := L) (g := g) (hpc ▸ hc1) hflt hP (by omega)
    exact ⟨_, .single h1, rfl, hflt, rfl⟩

private def dd_fwKeep (st : Fin 2) : List Nat :=
  if st.val = 0 then [6512, 6513, 739, 6515] else [6512, 6513, 739, 1653, 1654, 6795]

private theorem dd_fw_frame {p : Params} {L : Launch} {g : Nat} {st w w' : Fin 2} {v : V}
    {k k' : Fin 4} {t t2 : TState} (hd : DataAt p L g ⟨.fw st w, v, k⟩ t)
    (hk : ∀ r ∈ dd_fwKeep st, t2.regs r = t.regs r) :
    DataAt p L g ⟨.fw st w', v, k'⟩ t2 := by
  fin_cases st
  · obtain ⟨h1, h2, h3, h4⟩ := hd
    simp only [fSumReg_eq, fMaxReg_eq, fNePred_eq, fRecipReg_eq] at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [fSumReg_eq, fMaxReg_eq, fNePred_eq, fRecipReg_eq] <;>
      rw [hk _ (by decide)] <;> assumption
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
    simp only [fSumReg_eq, fMaxReg_eq, fNePred_eq, fRecipReg_eq] at h1 h2 h3 h4 h5 h6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [fSumReg_eq, fMaxReg_eq, fNePred_eq, fRecipReg_eq] <;>
      rw [hk _ (by decide)] <;> assumption

private theorem dd_fld_of_fw {p : Params} {L : Launch} {g : Nat} {st w : Fin 2} {j : Fin 16}
    {v : V} {k k' : Fin 4} {t t2 : TState} (hd : DataAt p L g ⟨.fw st w, v, k⟩ t)
    (hk : ∀ r ∈ dd_fwKeep st, t2.regs r = t.regs r)
    (hp : ∀ x, t.regs (fRecipRegAt st) = some x → t2.regs (fRecipPairAt st) = some (packPair x x)) :
    DataAt p L g ⟨.fld st j, v, k'⟩ t2 := by
  fin_cases st
  · obtain ⟨h1, h2, h3, h4⟩ := hd
    refine ⟨?_, ?_, ?_, hp _ h4⟩ <;>
      simp only [fSumReg_eq, fMaxReg_eq, fNePred_eq] at h1 h2 h3 ⊢ <;>
      rw [hk _ (by decide)] <;> assumption
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
    refine ⟨?_, ?_, ?_, ?_, ?_, hp _ h6⟩ <;>
      simp only [fSumReg_eq, fMaxReg_eq, fNePred_eq] at h1 h2 h3 h4 h5 ⊢ <;>
      rw [hk _ (by decide)] <;> assumption

private theorem dd_fw00 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fw 0 0, v, k⟩ := by
  intro t e u d' ins ht hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hat, hd⟩ := ht
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_43)
  obtain ⟨l, pv, ok, rfl, rfl⟩ := dd_fires_mbarWait_cont hf
  have hk : ∀ r ∈ dd_fwKeep 0, (PTX.next (setReg t 9888 (.pred ok))).regs r = t.regs r :=
    fun r hr => setReg_regs_ne (by simp [dd_fwKeep] at hr; omega)
  have hpc0 : t.pc = 8473 := hat.1
  obtain ⟨u', hrt, hreg, hfl, hpc⟩ := dd_poll (L := L) (g := g)
    (u := PTX.next (setReg t 9888 (.pred ok))) (w := 8473) (P := 9888) ok
    (sAt_kernel rfl) (sAt_kernel rfl) (by simp [PTX.next, setReg, hpc0])
    hat.2.2.2.1 (by simp [PTX.next, setReg]) (by decide)
  have hk' : ∀ r ∈ dd_fwKeep 0, u'.regs r = t.regs r := fun r hr => by rw [hreg]; exact hk r hr
  cases ok
  · simp [Data.code, succ] at hn; subst hn
    refine .inl (SiteMachine.Over.DataStep.of_run hrt
      (stops_of_site (by rw [hpc]; exact Shard6.code_mbarWait_43) hfl rfl rfl) ?_)
    exact dd_fw_frame hd hk'
  · simp [Data.code, succ] at hn; subst hn
    refine .inl (SiteMachine.Over.DataStep.of_run hrt
      (stops_of_site (by rw [hpc]; exact Shard6.code_mbarWait_44) hfl rfl rfl) ?_)
    exact dd_fw_frame hd hk'

private theorem dd_fw01 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fw 0 1, v, k⟩ := by
  intro t e u d' ins ht hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hat, hd⟩ := ht
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_44)
  obtain ⟨l, pv, ok, rfl, rfl⟩ := dd_fires_mbarWait_cont hf
  have hk : ∀ r ∈ dd_fwKeep 0, (PTX.next (setReg t 9889 (.pred ok))).regs r = t.regs r :=
    fun r hr => setReg_regs_ne (by simp [dd_fwKeep] at hr; omega)
  have hpc0 : t.pc = 8476 := hat.1
  obtain ⟨u', hrt, hreg, hfl, hpc⟩ := dd_poll (L := L) (g := g)
    (u := PTX.next (setReg t 9889 (.pred ok))) (w := 8476) (P := 9889) ok
    (sAt_kernel rfl) (sAt_kernel rfl) (by simp [PTX.next, setReg, hpc0])
    hat.2.2.2.1 (by simp [PTX.next, setReg]) (by decide)
  have hk' : ∀ r ∈ dd_fwKeep 0, u'.regs r = t.regs r := fun r hr => by rw [hreg]; exact hk r hr
  cases ok
  · simp [Data.code, succ] at hn; subst hn
    refine .inl (SiteMachine.Over.DataStep.of_run hrt
      (stops_of_site (by rw [hpc]; exact Shard6.code_mbarWait_44) hfl rfl rfl) ?_)
    exact dd_fw_frame hd hk'
  · simp [Data.code, succ] at hn; subst hn
    have hrr : u'.regs 6515 = some (fv (fRecip v.rs0)) :=
      (hk' 6515 (by decide)).trans (fRecipReg_eq.1 ▸ hd.2.2.2)
    have hpk := tau_pack64 (L := L) (g := g) (t := u') (by rw [hpc]; decide)
      (by rw [hpc]; exact sAt_kernel (pc := 8479) rfl) hfl hrr hrr rfl rfl
    refine .inl (SiteMachine.Over.DataStep.of_run (hrt.tail hpk)
      (stops_of_site (by simp only [PTX.next, setReg, hpc]; exact Shard6.code_tc_79) hfl rfl rfl)
      ?_)
    refine dd_fld_of_fw hd (fun r hr => ?_) (fun x hx => ?_)
    · exact (setReg_regs_ne (by simp [dd_fwKeep] at hr; omega)).trans (hk' r hr)
    · obtain rfl := Option.some.inj (hx.symm.trans hd.2.2.2)
      rw [fRecipPair_eq.1]; simp [PTX.next, setReg]

private theorem dd_fw10 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fw 1 0, v, k⟩ := by
  intro t e u d' ins ht hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hat, hd⟩ := ht
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_45)
  obtain ⟨l, pv, ok, rfl, rfl⟩ := dd_fires_mbarWait_cont hf
  have hk : ∀ r ∈ dd_fwKeep 1, (PTX.next (setReg t 9890 (.pred ok))).regs r = t.regs r :=
    fun r hr => setReg_regs_ne (by simp [dd_fwKeep] at hr; omega)
  have hpc0 : t.pc = 8769 := hat.1
  obtain ⟨u', hrt, hreg, hfl, hpc⟩ := dd_poll (L := L) (g := g)
    (u := PTX.next (setReg t 9890 (.pred ok))) (w := 8769) (P := 9890) ok
    (sAt_kernel rfl) (sAt_kernel rfl) (by simp [PTX.next, setReg, hpc0])
    hat.2.2.2.1 (by simp [PTX.next, setReg]) (by decide)
  have hk' : ∀ r ∈ dd_fwKeep 1, u'.regs r = t.regs r := fun r hr => by rw [hreg]; exact hk r hr
  cases ok
  · simp [Data.code, succ] at hn; subst hn
    refine .inl (SiteMachine.Over.DataStep.of_run hrt
      (stops_of_site (by rw [hpc]; exact Shard6.code_mbarWait_45) hfl rfl rfl) ?_)
    exact dd_fw_frame hd hk'
  · simp [Data.code, succ] at hn; subst hn
    refine .inl (SiteMachine.Over.DataStep.of_run hrt
      (stops_of_site (by rw [hpc]; exact Shard6.code_mbarWait_46) hfl rfl rfl) ?_)
    exact dd_fw_frame hd hk'

private theorem dd_fw11 {p : Params} {L : Launch} {g : Nat} (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fw 1 1, v, k⟩ := by
  intro t e u d' ins ht hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hat, hd⟩ := ht
  obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarWait_46)
  obtain ⟨l, pv, ok, rfl, rfl⟩ := dd_fires_mbarWait_cont hf
  have hk : ∀ r ∈ dd_fwKeep 1, (PTX.next (setReg t 9891 (.pred ok))).regs r = t.regs r :=
    fun r hr => setReg_regs_ne (by simp [dd_fwKeep] at hr; omega)
  have hpc0 : t.pc = 8772 := hat.1
  obtain ⟨u', hrt, hreg, hfl, hpc⟩ := dd_poll (L := L) (g := g)
    (u := PTX.next (setReg t 9891 (.pred ok))) (w := 8772) (P := 9891) ok
    (sAt_kernel rfl) (sAt_kernel rfl) (by simp [PTX.next, setReg, hpc0])
    hat.2.2.2.1 (by simp [PTX.next, setReg]) (by decide)
  have hk' : ∀ r ∈ dd_fwKeep 1, u'.regs r = t.regs r := fun r hr => by rw [hreg]; exact hk r hr
  cases ok
  · simp [Data.code, succ] at hn; subst hn
    refine .inl (SiteMachine.Over.DataStep.of_run hrt
      (stops_of_site (by rw [hpc]; exact Shard6.code_mbarWait_46) hfl rfl rfl) ?_)
    exact dd_fw_frame hd hk'
  · simp [Data.code, succ] at hn; subst hn
    have hrr : u'.regs 6795 = some (fv (fRecip v.rs1)) :=
      (hk' 6795 (by decide)).trans (fRecipReg_eq.2 ▸ hd.2.2.2.2.2)
    have hpk := tau_pack64 (L := L) (g := g) (t := u') (by rw [hpc]; decide)
      (by rw [hpc]; exact sAt_kernel (pc := 8775) rfl) hfl hrr hrr rfl rfl
    refine .inl (SiteMachine.Over.DataStep.of_run (hrt.tail hpk)
      (stops_of_site (by simp only [PTX.next, setReg, hpc]; exact Shard6.code_tc_111) hfl rfl rfl)
      ?_)
    refine dd_fld_of_fw hd (fun r hr => ?_) (fun x hx => ?_)
    · exact (setReg_regs_ne (by simp [dd_fwKeep] at hr; omega)).trans (hk' r hr)
    · obtain rfl := Option.some.inj (hx.symm.trans hd.2.2.2.2.2)
      rw [fRecipPair_eq.2]; simp [PTX.next, setReg]

private theorem dataStep_fw {p : Params} {L : Launch} {g : Nat} (st w : Fin 2) (v : V)
    (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fw st w, v, k⟩ := by
  fin_cases st <;> fin_cases w
  exacts [dd_fw00 v k, dd_fw01 v k, dd_fw10 v k, dd_fw11 v k]

private theorem dd_setRegs_skel (t : TState) (ds : List Nat) (vals : List Value) :
    (setRegs t ds vals).pc = t.pc ∧ (setRegs t ds vals).fault = t.fault := by
  induction ds generalizing t vals with
  | nil => exact ⟨rfl, rfl⟩
  | cons d ds ih =>
    cases vals with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vals =>
      simp only [setRegs]
      exact ih (setReg t d v) vals

private theorem dd_tcTmpl_tcLd_cases {L : Launch} {g ta : Nat} {ds : List Nat} {t : TState} :
    (∃ f, tcTmpl L g t (.tcLd ds ta .s32x32b none) = .ub f) ∨
    ∃ a, tcTmpl L g t (.tcLd ds ta .s32x32b none) =
      .tcLd a ds.length .s32x32b (fun vals => setRegs (PTX.next t) ds vals) := by
  simp only [tcTmpl]
  by_cases hb : L.block % 32 = 0
  · simp only [hb, ↓reduceIte]
    by_cases hcnt : TcShape.s32x32b.countOk ds.length = true
    · simp only [hcnt, ↓reduceIte]
      cases hrb : readBits L g t 32 (.reg ta) with
      | error f => exact .inl ⟨f, by simp [bind, Except.bind, ofExec]⟩
      | ok a =>
        by_cases hok : tcDataAddressOk L g .s32x32b a.toNat = true
        · refine .inr ⟨a.toNat, ?_⟩
          simp [hok, bind, Except.bind, pure, Except.pure, ofExec, ldResult]
        · exact .inl ⟨.noRule, by
            simp [hok, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩
    · exact .inl ⟨.noRule, by
        simp [hcnt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩
  · exact .inl ⟨.noRule, by
      simp [hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ofExec]⟩

private theorem dd_fires_tcLd_noWait_cont {L : Launch} {g pc ta : Nat} {ds : List Nat}
    {t u : TState} {e : Event}
    (hw : Assumptions.all.any (·.tcLdWait t.pc) = false)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.tcLd ds ta .s32x32b none)) e (some u)) :
    ∃ a vals, vals.length = ds.length ∧ e = ⟨pc, .tc (.ld a vals .s32x32b)⟩ ∧
      u = setRegs (PTX.next t) ds vals := by
  rw [eventTmpl_tcLd_noWait hw] at hf
  rcases dd_tcTmpl_tcLd_cases (L := L) (g := g) (ta := ta) (ds := ds) (t := t) with
    ⟨f, h⟩ | ⟨a, h⟩
  · rw [h] at hf; simp [Fires] at hf
  · rw [h] at hf; obtain ⟨vals, hlen, he, ho⟩ := hf
    exact ⟨a, vals, hlen, he, Option.some.inj ho⟩

private def dd_pack? : Option Instr → Option (Nat × Nat × Nat)
  | some ⟨none, .move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩⟩ => some (d, a, b)
  | _ => none

private theorem dd_pack?_spec {pc d a b : Nat} (h : dd_pack? (sAt pc) = some (d, a, b)) :
    kernel.code[pc]? = some ⟨none, .move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩⟩ := by
  apply sAt_kernel
  revert h; generalize sAt pc = x; intro h
  unfold dd_pack? at h; split at h
  · cases h; rfl
  · cases h

private def dd_tcLd? : Option Instr → Option (List Nat × Nat)
  | some ⟨none, .tcLd ds ta .s32x32b none⟩ => some (ds, ta)
  | _ => none

private theorem dd_tcLd?_spec {pc ta : Nat} {ds : List Nat}
    (h : dd_tcLd? (sAt pc) = some (ds, ta)) :
    kernel.code[pc]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ := by
  apply sAt_kernel
  revert h; generalize sAt pc = x; intro h
  unfold dd_tcLd? at h; split at h
  · cases h; rfl
  · cases h

/-- The data registers a final load keeps. -/
private def fKeepRegs (st : Fin 2) : List Nat :=
  if st.val = 0 then [6512, 6513, 739, 9259] else [6512, 6513, 739, 1653, 1654, 9391]

/-- The final load `(st, j)`: a `tcLd` of 8 registers, then 4 packs of its pairs, then the
`tcWaitLd` event; the packs keep the data registers and their pending sources. -/
private def finalChunkCheck (st : Fin 2) (j : Fin 16) : Bool :=
  let b := fldPc st j
  match dd_tcLd? (sAt b), dd_pack? (sAt (b + 1)), dd_pack? (sAt (b + 2)), dd_pack? (sAt (b + 3)),
    dd_pack? (sAt (b + 4)) with
  | some (ds, _), some (d1, a1, b1), some (d2, a2, b2), some (d3, a3, b3), some (d4, a4, b4) =>
    ds.length == 8 && decide ds.Nodup &&
    a1 == ds.getD 6 0 && b1 == ds.getD 7 0 && a2 == ds.getD 4 0 && b2 == ds.getD 5 0 &&
    a3 == ds.getD 2 0 && b3 == ds.getD 3 0 && a4 == ds.getD 0 0 && b4 == ds.getD 1 0 &&
    !([a2, b2, a3, b3, a4, b4].contains d1) && !([a3, b3, a4, b4].contains d2) &&
    !([a4, b4].contains d3) && decide ([d1, d2, d3, d4].Nodup) &&
    (fKeepRegs st).all (fun r => !(ds ++ [d1, d2, d3, d4]).contains r) &&
    stopAtPc (b + 5) && !(Assumptions.all.any (·.tcLdWait b))
  | _, _, _, _, _ => false

private theorem finalChunkCheck_all : ∀ (st : Fin 2) (j : Fin 16), finalChunkCheck st j = true := by
  decide +kernel

private theorem dd_dstRegAt_pack {pc d a b : Nat}
    (h : kernel.code[pc]? = some ⟨none, .move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩⟩) :
    dstRegAt pc = d := by
  unfold dstRegAt; rw [h]

/-- Four `mov.b64 d, {a, b}` packs in a row. -/
private theorem dd_pack4 {L : Launch} {g : Nat} {u : TState}
    {b d1 a1 b1 d2 a2 b2 d3 a3 b3 d4 a4 b4 : Nat} {x1 y1 x2 y2 x3 y3 x4 y4 : Value}
    (hb : 7746 ≤ b)
    (h1 : kernel.code[b + 1]? =
      some ⟨none, .move ⟨.pack, .int .b 64, [some d1], [.reg a1, .reg b1]⟩⟩)
    (h2 : kernel.code[b + 2]? =
      some ⟨none, .move ⟨.pack, .int .b 64, [some d2], [.reg a2, .reg b2]⟩⟩)
    (h3 : kernel.code[b + 3]? =
      some ⟨none, .move ⟨.pack, .int .b 64, [some d3], [.reg a3, .reg b3]⟩⟩)
    (h4 : kernel.code[b + 4]? =
      some ⟨none, .move ⟨.pack, .int .b 64, [some d4], [.reg a4, .reg b4]⟩⟩)
    (hpc : u.pc = b + 1) (hflt : u.fault = none)
    (ha1 : u.regs a1 = some x1) (hb1 : u.regs b1 = some y1)
    (ha2 : u.regs a2 = some x2) (hb2 : u.regs b2 = some y2)
    (ha3 : u.regs a3 = some x3) (hb3 : u.regs b3 = some y3)
    (ha4 : u.regs a4 = some x4) (hb4 : u.regs b4 = some y4)
    (hx1 : x1.bytes = 4) (hy1 : y1.bytes = 4) (hx2 : x2.bytes = 4) (hy2 : y2.bytes = 4)
    (hx3 : x3.bytes = 4) (hy3 : y3.bytes = 4) (hx4 : x4.bytes = 4) (hy4 : y4.bytes = 4)
    (hn1 : d1 ∉ [a2, b2, a3, b3, a4, b4]) (hn2 : d2 ∉ [a3, b3, a4, b4]) (hn3 : d3 ∉ [a4, b4]) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u
      (PTX.next (setReg (PTX.next (setReg (PTX.next (setReg (PTX.next (setReg u d1
        (packPair x1 y1))) d2 (packPair x2 y2))) d3 (packPair x3 y3))) d4
        (packPair x4 y4))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn1 hn2 hn3
  have s1 := tau_pack64 (L := L) (g := g) (t := u) (by omega) (hpc ▸ h1) hflt ha1 hb1 hx1 hy1
  have s2 := tau_pack64 (L := L) (g := g) (t := PTX.next (setReg u d1 (packPair x1 y1)))
    (by simp [PTX.next, setReg, hpc]; omega) (by simp only [PTX.next, setReg, hpc]; exact h2)
    hflt ((setReg_regs_ne (Ne.symm hn1.1)).trans ha2) ((setReg_regs_ne (Ne.symm hn1.2.1)).trans hb2)
    hx2 hy2
  have s3 := tau_pack64 (L := L) (g := g)
    (t := PTX.next (setReg (PTX.next (setReg u d1 (packPair x1 y1))) d2 (packPair x2 y2)))
    (by simp [PTX.next, setReg, hpc]; omega) (by simp only [PTX.next, setReg, hpc]; exact h3)
    hflt
    (((setReg_regs_ne (Ne.symm hn2.1)).trans (setReg_regs_ne (Ne.symm hn1.2.2.1))).trans ha3)
    (((setReg_regs_ne (Ne.symm hn2.2.1)).trans (setReg_regs_ne (Ne.symm hn1.2.2.2.1))).trans hb3)
    hx3 hy3
  have s4 := tau_pack64 (L := L) (g := g)
    (t := PTX.next (setReg (PTX.next (setReg (PTX.next (setReg u d1 (packPair x1 y1))) d2
      (packPair x2 y2))) d3 (packPair x3 y3)))
    (by simp [PTX.next, setReg, hpc]; omega) (by simp only [PTX.next, setReg, hpc]; exact h4)
    hflt
    ((((setReg_regs_ne (Ne.symm hn3.1)).trans (setReg_regs_ne (Ne.symm hn2.2.2.1))).trans
      (setReg_regs_ne (Ne.symm hn1.2.2.2.2.1))).trans ha4)
    ((((setReg_regs_ne (Ne.symm hn3.2)).trans (setReg_regs_ne (Ne.symm hn2.2.2.2))).trans
      (setReg_regs_ne (Ne.symm hn1.2.2.2.2.2))).trans hb4)
    hx4 hy4
  exact .head s1 (.head s2 (.head s3 (.single s4)))

private theorem dd_fwl_of_fld {p : Params} {L : Launch} {g : Nat} {st : Fin 2}
    {j j' : Fin 16} {v : V} {ys : Nat → ℝ} {k k' : Fin 4} {t t2 : TState}
    (hd : DataAt p L g ⟨.fld st j, v, k⟩ t) (hk : ∀ r ∈ fKeepRegs st, t2.regs r = t.regs r)
    (h1 : t2.regs (dstRegAt (fldPc st j' + 1)) = some (fp (ys 6) (ys 7)))
    (h2 : t2.regs (dstRegAt (fldPc st j' + 2)) = some (fp (ys 4) (ys 5)))
    (h3 : t2.regs (dstRegAt (fldPc st j' + 3)) = some (fp (ys 2) (ys 3)))
    (h4 : t2.regs (dstRegAt (fldPc st j' + 4)) = some (fp (ys 0) (ys 1))) :
    DataAt p L g ⟨.fwl st j', { v with ys := ys }, k'⟩ t2 := by
  fin_cases st
  · obtain ⟨g1, g2, g3, g4⟩ := hd
    simp only [fSumReg_eq, fMaxReg_eq, fNePred_eq, fRecipPair_eq] at g1 g2 g3 g4
    refine ⟨?_, ?_, ?_, ?_, h1, h2, h3, h4⟩ <;>
      simp only [fSumReg_eq, fMaxReg_eq, fNePred_eq, fRecipPair_eq] <;>
      rw [hk _ (by decide)] <;> assumption
  · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hd
    simp only [fSumReg_eq, fMaxReg_eq, fNePred_eq, fRecipPair_eq] at g1 g2 g3 g4 g5 g6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h1, h2, h3, h4⟩ <;>
      simp only [fSumReg_eq, fMaxReg_eq, fNePred_eq, fRecipPair_eq] <;>
      rw [hk _ (by decide)] <;> assumption

private theorem dataStep_fld {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (j : Fin 16)
    (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fld st j, v, k⟩ := by
  intro t e u d' ins ht hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim; subst hk
  obtain ⟨hat, hd⟩ := ht
  have hpc0 : t.pc = fldPc st j := hat.1
  have hck := finalChunkCheck_all st j
  simp only [finalChunkCheck] at hck
  split at hck
  next ds ta d1 a1 b1 d2 a2 b2 d3 a3 b3 d4 a4 b4 e0 e1 e2 e3 e4 =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
      List.all_eq_true, and_assoc] at hck
    obtain ⟨hlen8, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, c1, c2, c3, hdnd, hkeep, hstop,
      hw⟩ := hck
    have hnm : ∀ {l : List Nat} {x : Nat}, l.contains x = false → x ∉ l := fun hc hm => by
      rw [List.contains_iff_mem.mpr hm] at hc; cases hc
    have p1 := dd_pack?_spec e1
    have p2 := dd_pack?_spec e2
    have p3 := dd_pack?_spec e3
    have p4 := dd_pack?_spec e4
    obtain rfl := Option.some.inj (hc.symm.trans (dd_tcLd?_spec e0))
    obtain ⟨a, vals, hlen, rfl, rfl⟩ := dd_fires_tcLd_noWait_cont (hpc0 ▸ hw) hf
    cases hfl : flN 8 vals with
    | none => simp [Data.code, succ, hfl] at hn
    | some ys =>
      simp [Data.code, succ, hfl] at hn; subst hn
      have hx : ∀ i, i < 8 →
          (setRegs (PTX.next t) ds vals).regs (ds.getD i 0) = some (fv (ys i)) := by
        intro i hi
        have hi' : i < ds.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
          setRegs_get_nodup hnd (by omega) hi']
        exact flN_get hfl hi
      have hb : 7746 ≤ fldPc st j := by fin_cases st <;> fin_cases j <;> decide
      have hrun := dd_pack4 (L := L) (g := g) (u := setRegs (PTX.next t) ds vals) hb p1 p2 p3 p4
        (by rw [(dd_setRegs_skel _ _ _).1]; simp [PTX.next, hpc0])
        ((dd_setRegs_skel _ _ _).2.trans hat.2.2.2.1)
        (hx 6 (by omega)) (hx 7 (by omega)) (hx 4 (by omega)) (hx 5 (by omega))
        (hx 2 (by omega)) (hx 3 (by omega)) (hx 0 (by omega)) (hx 1 (by omega))
        rfl rfl rfl rfl rfl rfl rfl rfl (hnm c1) (hnm c2) (hnm c3)
      obtain ⟨-, ins5, hc5, hg5, hl5⟩ := stopAtPc_spec hstop
      refine .inl (SiteMachine.Over.DataStep.of_run hrun (stops_of_site (ins := ins5)
        (by simp only [PTX.next, setReg]; rw [(dd_setRegs_skel _ _ _).1]; simpa [PTX.next, hpc0]
          using hc5)
        ((dd_setRegs_skel _ _ _).2.trans hat.2.2.2.1) hg5 hl5) ?_)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdnd
      refine dd_fwl_of_fld hd (fun r hr => ?_) ?_ ?_ ?_ ?_
      · have hr' := hnm (hkeep r hr)
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
        simp only [PTX.next, setReg_regs_ne hr'.2.1, setReg_regs_ne hr'.2.2.1,
          setReg_regs_ne hr'.2.2.2.1, setReg_regs_ne hr'.2.2.2.2]
        exact (setRegs_regs_notMem hr'.1).trans rfl
      · rw [dd_dstRegAt_pack p1]
        simp [PTX.next, setReg, hdnd.1.1, hdnd.1.2.1, hdnd.1.2.2, packPair_fv]
      · rw [dd_dstRegAt_pack p2]
        simp [PTX.next, setReg, hdnd.2.1.1, hdnd.2.1.2, packPair_fv]
      · rw [dd_dstRegAt_pack p3]
        simp [PTX.next, setReg, hdnd.2.2.1, packPair_fv]
      · rw [dd_dstRegAt_pack p4]
        simp [PTX.next, setReg, packPair_fv]
  next => cases hck

/-! ### Sites (DE) -/

private def de_mulOk (pc d a b : Nat) : Bool :=
  match sAt pc with
  | some ⟨none, .float f⟩ => decide (f = mul2Instr d a b)
  | _ => false

private theorem de_mul_code {pc d a b : Nat} (h : de_mulOk pc d a b = true) :
    kernel.code[pc]? = some ⟨none, .float (mul2Instr d a b)⟩ := by
  unfold de_mulOk at h
  split at h
  · rename_i f hs
    simp only [decide_eq_true_eq] at h
    subst h; exact sAt_kernel hs
  · cases h

private abbrev de_unpackI (d0 d1 a : Nat) : MoveInstr :=
  ⟨.unpack, .int .b 64, [some d0, some d1], [.reg a]⟩

private def de_unpackOk (pc d0 d1 a : Nat) : Bool :=
  match sAt pc with
  | some ⟨none, .move m⟩ => decide (m = de_unpackI d0 d1 a)
  | _ => false

private theorem de_unpack_code {pc d0 d1 a : Nat} (h : de_unpackOk pc d0 d1 a = true) :
    kernel.code[pc]? = some ⟨none, .move (de_unpackI d0 d1 a)⟩ := by
  unfold de_unpackOk at h
  split at h
  · rename_i f hs
    simp only [decide_eq_true_eq] at h
    subst h; exact sAt_kernel hs
  · cases h

private def de_waitOk (pc : Nat) : Bool :=
  match sAt pc with
  | some ⟨none, .tcWaitLd⟩ => true
  | _ => false

private theorem de_wait_code {pc : Nat} (h : de_waitOk pc = true) :
    kernel.code[pc]? = some ⟨none, .tcWaitLd⟩ := by
  unfold de_waitOk at h
  split at h
  · rename_i hs; exact sAt_kernel hs
  · cases h

private def de_sd (pc : Nat) : Nat := ((sAt pc).map dstOfInstr).getD 0
private def de_ss (pc i : Nat) : Nat :=
  match sAt pc with
  | some ins =>
    match ins.op with
    | .mem m => match m.srcs.getD i (.imm 0) with | .reg r => r | _ => 0
    | _ => 0
  | none => 0
private def de_rp (st : Fin 2) : Nat := if st.val = 0 then 9259 else 9391

private abbrev de_kp (st : Fin 2) : List Nat := [6512, 6513, 739, 1653, 1654, de_rp st]

private theorem de_fwl_ok : ∀ (st : Fin 2) (j : Fin 16),
    let b := fldPc st j
    de_waitOk (b + 5) = true ∧
    de_mulOk (b + 6) (de_sd (b + 6)) (de_sd (b + 4)) (de_rp st) = true ∧
    de_mulOk (b + 7) (de_sd (b + 7)) (de_sd (b + 3)) (de_rp st) = true ∧
    de_mulOk (b + 8) (de_sd (b + 8)) (de_sd (b + 2)) (de_rp st) = true ∧
    de_mulOk (b + 9) (de_sd (b + 9)) (de_sd (b + 1)) (de_rp st) = true ∧
    de_unpackOk (b + 10) (de_ss (b + 12) 2) (de_ss (b + 12) 3) (de_sd (b + 7)) = true ∧
    de_unpackOk (b + 11) (de_ss (b + 12) 0) (de_ss (b + 12) 1) (de_sd (b + 6)) = true ∧
    stopAtPc (b + 12) = true ∧ 7746 ≤ b ∧
    [de_sd (b + 6), de_sd (b + 7), de_sd (b + 8), de_sd (b + 9),
      de_ss (b + 12) 0, de_ss (b + 12) 1, de_ss (b + 12) 2, de_ss (b + 12) 3].Nodup ∧
    (∀ x ∈ [de_sd (b + 1), de_sd (b + 2), de_sd (b + 3), de_sd (b + 4), de_rp st],
      x ∉ [de_sd (b + 6), de_sd (b + 7), de_sd (b + 8), de_sd (b + 9)]) ∧
    (∀ x ∈ de_kp st, x ∉ [de_sd (b + 6), de_sd (b + 7), de_sd (b + 8), de_sd (b + 9),
      de_ss (b + 12) 0, de_ss (b + 12) 1, de_ss (b + 12) 2, de_ss (b + 12) 3]) ∧
    (∀ i ∈ [1, 2, 3, 4, 6, 7, 8, 9, 12], (sAt (b + i)).isSome) := by
  decide +kernel

private theorem de_sd_eq {pc : Nat} (h : (sAt pc).isSome) : dstRegAt pc = de_sd pc := by
  obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h
  exact dstRegAt_eq (by simp [de_sd, hi])

private theorem de_ss_eq {pc : Nat} (i : Nat) (h : (sAt pc).isSome) :
    memSrcRegAt pc i = de_ss pc i := by
  obtain ⟨ins, hi⟩ := Option.isSome_iff_exists.mp h
  have hk := sAt_kernel hi
  unfold memSrcRegAt de_ss
  rw [hi]
  simp only [kernel] at hk
  rw [hk]
  rfl

private theorem de_rp_eq (st : Fin 2) : fRecipPairAt st = de_rp st := by
  fin_cases st
  · exact fRecipPair_eq.1
  · exact fRecipPair_eq.2

private theorem de_fwl_run {L : Launch} {g : Nat} {t : TState}
    {a1 a2 a3 a4 rp m1 m2 m3 m4 s0 s1 s2 s3 : Nat} {x0 x1 x2 x3 x4 x5 x6 x7 r : ℝ}
    {q : Nat} (hq : t.pc = q) (hpc : 7746 ≤ q) (hflt : t.fault = none)
    (c1 : kernel.code[q]? = some ⟨none, .float (mul2Instr m1 a4 rp)⟩)
    (c2 : kernel.code[q + 1]? = some ⟨none, .float (mul2Instr m2 a3 rp)⟩)
    (c3 : kernel.code[q + 2]? = some ⟨none, .float (mul2Instr m3 a2 rp)⟩)
    (c4 : kernel.code[q + 3]? = some ⟨none, .float (mul2Instr m4 a1 rp)⟩)
    (c5 : kernel.code[q + 4]? = some ⟨none, .move (de_unpackI s2 s3 m2)⟩)
    (c6 : kernel.code[q + 5]? = some ⟨none, .move (de_unpackI s0 s1 m1)⟩)
    (h1 : t.regs a1 = some (fp x6 x7)) (h2 : t.regs a2 = some (fp x4 x5))
    (h3 : t.regs a3 = some (fp x2 x3)) (h4 : t.regs a4 = some (fp x0 x1))
    (hr : t.regs rp = some (fp r r))
    (hnd : [m1, m2, m3, m4, s0, s1, s2, s3].Nodup)
    (hdj : ∀ x ∈ [a1, a2, a3, a4, rp], x ∉ [m1, m2, m3, m4]) :
    ∃ t2, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t2 ∧
      t2.pc = q + 6 ∧ t2.fault = none ∧
      (∀ x, x ∉ [m1, m2, m3, m4, s0, s1, s2, s3] → t2.regs x = t.regs x) ∧
      t2.regs m3 = some (fp (x4 * r) (x5 * r)) ∧ t2.regs m4 = some (fp (x6 * r) (x7 * r)) ∧
      t2.regs s0 = some (fv (x0 * r)) ∧ t2.regs s1 = some (fv (x1 * r)) ∧
      t2.regs s2 = some (fv (x2 * r)) ∧ t2.regs s3 = some (fv (x3 * r)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, forall_eq_or_imp,
    forall_eq] at hdj
  subst hq
  obtain ⟨⟨n12, n13, n14, n15, n16, n17, n18⟩, ⟨n23, n24, n25, n26, n27, n28⟩,
    ⟨n34, n35, n36, n37, n38⟩, ⟨n45, n46, n47, n48⟩, ⟨n56, n57, n58⟩, ⟨n67, n68⟩,
    n78⟩ := hnd
  obtain ⟨⟨p11, p12, p13, -⟩, ⟨p21, p22, -, -⟩, ⟨p31, -, -, -⟩, ⟨-, -, -, -⟩,
    ⟨r1, r2, r3, -⟩⟩ := hdj
  have e1 := tau_mul_f32x2_fp (L := L) (g := g) hpc c1 hflt h4 hr
  have e2 := tau_mul_f32x2_fp (L := L) (g := g)
    (t := PTX.next (setReg t m1 (fp (x0 * r) (x1 * r)))) (by simp [PTX.next, setReg]; omega)
    (by simpa [PTX.next, setReg] using c2) (by simpa [PTX.next, setReg] using hflt)
    (by simpa [PTX.next, setReg, Function.update_apply, p31] using h3)
    (by simpa [PTX.next, setReg, Function.update_apply, r1] using hr)
  have e3 := tau_mul_f32x2_fp (L := L) (g := g)
    (t := PTX.next (setReg (PTX.next (setReg t m1 (fp (x0 * r) (x1 * r)))) m2
      (fp (x2 * r) (x3 * r)))) (by simp [PTX.next, setReg]; omega)
    (by simpa [PTX.next, setReg, Nat.add_assoc] using c3) (by simpa [PTX.next, setReg] using hflt)
    (by simpa [PTX.next, setReg, Function.update_apply, p21, p22] using h2)
    (by simpa [PTX.next, setReg, Function.update_apply, r1, r2] using hr)
  have e4 := tau_mul_f32x2_fp (L := L) (g := g)
    (t := PTX.next (setReg (PTX.next (setReg (PTX.next (setReg t m1 (fp (x0 * r) (x1 * r)))) m2
      (fp (x2 * r) (x3 * r)))) m3 (fp (x4 * r) (x5 * r)))) (by simp [PTX.next, setReg]; omega)
    (by simpa [PTX.next, setReg, Nat.add_assoc] using c4) (by simpa [PTX.next, setReg] using hflt)
    (by simpa [PTX.next, setReg, Function.update_apply, p11, p12, p13] using h1)
    (by simpa [PTX.next, setReg, Function.update_apply, r1, r2, r3] using hr)
  have e5 := tau_unpack64 (L := L) (g := g) (v0 := fv (x2 * r)) (v1 := fv (x3 * r))
    (t := PTX.next (setReg (PTX.next (setReg (PTX.next (setReg (PTX.next
      (setReg t m1 (fp (x0 * r) (x1 * r)))) m2 (fp (x2 * r) (x3 * r)))) m3
      (fp (x4 * r) (x5 * r)))) m4 (fp (x6 * r) (x7 * r)))) (by simp [PTX.next, setReg]; omega)
    (by simpa [PTX.next, setReg, Nat.add_assoc] using c5) (by simpa [PTX.next, setReg] using hflt)
    (by simp [PTX.next, setReg, n23, n24]) rfl rfl
  have e6 := tau_unpack64 (L := L) (g := g) (v0 := fv (x0 * r)) (v1 := fv (x1 * r))
    (t := PTX.next (setReg (setReg (PTX.next (setReg (PTX.next (setReg (PTX.next (setReg
      (PTX.next (setReg t m1 (fp (x0 * r) (x1 * r)))) m2 (fp (x2 * r) (x3 * r)))) m3
      (fp (x4 * r) (x5 * r)))) m4 (fp (x6 * r) (x7 * r)))) s2 (fv (x2 * r))) s3 (fv (x3 * r))))
    (by simp [PTX.next, setReg]; omega)
    (by simpa [PTX.next, setReg, Nat.add_assoc] using c6) (by simpa [PTX.next, setReg] using hflt)
    (by simp [PTX.next, setReg, n12, n13, n14, n17, n18]) rfl rfl
  refine ⟨_, .head e1 (.head e2 (.head e3 (.head e4 (.head e5 (.single e6))))), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PTX.next, setReg]
  · simpa [PTX.next, setReg] using hflt
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hx
    simp [PTX.next, setReg, x1, x2, x3, x4, x5, x6, x7, x8]
  · simp [PTX.next, setReg, n34, n35, n36, n37, n38]
  · simp [PTX.next, setReg, n45, n46, n47, n48]
  · simp [PTX.next, setReg, n56]
  · simp [PTX.next, setReg]
  · simp [PTX.next, setReg, Ne.symm n57, Ne.symm n67, n78]
  · simp [PTX.next, setReg, Ne.symm n58, Ne.symm n68]

private def de_base (st : Fin 2) (v : V) (t : TState) : Prop :=
  t.regs (fSumRegAt 0) = some (fv v.rs0) ∧ t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
  t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
  (st.val = 1 → t.regs (fSumRegAt 1) = some (fv v.rs1) ∧
    t.regs (fMaxRegAt 1) = some (mxVal v.rm1))

private theorem de_base_frame {st : Fin 2} {v : V} {t t' : TState} (h : de_base st v t)
    (hk : ∀ x ∈ de_kp st, t'.regs x = t.regs x) : de_base st v t' := by
  simp only [de_base, fSumReg_eq, fMaxReg_eq, fNePred_eq] at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
  obtain ⟨k1, k2, k3, k4, k5, -⟩ := hk
  rw [k1, k2, k3, k4, k5]
  exact h

private abbrev de_r (st : Fin 2) (v : V) : ℝ := fRecip (rsOf v st)

private theorem de_fwl_at {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16} {v : V}
    {k : Fin 4} {t : TState} (h : DataAt p L g ⟨.fwl st j, v, k⟩ t) :
    de_base st v t ∧ t.regs (fRecipPairAt st) = some (fp (de_r st v) (de_r st v)) ∧
    t.regs (dstRegAt (fldPc st j + 1)) = some (fp (v.ys 6) (v.ys 7)) ∧
    t.regs (dstRegAt (fldPc st j + 2)) = some (fp (v.ys 4) (v.ys 5)) ∧
    t.regs (dstRegAt (fldPc st j + 3)) = some (fp (v.ys 2) (v.ys 3)) ∧
    t.regs (dstRegAt (fldPc st j + 4)) = some (fp (v.ys 0) (v.ys 1)) := by
  fin_cases st
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨⟨h1, h2, h3, by simp⟩, h4, h5, h6, h7, h8⟩
  · obtain ⟨h1, h2, h3, h9, h10, h4, h5, h6, h7, h8⟩ := h
    exact ⟨⟨h1, h2, h3, fun _ => ⟨h9, h10⟩⟩, h4, h5, h6, h7, h8⟩

private theorem de_fst0_at {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16} {v : V}
    {k : Fin 4} {t : TState} (hb : de_base st v t)
    (hr : t.regs (fRecipPairAt st) = some (fp (de_r st v) (de_r st v)))
    (h8 : t.regs (dstRegAt (fldPc st j + 8)) =
      some (fp (v.ys 4 * de_r st v) (v.ys 5 * de_r st v)))
    (h9 : t.regs (dstRegAt (fldPc st j + 9)) =
      some (fp (v.ys 6 * de_r st v) (v.ys 7 * de_r st v)))
    (hs : ∀ i : Fin 4, t.regs (memSrcRegAt (Site.pc (.fst st j 0)) i) =
      some (fv (v.ys i * de_r st v))) :
    DataAt p L g ⟨.fst st j 0, v, k⟩ t := by
  obtain ⟨b1, b2, b3, b4⟩ := hb
  fin_cases st
  · exact ⟨b1, b2, b3, hr, h8, h9, hs 0, hs 1, hs 2, hs 3⟩
  · exact ⟨b1, b2, b3, (b4 rfl).1, (b4 rfl).2, hr, h8, h9, hs 0, hs 1, hs 2, hs 3⟩

private theorem dataStep_fwl {p : Params} {L : Launch} {g : Nat} (st : Fin 2) (j : Fin 16)
    (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fwl st j, v, k⟩ := by
  intro t e u d' ins ht hi hc hf hn
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  obtain ⟨cw, cm1, cm2, cm3, cm4, cu1, cu2, hstop, hge, hnd, hdj, hkp, hsome⟩ := de_fwl_ok st j
  obtain rfl := Option.some.inj (hc.symm.trans (de_wait_code cw))
  have hd' : d' = D.mk' (.fst st j 0) v := (Option.some.inj (Option.some.inj hn)).symm
  subst hd'
  have hu : u = PTX.next t := by
    by_cases hb : L.block % 32 = 0
    · simp only [eventTmpl, tcTmpl, hb, ofExec, Fires] at hf
      exact Option.some.inj hf.2
    · simp [eventTmpl, tcTmpl, hb, ofExec, Fires, throw, throwThe, MonadExceptOf.throw,
        Functor.map, Except.map] at hf
  subst hu
  obtain ⟨hbase, hrp, h1, h2, h3, h4⟩ := de_fwl_at ht.2
  have hpc : (PTX.next t).pc = fldPc st j + 6 := by
    simp only [PTX.next, ht.1.1]; rfl
  have e1 := de_sd_eq (hsome 1 (by simp))
  have e2 := de_sd_eq (hsome 2 (by simp))
  have e3 := de_sd_eq (hsome 3 (by simp))
  have e4 := de_sd_eq (hsome 4 (by simp))
  have e8 := de_sd_eq (hsome 8 (by simp))
  have e9 := de_sd_eq (hsome 9 (by simp))
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4; rw [de_rp_eq] at hrp
  obtain ⟨t2, hrun, hpc2, hf2, hfr, hm3, hm4, hs0, hs1, hs2, hs3⟩ :=
    de_fwl_run (L := L) (g := g) hpc (by omega) ht.1.2.2.2.1 (de_mul_code cm1)
      (de_mul_code cm2) (de_mul_code cm3) (de_mul_code cm4) (de_unpack_code cu1)
      (de_unpack_code cu2) h1 h2 h3 h4 hrp hnd hdj
  obtain ⟨-, ins2, hc2, hg2, hl2⟩ := stopAtPc_spec hstop
  have hS : Stops kernel Assumptions.all L g t2 :=
    stops_of_site (by rw [hpc2]; exact hc2) hf2 hg2 hl2
  refine .inl (SiteMachine.Over.DataStep.of_run hrun hS ?_)
  have hfp : Site.pc (.fst st j 0) = fldPc st j + 12 := by simp [Site.pc]
  refine de_fst0_at (de_base_frame hbase (fun x hx => hfr x (hkp x hx))) ?_ ?_ ?_ ?_
  · rw [de_rp_eq, hfr _ (hkp _ (by simp))]; exact hrp
  · rw [e8]; exact hm3
  · rw [e9]; exact hm4
  · intro i
    rw [hfp, de_ss_eq _ (hsome 12 (by simp))]
    fin_cases i
    · exact hs0
    · exact hs1
    · exact hs2
    · exact hs3

private def de_fstOk (pc : Nat) : Bool :=
  match sAt pc with
  | some ⟨none, .mem a⟩ =>
    decide (a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧ a.kind = .store ∧
      a.sem = .weak ∧ a.srcs.length = 4) &&
      match a.addr.base with | .reg _ _ => true | _ => false
  | _ => false

private theorem de_fst_code {pc : Nat} (h : de_fstOk pc = true) :
    ∃ a b bw, kernel.code[pc]? = some ⟨none, .mem a⟩ ∧
      a.rule = some .threadAccess ∧ a.locSpace? = some .shared ∧
      a.addr.base = .reg b bw ∧ a.kind = .store ∧ a.sem = .weak ∧ a.srcs.length = 4 := by
  unfold de_fstOk at h
  split at h
  · rename_i a hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, hb⟩ := h
    cases hb' : a.addr.base with
    | reg b bw => exact ⟨a, b, bw, sAt_kernel hs, h1, h2, hb', h3, h4, h5⟩
    | _ => simp [hb'] at hb
  · cases h

private theorem de_store_u {pc : Nat} {L : Launch} {g : Nat} {t : TState} {sp : Space}
    {w base : Nat} {off : Int} {srcs : List Opnd} {e : Event} {u : TState}
    (hf : Fires pc (storeTmpl L g t sp w base off srcs) e (some u)) : u = afterStore t srcs := by
  unfold storeTmpl at hf
  split at hf
  · simp [Fires] at hf
  · split at hf
    · simp [Fires] at hf
    · split at hf
      · simp [Fires] at hf
      · exact Option.some.inj hf.2

private theorem de_at_regs {p : Params} {L : Launch} {g : Nat} {d : D} {t t' : TState}
    (h : t'.regs = t.regs) (hd : DataAt p L g d t) : DataAt p L g d t' := by
  unfold DataAt at *
  rw [h]
  exact hd

private theorem de_land {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d d' : D} {t u : TState} {e : Event} {ins : Instr}
    (ht : (Data.code p L g).AtD d t) (hi : (Data.code p L g).inv d)
    (hc : kernel.code[(Data.code p L g).pc d]? = some ins)
    (hf : Fires ((Data.code p L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u))
    (hn : (Data.code p L g).next d e = some (some d')) :
    (∃ t2, Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t2 ∧
      Stops kernel Assumptions.all L g t2 ∧ Control.AtD p L g (Control.erase d') t2) ∨
      FaultEnd kernel Assumptions.all L g u := by
  have hx := (Data.erases p L g).next hn
  rcases (Control.stepAtL hp hg (Control.erase d)).step ins ht.1 hi hc hf with
    (hy | ⟨c', t', hy, hl, hgc⟩) | ⟨hy, -⟩
  · rw [hx] at hy; cases hy
  · rw [hx] at hy; cases hy
    have hs1 : Stops kernel Assumptions.all L g t' :=
      ⟨_, SiteMachine.out_eq_steps (Control.stepAt hp hg) hgc.good⟩
    rcases hgc with ⟨ha, -⟩ | hub
    · exact .inl ⟨t', hl, hs1, ha⟩
    · exact .inr ⟨t', hl, hub⟩
  · rw [hx] at hy; cases hy

private theorem de_fst_get {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16}
    {h : Fin 2} {v : V} {k : Fin 4} {t : TState} (hd : DataAt p L g ⟨.fst st j h, v, k⟩ t) :
    de_base st v t ∧ t.regs (fRecipPairAt st) = some (fp (de_r st v) (de_r st v)) ∧
    (h.val = 0 → t.regs (dstRegAt (fldPc st j + 8)) =
      some (fp (v.ys 4 * de_r st v) (v.ys 5 * de_r st v)) ∧
      t.regs (dstRegAt (fldPc st j + 9)) =
      some (fp (v.ys 6 * de_r st v) (v.ys 7 * de_r st v))) := by
  fin_cases st <;> fin_cases h
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hd
    exact ⟨⟨h1, h2, h3, by simp⟩, h4, fun _ => ⟨h5, h6⟩⟩
  · obtain ⟨h1, h2, h3, h4, -⟩ := hd
    exact ⟨⟨h1, h2, h3, by simp⟩, h4, by simp⟩
  · obtain ⟨h1, h2, h3, h9, h10, h4, h5, h6, -⟩ := hd
    exact ⟨⟨h1, h2, h3, fun _ => ⟨h9, h10⟩⟩, h4, fun _ => ⟨h5, h6⟩⟩
  · obtain ⟨h1, h2, h3, h9, h10, h4, -⟩ := hd
    exact ⟨⟨h1, h2, h3, fun _ => ⟨h9, h10⟩⟩, h4, by simp⟩

private theorem de_fst1_at {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16} {v : V}
    {k : Fin 4} {t : TState} (hb : de_base st v t)
    (hr : t.regs (fRecipPairAt st) = some (fp (de_r st v) (de_r st v)))
    (hs : ∀ i : Fin 4, t.regs (memSrcRegAt (Site.pc (.fst st j 1)) i) =
      some (fv (v.ys (i + 4) * de_r st v))) :
    DataAt p L g ⟨.fst st j 1, v, k⟩ t := by
  obtain ⟨b1, b2, b3, b4⟩ := hb
  fin_cases st
  · exact ⟨b1, b2, b3, hr, hs 0, hs 1, hs 2, hs 3⟩
  · exact ⟨b1, b2, b3, (b4 rfl).1, (b4 rfl).2, hr, hs 0, hs 1, hs 2, hs 3⟩

private theorem de_fld_at {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {j : Fin 16} {v : V}
    {k : Fin 4} {t : TState} (hb : de_base st v t)
    (hr : t.regs (fRecipPairAt st) = some (fp (de_r st v) (de_r st v))) :
    DataAt p L g ⟨.fld st j, v, k⟩ t := by
  obtain ⟨b1, b2, b3, b4⟩ := hb
  fin_cases st
  · exact ⟨b1, b2, b3, hr⟩
  · exact ⟨b1, b2, b3, (b4 rfl).1, (b4 rfl).2, hr⟩

private theorem de_fence_at {p : Params} {L : Launch} {g : Nat} {st : Fin 2} {v : V}
    {k : Fin 4} {t : TState} (hb : de_base st v t) :
    DataAt p L g ⟨.fence st, v, k⟩ t := by
  obtain ⟨b1, b2, b3, b4⟩ := hb
  fin_cases st
  · exact ⟨b1, b2, b3⟩
  · exact ⟨b1, b2, b3, (b4 rfl).1, (b4 rfl).2⟩

private theorem de_unpack2_run {L : Launch} {g : Nat} {t : TState}
    {q M3 M4 x0 x1 x2 x3 : Nat} {y4 y5 y6 y7 : ℝ}
    (hq : t.pc = q) (hge : 7746 ≤ q) (hflt : t.fault = none)
    (c1 : kernel.code[q]? = some ⟨none, .move (de_unpackI x2 x3 M4)⟩)
    (c2 : kernel.code[q + 1]? = some ⟨none, .move (de_unpackI x0 x1 M3)⟩)
    (h4 : t.regs M4 = some (fp y6 y7)) (h3 : t.regs M3 = some (fp y4 y5))
    (hnd : [x0, x1, x2, x3].Nodup) (hd : M3 ∉ [x2, x3]) :
    ∃ t2, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t2 ∧
      t2.pc = q + 2 ∧ t2.fault = none ∧
      (∀ x, x ∉ [x0, x1, x2, x3] → t2.regs x = t.regs x) ∧
      t2.regs x0 = some (fv y4) ∧ t2.regs x1 = some (fv y5) ∧
      t2.regs x2 = some (fv y6) ∧ t2.regs x3 = some (fv y7) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd hd
  obtain ⟨⟨n01, n02, n03⟩, ⟨n12, n13⟩, n23⟩ := hnd
  obtain ⟨d2, d3⟩ := hd
  subst hq
  have e1 := tau_unpack64 (L := L) (g := g) (v0 := fv y6) (v1 := fv y7) hge c1 hflt h4 rfl rfl
  have e2 := tau_unpack64 (L := L) (g := g) (v0 := fv y4) (v1 := fv y5)
    (t := PTX.next (setReg (setReg t x2 (fv y6)) x3 (fv y7)))
    (by simp [PTX.next, setReg]; omega) (by simpa [PTX.next, setReg] using c2)
    (by simpa [PTX.next, setReg] using hflt) (by simp [PTX.next, setReg, d2, d3, h3]) rfl rfl
  refine ⟨_, .head e1 (.single e2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [PTX.next, setReg]
  · simpa [PTX.next, setReg] using hflt
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    obtain ⟨x0', x1', x2', x3'⟩ := hx
    simp [PTX.next, setReg, x0', x1', x2', x3']
  · simp [PTX.next, setReg, n01]
  · simp [PTX.next, setReg]
  · simp [PTX.next, setReg, Ne.symm n02, Ne.symm n12, n23]
  · simp [PTX.next, setReg, Ne.symm n03, Ne.symm n13]

private theorem de_fst_ok : ∀ (st : Fin 2) (j : Fin 16),
    let b := fldPc st j
    let f1 := Site.pc (.fst st j 1)
    let q := if j.val < 4 then b + 14 else b + 13
    de_fstOk (b + 12) = true ∧ de_fstOk f1 = true ∧
    de_unpackOk q (de_ss f1 2) (de_ss f1 3) (de_sd (b + 9)) = true ∧
    de_unpackOk (q + 1) (de_ss f1 0) (de_ss f1 1) (de_sd (b + 8)) = true ∧
    q + 2 = f1 ∧ stopAtPc f1 = true ∧ 7746 ≤ b ∧
    [de_ss f1 0, de_ss f1 1, de_ss f1 2, de_ss f1 3].Nodup ∧
    de_sd (b + 8) ∉ [de_ss f1 2, de_ss f1 3] ∧
    (∀ x ∈ de_kp st, x ∉ [de_ss f1 0, de_ss f1 1, de_ss f1 2, de_ss f1 3]) ∧
    (j.val < 4 → [b + 13].all (splitStepOk (de_sd (b + 8) :: de_sd (b + 9) :: de_kp st)
      [b + 14, b + 13]) = true) ∧
    (sAt (b + 8)).isSome ∧ (sAt (b + 9)).isSome ∧ (sAt f1).isSome := by
  decide +kernel

private abbrev de_tailPcs (st : Fin 2) (j : Fin 16) : List Nat :=
  List.range' (Site.pc (.fst st j 1) + 1)
    ((if j.val = 15 then Site.pc (.fence st) else fldPc st (j + 1)) - (Site.pc (.fst st j 1) + 1))

private theorem de_tail_ok : ∀ (st : Fin 2) (j : Fin 16),
    (de_tailPcs st j).all (closedStepOk (de_tailPcs st j) (de_kp st)) = true ∧
    ((de_tailPcs st j).contains (Site.pc (.fst st j 1) + 1) ||
      stopAtPc (Site.pc (.fst st j 1) + 1)) = true := by
  decide +kernel

private theorem dataStep_fst {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (st : Fin 2) (j : Fin 16) (h : Fin 2) (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fst st j h, v, k⟩ := by
  intro t e u d' ins ht hi hc hf hn
  obtain ⟨cf0, cf1, cu1, cu2, hq2, hstop1, hge, hnd, hd8, hkp, hsplit, hs8, hs9, hsf1⟩ :=
    de_fst_ok st j
  have hfst : de_fstOk (Site.pc (.fst st j h)) = true := by
    fin_cases h
    · simpa [Site.pc] using cf0
    · exact cf1
  obtain ⟨a, bb, bw, hca, hr, hl, hb, hk', hs', hlen⟩ := de_fst_code hfst
  obtain rfl := Option.some.inj (hc.symm.trans hca)
  have hu : u = afterStore t a.srcs := by
    simp only [eventTmpl] at hf
    rw [memTmpl_direct_weakStore hr hl hb hk' hs'] at hf
    exact de_store_u hf
  have hsub : t.sub = k.val := ht.1.2.1
  have hpc : t.pc = Site.pc (.fst st j h) := ht.1.1
  have hflt : t.fault = none := ht.1.2.2.2.1
  by_cases hk3 : k.val < 3
  · have hd' : d' = ⟨.fst st j h, v, k + 1⟩ := by
      simp [Data.code, succ, hk3] at hn
      exact hn.symm
    subst hd'
    have hu' : u = { t with sub := t.sub + 1 } := by
      rw [hu]; simp [afterStore, hlen, hsub]; omega
    have hS : Stops kernel Assumptions.all L g u :=
      stops_of_site (by rw [hu', ← hca, hpc]) (by rw [hu']; exact hflt) rfl
        (by simp [Op.isLocal, hk'])
    exact .inl (SiteMachine.Over.DataStep.of_run .refl hS
      (de_at_regs (d := ⟨.fst st j h, v, k + 1⟩) (by rw [hu']) ht.2))
  · have hk3' : k.val = 3 := by omega
    have hu' : u = { t with pc := t.pc + 1, sub := 0 } := by
      rw [hu]; simp [afterStore, hlen, hsub, hk3']
    obtain ⟨hbase, hrp, h89⟩ := de_fst_get ht.2
    by_cases hh : h.val = 0
    · have hh0 : h = 0 := Fin.ext hh
      subst hh0
      have hd' : d' = D.mk' (.fst st j 1) v := by
        simp [Data.code, succ, hk3] at hn
        exact hn.symm
      subst hd'
      rcases de_land hp hg ht hi hca hf hn with ⟨t2, hrun, hS, hat2⟩ | hdead
      · obtain ⟨h8, h9⟩ := h89 rfl
        rw [de_sd_eq hs8] at h8
        rw [de_sd_eq hs9] at h9
        rw [de_rp_eq] at hrp
        have hupc : u.pc = fldPc st j + 13 := by
          rw [hu', hpc]; simp [Site.pc]
        obtain ⟨w, hw1, hw2, hwpc, hwf, hwk⟩ : ∃ w,
            Relation.ReflTransGen (Tau kernel Assumptions.all L g) u w ∧
            Relation.ReflTransGen (Tau kernel Assumptions.all L g) w t2 ∧
            w.pc = (if j.val < 4 then fldPc st j + 14 else fldPc st j + 13) ∧
            w.fault = none ∧
            ∀ r ∈ de_sd (fldPc st j + 8) :: de_sd (fldPc st j + 9) :: de_kp st,
              w.regs r = u.regs r := by
          by_cases hj : j.val < 4
          · have h2pc : t2.pc = Site.pc (.fst st j 1) := hat2.1
            obtain ⟨w, hw1, hw2, hwpc, hwf, hwk⟩ := rtg_split_closed (hsplit hj)
              (by simp [hupc]) (by simp [h2pc, Site.pc, fstGap, hj])
              (by rw [hu']; exact hflt) hrun
            exact ⟨w, hw1, hw2, by simp [hwpc, hj], hwf, hwk⟩
          · exact ⟨u, .refl, hrun, by simp [hupc, hj], by rw [hu']; exact hflt,
              fun _ _ => rfl⟩
        obtain ⟨w2, hrun2, hpc2, hf2, hfr2, hx0, hx1, hx2, hx3⟩ :=
          de_unpack2_run (L := L) (g := g) hwpc (by split <;> omega) hwf
            (de_unpack_code cu1) (de_unpack_code cu2)
            (by rw [hwk _ (by simp), hu']; exact h9)
            (by rw [hwk _ (by simp), hu']; exact h8) hnd hd8
        obtain ⟨-, ins2, hc2, hg2, hl2⟩ := stopAtPc_spec hstop1
        have hS2 : Stops kernel Assumptions.all L g w2 :=
          stops_of_site (by rw [hpc2, hq2]; exact hc2) hf2 hg2 hl2
        obtain rfl := stop_unique hw2 hrun2 hS hS2
        have hkeep : ∀ x ∈ de_kp st, t2.regs x = t.regs x := fun x hx => by
          rw [hfr2 x (hkp x hx), hwk x (by simp [hx]), hu']
        refine .inl (SiteMachine.Over.DataStep.of_run hrun hS
          (de_fst1_at (de_base_frame hbase hkeep) ?_ ?_))
        · rw [de_rp_eq, hkeep _ (by simp)]; exact hrp
        · intro i
          rw [de_ss_eq _ hsf1]
          fin_cases i
          · exact hx0
          · exact hx1
          · exact hx2
          · exact hx3
      · exact .inr hdead
    · have hh1 : h = 1 := by omega
      subst hh1
      obtain ⟨hcl, hst⟩ := de_tail_ok st j
      have hupc : u.pc = Site.pc (.fst st j 1) + 1 := by rw [hu', hpc]
      have hin : (de_tailPcs st j).contains u.pc = true ∨
          (7746 ≤ u.pc ∧ ∃ ins, kernel.code[u.pc]? = some ins ∧ ins.guard = none ∧
            ins.op.isLocal = false) := by
        rw [hupc]
        rcases Bool.or_eq_true_iff.mp hst with h1 | h1
        · exact .inl h1
        · exact .inr (stopAtPc_spec h1)
      refine .inl fun t' hl _ => ?_
      have hkeep : ∀ x ∈ de_kp st, t'.regs x = t.regs x := fun x hx => by
        rw [rtg_preserves_closed hcl hin hl x hx, hu']
      by_cases hj : j.val = 15
      · have hd' : d' = D.mk' (.fence st) v := by
          simp [Data.code, succ, hk3, hj] at hn
          exact hn.symm
        subst hd'
        exact de_fence_at (de_base_frame hbase hkeep)
      · have hd' : d' = D.mk' (.fld st (j + 1)) v := by
          simp [Data.code, succ, hk3, hj] at hn
          exact hn.symm
        subst hd'
        refine de_fld_at (de_base_frame hbase hkeep) ?_
        rw [hkeep _ (by simp [de_rp_eq])]; exact hrp

/-! ### Worker F helpers -/

/-- Any continuing weak 32-bit load writes `afterLoad t [d] bs`. -/
private theorem df_fires_load32_cont {L : Launch} {g pc b bw d : Nat} {sp : Space}
    {t u : TState} {a : MemAccess} {e : Event}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = false) (hd : a.regs = [d])
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    ∃ acc bs, e = ⟨pc, .rd acc bs⟩ ∧ u = afterLoad t [d] bs := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakLoad hr hs hb hk hsem, hnc, hd] at hf
  simp only [loadTmpl, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hf
  cases heff : effAddr L g t sp b a.addr.off with
  | error f => simp only [heff, Fires] at hf; cases hf.2
  | ok loc =>
    simp only [heff] at hf
    cases ha : elemAcc loc (a.elem.width / 8) ([d] : List Nat).length t.sub with
    | error f => simp only [ha, Fires] at hf; cases hf.2
    | ok acc =>
      simp only [ha, Fires] at hf
      obtain ⟨bs, -, he, ho⟩ := hf
      exact ⟨acc, bs, he, Option.some.inj ho⟩

/-- Any continuing weak store lands at `afterStore t a.srcs`. -/
private theorem df_fires_store_cont {L : Launch} {g pc b bw : Nat} {sp : Space} {t u : TState}
    {a : MemAccess} {e : Event}
    (hr : a.rule = some .threadAccess) (hs : a.locSpace? = some sp)
    (hb : a.addr.base = .reg b bw) (hk : a.kind = .store) (hsem : a.sem = .weak)
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mem a)) e (some u)) :
    u = afterStore t a.srcs := by
  simp only [eventTmpl] at hf
  rw [memTmpl_direct_weakStore hr hs hb hk hsem] at hf
  simp only [storeTmpl, bind, Except.bind] at hf
  cases heff : effAddr L g t sp b a.addr.off with
  | error f => simp [heff, Fires] at hf
  | ok loc =>
    simp only [heff] at hf
    cases ha : elemAcc loc (a.elem.width / 8) a.srcs.length t.sub with
    | error f => simp [ha, Fires] at hf
    | ok acc =>
      simp only [ha] at hf
      cases hs' : a.srcs[t.sub]? with
      | none => simp [hs', Fires] at hf
      | some opnd =>
        simp only [hs'] at hf
        cases hrv : readValue L g t a.elem.width opnd with
        | error f => simp [hrv, Fires] at hf
        | ok rv =>
          simp only [hrv] at hf
          cases hsv : storeValue a.elem.width rv with
          | error f => simp [hsv, Fires] at hf
          | ok v => simp only [hsv, Fires] at hf; exact Option.some.inj hf.2

private theorem df_all_clusterScopeMbar (pc : Nat) :
    Assumptions.all.any (·.clusterScopeMbar pc) = false := by
  simp [Assumptions.all, Assumptions.numeric, Assumptions.synchronization, Assumptions.idealArith,
    Assumptions.approx, Assumptions.lg2, Assumptions.bf16Convert, Assumptions.swExp2,
    Assumptions.pollAgree, Assumptions.commitOrder, Assumptions.tcLdDataflow,
    Assumptions.delayedTmem, Assumptions.inputReadOnly, Assumption.segmentExact,
    Assumption.pollAgreeAt, Assumption.commitOrderAt, Assumption.tcLdDataflowAt]

private theorem df_fires_ofExec_cont {pc : Nat} {r : Exec Tmpl} {e : Event} {u : TState}
    (hf : Fires pc (ofExec r) e (some u)) : ∃ m, r = .ok m ∧ Fires pc m e (some u) := by
  cases r with
  | error f => simp [ofExec, Fires] at hf
  | ok m => exact ⟨m, rfl, hf⟩

/-- Any continuing CTA-local `mbarArrive` lands at `PTX.next (mbarStateDest t stDst)`. -/
private theorem df_fires_mbarArrive_cont {L : Launch} {g pc r : Nat} {off : Int}
    {tx cnt : Opnd} {rel : Bool} {sc : MbarScope} {stDst : Option Nat}
    {t u : TState} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive r off tx cnt false rel sc stDst)) e (some u)) :
    u = PTX.next (mbarStateDest t stDst) := by
  simp only [eventTmpl, tmaTmpl, Bool.false_eq_true, ↓reduceIte, widenMbarScope,
    df_all_clusterScopeMbar] at hf
  obtain ⟨m, hm, hfm⟩ := df_fires_ofExec_cont hf
  simp only [bind, Except.bind, pure, Except.pure] at hm
  cases hloc : mbarLoc L g t r off with
  | error f => simp [hloc] at hm
  | ok l =>
    simp only [hloc] at hm
    cases htx : readBits L g t 32 tx with
    | error f => simp [htx] at hm
    | ok txv =>
      simp only [htx] at hm
      cases hc : readBits L g t 32 cnt with
      | error f => simp [hc] at hm
      | ok cv =>
        simp only [hc, Except.ok.injEq] at hm; subst hm
        exact Option.some.inj hfm.2

private theorem df_afterStore_one {t : TState} {s : Opnd} (hk : t.sub = 0) :
    afterStore t [s] = { PTX.next t with sub := 0 } := by
  simp only [afterStore, List.length_singleton, hk]; rfl

private theorem df_mbar_regs {t : TState} {d r : Nat} (h : r ≠ d) :
    (PTX.next (mbarStateDest t (some d))).regs r = t.regs r := by
  show (mbarStateDest t (some d)).regs r = t.regs r
  exact Function.update_of_ne h none t.regs

/-! ### Assembly: data steps in the draft form, stop obligation -/

/-- A draft-form data step (with the successor's control predicate) is an `Over.DataStep`. -/
private theorem df_dataStep {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) {d : D}
    (h : ∀ t e u d' t' ins, Data.AtD p L g d t → (Data.code p L g).inv d →
      kernel.code[d.site.pc]? = some ins →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      (Data.code p L g).next d e = some (some d') →
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Control.AtD p L g (Control.erase d') t' → DataAt p L g d' t') :
    DataStepL (Data.code p L g) (DataAt p L g) d := by
  intro t e u d' ins ht hi hc hf hn
  have hx := (Data.erases p L g).next hn
  rcases (Control.stepAtL hp hg (Control.erase d)).step ins ht.1 hi hc hf with
    (hy | ⟨c', t', hy, hl, hgc⟩) | ⟨hy, -⟩
  · rw [hx] at hy; cases hy
  · rw [hx] at hy; cases hy
    have hs1 : Stops kernel Assumptions.all L g t' :=
      ⟨_, SiteMachine.out_eq_steps (Control.stepAt hp hg) hgc.good⟩
    rcases hgc with ⟨ha, -⟩ | hub
    · refine .inl fun t'' hl' hs' => ?_
      rw [stop_unique hl' hl hs' hs1]
      exact h t e u d' t' ins ht hi hc hf hn hl ha
    · exact .inr ⟨t', hl, hub⟩
  · rw [hx] at hy; cases hy

/-- Sites whose data predicate is trivial. -/
private def df_triv : Site → Bool
  | .rvote _ | .rld _ _ | .rldw _ _ | .rst _ _ | .fmax _ | .farr _ | .fw _ _ | .fld _ _
  | .fwl _ _ | .fst _ _ _ | .fence _ | .fdone _ _ | .fbar 1 | .fsum 1 | .lse _ => false
  | _ => true

/-- Sites whose data predicate is trivial and whose successors' data predicates are too. -/
private def df_ctl : Site → Bool
  | .setmax | .bar1 | .arr _ | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _
  | .tiles _ | .q0 | .q1 | .uk | .nb _ | .free | .rbar _ | .rwait _ | .rarr _ _ | .farr0
  | .wend _ | .barEnd _ | .exit _ => true
  | _ => false

private theorem df_triv_at {p : Params} {L : Launch} {g : Nat} {s : Site} {v : V} {k : Fin 4}
    {t : TState} (h : df_triv s = true) : DataAt p L g ⟨s, v, k⟩ t := by
  cases s with
  | fbar st => fin_cases st <;> trivial
  | fsum st => fin_cases st <;> trivial
  | _ => trivial

set_option hygiene false in
local macro "df_succ" : tactic => `(tactic| (
  simp only [succ, word32, afterTiles, afterTotal, loopHead, scanExit, passStart, enterRounds,
    roundEnd, scAt, D.ite, D.mk'] at hn
  repeat' split at hn
  all_goals (simp only [Option.some.injEq, Option.map_some, Option.map_none, reduceCtorEq,
    Option.some_ne_none] at hn)
  all_goals (try subst hn)
  all_goals (try rfl)))

private theorem df_succ_setmax {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D}
    (hn : succ p L g ⟨.setmax, v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_bar1 {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D}
    (hn : succ p L g ⟨.bar1, v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_arr {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {a : Fin 2}
    (hn : succ p L g ⟨(.arr a), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  fin_cases a <;> df_succ

private theorem df_succ_word {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {q : Epilogue.Scan}
    (hn : succ p L g ⟨(.word q), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_down {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {q : Epilogue.Scan}
    (hn : succ p L g ⟨(.down q), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_up {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {q : Epilogue.Scan} {j : Fin 5}
    (hn : succ p L g ⟨(.up q j), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_total {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {q : Epilogue.Scan}
    (hn : succ p L g ⟨(.total q), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_vote {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {l : Bool}
    (hn : succ p L g ⟨(.vote l), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_pre {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {l : Bool}
    (hn : succ p L g ⟨(.pre l), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_tiles {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {l : Bool}
    (hn : succ p L g ⟨(.tiles l), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_q0 {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D}
    (hn : succ p L g ⟨.q0, v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_q1 {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D}
    (hn : succ p L g ⟨.q1, v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_uk {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D}
    (hn : succ p L g ⟨.uk, v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_nb {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {a : Fin 2}
    (hn : succ p L g ⟨(.nb a), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  fin_cases a <;> df_succ

private theorem df_succ_free {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D}
    (hn : succ p L g ⟨.free, v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_rbar {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {a : Fin 2}
    (hn : succ p L g ⟨(.rbar a), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_rwait {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {a : Fin 2}
    (hn : succ p L g ⟨(.rwait a), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_rarr {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {a : Fin 2} {b : Fin 2}
    (hn : succ p L g ⟨(.rarr a b), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  fin_cases a <;> fin_cases b <;> df_succ

private theorem df_succ_farr0 {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D}
    (hn : succ p L g ⟨.farr0, v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_wend {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {l : Bool}
    (hn : succ p L g ⟨(.wend l), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_barEnd {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {l : Bool}
    (hn : succ p L g ⟨(.barEnd l), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ

private theorem df_succ_exit {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {d' : D} {l : Bool}
    (hn : succ p L g ⟨(.exit l), v, k⟩ e = some (some d')) : df_triv d'.site = true := by
  df_succ
private theorem df_ctl_succ {p : Params} {L : Launch} {g : Nat} {s : Site} {v : V} {k : Fin 4}
    {e : Event} {d' : D} (hs : df_ctl s = true) (hn : succ p L g ⟨s, v, k⟩ e = some (some d')) :
    df_triv d'.site = true := by
  cases s with
  | setmax => exact df_succ_setmax hn
  | bar1 => exact df_succ_bar1 hn
  | arr a => exact df_succ_arr hn
  | word q => exact df_succ_word hn
  | down q => exact df_succ_down hn
  | up q j => exact df_succ_up hn
  | total q => exact df_succ_total hn
  | vote l => exact df_succ_vote hn
  | pre l => exact df_succ_pre hn
  | tiles l => exact df_succ_tiles hn
  | q0 => exact df_succ_q0 hn
  | q1 => exact df_succ_q1 hn
  | uk => exact df_succ_uk hn
  | nb a => exact df_succ_nb hn
  | free => exact df_succ_free hn
  | rbar a => exact df_succ_rbar hn
  | rwait a => exact df_succ_rwait hn
  | rarr a b => exact df_succ_rarr hn
  | farr0 => exact df_succ_farr0 hn
  | wend l => exact df_succ_wend hn
  | barEnd l => exact df_succ_barEnd hn
  | exit l => exact df_succ_exit hn
  | _ => simp [df_ctl] at hs

private theorem df_word32_none {v : Value} {f : BitVec 64 → D} :
    word32 v f = none ↔ False := by
  unfold word32; split <;> simp

set_option hygiene false in
local macro "df_close" : tactic => `(tactic| (
  simp only [succ] at hn
  try simp only [Control.succ, Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
  first
  | rfl
  | cases hn
  | (split at hn <;> (try split at hn) <;> (try split at hn) <;> (try split at hn) <;>
      simp_all [df_word32_none])))

set_option hygiene false in
local macro "df_close_t" : tactic => `(tactic| (
  simp only [succ] at hn
  try simp only [Control.succ, Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
  first
  | rfl
  | cases hn
  | (split at hn <;> (try split at hn) <;> (try split at hn) <;> (try split at hn) <;>
      simp_all [df_word32_none, afterTiles])))

private theorem df_none_setmax {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event}
    (hn : succ p L g ⟨.setmax, v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨.setmax, v, k⟩) e = none := by
  df_close

private theorem df_none_bar1 {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event}
    (hn : succ p L g ⟨.bar1, v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨.bar1, v, k⟩) e = none := by
  df_close

private theorem df_none_arr {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2}
    (hn : succ p L g ⟨(.arr a), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.arr a), v, k⟩) e = none := by
  df_close

private theorem df_none_word {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {q : Epilogue.Scan}
    (hn : succ p L g ⟨(.word q), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.word q), v, k⟩) e = none := by
  df_close

private theorem df_none_down {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {q : Epilogue.Scan}
    (hn : succ p L g ⟨(.down q), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.down q), v, k⟩) e = none := by
  df_close

private theorem df_none_up {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {q : Epilogue.Scan} {j : Fin 5}
    (hn : succ p L g ⟨(.up q j), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.up q j), v, k⟩) e = none := by
  df_close

private theorem df_none_total {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {q : Epilogue.Scan}
    (hn : succ p L g ⟨(.total q), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.total q), v, k⟩) e = none := by
  df_close

private theorem df_none_vote {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {l : Bool}
    (hn : succ p L g ⟨(.vote l), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.vote l), v, k⟩) e = none := by
  df_close

private theorem df_none_pre {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {l : Bool}
    (hn : succ p L g ⟨(.pre l), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.pre l), v, k⟩) e = none := by
  df_close

private theorem df_none_tiles {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {l : Bool}
    (hn : succ p L g ⟨(.tiles l), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.tiles l), v, k⟩) e = none := by
  df_close_t

private theorem df_none_q0 {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event}
    (hn : succ p L g ⟨.q0, v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨.q0, v, k⟩) e = none := by
  df_close

private theorem df_none_q1 {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event}
    (hn : succ p L g ⟨.q1, v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨.q1, v, k⟩) e = none := by
  df_close

private theorem df_none_uk {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event}
    (hn : succ p L g ⟨.uk, v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨.uk, v, k⟩) e = none := by
  df_close

private theorem df_none_nb {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2}
    (hn : succ p L g ⟨(.nb a), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.nb a), v, k⟩) e = none := by
  df_close

private theorem df_none_free {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event}
    (hn : succ p L g ⟨.free, v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨.free, v, k⟩) e = none := by
  df_close

private theorem df_none_rbar {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2}
    (hn : succ p L g ⟨(.rbar a), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.rbar a), v, k⟩) e = none := by
  df_close

private theorem df_none_rvote {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2}
    (hn : succ p L g ⟨(.rvote a), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.rvote a), v, k⟩) e = none := by
  df_close

private theorem df_none_rld {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2} {c : Fin 8}
    (hn : succ p L g ⟨(.rld a c), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.rld a c), v, k⟩) e = none := by
  df_close

private theorem df_none_rldw {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2} {c : Fin 8}
    (hn : succ p L g ⟨(.rldw a c), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.rldw a c), v, k⟩) e = none := by
  df_close

private theorem df_none_rst {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2} {c : Fin 8}
    (hn : succ p L g ⟨(.rst a c), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.rst a c), v, k⟩) e = none := by
  df_close

private theorem df_none_rwait {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2}
    (hn : succ p L g ⟨(.rwait a), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.rwait a), v, k⟩) e = none := by
  df_close

private theorem df_none_rarr {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2} {b : Fin 2}
    (hn : succ p L g ⟨(.rarr a b), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.rarr a b), v, k⟩) e = none := by
  df_close

private theorem df_none_farr0 {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event}
    (hn : succ p L g ⟨.farr0, v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨.farr0, v, k⟩) e = none := by
  df_close

private theorem df_none_fbar {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2}
    (hn : succ p L g ⟨(.fbar a), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.fbar a), v, k⟩) e = none := by
  df_close

private theorem df_none_farr {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2}
    (hn : succ p L g ⟨(.farr a), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.farr a), v, k⟩) e = none := by
  df_close

private theorem df_none_fw {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2} {b : Fin 2}
    (hn : succ p L g ⟨(.fw a b), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.fw a b), v, k⟩) e = none := by
  df_close

private theorem df_none_fld {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2} {c : Fin 16}
    (hn : succ p L g ⟨(.fld a c), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.fld a c), v, k⟩) e = none := by
  df_close

private theorem df_none_fwl {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2} {c : Fin 16}
    (hn : succ p L g ⟨(.fwl a c), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.fwl a c), v, k⟩) e = none := by
  df_close

private theorem df_none_fst {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2} {c : Fin 16} {b : Fin 2}
    (hn : succ p L g ⟨(.fst a c b), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.fst a c b), v, k⟩) e = none := by
  df_close

private theorem df_none_fence {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2}
    (hn : succ p L g ⟨(.fence a), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.fence a), v, k⟩) e = none := by
  df_close

private theorem df_none_fdone {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2} {b : Fin 2}
    (hn : succ p L g ⟨(.fdone a b), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.fdone a b), v, k⟩) e = none := by
  df_close

private theorem df_none_lse {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {a : Fin 2}
    (hn : succ p L g ⟨(.lse a), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.lse a), v, k⟩) e = none := by
  df_close

private theorem df_none_wend {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {l : Bool}
    (hn : succ p L g ⟨(.wend l), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.wend l), v, k⟩) e = none := by
  df_close

private theorem df_none_barEnd {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {l : Bool}
    (hn : succ p L g ⟨(.barEnd l), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.barEnd l), v, k⟩) e = none := by
  df_close

private theorem df_none_exit {p : Params} {L : Launch} {g : Nat} {v : V} {k : Fin 4}
    {e : Event} {l : Bool}
    (_hn : succ p L g ⟨(.exit l), v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨(.exit l), v, k⟩) e = none := by
  rfl
/-- The sites whose stop is a value-reading load fault. -/
private def df_load : Site → Bool
  | .rscale _ | .fsum _ | .fmax _ => true
  | _ => false

/-- Away from the value-reading loads, a stopped data state is a stopped control state. -/
private theorem df_none {p : Params} {L : Launch} {g : Nat} {s : Site} {v : V} {k : Fin 4}
    {e : Event} (hs : df_load s = false) (hn : succ p L g ⟨s, v, k⟩ e = none) :
    Control.succ p L g (Control.erase ⟨s, v, k⟩) e = none := by
  cases s with
  | setmax => exact df_none_setmax hn
  | bar1 => exact df_none_bar1 hn
  | arr a => exact df_none_arr hn
  | word q => exact df_none_word hn
  | down q => exact df_none_down hn
  | up q j => exact df_none_up hn
  | total q => exact df_none_total hn
  | vote l => exact df_none_vote hn
  | pre l => exact df_none_pre hn
  | tiles l => exact df_none_tiles hn
  | q0 => exact df_none_q0 hn
  | q1 => exact df_none_q1 hn
  | uk => exact df_none_uk hn
  | nb a => exact df_none_nb hn
  | free => exact df_none_free hn
  | rbar a => exact df_none_rbar hn
  | rvote a => exact df_none_rvote hn
  | rld a c => exact df_none_rld hn
  | rldw a c => exact df_none_rldw hn
  | rst a c => exact df_none_rst hn
  | rwait a => exact df_none_rwait hn
  | rarr a b => exact df_none_rarr hn
  | farr0 => exact df_none_farr0 hn
  | fbar a => exact df_none_fbar hn
  | farr a => exact df_none_farr hn
  | fw a b => exact df_none_fw hn
  | fld a c => exact df_none_fld hn
  | fwl a c => exact df_none_fwl hn
  | fst a c b => exact df_none_fst hn
  | fence a => exact df_none_fence hn
  | fdone a b => exact df_none_fdone hn
  | lse a => exact df_none_lse hn
  | wend l => exact df_none_wend hn
  | barEnd l => exact df_none_barEnd hn
  | exit l => exact df_none_exit hn
  | _ => simp [df_load] at hs

/-! ### Worker F sites: `fence`, `fdone`, `lse` -/

/-- The assisted form of a data step: the successor's control predicate is given. -/
private abbrev df_Step (p : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  ∀ t e u d' t' ins, Data.AtD p L g d t → (Data.code p L g).inv d →
    kernel.code[d.site.pc]? = some ins →
    Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
    (Data.code p L g).next d e = some (some d') →
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
    Control.AtD p L g (Control.erase d') t' → DataAt p L g d' t'

/-- Row-0 final registers. -/
private abbrev df_F0 (v : V) (t : TState) : Prop :=
  t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
  t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
  t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ)))

/-- Row-1 final registers. -/
private abbrev df_F1 (v : V) (t : TState) : Prop :=
  t.regs (fSumRegAt 1) = some (fv v.rs1) ∧ t.regs (fMaxRegAt 1) = some (mxVal v.rm1)

private theorem df_F0_frame {v : V} {t u : TState}
    (h : ∀ r ∈ ([6512, 6513, 739] : List Nat), u.regs r = t.regs r) (ht : df_F0 v t) :
    df_F0 v u := by
  simp only [df_F0, fSumReg_eq.1, fMaxReg_eq.1, fNePred_eq.1] at ht ⊢
  obtain ⟨h1, h2, h3⟩ := ht
  exact ⟨(h _ (by simp)).trans h1, (h _ (by simp)).trans h2, (h _ (by simp)).trans h3⟩

private theorem df_F1_frame {v : V} {t u : TState}
    (h : ∀ r ∈ ([1653, 1654] : List Nat), u.regs r = t.regs r) (ht : df_F1 v t) :
    df_F1 v u := by
  simp only [df_F1, fSumReg_eq.2, fMaxReg_eq.2] at ht ⊢
  obtain ⟨h1, h2⟩ := ht
  exact ⟨(h _ (by simp)).trans h1, (h _ (by simp)).trans h2⟩

private theorem df_mbar_keep {t : TState} {d : Nat} {keep : List Nat}
    (h : keep.all (fun r => r != d) = true) :
    ∀ r ∈ keep, (PTX.next (mbarStateDest t (some d))).regs r = t.regs r := by
  intro r hr
  exact df_mbar_regs (by have := List.all_eq_true.mp h r hr; simpa using this)

private theorem dataStep_fence {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (st : Fin 2) (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fence st, v, k⟩ := by
  refine df_dataStep hp hg ?_
  intro t e u d' t' ins ht hi hc hf hn hrt _
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  fin_cases st
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_fence_3)
    simp only [eventTmpl, Fires] at hf
    obtain ⟨_, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
    obtain rfl := (Option.some.inj (Option.some.inj hn)).symm
    have hpc : t.pc = 8758 := ht.1.1
    obtain rfl := rtg_eq_of_stop_pc (by show stopAtPc (t.pc + 1) = true; rw [hpc]; decide +kernel)
      hrt
    exact ht.2
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_fence_4)
    simp only [eventTmpl, Fires] at hf
    obtain ⟨_, hu⟩ := hf; obtain rfl := Option.some.inj hu.symm
    obtain rfl := (Option.some.inj (Option.some.inj hn)).symm
    have hpc : t.pc = 9054 := ht.1.1
    obtain rfl := rtg_eq_of_stop_pc (by show stopAtPc (t.pc + 1) = true; rw [hpc]; decide +kernel)
      hrt
    exact ht.2

/-- From pc 9074 (row-1 LSE) to the row-1 store at 9082. -/
private theorem df_lse1_tail {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {s t' : TState} {v : V} (hpc : s.pc = 9074) (hf : s.fault = none) (hrs : 0 ≤ v.rs1)
    (h1 : df_F1 v s) (hsc : s.regs 7134 = some (w32 (paramW p.scaleLog2Bits)))
    (hrt : Relation.ReflTransGen (Tau kernel Assumptions.all L g) s t') (hpc' : t'.pc = 9082) :
    t'.regs (dstRegAt 9078) = some (lseSel p v.rs1 v.rm1) := by
  simp only [df_F1, fSumReg_eq.2, fMaxReg_eq.2] at h1
  obtain ⟨hsum, hmax⟩ := h1
  have hstop : stopAtPc t'.pc = true := by rw [hpc']; decide +kernel
  have hst := tau_setp_f32_ne_zero (L := L) (g := g) (d := 742) (by omega)
    (by rw [hpc]; exact sAt_kernel rfl) hf hsum
  have hrt75 := rtg_after_single hstop hst hrt
  obtain ⟨t79, hrt79, hpc79, -, hsel, -⟩ := tau_lse_seq hp
    (t := PTX.next (setReg s 742 (.pred (Assumption.erealCompare .ne (v.rs1 : EReal) (0 : ℝ)))))
    (dLg := 7078) (dFma := 7079) (dMul := 7080) (dSel := 1656) (rSum := 1653) (rMax := 1654)
    (rPred := 742) (rs := v.rs1) (rm := v.rm1)
    (.inr (by simp [PTX.next, setReg, hpc])) hf hrs
    (by simp only [PTX.next, setReg, hpc]; exact sAt_kernel rfl)
    (by simp only [PTX.next, setReg, hpc]; exact sAt_kernel rfl)
    (by simp only [PTX.next, setReg, hpc]; exact sAt_kernel rfl)
    (by simp only [PTX.next, setReg, hpc]; exact sAt_kernel rfl)
    (by simp [PTX.next, setReg_regs_ne, hsum])
    (by simp [PTX.next, setReg_regs_ne, hmax])
    (by simp [PTX.next, setReg_regs_ne, hsc])
    (by simp [PTX.next, setReg]) ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
  have hrt' := rtg_after_prefix hstop hrt79 hrt75
  have hpres := rtg_preserves_closed
    (pcs := [9079, 9080, 9081, 9083, 9084, 9085, 9086, 9087, 9088]) (keep := [1656])
    (by decide +kernel) (.inl (by rw [hpc79]; simp [PTX.next, setReg, hpc])) hrt'
  rw [lseReg_eq.2, hpres 1656 (by simp)]
  exact hsel

/-- From pc 9057 to the row-1 LSE entry 9074, when the run ends at the row-1 store. -/
private theorem df_to9074 {L : Launch} {g : Nat} {u t' : TState} {v : V} {sc : Value}
    (hpc : u.pc = 9057) (hf : u.fault = none) (h1 : df_F1 v u) (hsc : u.regs 7134 = some sc)
    (hrt : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') (hpc' : t'.pc = 9082) :
    ∃ s, Relation.ReflTransGen (Tau kernel Assumptions.all L g) s t' ∧ s.pc = 9074 ∧
      s.fault = none ∧ df_F1 v s ∧ s.regs 7134 = some sc := by
  obtain ⟨s, -, hrs, hspc, hsf, hreg⟩ := rtg_split_closed (midPc := 9074)
    (pcs := [9057, 9058, 9059, 9060, 9061, 9062, 9063, 9064, 9065, 9066, 9067, 9068, 9069,
      9070, 9071, 9072, 9073]) (keep := [1653, 1654, 7134]) (by decide +kernel)
    (by rw [hpc]; decide) (by rw [hpc']; decide) hf hrt
  exact ⟨s, hrs, hspc, hsf, df_F1_frame (fun r hr => hreg r
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega)) h1,
    (hreg 7134 (by simp)).trans hsc⟩

/-- From pc 9057 to the row-0 store at 9073. -/
private theorem df_lse0_path {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u t' : TState} {v : V} (hpc : u.pc = 9057) (hf : u.fault = none) (hrs : 0 ≤ v.rs0)
    (h0 : df_F0 v u) (h1 : df_F1 v u)
    (hsc : u.regs 7134 = some (w32 (paramW p.scaleLog2Bits)))
    (hrt : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t') (hpc' : t'.pc = 9073) :
    t'.regs (dstRegAt 9064) = some (lseSel p v.rs0 v.rm0) ∧ df_F1 v t' := by
  have hstop : stopAtPc t'.pc = true := by rw [hpc']; decide +kernel
  obtain ⟨s, hus, hst, hspc, hsf, hreg⟩ := rtg_split_closed (midPc := 9061)
    (pcs := [9057, 9058, 9059, 9060]) (keep := [6512, 6513, 739, 1653, 1654, 7134])
    (by decide +kernel) (by rw [hpc]; decide) (by rw [hpc']; decide) hf hrt
  have h0s := df_F0_frame (fun r hr => hreg r
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega)) h0
  have h1s := df_F1_frame (fun r hr => hreg r
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega)) h1
  simp only [df_F0, fSumReg_eq.1, fMaxReg_eq.1, fNePred_eq.1] at h0s
  obtain ⟨hsum, hmax, hpr⟩ := h0s
  obtain ⟨t65, hrt65, hpc65, -, hsel, hfr⟩ := tau_lse_seq hp (t := s)
    (dLg := 7074) (dFma := 7075) (dMul := 7076) (dSel := 1655) (rSum := 6512) (rMax := 6513)
    (rPred := 739) (rs := v.rs0) (rm := v.rm0)
    (.inl hspc) hsf hrs
    (by rw [hspc]; exact sAt_kernel rfl)
    (by rw [hspc]; exact sAt_kernel rfl)
    (by rw [hspc]; exact sAt_kernel rfl)
    (by rw [hspc]; exact sAt_kernel rfl)
    hsum hmax ((hreg 7134 (by simp)).trans hsc) hpr ⟨by decide, by decide, by decide⟩
    (by decide) (by decide)
  have hrt' := rtg_after_prefix hstop hrt65 hst
  have hpres := rtg_preserves_closed (pcs := [9065, 9066, 9067, 9068, 9069, 9070, 9071, 9072,
      9074, 9075, 9076, 9077, 9078, 9079, 9080, 9081, 9083, 9084, 9085, 9086, 9087, 9088])
    (keep := [1655, 1653, 1654])
    (by decide +kernel) (.inl (by rw [hpc65, hspc]; decide)) hrt'
  refine ⟨?_, df_F1_frame (fun r hr => ?_) h1s⟩
  · rw [lseReg_eq.1, hpres 1655 (by simp)]; exact hsel
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [hpres r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega),
      hfr r (by omega) (by omega) (by omega) (by omega)]

private theorem df_passStart_triv {p : Params} {L : Launch} {g : Nat} {late : Bool} {d : D} :
    df_triv (passStart p L g late d).site = true := by
  simp only [passStart, D.ite, scAt]; split_ifs <;> rfl

private theorem dataStep_fdone {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (st w : Fin 2) (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.fdone st w, v, k⟩ := by
  refine df_dataStep hp hg ?_
  intro t e u d' t' ins ht hi hc hf hn hrt hat'
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  fin_cases st <;> fin_cases w
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_27)
    have hu := df_fires_mbarArrive_cont hf; subst hu
    obtain rfl := (Option.some.inj (Option.some.inj hn)).symm
    have hpc : t.pc = 8759 := ht.1.1
    obtain rfl := rtg_eq_of_stop_pc (by show stopAtPc (t.pc + 1) = true; rw [hpc]; decide +kernel)
      hrt
    exact df_F0_frame (df_mbar_keep (by decide)) ht.2
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_28)
    have hu := df_fires_mbarArrive_cont hf; subst hu
    obtain rfl := (Option.some.inj (Option.some.inj hn)).symm
    have hpc : t.pc = 8760 := ht.1.1
    obtain rfl := rtg_eq_of_stop_pc (by show stopAtPc (t.pc + 1) = true; rw [hpc]; decide +kernel)
      hrt
    exact df_F0_frame (df_mbar_keep (by decide)) ht.2
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_30)
    have hu := df_fires_mbarArrive_cont hf; subst hu
    obtain rfl := (Option.some.inj (Option.some.inj hn)).symm
    have hpc : t.pc = 9055 := ht.1.1
    obtain rfl := rtg_eq_of_stop_pc (by show stopAtPc (t.pc + 1) = true; rw [hpc]; decide +kernel)
      hrt
    have hm := df_mbar_keep (t := t) (d := 9520) (keep := [6512, 6513, 739, 1653, 1654])
      (by decide)
    have h0 := df_F0_frame (fun r hr => hm r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega))
      (v := v) ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
    have h1 := df_F1_frame (fun r hr => hm r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega))
      (v := v) ht.2.2.2.2
    exact ⟨h0.1, h0.2.1, h0.2.2, h1.1, h1.2⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_mbarArrive_31)
    have hu := df_fires_mbarArrive_cont hf; subst hu
    have hpc : t.pc = 9056 := ht.1.1
    have hn' : (if 0 ≤ v.rs0 ∧ 0 ≤ v.rs1 then
        some (some (afterFinal p L g ⟨.fdone 1 1, v, 0⟩)) else some none) = some (some d') := hn
    split_ifs at hn' with hnn
    swap
    · simp at hn'
    obtain ⟨hr0, hr1⟩ := hnn
    obtain rfl := (Option.some.inj (Option.some.inj hn')).symm
    have hsc : t.regs 7134 = some (w32 (paramW p.scaleLog2Bits)) := by
      rw [← scaleLog2Reg_eq]; exact ht.1.2.2.2.2.2.2.2.1.1
    have hm := df_mbar_keep (t := t) (d := 9521) (keep := [6512, 6513, 739, 1653, 1654, 7134])
      (by decide)
    have h0 := df_F0_frame (fun r hr => hm r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega))
      (v := v) ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
    have h1 := df_F1_frame (fun r hr => hm r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega))
      (v := v) ht.2.2.2.2
    have hscu := (hm 7134 (by simp)).trans hsc
    have hpcu : (PTX.next (mbarStateDest t (some 9521))).pc = 9057 := by
      show t.pc + 1 = 9057; rw [hpc]
    have hfu : (PTX.next (mbarStateDest t (some 9521))).fault = none := ht.1.2.2.2.1
    simp only [afterFinal, D.ite] at hat' ⊢
    split_ifs at hat' ⊢
    · exact df_triv_at df_passStart_triv
    · have hpc' : t'.pc = 9082 := hat'.1
      obtain ⟨s, hs, hspc, hsf, hs1, hssc⟩ := df_to9074 hpcu hfu h1 hscu hrt hpc'
      exact df_lse1_tail hp hspc hsf hr1 hs1 hssc hs hpc'
    · have hpc' : t'.pc = 9073 := hat'.1
      obtain ⟨ha, hb⟩ := df_lse0_path hp hpcu hfu hr0 h0 h1 hscu hrt hpc'
      exact ⟨ha, hb.1, hb.2⟩

private theorem dataStep_lse {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (i : Fin 2) (v : V) (k : Fin 4) :
    DataStepL (Data.code p L g) (DataAt p L g) ⟨.lse i, v, k⟩ := by
  refine df_dataStep hp hg ?_
  intro t e u d' t' ins ht hi hc hf hn hrt hat'
  have hk : k = 0 := hi.elim id False.elim
  subst hk
  fin_cases i
  · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_store_80)
    have hu := df_fires_store_cont rfl rfl rfl rfl rfl hf; subst hu
    rw [df_afterStore_one ht.1.2.1] at hrt
    have hpc : t.pc = 9073 := ht.1.1
    have hn' : (if 0 ≤ v.rs1 then
        some (some (afterLse p L g ⟨.lse 0, v, 0⟩ 0)) else some none) = some (some d') := hn
    split_ifs at hn' with hr1
    swap
    · simp at hn'
    obtain rfl := (Option.some.inj (Option.some.inj hn')).symm
    have hsc : t.regs 7134 = some (w32 (paramW p.scaleLog2Bits)) := by
      rw [← scaleLog2Reg_eq]; exact ht.1.2.2.2.2.2.2.2.1.1
    simp only [afterLse, D.ite] at hat' ⊢
    split_ifs at hat' ⊢
    · exact df_triv_at df_passStart_triv
    · have hpc' : t'.pc = 9082 := hat'.1
      exact df_lse1_tail hp (s := { PTX.next t with sub := 0 }) (by show t.pc + 1 = 9074; rw [hpc])
        ht.1.2.2.2.1 hr1 ht.2.2 hsc hrt hpc'
  · obtain rfl := (Option.some.inj (Option.some.inj hn)).symm
    exact df_triv_at df_passStart_triv

/-- A value-reading load whose bytes do not rebuild faults. -/
private theorem df_load_dead {p : Params} {L : Launch} {g : Nat} {s : Site} {v : V}
    (hs : df_load s = true) :
    ∀ {t e u} ins, (Data.code p L g).AtD ⟨s, v, 0⟩ t →
      kernel.code[s.pc]? = some ins →
      Fires s.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      succ p L g ⟨s, v, 0⟩ e = none →
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  intro t e u ins ht hc hf hn
  have hfin : ∀ {pc d : Nat} {bs : List (Option Byte)}, u = afterLoad t [d] bs →
      (∀ val, rebuild 3 bs = .ok val → False) →
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
    intro _ d bs hu hok
    cases hrb : rebuild 3 bs with
    | error f => subst hu; exact Core.Machine.dead_of_fault (afterLoad_err ht.1.2.1 ht.1.2.2.1 hrb)
    | ok val => exact (hok val hrb).elim
  cases s with
  | rscale st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_92)
      obtain ⟨acc, bs, rfl, hu⟩ := df_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
      refine hfin (pc := 0) hu fun val hrb => ?_
      simp only [succ, hrb, scale32] at hn
      split at hn <;> (try split at hn) <;> cases hn
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_93)
      obtain ⟨acc, bs, rfl, hu⟩ := df_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
      refine hfin (pc := 0) hu fun val hrb => ?_
      simp only [succ, hrb, scale32] at hn
      split at hn <;> (try split at hn) <;> cases hn
  | fsum st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_94)
      obtain ⟨acc, bs, rfl, hu⟩ := df_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
      refine hfin (pc := 0) hu fun val hrb => ?_
      simp only [succ, hrb, real32] at hn
      split at hn <;> cases hn
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_96)
      obtain ⟨acc, bs, rfl, hu⟩ := df_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
      refine hfin (pc := 0) hu fun val hrb => ?_
      simp only [succ, hrb, real32] at hn
      split at hn <;> cases hn
  | fmax st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_95)
      obtain ⟨acc, bs, rfl, hu⟩ := df_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
      refine hfin (pc := 0) hu fun val hrb => ?_
      simp only [succ, hrb, max32] at hn
      split at hn <;> cases hn
    · obtain rfl := Option.some.inj (hc.symm.trans Shard6.code_load_97)
      obtain ⟨acc, bs, rfl, hu⟩ := df_fires_load32_cont rfl rfl rfl rfl rfl rfl rfl hf
      refine hfin (pc := 0) hu fun val hrb => ?_
      simp only [succ, hrb, max32] at hn
      split at hn <;> cases hn
  | _ => simp [df_load] at hs

private theorem df_hstop {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (d : D) :
    ∀ {t e u} ins, (Data.code p L g).AtD d t → (Data.code p L g).inv d →
      kernel.code[d.site.pc]? = some ins →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      (Data.code p L g).next d e = none →
      Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u := by
  rcases d with ⟨s, v, k⟩
  cases hs : df_load s
  · exact stop_from_control hp hg (fun e hn => df_none hs hn)
  · intro t e u ins ht hi hc hf hn
    have hk : k = 0 := hi.elim id fun h => by cases s <;> simp_all [df_load, Site.midOk]
    subst hk
    exact df_load_dead hs ins ht hc hf hn

/-! ## 6. Top-level `Data.stepAt` -/

public theorem stepAtL {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (d : D) :
    StepAtL (Data.code p L g) d := by
  rcases d with ⟨site, v, k⟩
  refine stepAt_over hp hg (df_hstop hp hg _) ?_
  cases site with
  | rscale st => exact dataStep_rscale st v k
  | rvote st => exact dataStep_rvote hp st v k
  | rld st c => exact dataStep_rld st c v k
  | rst st c => exact dataStep_rst st c v k
  | rldw st c => exact dataStep_rldw st c v k
  | fbar st => exact dataStep_fbar st v k
  | fsum st => exact dataStep_fsum st v k
  | fmax st => exact dataStep_fmax st v k
  | farr st => exact dataStep_farr st v k
  | fw st w => exact dataStep_fw st w v k
  | fld st j => exact dataStep_fld st j v k
  | fwl st j => exact dataStep_fwl st j v k
  | fst st j h => exact dataStep_fst hp hg st j h v k
  | fence st => exact dataStep_fence hp hg st v k
  | fdone st w => exact dataStep_fdone hp hg st w v k
  | lse i => exact dataStep_lse hp hg i v k
  | _ => exact df_dataStep hp hg fun _ _ _ _ _ _ _ _ _ _ hn _ _ =>
      df_triv_at (df_ctl_succ rfl hn)

/-- Every correction data site obeys its step obligation. -/
public theorem stepAt {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (d : D) :
    (Data.code p L g).StepAt d :=
  (stepAtL hp hg d).stepAt

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction.Data
