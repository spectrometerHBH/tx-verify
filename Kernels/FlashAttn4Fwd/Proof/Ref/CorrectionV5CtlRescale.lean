-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5Ops
public import Lemmas.V5.Step.Combinators
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths9
import Lemmas.V5.Arith
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Kernels.FlashAttn4Fwd.Proof.Ref.ValueOpsRun

public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5CtlCommon

import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5LoadWait

public section

/-! # Correction warp rescale chunks -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step

section

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! ### Register files -/

theorem rs_holds_iff {R : Nat → Option Value} {l : List (Nat × Value)} :
    Holds R l ↔ ∀ p ∈ l, R p.1 = some p.2 := by
  induction l with
  | nil => simp [Holds]
  | cons p l ih =>
    obtain ⟨r, v⟩ := p
    simp [Holds, ih]

theorem rs_setRegs_skel (t : TState) : ∀ (ds : List Nat) (vs : List Value),
    (setRegs t ds vs).pc = t.pc ∧ (setRegs t ds vs).sub = t.sub ∧
      (setRegs t ds vs).acc = t.acc ∧ (setRegs t ds vs).fault = t.fault
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | d :: ds, v :: vs => rs_setRegs_skel (setReg t d v) ds vs

theorem rs_setRegs_other (t : TState) {r : Nat} : ∀ (ds : List Nat) (vs : List Value),
    r ∉ ds → (setRegs t ds vs).regs r = t.regs r
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | d :: ds, v :: vs, h => by
    simp only [List.mem_cons, not_or] at h
    rw [setRegs, rs_setRegs_other _ ds vs h.2]
    simp [setReg, Function.update, h.1]

theorem rs_setRegs_get (t : TState) : ∀ (ds : List Nat) (vs : List Value), ds.Nodup →
    ∀ i (h : i < ds.length) (h' : i < vs.length), (setRegs t ds vs).regs ds[i] = some vs[i]
  | [], _, _, i, h, _ => absurd h (by simp)
  | _ :: _, [], _, _, _, h' => absurd h' (by simp)
  | d :: ds, v :: vs, hn, i, h, h' => by
    simp only [List.nodup_cons] at hn
    rw [setRegs]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [rs_setRegs_other _ ds vs hn.1]
      simp [setReg]
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact rs_setRegs_get _ ds vs hn.2 i (by simp at h; omega) (by simp at h'; omega)

/-! ### The chunks of the code -/

/-- The first pack destination of chunk `j` of stage `st`. -/
@[expose] def rs_P (st : Fin 2) (j : Fin 8) : Nat :=
  [4806, 4823, 4839, 4855, 4871, 4887, 4903, 4919, 4936, 4953, 4969, 4985, 5001, 5017, 5033,
    5049].getD (8 * st.val + j.val) 0

/-- The first destination of the load of chunk `j` of stage `st`. -/
@[expose] def rs_base (st : Fin 2) (j : Fin 8) : Nat :=
  [2735, 2767, 2799, 2831, 2863, 2895, 2927, 2959, 2993, 3025, 3057, 3089, 3121, 3153, 3185,
    3217].getD (8 * st.val + j.val) 0

/-! ### The code of the chunks -/

/-- A register operand of a load is its destination or its address. -/
theorem rs_regAt_tcLd {pc ta p : Nat} {ds : List Nat} {sh : TcShape} {red : Option TcLdRed}
    (h : kernel.code[pc]? = some ⟨none, .tcLd ds ta sh red⟩) :
    regAt pc p = (ds ++ [ta]).getD p 0 := by
  unfold regAt
  rw [h]
  rfl

/-- The registers of a rescale load's state (`regsOf`). -/
@[expose] def rs_keys (st : Fin 2) (j : Fin 8) : List Nat :=
  [rB240, rB256, rB192, rB272, rTot, rLead144, rLead152, rBar0, rBar1, rStat, rB248, rB264,
    rB200, rB280, rNegN, rNclus, rNm1, rTm 0 0, rTm 0 1, rTm 0 2, rTm 0 3, rTm 0 4, rTm 0 5,
    rTm 0 6, rTm 0 7, rTm 1 0, rTm 1 1, rTm 1 2, rTm 1 3, rTm 1 4, rTm 1 5, rTm 1 6, rTm 1 7,
    rStg 0 0, rStg 0 1, rStg 0 2, rStg 0 3, rStg 0 4, rStg 0 5, rStg 0 6, rStg 0 7, rStg 1 0,
    rStg 1 1, rStg 1 2, rStg 1 3, rStg 1 4, rStg 1 5, rStg 1 6, rStg 1 7, rWork, rPh0, rPh1,
    rCtr, rAl st] ++ (if j.val = 0 then [] else [rCp st])

theorem rs_keys_eq (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ)
    (o : List Value) : (regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩).map Prod.fst = rs_keys st j := by
  simp only [regsOf, setupRegs, itemRegs, innerRegs, tripRegs, rs_keys,
    List.map_cons, List.cons_append, List.nil_append]
  split <;> rfl

theorem rs_code_rld (st : Fin 2) (j : Fin 8) : ∃ ds : List Nat, ds.length = 16 ∧ ds.Nodup ∧
    (∀ r ∈ rs_keys st j, r ∉ ds) ∧ (∀ p : Fin 16, ds.getD p.val 0 = rs_base st j + p.val) ∧
    kernel.code[(Site.rld st j).pc]? = some ⟨none, .tcLd ds (rTm st j) .s32x32b none⟩ := by
  fin_cases st <;> fin_cases j
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_35⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_37⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_39⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_41⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_43⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_45⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_47⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_49⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard7.code_tc_52⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_54⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_56⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_58⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_60⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_62⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_64⟩
  · exact ⟨_, rfl, by decide, by decide, by decide, Cert.Shard8.code_tc_66⟩

theorem rs_code_rst (st : Fin 2) (j : Fin 8) : ∃ ss, (∀ q : Fin 8, ∀ h : Fin 2,
      (opndRegs ss).getD (2 * q.val + h.val) 0 = rs_base st j + 16 + 2 * (7 - q.val) + h.val) ∧
    kernel.code[(Site.rst st j).pc]? = some ⟨none, .tcSt (rTm st j) ss .s32x32b⟩ := by
  fin_cases st <;> fin_cases j
  · exact ⟨_, by decide, Cert.Shard7.code_tc_36⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_38⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_40⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_42⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_44⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_46⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_48⟩
  · exact ⟨_, by decide, Cert.Shard7.code_tc_50⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_53⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_55⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_57⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_59⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_61⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_63⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_65⟩
  · exact ⟨_, by decide, Cert.Shard8.code_tc_67⟩

set_option maxRecDepth 100000 in
theorem rs_tcLdWait (st : Fin 2) (j : Fin 8) :
    asms.any (·.tcLdWait (Site.rld st j).pc) = true := by
  apply List.any_eq_true.mpr ⟨Assumptions.tcLd, by simp [asms, Assumptions.all], ?_⟩
  apply corr_tcLdWait
  fin_cases st <;> fin_cases j <;> decide

theorem rs_tcStWaitLd (pc : Nat) : asms.any (·.tcStWaitLd pc) = false := by
  simp [asms, Assumptions.all, Assumptions.idealArith, Assumptions.clusterMbar,
    Assumptions.approx, Assumptions.swExp2, Assumptions.peerBit, Assumptions.tcLd,
    Assumptions.commitOrder, Assumptions.pollAgree, Assumption.idealReal,
    Assumption.clusterScopeMbarAt, Assumption.approxExact, Assumption.segmentExact,
    Assumption.pairEvenAt, Assumption.tcLdDataflowAt, Assumption.commitOrderAt,
    Assumption.pollAgreeAt]

theorem rs_tm_mem (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ) (o : List Value) :
    (rTm st j, b32 (tmem L g (256 + 128 * st.val + 16 * j.val))) ∈
      regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ := by
  simp only [regsOf, setupRegs, List.cons_append, List.mem_cons]
  fin_cases st <;> fin_cases j <;> simp

theorem rs_tmem_lt (st : Fin 2) (j : Fin 8) :
    tmem L g (256 + 128 * st.val + 16 * j.val) < 2 ^ 32 := by
  have : kOf L g < 4 := Nat.mod_lt _ (by decide)
  have := st.isLt
  have := j.isLt
  simp only [tmem]
  omega

/-- **A rescale load**: the sixteen words of the chunk, then its implicit wait. -/
theorem step_rld (st : Fin 2) (j : Fin 8) (d : D) (hs : d.site = .rld st j) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  obtain ⟨ds, hlen, hnd, hdis, -, hcode⟩ := rs_code_rld st j
  refine stepAt_tcLdLoad hcode (fun _ _ => rfl) (fun _ h => by cases h) ?_ ?_
  · intro t hat _
    refine ⟨by rw [atD_pc hat]; exact rs_tcLdWait st j, atD_sub hat, _,
      (rs_holds_iff.mp hat.2.2.2.2 _ (rs_tm_mem st j i tt aw a o)), rs_tmem_lt st j⟩
  · intro t a' vals hat hi _ hl
    refine Post.here (d' := (⟨.rldW st j, i, tt, aw, a, vals⟩ : D)) rfl ?_ (by inv_tac hi)
    obtain ⟨hpc, -, hacc, hfl, hR⟩ := hat
    obtain ⟨-, -, hacc', hfl'⟩ := rs_setRegs_skel (PTX.next t) ds vals
    refine ⟨hpc, rfl, hacc'.trans hacc, hfl'.trans hfl, rs_holds_iff.mpr ?_⟩
    intro p hp
    simp only [regsOf, innerRegs, List.mem_append, List.append_assoc] at hp
    rcases hp with hp | hp | hp | hp | hp | hp
    all_goals first
      | (obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
         have hq := q.isLt
         have hr : rLd st j q = ds[q.val]'(by omega) := by
           rw [rLd, rs_regAt_tcLd hcode, List.getD_eq_getElem?_getD,
             List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
           rfl
         show (setRegs (PTX.next t) ds vals).regs (rLd st j q) = _
         rw [hr, rs_setRegs_get _ ds vals hnd _ _ (by omega), List.getD_eq_getElem?_getD,
           List.getElem?_eq_getElem (by omega)]
         rfl)
      | (have hm : p ∈ regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ := by
           simp only [regsOf, innerRegs, List.mem_append, List.append_assoc]
           tauto
         have hk : p.1 ∉ ds := hdis _ (by
           rw [← rs_keys_eq (L := L) (g := g) st j i tt aw a o]
           exact List.mem_map_of_mem hm)
         show (setRegs (PTX.next t) ds vals).regs p.1 = _
         rw [rs_setRegs_other _ ds vals hk]
         exact rs_holds_iff.mp hR _ hm)

theorem rs_pc_rst_rld (st : Fin 2) (j : Fin 8) (h : j.val + 1 < 8) :
    (Site.rst st j).pc + 1 = (Site.rld st ⟨j.val + 1, h⟩).pc := by
  fin_cases st <;> fin_cases j <;> first | rfl | (simp at h)

theorem rs_pc_rst_rwait (st : Fin 2) : (Site.rst st 7).pc + 1 = (Site.rwait st).pc := by
  fin_cases st <;> rfl

/-- **A rescale store**: the products to the chunk's columns, then the next chunk's load or
the wait for the stores. -/
theorem step_rst (st : Fin 2) (j : Fin 8) (d : D) (hs : d.site = .rst st j) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  obtain ⟨ss, -, hcode⟩ := rs_code_rst st j
  by_cases hj : j.val + 1 < 8
  · refine stepAt_tcSt (d' := (⟨.rld st ⟨j.val + 1, hj⟩, i, tt, aw, a, o⟩ : D)) hcode
      (fun _ _ => rfl) checkCodeTable_nil (fun _ _ => rs_tcStWaitLd _) ?_
    intro t e hat hi _
    refine ⟨by simp [machine, next, hj], PTX.next t, rfl, ?_, by inv_tac hi⟩
    obtain ⟨hpc, hsub, hacc, hfl, hR⟩ := hat
    refine ⟨by simp only [PTX.next]; rw [hpc]; exact rs_pc_rst_rld st j hj, hsub, hacc, hfl,
      rs_holds_iff.mpr fun p hp => rs_holds_iff.mp hR p ?_⟩
    simp only [regsOf, innerRegs, List.mem_append, List.append_assoc, List.cons_append,
      List.mem_cons, Nat.add_one_ne_zero, ↓reduceIte, List.nil_append] at hp ⊢
    tauto
  · obtain rfl : j = 7 := Fin.ext (by have := j.isLt; show j.val = 7; omega)
    refine stepAt_tcSt (d' := (⟨.rwait st, i, tt, aw, a, o⟩ : D)) hcode
      (fun _ _ => rfl) checkCodeTable_nil (fun _ _ => rs_tcStWaitLd _) ?_
    intro t e hat hi _
    refine ⟨by simp [machine, next], PTX.next t, rfl, ?_, by inv_tac hi⟩
    obtain ⟨hpc, hsub, hacc, hfl, hR⟩ := hat
    refine ⟨by simp only [PTX.next]; rw [hpc]; exact rs_pc_rst_rwait st, hsub, hacc, hfl,
      rs_holds_iff.mpr fun p hp => rs_holds_iff.mp hR p ?_⟩
    simp only [regsOf, innerRegs, List.mem_append, List.append_assoc] at hp ⊢
    tauto

/-! ### The products of a chunk -/

/-- `mul.rn.f32x2 d, a, b`. -/
abbrev rs_mulOp (d a b : Nat) : Op :=
  .float { mul2I with dsts := [some d], srcs := [.reg a, .reg b] }

/-- The packed product as an item of a run. -/
@[expose] def rs_mul (d a b : Nat) : XItem :=
  .fn (rs_mulOp d a b) d [a, b] fun vs => mulE (vs.getD 0 (b32 0)) (vs.getD 1 (b32 0))

macro "rs_core_float" : tactic => `(tactic|
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine, coreFloat,
    FloatFmt.bytes, floatLane, readValue, readReg, bind, Except.bind, Except.map, pure,
    Except.pure, throw, throwThe, MonadExceptOf.throw, *])

theorem rs_execLocal_mul2 {t : TState} {d a b : Nat} {va vb : Value}
    (ha : t.regs a = some va) (hb : t.regs b = some vb) :
    execLocal L g t (rs_mulOp d a b) =
      (coreFloat mul2I [va, vb]).map fun v => PTX.next (setReg t d v) := by
  have hl : FloatInstr.lane { mul2I with dsts := [some d], srcs := [.reg a, .reg b] } =
      FloatInstr.lane mul2I := rfl
  have h2 : List.range 2 = [0, 1] := rfl
  cases hxa : classify .f32 (splitValue 64 va).1 with
  | error e => rs_core_float
  | ok xa =>
  cases hxb : classify .f32 (splitValue 64 vb).1 with
  | error e => rs_core_float
  | ok xb =>
  cases hl0 : FloatInstr.lane mul2I [xa, xb] with
  | none => rs_core_float
  | some o =>
  cases hya : classify .f32 (splitValue 64 va).2 with
  | error e => rs_core_float
  | ok ya =>
  cases hyb : classify .f32 (splitValue 64 vb).2 with
  | error e => rs_core_float
  | ok yb =>
  cases hl1 : FloatInstr.lane mul2I [ya, yb] with
  | none => rs_core_float
  | some o' => cases o <;> cases o' <;> rs_core_float

theorem rs_segFree {pc : Nat} (h : 3700 ≤ pc) : SegFreePc asms pc :=
  fun a ha L g t hpc => asms_plain.noSeg a ha L g t (hpc ▸ notSeg h)

/-- **The local step of `mul.rn.f32x2`** writes `mulE` of its sources' values. -/
theorem rs_mul_rule {t : TState} (hpc : 3700 ≤ t.pc) (d a b : Nat) :
    (rs_mul d a b).Rule asms L g t := by
  intro W hW
  have ha := hW a (by simp)
  have hb := hW b (by simp)
  have hf : Assumption.FloatForm.ofOp (rs_mulOp d a b) = some .mulF32x2 := by
    simp [Assumption.FloatForm.ofOp]
  rw [local_ideal (notSeg hpc) hf (by simp) (by simp [Assumption.ApproxForm.ofOp]),
    execIdeal_mul2 rfl rfl rfl rfl ha hb, rs_execLocal_mul2 ha hb]
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, mulE,
    PTX.V5.Step.idealOr]
  cases idealPair Assumption.mulEReal (W a) (W b) <;> rfl

theorem rs_plain_rule {t : TState} {op : Op} (h : PlainOp op) :
    ∀ a ∈ asms, a.localRule L g t op = none :=
  fun a ha => asms_plain.noPlainLocal a ha L g t op h

/-- The items of a chunk's run: the packs, the multiplications and the unpacks. -/
inductive RsKind : XItem → Prop
  | pack (d a b : Nat) : RsKind (.base (.pack d a b))
  | unpack (lo hi a : Nat) : RsKind (.base (.unpack lo hi a))
  | mul (d a b : Nat) : RsKind (rs_mul d a b)

theorem rs_xrules : ∀ (pc : Nat) (items : List XItem), 3700 ≤ pc → (∀ it ∈ items, RsKind it) →
    XRules asms L g pc items
  | _, [], _, _ => trivial
  | pc, it :: its, hpc, hk => by
    refine ⟨⟨rs_segFree hpc, fun s hs => ?_⟩, rs_xrules (pc + 1) its (by omega)
      fun it h => hk it (List.mem_cons_of_mem _ h)⟩
    rcases hk it List.mem_cons_self with ⟨d, a, b⟩ | ⟨lo, hi, a⟩ | ⟨d, a, b⟩
    · exact rs_plain_rule ⟨rfl, rfl⟩
    · exact rs_plain_rule ⟨rfl, rfl⟩
    · exact rs_mul_rule (hs ▸ hpc) d a b

/-! ### Runs of independent items -/

theorem rs_xFinal_append : ∀ (l₁ l₂ : List XItem) (V : Nat → Value),
    xFinal V (l₁ ++ l₂) = xFinal (xFinal V l₁) l₂
  | [], _, _ => rfl
  | it :: l₁, l₂, V => rs_xFinal_append l₁ l₂ (it.upd V)

theorem rs_xCond_append : ∀ (l₁ l₂ : List XItem) (V : Nat → Value),
    xCond V (l₁ ++ l₂) ↔ xCond V l₁ ∧ xCond (xFinal V l₁) l₂
  | [], _, _ => by simp [xCond, xFinal]
  | it :: l₁, l₂, V => by
    simp only [List.cons_append, xCond, xFinal, rs_xCond_append l₁ l₂ (it.upd V), and_assoc]

theorem rs_xWrites_append (l₁ l₂ : List XItem) : xWrites (l₁ ++ l₂) = xWrites l₁ ++ xWrites l₂ :=
  List.flatMap_append

theorem rs_dep {it : XItem} (hk : RsKind it) {V V' : Nat → Value}
    (h : ∀ r ∈ it.reads, V r = V' r) : (it.cond V ↔ it.cond V') ∧ it.vals V = it.vals V' := by
  cases hk <;> simp_all [XItem.cond, XItem.vals, OItem.cond, OItem.vals, XItem.reads,
    OItem.reads, rs_mul]

theorem rs_upd_other {it : XItem} (hk : RsKind it) {V : Nat → Value} {r : Nat}
    (hr : r ∉ it.writes) : it.upd V r = V r := by
  cases hk <;> simp_all [XItem.upd, XItem.vals, OItem.vals, XItem.writes, OItem.writes, rs_mul]

theorem rs_upd_mem {it : XItem} (hk : RsKind it) {V : Nat → Value} (hnd : it.writes.Nodup)
    {p : Nat × Value} (hp : p ∈ it.vals V) : it.upd V p.1 = p.2 := by
  cases hk with
  | pack d a b => simp_all [XItem.upd, XItem.vals, OItem.vals]
  | mul d a b => simp_all [XItem.upd, XItem.vals, rs_mul]
  | unpack lo hi a =>
    simp only [XItem.writes, OItem.writes, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnd
    simp only [XItem.vals, OItem.vals, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [XItem.upd, XItem.vals, OItem.vals, hnd]
    · simp [XItem.upd, XItem.vals, OItem.vals]

/-- **A run of independent items** (no item reads what an item writes, every register written
once): its condition is each item's on the values before the run, and every written register
holds its item's value. -/
theorem rs_par : ∀ (items : List XItem) (V : Nat → Value), (∀ it ∈ items, RsKind it) →
    (∀ it ∈ items, ∀ r ∈ it.reads, r ∉ xWrites items) → (xWrites items).Nodup →
    (xCond V items ↔ ∀ it ∈ items, it.cond V) ∧
    (∀ r, r ∉ xWrites items → xFinal V items r = V r) ∧
    (∀ it ∈ items, ∀ p ∈ it.vals V, xFinal V items p.1 = p.2)
  | [], V, _, _, _ => ⟨by simp [xCond], fun _ _ => rfl, by simp⟩
  | it :: its, V, hk, hR, hW => by
    simp only [xWrites, List.flatMap_cons] at hR hW
    have hW' := List.nodup_append.mp hW
    have hk0 := hk it List.mem_cons_self
    have hagree : ∀ it' ∈ its, ∀ r ∈ it'.reads, it.upd V r = V r := fun it' h r hr =>
      rs_upd_other hk0 fun hm => hR it' (List.mem_cons_of_mem _ h) r hr (List.mem_append_left _ hm)
    have ih := rs_par its (it.upd V) (fun it' h => hk it' (List.mem_cons_of_mem _ h))
      (fun it' h r hr hm => hR it' (List.mem_cons_of_mem _ h) r hr
        (List.mem_append_right _ hm)) hW'.2.1
    refine ⟨?_, fun r hr => ?_, fun it' h p hp => ?_⟩
    · show (it.cond V ∧ xCond (it.upd V) its) ↔ _
      rw [ih.1, List.forall_mem_cons]
      refine and_congr Iff.rfl (forall_congr' fun it' => forall_congr' fun h => ?_)
      exact (rs_dep (hk it' (List.mem_cons_of_mem _ h)) fun r hr => hagree it' h r hr).1
    · replace hr : r ∉ it.writes ∧ r ∉ xWrites its := by
        simpa [xWrites, List.flatMap_cons] using hr
      show xFinal (it.upd V) its r = V r
      rw [ih.2.1 r hr.2, rs_upd_other hk0 hr.1]
    · show xFinal (it.upd V) its p.1 = p.2
      rcases List.mem_cons.mp h with rfl | h
      · have hp1 : p.1 ∈ it'.writes := by
          rw [← XItem.vals_keys V it']
          exact List.mem_map_of_mem hp
        rw [ih.2.1 p.1 fun hm => hW'.2.2 _ hp1 _ hm rfl, rs_upd_mem hk0 hW'.1 hp]
      · have hv := (rs_dep (hk it' (List.mem_cons_of_mem _ h))
          fun r hr => hagree it' h r hr).2
        rw [← hv] at hp
        exact ih.2.2 it' h p hp

/-! ### The values of a product -/

theorem rs_mapM2 {F : Nat → Exec FOut} {outs : List FOut} (h : List.mapM F [0, 1] = .ok outs) :
    ∃ a b, outs = [a, b] := by
  simp only [List.mapM_cons, List.mapM_nil, bind, Except.bind, pure, Except.pure] at h
  cases h0 : F 0 <;> cases h1 : F 1 <;> simp_all
  exact ⟨_, _, h.symm⟩

theorem rs_core_pair {w c v : Value} (hv : coreFloat mul2I [w, c] = .ok v) :
    ∃ x y, v = .pair x y ∧ x.bytes = 4 ∧ y.bytes = 4 := by
  unfold coreFloat at hv
  rw [show List.range mul2I.ty.lanes = [0, 1] from rfl] at hv
  generalize hm : (List.mapM (m := Exec) _ [0, 1] : Exec (List FOut)) = M at hv
  rcases M with e | outs
  · cases hv
  obtain ⟨a, b, rfl⟩ := rs_mapM2 hm
  rcases a with a | a <;> rcases b with b | b <;>
    simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hv
  subst hv; exact ⟨_, _, rfl, toValue_f32_bytes _, toValue_f32_bytes _⟩

/-- Every product is a pair of four-byte values. -/
theorem rs_mulE_pair {w c v : Value} (hv : mulE w c = .ok v) :
    ∃ x y, v = .pair x y ∧ x.bytes = 4 ∧ y.bytes = 4 := by
  unfold mulE PTX.V5.Step.idealOr at hv
  cases hr : PTX.V5.Step.idealPair Assumption.mulEReal w c with
  | none => rw [hr] at hv; exact rs_core_pair hv
  | some r =>
    rw [hr] at hv
    simp only [Option.getD_some] at hv
    subst hv
    unfold PTX.V5.Step.idealPair at hr
    obtain ⟨⟨x0, x1⟩, -, hr⟩ := bindRead_ok hr
    obtain ⟨⟨y0, y1⟩, -, hr⟩ := bindRead_ok hr
    simp only at hr
    split at hr
    · simp only [Option.some.injEq, Except.ok.injEq] at hr
      exact ⟨_, _, hr.symm, erealValue_f32_bytes _, erealValue_f32_bytes _⟩
    · cases hr

theorem rs_toBool {E : Exec Value} : E.toBool = true ↔ ∃ v, E = .ok v := by
  rcases E with e | v <;> simp [Except.toBool]

/-! ### The word `α` the vote read -/

theorem rs_classify_bytes {v : Value} {x : FVal} (h : classify .f32 v = .ok x) :
    v.bytes = 4 := by
  cases v with
  | nan f =>
    by_cases hf : f = .f32
    · subst hf; rfl
    · simp [classify, hf, throw, throwThe, MonadExceptOf.throw] at h
  | _ =>
    simp only [classify] at h
    split at h
    · split_ifs at h with hb
      exact hb
    · cases h

theorem rs_readEReal_bytes {v : Value} {x : EReal}
    (h : Assumption.readEReal .f32 v = some (.ok x)) : v.bytes = 4 := by
  have hd : ∀ {e : Exec FVal}, Assumption.readEReal.ofDatum e = some (.ok x) →
      ∃ y, e = .ok y := by
    intro e he
    rcases e with e | y
    · simp [Assumption.readEReal.ofDatum] at he
    · exact ⟨y, rfl⟩
  cases v with
  | float f y =>
    by_cases hf : f = .f32
    · subst hf; rfl
    · simp only [Assumption.readEReal, hf, ↓reduceIte] at h
      obtain ⟨y, hy⟩ := hd h
      exact rs_classify_bytes hy
  | _ =>
    simp only [Assumption.readEReal] at h
    obtain ⟨y, hy⟩ := hd h
    exact rs_classify_bytes hy

/-- The word the vote's comparison read has four bytes. -/
theorem rs_ltOne_bytes {v : Value} {b : Bool} (h : ltOneE v = .ok b) : v.bytes = 4 := by
  unfold ltOneE setpE at h
  split at h
  · rename_i r hr
    subst h
    unfold idealSetp at hr
    obtain ⟨x, hx, -⟩ := bindRead_ok hr
    exact rs_readEReal_bytes hx
  · unfold coreSetp at h
    cases hx : classify (setpI (.ord .lt)).ty.fmt v with
    | error e => rw [hx] at h; cases h
    | ok x => exact rs_classify_bytes hx

/-! ### The run of a chunk -/

/-- The packs of the loaded words: pair `7 - k` into `P + k`. -/
@[expose] def rs_packs (P base : Nat) : List XItem :=
  (List.range 8).map fun k => .base (.pack (P + k) (base + 14 - 2 * k) (base + 15 - 2 * k))

/-- The pack of `(α, α)` of the first chunk. -/
@[expose] def rs_ex (C al : Nat) (cp : Bool) : List XItem :=
  if cp then [.base (.pack C al al)] else []

/-- The products: pack `7 - k` times the pair in `C` into `M + k`. -/
@[expose] def rs_muls (M P C : Nat) : List XItem :=
  (List.range 8).map fun k => rs_mul (M + k) (P + 7 - k) C

/-- The unpacks: product `7 - k` into `U + 2 k`, `U + 2 k + 1`. -/
@[expose] def rs_unps (U M : Nat) : List XItem :=
  (List.range 8).map fun k => .base (.unpack (U + 2 * k) (U + 2 * k + 1) (M + 7 - k))

theorem rs_kind_packs {P base : Nat} : ∀ it ∈ rs_packs P base, RsKind it := by
  intro it h
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
  exact .pack _ _ _

theorem rs_kind_ex {C al : Nat} {cp : Bool} : ∀ it ∈ rs_ex C al cp, RsKind it := by
  intro it h
  cases cp <;> simp only [rs_ex, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
    List.mem_singleton] at h
  subst h
  exact .pack _ _ _

theorem rs_kind_muls {M P C : Nat} : ∀ it ∈ rs_muls M P C, RsKind it := by
  intro it h
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
  exact .mul _ _ _

theorem rs_kind_unps {U M : Nat} : ∀ it ∈ rs_unps U M, RsKind it := by
  intro it h
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
  exact .unpack _ _ _

/-- The packs: their condition, and the pairs they write. -/
theorem rs_ph1 {P base C al : Nat} {cp : Bool} {V : Nat → Value}
    (hR : ∀ it ∈ rs_packs P base ++ rs_ex C al cp, ∀ r ∈ it.reads,
      r ∉ xWrites (rs_packs P base ++ rs_ex C al cp))
    (hW : (xWrites (rs_packs P base ++ rs_ex C al cp)).Nodup) :
    (xCond V (rs_packs P base ++ rs_ex C al cp) ↔
      (∀ i < 16, (V (base + i)).bytes = 4) ∧ (cp = true → (V al).bytes = 4)) ∧
    (∀ q < 8, xFinal V (rs_packs P base ++ rs_ex C al cp) (P + (7 - q)) =
      joinValue (V (base + 2 * q)) (V (base + 2 * q + 1))) ∧
    (cp = true → xFinal V (rs_packs P base ++ rs_ex C al cp) C = joinValue (V al) (V al)) ∧
    (∀ r, r ∉ xWrites (rs_packs P base ++ rs_ex C al cp) →
      xFinal V (rs_packs P base ++ rs_ex C al cp) r = V r) := by
  have h := rs_par _ V (fun it hi => (List.mem_append.mp hi).elim (rs_kind_packs it)
    (rs_kind_ex it)) hR hW
  have hmem : ∀ k < 8, XItem.base (.pack (P + k) (base + 14 - 2 * k) (base + 15 - 2 * k)) ∈
      rs_packs P base ++ rs_ex C al cp := fun k hk =>
    List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
  refine ⟨h.1.trans ⟨fun H => ⟨fun i hi => ?_, fun hc => ?_⟩, fun ⟨H1, H2⟩ it hit => ?_⟩,
    fun q hq => ?_, fun hc => ?_, h.2.1⟩
  · have := H _ (hmem (7 - i / 2) (by omega))
    simp only [XItem.cond, OItem.cond] at this
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · rw [show base + i = base + 14 - 2 * (7 - i / 2) by omega]; exact this.1
    · rw [show base + i = base + 15 - 2 * (7 - i / 2) by omega]; exact this.2
  · subst hc
    have := H _ (List.mem_append_right (rs_packs P base)
      (show XItem.base (.pack C al al) ∈ rs_ex C al true by simp [rs_ex]))
    simp only [XItem.cond, OItem.cond] at this
    exact this.1
  · rcases List.mem_append.mp hit with hit | hit
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
      have hk := List.mem_range.mp hk
      simp only [XItem.cond, OItem.cond]
      rw [show base + 14 - 2 * k = base + (14 - 2 * k) by omega,
        show base + 15 - 2 * k = base + (15 - 2 * k) by omega]
      exact ⟨H1 _ (by omega), H1 _ (by omega)⟩
    · cases cp <;> simp only [rs_ex, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil,
        List.mem_singleton] at hit
      subst hit
      have := H2 rfl
      exact ⟨this, this⟩
  · have := h.2.2 _ (hmem (7 - q) (by omega)) _ List.mem_cons_self
    rw [show base + 14 - 2 * (7 - q) = base + 2 * q by omega,
      show base + 15 - 2 * (7 - q) = base + 2 * q + 1 by omega] at this
    exact this
  · subst hc
    exact h.2.2 _ (List.mem_append_right (rs_packs P base)
      (show XItem.base (.pack C al al) ∈ rs_ex C al true by simp [rs_ex])) _ List.mem_cons_self

/-- The products: their condition, and the products they write. -/
theorem rs_ph2 {M P C : Nat} {V : Nat → Value}
    (hR : ∀ it ∈ rs_muls M P C, ∀ r ∈ it.reads, r ∉ xWrites (rs_muls M P C))
    (hW : (xWrites (rs_muls M P C)).Nodup) :
    (xCond V (rs_muls M P C) ↔ ∀ q < 8, ∃ v, mulE (V (P + (7 - q))) (V C) = .ok v) ∧
    (∀ q < 8, xFinal V (rs_muls M P C) (M + q) =
      okVal (.bits 32 0) (mulE (V (P + (7 - q))) (V C))) ∧
    (∀ r, r ∉ xWrites (rs_muls M P C) → xFinal V (rs_muls M P C) r = V r) := by
  have h := rs_par _ V rs_kind_muls hR hW
  have hmem : ∀ k < 8, rs_mul (M + k) (P + 7 - k) C ∈ rs_muls M P C := fun k hk =>
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  refine ⟨h.1.trans ⟨fun H q hq => ?_, fun H it hit => ?_⟩, fun q hq => ?_, h.2.1⟩
  · have := H _ (hmem q hq)
    simp only [XItem.cond, rs_mul, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ] at this
    rwa [show P + 7 - q = P + (7 - q) by omega] at this
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
    have hk := List.mem_range.mp hk
    simp only [XItem.cond, rs_mul, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [show P + 7 - k = P + (7 - k) by omega]
    exact H k hk
  · have := h.2.2 _ (hmem q hq) _ List.mem_cons_self
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at this
    rwa [show P + 7 - q = P + (7 - q) by omega] at this

/-- The unpacks: their condition, and the halves they write. -/
theorem rs_ph3 {U M : Nat} {V : Nat → Value}
    (hR : ∀ it ∈ rs_unps U M, ∀ r ∈ it.reads, r ∉ xWrites (rs_unps U M))
    (hW : (xWrites (rs_unps U M)).Nodup) :
    (xCond V (rs_unps U M) ↔ ∀ q < 8, (V (M + q)).bytes = 8 ∧
      (splitValue 64 (V (M + q))).1.bytes = 4 ∧ (splitValue 64 (V (M + q))).2.bytes = 4) ∧
    (∀ q < 8, xFinal V (rs_unps U M) (U + 2 * (7 - q)) = (splitValue 64 (V (M + q))).1 ∧
      xFinal V (rs_unps U M) (U + 2 * (7 - q) + 1) = (splitValue 64 (V (M + q))).2) := by
  have h := rs_par _ V rs_kind_unps hR hW
  have hmem : ∀ k < 8, XItem.base (.unpack (U + 2 * k) (U + 2 * k + 1) (M + 7 - k)) ∈
      rs_unps U M := fun k hk => List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  refine ⟨h.1.trans ⟨fun H q hq => ?_, fun H it hit => ?_⟩, fun q hq => ?_⟩
  · have := H _ (hmem (7 - q) (by omega))
    simp only [XItem.cond, OItem.cond] at this
    rwa [show M + 7 - (7 - q) = M + q by omega] at this
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hit
    have hk := List.mem_range.mp hk
    simp only [XItem.cond, OItem.cond]
    rw [show M + 7 - k = M + (7 - k) by omega]
    exact H (7 - k) (by omega)
  · have h1 := h.2.2 _ (hmem (7 - q) (by omega)) _ List.mem_cons_self
    have h2 := h.2.2 _ (hmem (7 - q) (by omega)) _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [show M + 7 - (7 - q) = M + q by omega] at h1 h2
    exact ⟨h1, h2⟩

/-- The first product destination. -/
@[expose] def rs_M (st : Fin 2) (j : Fin 8) : Nat :=
  rs_P st j + 8 + (if j.val = 0 then 1 else 0)

/-- The packs of a chunk (with the pack of `(α, α)` in the first). -/
@[expose] def rs_ph1L (st : Fin 2) (j : Fin 8) : List XItem :=
  rs_packs (rs_P st j) (rs_base st j) ++ rs_ex (rCp st) (rAl st) (decide (j.val = 0))

/-- The run of a chunk after its load's wait. -/
@[expose] def rs_items (st : Fin 2) (j : Fin 8) : List XItem :=
  rs_ph1L st j ++ (rs_muls (rs_M st j) (rs_P st j) (rCp st) ++
    rs_unps (rs_base st j + 16) (rs_M st j))

/-- The registers the run reads that it does not write. -/
@[expose] def rs_dom (st : Fin 2) (j : Fin 8) : List Nat :=
  (List.range 16).map (rs_base st j + ·) ++ [if j.val = 0 then rAl st else rCp st]

set_option maxRecDepth 100000 in
theorem rs_facts (st : Fin 2) (j : Fin 8) :
    (∀ it ∈ rs_ph1L st j, ∀ r ∈ it.reads, r ∉ xWrites (rs_ph1L st j)) ∧
    (xWrites (rs_ph1L st j)).Nodup ∧
    (∀ it ∈ rs_muls (rs_M st j) (rs_P st j) (rCp st), ∀ r ∈ it.reads,
      r ∉ xWrites (rs_muls (rs_M st j) (rs_P st j) (rCp st))) ∧
    (xWrites (rs_muls (rs_M st j) (rs_P st j) (rCp st))).Nodup ∧
    (∀ it ∈ rs_unps (rs_base st j + 16) (rs_M st j), ∀ r ∈ it.reads,
      r ∉ xWrites (rs_unps (rs_base st j + 16) (rs_M st j))) ∧
    (xWrites (rs_unps (rs_base st j + 16) (rs_M st j))).Nodup ∧
    xReadsB (rs_dom st j) (rs_items st j) = true ∧ xLocalB (rs_items st j) = true ∧
    (∀ r ∈ rs_keys st j, r ∉ xWrites (rs_items st j)) ∧
    rCp st ∉ xWrites (rs_muls (rs_M st j) (rs_P st j) (rCp st) ++
      rs_unps (rs_base st j + 16) (rs_M st j)) ∧
    (j.val ≠ 0 → rCp st ∉ xWrites (rs_ph1L st j)) ∧
    (∀ q : Fin 8, ∀ h : Fin 2, rs_base st j + 16 + 2 * (7 - q.val) + h.val ∈
      xWrites (rs_items st j)) ∧
    rCp st ∈ xWrites (rs_items st j) ++ rs_dom st j := by
  fin_cases st <;> fin_cases j <;> decide +kernel

/-- The items' instructions follow each other from `pc` in a code table. -/
@[expose] def rs_codeP (path : List (Nat × Instr)) : Nat → List XItem → Bool
  | _, [] => true
  | pc, it :: its => OItem.instrB (path.lookup pc) it.op && rs_codeP path (pc + 1) its

theorem rs_mem_lookup {a : Nat} {b : Instr} : ∀ {l : List (Nat × Instr)}, l.lookup a = some b →
    (a, b) ∈ l
  | [], h => by simp at h
  | (k, v) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      obtain rfl := beq_iff_eq.mp hk
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (rs_mem_lookup h)

theorem rs_xCodeB {path : List (Nat × Instr)} (hp : checkCodeTable kernel path) :
    ∀ (pc : Nat) (items : List XItem), rs_codeP path pc items = true →
      xCodeB kernel pc items = true
  | _, [], _ => rfl
  | pc, it :: its, h => by
    simp only [rs_codeP, Bool.and_eq_true] at h
    simp only [xCodeB, Bool.and_eq_true]
    refine ⟨?_, rs_xCodeB hp (pc + 1) its h.2⟩
    have h1 := h.1
    cases hl : path.lookup pc with
    | none => rw [hl] at h1; simp [OItem.instrB] at h1
    | some ins =>
      rw [hl] at h1
      have hm : (pc, ins) ∈ path := rs_mem_lookup hl
      unfold XItem.codeB
      rw [codeTable_getElem? hp hm]
      exact h1

set_option maxRecDepth 100000 in
theorem rs_code_run (st : Fin 2) (j : Fin 8) : ∃ path, checkCodeTable kernel path ∧
    rs_codeP path ((Site.rld st j).pc + 1) (rs_items st j) = true := by
  fin_cases st <;> fin_cases j
  · exact ⟨_, Cert.Paths7.path_tc_35_to_tc_36_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_37_to_tc_38_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_39_to_tc_40_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_41_to_tc_42_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_43_to_tc_44_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_45_to_tc_46_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_47_to_tc_48_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_49_to_tc_50_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths7.path_tc_52_to_tc_53_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_54_to_tc_55_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_56_to_tc_57_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_58_to_tc_59_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_60_to_tc_61_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_62_to_tc_63_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_64_to_tc_65_ok, by decide +kernel⟩
  · exact ⟨_, Cert.Paths8.path_tc_66_to_tc_67_ok, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem rs_pc_rst (st : Fin 2) (j : Fin 8) :
    (Site.rld st j).pc + 1 + (rs_items st j).length = (Site.rst st j).pc := by
  fin_cases st <;> fin_cases j <;> decide

theorem rs_rLd {st : Fin 2} {j : Fin 8} {ds : List Nat} (hlen : ds.length = 16)
    (hv : ∀ p : Fin 16, ds.getD p.val 0 = rs_base st j + p.val)
    (hcode : kernel.code[(Site.rld st j).pc]? = some ⟨none, .tcLd ds (rTm st j) .s32x32b none⟩)
    (p : Fin 16) : rLd st j p = rs_base st j + p.val := by
  rw [rLd, rs_regAt_tcLd hcode, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD, hv]

theorem rs_rRs {st : Fin 2} {j : Fin 8} {ss : List Opnd}
    (hv : ∀ q : Fin 8, ∀ h : Fin 2,
      (opndRegs ss).getD (2 * q.val + h.val) 0 = rs_base st j + 16 + 2 * (7 - q.val) + h.val)
    (hcode : kernel.code[(Site.rst st j).pc]? = some ⟨none, .tcSt (rTm st j) ss .s32x32b⟩)
    (q : Fin 8) (h : Fin 2) : rRs st j q h = rs_base st j + 16 + 2 * (7 - q.val) + h.val := by
  unfold rRs regAt
  rw [hcode]
  show (rTm st j :: opndRegs ss).getD (1 + 2 * q.val + h.val) 0 = _
  rw [show 1 + 2 * q.val + h.val = (2 * q.val + h.val) + 1 by omega, List.getD_cons_succ, hv]

/-! ### The registers around a chunk's run -/

theorem rs_regs_rldW (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ)
    (o : List Value) : regsOf L g ⟨.rldW st j, i, tt, aw, a, o⟩ =
      regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ ++
        (List.finRange 16).map fun p => (rLd st j p, o.getD p.val (b32 0)) := by
  simp [regsOf, innerRegs, rcPair]

theorem rs_al_mem (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ) (o : List Value) :
    (rAl st, aw) ∈ regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ := by
  simp [regsOf, innerRegs]

theorem rs_cp_mem (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ) (o : List Value)
    (hj : j.val ≠ 0) : (rCp st, joinValue aw aw) ∈ regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ := by
  simp [regsOf, innerRegs, hj, rcPair]

theorem rs_regs_rst (st : Fin 2) (j : Fin 8) (i tt : Nat) (aw : Value) (a : ℝ) (o : List Value)
    {p : Nat × Value} (hp : p ∈ regsOf L g ⟨.rst st j, i, tt, aw, a, o⟩) :
    p ∈ regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩ ∨ p = (rCp st, joinValue aw aw) ∨
      ∃ q h, p = (rRs st j q h, rs ⟨.rst st j, i, tt, aw, a, o⟩ q.val h.val) := by
  simp only [regsOf, innerRegs, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false, rcPair] at hp ⊢
  rcases hp with (hp | hp) | (hp | hp | hp) | ⟨q, h, rfl⟩
  · exact .inl (.inl (.inl hp))
  · exact .inl (.inl (.inr hp))
  · exact .inl (.inr (.inl (.inl hp)))
  · exact .inl (.inr (.inl (.inr hp)))
  · exact .inr (.inl hp)
  · exact .inr (.inr ⟨q, h, rfl⟩)

theorem rs_xReq (V : Nat → Value) : ∀ items : List XItem, (∀ it ∈ items, RsKind it) →
    xReq V items = true
  | [], _ => rfl
  | it :: its, hk => by
    simp only [xReq, Bool.and_eq_true]
    refine ⟨?_, rs_xReq _ its fun it' h => hk it' (List.mem_cons_of_mem _ h)⟩
    rcases hk it List.mem_cons_self with ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl

theorem rs_xFinal_other {r : Nat} : ∀ (items : List XItem) (V : Nat → Value),
    (∀ it ∈ items, RsKind it) → r ∉ xWrites items → xFinal V items r = V r
  | [], _, _, _ => rfl
  | it :: its, V, hk, hr => by
    have hr' : r ∉ it.writes ∧ r ∉ xWrites its := by
      simpa [xWrites, List.flatMap_cons] using hr
    show xFinal (it.upd V) its r = V r
    rw [rs_xFinal_other its _ (fun it' h => hk it' (List.mem_cons_of_mem _ h)) hr'.2,
      rs_upd_other (hk it List.mem_cons_self) hr'.1]

theorem rs_pc_ge (st : Fin 2) (j : Fin 8) : 3700 ≤ (Site.rld st j).pc := by
  fin_cases st <;> fin_cases j <;> decide

theorem rs_kind_items (st : Fin 2) (j : Fin 8) : ∀ it ∈ rs_items st j, RsKind it := by
  intro it h
  simp only [rs_items, rs_ph1L, List.mem_append] at h
  rcases h with (h | h) | h | h
  · exact rs_kind_packs it h
  · exact rs_kind_ex it h
  · exact rs_kind_muls it h
  · exact rs_kind_unps it h

/-- **The wait of a rescale load and the products of its chunk**: the products reach the
chunk's store when the chunk is accepted, and the thread is dead otherwise. -/
theorem step_rldW (st : Fin 2) (j : Fin 8) (d : D) (hs : d.site = .rldW st j) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, aw, a, o⟩ := d
  simp only at hs; subst hs
  obtain ⟨ds, hlen, -, -, hdv, hcode⟩ := rs_code_rld st j
  obtain ⟨ss, hsv, hscode⟩ := rs_code_rst st j
  obtain ⟨path, hpath, hcp⟩ := rs_code_run st j
  obtain ⟨f1R, f1W, f2R, f2W, f3R, f3W, fRd, fLoc, fKeys, fC23, fC1, fRs, fCd⟩ := rs_facts st j
  refine ⟨fun _ => ⟨_, hcode, rfl, fun _ _ => rfl⟩, ?_⟩
  intro t e u ins hat hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  obtain ⟨rfl, rfl⟩ := fires_tcLd_wait (A := asms) (by rw [atD_pc hat]; exact rs_tcLdWait st j)
    (by rw [atD_sub hat]; simp [Site.sub]) hf
  have hb : aw.bytes = 4 := by
    obtain ⟨b, hb⟩ := hi.alpha rfl
    exact rs_ltOne_bytes hb
  obtain ⟨hpc, hsub, hacc, hfl, hR⟩ := hat
  have hreg := rs_holds_iff.mp hR
  have hregd : ∀ p ∈ regsOf L g ⟨.rld st j, i, tt, aw, a, o⟩, t.regs p.1 = some p.2 :=
    fun p hp => hreg p (by rw [rs_regs_rldW]; exact List.mem_append_left _ hp)
  set V : Nat → Value := fun r => (t.regs r).getD (b32 0) with hV
  have hVof : ∀ {r v}, t.regs r = some v → V r = v := fun h => by simp [hV, h]
  have hload : ∀ k < 16, t.regs (rs_base st j + k) = some (o.getD k (b32 0)) := by
    intro k hk
    have := hreg (rLd st j ⟨k, hk⟩, o.getD k (b32 0)) (by
      rw [rs_regs_rldW]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩))
    rwa [rs_rLd hlen hdv hcode] at this
  have hd : ∀ r ∈ rs_dom st j, (PTX.next t).regs r = some (V r) := by
    intro r hr
    simp only [rs_dom, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
    show t.regs r = some (V r)
    rcases hr with ⟨k, hk, rfl⟩ | rfl
    · rw [hload k hk, hVof (hload k hk)]
    · split
      · have := hregd _ (rs_al_mem st j i tt aw a o); rw [this, hVof this]
      · rename_i hj
        have := hregd _ (rs_cp_mem st j i tt aw a o hj); rw [this, hVof this]
  have hu0 : ({ PTX.next t with sub := 0 } : TState).pc = (Site.rld st j).pc + 1 := by
    simp only [PTX.next]; rw [hpc]; rfl
  have hrun := xRun (K := kernel) (A := asms) (L := L) (g := g) (rs_items st j) V (rs_dom st j)
    { PTX.next t with sub := 0 } (by rw [hu0]; exact rs_xCodeB hpath _ _ hcp) hfl hd fRd
    (rs_xReq V _ (rs_kind_items st j)) fLoc
    (rs_xrules _ _ (by rw [hu0]; have := rs_pc_ge st j; omega) (rs_kind_items st j))
  -- the three phases
  have p1 := rs_ph1 (V := V) f1R f1W
  rw [show rs_packs (rs_P st j) (rs_base st j) ++ rs_ex (rCp st) (rAl st) (decide (j.val = 0)) =
    rs_ph1L st j from rfl] at p1
  have p2 := rs_ph2 (V := xFinal V (rs_ph1L st j)) f2R f2W
  have p3 := rs_ph3 (V := xFinal (xFinal V (rs_ph1L st j))
    (rs_muls (rs_M st j) (rs_P st j) (rCp st))) f3R f3W
  have hfin : ∀ r, xFinal V (rs_items st j) r = xFinal (xFinal (xFinal V (rs_ph1L st j))
      (rs_muls (rs_M st j) (rs_P st j) (rCp st))) (rs_unps (rs_base st j + 16) (rs_M st j)) r :=
    fun r => by rw [rs_items, rs_xFinal_append, rs_xFinal_append]
  have hV1C : xFinal V (rs_ph1L st j) (rCp st) = joinValue aw aw := by
    by_cases hj : j.val = 0
    · rw [p1.2.2.1 (by simp [hj])]
      have := hregd _ (rs_al_mem st j i tt aw a o); rw [hVof this]
    · rw [p1.2.2.2 _ (fC1 hj)]
      exact hVof (hregd _ (rs_cp_mem st j i tt aw a o hj))
  have hV1P : ∀ q < 8, xFinal V (rs_ph1L st j) (rs_P st j + (7 - q)) =
      joinValue (o.getD (2 * q) (b32 0)) (o.getD (2 * q + 1) (b32 0)) := by
    intro q hq
    rw [p1.2.1 q hq, hVof (hload (2 * q) (by omega)),
      show rs_base st j + 2 * q + 1 = rs_base st j + (2 * q + 1) by omega,
      hVof (hload (2 * q + 1) (by omega))]
  have hcond : xCond V (rs_items st j) ↔ chunkOk o (joinValue aw aw) = true := by
    rw [rs_items, rs_xCond_append, rs_xCond_append, p1.1, p2.1, p3.1]
    simp only [chunkOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      rs_toBool, hV1C]
    constructor
    · rintro ⟨⟨hL, -⟩, hM, -⟩ q hq
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [← hVof (hload _ (by omega))]; exact hL _ (by omega)
      · rw [← hVof (hload _ (by omega))]; exact hL _ (by omega)
      · rw [← hV1P q hq]; exact hM q hq
    · intro H
      refine ⟨⟨fun k hk => ?_, fun _ => ?_⟩, fun q hq => ?_, fun q hq => ?_⟩
      · rw [hVof (hload k hk)]
        rcases Nat.mod_two_eq_zero_or_one k with h2 | h2
        · have := (H (k / 2) (by omega)).1.1
          rwa [show 2 * (k / 2) = k by omega] at this
        · have := (H (k / 2) (by omega)).1.2
          rwa [show 2 * (k / 2) + 1 = k by omega] at this
      · have := hregd _ (rs_al_mem st j i tt aw a o); rw [hVof this]; exact hb
      · rw [hV1P q hq]; exact (H q hq).2
      · rw [p2.2.1 q hq, hV1P q hq, hV1C]
        obtain ⟨v, hv⟩ := (H q hq).2
        obtain ⟨x, y, rfl, hx, hy⟩ := rs_mulE_pair hv
        rw [hv]
        exact ⟨by simp [okVal, Value.bytes, hx, hy], hx, hy⟩
  by_cases hok : chunkOk o (joinValue aw aw) = true
  · have hn : (machine L g).next ⟨.rldW st j, i, tt, aw, a, o⟩
        ⟨(machine L g).pc ⟨.rldW st j, i, tt, aw, a, o⟩, .tc .waitLd⟩ =
        some (some ⟨.rst st j, i, tt, aw, a, o⟩) := by
      simp [machine, next, rcPair, hb, hok]
    obtain ⟨t', hrun', hpc', hsub', hacc', hfl', hfr', hw'⟩ := hrun.1 (hcond.mpr hok)
    refine .inl (.inr ⟨_, t', hn, run_rtg hrun', SiteMachine.good_of_atD ?_ (by inv_tac hi)⟩)
    refine ⟨by rw [hpc', hu0, ← rs_pc_rst st j], by rw [hsub']; rfl, by rw [hacc']; exact hacc,
      by rw [hfl']; exact hfl, rs_holds_iff.mpr fun p hp => ?_⟩
    rcases rs_regs_rst st j i tt aw a o hp with hp | rfl | ⟨q, h, rfl⟩
    · have hk : p.1 ∈ rs_keys st j := by
        rw [← rs_keys_eq (L := L) (g := g) st j i tt aw a o]
        exact List.mem_map_of_mem hp
      rw [hfr' _ (fKeys _ hk)]
      exact hregd p hp
    · show t'.regs (rCp st) = some (joinValue aw aw)
      rw [hw' _ fCd, hfin, rs_xFinal_other _ _ rs_kind_unps
        (fun hm => fC23 (by rw [rs_xWrites_append]; exact List.mem_append_right _ hm)),
        rs_xFinal_other _ _ rs_kind_muls
        (fun hm => fC23 (by rw [rs_xWrites_append]; exact List.mem_append_left _ hm)), hV1C]
    · show t'.regs (rRs st j q h) = some (rs ⟨.rst st j, i, tt, aw, a, o⟩ q.val h.val)
      rw [rs_rRs hsv hscode, hw' _ (List.mem_append_left _ (fRs q h)), hfin]
      have hq := q.isLt
      have e3 := p3.2 q hq
      rw [p2.2.1 q hq, hV1P q hq, hV1C] at e3
      simp only [rs, rcPair, prodV]
      rcases Fin.exists_fin_two.mp ⟨h, rfl⟩ with rfl | rfl
      · simp only [Fin.val_zero, add_zero, ↓reduceIte]
        rw [e3.1]; rfl
      · simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
        rw [e3.2]; rfl
  · have hn : (machine L g).next ⟨.rldW st j, i, tt, aw, a, o⟩
        ⟨(machine L g).pc ⟨.rldW st j, i, tt, aw, a, o⟩, .tc .waitLd⟩ = none := by
      simp [machine, next, rcPair, hok]
    exact .inr ⟨hn, hrun.2 fun hc => hok (hcond.mp hc)⟩

end

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Correction
