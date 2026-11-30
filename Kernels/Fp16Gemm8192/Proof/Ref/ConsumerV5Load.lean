-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Consumer
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Entry
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.SiteStep.Tma
import Tactics.ExecRun

public section

/-! # Pure-PCC v5.3 consumer Tensor Memory loads, f32→f16x2 conversions, and accArrive
(`Ref/ConsumerV5Load.lean`)

Discharges all 16 `load j` and all 16 `loadWait j` (+ 8 `cvt.rn.f16x2.f32` conversions per chunk)
parametrically over `j : Fin 16` with zero `fin_cases` bloat, plus `accArrive`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Consumer
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Cert

noncomputable section

/-! ## Parametric code & register-disjointness certificates over `j : Fin 16` -/

private theorem regAt_shard? {pc : Nat} {f : Instr → Nat}
    (hle : Cert.Shard4.basePc ≤ pc)
    (hlt : pc - Cert.Shard4.basePc < Cert.Shard4.shardCode.length) :
    regAt pc f = (Cert.Shard4.shardCode[pc - Cert.Shard4.basePc]?.map f).getD 0 := by
  have hcode := PTX.V5.Cert.codeSlice_getElem? Cert.Shard4.shardCode_ok hlt
  rw [show Cert.Shard4.basePc + (pc - Cert.Shard4.basePc) = pc by omega] at hcode
  rw [List.getElem?_eq_getElem hlt]
  simp [regAt, hcode]

private def ldDstsShard (j : Fin 16) : List Nat :=
  (List.finRange 16).map fun p =>
    (Cert.Shard4.shardCode[Ref.refPcs.consPc (.load j) - Cert.Shard4.basePc]?.map
      (tcDstReg p.val)).getD 0

private def packRegShard (j : Fin 16) (p : Fin 8) : Nat :=
  let k : Fin 8 := ⟨j.val / 2, by omega⟩
  let i : Fin 4 := ⟨2 * (j.val % 2) + p.val / 4, by omega⟩
  let el : Fin 4 := ⟨p.val % 4, by omega⟩
  (Cert.Shard4.shardCode[Ref.refPcs.consPc (.store k i 0) - Cert.Shard4.basePc]?.map
    (memSrcReg el.val)).getD 0

private def tcAddrShard (j : Fin 16) : Nat :=
  (Cert.Shard4.shardCode[Ref.refPcs.consPc (.load j) - Cert.Shard4.basePc]?.map tcAddrReg).getD 0

private theorem rTcAddr_shard (j : Fin 16) : rTcAddr j = tcAddrShard j := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.load j) := by revert j; decide +kernel
  have hlt : Ref.refPcs.consPc (.load j) - Cert.Shard4.basePc < Cert.Shard4.shardCode.length := by
    revert j; decide +kernel
  rw [rTcAddr, tcAddrShard]
  exact regAt_shard? hle hlt

private theorem rTcDst_shard (j : Fin 16) (p : Fin 16) :
    rTcDst j p = (ldDstsShard j).getD p.val 0 := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.load j) := by revert j; decide +kernel
  have hlt : Ref.refPcs.consPc (.load j) - Cert.Shard4.basePc < Cert.Shard4.shardCode.length := by
    revert j; decide +kernel
  rw [rTcDst, regAt_shard? hle hlt, ldDstsShard]
  simp [List.getD_eq_getElem?_getD, p.isLt]

private theorem rPackReg_shard (j : Fin 16) (p : Fin 8) : rPackReg j p = packRegShard j p := by
  let k : Fin 8 := ⟨j.val / 2, by omega⟩
  let i : Fin 4 := ⟨2 * (j.val % 2) + p.val / 4, by omega⟩
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.store k i 0) := by
    revert j p; decide +kernel
  have hlt : Ref.refPcs.consPc (.store k i 0) - Cert.Shard4.basePc <
      Cert.Shard4.shardCode.length := by
    revert j p; decide +kernel
  rw [rPackReg, rStoreSrc, packRegShard]
  exact regAt_shard? hle hlt

private def cvtTriplesShard (j : Fin 16) : List (Nat × Nat × Nat) :=
  (List.finRange 8).map fun p =>
    (packRegShard j p,
      (ldDstsShard j).getD (2 * p.val + 1) 0,
      (ldDstsShard j).getD (2 * p.val) 0)

private def isTcLd (dsts : List Nat) (ta : Nat) : Option Instr → Bool
  | some ⟨none, .tcLd ds a .s32x32b none⟩ => ds == dsts && a == ta
  | _ => false

private theorem isTcLd_eq {dsts : List Nat} {ta : Nat} {o : Option Instr}
    (h : isTcLd dsts ta o = true) : o = some ⟨none, .tcLd dsts ta .s32x32b none⟩ := by
  cases o with
  | none => cases h
  | some ins =>
    rcases ins with ⟨g, op⟩
    cases g <;> cases op <;> simp [isTcLd] at h
    case none.tcLd ds a sh m =>
      cases sh <;> cases m <;> simp at h
      obtain ⟨rfl, rfl⟩ := h; rfl

private def isTcWaitLd : Option Instr → Bool
  | some ⟨none, .tcWaitLd⟩ => true
  | _ => false

private theorem isTcWaitLd_eq {o : Option Instr} (h : isTcWaitLd o = true) :
    o = some ⟨none, .tcWaitLd⟩ := by
  cases o with
  | none => cases h
  | some ins =>
    rcases ins with ⟨g, op⟩
    cases g <;> cases op <;> simp [isTcWaitLd] at h; rfl

private def isCvtPair (d a b : Nat) : Option Instr → Bool
  | some ⟨none, .cvt c⟩ => c == Flow.cvtPairInstr d a b
  | _ => false

private theorem isCvtPair_eq {d a b : Nat} {o : Option Instr} (h : isCvtPair d a b o = true) :
    o = some ⟨none, .cvt (Flow.cvtPairInstr d a b)⟩ := by
  cases o with
  | none => cases h
  | some ins =>
    rcases ins with ⟨g, op⟩
    cases g <;> cases op <;> simp [isCvtPair] at h
    case none.cvt c => subst h; rfl

private def checkLoadChunk (j : Fin 16) : Bool :=
  let pcLd := Ref.refPcs.consPc (.load j)
  let pcWt := Ref.refPcs.consPc (.loadWait j)
  let b := Cert.Shard4.basePc
  let dsts := ldDstsShard j
  let ta := tcAddrShard j
  let cs := cvtTriplesShard j
  decide (b ≤ pcLd ∧ b ≤ pcWt ∧ pcWt = pcLd + 1) &&
  isTcLd dsts ta Cert.Shard4.shardCode[pcLd - b]? &&
  isTcWaitLd Cert.Shard4.shardCode[pcWt - b]? &&
  decide (dsts.Nodup) &&
  decide (Flow.CvtFresh cs) &&
  ((List.finRange 8).all fun p =>
    let c := cs.getD p.val (0, 0, 0)
    isCvtPair c.1 c.2.1 c.2.2 Cert.Shard4.shardCode[pcWt + 1 + p.val - b]?) &&
  (dsts.all fun r =>
    r != 47 && r != 48 && r != 894 && notSetupReg r &&
    r != 887 && r != 888 && r != 889 && r != 890 && r != 892 && r != 891 && r != 143 && r != 11 &&
    (List.finRange 16).all fun j' =>
      (List.finRange 8).all fun p' => r != packRegShard j' p') &&
  ((cs.map Prod.fst).all fun r =>
    r != 47 && r != 48 && r != 894 && notSetupReg r &&
    r != 887 && r != 888 && r != 889 && r != 890 && r != 892 && r != 891 && r != 143 && r != 11 &&
    (List.finRange 16).all fun j' =>
      if j'.val < j.val then (List.finRange 8).all fun p' => r != packRegShard j' p' else true)

private theorem all_loadChunks_ok : ∀ j : Fin 16, checkLoadChunk j = true := by
  decide +kernel

private theorem code_load_j (j : Fin 16) :
    kernel.code[Ref.refPcs.consPc (.load j)]? =
      some ⟨none, .tcLd (ldDstsShard j) (tcAddrShard j) .s32x32b none⟩ := by
  have h := all_loadChunks_ok j
  unfold checkLoadChunk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hget := isTcLd_eq h.1.1.1.1.1.1.2
  have hle := h.1.1.1.1.1.1.1.1
  have hlt : Ref.refPcs.consPc (.load j) - Cert.Shard4.basePc < Cert.Shard4.shardCode.length :=
    (List.getElem?_eq_some_iff.mp hget).1
  have hcode := PTX.V5.Cert.codeSlice_getElem? Cert.Shard4.shardCode_ok hlt
  rwa [show Cert.Shard4.basePc + (Ref.refPcs.consPc (.load j) - Cert.Shard4.basePc) =
      Ref.refPcs.consPc (.load j) by omega, ← List.getElem?_eq_getElem hlt, hget] at hcode

private theorem code_loadWait_j (j : Fin 16) :
    kernel.code[Ref.refPcs.consPc (.loadWait j)]? = some ⟨none, .tcWaitLd⟩ := by
  have h := all_loadChunks_ok j
  unfold checkLoadChunk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hget := isTcWaitLd_eq h.1.1.1.1.1.2
  have hle := h.1.1.1.1.1.1.1.2.1
  have hlt : Ref.refPcs.consPc (.loadWait j) - Cert.Shard4.basePc < Cert.Shard4.shardCode.length :=
    (List.getElem?_eq_some_iff.mp hget).1
  have hcode := PTX.V5.Cert.codeSlice_getElem? Cert.Shard4.shardCode_ok hlt
  rwa [show Cert.Shard4.basePc + (Ref.refPcs.consPc (.loadWait j) - Cert.Shard4.basePc) =
      Ref.refPcs.consPc (.loadWait j) by omega, ← List.getElem?_eq_getElem hlt, hget] at hcode

/-- The `tcgen05.ld` instruction at `load j` has 16 destination registers and `.s32x32b` shape. -/
theorem code_load_spec (j : Fin 16) :
    ∃ ds ta, ds.length = 16 ∧
      kernel.code[Ref.refPcs.consPc (.load j)]? = some ⟨none, .tcLd ds ta .s32x32b none⟩ :=
  ⟨ldDstsShard j, tcAddrShard j, by simp [ldDstsShard], code_load_j j⟩

/-- The `tcgen05.wait::ld` instruction at `loadWait j`. -/
theorem code_wait (j : Fin 16) :
    kernel.code[Ref.refPcs.consPc (.loadWait j)]? = some ⟨none, .tcWaitLd⟩ :=
  code_loadWait_j j

private theorem pc_loadWait_eq (j : Fin 16) :
    Ref.refPcs.consPc (.loadWait j) = Ref.refPcs.consPc (.load j) + 1 := by
  have h := all_loadChunks_ok j
  unfold checkLoadChunk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.2.2

private theorem pc_load_succ (j : Fin 16) (hj : j.val + 1 < 16) :
    Ref.refPcs.consPc (.loadWait j) + 1 + 8 = Ref.refPcs.consPc (.load ⟨j.val + 1, hj⟩) := by
  revert j hj; decide +kernel

private theorem ldDsts_nodup (j : Fin 16) : (ldDstsShard j).Nodup := by
  have h := all_loadChunks_ok j
  unfold checkLoadChunk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2

private theorem cvtFresh_j (j : Fin 16) : Flow.CvtFresh (cvtTriplesShard j) := by
  have h := all_loadChunks_ok j
  unfold checkLoadChunk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

private theorem cvtCode_j (j : Fin 16) :
    Flow.CvtCode kernel (Ref.refPcs.consPc (.loadWait j) + 1) (cvtTriplesShard j) := by
  have h := all_loadChunks_ok j
  unfold checkLoadChunk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hle := h.1.1.1.1.1.1.1.2.1
  have hstep : ∀ p : Fin 8,
      kernel.code[Ref.refPcs.consPc (.loadWait j) + 1 + p.val]? =
        some ⟨none, .cvt (Flow.cvtPairInstr
          ((cvtTriplesShard j).getD p.val (0, 0, 0)).1
          ((cvtTriplesShard j).getD p.val (0, 0, 0)).2.1
          ((cvtTriplesShard j).getD p.val (0, 0, 0)).2.2)⟩ := by
    intro p
    have hget := isCvtPair_eq (h.1.1.2 p (List.mem_finRange p))
    have hlt : Ref.refPcs.consPc (.loadWait j) + 1 + p.val - Cert.Shard4.basePc <
        Cert.Shard4.shardCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hcode := PTX.V5.Cert.codeSlice_getElem? Cert.Shard4.shardCode_ok hlt
    rwa [show Cert.Shard4.basePc + (Ref.refPcs.consPc (.loadWait j) + 1 + p.val -
        Cert.Shard4.basePc) = Ref.refPcs.consPc (.loadWait j) + 1 + p.val by omega,
      ← List.getElem?_eq_getElem hlt, hget] at hcode
  have hlen : (cvtTriplesShard j).length = 8 := by simp [cvtTriplesShard]
  suffices ∀ (k : Nat) (hk : k ≤ 8),
      Flow.CvtCode kernel (Ref.refPcs.consPc (.loadWait j) + 1 + (8 - k))
        ((cvtTriplesShard j).drop (8 - k)) by
    simpa using this 8 (le_refl 8)
  intro k
  induction k with
  | zero =>
    intro _
    rw [show (cvtTriplesShard j).drop (8 - 0) = [] by rw [List.drop_eq_nil_iff]; omega]
    trivial
  | succ k ih =>
    intro hk
    have hi : 8 - (k + 1) < (cvtTriplesShard j).length := by omega
    rw [List.drop_eq_getElem_cons hi]
    refine ⟨?_, ?_⟩
    · have hp := hstep ⟨8 - (k + 1), by omega⟩
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hp
      exact hp
    · have hnext := ih (by omega)
      rw [show Ref.refPcs.consPc (.loadWait j) + 1 + (8 - (k + 1)) + 1 =
          Ref.refPcs.consPc (.loadWait j) + 1 + (8 - k) by omega,
        show 8 - (k + 1) + 1 = 8 - k by omega]
      exact hnext

private theorem rAccArrAddr_eq : rAccArrAddr = Cert.Regs.reg_mbarArrive_13_addr := by
  simp [rAccArrAddr, regAt, Ref.refPcs, Cert.Shard4.code_mbarArrive_13,
    Cert.Shard4.instr_mbarArrive_13, mbarAddrReg, Cert.Regs.reg_mbarArrive_13_addr]

private theorem rAccArrBase_eq_l : rAccArrBase = Cert.Regs.reg_mbarArrive_13_addr_lhs := by
  have h := codeTable_at Cert.Paths4.path_entry_221_ok (i := 9) rfl
  simp [rAccArrBase, regAt, Ref.refPcs, h, mapaSrc0Reg, opndReg,
    Cert.Regs.reg_mbarArrive_13_addr_lhs]

private theorem rAccArrGuard_eq : rAccArrGuard = Cert.Regs.reg_mbarArrive_13_guard := by
  simp [rAccArrGuard, regAt, Ref.refPcs, Cert.Shard4.code_mbarArrive_13,
    Cert.Shard4.instr_mbarArrive_13, guardReg, Cert.Regs.reg_mbarArrive_13_guard]

/-! ## `setRegs` helpers for `tcgen05.ld` -/

private theorem setRegs_get_not_mem (t : TState) (ds : List Nat) (vs : List Value) (r : Nat)
    (h : r ∉ ds) : (setRegs t ds vs).regs r = t.regs r := by
  induction ds generalizing t vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.mem_cons, not_or] at h
      simp only [setRegs]
      rw [ih _ _ h.2]
      simp [setReg, Function.update_of_ne h.1]

private theorem setRegs_get_mem (t : TState) (ds : List Nat) (vs : List Value)
    (hnd : ds.Nodup) (hlen : vs.length = ds.length) (i : Nat) (hi : i < ds.length) :
    (setRegs t ds vs).regs ds[i] = some vs[i] := by
  induction ds generalizing t vs i with
  | nil => simp at hi
  | cons d ds ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, setRegs]
        rw [setRegs_get_not_mem _ _ _ _ hnd.1]
        simp [setReg]
      | succ i =>
        simp only [List.getElem_cons_succ, setRegs]
        exact ih _ _ hnd.2 hlen i (by simpa using hi)

private theorem setRegs_pc (t : TState) (ds : List Nat) (vs : List Value) :
    (setRegs t ds vs).pc = t.pc := by
  induction ds generalizing t vs with
  | nil => rfl
  | cons d ds ih => cases vs with | nil => rfl | cons v vs => exact ih _ _

private theorem setRegs_sub (t : TState) (ds : List Nat) (vs : List Value) :
    (setRegs t ds vs).sub = t.sub := by
  induction ds generalizing t vs with
  | nil => rfl
  | cons d ds ih => cases vs with | nil => rfl | cons v vs => exact ih _ _

private theorem setRegs_acc (t : TState) (ds : List Nat) (vs : List Value) :
    (setRegs t ds vs).acc = t.acc := by
  induction ds generalizing t vs with
  | nil => rfl
  | cons d ds ih => cases vs with | nil => rfl | cons v vs => exact ih _ _

private theorem setRegs_fault (t : TState) (ds : List Nat) (vs : List Value) :
    (setRegs t ds vs).fault = t.fault := by
  induction ds generalizing t vs with
  | nil => rfl
  | cons d ds ih => cases vs with | nil => rfl | cons v vs => exact ih _ _

/-! ## Event-spec lemmas for Load & AccArrive sites -/

private theorem prod_no_tcLdWait (pc : Nat) :
    List.any Prod (·.tcLdWait pc) = false := by
  simp [Assumptions.idealArith, Assumptions.clusterMbar, Assumption.clusterScopeMbarAt,
    Assumptions.pollAgree, Assumption.pollAgreeAt]

private theorem tcAddrOk_load {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (j : Fin 16)
    (_hpre : Pre P L mem0) (htid : tidOf L g < 256) :
    tcDataAddressOk L g .s32x32b (256 * (tidOf L g / 32 / 4) + 16 * j.val) = true := by
  simp [tcDataAddressOk, TcShape.splitOk, tmemLaneFieldOk, TcShape.lanes]
  left; omega

private theorem tmpl_load_exact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t : TState} {ins : Instr} (j : Fin 16) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .load j) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op =
      .tcLd (256 * (tidOf L g / 32 / 4) + 16 * j.val) 16 .s32x32b
        (fun vals => setRegs (PTX.next t) (ldDstsShard j) vals) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat hc ⊢; subst hs
  have hta : t.regs (tcAddrShard j) = some (b32 (256 * (tidOf L g / 32 / 4) + 16 * j.val)) := by
    rw [← rTcAddr_shard j]; exact hat.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 j
  have hlen : (ldDstsShard j).length = 16 := by simp [ldDstsShard]
  have htmpl := tmpl_tc_ld (A := Prod) hc (code_load_j j) (prod_no_tcLdWait t.pc)
    (fun _ h => by cases h) (by rw [hpre.block]) hta (by omega)
    (by rw [hlen]; decide) (tcAddrOk_load j hpre htid)
  simpa [hlen] using htmpl

/-- Exact event template of `load j` for all `j : Fin 16` (no-UB under `Pre` and `tid < 256`). -/
theorem tmpl_load {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (j : Fin 16) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .load j) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ k, eventTmpl Prod L g t ins.op =
      .tcLd (256 * (tidOf L g / 32 / 4) + 16 * j.val) 16 .s32x32b k :=
  ⟨_, tmpl_load_exact j hpre htid hs hat hc⟩

/-- Exact event template of `loadWait j` for all `j : Fin 16` (no-UB under `Pre`). -/
theorem tmpl_loadWait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (j : Fin 16) (hpre : Pre P L mem0) (hs : d.site = .loadWait j)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op = .tc .waitLd (PTX.next t) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hc ⊢; subst hs
  exact tmpl_tc_wait_ld hc (code_loadWait_j j) (by rw [hpre.block])

/-- Exact event template of `accArrive` (no-UB under `Pre` and `tid < 256`). -/
theorem tmpl_accArrive {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads) (htid : tidOf L g < 256)
    (hs : d.site = .accArrive) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ sc, eventTmpl Prod L g t ins.op =
      .arrive (Bar.loc L (2 * ((g / L.block) / 2)) ⟨.acc, tidOf L g / 32 / 4, false⟩) 0
        (PTX.next t) 1 true sc := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarArrive_13)
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hw2 : tidOf L g / 32 / 4 < 2 := by omega
  have hcta := cta_lt hpre hg
  have hpeer : 2 * (g / L.block / 2) < L.grid := by rw [hpre.grid] at hcta ⊢; omega
  have hsame : L.clusterOfCta (g / L.block) = L.clusterOfCta (2 * (g / L.block / 2)) := by
    rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre]; omega
  have haddr : t.regs Cert.Regs.reg_mbarArrive_13_addr =
      some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
        (BitVec.ofNat 64 (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88))) := by
    rw [← rAccArrAddr_eq]; exact hat.2.2.2.2.2.2.2.2.2.1
  have hm : mbarClusterLoc L g t Cert.Regs.reg_mbarArrive_13_addr 0 =
      .ok (Bar.loc L (2 * ((g / L.block) / 2)) ⟨.acc, tidOf L g / 32 / 4, false⟩) := by
    have hmod : (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88) % 18446744073709551616 =
        L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88 := Nat.mod_eq_of_lt (by omega)
    have hlt32 : L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88 < 4294967296 := by omega
    have hal8 : (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88) % 8 = 0 := by omega
    have hloc_eq : L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88 =
        L.sharedBase + (88 + 8 * (tidOf L g / 32 / 4)) := by omega
    simp [mbarClusterLoc, sharedEffAddr, readSharedAddress, readValue, readReg, haddr,
      Bar.loc, Bar.off,
        trunc32_ofNat_lt (n := L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88) (by omega),
      BitVec.toNat_ofNat, hmod, hlt32, hal8, hg, hpeer, hsame,
      bind, Except.bind, pure, Except.pure]
    omega
  have hbt := readBits_imm (L := L) (g := g) (t := t) (n := 0) (by decide)
  have hbc := readBits_imm (L := L) (g := g) (t := t) (n := 1) (by decide)
  obtain ⟨sc, htmpl⟩ := tmpl_mbar_arrive_at (A := Prod) hc Cert.Shard4.code_mbarArrive_13
    (by simpa using hm) hbt hbc
  simpa [mbarStateDest] using ⟨sc, htmpl⟩

/-! ## Parametric step lemmas for `load j`, `loadWait j`, and `accArrive` -/

private theorem reg_nums_load :
    rTid = 47 ∧ rWarp = 48 ∧ rParam2 = 894 ∧
    rLead = 53 ∧ rClcBarId = 145 ∧ rOutBarId = 435 ∧ rAccWaitAddr = 157 ∧
    rAccArrBase = 431 ∧ rRowOff = 54 ∧ rStageBase 0 = 596 ∧ rStageBase 1 = 624 ∧
    (∀ j : Fin 16, rTcAddr j = 159 + 17 * j.val) ∧
    (∀ (b : Fin 2) (i : Fin 4), rStoreAddr b i = 573 + 28 * b.val + 5 * i.val) ∧
    rM = 887 ∧ rN = 888 ∧ rCp = 889 ∧ rAp = 890 ∧ rM' = 892 ∧ rN' = 891 ∧
    rX = 143 ∧ rEpiLeadPred 0 = 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rTid, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rWarp, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rParam2, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rLead, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rClcBarId, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rOutBarId, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rAccWaitAddr, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rAccArrBase, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rRowOff, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rStageBase, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rStageBase, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · intro j; rw [rTcAddr_shard j]; revert j; decide +kernel
  · intro b i
    rw [rStoreAddr]
    have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.store ⟨b.val, by omega⟩ i 0) := by
      revert b i; decide +kernel
    have hlt : Ref.refPcs.consPc (.store ⟨b.val, by omega⟩ i 0) - Cert.Shard4.basePc <
        Cert.Shard4.shardCode.length := by
      revert b i; decide +kernel
    exact (regAt_shard? hle hlt).trans (by revert b i; decide +kernel)
  · rw [rM, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rN, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rCp, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rAp, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rM', regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rN', regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rX, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel
  · rw [rEpiLeadPred, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel

private theorem frame_of_regs_eq {L : Launch} {g : Nat} {d d' : D} {t t' : TState}
    (hb : BaseRegs L g t) (hs : SetupRegs L g t) (hl : LoopRegs d t)
    (heq_base : ∀ r, r = 47 ∨ r = 48 ∨ r = 894 → t'.regs r = t.regs r)
    (heq_setup : ∀ r, notSetupReg r = false → t'.regs r = t.regs r)
    (heq_loop : ∀ r, r = 887 ∨ r = 888 ∨ r = 889 ∨ r = 890 ∨ r = 892 ∨ r = 891 ∨ r = 143 →
      t'.regs r = t.regs r)
    (hm : d'.m = d.m) (hn : d'.n = d.n) (hcp : d'.cp = d.cp) (hap : d'.ap = d.ap)
    (hm' : d'.m' = d.m') (hn' : d'.n' = d.n') (hx : d'.x = d.x)
    (hab : d'.afterBar = true → d.afterBar = true) :
    BaseRegs L g t' ∧ SetupRegs L g t' ∧ LoopRegs d' t' := by
  have rn := reg_nums_load
  refine ⟨⟨by rw [heq_base _ (.inl rn.1)]; exact hb.1,
           by rw [heq_base _ (.inr (.inl rn.2.1))]; exact hb.2.1,
           by rw [heq_base _ (.inr (.inr rn.2.2.1))]; exact hb.2.2⟩,
          ⟨by rw [heq_setup _ (by rw [rn.2.2.2.1]; decide)]; exact hs.1,
           by rw [heq_setup _ (by rw [rn.2.2.2.2.1]; decide)]; exact hs.2.1,
           by rw [heq_setup _ (by rw [rn.2.2.2.2.2.1]; decide)]; exact hs.2.2.1,
           by rw [heq_setup _ (by rw [rn.2.2.2.2.2.2.1]; decide)]; exact hs.2.2.2.1,
           by rw [heq_setup _ (by rw [rn.2.2.2.2.2.2.2.1]; decide)]; exact hs.2.2.2.2.1,
           by rw [heq_setup _ (by rw [rn.2.2.2.2.2.2.2.2.1]; decide)]; exact hs.2.2.2.2.2.1,
           by rw [heq_setup _ (by rw [rn.2.2.2.2.2.2.2.2.2.1]; decide)]; exact hs.2.2.2.2.2.2.1,
           by rw [heq_setup _ (by rw [rn.2.2.2.2.2.2.2.2.2.2.1]; decide)]; exact hs.2.2.2.2.2.2.2.1,
           fun j => by
             rw [heq_setup _ (by rw [rn.2.2.2.2.2.2.2.2.2.2.2.1 j]; revert j; decide)]
             exact hs.2.2.2.2.2.2.2.2.1 j,
           fun b i => by
             rw [heq_setup _ (by rw [rn.2.2.2.2.2.2.2.2.2.2.2.2.1 b i]; revert b i; decide)]
             exact hs.2.2.2.2.2.2.2.2.2 b i⟩,
          ⟨by rw [heq_loop _ (.inl rn.2.2.2.2.2.2.2.2.2.2.2.2.2.1), hm]; exact hl.1,
           by rw [heq_loop _ (.inr (.inl rn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)), hn]; exact hl.2.1,
           by
             rw [heq_loop _ (.inr (.inr (.inl rn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))), hcp]
             exact hl.2.2.1,
           by
             rw [heq_loop _ (.inr (.inr (.inr (.inl rn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))), hap]
             exact hl.2.2.2.1,
           fun h => by
             obtain ⟨h1, h2, h3⟩ := hl.2.2.2.2 (hab h)
             exact ⟨by rw [heq_loop _ (.inr (.inr (.inr (.inr (.inl
               rn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))))), hm']; exact h1,
                    by rw [heq_loop _ (.inr (.inr (.inr (.inr (.inr (.inl
                      rn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))), hn']; exact h2,
                    by rw [heq_loop _ (.inr (.inr (.inr (.inr (.inr (.inr
                      rn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))))), hx]; exact h3⟩⟩⟩

private theorem ldDsts_not_mem_core (j : Fin 16) :
    (∀ r ∈ ldDstsShard j,
      r ≠ 47 ∧ r ≠ 48 ∧ r ≠ 894 ∧ notSetupReg r = true ∧
      r ≠ 887 ∧ r ≠ 888 ∧ r ≠ 889 ∧ r ≠ 890 ∧ r ≠ 892 ∧ r ≠ 891 ∧ r ≠ 143 ∧ r ≠ 11 ∧
      ∀ (j' : Fin 16) (p' : Fin 8), r ≠ packRegShard j' p') := by
  have h := all_loadChunks_ok j
  unfold checkLoadChunk at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  intro r hr
  have h1 := h.1.2 r hr
  exact ⟨h1.1.1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.1.2,
    h1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2,
    h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2,
    fun j' p' => h1.2 j' (List.mem_finRange j') p' (List.mem_finRange p')⟩

private theorem cvtDsts_not_mem_core (j : Fin 16) :
    (∀ r ∈ (cvtTriplesShard j).map Prod.fst,
      r ≠ 47 ∧ r ≠ 48 ∧ r ≠ 894 ∧ notSetupReg r = true ∧
      r ≠ 887 ∧ r ≠ 888 ∧ r ≠ 889 ∧ r ≠ 890 ∧ r ≠ 892 ∧ r ≠ 891 ∧ r ≠ 143 ∧ r ≠ 11 ∧
      ∀ (j' : Fin 16), j'.val < j.val → ∀ (p' : Fin 8), r ≠ packRegShard j' p') := by
  have h := all_loadChunks_ok j
  unfold checkLoadChunk at h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
  intro r hr
  have h1 := h.2 r hr
  refine ⟨h1.1.1.1.1.1.1.1.1.1.1.1.1, h1.1.1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.1.1.2,
    h1.1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2,
    h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, ?_⟩
  intro j' hj' p'
  have h2 := h1.2 j' (List.mem_finRange j')
  simp only [hj', ↓reduceIte, List.all_eq_true, bne_iff_ne] at h2
  exact h2 p' (List.mem_finRange p')

/-- **Parametric `load j` step lemma for ALL `j : Fin 16` (ZERO `fin_cases`!).** -/
theorem step_load [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (j : Fin 16) (hpre : Pre P L mem0)
    (htid : tidOf L g < 256) (hs : d.site = .load j) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_load_exact j hpre htid rfl hat hc] at hf
  obtain ⟨vals, hlen, rfl, hu⟩ := hf; cases hu
  have hdisj := ldDsts_not_mem_core j
  have hnot : ∀ r, r ∉ ldDstsShard j →
      (setRegs (PTX.next t) (ldDstsShard j) vals).regs r = t.regs r :=
    fun r hr => setRegs_get_not_mem (PTX.next t) _ _ r hr
  let d0 : D := ⟨.load j, m, n, m', n', cp, ap, resp, x, acc, base⟩
  let d' : D := ⟨.loadWait j, m, n, m', n', cp, ap, resp, x, loadAcc acc j.val vals, base⟩
  have hfr := frame_of_regs_eq (d := d0) (d' := d')
    hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1
    (fun r hr => hnot r fun hm => by
      have hd := hdisj r hm
      rcases hr with rfl | rfl | rfl
      · exact hd.1 rfl
      · exact hd.2.1 rfl
      · exact hd.2.2.1 rfl)
    (fun r hr => hnot r fun hm => by rw [(hdisj r hm).2.2.2.1] at hr; cases hr)
    (fun r hr => hnot r fun hm => by
      have hd := hdisj r hm
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hd.2.2.2.2.1 rfl
      · exact hd.2.2.2.2.2.1 rfl
      · exact hd.2.2.2.2.2.2.1 rfl
      · exact hd.2.2.2.2.2.2.2.1 rfl
      · exact hd.2.2.2.2.2.2.2.2.1 rfl
      · exact hd.2.2.2.2.2.2.2.2.2.1 rfl
      · exact hd.2.2.2.2.2.2.2.2.2.2.1 rfl)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  refine .inl (.inr ⟨d', setRegs (PTX.next t) (ldDstsShard j) vals, by simp [next, d'], .refl,
    ⟨by rw [setRegs_pc, PTX.next, hat.1, pc_loadWait_eq j],
     by rw [setRegs_sub, PTX.next, hat.2.1]; rfl,
     by rw [setRegs_acc, PTX.next, hat.2.2.1],
     by rw [setRegs_fault, PTX.next, hat.2.2.2.1],
     hfr.1, hfr.2.1, hfr.2.2, ?_, ?_, ?_⟩,
    ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)
  · rw [hnot _ fun hm => (hdisj _ hm).2.2.2.2.2.2.2.2.2.2.2.1
    reg_nums_load.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    exact hat.2.2.2.2.2.2.2.1
  · intro j' hj' p'
    rw [hnot _ fun hm => by
      rw [rPackReg_shard j' p'] at hm
      exact (hdisj _ hm).2.2.2.2.2.2.2.2.2.2.2.2 j' p' rfl]
    dsimp only [d']
    have hlo : loadAcc acc j.val vals (16 * j'.val + 2 * p'.val) =
        acc (16 * j'.val + 2 * p'.val) := by
      unfold loadAcc; exact ite_eq_right (fun h => by omega)
    have hhi : loadAcc acc j.val vals (16 * j'.val + 2 * p'.val + 1) =
        acc (16 * j'.val + 2 * p'.val + 1) := by
      unfold loadAcc; exact ite_eq_right (fun h => by omega)
    rw [hlo, hhi]
    exact hat.2.2.2.2.2.2.2.2 j' hj' p'
  · intro p
    have hlen' : (ldDstsShard j).length = 16 := by simp [ldDstsShard]
    have hp : p.val < (ldDstsShard j).length := by omega
    rw [rTcDst_shard j p, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
    rw [setRegs_get_mem (PTX.next t) _ _ (ldDsts_nodup j) (by omega) p.val hp]
    dsimp only [d']; unfold loadAcc
    have hv : p.val < vals.length := by omega
    simp only [show 16 * j.val ≤ 16 * j.val + p.val ∧ 16 * j.val + p.val < 16 * j.val + 16 by omega,
      and_self, ↓reduceIte, show 16 * j.val + p.val - 16 * j.val = p.val by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]

/-- **Parametric `loadWait j` step lemma for ALL `j : Fin 16` (ZERO `fin_cases`!).** -/
theorem step_loadWait [cp : CodeParams] (hchunk : cp.chunkOk = Consumer.chunkOk)
    {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr} (j : Fin 16) (hpre : Pre P L mem0) (hg : g < L.threads)
    (htid : tidOf L g < 256) (hs : d.site = .loadWait j) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp_, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  let d0 : D := ⟨.loadWait j, m, n, m', n', cp_, ap, resp, x, acc, base⟩
  rw [tmpl_loadWait (d := d0) j hpre rfl hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  have hpc1 : (PTX.next t).pc = Ref.refPcs.consPc (.loadWait j) + 1 := by
    simp [PTX.next, hat.1]
  have hcode : Flow.CvtCode kernel (PTX.next t).pc (cvtTriplesShard j) := by
    rw [hpc1]; exact cvtCode_j j
  have hloaded : ∀ p : Fin 16, (PTX.next t).regs ((ldDstsShard j).getD p.val 0) =
      some (acc (16 * j.val + p.val)) := fun p => by
    rw [← rTcDst_shard j p]; exact hat.2.2.2.2.2.2.2.2.2 p
  cases hok : chunkOk acc j with
  | false =>
    have hbad : ∃ p : Fin 8, (Flow.cvtPairE (acc (16 * j.val + 2 * p.val + 1))
        (acc (16 * j.val + 2 * p.val))).toBool = false := by
      unfold chunkOk at hok
      simpa using hok
    obtain ⟨p, hp⟩ := hbad
    have herr : ∃ f, Flow.cvtPairE (acc (16 * j.val + 2 * p.val + 1))
        (acc (16 * j.val + 2 * p.val)) = .error f := by
      cases he : Flow.cvtPairE (acc (16 * j.val + 2 * p.val + 1))
          (acc (16 * j.val + 2 * p.val)) with
      | error f => exact ⟨f, rfl⟩
      | ok v => simp [he, Except.toBool] at hp
    have hdead := Flow.cvt_chain_dead (K := kernel) (A := Prod) (L := L) (g := g)
      prod_ideal_cvt prod_decline_cvt (cvtTriplesShard j) (PTX.next t) hcode (cvtFresh_j j)
      (by simp [PTX.next, hat.2.2.2.1])
      (fun c hc' => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc'
        exact ⟨⟨_, hloaded ⟨2 * q.val + 1, by omega⟩⟩, ⟨_, hloaded ⟨2 * q.val, by omega⟩⟩⟩)
      ⟨(packRegShard j p, (ldDstsShard j).getD (2 * p.val + 1) 0,
          (ldDstsShard j).getD (2 * p.val) 0),
       List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩,
       fun va vb hva hvb => by
         have h1 := hloaded ⟨2 * p.val + 1, by omega⟩
         have h2 := hloaded ⟨2 * p.val, by omega⟩
         rw [h1] at hva; rw [h2] at hvb; cases hva; cases hvb; exact herr⟩
    exact .inr ⟨by simp [next, hchunk, hok], hdead⟩
  | true =>
    have hall : ∀ p : Fin 8, ∃ v, Flow.cvtPairE (acc (16 * j.val + 2 * p.val + 1))
        (acc (16 * j.val + 2 * p.val)) = .ok v := by
      intro p
      unfold chunkOk at hok
      have hp := List.all_eq_true.mp hok p (List.mem_finRange p)
      cases he : Flow.cvtPairE (acc (16 * j.val + 2 * p.val + 1))
          (acc (16 * j.val + 2 * p.val)) with
      | error f => simp [he, Except.toBool] at hp
      | ok v => exact ⟨v, rfl⟩
    obtain ⟨t1, hrun, hpc', hsub', hacc', hflt', hdsts, hframe⟩ :=
      Flow.cvt_chain (K := kernel) (A := Prod) (L := L) (g := g)
        prod_ideal_cvt prod_decline_cvt (cvtTriplesShard j) (PTX.next t) hcode (cvtFresh_j j)
        (by simp [PTX.next, hat.2.2.2.1]) (by simp [PTX.next, hat.2.1, Site.sub])
        (by simp [PTX.next, hat.2.2.1])
        (fun c hc' => by
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc'
          exact ⟨_, _, hloaded ⟨2 * q.val + 1, by omega⟩, hloaded ⟨2 * q.val, by omega⟩, hall q⟩)
    have hdisj := cvtDsts_not_mem_core j
    have hfr := frame_of_regs_eq (d := d0) (d' := { d0 with site := .accArrive })
      hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1
      (fun r hr => hframe r fun hm => by
        have hd := hdisj r hm
        rcases hr with rfl | rfl | rfl
        · exact hd.1 rfl
        · exact hd.2.1 rfl
        · exact hd.2.2.1 rfl)
      (fun r hr => hframe r fun hm => by rw [(hdisj r hm).2.2.2.1] at hr; cases hr)
      (fun r hr => hframe r fun hm => by
        have hd := hdisj r hm
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hd.2.2.2.2.1 rfl
        · exact hd.2.2.2.2.2.1 rfl
        · exact hd.2.2.2.2.2.2.1 rfl
        · exact hd.2.2.2.2.2.2.2.1 rfl
        · exact hd.2.2.2.2.2.2.2.2.1 rfl
        · exact hd.2.2.2.2.2.2.2.2.2.1 rfl
        · exact hd.2.2.2.2.2.2.2.2.2.2.1 rfl)
      rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
    have hp11 : t1.regs (rEpiLeadPred 0) =
        some (.pred (decide ((tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0))) := by
      rw [hframe _ fun hm => (hdisj _ hm).2.2.2.2.2.2.2.2.2.2.2.1
        reg_nums_load.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      exact hat.2.2.2.2.2.2.2.1
    have hpack : PackedPrefix acc (j.val + 1) t1 := by
      intro j' hj' p'
      by_cases hlt : j'.val < j.val
      · rw [hframe _ fun hm => by
          rw [rPackReg_shard j' p'] at hm
          exact (hdisj _ hm).2.2.2.2.2.2.2.2.2.2.2.2 j' hlt p' rfl]
        exact hat.2.2.2.2.2.2.2.2.1 j' hlt p'
      · have hj_eq : j' = j := Fin.ext (by omega)
        subst hj_eq
        rw [rPackReg_shard j' p']
        have hhi := hloaded ⟨2 * p'.val + 1, by omega⟩
        simp only [← Nat.add_assoc] at hhi
        have hlo := hloaded ⟨2 * p'.val, by omega⟩
        have hmem : (packRegShard j' p', (ldDstsShard j').getD (2 * p'.val + 1) 0,
            (ldDstsShard j').getD (2 * p'.val) 0) ∈ cvtTriplesShard j' := by
          unfold cvtTriplesShard
          exact List.mem_map.mpr ⟨p', List.mem_finRange p', rfl⟩
        have hres := hdsts (packRegShard j' p', (ldDstsShard j').getD (2 * p'.val + 1) 0,
            (ldDstsShard j').getD (2 * p'.val) 0) hmem
          (acc (16 * j'.val + 2 * p'.val + 1)) (acc (16 * j'.val + 2 * p'.val)) hhi hlo
        simpa using hres
    by_cases hj : j.val + 1 < 16
    · let d' : D := ⟨.load ⟨j.val + 1, hj⟩, m, n, m', n', cp_, ap, resp, x, acc, base⟩
      have hpc_next : t1.pc = Ref.refPcs.consPc (.load ⟨j.val + 1, hj⟩) := by
        rw [hpc', hpc1, show (cvtTriplesShard j).length = 8 by simp [cvtTriplesShard],
          pc_load_succ j hj]
      refine .inl (.inr ⟨d', t1, by simp [next, hchunk, hok, hj, d'], run_rtg hrun,
        ⟨hpc_next, hsub', hacc', hflt', hfr.1, hfr.2.1, ?_, hp11, hpack⟩,
        ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)
      exact ⟨hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2.1, hfr.2.2.2.2.2.1,
        fun _ => hfr.2.2.2.2.2.2 rfl⟩
    · have h15 : j = ⟨15, by decide⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      subst h15
      have hbase := hpre.sharedRange; unfold sharedBytes at hbase
      have hw2 : tidOf L g / 32 / 4 < 2 := by omega
      have hpc909 : t1.pc = 909 := by
        rw [hpc', hpc1, show (cvtTriplesShard ⟨15, by decide⟩).length = 8 by simp [cvtTriplesShard]]
        decide
      have ht1s : t1 = ⟨909, toRegsOver [] t1.regs, t1.cf, 0, [], none⟩ :=
        state_toRegsOver hpc909 hsub' hacc' hflt'
      have h431 : t1.regs 431 = some (b32 (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88)) := by
        rw [show (431 : Nat) = rAccArrBase from rAccArrBase_eq_l.symm]
        exact hfr.2.1.2.2.2.2.1
      have hmapa := map_zero hpre hg (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88)
      have hsb88 : L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88 < 2 ^ 32 := by omega
      let tail909 : List (Nat × Instr) := Cert.Paths4.path_entry_221.drop 8
      have htail_ok : checkCodeTable kernel tail909 := by
        have hok221 := Cert.Paths4.path_entry_221_ok
        exact checkCodeTable_drop hok221 8
      let d' : D := ⟨.accArrive, m, n, m', n', cp_, ap, resp, x, acc, base⟩
      have hev : ∃ t2, execPath Prod L g tail909 t1 = some t2 ∧ AtD L g d' t2 := by
        apply Exists.intro
        refine ⟨?_, ?_⟩
        · rw [ht1s]
          dsimp only [tail909, Cert.Paths4.path_entry_221, List.drop_succ_cons, List.drop_zero]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, h431, readSharedAddress, hg, cta_lt hpre hg, hsb88,
            and_self, or_self, true_or, ↓reduceIte,
            trunc32_ofNat_lt hsb88, show (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 by decide,
            BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88 < 2 ^ 64 by omega),
            hmapa]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr]
          rfl
        · refine ⟨rfl, rfl, rfl, rfl,
            baseRegs_frame hfr.1 (by simp only [List.map_cons, List.map_nil]; decide),
            setupRegs_frame hfr.2.1 (by simp only [List.map_cons, List.map_nil]; decide),
            loopRegs_frame hfr.2.2 (by simp only [List.map_cons, List.map_nil]; decide)
              rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl), ?_, ?_, ?_, ?_⟩
          · dsimp only
            rw [reg_nums_load.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
              regs_frame_keys (by simp only [List.map_cons, List.map_nil]; decide),
              ← reg_nums_load.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
            exact hp11
          · intro j' hj' p'
            dsimp only
            rw [rPackReg_shard j' p']
            rw [regs_frame_keys (by
              simp only [List.map_cons, List.map_nil]; revert j' p'; decide +kernel)]
            rw [← rPackReg_shard j' p']
            exact hpack j' hj' p'
          · rw [rAccArrAddr_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]
          · rw [rAccArrGuard_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
      obtain ⟨t2, hev, hat2⟩ := hev
      exact .inl (.inr ⟨d', t2, by simpa [next, hchunk, d'] using hok,
        (run_rtg hrun).trans (run_rtg (runPath_generic htail_ok hev)), hat2,
        ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

/-- `.accArrive` → `.drain 0` (0 local steps). -/
theorem step_accArrive [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (htid : tidOf L g < 256) (hs : d.site = .accArrive) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  obtain ⟨sc, htmpl⟩ := tmpl_accArrive hpre hg htid rfl hat hc
  rw [htmpl] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  exact .inl (.inr ⟨⟨.drain 0, m, n, m', n', cp, ap, resp, x, acc, base⟩, PTX.next t,
    by simp [next], .refl,
    ⟨by simp [PTX.next, hat.1, Ref.refPcs],
     by simp [PTX.next, hat.2.1, Site.sub], by simp [PTX.next, hat.2.2.1],
     by simp [PTX.next, hat.2.2.2.1], hat.2.2.2.2.1, hat.2.2.2.2.2.1,
     hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2.1⟩,
    ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

end
end PTX.Kernels.Fp16Gemm8192.Proof.Consumer
