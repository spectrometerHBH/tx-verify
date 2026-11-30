-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Consumer
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Support.Cluster
public import Lemmas.V5.Cert.SymExec
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.V5.SiteStep
import Tactics.ExecRun

public section

/-! # Pure-PCC v5.3 consumer entry, CLC loop, and accumulator wait (`Ref/ConsumerV5Entry.lean`)

Proves the step lemmas and event-spec lemmas for consumer sites `.setMaxReg`, `.clcWait`,
`.clcLoad`, `.clcStatus`, `.clcFirst`, `.clcFence`, `.clcBar`, `.ack`, and `.accWait` directly
from `Cert.Shard4`, `Cert.Paths4`, `Cert.Regs`, `pcc_run`, and `Lemmas.V5.SiteStep`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Consumer
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Cert

noncomputable section

/-! ## Shared Pure-PCC helpers for Consumer V5 modules -/

/-- `Prod` has no local rule for any non-float instruction, so `execLocalA Prod` reduces to
`execLocal`. -/
theorem execLocalA_prod_nonFloat {L : Launch} {g : Nat} {t : TState} {op : Op}
    (h : Assumption.FloatForm.ofOp op = none) :
    execLocalA Prod L g t op = execLocal L g t op := by
  rw [PTX.V5.Cert.execLocalA_of_noSeg_noRule]
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> rfl
  · exact prod_localRule_none h L g t

theorem execLocalA_prod_int {L : Launch} {g : Nat} {t : TState} {a : IntInstr} :
    execLocalA Prod L g t (.int a) = execLocal L g t (.int a) :=
  execLocalA_prod_nonFloat (by simp [Assumption.FloatForm.ofOp])

theorem execLocalA_prod_move {L : Launch} {g : Nat} {t : TState} {m : MoveInstr} :
    execLocalA Prod L g t (.move m) = execLocal L g t (.move m) :=
  execLocalA_prod_nonFloat (by simp [Assumption.FloatForm.ofOp])

theorem execLocalA_prod_bra {L : Launch} {g : Nat} {t : TState} {tgt : Nat} {uni : Bool} :
    execLocalA Prod L g t (.bra tgt uni) = execLocal L g t (.bra tgt uni) :=
  execLocalA_prod_nonFloat (by simp [Assumption.FloatForm.ofOp])

theorem execLocalA_prod_addr {L : Launch} {g : Nat} {t : TState} {c : AddrInstr} :
    execLocalA Prod L g t (.addr c) = execLocal L g t (.addr c) :=
  execLocalA_prod_nonFloat (by simp [Assumption.FloatForm.ofOp])

theorem trunc32_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have h64 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h64]

theorem state_toRegsOver {t : TState} {pc : Nat}
    (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none) :
    t = ⟨pc, toRegsOver [] t.regs, t.cf, 0, [], none⟩ := by
  cases t; subst hpc hsub hacc hflt; rfl

/-- The role-level step conclusion for consumer state `d` after event `e` to concrete state `u`. -/
@[expose] def ConsStep [CodeParams] (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) :
    Prop :=
  (Consumer.next L g d e = some none ∨
    ∃ d' t', Consumer.next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d') ∨
  (Consumer.next L g d e = none ∧
    Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u)

/-! ## Semantic register bridge lemmas (private, anchored to `Cert.Shard4` / `Cert.Paths4`) -/

private theorem rTid_eq : rTid = 47 := by
  have h := codeTable_at Cert.Paths4.path_entry_191_ok (i := 11) rfl
  simp [rTid, regAt, Ref.refPcs, h, srcReg, opndReg]

private theorem rWarp_eq : rWarp = Cert.Regs.reg_shfl_0_dst := by
  have h := codeTable_at Cert.Paths4.path_entry_191_ok (i := 8) rfl
  simp [rWarp, regAt, Ref.refPcs, h, srcReg, opndReg,
    Cert.Regs.reg_shfl_0_dst]

private theorem rParam2_eq : rParam2 = 894 := by
  have h := codeTable_at Cert.Paths4.path_entry_223_ok (i := 6) rfl
  simp [rParam2, regAt, Ref.refPcs, h, cvtaSrcReg, opndReg]

private theorem rLead_eq : rLead = 53 := by
  have h := codeTable_at Cert.Paths4.path_entry_192_ok (i := 0) rfl
  simp [rLead, regAt, Ref.refPcs, h, srcReg, opndReg]

private theorem rLeadPred0_eq : rLeadPred0 = 8 := by
  have h := codeTable_at Cert.Paths4.path_entry_198_ok (i := 0) rfl
  simp [rLeadPred0, regAt, Ref.refPcs, h, guardReg]

private theorem rSharedBase_eq : rSharedBase = 146 := by
  have h := codeTable_at Cert.Paths4.path_entry_195_ok (i := 0) rfl
  simp [rSharedBase, regAt, Ref.refPcs, h, srcReg, opndReg]

private theorem rClcWaitAddr_eq : rClcWaitAddr = Cert.Regs.reg_mbarWait_21_addr := by
  simp [rClcWaitAddr, regAt, Ref.refPcs, Cert.Shard4.code_mbarWait_21,
    Cert.Shard4.instr_mbarWait_21, mbarAddrReg, Cert.Regs.reg_mbarWait_21_addr]

private theorem rCp_eq : rCp = Cert.Regs.reg_mbarWait_21_val := by
  simp [rCp, regAt, Ref.refPcs, Cert.Shard4.code_mbarWait_21,
    Cert.Shard4.instr_mbarWait_21, mbarValReg, opndReg, Cert.Regs.reg_mbarWait_21_val]

private theorem rClcLoadAddr_eq : rClcLoadAddr = Cert.Regs.reg_load_3_addr := by
  simp [rClcLoadAddr, regAt, Ref.refPcs, Cert.Shard4.code_load_3,
    Cert.Shard4.instr_load_3, memAddrReg, Cert.Regs.reg_load_3_addr]

private theorem rClcResp_eq : rClcResp = Cert.Regs.reg_clc_7_val := by
  simp [rClcResp, regAt, Ref.refPcs, Cert.Shard4.code_clc_7,
    Cert.Shard4.instr_clc_7, clcSrcReg, opndReg, Cert.Regs.reg_clc_7_val]

private theorem rClcFirstGuard_eq : rClcFirstGuard = Cert.Regs.reg_clc_8_guard := by
  simp [rClcFirstGuard, regAt, Ref.refPcs, Cert.Shard4.code_clc_8,
    Cert.Shard4.instr_clc_8, guardReg, Cert.Regs.reg_clc_8_guard]

private theorem rX_eq : rX = Cert.Regs.reg_clc_8_dst := by
  simp [rX, regAt, Ref.refPcs, Cert.Shard4.code_clc_8,
    Cert.Shard4.instr_clc_8, clcDstReg, Cert.Regs.reg_clc_8_dst]

private theorem rClcBarId_eq : rClcBarId = Cert.Regs.reg_bar_3_val := by
  simp [rClcBarId, regAt, Ref.refPcs, Cert.Shard4.code_bar_3,
    Cert.Shard4.instr_bar_3, barIdReg, opndReg, Cert.Regs.reg_bar_3_val]

private theorem rAckAddr_eq : rAckAddr = Cert.Regs.reg_mbarArrive_12_addr := by
  simp [rAckAddr, regAt, Ref.refPcs, Cert.Shard4.code_mbarArrive_12,
    Cert.Shard4.instr_mbarArrive_12, mbarAddrReg, Cert.Regs.reg_mbarArrive_12_addr]

private theorem rAckGuard_eq : rAckGuard = Cert.Regs.reg_mbarArrive_12_guard := by
  simp [rAckGuard, regAt, Ref.refPcs, Cert.Shard4.code_mbarArrive_12,
    Cert.Shard4.instr_mbarArrive_12, guardReg, Cert.Regs.reg_mbarArrive_12_guard]

private theorem rM_eq : rM = 887 := by
  have h := codeTable_at Cert.Paths4.path_entry_200_ok (i := 2) rfl
  simp [rM, regAt, Ref.refPcs, h, srcReg, opndReg]

private theorem rN_eq : rN = 888 := by
  have h := codeTable_at Cert.Paths4.path_entry_200_ok (i := 1) rfl
  simp [rN, regAt, Ref.refPcs, h, srcReg, opndReg]

private theorem rM'_eq : rM' = 892 := by
  have h := codeTable_at Cert.Paths4.path_entry_200_ok (i := 2) rfl
  simp [rM', regAt, Ref.refPcs, h, dstReg]

private theorem rN'_eq : rN' = 891 := by
  have h := codeTable_at Cert.Paths4.path_entry_200_ok (i := 1) rfl
  simp [rN', regAt, Ref.refPcs, h, dstReg]

private theorem rAccWaitAddr_eq : rAccWaitAddr = Cert.Regs.reg_mbarWait_22_addr := by
  simp [rAccWaitAddr, regAt, Ref.refPcs, Cert.Shard4.code_mbarWait_22,
    Cert.Shard4.instr_mbarWait_22, mbarAddrReg, Cert.Regs.reg_mbarWait_22_addr]

private theorem rAp_eq : rAp = Cert.Regs.reg_mbarWait_22_val := by
  simp [rAp, regAt, Ref.refPcs, Cert.Shard4.code_mbarWait_22,
    Cert.Shard4.instr_mbarWait_22, mbarValReg, opndReg, Cert.Regs.reg_mbarWait_22_val]

private theorem rAccArrBase_eq : rAccArrBase = Cert.Regs.reg_mbarArrive_13_addr_lhs := by
  have h := codeTable_at Cert.Paths4.path_entry_221_ok (i := 9) rfl
  simp [rAccArrBase, regAt, Ref.refPcs, h, mapaSrc0Reg, opndReg,
    Cert.Regs.reg_mbarArrive_13_addr_lhs]

private theorem rOutBarId_eq : rOutBarId = Cert.Regs.reg_bar_4_val := by
  simp [rOutBarId, regAt, Ref.refPcs, Cert.Shard4.code_bar_4,
    Cert.Shard4.instr_bar_4, barIdReg, opndReg, Cert.Regs.reg_bar_4_val]

private theorem rRowOff_eq : rRowOff = 54 := by
  have h := codeTable_at Cert.Paths4.path_entry_223_ok (i := 4) rfl
  simp [rRowOff, regAt, Ref.refPcs, h, srcReg, opndReg]

private theorem rStageBase_0_eq : rStageBase 0 = Cert.Regs.reg_bulkCopy_25_addr3 := by
  simp [rStageBase, regAt, Ref.refPcs, Cert.Shard4.code_bulkCopy_25,
    Cert.Shard4.instr_bulkCopy_25, tmaSrcReg, Cert.Regs.reg_bulkCopy_25_addr3]

private theorem rStageBase_1_eq : rStageBase 1 = Cert.Regs.reg_bulkCopy_28_addr3 := by
  simp [rStageBase, regAt, Ref.refPcs, Cert.Shard4.code_bulkCopy_28,
    Cert.Shard4.instr_bulkCopy_28, tmaSrcReg, Cert.Regs.reg_bulkCopy_28_addr3]

private theorem rEpiLeadPred_0_eq : rEpiLeadPred 0 = 11 := by
  have h := codeTable_at Cert.Paths4.path_entry_222_ok (i := 0) rfl
  simp [rEpiLeadPred, regAt, Ref.refPcs, h, guardReg]

/-- Helper to evaluate `regAt` against `Cert.Shard4.shardCode` in O(1). -/
private theorem regAt_of_shard {pc : Nat} {f : Instr → Nat}
    (hle : Cert.Shard4.basePc ≤ pc)
    (hlt : pc - Cert.Shard4.basePc < Cert.Shard4.shardCode.length) :
    regAt pc f = f Cert.Shard4.shardCode[pc - Cert.Shard4.basePc] := by
  have hcode := PTX.V5.Cert.codeSlice_getElem? Cert.Shard4.shardCode_ok hlt
  rw [show Cert.Shard4.basePc + (pc - Cert.Shard4.basePc) = pc by omega] at hcode
  simp [regAt, hcode]

private theorem rTcAddr_eq (j : Fin 16) : rTcAddr j = 159 + 17 * j.val := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.load j) := by
    revert j; decide +kernel
  have hlt : Ref.refPcs.consPc (.load j) - Cert.Shard4.basePc < Cert.Shard4.shardCode.length := by
    revert j; decide +kernel
  rw [rTcAddr, regAt_of_shard hle hlt]
  revert j; decide +kernel

private theorem rStoreAddr_eq (b : Fin 2) (i : Fin 4) :
    rStoreAddr b i = 573 + 28 * b.val + 5 * i.val := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.store ⟨b.val, by omega⟩ i 0) := by
    revert b i; decide +kernel
  have hlt : Ref.refPcs.consPc (.store ⟨b.val, by omega⟩ i 0) - Cert.Shard4.basePc <
      Cert.Shard4.shardCode.length := by
    revert b i; decide +kernel
  rw [rStoreAddr, regAt_of_shard hle hlt]
  revert b i; decide +kernel

/-! ## Frame preservation for `BaseRegs`, `SetupRegs`, `LoopRegs` -/

theorem regs_frame {m : List (Nat × Value)} {base : Nat → Option Value} {r : Nat}
    (h : m.all (fun p => p.1 != r) = true) :
    toRegsOver m base r = base r := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at h
    simp only [toRegsOver, beq_iff_eq, Ne.symm h.1, ↓reduceIte]
    exact ih h.2

theorem regs_frame_keys {m : List (Nat × Value)} {base : Nat → Option Value} {r : Nat}
    (h : (m.map Prod.fst).all (fun k => k != r) = true) :
    toRegsOver m base r = base r := by
  apply regs_frame
  exact List.all_eq_true.mpr fun p hp => List.all_eq_true.mp h p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)

/-- Disjointness predicate for a register index against all `SetupRegs` (O(1) arithmetic). -/
@[expose] def notSetupReg (r : Nat) : Bool :=
  r != 53 && r != 145 && r != 435 && r != 157 && r != 431 && r != 54 &&
  r != 596 && r != 624 &&
  !(159 ≤ r && r ≤ 414 && (r - 159) % 17 == 0) &&
  !(573 ≤ r && r ≤ 588 && (r - 573) % 5 == 0) &&
  !(601 ≤ r && r ≤ 616 && (r - 601) % 5 == 0)

private theorem notSetupReg_ne {r : Nat} (h : notSetupReg r = true) :
    r ≠ 53 ∧ r ≠ 145 ∧ r ≠ 435 ∧ r ≠ 157 ∧ r ≠ 431 ∧ r ≠ 54 ∧ r ≠ 596 ∧ r ≠ 624 ∧
    (∀ j : Fin 16, r ≠ 159 + 17 * j.val) ∧
    (∀ (b : Fin 2) (i : Fin 4), r ≠ 573 + 28 * b.val + 5 * i.val) := by
  unfold notSetupReg at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_iff_ne,
    decide_eq_false_iff_not, beq_eq_false_iff_ne] at h
  refine ⟨h.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, ?_, ?_⟩
  · intro j heq
    have h1 := h.1.1.2; have hj := j.isLt
    rcases h1 with (h1 | h1) | h1 <;> omega
  · intro b i heq
    have hb := b.isLt; have hi := i.isLt
    rcases (by omega : b.val = 0 ∨ b.val = 1) with hb0 | hb1
    · have h1 := h.1.2; rcases h1 with (h1 | h1) | h1 <;> omega
    · have h1 := h.2; rcases h1 with (h1 | h1) | h1 <;> omega

/-- Any local update list disjoint from `BaseRegs` preserves `BaseRegs`. -/
theorem baseRegs_frame {L : Launch} {g : Nat} {m : List (Nat × Value)} {t : TState}
    {pc' : Nat} {cf' : Option Bool} {sub' : Nat} {acc' : List Value} {fault' : Option Fault}
    (h : BaseRegs L g t)
    (hdisj : (m.map Prod.fst).all (fun r => r != 47 && r != 48 && r != 894) = true) :
    BaseRegs L g ⟨pc', toRegsOver m t.regs, cf', sub', acc', fault'⟩ := by
  have hm : ∀ p ∈ m, p.1 ≠ 47 ∧ p.1 ≠ 48 ∧ p.1 ≠ 894 := fun p hp => by
    have h1 := List.all_eq_true.mp hdisj p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2⟩
  have hne : ∀ r, (∀ p ∈ m, p.1 ≠ r) → toRegsOver m t.regs r = t.regs r := fun r hr =>
    regs_frame (List.all_eq_true.mpr fun p hp => bne_iff_ne.mpr (hr p hp))
  obtain ⟨b1, b2, b3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [rTid_eq] at b1 ⊢; rw [hne _ (fun p hp => (hm p hp).1)]; exact b1
  · dsimp only; rw [rWarp_eq] at b2 ⊢; rw [hne _ (fun p hp => (hm p hp).2.1)]; exact b2
  · dsimp only; rw [rParam2_eq] at b3 ⊢; rw [hne _ (fun p hp => (hm p hp).2.2)]; exact b3

/-- Any `setReg t r v` outside `BaseRegs` preserves `BaseRegs`. -/
theorem baseRegs_setReg {L : Launch} {g : Nat} {t : TState} {r : Nat} {v : Value}
    (h : BaseRegs L g t) (hr : (r != 47 && r != 48 && r != 894) = true) :
    BaseRegs L g (setReg t r v) := by
  have h1 := baseRegs_frame (m := [(r, v)]) (pc' := t.pc) (cf' := t.cf) (sub' := t.sub)
    (acc' := t.acc) (fault' := t.fault) h (by simpa using hr)
  have hregs : toRegsOver [(r, v)] t.regs = Function.update t.regs r (some v) := by
    funext k; simp only [toRegsOver, Function.update, beq_iff_eq]; split_ifs <;> simp_all
  simpa [setReg, hregs] using h1

/-- Any local update list disjoint from `SetupRegs` preserves `SetupRegs`. -/
theorem setupRegs_frame {L : Launch} {g : Nat} {m : List (Nat × Value)} {t : TState}
    {pc' : Nat} {cf' : Option Bool} {sub' : Nat} {acc' : List Value} {fault' : Option Fault}
    (h : SetupRegs L g t) (hdisj : (m.map Prod.fst).all notSetupReg = true) :
    SetupRegs L g ⟨pc', toRegsOver m t.regs, cf', sub', acc', fault'⟩ := by
  have hm : ∀ p ∈ m, notSetupReg p.1 = true := fun p hp =>
    List.all_eq_true.mp hdisj p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hne : ∀ r, (∀ p ∈ m, p.1 ≠ r) → toRegsOver m t.regs r = t.regs r := fun r hr =>
    regs_frame (List.all_eq_true.mpr fun p hp => bne_iff_ne.mpr (hr p hp))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; rw [rLead_eq] at h1 ⊢
    rw [hne _ (fun p hp => (notSetupReg_ne (hm p hp)).1)]; exact h1
  · dsimp only; rw [rClcBarId_eq] at h2 ⊢
    rw [hne _ (fun p hp => (notSetupReg_ne (hm p hp)).2.1)]; exact h2
  · dsimp only; rw [rOutBarId_eq] at h3 ⊢
    rw [hne _ (fun p hp => (notSetupReg_ne (hm p hp)).2.2.1)]; exact h3
  · dsimp only; rw [rAccWaitAddr_eq] at h4 ⊢
    rw [hne _ (fun p hp => (notSetupReg_ne (hm p hp)).2.2.2.1)]; exact h4
  · dsimp only; rw [rAccArrBase_eq] at h5 ⊢
    rw [hne _ (fun p hp => (notSetupReg_ne (hm p hp)).2.2.2.2.1)]; exact h5
  · dsimp only; rw [rRowOff_eq] at h6 ⊢
    rw [hne _ (fun p hp => (notSetupReg_ne (hm p hp)).2.2.2.2.2.1)]; exact h6
  · dsimp only; rw [rStageBase_0_eq] at h7 ⊢
    rw [hne _ (fun p hp => (notSetupReg_ne (hm p hp)).2.2.2.2.2.2.1)]; exact h7
  · dsimp only; rw [rStageBase_1_eq] at h8 ⊢
    rw [hne _ (fun p hp => (notSetupReg_ne (hm p hp)).2.2.2.2.2.2.2.1)]; exact h8
  · intro j; dsimp only; specialize h9 j; rw [rTcAddr_eq j] at h9 ⊢
    rw [hne _ (fun p hp => (notSetupReg_ne (hm p hp)).2.2.2.2.2.2.2.2.1 j)]; exact h9
  · intro b i; dsimp only; specialize h10 b i; rw [rStoreAddr_eq b i] at h10 ⊢
    rw [hne _ (fun p hp => (notSetupReg_ne (hm p hp)).2.2.2.2.2.2.2.2.2 b i)]; exact h10

theorem baseRegs_next {L : Launch} {g : Nat} {t : TState} (h : BaseRegs L g t) :
    BaseRegs L g (PTX.next t) := h

theorem setupRegs_next {L : Launch} {g : Nat} {t : TState} (h : SetupRegs L g t) :
    SetupRegs L g (PTX.next t) := h

/-- Any local update list disjoint from `LoopRegs` preserves `LoopRegs`. -/
theorem loopRegs_frame {d d' : D} {m : List (Nat × Value)} {t : TState}
    {pc' : Nat} {cf' : Option Bool} {sub' : Nat} {acc' : List Value} {fault' : Option Fault}
    (h : LoopRegs d t)
    (hdisj : (m.map Prod.fst).all
      (fun r => r != 887 && r != 888 && r != 889 && r != 890 && r != 892 && r != 891 &&
        r != 143) = true)
    (hm : d'.m = d.m) (hn : d'.n = d.n) (hcp : d'.cp = d.cp) (hap : d'.ap = d.ap)
    (hm' : d'.m' = d.m') (hn' : d'.n' = d.n') (hx : d'.x = d.x)
    (hab : d'.afterBar = true → d.afterBar = true) :
    LoopRegs d' ⟨pc', toRegsOver m t.regs, cf', sub', acc', fault'⟩ := by
  have hmem : ∀ p ∈ m, p.1 ≠ 887 ∧ p.1 ≠ 888 ∧ p.1 ≠ 889 ∧ p.1 ≠ 890 ∧ p.1 ≠ 892 ∧ p.1 ≠ 891 ∧
      p.1 ≠ 143 := fun p hp => by
    have h1 := List.all_eq_true.mp hdisj p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    exact ⟨h1.1.1.1.1.1.1, h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
  have hne : ∀ r, (∀ p ∈ m, p.1 ≠ r) → toRegsOver m t.regs r = t.regs r := fun r hr =>
    regs_frame (List.all_eq_true.mpr fun p hp => bne_iff_ne.mpr (hr p hp))
  obtain ⟨l1, l2, l3, l4, l5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, fun h' => ?_⟩
  · dsimp only; rw [rM_eq] at l1 ⊢; rw [hne _ (fun p hp => (hmem p hp).1), hm]; exact l1
  · dsimp only; rw [rN_eq] at l2 ⊢; rw [hne _ (fun p hp => (hmem p hp).2.1), hn]; exact l2
  · dsimp only; rw [rCp_eq] at l3 ⊢; rw [hne _ (fun p hp => (hmem p hp).2.2.1), hcp]; exact l3
  · dsimp only; rw [rAp_eq] at l4 ⊢; rw [hne _ (fun p hp => (hmem p hp).2.2.2.1), hap]; exact l4
  · obtain ⟨l5a, l5b, l5c⟩ := l5 (hab h')
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [rM'_eq] at l5a ⊢; rw [hne _ (fun p hp => (hmem p hp).2.2.2.2.1), hm'];
      exact l5a
    · dsimp only; rw [rN'_eq] at l5b ⊢; rw [hne _ (fun p hp => (hmem p hp).2.2.2.2.2.1), hn'];
      exact l5b
    · dsimp only; rw [rX_eq] at l5c ⊢; rw [hne _ (fun p hp => (hmem p hp).2.2.2.2.2.2), hx];
      exact l5c

/-- Any `setReg t r v` outside `LoopRegs` preserves `LoopRegs`. -/
theorem loopRegs_setReg {d : D} {t : TState} {r : Nat} {v : Value} (h : LoopRegs d t)
    (hr : (r != 887 && r != 888 && r != 889 && r != 890 && r != 892 && r != 891 &&
      r != 143) = true) :
    LoopRegs d (setReg t r v) := by
  have h1 := loopRegs_frame (d' := d) (m := [(r, v)]) (pc' := t.pc) (cf' := t.cf) (sub' := t.sub)
    (acc' := t.acc) (fault' := t.fault) h (by simpa using hr) rfl rfl rfl rfl rfl rfl rfl id
  have hregs : toRegsOver [(r, v)] t.regs = Function.update t.regs r (some v) := by
    funext k; simp only [toRegsOver, Function.update, beq_iff_eq]; split_ifs <;> simp_all
  simpa [setReg, hregs] using h1

theorem loopRegs_next {d : D} {t : TState} (h : LoopRegs d t) : LoopRegs d (PTX.next t) := h

/-- Any `setReg t r v` with `notSetupReg r = true` preserves `SetupRegs`. -/
theorem setupRegs_setReg {L : Launch} {g : Nat} {t : TState} {r : Nat} {v : Value}
    (h : SetupRegs L g t) (hr : notSetupReg r = true) :
    SetupRegs L g (setReg t r v) := by
  have h1 := setupRegs_frame (m := [(r, v)]) (pc' := t.pc) (cf' := t.cf) (sub' := t.sub)
    (acc' := t.acc) (fault' := t.fault) h (by simpa using hr)
  have hregs : toRegsOver [(r, v)] t.regs = Function.update t.regs r (some v) := by
    funext k; simp only [toRegsOver, Function.update, beq_iff_eq]; split_ifs <;> simp_all
  simpa [setReg, hregs] using h1

/-! ## Bounded bit-arithmetic lemmas for `setMaxReg` and `clcBar`/`ack` -/

private theorem bv_claimM (c : Nat) (hc : c < 1024) :
    truncBits 32 (truncBits 32 (if (truncBits 32 (BitVec.ofInt 64 6)).toNat ≥ 32 then 0 else
      truncBits 32 (BitVec.ofNat 64 c) >>> (truncBits 32 (BitVec.ofInt 64 6)).toNat) &&&
      truncBits 32 (BitVec.ofInt 64 33554424)) |||
    truncBits 32 (truncBits 32 (if (truncBits 32 (BitVec.ofInt 64 1)).toNat ≥ 32 then 0 else
      truncBits 32 (BitVec.ofNat 64 c) >>> (truncBits 32 (BitVec.ofInt 64 1)).toNat) &&&
      truncBits 32 (BitVec.ofInt 64 7)) =
      BitVec.ofNat 64 (Loader.claimM c) := by
  revert c hc; decide +kernel

private theorem bv_claimM_8 (c : Nat) (hc : c < 1024) :
    truncBits 32 (truncBits 32 (if (truncBits 32 (BitVec.ofInt 64 6)).toNat ≥ 32 then 0 else
      truncBits 32 (BitVec.ofNat 64 c) >>> (truncBits 32 (BitVec.ofInt 64 6)).toNat) &&&
      truncBits 32 (BitVec.ofInt 64 8)) |||
    truncBits 32 (truncBits 32 (if (truncBits 32 (BitVec.ofInt 64 1)).toNat ≥ 32 then 0 else
      truncBits 32 (BitVec.ofNat 64 c) >>> (truncBits 32 (BitVec.ofInt 64 1)).toNat) &&&
      truncBits 32 (BitVec.ofInt 64 7)) =
      BitVec.ofNat 64 (Loader.claimM c) := by
  revert c hc; decide +kernel

private theorem bv_claimN (c : Nat) (hc : c < 1024) :
    truncBits 32 (if (truncBits 32 (BitVec.ofInt 64 4)).toNat ≥ 32 then 0 else
      truncBits 32 (BitVec.ofNat 64 c) >>> (truncBits 32 (BitVec.ofInt 64 4)).toNat) &&&
      truncBits 32 (BitVec.ofInt 64 31) =
      BitVec.ofNat 64 (Loader.claimN c) := by
  revert c hc; decide +kernel

theorem claimM_lt (x : Nat) : Loader.claimM x < 16 := by
  unfold Loader.claimM; split_ifs <;> omega

theorem claimN_lt (x : Nat) : Loader.claimN x < 32 := by
  unfold Loader.claimN; split_ifs <;> omega

theorem stage_lt (tid : Nat) (htid : tid < 256) (i : Nat) (hi : i < 4) :
    stage tid i < 16384 := by
  unfold stage
  have h1 : (tid / 2 % 4) ^^^ i < 4 := by
    have : tid / 2 % 4 < 4 := by omega
    revert hi this; generalize tid / 2 % 4 = a; intro hi ha
    interval_cases a <;> interval_cases i <;> decide
  omega

private theorem bv_tid_setup (tid : Nat) (htid : tid < 256) :
    let w := tid / 32
    let lead := (w % 4) ||| (tid % 32)
    (truncBits 32 (truncBits 32 (BitVec.ofNat 64 w) &&& truncBits 32 (BitVec.ofInt 64 3)) |||
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 tid) &&& truncBits 32 (BitVec.ofInt 64 31)) =
        BitVec.ofNat 64 lead) ∧
    (decide (((truncBits 32 (BitVec.ofNat 64 lead)).toNat : Int) ≠
        ((truncBits 32 (BitVec.ofInt 64 0)).toNat : Int)) = decide (lead ≠ 0)) ∧
    ((if (truncBits 32 (BitVec.ofInt 64 2)).toNat ≥ 32 then 0 else
      truncBits 32 (BitVec.ofNat 64 w) >>> (truncBits 32 (BitVec.ofInt 64 2)).toNat) =
        BitVec.ofNat 64 (w / 4)) ∧
    ((if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 (w / 4)) <<<
        (truncBits 32 (BitVec.ofInt 64 3)).toNat)) =
        BitVec.ofNat 64 (8 * (w / 4))) ∧
    (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 5)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 w) <<<
        (truncBits 32 (BitVec.ofInt 64 5)).toNat)) &&&
      truncBits 32 (BitVec.ofInt 64 128) = BitVec.ofNat 64 (128 * (w / 4))) ∧
    (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 6)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 w) <<<
        (truncBits 32 (BitVec.ofInt 64 6)).toNat)) &&&
      truncBits 32 (BitVec.ofInt 64 256) = BitVec.ofNat 64 (256 * (w / 4))) ∧
    (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 12)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 w) <<<
        (truncBits 32 (BitVec.ofInt 64 12)).toNat)) &&&
      truncBits 32 (BitVec.ofInt 64 16384) = BitVec.ofNat 64 (16384 * (w / 4))) := by
  revert tid htid; decide +kernel

private theorem bv_tc_or (k : Nat) (hk : k < 2) (n : Nat) (hn : n < 256) :
    truncBits 32 (BitVec.ofNat 64 (256 * k)) ||| truncBits 32 (BitVec.ofInt 64 (n : Int)) =
      BitVec.ofNat 64 (256 * k + n) := by
  revert k hk n hn; decide +kernel

private theorem bv_stage_parts (tid : Nat) (htid : tid < 256) :
    let w := tid / 32
    let hi := 8192 * (w / 4) + 1024 * (w % 4) + 64 * (tid % 32 / 2)
    let d0 := 32 * (tid % 2)
    let e0 := 8 * (tid / 2 % 4)
    (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 11)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 w) <<<
        (truncBits 32 (BitVec.ofInt 64 11)).toNat)) &&&
      truncBits 32 (BitVec.ofInt 64 8192) = BitVec.ofNat 64 (8192 * (w / 4))) ∧
    (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 10)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 w) <<<
        (truncBits 32 (BitVec.ofInt 64 10)).toNat)) &&&
      truncBits 32 (BitVec.ofInt 64 3072) = BitVec.ofNat 64 (1024 * (w % 4))) ∧
    (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 5)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 tid) <<<
        (truncBits 32 (BitVec.ofInt 64 5)).toNat)) &&&
      truncBits 32 (BitVec.ofInt 64 960) = BitVec.ofNat 64 (64 * (tid % 32 / 2))) ∧
    (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 5)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 tid) <<<
        (truncBits 32 (BitVec.ofInt 64 5)).toNat)) &&&
      truncBits 32 (BitVec.ofInt 64 32) = BitVec.ofNat 64 d0) ∧
    (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 2)).toNat then 0 else
      truncBits 32 (truncBits 32 (BitVec.ofNat 64 tid) <<<
        (truncBits 32 (BitVec.ofInt 64 2)).toNat)) &&&
      truncBits 32 (BitVec.ofInt 64 24) = BitVec.ofNat 64 e0) ∧
    (truncBits 32 (truncBits 32 (BitVec.ofNat 64 (1024 * (w % 4))) |||
        truncBits 32 (BitVec.ofNat 64 (64 * (tid % 32 / 2)))) |||
      truncBits 32 (BitVec.ofNat 64 (8192 * (w / 4))) = BitVec.ofNat 64 hi) ∧
    ((if 32 ≤ (truncBits 32 (BitVec.ofInt 64 1)).toNat then 0 else
      truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 hi) |||
        truncBits 32 (truncBits 32 (BitVec.ofNat 64 d0) ||| truncBits 32 (BitVec.ofNat 64 e0))) <<<
        (truncBits 32 (BitVec.ofInt 64 1)).toNat)) = BitVec.ofNat 64 (2 * stage tid 0)) ∧
    ((if 32 ≤ (truncBits 32 (BitVec.ofInt 64 1)).toNat then 0 else
      truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 hi) |||
        truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 d0) |||
          truncBits 32 (BitVec.ofInt 64 8)) ^^^ truncBits 32 (BitVec.ofNat 64 e0))) <<<
        (truncBits 32 (BitVec.ofInt 64 1)).toNat)) = BitVec.ofNat 64 (2 * stage tid 1)) ∧
    ((if 32 ≤ (truncBits 32 (BitVec.ofInt 64 1)).toNat then 0 else
      truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 hi) |||
        truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 d0) |||
          truncBits 32 (BitVec.ofInt 64 16)) ^^^ truncBits 32 (BitVec.ofNat 64 e0))) <<<
        (truncBits 32 (BitVec.ofInt 64 1)).toNat)) = BitVec.ofNat 64 (2 * stage tid 2)) ∧
    ((if 32 ≤ (truncBits 32 (BitVec.ofInt 64 1)).toNat then 0 else
      truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 hi) |||
        truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 d0) |||
          truncBits 32 (BitVec.ofInt 64 24)) ^^^ truncBits 32 (BitVec.ofNat 64 e0))) <<<
        (truncBits 32 (BitVec.ofInt 64 1)).toNat)) = BitVec.ofNat 64 (2 * stage tid 3)) := by
  revert tid htid; decide +kernel

private theorem bv_add32 {a b : Nat} (hab : a + b < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a + b) := by
  rw [trunc32_ofNat_lt (by omega), trunc32_ofNat_lt (by omega)]
  have h1 : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a + b < 2 ^ 64 by omega)]
  rw [h1, trunc32_ofNat_lt hab]

private theorem bv_add32_nat {a n : Nat} (han : a + n < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofInt 64 (n : Int))) =
      BitVec.ofNat 64 (a + n) := by
  rw [BitVec.ofInt_natCast]
  exact bv_add32 han

private theorem bv_add32_k {a : Nat} (k : Nat) (han : a + k < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofInt 64 (k : Int))) =
      BitVec.ofNat 64 (a + k) := bv_add32_nat han

private theorem bv_eq_none32 {x : Nat} (hx : x < 2 ^ 32) :
    decide (((truncBits 32 (BitVec.ofNat 64 x)).toNat : Int) =
      ((truncBits 32 (BitVec.ofInt 64 (-1))).toNat : Int)) = decide (x = Loader.none32) := by
  have hm1 : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = Loader.none32 := by decide
  rw [trunc32_ofNat_lt hx, hm1]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.cast_inj]

private theorem bv_gt_1023 {x : Nat} (hx : x < 2 ^ 32) :
    decide ((truncBits 32 (BitVec.ofInt 64 1023)).toNat <
      (truncBits 32 (BitVec.ofNat 64 x)).toNat) = decide (x > 1023) := by
  have h1023 : (truncBits 32 (BitVec.ofInt 64 1023)).toNat = 1023 := by decide
  rw [trunc32_ofNat_lt hx, h1023]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]

/-! ## Event-spec lemmas for Entry sites -/

theorem tmpl_setMaxReg {L : Launch} {g : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[Ref.refPcs.consPc .setMaxReg]? = some ins) :
    eventTmpl Prod L g t ins.op = .setMaxReg true 224 (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_setMaxReg_1)
  rfl

private theorem tmpl_clcWait_exact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t : TState} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcWait) (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ sc, eventTmpl Prod L g t ins.op =
      .wait (clcResp L g) d.cp
        (fun ok => PTX.next (setReg t Cert.Regs.reg_mbarWait_21_dst (.pred ok))) true sc := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_21)
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have haddr : t.regs Cert.Regs.reg_mbarWait_21_addr = some (b32 (L.sharedBase + 104)) := by
    rw [← rClcWaitAddr_eq]; exact hat.2.2.2.2.2.2.2.1
  have hpar : t.regs Cert.Regs.reg_mbarWait_21_val = some (b32 cp) := by
    rw [← rCp_eq]; exact hat.2.2.2.2.2.2.1.2.2.1
  have hm := mbarLoc_b32 (L := L) (g := g) haddr (by omega) (by omega)
  have hp : readBits L g t 32 (.reg Cert.Regs.reg_mbarWait_21_val) =
      .ok (truncBits 32 (BitVec.ofNat 64 cp)) := by
    simp [readBits, readReg, hpar, b32, bind, Except.bind, pure, Except.pure]
  obtain ⟨sc, htmpl⟩ := tmpl_mbar_wait_at (A := Prod) hc Cert.Shard4.code_mbarWait_21 hm hp
  rw [truncBits_phase hi.cp, ← clcResp_loc] at htmpl
  exact ⟨sc, htmpl⟩

theorem tmpl_clcWait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcWait) (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ k sc, eventTmpl Prod L g t ins.op = .wait (clcResp L g) d.cp k true sc := by
  obtain ⟨sc, h⟩ := tmpl_clcWait_exact hpre hs hi hat hc
  exact ⟨_, sc, h⟩

private theorem tmpl_clcLoad_exact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t : TState} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcLoad) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op =
      .read { loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩, size := 16, acquire := true }
        (afterLoad t [Cert.Regs.reg_load_3_dst]) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_3)
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have haddr : t.regs Cert.Regs.reg_load_3_addr = some (b32 (L.sharedBase + 144)) := by
    rw [← rClcLoadAddr_eq]; exact hat.2.2.2.2.2.2.2.1
  have hlt : L.sharedBase + 144 < 2 ^ 32 := by omega
  have hal16 : (L.sharedBase + 144) % 16 = 0 := by omega
  have heff : effAddr L g t .shared Cert.Regs.reg_load_3_addr 0 =
      .ok ⟨.shared, g / L.block, L.sharedBase + 144⟩ := by
    simp [effAddr, sharedEffAddr, readBits, readReg, haddr, b32,
      trunc32_ofNat_lt hlt, BitVec.toNat_ofNat, bind, Except.bind, pure, Except.pure,
      Nat.mod_eq_of_lt (show L.sharedBase + 144 < 18446744073709551616 by omega)]
  have helem : elemAcc ⟨.shared, g / L.block, L.sharedBase + 144⟩ 16 1 t.sub =
      .ok { loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩, size := 16 } := by
    rw [hat.2.1]; exact elemAcc_ok (by decide) (by omega)
  have hrule : (match Cert.Shard4.instr_load_3.op with
      | .mem m => m.rule | _ => none) = some .threadAccess := by decide
  simp only [eventTmpl, memTmpl, Cert.Shard4.instr_load_3,
    MemAccess.locSpace?, MemAccess.regs, DType.width, acquireLoadTmpl,
    loadTmpl, Option.getD_some, List.filterMap, id_eq]
  rw [show MemAccess.rule _ = some .threadAccess from hrule]
  simp only [true_or, and_self, ↓reduceIte]
  rw [show effAddr L g t .shared 142 0 = .ok ⟨.shared, g / L.block, L.sharedBase + 144⟩ from heff]
  simp only [bind, Except.bind, List.length_singleton]
  have helem' : elemAcc ⟨.shared, g / L.block, L.sharedBase + 144⟩ (128 / 8) 1 t.sub =
      .ok { loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩, size := 16 } := helem
  rw [helem']
  rfl

theorem tmpl_clcLoad {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcLoad) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ k, eventTmpl Prod L g t ins.op =
      .read { loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩, size := 16, acquire := true } k :=
  ⟨_, tmpl_clcLoad_exact hpre hs hat hc⟩

theorem tmpl_clcStatus {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr} {r : ClcResponse}
    (hs : d.site = .clcStatus) (hr : d.resp = .clc r) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ t', eventTmpl Prod L g t ins.op = .clcQuery .isCanceled r t' := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hr hat hc ⊢; subst hs; subst hr
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_clc_7)
  have hresp : t.regs Cert.Regs.reg_clc_7_val = some (.clc r) := by
    rw [← rClcResp_eq]; exact hat.2.2.2.2.2.2.2.1
  exact ⟨_, by
    simp only [eventTmpl, clcTmpl, Cert.Shard4.instr_clc_7, readValue, readReg,
      show t.regs 969 = some (.clc r) from hresp, clcQueryValue,
      bind, Except.bind, pure, Except.pure, ofExec]; rfl⟩

theorem tmpl_clcFirst {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr} {r : ClcResponse}
    {c : BitVec 32 × BitVec 32 × BitVec 32}
    (hs : d.site = .clcFirst) (hr : d.resp = .clc r) (hcf : r.firstCta = some c)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ t', eventTmpl Prod L g t ins.op = .clcQuery (.first .x) r t' := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hr hat hc ⊢; subst hs; subst hr
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_clc_8)
  have hresp : t.regs Cert.Regs.reg_clc_8_val = some (.clc r) := by
    rw [show Cert.Regs.reg_clc_8_val = rClcResp from rClcResp_eq.symm]
    exact hat.2.2.2.2.2.2.2.1
  exact ⟨_, by
    simp only [eventTmpl, clcTmpl, Cert.Shard4.instr_clc_8, readValue, readReg,
      show t.regs 969 = some (.clc r) from hresp, clcQueryValue, hcf,
      bind, Except.bind, pure, Except.pure, ofExec]; rfl⟩

theorem tmpl_clcFence {L : Launch} {g : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[Ref.refPcs.consPc .clcFence]? = some ins) :
    eventTmpl Prod L g t ins.op = .fenceProxy (.async (some (.shared .cta))) none (PTX.next t) :=
  tmpl_fence_proxy hc Cert.Shard4.code_fence_5

theorem tmpl_clcBar {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcBar) (htid : tidOf L g < 256)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op = .bar (tidOf L g / 32 / 4 + 1) (PTX.next t) (some 128) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_3)
  have hid : t.regs Cert.Regs.reg_bar_3_val = some (b32 (tidOf L g / 32 / 4 + 1)) := by
    rw [← rClcBarId_eq]; exact hat.2.2.2.2.2.1.2.1
  have hlt : ¬ (16 ≤ tidOf L g / 32 / 4 + 1) := by omega
  have hblk : L.block = 384 := hpre.block
  have hmod : (tidOf L g / 32 / 4 + 1) % 18446744073709551616 = tidOf L g / 32 / 4 + 1 :=
    Nat.mod_eq_of_lt (by omega)
  simp [eventTmpl, barTmpl, Cert.Shard4.instr_bar_3, readBits, readReg,
    show t.regs 145 = some (b32 (tidOf L g / 32 / 4 + 1)) from hid, b32,
    trunc32_ofNat_lt (n := tidOf L g / 32 / 4 + 1) (by omega),
    BitVec.toNat_ofNat, hmod,
    show (truncBits 32 128#64).toNat = 128 by decide, hlt, hblk,
    bind, Except.bind, pure, Except.pure]

theorem tmpl_ack {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads) (hs : d.site = .ack)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ sc, eventTmpl Prod L g t ins.op = .arrive (clcAck L g) 0 (PTX.next t) 1 true sc := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarArrive_12)
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  have hpeer : 2 * (g / L.block / 2) < L.grid := by rw [hpre.grid] at hcta ⊢; omega
  have hsame : L.clusterOfCta (g / L.block) = L.clusterOfCta (2 * (g / L.block / 2)) := by
    rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre]; omega
  have haddr : t.regs Cert.Regs.reg_mbarArrive_12_addr =
      some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
        (BitVec.ofNat 64 (L.sharedBase + 128))) := by
    rw [← rAckAddr_eq]; exact hat.2.2.2.2.2.2.2.2.1
  have hm : mbarClusterLoc L g t Cert.Regs.reg_mbarArrive_12_addr 0 = .ok (clcAck L g) := by
    have hmod : (L.sharedBase + 128) % 18446744073709551616 = L.sharedBase + 128 :=
      Nat.mod_eq_of_lt (by omega)
    have hlt32 : L.sharedBase + 128 < 4294967296 := by omega
    have hal8 : (L.sharedBase + 128) % 8 = 0 := by omega
    simp [mbarClusterLoc, sharedEffAddr, readSharedAddress, readValue, readReg, haddr, clcAck,
      Bar.loc, Bar.off, trunc32_ofNat_lt (n := L.sharedBase + 128) (by omega),
      BitVec.toNat_ofNat, hmod, hlt32, hal8, hg, hpeer, hsame,
      bind, Except.bind, pure, Except.pure]
  have hbt := readBits_imm (L := L) (g := g) (t := t) (n := 0) (by decide)
  have hbc := readBits_imm (L := L) (g := g) (t := t) (n := 1) (by decide)
  obtain ⟨sc, htmpl⟩ := tmpl_mbar_arrive_at (A := Prod) hc Cert.Shard4.code_mbarArrive_12
    (by simpa using hm) hbt hbc
  simpa [mbarStateDest] using ⟨sc, htmpl⟩

private theorem tmpl_accWait_exact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t : TState} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .accWait) (hi : Inv d)
    (htid : tidOf L g < 256) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ sc, eventTmpl Prod L g t ins.op =
      .wait (Bar.loc L (g / L.block) ⟨.acc, tidOf L g / 32 / 4, true⟩) d.ap
        (fun ok => PTX.next (setReg t Cert.Regs.reg_mbarWait_22_dst (.pred ok))) true sc := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_22)
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hw2 : tidOf L g / 32 / 4 < 2 := by omega
  have haddr : t.regs Cert.Regs.reg_mbarWait_22_addr =
      some (b32 (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 72)) := by
    rw [← rAccWaitAddr_eq]; exact hat.2.2.2.2.2.1.2.2.2.1
  have hpar : t.regs Cert.Regs.reg_mbarWait_22_val = some (b32 ap) := by
    rw [← rAp_eq]; exact hat.2.2.2.2.2.2.1.2.2.2.1
  have hm := mbarLoc_b32 (L := L) (g := g) haddr (by omega) (by omega)
  have hp : readBits L g t 32 (.reg Cert.Regs.reg_mbarWait_22_val) =
      .ok (truncBits 32 (BitVec.ofNat 64 ap)) := by
    simp [readBits, readReg, hpar, b32, bind, Except.bind, pure, Except.pure]
  obtain ⟨sc, htmpl⟩ := tmpl_mbar_wait_at (A := Prod) hc Cert.Shard4.code_mbarWait_22 hm hp
  rw [truncBits_phase hi.ap] at htmpl
  have hloc : (⟨.shared, g / L.block, L.sharedBase + 8 * (tidOf L g / 32 / 4) + 72⟩ : Loc) =
      Bar.loc L (g / L.block) ⟨.acc, tidOf L g / 32 / 4, true⟩ := by
    simp [Bar.loc, Bar.off]; omega
  rw [hloc] at htmpl
  exact ⟨sc, htmpl⟩

theorem tmpl_accWait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .accWait) (hi : Inv d)
    (htid : tidOf L g < 256) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ k sc, eventTmpl Prod L g t ins.op =
      .wait (Bar.loc L (g / L.block) ⟨.acc, tidOf L g / 32 / 4, true⟩) d.ap k true sc := by
  obtain ⟨sc, h⟩ := tmpl_accWait_exact hpre hs hi htid hat hc
  exact ⟨_, sc, h⟩

/-! ## Step lemmas for Entry sites -/

/-- Shared continuation from PC 729 (`path_entry_200` .. `path_entry_203`) to `.accWait` (PC 746).
  -/
private theorem run_to_accWait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t : TState} (_hpre : Pre P L mem0) (htid : tidOf L g < 256) (hi : Inv d)
    (hpc : t.pc = 729) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hbase : BaseRegs L g t) (hsetup : SetupRegs L g t)
    (hm : t.regs rM = some (b32 d.m)) (hn : t.regs rN = some (b32 d.n))
    (hcp : t.regs rCp = some (b32 d.cp)) (hap : t.regs rAp = some (b32 d.ap))
    (hx : t.regs rX = some (b32 d.x)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g { d with site := .accWait, m' := (nextTile d).1, n' := (nextTile d).2 } t' ∧
      Inv { d with site := .accWait, m' := (nextTile d).1, n' := (nextTile d).2 } := by
  have hlead := hsetup.1
  rw [rLead_eq] at hlead
  rw [rM_eq] at hm; rw [rN_eq] at hn; rw [rCp_eq] at hcp; rw [rAp_eq] at hap; rw [rX_eq] at hx
  have hts : t = ⟨729, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
    state_toRegsOver hpc hsub hacc hflt
  have hlt_tid := bv_tid_setup (tidOf L g) htid
  have heq := bv_eq_none32 hi.x
  have hne_lead := hlt_tid.2.1
  have hinv' : Inv { d with site := .accWait, m' := (nextTile d).1, n' := (nextTile d).2 } := by
    refine ⟨hi.m, hi.n, ?_, ?_, hi.cp, hi.ap, hi.x⟩
    · unfold nextTile; split_ifs; exact hi.m; exact claimM_lt d.x
    · unfold nextTile; split_ifs; exact hi.n; exact claimN_lt d.x
  by_cases hxn : d.x = Loader.none32
  · have hnt : nextTile d = (d.m, d.n) := by simp [nextTile, hxn]
    have hpred_eq : decide (((truncBits 32 (BitVec.ofNat 64 d.x)).toNat : Int) =
        ((truncBits 32 (BitVec.ofInt 64 (-1))).toNat : Int)) = true := by
      rw [heq]; simp [hxn]
    have hev : ∃ t', execPath Prod L g (Cert.Paths4.path_entry_200 ++ Cert.Paths4.path_entry_203)
        t = some t' ∧ AtD L g { d with site := .accWait, m' := d.m, n' := d.n } t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [hts]
        dsimp only [Cert.Paths4.path_entry_200, Cert.Paths4.path_entry_203, List.cons_append,
          List.nil_append]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, hx]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, hn]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, hm]
        apply execPath_step rfl (execInstr_guarded_take rfl
          (by simp only [PTX.V5.Tactics.reduceToRegsOver]; congr 2)
          rfl (by rw [execLocalA_prod_nonFloat (by rfl), execLocal_bra]; rfl))
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, hlead]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr]
        rfl
      · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
        · exact baseRegs_frame hbase (by simp only [List.map_cons, List.map_nil]; decide)
        · exact setupRegs_frame hsetup (by simp only [List.map_cons, List.map_nil]; decide)
        · refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
          · rw [rM_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hm
          · rw [rN_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hn
          · rw [rCp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcp
          · rw [rAp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hap
          · rw [rM'_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
          · rw [rN'_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
          · rw [rX_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hx
        · rw [rEpiLeadPred_0_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; congr 2
    obtain ⟨t', hev, hat'⟩ := hev
    rw [hnt]
    exact ⟨t', run_rtg (runPath_generic (checkCodeTable_append Cert.Paths4.path_entry_200_ok
      Cert.Paths4.path_entry_203_ok) hev), hat', by simpa [hnt] using hinv'⟩
  · have hpred_eq : decide (((truncBits 32 (BitVec.ofNat 64 d.x)).toNat : Int) =
        ((truncBits 32 (BitVec.ofInt 64 (-1))).toNat : Int)) = false := by
      rw [heq]; simp [hxn]
    have hgt := bv_gt_1023 hi.x
    by_cases hx1023 : d.x > 1023
    · have hnt : nextTile d = (0, 0) := by
        simp [nextTile, hxn, Loader.claimM, Loader.claimN, hx1023]
      have hpred_gt : decide ((truncBits 32 (BitVec.ofInt 64 1023)).toNat <
          (truncBits 32 (BitVec.ofNat 64 d.x)).toNat) = true := by
        rw [hgt]; simp [hx1023]
      have hev : ∃ t', execPath Prod L g (Cert.Paths4.path_entry_200 ++
          Cert.Paths4.path_entry_201 ++ Cert.Paths4.path_entry_203) t = some t' ∧
          AtD L g { d with site := .accWait, m' := 0, n' := 0 } t' := by
        apply Exists.intro
        refine ⟨?_, ?_⟩
        · rw [hts]
          dsimp only [Cert.Paths4.path_entry_200, Cert.Paths4.path_entry_201,
            Cert.Paths4.path_entry_203, List.cons_append, List.nil_append]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hx]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hn]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hm]
          apply execPath_step rfl (execInstr_guarded_skip rfl
            (by simp only [PTX.V5.Tactics.reduceToRegsOver]; congr 2))
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hx]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr]
          apply execPath_step rfl (execInstr_guarded_take rfl
            (by simp only [PTX.V5.Tactics.reduceToRegsOver]; congr 2)
            rfl (by rw [execLocalA_prod_nonFloat (by rfl), execLocal_bra]; rfl))
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hlead]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr]
          rfl
        · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
          · exact baseRegs_frame hbase (by simp only [List.map_cons, List.map_nil]; decide)
          · exact setupRegs_frame hsetup (by simp only [List.map_cons, List.map_nil]; decide)
          · refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
            · rw [rM_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hm
            · rw [rN_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hn
            · rw [rCp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcp
            · rw [rAp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hap
            · rw [rM'_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
            · rw [rN'_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
            · rw [rX_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hx
          · rw [rEpiLeadPred_0_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; congr 2
      obtain ⟨t', hev, hat'⟩ := hev
      rw [hnt]
      exact ⟨t', run_rtg (runPath_generic (checkCodeTable_append (checkCodeTable_append
        Cert.Paths4.path_entry_200_ok Cert.Paths4.path_entry_201_ok)
        Cert.Paths4.path_entry_203_ok) hev), hat', by simpa [hnt] using hinv'⟩
    · have hxlt : d.x < 1024 := by omega
      have hnt : nextTile d = (Loader.claimM d.x, Loader.claimN d.x) := by simp [nextTile, hxn]
      have hpred_gt : decide ((truncBits 32 (BitVec.ofInt 64 1023)).toNat <
          (truncBits 32 (BitVec.ofNat 64 d.x)).toNat) = false := by
        rw [hgt]; simp [hx1023]
      have hcm := bv_claimM_8 d.x hxlt
      have hcn := bv_claimN d.x hxlt
      have hev : ∃ t', execPath Prod L g (Cert.Paths4.path_entry_200 ++
          Cert.Paths4.path_entry_201 ++ Cert.Paths4.path_entry_202 ++
          Cert.Paths4.path_entry_203) t = some t' ∧
          AtD L g
            { d with site := .accWait, m' := Loader.claimM d.x, n' := Loader.claimN d.x } t' := by
        apply Exists.intro
        refine ⟨?_, ?_⟩
        · rw [hts]
          dsimp only [Cert.Paths4.path_entry_200, Cert.Paths4.path_entry_201,
            Cert.Paths4.path_entry_202, Cert.Paths4.path_entry_203, List.cons_append,
            List.nil_append]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hx]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hn]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hm]
          apply execPath_step rfl (execInstr_guarded_skip rfl
            (by simp only [PTX.V5.Tactics.reduceToRegsOver]; congr 2))
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hx]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr]
          apply execPath_step rfl (execInstr_guarded_skip rfl
            (by simp only [PTX.V5.Tactics.reduceToRegsOver]; congr 2))
          pcc_run [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hx, hlead]
        · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
          · exact baseRegs_frame hbase (by simp only [List.map_cons, List.map_nil]; decide)
          · exact setupRegs_frame hsetup (by simp only [List.map_cons, List.map_nil]; decide)
          · refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩
            · rw [rM_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hm
            · rw [rN_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hn
            · rw [rCp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcp
            · rw [rAp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hap
            · rw [rM'_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32, hcm]
            · rw [rN'_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32, hcn]
            · rw [rX_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hx
          · rw [rEpiLeadPred_0_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; congr 2
      obtain ⟨t', hev, hat'⟩ := hev
      rw [hnt]
      exact ⟨t', run_rtg (runPath_generic (checkCodeTable_append (checkCodeTable_append
        (checkCodeTable_append Cert.Paths4.path_entry_200_ok Cert.Paths4.path_entry_201_ok)
        Cert.Paths4.path_entry_202_ok) Cert.Paths4.path_entry_203_ok) hev),
        hat', by simpa [hnt] using hinv'⟩

theorem checkCodeTable_take {p : List (Nat × Instr)} (h : checkCodeTable kernel p) (n : Nat) :
    checkCodeTable kernel (p.take n) := by
  unfold checkCodeTable at h ⊢; rw [List.map_take, List.map_take, h]

theorem checkCodeTable_drop {p : List (Nat × Instr)} (h : checkCodeTable kernel p) (n : Nat) :
    checkCodeTable kernel (p.drop n) := by
  unfold checkCodeTable at h ⊢; rw [List.map_drop, List.map_drop, h]

/-- First 36 instructions of consumer setup (PC 620 → 656): computes `rM`, `rN`, `rLead`,
`rClcBarId`, `rOutBarId`, `rAccWaitAddr`, `rAccArrBase`, all 16 `rTcAddr j`, and `reg 103`
(`sharedBase`). -/
private theorem setup_part1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (htid : tidOf L g < 256)
    (hpc : t.pc = 620) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hbase : BaseRegs L g t) :
    ∃ t1, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      t1.pc = 656 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      BaseRegs L g t1 ∧
      t1.regs rM = some (b32 (Loader.claimM (g / L.block))) ∧
      t1.regs rN = some (b32 (Loader.claimN (g / L.block))) ∧
      t1.regs rLead = some (b32 ((tidOf L g / 32 % 4) ||| (tidOf L g % 32))) ∧
      t1.regs rClcBarId = some (b32 (tidOf L g / 32 / 4 + 1)) ∧
      t1.regs rOutBarId = some (b32 (tidOf L g / 32 / 4 + 10)) ∧
      t1.regs rAccWaitAddr = some (b32 (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 72)) ∧
      t1.regs rAccArrBase = some (b32 (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88)) ∧
      (∀ j : Fin 16, t1.regs (rTcAddr j) = some (b32 (256 * (tidOf L g / 32 / 4) + 16 * j.val))) ∧
      t1.regs 103 = some (b32 L.sharedBase) := by
  have hsbr := hpre.sharedRange; unfold sharedBytes at hsbr
  have hcta : g / L.block < 1024 := by
    have := cta_lt hpre hg; rw [hpre.grid] at this; exact this
  have hsr_cta : sregValue L g { name := .ctaid, dim := some .x } = some (g / L.block) := by
    simp [sregValue, Launch.oneDim_ctaidOf hpre.oneDimLaunch.1, Dim3.get]
  have ⟨hb1, hb2, hb3⟩ := hbase
  rw [rTid_eq] at hb1; rw [rWarp_eq] at hb2; rw [rParam2_eq] at hb3
  have hts : t = ⟨620, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
    state_toRegsOver hpc hsub hacc hflt
  have hsu := bv_tid_setup (tidOf L g) htid
  have hcm := bv_claimM (g / L.block) hcta
  have hcn := bv_claimN (g / L.block) hcta
  have hw2 : tidOf L g / 32 / 4 < 2 := by omega
  have hsb8 : truncBits 32 (truncBits 32 (BitVec.ofNat 64 L.sharedBase) +
      truncBits 32 (BitVec.ofNat 64 (8 * (tidOf L g / 32 / 4)))) =
      BitVec.ofNat 64 (L.sharedBase + 8 * (tidOf L g / 32 / 4)) := bv_add32 (by omega)
  let p1 := Cert.Paths4.path_entry_191.take 36
  have hev : ∃ t1, execPath Prod L g p1 t = some t1 ∧
      t1.pc = 656 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧ BaseRegs L g t1 ∧
      t1.regs rM = some (b32 (Loader.claimM (g / L.block))) ∧
      t1.regs rN = some (b32 (Loader.claimN (g / L.block))) ∧
      t1.regs rLead = some (b32 ((tidOf L g / 32 % 4) ||| (tidOf L g % 32))) ∧
      t1.regs rClcBarId = some (b32 (tidOf L g / 32 / 4 + 1)) ∧
      t1.regs rOutBarId = some (b32 (tidOf L g / 32 / 4 + 10)) ∧
      t1.regs rAccWaitAddr = some (b32 (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 72)) ∧
      t1.regs rAccArrBase = some (b32 (L.sharedBase + 8 * (tidOf L g / 32 / 4) + 88)) ∧
      (∀ j : Fin 16, t1.regs (rTcAddr j) = some (b32 (256 * (tidOf L g / 32 / 4) + 16 * j.val))) ∧
      t1.regs 103 = some (b32 L.sharedBase) := by
    apply Exists.intro
    refine ⟨?_, ?_⟩
    · rw [hts]
      dsimp only [p1, Cert.Paths4.path_entry_191, List.take_succ_cons, List.take_zero]
      pcc_run [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
        execLocalA_prod_addr, hsr_cta, hb1, hb2, Nat.add_zero, truncBits_idem,
        hsu.1, hsu.2.2.1, hsu.2.2.2.1, hsu.2.2.2.2.2.1, hcm, hcn, hsb8]
    · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact baseRegs_frame hbase (by simp only [List.map_cons, List.map_nil]; decide)
      · rw [rM_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
      · rw [rN_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
      · rw [rLead_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
      · rw [rClcBarId_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
        exact congrArg some (congrArg (Value.bits 32) (bv_add32_k 1 (by omega)))
      · rw [rOutBarId_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
        exact congrArg some (congrArg (Value.bits 32) (bv_add32_k 10 (by omega)))
      · rw [rAccWaitAddr_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
        exact congrArg some (congrArg (Value.bits 32) (bv_add32_k 72 (by omega)))
      · rw [rAccArrBase_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
        exact congrArg some (congrArg (Value.bits 32) (bv_add32_k 88 (by omega)))
      · intro j; rw [rTcAddr_eq j]
        fin_cases j
        all_goals
          simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
          first
            | rfl
            | (apply congrArg some; apply congrArg (Value.bits 32)
               apply bv_tc_or _ hw2; decide)
      · simp only [PTX.V5.Tactics.reduceToRegsOver, b32,
          trunc32_ofNat_lt (n := L.sharedBase) (by omega)]
  obtain ⟨t1, hev, hrest⟩ := hev
  exact ⟨t1, run_rtg (runPath_generic (checkCodeTable_take Cert.Paths4.path_entry_191_ok 36) hev),
    hrest⟩

/-- `.setMaxReg` → `.clcWait`: runs the 87-instruction consumer setup (`path_entry_191` +
`path_entry_192`), establishing `SetupRegs`, `LoopRegs`, and the `.clcWait` site registers. -/
theorem step_setMaxReg [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (htid : tidOf L g < 256) (hs : d.site = .setMaxReg) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_setMaxReg hc] at hf
  obtain ⟨_, rfl, hu⟩ := hf; cases hu
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  obtain ⟨t1, hrun1, hpc1, hsub1, hacc1, hflt1, hbase1, hm1, hn1, hlead1, hcb1, hob1, hawa1, haab1,
      htc1, h103⟩ := setup_part1 (t := PTX.next t) hpre hg htid
    (by simp [PTX.next, hat.1, Ref.refPcs])
    (by simp [PTX.next, hat.2.1, Site.sub]) (by simp [PTX.next, hat.2.2.1])
    (by simp [PTX.next, hat.2.2.2.1]) hat.2.2.2.2.1
  have ⟨hb1, hb2, _⟩ := hbase1
  rw [rTid_eq] at hb1; rw [rWarp_eq] at hb2
  rw [rLead_eq] at hlead1
  rw [rClcBarId_eq] at hcb1; rw [rOutBarId_eq] at hob1
  rw [rAccWaitAddr_eq] at hawa1; rw [rAccArrBase_eq] at haab1
  rw [rM_eq] at hm1; rw [rN_eq] at hn1
  have ht1s : t1 = ⟨656, toRegsOver [] t1.regs, t1.cf, 0, [], none⟩ :=
    state_toRegsOver hpc1 hsub1 hacc1 hflt1
  have hsu := bv_tid_setup (tidOf L g) htid
  have hw2 : tidOf L g / 32 / 4 < 2 := by omega
  have hsb16k : truncBits 32 (truncBits 32 (BitVec.ofNat 64 L.sharedBase) +
      truncBits 32 (BitVec.ofNat 64 (16384 * (tidOf L g / 32 / 4)))) =
      BitVec.ofNat 64 (L.sharedBase + 16384 * (tidOf L g / 32 / 4)) := bv_add32 (by omega)
  have hst0 := stage_lt (tidOf L g) htid 0 (by decide)
  have hst1 := stage_lt (tidOf L g) htid 1 (by decide)
  have hst2 := stage_lt (tidOf L g) htid 2 (by decide)
  have hst3 := stage_lt (tidOf L g) htid 3 (by decide)
  have hsp := bv_stage_parts (tidOf L g) htid
  dsimp only at hsp
  have h197 : truncBits 32 (BitVec.ofInt 64 197632) =
      truncBits 32 (BitVec.ofNat 64 197632) := by decide
  have h205 : truncBits 32 (BitVec.ofInt 64 205824) =
      truncBits 32 (BitVec.ofNat 64 205824) := by decide
  let p2 := Cert.Paths4.path_entry_191.drop 36 ++ Cert.Paths4.path_entry_192
  let d' : D := ⟨.clcWait, Loader.claimM (g / L.block), Loader.claimN (g / L.block),
    m', n', 0, 0, resp, x, acc, base⟩
  have hev : ∃ t', execPath Prod L g p2 t1 = some t' ∧ AtD L g d' t' := by
    apply Exists.intro
    refine ⟨?_, ?_⟩
    · rw [ht1s]
      dsimp only [p2, Cert.Paths4.path_entry_191, Cert.Paths4.path_entry_192,
        List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
      pcc_run [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
        execLocalA_prod_addr, hb1, hb2, hlead1, h103, Nat.add_zero, truncBits_idem,
        hsu.2.2.2.2.1, hsu.2.2.2.2.2.2, hsb16k,
        hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1,
        hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2]
    · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact baseRegs_frame hbase1 (by simp only [List.map_cons, List.map_nil]; decide)
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [rLead_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hlead1
        · rw [rClcBarId_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hcb1
        · rw [rOutBarId_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hob1
        · rw [rAccWaitAddr_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hawa1
        · rw [rAccArrBase_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact haab1
        · rw [rRowOff_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
        · rw [rStageBase_0_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32, h197]
          rw [bv_add32 (by omega),
            show L.sharedBase + 16384 * (tidOf L g / 32 / 4) + 197632 =
              L.sharedBase + 197632 + 16384 * (tidOf L g / 32 / 4) by omega]
        · rw [rStageBase_1_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32, h205]
          rw [bv_add32 (by omega),
            show L.sharedBase + 16384 * (tidOf L g / 32 / 4) + 205824 =
              L.sharedBase + 205824 + 16384 * (tidOf L g / 32 / 4) by omega]
        · intro j
          rw [rTcAddr_eq j]; dsimp only
          rw [regs_frame_keys (by
            simp only [List.map_cons, List.map_nil]; revert j; decide +kernel)]
          have htcj := htc1 j; rw [rTcAddr_eq j] at htcj; exact htcj
        · intro b i
          rw [rStoreAddr_eq b i]
          have hbi : ∀ (s k : Nat), s < 16384 → k ≤ 205824 →
              truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 L.sharedBase) +
                truncBits 32 (BitVec.ofNat 64 (2 * s))) +
                truncBits 32 (BitVec.ofNat 64 k)) =
                BitVec.ofNat 64 (L.sharedBase + k + 2 * s) := fun s k hs hk => by
            rw [bv_add32 (by omega), ← trunc32_ofNat_lt (n := L.sharedBase + 2 * s) (by omega),
              bv_add32 (by omega),
                show L.sharedBase + 2 * s + k = L.sharedBase + k + 2 * s by omega]
          have hbi0 : ∀ (s : Nat), s < 16384 →
              truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 L.sharedBase) +
                truncBits 32 (BitVec.ofNat 64 (2 * s))) +
                truncBits 32 (BitVec.ofNat 64 197632)) =
                BitVec.ofNat 64 (L.sharedBase + 197632 + 8192 * (0 : Fin 2).val + 2 * s) :=
            fun s hs => by
              rw [hbi s 197632 hs (by omega),
                show L.sharedBase + 197632 + 2 * s =
                  L.sharedBase + 197632 + 8192 * (0 : Fin 2).val + 2 * s by omega]
          have hbi1 : ∀ (s : Nat), s < 16384 →
              truncBits 32 (truncBits 32 (truncBits 32 (BitVec.ofNat 64 L.sharedBase) +
                truncBits 32 (BitVec.ofNat 64 (2 * s))) +
                truncBits 32 (BitVec.ofNat 64 205824)) =
                BitVec.ofNat 64 (L.sharedBase + 197632 + 8192 * (1 : Fin 2).val + 2 * s) :=
            fun s hs => by
              rw [hbi s 205824 hs (by omega),
                show L.sharedBase + 205824 + 2 * s =
                  L.sharedBase + 197632 + 8192 * (1 : Fin 2).val + 2 * s by omega]
          fin_cases b <;> fin_cases i
          · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, h197]
            exact congrArg some (congrArg (Value.bits 32) (hbi0 _ hst0))
          · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, h197]
            exact congrArg some (congrArg (Value.bits 32) (hbi0 _ hst1))
          · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, h197]
            exact congrArg some (congrArg (Value.bits 32) (hbi0 _ hst2))
          · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, h197]
            exact congrArg some (congrArg (Value.bits 32) (hbi0 _ hst3))
          · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, h205]
            exact congrArg some (congrArg (Value.bits 32) (hbi1 _ hst0))
          · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, h205]
            exact congrArg some (congrArg (Value.bits 32) (hbi1 _ hst1))
          · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, h205]
            exact congrArg some (congrArg (Value.bits 32) (hbi1 _ hst2))
          · simp only [PTX.V5.Tactics.reduceToRegsOver, b32, h205]
            exact congrArg some (congrArg (Value.bits 32) (hbi1 _ hst3))
      · refine ⟨?_, ?_, ?_, ?_, fun h => by simp [d', D.afterBar] at h⟩
        · rw [rM_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hm1
        · rw [rN_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact hn1
        · rw [rCp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, d', b32]; rfl
        · rw [rAp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, d', b32]; rfl
      · rw [rClcWaitAddr_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
        exact congrArg some (congrArg (Value.bits 32) (bv_add32_k 104 (by omega)))
      · rw [rSharedBase_eq]
        simp only [PTX.V5.Tactics.reduceToRegsOver, b32,
          trunc32_ofNat_lt (n := L.sharedBase) (by omega)]
      · rw [rLeadPred0_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]
        exact congrArg some (congrArg Value.pred (by simpa [decide_eq_decide] using hsu.2.1))
  obtain ⟨t', hev, hat'⟩ := hev
  exact .inl (.inr ⟨d', t', by simp [next, d'],
    hrun1.trans (run_rtg (runPath_generic (checkCodeTable_append
      (checkCodeTable_drop Cert.Paths4.path_entry_191_ok 36)
      Cert.Paths4.path_entry_192_ok) hev)),
    hat', ⟨claimM_lt _, claimN_lt _, hi.m', hi.n', show (0 : Nat) < 2 by decide,
      show (0 : Nat) < 2 by decide, hi.x⟩⟩)

/-- `.clcWait` → `.clcLoad` (if `ok`) or `.clcWait` (if `!ok`). -/
theorem step_clcWait [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcWait)
    (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  obtain ⟨sc, htmpl⟩ := tmpl_clcWait_exact hpre rfl hi hat hc
  rw [htmpl] at hf
  obtain ⟨ok, rfl, hu⟩ := hf; cases hu
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  set t1 := PTX.next (setReg t Cert.Regs.reg_mbarWait_21_dst (.pred ok)) with ht1
  have ht1s : t1 = ⟨708, toRegsOver [] t1.regs, t1.cf, 0, [], none⟩ :=
    state_toRegsOver (by simp [ht1, PTX.next, setReg, hat.1, Ref.refPcs])
      (by simp [ht1, PTX.next, setReg, hat.2.1, Site.sub])
      (by simp [ht1, PTX.next, setReg, hat.2.2.1])
      (by simp [ht1, PTX.next, setReg, hat.2.2.2.1])
  have hok : t1.regs 1026 = some (.pred ok) := by
    simp [ht1, PTX.next, setReg, Cert.Regs.reg_mbarWait_21_dst]
  have hne : ∀ r, r ≠ 1026 → t1.regs r = t.regs r := fun r hr => by
    simp [ht1, PTX.next, setReg, Cert.Regs.reg_mbarWait_21_dst, Function.update_of_ne hr]
  have hbase1 : BaseRegs L g t1 := baseRegs_next (baseRegs_setReg hat.2.2.2.2.1 (by decide))
  have hsetup1 : SetupRegs L g t1 := setupRegs_next (setupRegs_setReg hat.2.2.2.2.2.1 (by decide))
  let d0 : D := ⟨.clcWait, m, n, m', n', cp, ap, resp, x, acc, base⟩
  have hloop1 : LoopRegs d0 t1 := loopRegs_next (loopRegs_setReg hat.2.2.2.2.2.2.1 (by decide))
  have hlp0 : t1.regs 8 = some (.pred (decide ((tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0))) := by
    rw [hne _ (by decide), ← rLeadPred0_eq]; exact hat.2.2.2.2.2.2.2.2.2
  cases ok with
  | false =>
    have hev : ∃ t', execPath Prod L g (Cert.Paths4.path_entry_193 ++ Cert.Paths4.path_entry_194)
        t1 = some t' ∧ AtD L g d0 t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [ht1s]
        dsimp only [Cert.Paths4.path_entry_193, Cert.Paths4.path_entry_194, List.cons_append,
          List.nil_append]
        apply execPath_step rfl (execInstr_guarded_skip rfl
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, hok]))
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr]
        rfl
      · refine ⟨rfl, rfl, rfl, rfl, baseRegs_frame hbase1 (by decide),
          setupRegs_frame hsetup1 (by decide),
          loopRegs_frame hloop1 (by decide) rfl rfl rfl rfl rfl rfl rfl id, ?_, ?_, ?_⟩
        · have hwa := hat.2.2.2.2.2.2.2.1
          rw [rClcWaitAddr_eq] at hwa ⊢; simp only [PTX.V5.Tactics.reduceToRegsOver]
          rw [hne _ (by decide)]; exact hwa
        · have hsb := hat.2.2.2.2.2.2.2.2.1
          rw [rSharedBase_eq] at hsb ⊢; simp only [PTX.V5.Tactics.reduceToRegsOver]
          rw [hne _ (by decide)]; exact hsb
        · rw [rLeadPred0_eq]; exact hlp0
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨d0, t', by simp [next, d0],
      run_rtg (runPath_generic (checkCodeTable_append Cert.Paths4.path_entry_193_ok
        Cert.Paths4.path_entry_194_ok) hev), hat', hi⟩)
  | true =>
    have hsb : t1.regs 146 = some (b32 L.sharedBase) := by
      rw [hne _ (by decide), ← rSharedBase_eq]; exact hat.2.2.2.2.2.2.2.2.1
    have hev : ∃ t', execPath Prod L g (Cert.Paths4.path_entry_193 ++ Cert.Paths4.path_entry_195)
        t1 = some t' ∧ AtD L g { d0 with site := .clcLoad } t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [ht1s]
        dsimp only [Cert.Paths4.path_entry_193, Cert.Paths4.path_entry_195, List.cons_append,
          List.nil_append]
        apply execPath_step rfl (execInstr_guarded_take rfl
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, hok]; rfl)
          rfl (by rw [execLocalA_prod_nonFloat (by rfl), execLocal_bra]; rfl))
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, hsb]
        rfl
      · refine ⟨rfl, rfl, rfl, rfl,
          baseRegs_frame hbase1 (by simp only [List.map_cons, List.map_nil]; decide),
          setupRegs_frame hsetup1 (by simp only [List.map_cons, List.map_nil]; decide),
          loopRegs_frame hloop1 (by simp only [List.map_cons, List.map_nil]; decide)
            rfl rfl rfl rfl rfl rfl rfl (fun h => by simp [D.afterBar] at h), ?_, ?_⟩
        · rw [rClcLoadAddr_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
          exact congrArg some (congrArg (Value.bits 32) (bv_add32_k 144 (by omega)))
        · rw [rLeadPred0_eq]; exact hlp0
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨{ d0 with site := .clcLoad }, t', by simp [next, d0],
      run_rtg (runPath_generic (checkCodeTable_append Cert.Paths4.path_entry_193_ok
        Cert.Paths4.path_entry_195_ok) hev), hat',
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

/-- `.clcLoad` → `.clcStatus` (if `Flow.responseOf bs = some rr`) or dead. -/
theorem step_clcLoad [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcLoad)
    (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_clcLoad_exact hpre rfl hat hc] at hf
  obtain ⟨bs, _, rfl, hu⟩ := hf; cases hu
  have h712 := codeTable_at Cert.Paths4.path_entry_196_ok (i := 0) rfl
  have h713 := codeTable_at Cert.Paths4.path_entry_196_ok (i := 1) rfl
  have h714 := Cert.Shard4.code_clc_7
  have hr := Flow.response_step (K := kernel) (A := Prod) (L := L) (g := g) (bs := bs)
    (pc := Ref.refPcs.consPc .clcLoad) (by decide) h712 h713 h714
    hat.1 hat.2.1 hat.2.2.1 hat.2.2.2.1 prod_noUnpack128 prod_noPack128
  cases hq : Flow.responseOf bs with
  | none =>
    exact .inr ⟨by simp [next, hq], hr.2 (Flow.responseOf_none.mp hq)⟩
  | some rr =>
    obtain ⟨t', hl, hpc', hsub', hacc', hflt', hd, hframe⟩ :=
      hr.1 rr (Flow.responseOf_some.mp hq)
    have hfr : ∀ r, r ∉ ([968, 905, 906, 969] : List Nat) → t'.regs r = t.regs r := hframe
    have hbase' : BaseRegs L g t' := by
      obtain ⟨b1, b2, b3⟩ := hat.2.2.2.2.1
      refine ⟨?_, ?_, ?_⟩
      · rw [rTid_eq] at b1 ⊢; exact (hfr _ (by decide)).trans b1
      · rw [rWarp_eq] at b2 ⊢; exact (hfr _ (by decide)).trans b2
      · rw [rParam2_eq] at b3 ⊢; exact (hfr _ (by decide)).trans b3
    have hsetup' : SetupRegs L g t' := by
      obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := hat.2.2.2.2.2.1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [rLead_eq] at s1 ⊢; exact (hfr _ (by decide)).trans s1
      · rw [rClcBarId_eq] at s2 ⊢; exact (hfr _ (by decide)).trans s2
      · rw [rOutBarId_eq] at s3 ⊢; exact (hfr _ (by decide)).trans s3
      · rw [rAccWaitAddr_eq] at s4 ⊢; exact (hfr _ (by decide)).trans s4
      · rw [rAccArrBase_eq] at s5 ⊢; exact (hfr _ (by decide)).trans s5
      · rw [rRowOff_eq] at s6 ⊢; exact (hfr _ (by decide)).trans s6
      · rw [rStageBase_0_eq] at s7 ⊢; exact (hfr _ (by decide)).trans s7
      · rw [rStageBase_1_eq] at s8 ⊢; exact (hfr _ (by decide)).trans s8
      · intro j; specialize s9 j; rw [rTcAddr_eq j] at s9 ⊢
        exact (hfr _ (by simp; omega)).trans s9
      · intro b i; specialize s10 b i; rw [rStoreAddr_eq b i] at s10 ⊢
        exact (hfr _ (by simp; omega)).trans s10
    let d' : D := ⟨.clcStatus, m, n, m', n', cp, ap, .clc rr, x, acc, base⟩
    have hloop' : LoopRegs d' t' := by
      obtain ⟨lm, ln, lcp, lap, _⟩ := hat.2.2.2.2.2.2.1
      refine ⟨?_, ?_, ?_, ?_, fun h => by simp [d', D.afterBar] at h⟩
      · rw [rM_eq] at lm ⊢; exact (hfr _ (by decide)).trans lm
      · rw [rN_eq] at ln ⊢; exact (hfr _ (by decide)).trans ln
      · rw [rCp_eq] at lcp ⊢; exact (hfr _ (by decide)).trans lcp
      · rw [rAp_eq] at lap ⊢; exact (hfr _ (by decide)).trans lap
    refine .inl (.inr ⟨d', t', by simp [next, hq, d'], hl,
      ⟨by rw [hpc']; rfl, hsub', hacc', hflt', hbase', hsetup', hloop', ?_, ?_⟩,
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)
    · rw [rClcResp_eq]; exact hd
    · rw [rLeadPred0_eq]
      exact (hfr _ (by decide)).trans (by rw [← rLeadPred0_eq]; exact hat.2.2.2.2.2.2.2.2)

/-- `.clcStatus` → `.clcFirst` (if `r.firstCta.isSome`) or `.clcFence` (if `r.firstCta = none`). -/
theorem step_clcStatus [CodeParams] {L : Launch} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hs : d.site = .clcStatus) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_clc_7)
  obtain ⟨r, v, hr, hq, rfl, rfl⟩ := fires_clcQuery hf
  have hresp : t.regs Cert.Regs.reg_clc_7_val = some resp := by
    rw [← rClcResp_eq]; exact hat.2.2.2.2.2.2.2.1
  simp only [readValue, readReg, show t.regs 969 = some resp from hresp, pure, Except.pure] at hr
  cases hr
  simp only [clcQueryValue] at hq; cases hq
  set t1 := PTX.next (setReg t Cert.Regs.reg_clc_7_dst (.pred r.firstCta.isSome)) with ht1
  have ht1s : t1 = ⟨715, toRegsOver [] t1.regs, t1.cf, 0, [], none⟩ :=
    state_toRegsOver (by simp [ht1, PTX.next, setReg, hat.1, Ref.refPcs])
      (by simp [ht1, PTX.next, setReg, hat.2.1, Site.sub])
      (by simp [ht1, PTX.next, setReg, hat.2.2.1])
      (by simp [ht1, PTX.next, setReg, hat.2.2.2.1])
  have h1027 : t1.regs 1027 = some (.pred r.firstCta.isSome) := by
    simp [ht1, PTX.next, setReg, Cert.Regs.reg_clc_7_dst]
  have hne : ∀ r', r' ≠ 1027 → t1.regs r' = t.regs r' := fun r' hr' => by
    simp [ht1, PTX.next, setReg, Cert.Regs.reg_clc_7_dst, Function.update_of_ne hr']
  have hbase1 : BaseRegs L g t1 := baseRegs_next (baseRegs_setReg hat.2.2.2.2.1 (by decide))
  have hsetup1 : SetupRegs L g t1 := setupRegs_next (setupRegs_setReg hat.2.2.2.2.2.1 (by decide))
  let d0 : D := ⟨.clcStatus, m, n, m', n', cp, ap, .clc r, x, acc, base⟩
  have hloop1 : LoopRegs d0 t1 := loopRegs_next (loopRegs_setReg hat.2.2.2.2.2.2.1 (by decide))
  have hlp0 : t1.regs 8 = some (.pred (decide ((tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0))) := by
    rw [hne _ (by decide), ← rLeadPred0_eq]; exact hat.2.2.2.2.2.2.2.2
  have hix : Loader.none32 < 2 ^ 32 := by decide
  cases hcf : r.firstCta with
  | some c =>
    rw [hcf] at h1027
    have hev : ∃ t', execPath Prod L g Cert.Paths4.path_entry_197 t1 = some t' ∧
        AtD L g { d0 with site := .clcFirst, x := Loader.none32 } t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [ht1s]; dsimp only [Cert.Paths4.path_entry_197]
        pcc_run [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, h1027]
      · refine ⟨rfl, rfl, rfl, rfl,
          baseRegs_frame hbase1 (by simp only [List.map_cons, List.map_nil]; decide),
          setupRegs_frame hsetup1 (by simp only [List.map_cons, List.map_nil]; decide),
          ?_, ?_, ?_, ?_⟩
        · obtain ⟨lm, ln, lcp, lap, _⟩ := hloop1
          rw [rM_eq] at lm; rw [rN_eq] at ln; rw [rCp_eq] at lcp; rw [rAp_eq] at lap
          refine ⟨?_, ?_, ?_, ?_, fun h => by simp [D.afterBar] at h⟩
          · rw [rM_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact lm
          · rw [rN_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact ln
          · rw [rCp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact lcp
          · rw [rAp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; exact lap
        · rw [rClcResp_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]
          rw [hne _ (by decide)]; exact hresp
        · rw [rClcFirstGuard_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
        · rw [rLeadPred0_eq]; exact hlp0
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨{ d0 with site := .clcFirst, x := Loader.none32 }, t',
      by simp [next, hcf, d0],
      run_rtg (runPath_generic Cert.Paths4.path_entry_197_ok hev), hat',
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hix⟩⟩)
  | none =>
    rw [hcf] at h1027
    let skip718 : List (Nat × Instr) := [(Cert.Shard4.pc_clc_8, Cert.Shard4.instr_clc_8)]
    have hskip_ok : checkCodeTable kernel skip718 := by
      simp [checkCodeTable, skip718]; exact Cert.Shard4.code_clc_8
    have hev : ∃ t', execPath Prod L g (Cert.Paths4.path_entry_197 ++ skip718) t1 = some t' ∧
        AtD L g { d0 with site := .clcFence, x := Loader.none32 } t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [ht1s]
        dsimp only [Cert.Paths4.path_entry_197, skip718,
          Cert.Shard4.instr_clc_8, List.cons_append, List.nil_append]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, h1027]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr]
        apply execPath_step rfl (execInstr_guarded_skip rfl
          (by simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl))
        rfl
      · refine ⟨rfl, rfl, rfl, rfl,
          baseRegs_frame hbase1 (by simp only [List.map_cons, List.map_nil]; decide),
          setupRegs_frame hsetup1 (by simp only [List.map_cons, List.map_nil]; decide),
          ?_, ?_, ?_⟩
        · obtain ⟨lm, ln, lcp, lap, _⟩ := hloop1
          rw [rM_eq] at lm; rw [rN_eq] at ln; rw [rCp_eq] at lcp; rw [rAp_eq] at lap
          refine ⟨?_, ?_, ?_, ?_, fun h => by simp [D.afterBar] at h⟩
          · rw [rM_eq]; exact lm
          · rw [rN_eq]; exact ln
          · rw [rCp_eq]; exact lcp
          · rw [rAp_eq]; exact lap
        · rw [rX_eq]; simp only [b32, Loader.none32]
          exact congrArg some (congrArg (Value.bits 32) (by decide))
        · rw [rLeadPred0_eq]; exact hlp0
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨{ d0 with site := .clcFence, x := Loader.none32 }, t',
      by simp [next, hcf, d0],
      run_rtg (runPath_generic (checkCodeTable_append Cert.Paths4.path_entry_197_ok hskip_ok) hev),
      hat', ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hix⟩⟩)

/-- `.clcFirst` → `.clcFence` (0 local steps). -/
theorem step_clcFirst [CodeParams] {L : Launch} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hs : d.site = .clcFirst) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_clc_8)
  obtain ⟨r, v, hr, hq, rfl, rfl⟩ := fires_clcQuery hf
  have hresp : t.regs Cert.Regs.reg_clc_8_val = some resp := by
    rw [show Cert.Regs.reg_clc_8_val = rClcResp from rClcResp_eq.symm]
    exact hat.2.2.2.2.2.2.2.1
  simp only [readValue, readReg, show t.regs 969 = some resp from hresp, pure, Except.pure] at hr
  cases hr
  obtain ⟨⟨cx, cy, cz⟩, hcf⟩ : ∃ c, r.firstCta = some c := by
    cases h : r.firstCta with
    | none => simp [clcQueryValue, h] at hq
    | some c => exact ⟨c, rfl⟩
  simp only [clcQueryValue, hcf, pure, Except.pure] at hq; cases hq
  have hne : ∀ r', r' ≠ 143 → (PTX.next (setReg t 143 (b32 cx.toNat))).regs r' = t.regs r' :=
    fun r' hr' => by simp [PTX.next, setReg, Function.update_of_ne hr']
  let d' : D := ⟨.clcFence, m, n, m', n', cp, ap, .clc r, cx.toNat, acc, base⟩
  refine .inl (.inr ⟨d', _, by simp [next, hcf, d'], .refl,
    ⟨by simp [PTX.next, setReg, hat.1, Ref.refPcs,
      d'],
     by simp [PTX.next, setReg, hat.2.1, Site.sub, d'],
     by simp [PTX.next, setReg, hat.2.2.1],
     by simp [PTX.next, setReg, hat.2.2.2.1], ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, cx.isLt⟩⟩)
  · exact baseRegs_next (baseRegs_setReg hat.2.2.2.2.1 (by decide))
  · exact setupRegs_next (setupRegs_setReg hat.2.2.2.2.2.1 (by decide))
  · obtain ⟨lm, ln, lcp, lap, _⟩ := hat.2.2.2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, fun h => by simp [d', D.afterBar] at h⟩
    · rw [rM_eq] at lm ⊢; exact (hne _ (by decide)).trans lm
    · rw [rN_eq] at ln ⊢; exact (hne _ (by decide)).trans ln
    · rw [rCp_eq] at lcp ⊢; exact (hne _ (by decide)).trans lcp
    · rw [rAp_eq] at lap ⊢; exact (hne _ (by decide)).trans lap
  · rw [rX_eq]; simp [PTX.next, setReg, Cert.Regs.reg_clc_8_dst, b32, d']
  · rw [rLeadPred0_eq]
    exact (hne _ (by decide)).trans (by rw [← rLeadPred0_eq]; exact hat.2.2.2.2.2.2.2.2.2)

/-- `.clcFence` → `.clcBar` (0 local steps). -/
theorem step_clcFence [CodeParams] {L : Launch} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hs : d.site = .clcFence) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_clcFence hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  exact .inl (.inr ⟨⟨.clcBar, m, n, m', n', cp, ap, resp, x, acc, base⟩, PTX.next t, by simp [next],
    .refl,
    ⟨by simp [PTX.next, hat.1, Ref.refPcs],
     by simp [PTX.next, hat.2.1, Site.sub], by simp [PTX.next, hat.2.2.1],
     by simp [PTX.next, hat.2.2.2.1], hat.2.2.2.2.1, hat.2.2.2.2.2⟩,
    ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

/-- `.clcBar` → `.ack` (if `first L g = true`) or `.accWait` (if `first L g = false`). -/
theorem step_clcBar [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (htid : tidOf L g < 256) (hs : d.site = .clcBar) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_clcBar hpre rfl htid hat hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have ht1s : PTX.next t = ⟨721, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
    state_toRegsOver (by simp [PTX.next, hat.1, Ref.refPcs])
      (by simp [PTX.next, hat.2.1, Site.sub]) (by simp [PTX.next, hat.2.2.1])
      (by simp [PTX.next, hat.2.2.2.1])
  have hlp0 : t.regs 8 = some (.pred (decide ((tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0))) := by
    rw [← rLeadPred0_eq]; exact hat.2.2.2.2.2.2.2.2
  let d0 : D := ⟨.clcBar, m, n, m', n', cp, ap, resp, x, acc, base⟩
  by_cases hfirst : first L g = true
  · have hlead0 : (tidOf L g / 32 % 4 ||| tidOf L g % 32) = 0 := by
      simpa [first] using hfirst
    have hp8 : decide ((tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0) = false := by simp [hlead0]
    have hmapa := map_zero hpre hg (L.sharedBase + 128)
    have hsb128 : L.sharedBase + 128 < 2 ^ 32 := by omega
    have hadd128 : truncBits 32 (truncBits 32 (BitVec.ofNat 64 L.sharedBase) +
        truncBits 32 (BitVec.ofInt 64 128)) = BitVec.ofNat 64 (L.sharedBase + 128) :=
      bv_add32_k 128 hsb128
    have hev : ∃ t', execPath Prod L g (Cert.Paths4.path_entry_198 ++ Cert.Paths4.path_entry_199)
        (PTX.next t) = some t' ∧ AtD L g { d0 with site := .ack } t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [ht1s]
        dsimp only [Cert.Paths4.path_entry_198, Cert.Paths4.path_entry_199, List.cons_append,
          List.nil_append]
        apply execPath_step rfl (execInstr_guarded_skip rfl
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, hlp0, hp8]))
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, Nat.add_zero]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, truncBits_idem, hadd128]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr, readSharedAddress, hg, cta_lt hpre hg, hsb128,
          and_self, or_self, true_or, ↓reduceIte,
          trunc32_ofNat_lt hsb128, show (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 by decide,
          BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show L.sharedBase + 128 < 18446744073709551616 by omega), hmapa]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr]
        rfl
      · refine ⟨rfl, rfl, rfl, rfl,
          baseRegs_frame hat.2.2.2.2.1 (by simp only [List.map_cons, List.map_nil]; decide),
          setupRegs_frame hat.2.2.2.2.2.1 (by simp only [List.map_cons, List.map_nil]; decide),
          loopRegs_frame hat.2.2.2.2.2.2.1 (by simp only [List.map_cons, List.map_nil]; decide)
            rfl rfl rfl rfl rfl rfl rfl (fun h => by simp [D.afterBar] at h), ?_, ?_, ?_⟩
        · rw [rX_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]
          rw [show (143 : Nat) = rX from rX_eq.symm]; exact hat.2.2.2.2.2.2.2.1
        · rw [rAckAddr_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]
        · rw [rAckGuard_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]; rfl
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨{ d0 with site := .ack }, t', by simp [next, hfirst, d0],
      run_rtg (runPath_generic (checkCodeTable_append Cert.Paths4.path_entry_198_ok
        Cert.Paths4.path_entry_199_ok) hev), hat',
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)
  · have hleadne : (tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0 := by
      simpa [first] using hfirst
    have hp8 : decide ((tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0) = true := by simp [hleadne]
    have hbr : execPath Prod L g Cert.Paths4.path_entry_198 (PTX.next t) =
        some ⟨729, t.regs, t.cf, 0, [], none⟩ := by
      rw [ht1s]; dsimp only [Cert.Paths4.path_entry_198]
      apply execPath_step rfl (execInstr_guarded_take rfl
        (by simp only [PTX.V5.Tactics.reduceToRegsOver, hlp0, hp8]; rfl)
        rfl (by rw [execLocalA_prod_nonFloat (by rfl), execLocal_bra]; rfl))
      rfl
    obtain ⟨t', hrtg, hat', hi'⟩ := run_to_accWait (d := d0) hpre htid hi
      (t := ⟨729, t.regs, t.cf, 0, [], none⟩) rfl rfl rfl rfl
      hat.2.2.2.2.1 hat.2.2.2.2.2.1
      hat.2.2.2.2.2.2.1.1 hat.2.2.2.2.2.2.1.2.1 hat.2.2.2.2.2.2.1.2.2.1 hat.2.2.2.2.2.2.1.2.2.2.1
      hat.2.2.2.2.2.2.2.1
    exact .inl (.inr ⟨_, t', by simp [next, hfirst, d0],
      (run_rtg (runPath_generic Cert.Paths4.path_entry_198_ok hbr)).trans hrtg, hat', hi'⟩)

/-- `.ack` → `.accWait`: runs `path_entry_200` .. `path_entry_203`. -/
theorem step_ack [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (htid : tidOf L g < 256) (hs : d.site = .ack) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  obtain ⟨sc, htmpl⟩ := tmpl_ack hpre hg rfl hat hc
  rw [htmpl] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  let d0 : D := ⟨.ack, m, n, m', n', cp, ap, resp, x, acc, base⟩
  obtain ⟨t', hrtg, hat', hi'⟩ := run_to_accWait (d := d0) hpre htid hi
    (t := PTX.next t)
    (by simp [PTX.next, hat.1, Ref.refPcs])
    (by simp [PTX.next, hat.2.1, Site.sub]) (by simp [PTX.next, hat.2.2.1])
    (by simp [PTX.next, hat.2.2.2.1])
    hat.2.2.2.2.1 hat.2.2.2.2.2.1
    hat.2.2.2.2.2.2.1.1 hat.2.2.2.2.2.2.1.2.1 hat.2.2.2.2.2.2.1.2.2.1 hat.2.2.2.2.2.2.1.2.2.2.1
    hat.2.2.2.2.2.2.2.1
  exact .inl (.inr ⟨_, t', by simp [next, d0], hrtg, hat', hi'⟩)

/-- `.accWait` → `.load 0` (if `ok`) or `.accWait` (if `!ok`). -/
theorem step_accWait [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .accWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  obtain ⟨sc, htmpl⟩ := tmpl_accWait_exact hpre rfl hi htid hat hc
  rw [htmpl] at hf
  obtain ⟨ok, rfl, hu⟩ := hf; cases hu
  set t1 := PTX.next (setReg t Cert.Regs.reg_mbarWait_22_dst (.pred ok)) with ht1
  have ht1s : t1 = ⟨747, toRegsOver [] t1.regs, t1.cf, 0, [], none⟩ :=
    state_toRegsOver (by simp [ht1, PTX.next, setReg, hat.1, Ref.refPcs])
      (by simp [ht1, PTX.next, setReg, hat.2.1, Site.sub])
      (by simp [ht1, PTX.next, setReg, hat.2.2.1])
      (by simp [ht1, PTX.next, setReg, hat.2.2.2.1])
  have h1030 : t1.regs 1030 = some (.pred ok) := by
    simp [ht1, PTX.next, setReg, Cert.Regs.reg_mbarWait_22_dst]
  have hne : ∀ r, r ≠ 1030 → t1.regs r = t.regs r := fun r hr => by
    simp [ht1, PTX.next, setReg, Cert.Regs.reg_mbarWait_22_dst, Function.update_of_ne hr]
  have hbase1 : BaseRegs L g t1 := baseRegs_next (baseRegs_setReg hat.2.2.2.2.1 (by decide))
  have hsetup1 : SetupRegs L g t1 := setupRegs_next (setupRegs_setReg hat.2.2.2.2.2.1 (by decide))
  let d0 : D := ⟨.accWait, m, n, m', n', cp, ap, resp, x, acc, base⟩
  have hloop1 : LoopRegs d0 t1 := loopRegs_next (loopRegs_setReg hat.2.2.2.2.2.2.1 (by decide))
  have hp11 : t1.regs (rEpiLeadPred 0) =
      some (.pred (decide ((tidOf L g / 32 % 4 ||| tidOf L g % 32) ≠ 0))) := by
    rw [rEpiLeadPred_0_eq, hne _ (by decide), ← rEpiLeadPred_0_eq]; exact hat.2.2.2.2.2.2.2
  cases ok with
  | false =>
    have hev : ∃ t', execPath Prod L g (Cert.Paths4.path_entry_204 ++ Cert.Paths4.path_entry_205)
        t1 = some t' ∧ AtD L g d0 t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [ht1s]
        dsimp only [Cert.Paths4.path_entry_204, Cert.Paths4.path_entry_205, List.cons_append,
          List.nil_append]
        apply execPath_step rfl (execInstr_guarded_skip rfl
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, h1030]))
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr]
        rfl
      · exact ⟨rfl, rfl, rfl, rfl, baseRegs_frame hbase1 (by decide),
          setupRegs_frame hsetup1 (by decide),
          loopRegs_frame hloop1 (by decide) rfl rfl rfl rfl rfl rfl rfl id,
          by rw [rEpiLeadPred_0_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]
             rw [← rEpiLeadPred_0_eq]; exact hp11⟩
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨d0, t', by simp [next, d0],
      run_rtg (runPath_generic (checkCodeTable_append Cert.Paths4.path_entry_204_ok
        Cert.Paths4.path_entry_205_ok) hev), hat', hi⟩)
  | true =>
    have hev : ∃ t', execPath Prod L g Cert.Paths4.path_entry_204 t1 = some t' ∧
        AtD L g { d0 with site := .load 0 } t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [ht1s]; dsimp only [Cert.Paths4.path_entry_204]
        apply execPath_step rfl (execInstr_guarded_take rfl
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, h1030]; rfl)
          rfl (by rw [execLocalA_prod_nonFloat (by rfl), execLocal_bra]; rfl))
        rfl
      · refine ⟨rfl, rfl, rfl, rfl, baseRegs_frame hbase1 (by decide),
          setupRegs_frame hsetup1 (by decide),
          loopRegs_frame hloop1 (by decide) rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl),
          by rw [rEpiLeadPred_0_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver]
             rw [← rEpiLeadPred_0_eq]; exact hp11,
          fun _ h => by omega⟩
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨{ d0 with site := .load 0 }, t', by simp [next, d0],
      run_rtg (runPath_generic Cert.Paths4.path_entry_204_ok hev), hat',
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

end
end PTX.Kernels.Fp16Gemm8192.Proof.Consumer
