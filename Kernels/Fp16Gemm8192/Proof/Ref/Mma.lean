-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs

public section

/-! # Pure-PCC v5.3 MMA thread state predicate (`Ref/Mma.lean`)
Defines the register-table-free concrete state predicate `AtD` for the MMA warps (warps 8 and 9
on the cluster's leader CTA) anchored solely to semantic register extractors over the certified
PTX shards (`Cert.Shard0`, `Cert.Shard3`, `Cert.Shard4`), verified privately against `Cert.Regs`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Mma
open PTX PTX.V5.Core
noncomputable section
/-- The fixed upper bits of the SM100 shared-memory MMA matrix descriptor. -/
abbrev descC : Nat := 4611756662049472512

/-- The A-matrix shared descriptor for slot 0 of warp `w` (start address in 16-byte units). -/
@[expose] def aDesc (L : Launch) (w : Nat) : Nat :=
  descC + (L.sharedBase + 1024) / 16 + 1024 * (w % 2)

/-- The B-matrix shared base for slot 0 (in 16-byte units). -/
@[expose] def bBase (L : Launch) : Nat := (L.sharedBase + 132096) / 16

/-- The cluster-mapped shared pointer to the cluster's CLC acknowledgement barrier. -/
@[expose] def ackPtr (L : Launch) (g : Nat) : Value :=
  .ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
    (BitVec.ofNat 64 (L.sharedBase + 128))

/-! ### Semantic register anchors (extracted from certified shard instructions) -/
@[expose] def opndReg : Opnd → Nat
  | .reg r => r
  | _ => 0

@[expose] def opDst0 : Op → Nat
  | .move m => (m.dsts.head?.join).getD 0
  | .int i => (i.dsts.head?.join).getD 0
  | .warp w => (w.dsts.head?.join).getD 0
  | .clcQuery _ d _ => d
  | _ => 0

@[expose] def opBase : Op → Nat
  | .mbarWait _ b _ _ _ _ => b
  | .mbarArrive b _ _ _ _ _ _ _ => b
  | .tcCommit _ b _ _ => b
  | .tcMma m => m.d
  | .mem m => match m.addr.base with | .reg r _ => r | _ => 0
  | _ => 0

@[expose] def opSrc (op : Op) (i : Nat) : Nat :=
  match op with
  | .int x => opndReg (x.srcs.getD i (.imm 0))
  | .warp w => opndReg (w.mask.getD (.imm 0))
  | .mbarWait _ _ _ p _ _ => opndReg p
  | .clcQuery _ _ s => opndReg s
  | .tcCommit _ _ _ mk => opndReg (mk.getD (.imm 0))
  | .tcMma m =>
    match i with
    | 0 => match m.a with | .smem s => opndReg s | _ => 0
    | 1 => opndReg m.bdesc
    | 2 => opndReg m.idesc
    | 3 => opndReg (m.mask.getD 0 (.imm 0))
    | 4 => opndReg m.enableD
    | _ => 0
  | _ => 0

@[expose] def insGuard (ins : Instr) : Nat := (ins.guard.map Prod.fst).getD 0

@[expose] def shardIns (code : List Instr) (base pc : Nat) : Instr :=
  code.getD (pc - base) ⟨none, .ret⟩

private def fullInstr (s : Fin 4) : Instr :=
  (#[Cert.Shard3.instr_mbarWait_17, Cert.Shard3.instr_mbarWait_18,
     Cert.Shard3.instr_mbarWait_19, Cert.Shard3.instr_mbarWait_20]).getD s.val ⟨none, .ret⟩

private def commitInstr (s : Fin 4) : Instr :=
  (#[Cert.Shard3.instr_tc_1, Cert.Shard3.instr_tc_2,
     Cert.Shard3.instr_tc_3, Cert.Shard3.instr_tc_4]).getD s.val ⟨none, .ret⟩

private def mmaInstr (s j : Fin 4) : Instr :=
  (#[Cert.Shard3.instr_mma_0, Cert.Shard3.instr_mma_1, Cert.Shard3.instr_mma_2,
     Cert.Shard3.instr_mma_3, Cert.Shard3.instr_mma_4, Cert.Shard3.instr_mma_5,
     Cert.Shard3.instr_mma_6, Cert.Shard3.instr_mma_7, Cert.Shard3.instr_mma_8,
     Cert.Shard3.instr_mma_9, Cert.Shard3.instr_mma_10, Cert.Shard3.instr_mma_11,
     Cert.Shard3.instr_mma_12, Cert.Shard3.instr_mma_13, Cert.Shard3.instr_mma_14,
     Cert.Shard3.instr_mma_15]).getD (4 * s.val + j.val) ⟨none, .ret⟩

@[expose] def rW : Nat := 48
@[expose] def rElectMask : Nat := 836
@[expose] def rElectFlag : Nat := 835
@[expose] def rClcSmem : Nat := 858
@[expose] def rClcBar : Nat := 849
@[expose] def rClcPar : Nat := 883
@[expose] def rClcLoad : Nat := 851
@[expose] def rClcResp : Nat := 975
@[expose] def rClcX : Nat := 852
@[expose] def rClcFirstGuard : Nat := 1003
@[expose] def rAckAddr : Nat := 855
@[expose] def rAckGuard : Nat := 1004
@[expose] def rQ : Nat := 884
@[expose] def rAccBar : Nat := 857
@[expose] def rAccPar : Nat := 882
@[expose] def rFullPar : Nat := 885
@[expose] def rLoopSmem : Nat := 871
@[expose] def rAccFlag : Nat := 886
@[expose] def rBBase : Nat := 898
@[expose] def rTmemD : Nat := 861
@[expose] def rIdesc : Nat := 862
@[expose] def rMask0 : Nat := 863
@[expose] def rCommitMask : Nat := 44
@[expose] def rAccCommitBar : Nat := 872
@[expose] def rAccCommitMask : Nat := 45
@[expose] def rExitPred : Nat := 42

@[expose] def fullAddr (s : Fin 4) : Nat := if s.val = 0 then 859 else 863 + 2 * s.val
@[expose] def commitAddr (s : Fin 4) : Nat := 864 + 2 * s.val
@[expose] def mmaA (s j : Fin 4) : Nat := 934 + 8 * s.val + 2 * j.val
@[expose] def mmaB (s j : Fin 4) : Nat := 935 + 8 * s.val + 2 * j.val
@[expose] def mmaEn (s j : Fin 4) : Nat := 1007 + 5 * s.val + j.val

private theorem anchors_match_cert :
    rW = opDst0 Cert.Shard0.instr_shfl_0.op ∧
    rElectMask = opSrc Cert.Shard3.instr_elect_3.op 0 ∧
    rElectFlag = opDst0 (shardIns Cert.Shard3.shardCode Cert.Shard3.basePc
      (Cert.Shard3.pc_elect_3 + 1)).op ∧
    rClcSmem = opDst0 (shardIns Cert.Shard3.shardCode Cert.Shard3.basePc
      (Cert.Shard3.pc_mbarWait_15 - 3)).op ∧
    rClcBar = opBase Cert.Shard3.instr_mbarWait_15.op ∧
    rClcPar = opSrc Cert.Shard3.instr_mbarWait_15.op 0 ∧
    rClcLoad = opBase Cert.Shard3.instr_load_2.op ∧
    rClcResp = opSrc Cert.Shard3.instr_clc_5.op 0 ∧
    rClcX = opDst0 Cert.Shard3.instr_clc_6.op ∧
    rClcFirstGuard = insGuard Cert.Shard3.instr_clc_6 ∧
    rAckAddr = opBase Cert.Shard3.instr_mbarArrive_11.op ∧
    rAckGuard = insGuard Cert.Shard3.instr_mbarArrive_11 ∧
    rQ = opDst0 (shardIns Cert.Shard3.shardCode Cert.Shard3.basePc
      (Cert.Shard3.pc_fence_4 + 2)).op ∧
    rAccBar = opBase Cert.Shard3.instr_mbarWait_16.op ∧
    rAccPar = opSrc Cert.Shard3.instr_mbarWait_16.op 0 ∧
    rFullPar = opSrc Cert.Shard3.instr_mbarWait_17.op 0 ∧
    rLoopSmem = opDst0 (shardIns Cert.Shard3.shardCode Cert.Shard3.basePc
      (Cert.Shard3.pc_mbarWait_17 - 3)).op ∧
    rAccFlag = opDst0 (shardIns Cert.Shard3.shardCode Cert.Shard3.basePc
      (Cert.Shard3.pc_mbarWait_16 + 3)).op ∧
    rBBase = opSrc (shardIns Cert.Shard3.shardCode Cert.Shard3.basePc
      (Cert.Shard3.pc_mma_1 + 1)).op 0 ∧
    rTmemD = opBase Cert.Shard3.instr_mma_0.op ∧
    rIdesc = opSrc Cert.Shard3.instr_mma_0.op 2 ∧
    rMask0 = opSrc Cert.Shard3.instr_mma_0.op 3 ∧
    rCommitMask = opSrc Cert.Shard3.instr_tc_1.op 0 ∧
    rAccCommitBar = opBase Cert.Shard3.instr_tc_5.op ∧
    rAccCommitMask = opSrc Cert.Shard3.instr_tc_5.op 0 ∧
    rExitPred = insGuard (shardIns Cert.Shard4.shardCode Cert.Shard4.basePc
      (Cert.Shard4.pc_bar_21 + 1)) ∧
    (∀ s : Fin 4, fullAddr s = opBase (fullInstr s).op) ∧
    (∀ s : Fin 4, commitAddr s = opBase (commitInstr s).op) ∧
    (∀ s j : Fin 4, mmaA s j = opSrc (mmaInstr s j).op 0 ∧
      mmaB s j = opSrc (mmaInstr s j).op 1 ∧ mmaEn s j = opSrc (mmaInstr s j).op 4) ∧
    rW = Cert.Regs.reg_shfl_0_dst ∧ rElectMask = Cert.Regs.reg_elect_3_val ∧
    rClcBar = Cert.Regs.reg_mbarWait_15_addr ∧ rClcPar = Cert.Regs.reg_mbarWait_15_val ∧
    rClcLoad = Cert.Regs.reg_load_2_addr ∧ rClcResp = Cert.Regs.reg_clc_5_val ∧
    rClcX = Cert.Regs.reg_clc_6_dst ∧ rClcFirstGuard = Cert.Regs.reg_clc_6_guard ∧
    rAckAddr = Cert.Regs.reg_mbarArrive_11_addr ∧ rAckGuard = Cert.Regs.reg_mbarArrive_11_guard ∧
    rQ = Cert.Regs.reg_mbarArrive_11_addr_rhs ∧ rAccBar = Cert.Regs.reg_mbarWait_16_addr ∧
    rAccPar = Cert.Regs.reg_mbarWait_16_val ∧ rFullPar = Cert.Regs.reg_mbarWait_17_val ∧
    rTmemD = Cert.Regs.reg_mma_0_addr ∧ rIdesc = Cert.Regs.reg_mma_0_src2 ∧
    rMask0 = Cert.Regs.reg_mma_0_src3 ∧ rCommitMask = Cert.Regs.reg_tc_1_val ∧
    rAccCommitBar = Cert.Regs.reg_tc_5_addr ∧ rAccCommitMask = Cert.Regs.reg_tc_5_val := by
  decide +kernel

/-! ### Concrete state predicate `AtD` -/
/-- Loop-invariant registers initialized once after `elect` and preserved across the task loop. -/
@[expose] def LoopInv (L : Launch) (d : D) (t : TState) : Prop :=
  t.regs rW = some (b32 d.w) ∧
  t.regs rAccBar = some (b32 (L.sharedBase + 8 * (d.w % 2) + 88)) ∧
  t.regs rAccCommitBar = some (b32 (L.sharedBase + 8 * (d.w % 2) + 72)) ∧
  t.regs rTmemD = some (b32 (256 * (d.w % 2))) ∧
  t.regs rAccPar = some (b32 d.ap) ∧
  t.regs rClcPar = some (b32 d.cp) ∧
  t.regs rFullPar = some (b32 d.fp) ∧
  t.regs rBBase = some (b64 (bBase L)) ∧
  t.regs (mmaA 0 0) = some (b64 (aDesc L d.w)) ∧
  t.regs (mmaB 0 0) = some (b64 (descC + bBase L)) ∧
  t.regs (mmaA 0 1) = some (b64 (aDesc L d.w + 2)) ∧
  t.regs (mmaB 0 1) = some (b64 (descC + bBase L + 2)) ∧
  t.regs (mmaA 0 2) = some (b64 (aDesc L d.w + 4))

/-- Site-specific register invariant of an MMA thread at `d`. -/
@[expose] def SiteRegs (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  match d.site with
  | .elect =>
    t.regs rW = some (b32 d.w) ∧ t.regs rElectFlag = some (b32 0) ∧
    t.regs rElectMask = some (b32 4294967295)
  | .clcWait =>
    LoopInv L d t ∧ t.regs rClcSmem = some (b32 L.sharedBase) ∧
    t.regs rClcBar = some (b32 (L.sharedBase + 104))
  | .clcLoad =>
    LoopInv L d t ∧ t.regs rClcSmem = some (b32 L.sharedBase) ∧
    t.regs rClcLoad = some (b32 (L.sharedBase + 144))
  | .clcStatus =>
    LoopInv L d t ∧ t.regs rClcSmem = some (b32 L.sharedBase) ∧
    t.regs rClcResp = some d.resp
  | .clcFirst =>
    LoopInv L d t ∧ t.regs rClcSmem = some (b32 L.sharedBase) ∧
    t.regs rClcResp = some d.resp ∧ t.regs rClcFirstGuard = some (.pred true)
  | .clcFence =>
    LoopInv L d t ∧ t.regs rClcSmem = some (b32 L.sharedBase) ∧
    t.regs rClcX = some (b32 d.x)
  | .ack =>
    LoopInv L d t ∧ t.regs rClcX = some (b32 d.x) ∧ t.regs rQ = some (b32 d.q) ∧
    t.regs rAckAddr = some (ackPtr L g) ∧ t.regs rAckGuard = some (.pred true)
  | .accWait =>
    LoopInv L d t ∧ t.regs rClcX = some (b32 d.x) ∧ t.regs rQ = some (b32 d.q)
  | .full s =>
    LoopInv L d t ∧ t.regs rClcX = some (b32 d.x) ∧ t.regs rQ = some (b32 d.q) ∧
    t.regs rLoopSmem = some (b32 L.sharedBase) ∧
    t.regs (fullAddr s) = some (b32 (L.sharedBase + 8 + 8 * s.val)) ∧
    t.regs rAccFlag = some (b32 (if s.val = 0 ∧ d.q = 0 then 0 else 1)) ∧
    (0 < s.val → t.regs rIdesc = some (b32 272629776) ∧ t.regs rMask0 = some (b32 0) ∧
      t.regs rCommitMask = some (.bits 16 (BitVec.ofNat 64 3)))
  | .mma s j =>
    LoopInv L d t ∧ t.regs rClcX = some (b32 d.x) ∧ t.regs rQ = some (b32 d.q) ∧
    t.regs rLoopSmem = some (b32 L.sharedBase) ∧
    t.regs rIdesc = some (b32 272629776) ∧ t.regs rMask0 = some (b32 0) ∧
    t.regs (mmaA s j) = some (b64 (aDesc L d.w + 2048 * s.val + 2 * j.val)) ∧
    t.regs (mmaB s j) = some (b64 (descC + bBase L + 1024 * s.val + 2 * j.val)) ∧
    t.regs (mmaEn s j) = some (.pred (accumulates d.q s.val j.val)) ∧
    (0 < s.val ∨ 0 < j.val → t.regs rAccFlag = some (b32 1)) ∧
    (0 < s.val → t.regs rCommitMask = some (.bits 16 (BitVec.ofNat 64 3)))
  | .commit s =>
    LoopInv L d t ∧ t.regs rClcX = some (b32 d.x) ∧ t.regs rQ = some (b32 d.q) ∧
    t.regs rLoopSmem = some (b32 L.sharedBase) ∧
    t.regs rIdesc = some (b32 272629776) ∧ t.regs rMask0 = some (b32 0) ∧
    t.regs rAccFlag = some (b32 1) ∧
    t.regs rCommitMask = some (.bits 16 (BitVec.ofNat 64 3)) ∧
    t.regs (commitAddr s) = some (b32 (L.sharedBase + 40 + 8 * s.val))
  | .accCommit =>
    LoopInv L d t ∧ t.regs rClcX = some (b32 d.x) ∧
    t.regs rAccCommitMask = some (.bits 16 (BitVec.ofNat 64 3))
  | .exitArrive | .exitWait => t.regs rExitPred = some (.pred true)
  | .exit => True

/-- Concrete thread-state predicate for MMA state `d`. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = Ref.refPcs.mmaPc d.site ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ SiteRegs L g d t

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = Ref.refPcs.mmaPc d.site := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = 0 := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

/-- Every MMA site instruction is a non-local event instruction whose guard holds under `AtD`. -/
theorem guardOk {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    ∃ ins, kernel.code[Ref.refPcs.mmaPc d.site]? = some ins ∧
      ins.op.isLocal = false ∧ guardHolds t ins.guard = .ok true := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  obtain ⟨-, -, -, -, hreg⟩ := h
  cases site with
  | elect => exact ⟨_, Cert.Shard3.code_elect_3, rfl, rfl⟩
  | clcWait => exact ⟨_, Cert.Shard3.code_mbarWait_15, rfl, rfl⟩
  | clcLoad => exact ⟨_, Cert.Shard3.code_load_2, rfl, rfl⟩
  | clcStatus => exact ⟨_, Cert.Shard3.code_clc_5, rfl, rfl⟩
  | clcFirst =>
    refine ⟨_, Cert.Shard3.code_clc_6, rfl, ?_⟩
    have hg : t.regs (insGuard Cert.Shard3.instr_clc_6) = some (.pred true) := hreg.2.2.2
    simp only [insGuard, Cert.Shard3.instr_clc_6, Option.map_some, Option.getD_some] at hg
    simp [guardHolds, readReg, Cert.Shard3.instr_clc_6, hg, bind, Except.bind, pure, Except.pure]
  | clcFence => exact ⟨_, Cert.Shard3.code_fence_4, rfl, rfl⟩
  | ack =>
    refine ⟨_, Cert.Shard3.code_mbarArrive_11, rfl, ?_⟩
    have hg : t.regs (insGuard Cert.Shard3.instr_mbarArrive_11) = some (.pred true) := hreg.2.2.2.2
    simp only [insGuard, Cert.Shard3.instr_mbarArrive_11, Option.map_some, Option.getD_some] at hg
    simp [guardHolds, readReg, Cert.Shard3.instr_mbarArrive_11, hg, bind, Except.bind, pure,
      Except.pure]
  | accWait => exact ⟨_, Cert.Shard3.code_mbarWait_16, rfl, rfl⟩
  | full s =>
    refine ⟨fullInstr s, ?_, ?_, ?_⟩
    · match s with
      | ⟨0, _⟩ => exact Cert.Shard3.code_mbarWait_17
      | ⟨1, _⟩ => exact Cert.Shard3.code_mbarWait_18
      | ⟨2, _⟩ => exact Cert.Shard3.code_mbarWait_19
      | ⟨3, _⟩ => exact Cert.Shard3.code_mbarWait_20
    · match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    · match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  | mma s j =>
    refine ⟨mmaInstr s j, ?_, ?_, ?_⟩
    · match s, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact Cert.Shard3.code_mma_0
      | ⟨0, _⟩, ⟨1, _⟩ => exact Cert.Shard3.code_mma_1
      | ⟨0, _⟩, ⟨2, _⟩ => exact Cert.Shard3.code_mma_2
      | ⟨0, _⟩, ⟨3, _⟩ => exact Cert.Shard3.code_mma_3
      | ⟨1, _⟩, ⟨0, _⟩ => exact Cert.Shard3.code_mma_4
      | ⟨1, _⟩, ⟨1, _⟩ => exact Cert.Shard3.code_mma_5
      | ⟨1, _⟩, ⟨2, _⟩ => exact Cert.Shard3.code_mma_6
      | ⟨1, _⟩, ⟨3, _⟩ => exact Cert.Shard3.code_mma_7
      | ⟨2, _⟩, ⟨0, _⟩ => exact Cert.Shard3.code_mma_8
      | ⟨2, _⟩, ⟨1, _⟩ => exact Cert.Shard3.code_mma_9
      | ⟨2, _⟩, ⟨2, _⟩ => exact Cert.Shard3.code_mma_10
      | ⟨2, _⟩, ⟨3, _⟩ => exact Cert.Shard3.code_mma_11
      | ⟨3, _⟩, ⟨0, _⟩ => exact Cert.Shard3.code_mma_12
      | ⟨3, _⟩, ⟨1, _⟩ => exact Cert.Shard3.code_mma_13
      | ⟨3, _⟩, ⟨2, _⟩ => exact Cert.Shard3.code_mma_14
      | ⟨3, _⟩, ⟨3, _⟩ => exact Cert.Shard3.code_mma_15
    · match s, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
      | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
      | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
    · match s, j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
      | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
      | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
  | commit s =>
    refine ⟨commitInstr s, ?_, ?_, ?_⟩
    · match s with
      | ⟨0, _⟩ => exact Cert.Shard3.code_tc_1
      | ⟨1, _⟩ => exact Cert.Shard3.code_tc_2
      | ⟨2, _⟩ => exact Cert.Shard3.code_tc_3
      | ⟨3, _⟩ => exact Cert.Shard3.code_tc_4
    · match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    · match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  | accCommit => exact ⟨_, Cert.Shard3.code_tc_5, rfl, rfl⟩
  | exitArrive => exact ⟨_, Cert.Shard4.code_bar_20, rfl, rfl⟩
  | exitWait => exact ⟨_, Cert.Shard4.code_bar_21, rfl, rfl⟩
  | exit => exact ⟨_, Cert.Shard4.code_exit_0, rfl, rfl⟩

@[expose] def commitSpec (L : Launch) (g : Nat) (s : Fin 4) : TcCommit.Spec :=
  ⟨.two, ⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩, 3, (g / L.block) / 2 * 2, 2⟩

@[expose] def accSpec (L : Launch) (g w : Nat) : TcCommit.Spec :=
  ⟨.two, ⟨.shared, g / L.block, L.sharedBase + 8 * (w % 2) + 72⟩, 3, (g / L.block) / 2 * 2, 2⟩

@[expose] def QueryResp (d : D) : Prop := (d.site = .clcStatus → ∃ r, d.resp = .clc r) ∧
  (d.site = .clcFirst → ∃ r, d.resp = .clc r ∧ r.firstCta.isSome)
end
end PTX.Kernels.Fp16Gemm8192.Proof.Mma
