-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4

public section

/-! # Pure-PCC v5.3 loader state predicate (`Ref/Loader.lean`)
Semantic, register-table-free predicate `AtD L g d t` for every `Loader.Site`, anchored strictly to
the decoded site instructions via `Ref.refPcs` (zero `Ref.Live`, zero `factsFrom`, zero
`List (Nat × Value)`, zero raw register numbers). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Loader
open PTX PTX.V5.Core PTX.V5.Cert
noncomputable section
/-! ## Semantic register extractors anchored to `Decoded.kernel.code` via `Ref.refPcs` -/
abbrev dst0Of (ins : Instr) : Nat :=
  match ins.op with
  | .move m => match m.dsts with | some r :: _ => r | _ => 0
  | .int i => match i.dsts with | some r :: _ => r | _ => 0
  | .addr (.cvta _ _ _ d _) => d
  | .addr (.mapa _ _ d _ _) => d
  | .cvt c => c.d
  | .mbarWait p _ _ _ _ _ => p
  | .clcQuery _ d _ => d
  | .warp w => match w.dsts with | some r :: _ => r | _ => 0
  | _ => 0

abbrev cvtaSrcOf (ins : Instr) : Nat :=
  match ins.op with
  | .addr (.cvta _ _ _ _ (.reg r)) => r
  | _ => 0

abbrev guardRegOf (ins : Instr) : Nat :=
  match ins.guard with
  | some (r, _) => r
  | none => 0

abbrev instrAt (pc : Nat) : Instr :=
  kernel.code[pc]?.getD ⟨none, .ret⟩

abbrev waitInstr (b : Fin 8) : Instr :=
  instrAt (Ref.refPcs.loaderPc (.wait b))

abbrev loadInstr (b : Fin 8) (j : Fin 3) : Instr :=
  instrAt (Ref.refPcs.loaderPc (.load b j))

abbrev arriveInstr (b : Fin 8) : Instr :=
  instrAt (Ref.refPcs.loaderPc (.arrive b))

abbrev drainInstr (i : Fin 4) : Instr :=
  instrAt (Ref.refPcs.loaderPc (.drain i))

abbrev siteInstr (s : Site) : Instr :=
  instrAt (Ref.refPcs.loaderPc s)

/-! ## Semantic register aliases -/
abbrev rWarp : Nat := dst0Of (instrAt (Ref.refPcs.proPc .shfl))
abbrev rCp : Nat :=
  match (siteInstr .clcWait).op with | .mbarWait _ _ _ (.reg r) _ _ => r | _ => 0
abbrev rRow0 : Nat := dst0Of (instrAt (Ref.refPcs.loaderPc (.wait 0) - 8))
abbrev rRow1 : Nat := dst0Of (instrAt (Ref.refPcs.loaderPc (.wait 0) - 7))
abbrev rColB : Nat := dst0Of (instrAt (Ref.refPcs.loaderPc (.wait 0) - 6))
abbrev rQ : Nat := dst0Of (instrAt (Ref.refPcs.loaderPc (.wait 0) - 5))
abbrev rParamA : Nat := cvtaSrcOf (instrAt (Ref.refPcs.loaderPc (.wait 0) + 7))
abbrev rParamB : Nat := cvtaSrcOf (instrAt (Ref.refPcs.loaderPc (.load 0 1) + 4))
abbrev rMapA : Nat :=
  match (loadInstr 0 0).op with | .cpTensor _ _ _ _ (.reg r) _ _ _ _ _ _ => r | _ => 0
abbrev rMapB : Nat :=
  match (loadInstr 0 2).op with | .cpTensor _ _ _ _ (.reg r) _ _ _ _ _ _ => r | _ => 0
abbrev rFullPtr (s : Fin 4) : Nat :=
  match (arriveInstr ⟨s.val, by omega⟩).op with | .mbarArrive r _ _ _ _ _ _ _ => r | _ => 0
abbrev rShared (b : Fin 8) : Nat :=
  dst0Of (instrAt (Ref.refPcs.loaderPc (.wait b) - 4))
abbrev rWaitPred (b : Fin 8) : Nat := dst0Of (waitInstr b)
abbrev rWaitAddr (b : Fin 8) : Nat :=
  match (waitInstr b).op with | .mbarWait _ r _ _ _ _ => r | _ => 0
abbrev rWaitPar (b : Fin 8) : Nat :=
  match (waitInstr b).op with | .mbarWait _ _ _ (.reg r) _ _ => r | _ => 0
abbrev rLoadDst (b : Fin 8) (j : Fin 3) : Nat :=
  match (loadInstr b j).op with | .cpTensor _ _ r _ _ _ _ _ _ _ _ => r | _ => 0
abbrev rLoadK (b : Fin 8) : Nat :=
  match (loadInstr b 0).op with | .cpTensor _ _ _ _ _ (.reg r :: _) _ _ _ _ _ => r | _ => 0
abbrev rLoadRow (b : Fin 8) (j : Fin 3) : Nat :=
  match (loadInstr b j).op with | .cpTensor _ _ _ _ _ [_, .reg r] _ _ _ _ _ => r | _ => 0
abbrev rArriveTx (b : Fin 8) : Nat :=
  match (arriveInstr b).op with | .mbarArrive _ _ (.reg r) _ _ _ _ _ => r | _ => 0
abbrev rSharedClc : Nat := dst0Of (instrAt (Ref.refPcs.loaderPc .clcWait - 3))
abbrev rClcWaitAddr : Nat :=
  match (siteInstr .clcWait).op with | .mbarWait _ r _ _ _ _ => r | _ => 0
abbrev rClcLoadAddr : Nat :=
  match (siteInstr .clcLoad).op with
  | .mem a => match a.addr.base with | .reg r _ => r | _ => 0
  | _ => 0
abbrev rClcResp : Nat :=
  match (siteInstr .clcStatus).op with | .clcQuery _ _ (.reg r) => r | _ => 0
abbrev rClcFirstGuard : Nat := guardRegOf (siteInstr .clcFirst)
abbrev rX : Nat := dst0Of (siteInstr .clcFirst)
abbrev rAckAddr : Nat :=
  match (siteInstr .ack).op with | .mbarArrive r _ _ _ _ _ _ _ => r | _ => 0
abbrev rAckGuard : Nat := guardRegOf (siteInstr .ack)
abbrev rSharedDrain : Nat := dst0Of (instrAt (Ref.refPcs.loaderPc (.drain 0) - 4))
abbrev rDrainPred (i : Fin 4) : Nat := dst0Of (drainInstr i)
abbrev rDrainAddr (i : Fin 4) : Nat :=
  match (drainInstr i).op with | .mbarWait _ r _ _ _ _ => r | _ => 0
abbrev rDrainPar : Nat :=
  match (drainInstr 0).op with | .mbarWait _ _ _ (.reg r) _ _ => r | _ => 0
abbrev rExitPred : Nat := dst0Of (instrAt (Ref.refPcs.loaderPc .exitArrive - 1))

/-! ## Semantic value helpers & Pure-PCC `AtD` predicate -/
/-- The row of the box of part `j` of a load of tile `(m, n)` by a loader of CTA rank `r`. -/
@[expose] def loadRow (m n r j : Nat) : Nat :=
  if j < 2 then outputRow m r j 0 else 256 * n + 128 * r

/-- Cluster-mapped shared pointer to slot `s`'s full barrier on the cluster's leader CTA. -/
abbrev fullPtr (L : Launch) (g s : Nat) : Value :=
  .ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
    (BitVec.ofNat 64 (L.sharedBase + 8 + 8 * s))

/-- Cluster-mapped shared pointer to the leader CTA's CLC acknowledgement barrier. -/
abbrev ackPtr (L : Launch) (g : Nat) : Value :=
  .ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
    (BitVec.ofNat 64 (L.sharedBase + 128))

/-- Registers invariant across the entire loader lifetime (K-loop and CLC). -/
@[expose] def LoopInvRegs (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.regs rWarp = some (b32 11) ∧
  t.regs rParamA = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
  t.regs rParamB = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
  t.regs (rFullPtr 0) = some (fullPtr L g 0) ∧
  t.regs rCp = some (b32 d.cp)

/-- Additional registers invariant across one K-loop trip. -/
@[expose] def KLoopRegs (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  LoopInvRegs L g d t ∧
  t.regs rRow0 = some (b32 (512 * d.m)) ∧
  t.regs rRow1 = some (b32 (512 * d.m + 128)) ∧
  t.regs rColB = some (b32 (256 * d.n)) ∧
  t.regs rQ = some (b32 d.q)

/-- Full-barrier pointers already materialized by block `b` (`s = 1..3` computed in blocks 1..3). -/
@[expose] def FullPtrsReady (L : Launch) (g : Nat) (lim : Nat) (t : TState) : Prop :=
  (1 ≤ lim → t.regs (rFullPtr 1) = some (fullPtr L g 1)) ∧
  (2 ≤ lim → t.regs (rFullPtr 2) = some (fullPtr L g 2)) ∧
  (3 ≤ lim → t.regs (rFullPtr 3) = some (fullPtr L g 3))

/-- Pure-PCC concrete state predicate for a loader in abstract state `d`. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = Ref.refPcs.loaderPc d.site ∧
  t.sub = 0 ∧
  t.acc = [] ∧
  t.fault = none ∧
  match d.site with
  | .wait b =>
    KLoopRegs L g d t ∧
    t.regs (rShared b) = some (b32 L.sharedBase) ∧
    t.regs (rWaitAddr b) = some (b32 (L.sharedBase + 40 + 8 * (b.val % 4))) ∧
    t.regs (rWaitPar b) = some (b32 (InputRing.producerParity b)) ∧
    (1 ≤ b.val → t.regs rMapA = some (.ptr 64 true (.param "gemm_kernel_param_0") 0)) ∧
    (1 ≤ b.val → t.regs rMapB = some (.ptr 64 true (.param "gemm_kernel_param_1") 0)) ∧
    (b.val = 1 → t.regs (rLoadK 0) = some (b32 (64 * d.q))) ∧
    (2 ≤ b.val → t.regs (rLoadK 1) = some (b32 (64 * (d.q + 1)))) ∧
    FullPtrsReady L g (b.val - 1) t
  | .load b j =>
    KLoopRegs L g d t ∧
    t.regs (rShared b) = some (b32 L.sharedBase) ∧
    t.regs rMapA = some (.ptr 64 true (.param "gemm_kernel_param_0") 0) ∧
    (1 ≤ b.val ∨ j.val = 2 → t.regs rMapB = some (.ptr 64 true (.param "gemm_kernel_param_1") 0)) ∧
    t.regs (rLoadK b) = some (b32 (64 * (d.q + b.val))) ∧
    (2 ≤ b.val → t.regs (rLoadK 1) = some (b32 (64 * (d.q + 1)))) ∧
    FullPtrsReady L g b.val t ∧
    t.regs (rLoadDst b j) = some (b32 (L.sharedBase + InputRing.stageOff (b.val % 4) j.val)) ∧
    t.regs (rLoadRow b j) = some (b32 (loadRow d.m d.n (g / L.block % 2) j.val))
  | .arrive b =>
    KLoopRegs L g d t ∧
    t.regs rMapA = some (.ptr 64 true (.param "gemm_kernel_param_0") 0) ∧
    t.regs rMapB = some (.ptr 64 true (.param "gemm_kernel_param_1") 0) ∧
    (b.val = 0 → t.regs (rLoadK 0) = some (b32 (64 * d.q))) ∧
    (1 ≤ b.val → t.regs (rLoadK 1) = some (b32 (64 * (d.q + 1)))) ∧
    FullPtrsReady L g b.val t ∧
    t.regs (rArriveTx b) = some (b32 98304)
  | .clcWait =>
    LoopInvRegs L g d t ∧
    t.regs rSharedClc = some (b32 L.sharedBase) ∧
    t.regs rClcWaitAddr = some (b32 (L.sharedBase + 104))
  | .clcLoad =>
    LoopInvRegs L g d t ∧
    t.regs rSharedClc = some (b32 L.sharedBase) ∧
    t.regs rClcLoadAddr = some (b32 (L.sharedBase + 144))
  | .clcStatus =>
    LoopInvRegs L g d t ∧
    t.regs rSharedClc = some (b32 L.sharedBase) ∧
    t.regs rClcResp = some d.resp
  | .clcFirst =>
    LoopInvRegs L g d t ∧
    t.regs rSharedClc = some (b32 L.sharedBase) ∧
    t.regs rClcResp = some d.resp ∧
    t.regs rClcFirstGuard = some (.pred true)
  | .clcFence =>
    LoopInvRegs L g d t ∧
    t.regs rSharedClc = some (b32 L.sharedBase) ∧
    t.regs rX = some (b32 d.x)
  | .ack =>
    LoopInvRegs L g d t ∧
    t.regs rX = some (b32 d.x) ∧
    t.regs rAckAddr = some (ackPtr L g) ∧
    t.regs rAckGuard = some (.pred true)
  | .drain i =>
    t.regs rWarp = some (b32 11) ∧
    t.regs rSharedDrain = some (b32 L.sharedBase) ∧
    t.regs (rDrainAddr i) = some (b32 (L.sharedBase + 40 + 8 * i.val)) ∧
    t.regs rDrainPar = some (b32 1)
  | .exitArrive | .exitWait =>
    t.regs rExitPred = some (.pred true)
  | .exit => True

/-! ## Projections, site code lookup, and guard soundness -/
theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = Ref.refPcs.loaderPc d.site := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = 0 := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

private theorem code_eq_some_instrAt {pc : Nat} {ins : Instr}
    (h : kernel.code[pc]? = some ins) :
    kernel.code[pc]? = some (instrAt pc) := by
  simp only [instrAt, h, Option.getD_some]

private theorem instrAt_of_code (pc : Nat) {ins : Instr}
    (h : kernel.code[pc]? = some ins) : instrAt pc = ins := by
  simp only [instrAt, h, Option.getD_some]

theorem code_wait : ∀ b : Fin 8,
    kernel.code[Ref.refPcs.loaderPc (.wait b)]? = some (waitInstr b)
  | 0 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_0
  | 1 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_1
  | 2 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_2
  | 3 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_3
  | 4 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_4
  | 5 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_5
  | 6 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_6
  | 7 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_7

theorem code_load : ∀ (b : Fin 8) (j : Fin 3),
    kernel.code[Ref.refPcs.loaderPc (.load b j)]? = some (loadInstr b j)
  | 0, 0 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_0
  | 0, 1 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_1
  | 0, 2 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_2
  | 1, 0 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_3
  | 1, 1 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_4
  | 1, 2 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_5
  | 2, 0 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_6
  | 2, 1 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_7
  | 2, 2 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_8
  | 3, 0 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_9
  | 3, 1 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_10
  | 3, 2 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_11
  | 4, 0 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_12
  | 4, 1 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_13
  | 4, 2 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_14
  | 5, 0 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_15
  | 5, 1 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_16
  | 5, 2 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_17
  | 6, 0 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_18
  | 6, 1 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_19
  | 6, 2 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_20
  | 7, 0 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_21
  | 7, 1 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_22
  | 7, 2 => code_eq_some_instrAt Cert.Shard1.code_bulkCopy_23

theorem code_arrive : ∀ b : Fin 8,
    kernel.code[Ref.refPcs.loaderPc (.arrive b)]? = some (arriveInstr b)
  | 0 => code_eq_some_instrAt Cert.Shard1.code_mbarArrive_0
  | 1 => code_eq_some_instrAt Cert.Shard1.code_mbarArrive_1
  | 2 => code_eq_some_instrAt Cert.Shard1.code_mbarArrive_2
  | 3 => code_eq_some_instrAt Cert.Shard1.code_mbarArrive_3
  | 4 => code_eq_some_instrAt Cert.Shard1.code_mbarArrive_4
  | 5 => code_eq_some_instrAt Cert.Shard1.code_mbarArrive_5
  | 6 => code_eq_some_instrAt Cert.Shard1.code_mbarArrive_6
  | 7 => code_eq_some_instrAt Cert.Shard1.code_mbarArrive_7

theorem code_drain : ∀ i : Fin 4,
    kernel.code[Ref.refPcs.loaderPc (.drain i)]? = some (drainInstr i)
  | 0 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_9
  | 1 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_10
  | 2 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_11
  | 3 => code_eq_some_instrAt Cert.Shard1.code_mbarWait_12

theorem code_site (s : Site) :
    kernel.code[Ref.refPcs.loaderPc s]? = some (siteInstr s) := by
  cases s with
  | wait b => exact code_wait b
  | load b j => exact code_load b j
  | arrive b => exact code_arrive b
  | clcWait => exact code_eq_some_instrAt Cert.Shard1.code_mbarWait_8
  | clcLoad => exact code_eq_some_instrAt Cert.Shard1.code_load_0
  | clcStatus => exact code_eq_some_instrAt Cert.Shard1.code_clc_0
  | clcFirst => exact code_eq_some_instrAt Cert.Shard1.code_clc_1
  | clcFence => exact code_eq_some_instrAt Cert.Shard1.code_fence_2
  | ack => exact code_eq_some_instrAt Cert.Shard1.code_mbarArrive_8
  | drain i => exact code_drain i
  | exitArrive => exact code_eq_some_instrAt Cert.Shard4.code_bar_20
  | exitWait => exact code_eq_some_instrAt Cert.Shard4.code_bar_21
  | exit => exact code_eq_some_instrAt Cert.Shard4.code_exit_0

theorem siteInstr_isLocal_false (s : Site) : (siteInstr s).op.isLocal = false := by
  cases s with
  | wait b => revert b; decide
  | load b j => revert b j; decide
  | arrive b => revert b; decide
  | drain i => revert i; decide
  | clcWait =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .clcWait) Cert.Shard1.code_mbarWait_8]; rfl
  | clcLoad =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .clcLoad) Cert.Shard1.code_load_0]; rfl
  | clcStatus =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .clcStatus) Cert.Shard1.code_clc_0]; rfl
  | clcFirst =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .clcFirst) Cert.Shard1.code_clc_1]; rfl
  | clcFence =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .clcFence) Cert.Shard1.code_fence_2]; rfl
  | ack =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .ack) Cert.Shard1.code_mbarArrive_8]; rfl
  | exitArrive =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .exitArrive) Cert.Shard4.code_bar_20]; rfl
  | exitWait =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .exitWait) Cert.Shard4.code_bar_21]; rfl
  | exit =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .exit) Cert.Shard4.code_exit_0]; rfl

theorem guardOk {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    guardHolds t (siteInstr d.site).guard = .ok true := by
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  obtain ⟨-, -, -, -, hregs⟩ := h
  cases s with
  | wait b =>
    have hg : (waitInstr b).guard = none := (by decide : ∀ b : Fin 8, (waitInstr b).guard = none) b
    simp only [siteInstr, hg, guardHolds, pure, Except.pure]
  | load b j =>
    have hg : (loadInstr b j).guard = none :=
      (by decide : ∀ b : Fin 8, ∀ j : Fin 3, (loadInstr b j).guard = none) b j
    simp only [siteInstr, hg, guardHolds, pure, Except.pure]
  | arrive b =>
    have hg : (arriveInstr b).guard = none :=
      (by decide : ∀ b : Fin 8, (arriveInstr b).guard = none) b
    simp only [siteInstr, hg, guardHolds, pure, Except.pure]
  | drain i =>
    have hg : (drainInstr i).guard = none :=
      (by decide : ∀ i : Fin 4, (drainInstr i).guard = none) i
    simp only [siteInstr, hg, guardHolds, pure, Except.pure]
  | clcFirst =>
    have hgd := hregs.2.2.2
    rw [rClcFirstGuard, siteInstr,
      instrAt_of_code (Ref.refPcs.loaderPc .clcFirst) Cert.Shard1.code_clc_1] at hgd
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .clcFirst) Cert.Shard1.code_clc_1]
    simp [guardRegOf, Cert.Shard1.instr_clc_1] at hgd
    simp [Cert.Shard1.instr_clc_1, guardHolds, readReg, hgd, bind, Except.bind, pure, Except.pure]
  | ack =>
    have hgd := hregs.2.2.2
    rw [rAckGuard, siteInstr,
      instrAt_of_code (Ref.refPcs.loaderPc .ack) Cert.Shard1.code_mbarArrive_8] at hgd
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .ack) Cert.Shard1.code_mbarArrive_8]
    simp [guardRegOf, Cert.Shard1.instr_mbarArrive_8] at hgd
    simp [Cert.Shard1.instr_mbarArrive_8, guardHolds, readReg, hgd, bind, Except.bind, pure,
      Except.pure]
  | clcWait =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .clcWait) Cert.Shard1.code_mbarWait_8]; rfl
  | clcLoad =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .clcLoad) Cert.Shard1.code_load_0]; rfl
  | clcStatus =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .clcStatus) Cert.Shard1.code_clc_0]; rfl
  | clcFence =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .clcFence) Cert.Shard1.code_fence_2]; rfl
  | exitArrive =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .exitArrive) Cert.Shard4.code_bar_20]; rfl
  | exitWait =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .exitWait) Cert.Shard4.code_bar_21]; rfl
  | exit =>
    rw [siteInstr, instrAt_of_code (Ref.refPcs.loaderPc .exit) Cert.Shard4.code_exit_0]; rfl

theorem site_ok {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    ∃ ins, kernel.code[Ref.refPcs.loaderPc d.site]? = some ins ∧
      ins.op.isLocal = false ∧ guardHolds t ins.guard = .ok true :=
  ⟨siteInstr d.site, code_site d.site, siteInstr_isLocal_false d.site, guardOk h⟩

/-- The response a state holds at its queries: any response at `clcStatus`, a cancelling one at
`clcFirst`. -/
@[expose] def QueryResp (d : D) : Prop :=
  (d.site = .clcStatus → ∃ r, d.resp = .clc r) ∧
  (d.site = .clcFirst → ∃ r, d.resp = .clc r ∧ r.firstCta.isSome)
end
end PTX.Kernels.Fp16Gemm8192.Proof.Loader
