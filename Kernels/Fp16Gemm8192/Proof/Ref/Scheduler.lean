-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs

public section

/-! # Pure-PCC v5.3 state predicate for the CLC scheduler (`Ref/Scheduler.lean`)
The elected lane of warp 10 runs the task loop of its CTA. On the cluster's leader CTA it
waits until every consumer of the previous response has released it (the acknowledgement
barrier) and issues the next cancellation request, multicast to both CTAs. Each CTA's
scheduler then arrives on its own CLC barrier expecting the 16-byte response, waits for it,
reads it, queries it and releases it; with no claimed CTA it leaves.

Every register assertion in `AtD` uses semantic register anchors derived from `Cert.Shard*`
(matching `Cert.Regs.reg_*` by `rfl`), with zero register-fact tables or `Ref.Live`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Scheduler
open PTX PTX.V5.Core
noncomputable section
/-! ## Semantic register anchors (matching `Cert.Regs.reg_*` by `rfl`) -/
private def moveDst (ins? : Option Instr) : Nat :=
  match ins? with
  | some ins =>
    match ins.op with
    | .move m => match m.dsts with | [some r] => r | _ => 0
    | _ => 0
  | none => 0

abbrev rWarp : Nat := 48
abbrev rElectMask : Nat := 630
abbrev rElectDst : Nat := 994
abbrev rElectFlag : Nat := 629
abbrev rAckBase : Nat := 636
abbrev rAckAddr : Nat := 632
abbrev rAckWaitDst : Nat := 995
abbrev rAp : Nat := 881
abbrev rCancelDst : Nat := 634
abbrev rCancelMbar : Nat := 635
abbrev rClcBase : Nat := 647
abbrev rClcBar : Nat := 637
abbrev rClcTx : Nat := 638
abbrev rCp : Nat := 880
abbrev rClcWaitDst : Nat := 996
abbrev rClcLoadAddr : Nat := 640
abbrev rClcLoadDst : Nat := 970
abbrev rClcResp : Nat := 971
abbrev rClcStatusDst : Nat := 997
abbrev rClcFirstGuard : Nat := 998
abbrev rClcX : Nat := 641
abbrev rAckPtr : Nat := 645
abbrev rAckGuard : Nat := 999
abbrev rExitSkip : Nat := 42

private theorem anchors_match_cert :
    rWarp = Cert.Regs.reg_shfl_0_dst ∧
    rElectMask = Cert.Regs.reg_elect_2_val ∧
    rElectDst = Cert.Regs.reg_elect_2_dst ∧
    rElectFlag = moveDst Cert.Shard2.shardCode[Cert.Shard2.pc_elect_2 - 1 - Cert.Shard2.basePc]? ∧
    rAckBase =
      moveDst Cert.Shard2.shardCode[Cert.Shard2.pc_mbarWait_13 - 3 - Cert.Shard2.basePc]? ∧
    rAckAddr = Cert.Regs.reg_mbarWait_13_addr ∧
    rAckWaitDst = Cert.Regs.reg_mbarWait_13_dst ∧
    rAp = Cert.Regs.reg_mbarWait_13_val ∧
    rCancelDst = Cert.Regs.reg_clc_2_addr0 ∧
    rCancelMbar = Cert.Regs.reg_clc_2_addr1 ∧
    rClcBase =
      moveDst Cert.Shard2.shardCode[Cert.Shard2.pc_mbarArrive_9 - 3 - Cert.Shard2.basePc]? ∧
    rClcBar = Cert.Regs.reg_mbarArrive_9_addr ∧
    rClcTx = Cert.Regs.reg_mbarArrive_9_val ∧
    rCp = Cert.Regs.reg_mbarWait_14_val ∧
    rClcWaitDst = Cert.Regs.reg_mbarWait_14_dst ∧
    rClcLoadAddr = Cert.Regs.reg_load_1_addr ∧
    rClcLoadDst = Cert.Regs.reg_load_1_dst ∧
    rClcResp = Cert.Regs.reg_clc_3_val ∧
    rClcStatusDst = Cert.Regs.reg_clc_3_dst ∧
    rClcFirstGuard = Cert.Regs.reg_clc_4_guard ∧
    rClcX = Cert.Regs.reg_clc_4_dst ∧
    rAckPtr = Cert.Regs.reg_mbarArrive_10_addr ∧
    rAckGuard = Cert.Regs.reg_mbarArrive_10_guard ∧
    rExitSkip = (match Cert.Shard4.shardCode[Cert.Shard4.pc_bar_21 + 1 - Cert.Shard4.basePc]? with
      | some ins => match ins.guard with | some (r, _) => r | none => 0
      | none => 0) ∧
    rWarp = (match Cert.Shard0.instr_shfl_0.op with
      | .warp w => match w.dsts with | some r :: _ => r | _ => 0
      | _ => 0) := by
  decide +kernel

/-! ## Shared-memory addresses and barrier locations -/
/-- The leader CTA's acknowledgement barrier, as `mapa` returns it. -/
abbrev ackPtr (L : Launch) (g : Nat) : Value :=
  .ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
    (BitVec.ofNat 64 (L.sharedBase + 128))

/-- The CLC response barrier of the thread's own CTA. -/
abbrev respBar (L : Launch) (g : Nat) : Loc := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩

/-- The acknowledgement barrier of the thread's own CTA. -/
abbrev ackBar (L : Launch) (g : Nat) : Loc := Bar.loc L (g / L.block) ⟨.clc, 0, false⟩

/-- The acknowledgement barrier of the cluster's leader CTA. -/
abbrev leadAck (L : Launch) (g : Nat) : Loc :=
  Bar.loc L (2 * (g / L.block / 2)) ⟨.clc, 0, false⟩

/-- The 16-byte CLC response buffer of the thread's own CTA. -/
abbrev respLoc (L : Launch) (g : Nat) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + 144⟩

/-! ## Pure-PCC state predicate `AtD` -/
/-- Register predicate for each Scheduler site (no `List (Nat × Value)` or `Ref.Live`). -/
@[expose] def RegsAt (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  match d.site with
  | .elect =>
    t.regs rWarp = some (b32 10) ∧
    t.regs rElectMask = some (b32 4294967295) ∧
    t.regs rElectFlag = some (b32 0)
  | .ackWait =>
    t.regs rWarp = some (b32 10) ∧
    t.regs rAckBase = some (b32 L.sharedBase) ∧
    t.regs rAckAddr = some (b32 (L.sharedBase + 128)) ∧
    t.regs rAp = some (b32 d.ap) ∧
    t.regs rCp = some (b32 d.cp)
  | .tryCancel =>
    t.regs rWarp = some (b32 10) ∧
    t.regs rCancelDst = some (b32 (L.sharedBase + 144)) ∧
    t.regs rCancelMbar = some (b32 (L.sharedBase + 104)) ∧
    t.regs rAp = some (b32 d.ap) ∧
    t.regs rCp = some (b32 d.cp)
  | .arriveTx =>
    t.regs rWarp = some (b32 10) ∧
    t.regs rClcBase = some (b32 L.sharedBase) ∧
    t.regs rClcBar = some (b32 (L.sharedBase + 104)) ∧
    t.regs rClcTx = some (b32 16) ∧
    t.regs rAp = some (b32 d.ap) ∧
    t.regs rCp = some (b32 d.cp)
  | .clcWait =>
    t.regs rWarp = some (b32 10) ∧
    t.regs rClcBase = some (b32 L.sharedBase) ∧
    t.regs rClcBar = some (b32 (L.sharedBase + 104)) ∧
    t.regs rAp = some (b32 d.ap) ∧
    t.regs rCp = some (b32 d.cp)
  | .clcLoad =>
    t.regs rWarp = some (b32 10) ∧
    t.regs rClcBase = some (b32 L.sharedBase) ∧
    t.regs rClcLoadAddr = some (b32 (L.sharedBase + 144)) ∧
    t.regs rAp = some (b32 d.ap) ∧
    t.regs rCp = some (b32 d.cp)
  | .clcStatus =>
    t.regs rWarp = some (b32 10) ∧
    t.regs rClcBase = some (b32 L.sharedBase) ∧
    t.regs rClcResp = some d.resp ∧
    t.regs rAp = some (b32 d.ap) ∧
    t.regs rCp = some (b32 d.cp)
  | .clcFirst =>
    t.regs rWarp = some (b32 10) ∧
    t.regs rClcBase = some (b32 L.sharedBase) ∧
    t.regs rClcResp = some d.resp ∧
    t.regs rClcFirstGuard = some (.pred true) ∧
    t.regs rAp = some (b32 d.ap) ∧
    t.regs rCp = some (b32 d.cp)
  | .clcFence =>
    t.regs rWarp = some (b32 10) ∧
    t.regs rClcBase = some (b32 L.sharedBase) ∧
    t.regs rClcX = some (b32 d.x) ∧
    t.regs rAp = some (b32 d.ap) ∧
    t.regs rCp = some (b32 d.cp)
  | .ack =>
    t.regs rWarp = some (b32 10) ∧
    t.regs rAckPtr = some (ackPtr L g) ∧
    t.regs rAckGuard = some (.pred true) ∧
    t.regs rClcX = some (b32 d.x) ∧
    t.regs rAp = some (b32 d.ap) ∧
    t.regs rCp = some (b32 d.cp)
  | .exitArrive =>
    t.regs rExitSkip = some (.pred true)
  | .exitWait =>
    t.regs rExitSkip = some (.pred true)
  | .exit => True

/-- Concrete thread state `t` refines Scheduler abstract state `d`. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = Ref.refPcs.schedPc d.site ∧
  t.sub = 0 ∧
  t.acc = [] ∧
  t.fault = none ∧
  RegsAt L g d t

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = Ref.refPcs.schedPc d.site := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = 0 := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

/-- Every Scheduler site has a non-local event instruction whose guard holds under `AtD`. -/
theorem site_ok {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    ∃ ins, kernel.code[Ref.refPcs.schedPc d.site]? = some ins ∧
      ins.op.isLocal = false ∧ guardHolds t ins.guard = .ok true := by
  obtain ⟨s, ap, cp, resp, x⟩ := d
  have hregs := h.2.2.2.2
  cases s with
  | elect => exact ⟨_, Cert.Shard2.code_elect_2, rfl, rfl⟩
  | ackWait => exact ⟨_, Cert.Shard2.code_mbarWait_13, rfl, rfl⟩
  | tryCancel => exact ⟨_, Cert.Shard2.code_clc_2, rfl, rfl⟩
  | arriveTx => exact ⟨_, Cert.Shard2.code_mbarArrive_9, rfl, rfl⟩
  | clcWait => exact ⟨_, Cert.Shard2.code_mbarWait_14, rfl, rfl⟩
  | clcLoad => exact ⟨_, Cert.Shard2.code_load_1, rfl, rfl⟩
  | clcStatus => exact ⟨_, Cert.Shard2.code_clc_3, rfl, rfl⟩
  | clcFirst =>
    refine ⟨_, Cert.Shard2.code_clc_4, rfl, ?_⟩
    have hg : t.regs Cert.Regs.reg_clc_4_guard = some (.pred true) := hregs.2.2.2.1
    simp [Cert.Shard2.instr_clc_4, guardHolds, readReg, hg, bind, Except.bind, pure, Except.pure]
  | clcFence => exact ⟨_, Cert.Shard2.code_fence_3, rfl, rfl⟩
  | ack =>
    refine ⟨_, Cert.Shard2.code_mbarArrive_10, rfl, ?_⟩
    have hg : t.regs Cert.Regs.reg_mbarArrive_10_guard = some (.pred true) := hregs.2.2.1
    simp [Cert.Shard2.instr_mbarArrive_10, guardHolds, readReg, hg, bind, Except.bind, pure,
      Except.pure]
  | exitArrive => exact ⟨_, Cert.Shard4.code_bar_20, rfl, rfl⟩
  | exitWait => exact ⟨_, Cert.Shard4.code_bar_21, rfl, rfl⟩
  | exit => exact ⟨_, Cert.Shard4.code_exit_0, rfl, rfl⟩

/-- The guard at any Scheduler site evaluates to `true` under `AtD`. -/
theorem guardOk {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    (h : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins) :
    guardHolds t ins.guard = .ok true := by
  obtain ⟨ins', hc', -, hg⟩ := site_ok h
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  exact hg

/-- The response held at a query site is valid for the operation there. -/
@[expose] def QueryResp (d : D) : Prop :=
  (d.site = .clcStatus → ∃ r, d.resp = .clc r) ∧
    (d.site = .clcFirst → ∃ r, d.resp = .clc r ∧ r.firstCta.isSome)

/-- Includes the restriction of cancellation requests to the cluster leader. -/
@[expose] def StepInv (L : Launch) (g : Nat) (d : D) : Prop :=
  Inv d ∧ (d.site = .ackWait ∨ d.site = .tryCancel → Loader.leader L g = true)
end
end PTX.Kernels.Fp16Gemm8192.Proof.Scheduler
