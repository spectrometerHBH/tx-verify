-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Data.Decoded
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Lemmas.V5.Domain.Ops
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs

public section

/-! # Pure-PCC v5.3 consumer warp state predicate (`Ref/Consumer.lean`)

Semantic register predicates for the consumer warps (warps 0–7), using zero `Ref.Live`, zero
`factsFrom`, zero `CvtRuns`, and zero hardcoded register numbers. Every register index is extracted
semantically from `Decoded.kernel.code` anchored to `Ref.refPcs.consPc`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Consumer
open PTX PTX.V5.Core
open PTX.V5.Domain (cvtPairE cvtPairV)

noncomputable section

/-! ## Semantic chunk conversion check -/

/-- No `cvt.rn.f16x2.f32` conversion after the wait of load `j` faults on the eight pairs of f32
accumulator values in chunk `j`. -/
@[expose] def chunkOk (acc : Nat → Value) (j : Fin 16) : Bool :=
  (List.finRange 8).all fun p =>
    (cvtPairE (acc (16 * j.val + 2 * p.val + 1)) (acc (16 * j.val + 2 * p.val))).toBool

/-! ## Semantic register extractors anchored to `Ref.refPcs.consPc` -/

@[expose] def regAt (pc : Nat) (f : Instr → Nat) : Nat :=
  (Decoded.kernel.code[pc]?.map f).getD 0

@[expose] def opndReg : Opnd → Nat
  | .reg r => r
  | _ => 0

@[expose] def guardReg (ins : Instr) : Nat :=
  match ins.guard with | some (r, _) => r | none => 0

@[expose] def srcReg (i : Nat) (ins : Instr) : Nat :=
  match ins.op with
  | .int a => opndReg (a.srcs.getD i (.imm 0))
  | .move m => opndReg (m.srcs.getD i (.imm 0))
  | _ => 0

@[expose] def dstReg (i : Nat) (ins : Instr) : Nat :=
  match ins.op with
  | .int a => (a.dsts.getD i none).getD 0
  | .move m => (m.dsts.getD i none).getD 0
  | _ => 0

@[expose] def mbarAddrReg (ins : Instr) : Nat :=
  match ins.op with
  | .mbarWait _ base .. => base
  | .mbarArrive base .. => base
  | _ => 0

@[expose] def mbarValReg (ins : Instr) : Nat :=
  match ins.op with
  | .mbarWait _ _ _ par .. => opndReg par
  | _ => 0

@[expose] def memAddrReg (ins : Instr) : Nat :=
  match ins.op with
  | .mem a => match a.addr.base with | .reg r _ => r | _ => 0
  | _ => 0

@[expose] def memDstReg (i : Nat) (ins : Instr) : Nat :=
  match ins.op with
  | .mem a => (a.dsts.getD i none).getD 0
  | _ => 0

@[expose] def memSrcReg (i : Nat) (ins : Instr) : Nat :=
  match ins.op with
  | .mem a => opndReg (a.srcs.getD i (.imm 0))
  | _ => 0

@[expose] def tcAddrReg (ins : Instr) : Nat :=
  match ins.op with
  | .tcLd _ taddr .. => taddr
  | _ => 0

@[expose] def tcDstReg (i : Nat) (ins : Instr) : Nat :=
  match ins.op with
  | .tcLd dsts .. => dsts.getD i 0
  | _ => 0

@[expose] def tcDeallocColsReg (ins : Instr) : Nat :=
  match ins.op with
  | .tcDealloc _ _ nc => opndReg nc
  | _ => 0

@[expose] def barIdReg (ins : Instr) : Nat :=
  match ins.op with
  | .barSyncN b .. => opndReg b
  | _ => 0

@[expose] def clcSrcReg (ins : Instr) : Nat :=
  match ins.op with
  | .clcQuery _ _ r => opndReg r
  | _ => 0

@[expose] def clcDstReg (ins : Instr) : Nat :=
  match ins.op with
  | .clcQuery _ d _ => d
  | _ => 0

@[expose] def cvtaSrcReg (ins : Instr) : Nat :=
  match ins.op with
  | .addr (.cvta _ _ _ _ src) => opndReg src
  | _ => 0

@[expose] def mapaSrc0Reg (ins : Instr) : Nat :=
  match ins.op with
  | .addr (.mapa _ _ _ src _) => opndReg src
  | _ => 0

@[expose] def tmaMapReg (ins : Instr) : Nat :=
  match ins.op with
  | .cpTensorStore map .. => opndReg map
  | _ => 0

@[expose] def tmaCoordReg (i : Nat) (ins : Instr) : Nat :=
  match ins.op with
  | .cpTensorStore _ coords .. => opndReg (coords.getD i (.imm 0))
  | _ => 0

@[expose] def tmaSrcReg (ins : Instr) : Nat :=
  match ins.op with
  | .cpTensorStore _ _ src .. => src
  | _ => 0

@[expose] def tmaPolicyReg (ins : Instr) : Nat :=
  match ins.op with
  | .cpTensorStore _ _ _ _ (some cp) .. => opndReg cp
  | _ => 0

/-! ## Semantic register aliases for the consumer role -/

@[expose] def rTid : Nat := regAt (Ref.refPcs.consPc .setMaxReg + 12) (srcReg 0)
@[expose] def rWarp : Nat := regAt (Ref.refPcs.consPc .setMaxReg + 9) (srcReg 0)
@[expose] def rParam2 : Nat := regAt (Ref.refPcs.consPc (.tma 0) - 2) cvtaSrcReg

@[expose] def rLead : Nat := regAt (Ref.refPcs.consPc .clcWait - 4) (srcReg 0)
@[expose] def rLeadPred0 : Nat := regAt (Ref.refPcs.consPc .clcBar + 1) guardReg
@[expose] def rSharedBase : Nat := regAt (Ref.refPcs.consPc .clcLoad - 1) (srcReg 0)
@[expose] def rClcWaitAddr : Nat := regAt (Ref.refPcs.consPc .clcWait) mbarAddrReg
@[expose] def rCp : Nat := regAt (Ref.refPcs.consPc .clcWait) mbarValReg
@[expose] def rClcLoadAddr : Nat := regAt (Ref.refPcs.consPc .clcLoad) memAddrReg
@[expose] def rClcResp : Nat := regAt (Ref.refPcs.consPc .clcStatus) clcSrcReg
@[expose] def rClcFirstGuard : Nat := regAt (Ref.refPcs.consPc .clcFirst) guardReg
@[expose] def rX : Nat := regAt (Ref.refPcs.consPc .clcFirst) clcDstReg
@[expose] def rClcBarId : Nat := regAt (Ref.refPcs.consPc .clcBar) barIdReg
@[expose] def rAckAddr : Nat := regAt (Ref.refPcs.consPc .ack) mbarAddrReg
@[expose] def rAckGuard : Nat := regAt (Ref.refPcs.consPc .ack) guardReg
@[expose] def rM : Nat := regAt (Ref.refPcs.consPc .ack + 3) (srcReg 0)
@[expose] def rN : Nat := regAt (Ref.refPcs.consPc .ack + 2) (srcReg 0)
@[expose] def rM' : Nat := regAt (Ref.refPcs.consPc .ack + 3) (dstReg 0)
@[expose] def rN' : Nat := regAt (Ref.refPcs.consPc .ack + 2) (dstReg 0)
@[expose] def rAccWaitAddr : Nat := regAt (Ref.refPcs.consPc .accWait) mbarAddrReg
@[expose] def rAp : Nat := regAt (Ref.refPcs.consPc .accWait) mbarValReg
@[expose] def rTcAddr (j : Fin 16) : Nat := regAt (Ref.refPcs.consPc (.load j)) tcAddrReg
@[expose] def rTcDst (j : Fin 16) (p : Fin 16) : Nat :=
  regAt (Ref.refPcs.consPc (.load j)) (tcDstReg p.val)
@[expose] def rAccArrBase : Nat := regAt (Ref.refPcs.consPc .accArrive - 3) mapaSrc0Reg
@[expose] def rAccArrAddr : Nat := regAt (Ref.refPcs.consPc .accArrive) mbarAddrReg
@[expose] def rAccArrGuard : Nat := regAt (Ref.refPcs.consPc .accArrive) guardReg
@[expose] def rOutBarId : Nat := regAt (Ref.refPcs.consPc (.barA 0)) barIdReg
@[expose] def rRowOff : Nat := regAt (Ref.refPcs.consPc (.tma 0) - 4) (srcReg 1)
@[expose] def rStoreAddr (b : Fin 2) (i : Fin 4) : Nat :=
  regAt (Ref.refPcs.consPc (.store ⟨b.val, by omega⟩ i 0)) memAddrReg
@[expose] def rStoreSrc (k : Fin 8) (i el : Fin 4) : Nat :=
  regAt (Ref.refPcs.consPc (.store k i 0)) (memSrcReg el.val)
@[expose] def rPackReg (j : Fin 16) (p : Fin 8) : Nat :=
  rStoreSrc ⟨j.val / 2, by omega⟩ ⟨2 * (j.val % 2) + p.val / 4, by omega⟩ ⟨p.val % 4, by omega⟩
@[expose] def rStageBase (b : Fin 2) : Nat :=
  regAt (Ref.refPcs.consPc (.tma ⟨b.val, by omega⟩)) tmaSrcReg
@[expose] def rTmaMap (k : Fin 8) : Nat := regAt (Ref.refPcs.consPc (.tma k)) tmaMapReg
@[expose] def rTmaC1 (k : Fin 8) : Nat := regAt (Ref.refPcs.consPc (.tma k)) (tmaCoordReg 0)
@[expose] def rTmaC2 (k : Fin 8) : Nat := regAt (Ref.refPcs.consPc (.tma k)) (tmaCoordReg 1)
@[expose] def rTmaPolicy (k : Fin 8) : Nat := regAt (Ref.refPcs.consPc (.tma k)) tmaPolicyReg
@[expose] def rEpiLeadPred (k : Fin 8) : Nat := regAt (Ref.refPcs.consPc (.barB k) + 1) guardReg
@[expose] def rLoopPred : Nat := regAt (Ref.refPcs.consPc (.commit 7) + 5) guardReg
@[expose] def rWarpNz : Nat := regAt (Ref.refPcs.consPc .exitWait + 1) guardReg
@[expose] def rBaseAddr : Nat := regAt (Ref.refPcs.consPc .ldBase) memAddrReg
@[expose] def rBaseVal : Nat := regAt (Ref.refPcs.consPc .ldBase) (memDstReg 0)
@[expose] def rDeallocCols : Nat := regAt (Ref.refPcs.consPc .dealloc) tcDeallocColsReg

/-! ## Modular register-state invariants -/

/-- The three Prologue-initialized registers required at `.setMaxReg` and preserved throughout the
entire consumer role. -/
@[expose] def BaseRegs (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs rTid = some (b32 (tidOf L g)) ∧
  t.regs rWarp = some (b32 (tidOf L g / 32)) ∧
  t.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0)

/-- Thread-invariant address and barrier registers established once after `.setMaxReg` and preserved
across every iteration of the consumer task loop. -/
@[expose] def SetupRegs (L : Launch) (g : Nat) (t : TState) : Prop :=
  let tid := tidOf L g
  let w := tid / 32
  let sb := L.sharedBase
  t.regs rLead = some (b32 ((w % 4) ||| (tid % 32))) ∧
  t.regs rClcBarId = some (b32 (w / 4 + 1)) ∧
  t.regs rOutBarId = some (b32 (w / 4 + 10)) ∧
  t.regs rAccWaitAddr = some (b32 (sb + 8 * (w / 4) + 72)) ∧
  t.regs rAccArrBase = some (b32 (sb + 8 * (w / 4) + 88)) ∧
  t.regs rRowOff = some (b32 (128 * (w / 4))) ∧
  t.regs (rStageBase 0) = some (b32 (sb + 197632 + 16384 * (w / 4))) ∧
  t.regs (rStageBase 1) = some (b32 (sb + 205824 + 16384 * (w / 4))) ∧
  (∀ j : Fin 16, t.regs (rTcAddr j) = some (b32 (256 * (w / 4) + 16 * j.val))) ∧
  (∀ (b : Fin 2) (i : Fin 4),
    t.regs (rStoreAddr b i) = some (b32 (sb + 197632 + 8192 * b.val + 2 * stage tid i)))

/-- Task-loop state registers `(m, n, cp, ap)` and (after `clcBar`/`ack`) `(m', n', x)`. -/
@[expose] def LoopRegs (d : D) (t : TState) : Prop :=
  t.regs rM = some (b32 d.m) ∧
  t.regs rN = some (b32 d.n) ∧
  t.regs rCp = some (b32 d.cp) ∧
  t.regs rAp = some (b32 d.ap) ∧
  (d.afterBar = true →
    t.regs rM' = some (b32 d.m') ∧
    t.regs rN' = some (b32 d.n') ∧
    t.regs rX = some (b32 d.x))

/-- Packed f16x2 accumulator registers for all chunks `< n`. -/
@[expose] def PackedPrefix (acc : Nat → Value) (n : Nat) (t : TState) : Prop :=
  ∀ (j : Fin 16), j.val < n → ∀ (p : Fin 8),
    t.regs (rPackReg j p) =
      some (cvtPairV (acc (16 * j.val + 2 * p.val + 1)) (acc (16 * j.val + 2 * p.val)))

/-- Raw f32 accumulator registers loaded by chunk `j`. -/
@[expose] def LoadedChunk (acc : Nat → Value) (j : Fin 16) (t : TState) : Prop :=
  ∀ (p : Fin 16), t.regs (rTcDst j p) = some (acc (16 * j.val + p.val))

/-- TMA store descriptor/coordinate/policy registers for epilogue slice `k`. -/
@[expose] def TmaSliceRegs (L : Launch) (g : Nat) (d : D) (k : Fin 8) (t : TState) : Prop :=
  let w := tidOf L g / 32
  let rank := (g / L.block) % 2
  t.regs (rTmaMap k) = some (.ptr 64 true (.param "gemm_kernel_param_2") 0) ∧
  t.regs (rTmaC1 k) = some (b32 (256 * d.n + 32 * k.val)) ∧
  t.regs (rTmaC2 k) = some (b32 (512 * d.m + 128 * (w / 4) + 256 * rank)) ∧
  t.regs (rTmaPolicy k) = some (b64 1364590687093260288)

/-- Site-specific registers required at each `Consumer.Site`. -/
@[expose] def SiteRegs (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  let tid := tidOf L g
  let w := tid / 32
  let lead := (w % 4) ||| (tid % 32)
  let sb := L.sharedBase
  match d.site with
  | .setMaxReg => True
  | .clcWait =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs rClcWaitAddr = some (b32 (sb + 104)) ∧
    t.regs rSharedBase = some (b32 sb) ∧
    t.regs rLeadPred0 = some (.pred (decide (lead ≠ 0)))
  | .clcLoad =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs rClcLoadAddr = some (b32 (sb + 144)) ∧
    t.regs rLeadPred0 = some (.pred (decide (lead ≠ 0)))
  | .clcStatus =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs rClcResp = some d.resp ∧
    t.regs rLeadPred0 = some (.pred (decide (lead ≠ 0)))
  | .clcFirst =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs rClcResp = some d.resp ∧
    t.regs rClcFirstGuard = some (.pred true) ∧
    t.regs rLeadPred0 = some (.pred (decide (lead ≠ 0)))
  | .clcFence | .clcBar =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs rX = some (b32 d.x) ∧
    t.regs rLeadPred0 = some (.pred (decide (lead ≠ 0)))
  | .ack =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs rX = some (b32 d.x) ∧
    t.regs rAckAddr = some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
      (BitVec.ofNat 64 (sb + 128))) ∧
    t.regs rAckGuard = some (.pred true)
  | .accWait =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs (rEpiLeadPred 0) = some (.pred (decide (lead ≠ 0)))
  | .load j =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs (rEpiLeadPred 0) = some (.pred (decide (lead ≠ 0))) ∧
    PackedPrefix d.acc j.val t
  | .loadWait j =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs (rEpiLeadPred 0) = some (.pred (decide (lead ≠ 0))) ∧
    PackedPrefix d.acc j.val t ∧
    LoadedChunk d.acc j t
  | .accArrive =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs (rEpiLeadPred 0) = some (.pred (decide (lead ≠ 0))) ∧
    PackedPrefix d.acc 16 t ∧
    t.regs rAccArrAddr = some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
      (BitVec.ofNat 64 (sb + 8 * (w / 4) + 88))) ∧
    t.regs rAccArrGuard = some (.pred true)
  | .drain k | .barA k | .store k _ _ | .barB k =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    t.regs (rEpiLeadPred k) = some (.pred (decide (lead ≠ 0))) ∧
    PackedPrefix d.acc 16 t
  | .fence _ =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    PackedPrefix d.acc 16 t
  | .tma k =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    PackedPrefix d.acc 16 t ∧
    TmaSliceRegs L g d k t
  | .commit k =>
    SetupRegs L g t ∧ LoopRegs d t ∧
    PackedPrefix d.acc 16 t ∧
    (if h : k.val + 1 < 8 then
      t.regs (rEpiLeadPred ⟨k.val + 1, h⟩) = some (.pred (decide (lead ≠ 0)))
     else
      t.regs rLoopPred = some (.pred (decide (d.x ≠ Loader.none32))))
  | .finalDrain => True
  | .exitArrive | .exitWait =>
    t.regs rWarpNz = some (.pred (decide (w ≠ 0)))
  | .relinquish => True
  | .ldBase =>
    t.regs rBaseAddr = some (b32 sb)
  | .dealloc =>
    t.regs rBaseVal = some d.base ∧
    t.regs rDeallocCols = some (b32 512)
  | .exit => True

/-- Pure-PCC concrete state predicate for consumer abstract state `d`. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = Ref.refPcs.consPc d.site ∧
  t.sub = d.site.sub ∧
  t.acc = [] ∧
  t.fault = none ∧
  BaseRegs L g t ∧
  SiteRegs L g d t

/-! ## Projections and guard satisfaction -/

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = Ref.refPcs.consPc d.site := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = d.site.sub := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

private def shardUnguarded (pc : Nat) : Bool :=
  match Cert.Shard4.shardCode[pc - Cert.Shard4.basePc]? with
  | some ins => !ins.op.isLocal && ins.guard.isNone && decide (Cert.Shard4.basePc ≤ pc)
  | none => false

private theorem site_of_shardUnguarded {pc : Nat} (h : shardUnguarded pc = true) :
    ∃ ins, Decoded.kernel.code[pc]? = some ins ∧ ins.op.isLocal = false ∧ ins.guard = none := by
  unfold shardUnguarded at h
  cases hget : Cert.Shard4.shardCode[pc - Cert.Shard4.basePc]? with
  | none => simp [hget] at h
  | some ins =>
    simp only [hget, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
      decide_eq_true_eq] at h
    have hlt : pc - Cert.Shard4.basePc < Cert.Shard4.shardCode.length :=
      (List.getElem?_eq_some_iff.mp hget).1
    have hcode : Decoded.kernel.code[pc]? = some ins := by
      have h1 := PTX.V5.Cert.codeSlice_getElem? Cert.Shard4.shardCode_ok hlt
      rwa [show Cert.Shard4.basePc + (pc - Cert.Shard4.basePc) = pc by omega,
        ← List.getElem?_eq_getElem hlt, hget] at h1
    exact ⟨ins, hcode, h.1.1, h.1.2⟩

private theorem load_unguarded :
    ∀ j : Fin 16, shardUnguarded (Ref.refPcs.consPc (.load j)) = true := by
  decide +kernel

private theorem loadWait_unguarded :
    ∀ j : Fin 16, shardUnguarded (Ref.refPcs.consPc (.loadWait j)) = true := by
  decide +kernel

private theorem drain_unguarded :
    ∀ k : Fin 8, shardUnguarded (Ref.refPcs.consPc (.drain k)) = true := by
  decide +kernel

private theorem barA_unguarded :
    ∀ k : Fin 8, shardUnguarded (Ref.refPcs.consPc (.barA k)) = true := by
  decide +kernel

private theorem store_unguarded :
    ∀ (k : Fin 8) (i : Fin 4), shardUnguarded (Ref.refPcs.consPc (.store k i 0)) = true := by
  decide +kernel

private theorem barB_unguarded :
    ∀ k : Fin 8, shardUnguarded (Ref.refPcs.consPc (.barB k)) = true := by
  decide +kernel

private theorem fence_unguarded :
    ∀ k : Fin 8, shardUnguarded (Ref.refPcs.consPc (.fence k)) = true := by
  decide +kernel

private theorem tma_unguarded :
    ∀ k : Fin 8, shardUnguarded (Ref.refPcs.consPc (.tma k)) = true := by
  decide +kernel

private theorem commit_unguarded :
    ∀ k : Fin 8, shardUnguarded (Ref.refPcs.consPc (.commit k)) = true := by
  decide +kernel

/-- Every consumer site instruction is non-local and its guard holds under `AtD`. -/
theorem site_guardOk (L : Launch) (g : Nat) (d : D) :
    ∃ ins, Decoded.kernel.code[Ref.refPcs.consPc d.site]? = some ins ∧
      ins.op.isLocal = false ∧
      ∀ t, AtD L g d t → guardHolds t ins.guard = .ok true := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases s with
  | setMaxReg => exact ⟨_, Cert.Shard4.code_setMaxReg_1, rfl, fun _ _ => rfl⟩
  | clcWait => exact ⟨_, Cert.Shard4.code_mbarWait_21, rfl, fun _ _ => rfl⟩
  | clcLoad => exact ⟨_, Cert.Shard4.code_load_3, rfl, fun _ _ => rfl⟩
  | clcStatus => exact ⟨_, Cert.Shard4.code_clc_7, rfl, fun _ _ => rfl⟩
  | clcFirst =>
    refine ⟨_, Cert.Shard4.code_clc_8, rfl, fun t ht => ?_⟩
    have hg : t.regs rClcFirstGuard = some (.pred true) := ht.2.2.2.2.2.2.2.2.1
    have hr : rClcFirstGuard = Cert.Regs.reg_clc_8_guard := by
      simp [rClcFirstGuard, regAt, Ref.refPcs, Cert.Shard4.code_clc_8, Cert.Shard4.instr_clc_8,
        guardReg]
    rw [hr] at hg
    simp [Cert.Shard4.instr_clc_8, guardHolds, readReg, hg, bind, Except.bind, pure, Except.pure]
  | clcFence => exact ⟨_, Cert.Shard4.code_fence_5, rfl, fun _ _ => rfl⟩
  | clcBar => exact ⟨_, Cert.Shard4.code_bar_3, rfl, fun _ _ => rfl⟩
  | ack =>
    refine ⟨_, Cert.Shard4.code_mbarArrive_12, rfl, fun t ht => ?_⟩
    have hg : t.regs rAckGuard = some (.pred true) := ht.2.2.2.2.2.2.2.2.2
    have hr : rAckGuard = Cert.Regs.reg_mbarArrive_12_guard := by
      simp [rAckGuard, regAt, Ref.refPcs, Cert.Shard4.code_mbarArrive_12,
        Cert.Shard4.instr_mbarArrive_12, guardReg]
    rw [hr] at hg
    simp [Cert.Shard4.instr_mbarArrive_12, guardHolds, readReg, hg, bind, Except.bind, pure,
      Except.pure]
  | accWait => exact ⟨_, Cert.Shard4.code_mbarWait_22, rfl, fun _ _ => rfl⟩
  | load j =>
    obtain ⟨ins, hc, hl, hg⟩ := site_of_shardUnguarded (load_unguarded j)
    exact ⟨ins, hc, hl, fun _ _ => by rw [hg]; rfl⟩
  | loadWait j =>
    obtain ⟨ins, hc, hl, hg⟩ := site_of_shardUnguarded (loadWait_unguarded j)
    exact ⟨ins, hc, hl, fun _ _ => by rw [hg]; rfl⟩
  | accArrive =>
    refine ⟨_, Cert.Shard4.code_mbarArrive_13, rfl, fun t ht => ?_⟩
    have hg : t.regs rAccArrGuard = some (.pred true) := ht.2.2.2.2.2.2.2.2.2.2
    have hr : rAccArrGuard = Cert.Regs.reg_mbarArrive_13_guard := by
      simp [rAccArrGuard, regAt, Ref.refPcs, Cert.Shard4.code_mbarArrive_13,
        Cert.Shard4.instr_mbarArrive_13, guardReg]
    rw [hr] at hg
    simp [Cert.Shard4.instr_mbarArrive_13, guardHolds, readReg, hg, bind, Except.bind, pure,
      Except.pure]
  | drain k =>
    obtain ⟨ins, hc, hl, hg⟩ := site_of_shardUnguarded (drain_unguarded k)
    exact ⟨ins, hc, hl, fun _ _ => by rw [hg]; rfl⟩
  | barA k =>
    obtain ⟨ins, hc, hl, hg⟩ := site_of_shardUnguarded (barA_unguarded k)
    exact ⟨ins, hc, hl, fun _ _ => by rw [hg]; rfl⟩
  | store k i _ =>
    obtain ⟨ins, hc, hl, hg⟩ := site_of_shardUnguarded (store_unguarded k i)
    exact ⟨ins, hc, hl, fun _ _ => by rw [hg]; rfl⟩
  | barB k =>
    obtain ⟨ins, hc, hl, hg⟩ := site_of_shardUnguarded (barB_unguarded k)
    exact ⟨ins, hc, hl, fun _ _ => by rw [hg]; rfl⟩
  | fence k =>
    obtain ⟨ins, hc, hl, hg⟩ := site_of_shardUnguarded (fence_unguarded k)
    exact ⟨ins, hc, hl, fun _ _ => by rw [hg]; rfl⟩
  | tma k =>
    obtain ⟨ins, hc, hl, hg⟩ := site_of_shardUnguarded (tma_unguarded k)
    exact ⟨ins, hc, hl, fun _ _ => by rw [hg]; rfl⟩
  | commit k =>
    obtain ⟨ins, hc, hl, hg⟩ := site_of_shardUnguarded (commit_unguarded k)
    exact ⟨ins, hc, hl, fun _ _ => by rw [hg]; rfl⟩
  | finalDrain => exact ⟨_, Cert.Shard4.code_bulkCopy_48, rfl, fun _ _ => rfl⟩
  | exitArrive => exact ⟨_, Cert.Shard4.code_bar_20, rfl, fun _ _ => rfl⟩
  | exitWait => exact ⟨_, Cert.Shard4.code_bar_21, rfl, fun _ _ => rfl⟩
  | relinquish => exact ⟨_, Cert.Shard4.code_tc_38, rfl, fun _ _ => rfl⟩
  | ldBase => exact ⟨_, Cert.Shard4.code_load_4, rfl, fun _ _ => rfl⟩
  | dealloc => exact ⟨_, Cert.Shard4.code_tc_39, rfl, fun _ _ => rfl⟩
  | exit => exact ⟨_, Cert.Shard4.code_exit_0, rfl, fun _ _ => rfl⟩

end
end PTX.Kernels.Fp16Gemm8192.Proof.Consumer
