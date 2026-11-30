-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0

public section

/-! # Pure-PCC v5.3 prologue state predicate (`Ref/Prologue.lean`)

Defines `AtD L g d t` directly as semantic register equalities anchored to `Decoded.kernel`
and `Ref.refPcs` (zero `Ref.Live`, zero `factsFrom`, zero `List (Nat × Value)`, zero
`Lemmas.Flow.Footprint`, zero raw register tuples), plus `atD_pc`, `atD_sub`, `atD_acc`,
`atD_fault`, and `guardOk` for every `Prologue.Site`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Prologue
open PTX PTX.Proof

noncomputable section

/-! ### Semantic register anchors extracted from `Decoded.kernel` at `Ref.refPcs` -/

/-- First destination register of the instruction at `pc`. -/
@[expose] def dstRegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .move m => match m.dsts with | some r :: _ => r | _ => 0
    | .int i => match i.dsts with | some r :: _ => r | _ => 0
    | .warp w => match w.dsts with | some r :: _ => r | _ => 0
    | .addr (.mapa _ _ d _ _) => d
    | _ => 0
  | none => 0

/-- First source register of a warp instruction at `pc`. -/
@[expose] def warpSrc0At (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .warp w => match w.srcs with | .reg r :: _ => r | _ => 0
    | _ => 0
  | none => 0

/-- Mask register of a warp instruction at `pc`. -/
@[expose] def warpMaskAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .warp { mask := some (.reg r), .. } => r
    | _ => 0
  | none => 0

/-- Second destination (predicate) register of a warp instruction at `pc`. -/
@[expose] def warpDst1At (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .warp w => (w.dsts[1]?).join.getD 0
    | _ => 0
  | none => 0

/-- Address base register of an `mbarrier.init` instruction at `pc`. -/
@[expose] def mbarInitAddrAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .mbarInit r _ _ => r | _ => 0
  | none => 0

/-- Arrival-count register of an `mbarrier.init` instruction at `pc`. -/
@[expose] def mbarInitCntAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .mbarInit _ _ (.reg r) => r | _ => 0
  | none => 0

/-- Shared-address register of a `tcgen05.alloc` instruction at `pc`. -/
@[expose] def tcAllocAddrAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .tcAlloc _ r _ _ => r | _ => 0
  | none => 0

/-- Column-count register of a `tcgen05.alloc` instruction at `pc`. -/
@[expose] def tcAllocColsAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .tcAlloc _ _ _ (.reg r) => r | _ => 0
  | none => 0

/-- Address base register of an `mbarrier.try_wait` instruction at `pc`. -/
@[expose] def mbarWaitAddrAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .mbarWait _ r _ _ _ _ => r | _ => 0
  | none => 0

/-- Parity register of an `mbarrier.try_wait` instruction at `pc`. -/
@[expose] def mbarWaitParAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .mbarWait _ _ _ (.reg r) _ _ => r | _ => 0
  | none => 0

/-- Address base register of an `mbarrier.arrive` instruction at `pc`. -/
@[expose] def mbarArriveAddrAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .mbarArrive r _ _ _ _ _ _ _ => r | _ => 0
  | none => 0

abbrev regParam0 : Nat := dstRegAt 0
abbrev regParam1 : Nat := dstRegAt 1
abbrev regParam2 : Nat := dstRegAt 2
abbrev regTid : Nat := dstRegAt 3
abbrev regShflVal : Nat := warpSrc0At (Ref.refPcs.proPc .shfl)
abbrev regWarp : Nat := dstRegAt (Ref.refPcs.proPc .shfl)
abbrev regShflPred : Nat := warpDst1At (Ref.refPcs.proPc .shfl)
abbrev regElectFlag : Nat := dstRegAt (Ref.refPcs.proPc .elect - 1)
abbrev regElectMask : Nat := warpMaskAt (Ref.refPcs.proPc .elect)
abbrev regElectPred : Nat := warpDst1At (Ref.refPcs.proPc .elect)
abbrev regSmemBase : Nat := dstRegAt (Ref.refPcs.proPc (.init 0) - 3)
abbrev regInitOne : Nat := mbarInitCntAt (Ref.refPcs.proPc (.init 0))
abbrev regInitAddr (i : Fin 18) : Nat := mbarInitAddrAt (Ref.refPcs.proPc (.init i))
abbrev regInitCnt (i : Fin 18) : Nat := mbarInitCntAt (Ref.refPcs.proPc (.init i))
abbrev regClusterFull0 : Nat := dstRegAt (Ref.refPcs.proPc .alloc - 4)
abbrev regTcAddr : Nat := tcAllocAddrAt (Ref.refPcs.proPc .alloc)
abbrev regTcCols : Nat := tcAllocColsAt (Ref.refPcs.proPc .alloc)
abbrev regRoleElectFlag : Nat := dstRegAt (Ref.refPcs.proPc .roleElect - 1)
abbrev regRoleElectMask : Nat := warpMaskAt (Ref.refPcs.proPc .roleElect)
abbrev regRoleElectPred : Nat := warpDst1At (Ref.refPcs.proPc .roleElect)

-- Role-entry handoff register anchors (public, zero `Cert` import)
abbrev regSchedElectMask : Nat := warpMaskAt (Ref.refPcs.schedPc .elect)
abbrev regSchedElectFlag : Nat := dstRegAt (Ref.refPcs.schedPc .elect - 1)
abbrev regMmaElectMask : Nat := warpMaskAt (Ref.refPcs.mmaPc .elect)
abbrev regMmaElectFlag : Nat := dstRegAt (Ref.refPcs.mmaPc .elect - 1)
abbrev regExitNonZeroWarp : Nat := dstRegAt (Ref.refPcs.loaderPc .exitArrive - 1)
abbrev regLoaderWait0Addr : Nat := mbarWaitAddrAt (Ref.refPcs.loaderPc (.wait 0))
abbrev regLoaderWait0Par : Nat := mbarWaitParAt (Ref.refPcs.loaderPc (.wait 0))
abbrev regLoaderWait0Tim : Nat := dstRegAt (Ref.refPcs.loaderPc (.wait 0) - 1)
abbrev regLoaderFull0 : Nat := mbarArriveAddrAt (Ref.refPcs.loaderPc (.arrive 0))
abbrev regLoaderM : Nat := dstRegAt (Ref.refPcs.loaderPc (.wait 0) - 10)
abbrev regLoaderN : Nat := dstRegAt (Ref.refPcs.loaderPc (.wait 0) - 17)
abbrev regLoaderRowA0 : Nat := dstRegAt (Ref.refPcs.loaderPc (.wait 0) - 8)
abbrev regLoaderRowA1 : Nat := dstRegAt (Ref.refPcs.loaderPc (.wait 0) - 7)
abbrev regLoaderColB : Nat := dstRegAt (Ref.refPcs.loaderPc (.wait 0) - 6)
abbrev regLoaderQ : Nat := dstRegAt (Ref.refPcs.loaderPc (.wait 0) - 5)
abbrev regLoaderCp : Nat := dstRegAt (Ref.refPcs.loaderPc (.wait 0) - 9)
abbrev regLoaderSmem : Nat := dstRegAt (Ref.refPcs.loaderPc (.wait 0) - 4)

/-! ### Mbarrier initialization metadata -/

/-- The shared offset of the mbarrier that initialization `i` initializes. -/
@[expose] def initOff (i : Fin 18) : Nat :=
  match i.val with
  | 0 => 8 | 1 => 16 | 2 => 24 | 3 => 32 | 4 => 40 | 5 => 48 | 6 => 56 | 7 => 64 | 8 => 72
  | 9 => 80 | 10 => 88 | 11 => 96 | 12 => 104 | 13 => 112 | 14 => 120 | 15 => 128
  | 16 => 160 | _ => 168

/-- The arrival count initialization `i` gives its mbarrier. -/
@[expose] def initCount (i : Fin 18) : Nat :=
  match i.val with
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 2 | 6 => 2 | 7 => 2 | 8 => 1 | 9 => 1
  | 10 => 256 | 11 => 256 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 10 | 16 => 1 | _ => 1

/-- The mbarrier location that initialization `i` of thread `g` initializes. -/
@[expose] def initLoc (L : Launch) (g : Nat) (i : Fin 18) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + initOff i⟩

/-! ### Concrete-state predicate `AtD` and basic projections -/

/-- Pure-PCC concrete-state predicate for a prologue abstract state `d`. -/
@[expose] def AtD (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = Ref.refPcs.proPc d.site ∧
  t.sub = sub d ∧
  t.acc = [] ∧
  t.fault = none ∧
  t.regs regParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
  t.regs regParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
  t.regs regParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
  t.regs regTid = some (b32 (g % L.block)) ∧
  match d.site with
  | .shfl =>
    t.regs regShflVal = some (b32 (g % L.block / 32))
  | .elect =>
    t.regs regWarp = some (b32 d.w) ∧
    t.regs regElectFlag = some (b32 0) ∧
    t.regs regElectMask = some (b32 4294967295)
  | .init i =>
    t.regs regWarp = some (b32 d.w) ∧
    t.regs regSmemBase = some (b32 L.sharedBase) ∧
    t.regs regInitOne = some (b32 1) ∧
    t.regs (regInitAddr i) = some (b32 (L.sharedBase + initOff i)) ∧
    t.regs (regInitCnt i) = some (b32 (initCount i))
  | .alloc | .allocWrite =>
    t.regs regWarp = some (b32 d.w) ∧
    t.regs regClusterFull0 =
      some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
        (BitVec.ofNat 64 (L.sharedBase + 8))) ∧
    t.regs regTcAddr = some (b32 L.sharedBase) ∧
    t.regs regTcCols = some (b32 512)
  | .warpBar | .fence | .fenceInit | .arrive | .wait | .setMaxReg =>
    t.regs regWarp = some (b32 d.w) ∧
    t.regs regClusterFull0 =
      some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
        (BitVec.ofNat 64 (L.sharedBase + 8)))
  | .roleElect =>
    t.regs regWarp = some (b32 d.w) ∧
    t.regs regClusterFull0 =
      some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
        (BitVec.ofNat 64 (L.sharedBase + 8))) ∧
    t.regs regRoleElectFlag = some (b32 0) ∧
    t.regs regRoleElectMask = some (b32 4294967295)

theorem atD_pc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.pc = Ref.refPcs.proPc d.site := h.1

theorem atD_sub {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.sub = sub d := h.2.1

theorem atD_acc {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.acc = [] := h.2.2.1

theorem atD_fault {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t.fault = none := h.2.2.2.1

private theorem proPc_guard_none (s : Site) :
    (kernel.code[Ref.refPcs.proPc s]?).all (fun ins => ins.guard.isNone) = true := by
  have hcheck : ∀ i : Fin 18,
      (kernel.code[Ref.refPcs.proPc (.init i)]?).all (fun ins => ins.guard.isNone) = true := by
    decide +kernel
  cases s with
  | init i => exact hcheck i
  | shfl => simp [kernel, Ref.refPcs, Cert.Shard0.code_shfl_0, Cert.Shard0.instr_shfl_0]
  | elect => simp [kernel, Ref.refPcs, Cert.Shard0.code_elect_0, Cert.Shard0.instr_elect_0]
  | alloc => simp [kernel, Ref.refPcs, Cert.Shard0.code_tc_0, Cert.Shard0.instr_tc_0]
  | allocWrite => simp [kernel, Ref.refPcs, Cert.Shard0.code_tc_0, Cert.Shard0.instr_tc_0]
  | warpBar => simp [kernel, Ref.refPcs, Cert.Shard0.code_bar_0, Cert.Shard0.instr_bar_0]
  | fence => simp [kernel, Ref.refPcs, Cert.Shard0.code_fence_0, Cert.Shard0.instr_fence_0]
  | fenceInit => simp [kernel, Ref.refPcs, Cert.Shard0.code_fence_1, Cert.Shard0.instr_fence_1]
  | arrive => simp [kernel, Ref.refPcs, Cert.Shard0.code_bar_1, Cert.Shard0.instr_bar_1]
  | wait => simp [kernel, Ref.refPcs, Cert.Shard0.code_bar_2, Cert.Shard0.instr_bar_2]
  | setMaxReg =>
    simp [kernel, Ref.refPcs, Cert.Shard0.code_setMaxReg_0, Cert.Shard0.instr_setMaxReg_0]
  | roleElect => simp [kernel, Ref.refPcs, Cert.Shard0.code_elect_1, Cert.Shard0.instr_elect_1]

/-- Every prologue site instruction is unguarded, so `guardHolds` holds trivially. -/
theorem guardOk {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    (_h : AtD L g d t) (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins) :
    guardHolds t ins.guard = .ok true := by
  have hg := proPc_guard_none d.site
  rw [hc, Option.all_some, Option.isNone_iff_eq_none] at hg
  rw [hg]; rfl

end
end PTX.Kernels.Fp16Gemm8192.Proof.Prologue
