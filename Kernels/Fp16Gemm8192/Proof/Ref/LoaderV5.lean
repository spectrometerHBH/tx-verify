-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Ref.Loader
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Support.TmaMma
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Paths1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Lemmas.Flow.Pointer
import Lemmas.Flow.TensorCoords
import Lemmas.Flow.UbStop
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Tactics.ExecRun
import Tactics.KernelRfl

public section

/-! # Pure-PCC v5.3 loader refinement (`Ref/LoaderV5.lean`)

Discharges every loader transition (`step_loader`) and every loader event-site specification
(`wait_event_step`, `load_tmpl`, `load_event_step`, `arrive_event_step`, `clcWait_event_step`,
`clcLoad_event`, `clcStatus_event`, `clcFirst_event`, `clcFence_event`, `ack_event_step`,
`drain_event_step`, `exitArrive_event`, `exitWait_event`, `exit_event`, `tmpl_ok`) using
`UnrollSpec` + `unroll_runPath_sound`, `pcc_run`, and `Lemmas.V5.SiteStep.{Mem,Sync,Tma}`
with zero `fin_cases`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Loader
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Cert

noncomputable section

/-! ## Role invariants -/

/-- The response a state holds at its queries: any response at `clcStatus`, a cancelling one at
`clcFirst`. -/
@[expose] def QueryResp (d : D) : Prop :=
  (d.site = .clcStatus → ∃ r, d.resp = .clc r) ∧
  (d.site = .clcFirst → ∃ r, d.resp = .clc r ∧ r.firstCta.isSome)

/-! ## Generic `Prod` / bit-arithmetic / register-freshness helpers -/

private abbrev shard1Instr (pc : Nat) : Instr :=
  Cert.Shard1.shardCode.getD (pc - Cert.Shard1.basePc) ⟨none, .ret⟩

private theorem prod_noSeg (L : Launch) (g : Nat) (t : TState) :
    ∀ a ∈ Prod, a.segmentRule L g t = none := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> rfl

private theorem prod_execLocalA {L : Launch} {g : Nat} {t : TState} {op : Op}
    (h : Assumption.FloatForm.ofOp op = none := by simp) :
    execLocalA Prod L g t op = execLocal L g t op :=
  execLocalA_of_noSeg_noRule (prod_noSeg L g t) (prod_localRule_none h L g t)

private theorem sreg_clusterCtaid {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) :
    sregValue L g { name := .clusterCtaid, dim := some .x } = some ((g / L.block) % 2) := by
  simp [sregValue, Launch.oneDim_clusterCtaidOf hpre.oneDimLaunch.1, rankOfCta_eq hpre, Dim3.get]

private theorem trunc32_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have h64 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h64]

private theorem trunc32_ofInt_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    truncBits 32 (BitVec.ofInt 64 (n : Int)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

private theorem add_b32_lt {a b : Nat} (hab : a + b < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem shl_b32_lt {a k : Nat} (_hk : k < 32) (hak : a * 2 ^ k < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a <<< k) = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have ha64 : a < 2 ^ 64 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : a ≤ a * 2 ^ k := Nat.le_mul_of_pos_right a (by omega)
    omega
  rw [Nat.mod_eq_of_lt ha64, Nat.shiftLeft_eq]
  have h64 : a * 2 ^ k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hak, Nat.mod_eq_of_lt h64]

private theorem claim_bits : ∀ x < 1024, (truncBits 32
    (truncBits 32
        (if (truncBits 32 (BitVec.ofInt 64 6)).toNat ≥ 32 then 0
        else truncBits 32 (BitVec.ofNat 64 x) >>> (truncBits 32 (BitVec.ofInt 64 6)).toNat) &&&
      truncBits 32 (BitVec.ofInt 64 8)) |||
    truncBits 32
      (truncBits 32
          (if (truncBits 32 (BitVec.ofInt 64 1)).toNat ≥ 32 then 0
          else truncBits 32 (BitVec.ofNat 64 x) >>> (truncBits 32 (BitVec.ofInt 64 1)).toNat) &&&
        truncBits 32 (BitVec.ofInt 64 7))) = BitVec.ofNat 64 (x / 512 % 2 * 8 + x / 2 % 8) := by
  decide +kernel

private theorem flip_bits : ∀ cp < 2,
    truncBits 32 (BitVec.ofNat 64 cp) ^^^ truncBits 32 (BitVec.ofInt 64 1) =
      BitVec.ofNat 64 (1 - cp) := by
  decide +kernel

private theorem row_bits : ∀ m < 16, (truncBits 32
    (if (truncBits 32 (BitVec.ofInt 64 9)).toNat ≥ 32 then 0
    else truncBits 32 (truncBits 32 (BitVec.ofNat 64 m) <<<
      (truncBits 32 (BitVec.ofInt 64 9)).toNat)) |||
    truncBits 32 (BitVec.ofInt 64 128)) = BitVec.ofNat 64 (512 * m + 128) := by
  decide +kernel

private theorem claim_lt (x : Nat) : claimM x < 16 ∧ claimN x < 32 := by
  unfold claimM claimN; split_ifs <;> omega

private theorem b32_eq_neg1_iff {x : Nat} (hx : x < 2 ^ 32) :
    (BitVec.ofNat 64 x = truncBits 32 (BitVec.ofInt 64 (-1))) ↔ x = none32 := by
  have hneg : truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 none32 := by decide
  rw [hneg]
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at ht
    unfold none32 at ht ⊢; omega
  · rintro rfl; rfl

private theorem b32_gt_1023_iff {x : Nat} (hx : x < 2 ^ 32) :
    ((BitVec.ofNat 64 x).toNat > (truncBits 32 (BitVec.ofInt 64 1023)).toNat) ↔ x > 1023 := by
  have h1023 : (truncBits 32 (BitVec.ofInt 64 1023)).toNat = 1023 := by decide
  rw [h1023, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]

private def freshFrom (w keep : List Nat) : Bool :=
  w.all fun r => keep.all fun k => r != k

private theorem fresh_ne {w keep : List Nat} (hf : freshFrom w keep = true)
    {r k : Nat} (hr : r ∈ w) (hk : k ∈ keep) : k ≠ r := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hf r hr) k hk
  simp only [bne_iff_ne] at h1
  exact h1.symm

local macro "mem_here" : tactic =>
  `(tactic| repeat (first | with_reducible exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem Inv.withSite {d : D} (h : Inv d) (s : Site) : Inv { d with site := s } :=
  ⟨h.m, h.n, h.q, h.q8, h.cp, h.x⟩

private theorem setReg_ne {t : TState} {r k : Nat} {v : Value} (h : k ≠ r) :
    (setReg t r v).regs k = t.regs k :=
  Function.update_of_ne h _ _

private theorem setReg_eq {t : TState} {r : Nat} {v : Value} :
    (setReg t r v).regs r = some v := by
  simp [setReg]

private theorem next_setReg_eq {t : TState} {r : Nat} {v : Value} :
    (PTX.next (setReg t r v)).regs r = some v := by
  simp [PTX.next, setReg]

private theorem next_setReg_eq' {t : TState} {r r' : Nat} {v : Value} (h : r = r') :
    (PTX.next (setReg t r v)).regs r' = some v := by
  subst h; simp [PTX.next, setReg]

/-! ## Micro-step `execInstr` lemmas for parametric `UnrollSpec` proofs -/

private abbrev iMov (ty : DType) (d : Nat) (src : Opnd) : Instr :=
  Instr.mk none (.move ⟨.scalar, ty, [some d], [src]⟩)

private abbrev iInt (op : IntOp) (ty : DType) (d : Nat) (srcs : List Opnd) : Instr :=
  Instr.mk none (.int ⟨op, ty, false, [some d], srcs⟩)

private theorem step_mov_shared {L : Launch} {g d : Nat} {t : TState}
    (hf : t.fault = none) (hS : L.sharedBase < 2 ^ 32) :
    execInstr Prod L g (iMov (.int .b 32) d (.sharedSym 0)) t =
      some (PTX.next (setReg t d (b32 L.sharedBase))) := by
  apply execInstr_unguarded hf rfl
  rw [prod_execLocalA, PTX.execLocal_move (by rfl)]
  simp [execMove, DType.width, Value.bytes, readValue, readBits, b32, trunc32_ofNat_lt hS,
    bind, Except.bind, pure, Except.pure]

private theorem step_mov_imm {L : Launch} {g d k : Nat} {t : TState}
    (hf : t.fault = none) (hk : k < 2 ^ 32) :
    execInstr Prod L g (iMov (.int .b 32) d (.imm k)) t =
      some (PTX.next (setReg t d (b32 k))) := by
  apply execInstr_unguarded hf rfl
  rw [prod_execLocalA, PTX.execLocal_move (by rfl)]
  simp [execMove, DType.width, Value.bytes, readValue, readBits, b32, trunc32_ofNat_lt hk,
    bind, Except.bind, pure, Except.pure]

private theorem step_mov_rank {P : Params} {L : Launch} {mem0 : Mem0} {g d : Nat} {t : TState}
    (hpre : Pre P L mem0) (hf : t.fault = none) :
    execInstr Prod L g (iMov (.int .u 32) d (.sreg { name := .clusterCtaid, dim := some .x })) t =
      some (PTX.next (setReg t d (b32 ((g / L.block) % 2)))) := by
  have hr : (g / L.block) % 2 < 2 ^ 32 := by omega
  apply execInstr_unguarded hf rfl
  rw [prod_execLocalA, PTX.execLocal_move (by rfl)]
  simp [execMove, DType.width, Value.bytes, SReg.width, readValue, readBits, sreg_clusterCtaid hpre,
    b32, trunc32_ofNat_lt hr, bind, Except.bind, pure, Except.pure]

private theorem step_add_imm {L : Launch} {g d s a k : Nat} {t : TState}
    (hf : t.fault = none) (hs : t.regs s = some (b32 a)) (hak : a + k < 2 ^ 32) :
    execInstr Prod L g (iInt .add (.int .s 32) d [.reg s, .imm k]) t =
      some (PTX.next (setReg t d (b32 (a + k)))) := by
  apply execInstr_unguarded hf rfl
  rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
  simp [execInt, DType.width, readValue, readReg, readBits, hs, b32,
    trunc32_ofNat_lt (by omega : a < 2 ^ 32), trunc32_ofNat_lt (by omega : k < 2 ^ 32),
    add_b32_lt hak, bind, Except.bind, pure, Except.pure]

private theorem step_add_reg {L : Launch} {g d s1 s2 a1 a2 : Nat} {t : TState}
    (hf : t.fault = none) (h1 : t.regs s1 = some (b32 a1)) (h2 : t.regs s2 = some (b32 a2))
    (ha : a1 + a2 < 2 ^ 32) :
    execInstr Prod L g (iInt .add (.int .s 32) d [.reg s1, .reg s2]) t =
      some (PTX.next (setReg t d (b32 (a1 + a2)))) := by
  apply execInstr_unguarded hf rfl
  rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
  simp [execInt, DType.width, readValue, readReg, readBits, h1, h2, b32,
    trunc32_ofNat_lt (by omega : a1 < 2 ^ 32), trunc32_ofNat_lt (by omega : a2 < 2 ^ 32),
    add_b32_lt ha, bind, Except.bind, pure, Except.pure]

private theorem step_shl_imm {L : Launch} {g d s a k : Nat} {t : TState}
    (hf : t.fault = none) (hs : t.regs s = some (b32 a)) (hk : k < 32)
    (hak : a * 2 ^ k < 2 ^ 32) :
    execInstr Prod L g (iInt .shl (.int .b 32) d [.reg s, .imm k]) t =
      some (PTX.next (setReg t d (b32 (a * 2 ^ k)))) := by
  have ha32 : a < 2 ^ 32 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : a ≤ a * 2 ^ k := Nat.le_mul_of_pos_right a (by omega)
    omega
  have hkto : (truncBits 32 (BitVec.ofNat 64 k)).toNat = k := by
    rw [trunc32_ofNat_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply execInstr_unguarded hf rfl
  rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
  simp [execInt, DType.width, readBits, readReg, hs, b32, trunc32_ofNat_lt ha32, hkto,
    show ¬ k ≥ 32 by omega, shl_b32_lt hk hak, bind, Except.bind, pure, Except.pure]

private theorem step_add_sharedPtr {L : Launch} {g d s c1 c2 a k : Nat} {t : TState}
    (hf : t.fault = none)
    (hs : t.regs s = some (.ptr 32 false (.shared c1 c2) (BitVec.ofNat 64 a)))
    (hak : a + k < 2 ^ 32) (hk : k < 2 ^ 31) :
    execInstr Prod L g (iInt .add (.int .s 32) d [.reg s, .imm k]) t =
      some (PTX.next (setReg t d (.ptr 32 false (.shared c1 c2) (BitVec.ofNat 64 (a + k))))) := by
  apply execInstr_unguarded hf rfl
  rw [prod_execLocalA]
  exact Flow.execLocal_add_sharedPtr hs hak hk

private theorem step_setp_ne_zero {L : Launch} {g p s a : Nat} {t : TState}
    (hf : t.fault = none) (hs : t.regs s = some (b32 a)) (ha : a < 2 ^ 32) :
    execInstr Prod L g (iInt (.setp .ne none) (.int .b 32) p [.reg s, .imm 0]) t =
      some (PTX.next (setReg t p (.pred (decide (a ≠ 0))))) := by
  have ha64 : a < 18446744073709551616 := by omega
  apply execInstr_unguarded hf rfl
  rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
  simp [execInt, DType.width, DType.kind?, compare, readBits, readReg, hs, b32,
    trunc32_ofNat_lt ha, trunc32_ofNat_lt (by decide : 0 < 2 ^ 32), Nat.mod_eq_of_lt ha64,
    bind, Except.bind, pure, Except.pure]

private theorem step_bra {L : Launch} {g tgt : Nat} {uni : Bool} {t : TState}
    (hf : t.fault = none) :
    execInstr Prod L g (Instr.mk none (.bra tgt uni)) t = some { t with pc := tgt } := by
  apply execInstr_unguarded hf rfl
  rw [prod_execLocalA, execLocal_bra]; rfl

private theorem step_bra_guarded_true {L : Launch} {g p tgt : Nat} {uni : Bool} {t : TState}
    (hf : t.fault = none) (hp : t.regs p = some (.pred true)) :
    execInstr Prod L g (Instr.mk (some (p, false)) (.bra tgt uni)) t =
      some { t with pc := tgt } := by
  apply execInstr_guarded_true hf hp rfl rfl
  rw [prod_execLocalA, execLocal_bra]; rfl

private theorem step_bra_guarded_false {L : Launch} {g p tgt : Nat} {uni : Bool} {t : TState}
    (hf : t.fault = none) (hp : t.regs p = some (.pred false)) :
    execInstr Prod L g (Instr.mk (some (p, false)) (.bra tgt uni)) t = some (skip t) :=
  execInstr_guarded_skip hf hp

/-! ## UnrollSpec 1–10: All unrolled Loader families (ZERO `fin_cases`!) -/

-- 1. `waitFailSpec` (8 blocks: failed empty-barrier poll loops back to `wait b`)
private def waitFailSpec : UnrollSpec (Fin 8) where
  rows := List.finRange 8
  tmpl b :=
    let wpc := Ref.refPcs.loaderPc (.wait b)
    [(wpc + 1, Instr.mk (some (rWaitPred b, false)) (.bra (wpc + 3) true)),
     (wpc + 2, Instr.mk none (.bra wpc true))]

private theorem waitFailSpec_ok : checkUnrollCode kernel waitFailSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard1.shardCode_ok
    (pcs := waitFailSpec.allEntries.map Prod.fst) (by kernel_rfl)

-- 2. `waitOk13Spec` (blocks 1..3: successful poll -> `load b 0`, computing `rFullPtr b`)
private def waitOk13Spec : UnrollSpec (Fin 3) where
  rows := List.finRange 3
  tmpl i :=
    let b : Fin 8 := ⟨i.val + 1, by omega⟩
    let wpc := Ref.refPcs.loaderPc (.wait b)
    let kSrc := if i.val = 0 then rLoadK 0 else rLoadK 1
    let kOff : Nat := if i.val = 0 then 64 else 64 * i.val
    let t1 := dst0Of (shard1Instr (wpc + 4))
    let t2 := dst0Of (shard1Instr (wpc + 5))
    [(wpc + 1, Instr.mk (some (rWaitPred b, false)) (.bra (wpc + 3) true)),
     (wpc + 3, iInt .add (.int .s 32) (rLoadK b) [.reg kSrc, .imm kOff]),
     (wpc + 4, iMov (.int .u 32) t1 (.sreg { name := .clusterCtaid, dim := some .x })),
     (wpc + 5, iInt .shl (.int .b 32) t2 [.reg t1, .imm 8]),
     (wpc + 6, iInt .add (.int .s 32) (rLoadRow b 0) [.reg rRow0, .reg t2]),
     (wpc + 7, iInt .add (.int .s 32) (rFullPtr ⟨i.val + 1, by omega⟩)
       [.reg (rFullPtr 0), .imm (8 * (i.val + 1))]),
     (wpc + 8, iInt .add (.int .s 32) (rLoadDst b 0)
       [.reg (rShared b), .imm (InputRing.stageOff (b.val % 4) 0)])]

private theorem waitOk13Spec_ok : checkUnrollCode kernel waitOk13Spec :=
  checkCodeTable_of_slice_extractAt Cert.Shard1.shardCode_ok
    (pcs := waitOk13Spec.allEntries.map Prod.fst) (by kernel_rfl)

-- 3. `waitOk47Spec` (blocks 4..7: successful poll -> `load b 0`)
private def waitOk47Spec : UnrollSpec (Fin 4) where
  rows := List.finRange 4
  tmpl i :=
    let b : Fin 8 := ⟨i.val + 4, by omega⟩
    let wpc := Ref.refPcs.loaderPc (.wait b)
    let kOff : Nat := 64 * (i.val + 3)
    let t1 := dst0Of (shard1Instr (wpc + 4))
    let t2 := dst0Of (shard1Instr (wpc + 5))
    [(wpc + 1, Instr.mk (some (rWaitPred b, false)) (.bra (wpc + 3) true)),
     (wpc + 3, iInt .add (.int .s 32) (rLoadK b) [.reg (rLoadK 1), .imm kOff]),
     (wpc + 4, iMov (.int .u 32) t1 (.sreg { name := .clusterCtaid, dim := some .x })),
     (wpc + 5, iInt .shl (.int .b 32) t2 [.reg t1, .imm 8]),
     (wpc + 6, iInt .add (.int .s 32) (rLoadRow b 0) [.reg rRow0, .reg t2]),
     (wpc + 7, iInt .add (.int .s 32) (rLoadDst b 0)
       [.reg (rShared b), .imm (InputRing.stageOff (b.val % 4) 0)])]

private theorem waitOk47Spec_ok : checkUnrollCode kernel waitOk47Spec :=
  checkCodeTable_of_slice_extractAt Cert.Shard1.shardCode_ok
    (pcs := waitOk47Spec.allEntries.map Prod.fst) (by kernel_rfl)

-- 4. `load01Spec` (all 8 blocks: `load b 0 -> load b 1`)
private def load01Spec : UnrollSpec (Fin 8) where
  rows := List.finRange 8
  tmpl b :=
    let pc := Ref.refPcs.loaderPc (.load b 0)
    let t1 := dst0Of (shard1Instr (pc + 1))
    let t2 := dst0Of (shard1Instr (pc + 2))
    [(pc + 1, iMov (.int .u 32) t1 (.sreg { name := .clusterCtaid, dim := some .x })),
     (pc + 2, iInt .shl (.int .b 32) t2 [.reg t1, .imm 8]),
     (pc + 3, iInt .add (.int .s 32) (rLoadRow b 1) [.reg rRow1, .reg t2]),
     (pc + 4, iInt .add (.int .s 32) (rLoadDst b 1)
       [.reg (rShared b), .imm (InputRing.stageOff (b.val % 4) 1)])]

private theorem load01Spec_ok : checkUnrollCode kernel load01Spec :=
  checkCodeTable_of_slice_extractAt Cert.Shard1.shardCode_ok
    (pcs := load01Spec.allEntries.map Prod.fst) (by kernel_rfl)

-- 5. `load12Spec` (blocks 1..7: `load b 1 -> load b 2`)
private def load12Spec : UnrollSpec (Fin 7) where
  rows := List.finRange 7
  tmpl i :=
    let b : Fin 8 := ⟨i.val + 1, by omega⟩
    let pc := Ref.refPcs.loaderPc (.load b 1)
    let t1 := dst0Of (shard1Instr (pc + 1))
    let t2 := dst0Of (shard1Instr (pc + 2))
    [(pc + 1, iMov (.int .u 32) t1 (.sreg { name := .clusterCtaid, dim := some .x })),
     (pc + 2, iInt .shl (.int .b 32) t2 [.reg t1, .imm 7]),
     (pc + 3, iInt .add (.int .s 32) (rLoadRow b 2) [.reg rColB, .reg t2]),
     (pc + 4, iInt .add (.int .s 32) (rLoadDst b 2)
       [.reg (rShared b), .imm (InputRing.stageOff (b.val % 4) 2)])]

private theorem load12Spec_ok : checkUnrollCode kernel load12Spec :=
  checkCodeTable_of_slice_extractAt Cert.Shard1.shardCode_ok
    (pcs := load12Spec.allEntries.map Prod.fst) (by kernel_rfl)

-- 6. `load2BranchSpec` (all 8 blocks: `load b 2 -> rank branch`)
private def load2BranchSpec : UnrollSpec (Fin 8) where
  rows := List.finRange 8
  tmpl b :=
    let pc := Ref.refPcs.loaderPc (.load b 2)
    let apc := Ref.refPcs.loaderPc (.arrive b)
    let t1 := dst0Of (shard1Instr (pc + 1))
    let tp := dst0Of (shard1Instr (pc + 2))
    [(pc + 1, iMov (.int .u 32) t1 (.sreg { name := .clusterCtaid, dim := some .x })),
     (pc + 2, iInt (.setp .ne none) (.int .b 32) tp [.reg t1, .imm 0]),
     (pc + 3, Instr.mk (some (tp, false)) (.bra (apc + 1) false))]

private theorem load2BranchSpec_ok : checkUnrollCode kernel load2BranchSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard1.shardCode_ok
    (pcs := load2BranchSpec.allEntries.map Prod.fst) (by kernel_rfl)

-- 7. `load2ArriveSpec` (all 8 blocks: leader fall-through -> `arrive b`)
private def load2ArriveSpec : UnrollSpec (Fin 8) where
  rows := List.finRange 8
  tmpl b :=
    let apc := Ref.refPcs.loaderPc (.arrive b)
    [(apc - 1, iMov (.int .b 32) (rArriveTx b) (.imm 98304))]

private theorem load2ArriveSpec_ok : checkUnrollCode kernel load2ArriveSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard1.shardCode_ok
    (pcs := load2ArriveSpec.allEntries.map Prod.fst) (by kernel_rfl)

-- 8. `nextWaitSpec` (blocks 0..6: `arrivePc b + 1 -> wait (b+1)`)
private def nextWaitSpec : UnrollSpec (Fin 7) where
  rows := List.finRange 7
  tmpl i :=
    let b : Fin 8 := ⟨i.val, by omega⟩
    let b' : Fin 8 := ⟨i.val + 1, by omega⟩
    let pc := Ref.refPcs.loaderPc (.arrive b) + 1
    let tTo := dst0Of (shard1Instr (pc + 3))
    [(pc, iMov (.int .b 32) (rShared b') (.sharedSym 0)),
     (pc + 1, iInt .add (.int .s 32) (rWaitAddr b')
       [.reg (rShared b'), .imm (40 + 8 * (b'.val % 4))]),
     (pc + 2, iMov (.int .b 32) (rWaitPar b') (.imm (InputRing.producerParity b'))),
     (pc + 3, iMov (.int .b 32) tTo (.imm 10000000))]

private theorem nextWaitSpec_ok : checkUnrollCode kernel nextWaitSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard1.shardCode_ok
    (pcs := nextWaitSpec.allEntries.map Prod.fst) (by kernel_rfl)

-- 9. `drainFailSpec` (4 drain slots: failed poll loops back to `drain i`)
private def drainFailSpec : UnrollSpec (Fin 4) where
  rows := List.finRange 4
  tmpl i :=
    let dpc := Ref.refPcs.loaderPc (.drain i)
    [(dpc + 1, Instr.mk (some (rDrainPred i, false)) (.bra (dpc + 3) true)),
     (dpc + 2, Instr.mk none (.bra dpc true))]

private theorem drainFailSpec_ok : checkUnrollCode kernel drainFailSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard1.shardCode_ok
    (pcs := drainFailSpec.allEntries.map Prod.fst) (by kernel_rfl)

-- 10. `drainNextSpec` (drain slots 0..2: successful poll -> `drain (i+1)`)
private def drainNextSpec : UnrollSpec (Fin 3) where
  rows := List.finRange 3
  tmpl i :=
    let dpc := Ref.refPcs.loaderPc (.drain ⟨i.val, by omega⟩)
    let i' : Fin 4 := ⟨i.val + 1, by omega⟩
    [(dpc + 1, Instr.mk (some (rDrainPred ⟨i.val, by omega⟩, false)) (.bra (dpc + 3) true)),
     (dpc + 3, iInt .add (.int .s 32) (rDrainAddr i')
       [.reg rSharedDrain, .imm (40 + 8 * i'.val)])]

private theorem drainNextSpec_ok : checkUnrollCode kernel drainNextSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard1.shardCode_ok
    (pcs := drainNextSpec.allEntries.map Prod.fst) (by kernel_rfl)

/-! ## Common kept-register lists & preservation helpers -/

private def kLoopKeep (b : Fin 8) : List Nat :=
  [rWarp, rParamA, rParamB, rFullPtr 0, rFullPtr 1, rFullPtr 2, rFullPtr 3,
   rCp, rRow0, rRow1, rColB, rQ, rMapA, rMapB, rLoadK 0, rLoadK 1, rLoadK b, rShared b]

private theorem kLoopRegs_of_eq {L : Launch} {g : Nat} {d d' : D} {t t' : TState}
    (h : KLoopRegs L g d t) (hm : d'.m = d.m) (hn : d'.n = d.n) (hq : d'.q = d.q)
    (hcp : d'.cp = d.cp)
    (heq : ∀ r ∈ [rWarp, rParamA, rParamB, rFullPtr 0, rCp, rRow0, rRow1, rColB, rQ],
      t'.regs r = t.regs r) :
    KLoopRegs L g d' t' := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by simp)]; exact h.1.1
  · rw [heq _ (by simp)]; exact h.1.2.1
  · rw [heq _ (by simp)]; exact h.1.2.2.1
  · rw [heq _ (by simp)]; exact h.1.2.2.2.1
  · rw [heq _ (by simp), hcp]; exact h.1.2.2.2.2
  · rw [heq _ (by simp), hm]; exact h.2.1
  · rw [heq _ (by simp), hm]; exact h.2.2.1
  · rw [heq _ (by simp), hn]; exact h.2.2.2.1
  · rw [heq _ (by simp), hq]; exact h.2.2.2.2

private theorem fullPtrsReady_of_eq {L : Launch} {g lim : Nat} {t t' : TState}
    (h : FullPtrsReady L g lim t)
    (heq : ∀ r ∈ [rFullPtr 1, rFullPtr 2, rFullPtr 3], t'.regs r = t.regs r) :
    FullPtrsReady L g lim t' :=
  ⟨fun h1 => by rw [heq _ (by simp)]; exact h.1 h1,
   fun h2 => by rw [heq _ (by simp)]; exact h.2.1 h2,
   fun h3 => by rw [heq _ (by simp)]; exact h.2.2 h3⟩

/-! ## Event-site specifications (parametric, ZERO `fin_cases`) -/

private theorem waitInstr_eq : ∀ b : Fin 8,
    waitInstr b = Instr.mk none
      (.mbarWait (rWaitPred b) (rWaitAddr b) 0 (.reg (rWaitPar b)) true .cta)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private theorem arriveInstr_eq : ∀ b : Fin 8,
    arriveInstr b = Instr.mk none
      (.mbarArrive (rFullPtr (InputRing.slotOf b)) 0 (.reg (rArriveTx b)) (.imm 1) true true .cta)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private theorem drainInstr_eq : ∀ i : Fin 4,
    drainInstr i = Instr.mk none
      (.mbarWait (rDrainPred i) (rDrainAddr i) 0 (.reg rDrainPar) true .cta)
  | 0 | 1 | 2 | 3 => rfl

private theorem loadInstr_eq : ∀ (b : Fin 8) (j : Fin 3),
    loadInstr b j = Instr.mk none
      (.cpTensor true true (rLoadDst b j) 0
        (.reg (if j.val < 2 then rMapA else rMapB))
        [.reg (rLoadK b), .reg (rLoadRow b j)]
        (rFullPtr (InputRing.slotOf b)) 0 none .tile)
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2
  | 4, 0 | 4, 1 | 4, 2 | 5, 0 | 5, 1 | 5, 2 | 6, 0 | 6, 1 | 6, 2 | 7, 0 | 7, 1 | 7, 2 => rfl

private theorem fullPtr_of_ready {L : Launch} {g : Nat} {t : TState} {b : Fin 8}
    (h0 : t.regs (rFullPtr 0) = some (fullPtr L g 0))
    (hr : FullPtrsReady L g b.val t) :
    t.regs (rFullPtr (InputRing.slotOf b)) = some (fullPtr L g (b.val % 4)) := by
  have hslot : (InputRing.slotOf b).val = b.val % 4 := rfl
  rcases b with ⟨bv, hbv⟩
  have hcases : bv % 4 = 0 ∨ bv % 4 = 1 ∨ bv % 4 = 2 ∨ bv % 4 = 3 := by omega
  rcases hcases with h | h | h | h
  · have : InputRing.slotOf ⟨bv, hbv⟩ = 0 := Fin.ext h
    rw [this, h]; exact h0
  · have : InputRing.slotOf ⟨bv, hbv⟩ = 1 := Fin.ext h
    rw [this, h]; exact hr.1 (by omega)
  · have : InputRing.slotOf ⟨bv, hbv⟩ = 2 := Fin.ext h
    rw [this, h]; exact hr.2.1 (by omega)
  · have : InputRing.slotOf ⟨bv, hbv⟩ = 3 := Fin.ext h
    rw [this, h]; exact hr.2.2 (by omega)

/-- The poll at block `b` names slot `b % 4`'s empty barrier in the loader's CTA and the block's
parity. -/
theorem wait_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (b : Fin 8)
    (hs : d.site = .wait b) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.loaderPc d.site,
      .wait (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b))
        (InputRing.producerParity b) ok true sc⟩ ∧
      o = some (PTX.next (setReg t (rWaitPred b) (.pred ok))) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩
  simp only at hs h hc hf ⊢; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hb4 : b.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hreg := h.2.2.2.2.2.2.1
  have hpar := h.2.2.2.2.2.2.2.1
  have hm := mbarLoc_b32 (L := L) (g := g) hreg (by omega) (by omega)
  have hq : readBits L g t 32 (.reg (rWaitPar b)) =
      .ok (BitVec.ofNat 64 (InputRing.producerParity b)) := by
    have hp32 : InputRing.producerParity b < 2 ^ 32 := by
      unfold InputRing.producerParity; split_ifs <;> omega
    simp [readBits, readReg, hpar, b32, trunc32_ofNat_lt hp32, bind, Except.bind, pure, Except.pure]
  have hcode : kernel.code[Ref.refPcs.loaderPc (.wait b)]? =
      some (Instr.mk none (.mbarWait (rWaitPred b) (rWaitAddr b) 0 (.reg (rWaitPar b)) true
        .cta)) :=
    (code_wait b).trans (congrArg some (waitInstr_eq b))
  obtain ⟨ok, sc, he, ho⟩ := site_mbar_wait_at hc hcode hm hq hf
  have hmod : (BitVec.ofNat 64 (InputRing.producerParity b)).toNat % 2 =
      InputRing.producerParity b := by
    unfold InputRing.producerParity; split_ifs <;> decide
  rw [hmod] at he
  exact ⟨ok, sc, he, ho⟩

/-- A box of two-byte elements at coordinates `(x1, x2)` with `x1` a multiple of 8 below `2 ^ 31`
starts on a 16-byte boundary. -/
private theorem boxAligned_coords {d : TensorDescriptor.Descriptor 1} (hf : d.format.bytes = 2)
    {x1 x2 : Nat} (hx1 : x1 % 8 = 0) (hx1' : x1 < 2 ^ 31) :
    TensorDescriptor.BoxAligned d (fun axis => (BitVec.ofNat 32
      ([truncBits 32 (BitVec.ofNat 64 x1), truncBits 32 (BitVec.ofNat 64 x2)].getD axis.val
        0).toNat).toInt) := by
  have h0 : (BitVec.ofNat 32 x1).toInt = x1 := by
    rw [BitVec.toInt_ofNat', Int.bmod_def]
    have h1 : ((x1 : Int) % (2 ^ 32 : Nat)) = x1 := by
      rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    push_cast at h1 ⊢; rw [h1]; split_ifs <;> omega
  simp only [TensorDescriptor.BoxAligned, List.getD_cons_zero, Fin.val_zero, truncBits,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x1 < 2 ^ 32 by omega), h0, hf]
  omega

/-- Exact template for a loader TMA tile load (`load b j`), parametric over all 24 sites. -/
theorem load_tmpl {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d)
    (b : Fin 8) (j : Fin 3) (hs : d.site = .load b j) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins) :
    ∃ M base cls,
      let name := if j.val < 2 then "gemm_kernel_param_0" else "gemm_kernel_param_1"
      L.paramObjects name = some (mapParam name, M) ∧
      L.tensorMaps M = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧
      eventTmpl Prod L g t ins.op =
        .tensorIssue M
          ⟨⟨1, Fp16Gemm8192.mapA base cls, fun axis => (BitVec.ofNat 32
            ([truncBits 32 (BitVec.ofNat 64 (64 * (d.q + b.val))),
              truncBits 32 (BitVec.ofNat 64 (loadRow d.m d.n (g / L.block % 2) j.val))].getD
              axis.val 0).toNat).toInt,
            ⟨.shared, g / L.block, L.sharedBase + InputRing.stageOff (b.val % 4) j.val⟩, none⟩,
            InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b), true, .two⟩
          (PTX.next t) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩
  simp only at hs h hc hi ⊢; subst hs
  have hcode : kernel.code[Ref.refPcs.loaderPc (.load b j)]? =
      some (Instr.mk none (.cpTensor true true (rLoadDst b j) 0
        (.reg (if j.val < 2 then rMapA else rMapB))
        [.reg (rLoadK b), .reg (rLoadRow b j)]
        (rFullPtr (InputRing.slotOf b)) 0 none .tile)) :=
    (code_load b j).trans (congrArg some (loadInstr_eq b j))
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  have hgrid := hpre.grid
  have hb4 : b.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hstOff : InputRing.stageOff (b.val % 4) j.val ≤ 181248 ∧
      InputRing.stageOff (b.val % 4) j.val % 128 = 0 := by
    have hj := j.isLt
    unfold InputRing.stageOff
    split_ifs <;> omega
  have hmb_reg : t.regs (rFullPtr (InputRing.slotOf b)) = some (fullPtr L g (b.val % 4)) :=
    fullPtr_of_ready h.2.2.2.2.1.1.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
  have hmap_reg : t.regs (if j.val < 2 then rMapA else rMapB) =
      some (.ptr 64 true (.param (if j.val < 2 then "gemm_kernel_param_0" else
        "gemm_kernel_param_1")) 0) := by
    have hjlt := j.isLt
    split_ifs with hj2
    · exact h.2.2.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.1 (.inr (by omega))
  obtain ⟨M, base, cls, hpar, h1, h2, hD, hbaseAl⟩ : ∃ M base cls,
      let name := if j.val < 2 then "gemm_kernel_param_0" else "gemm_kernel_param_1"
      L.paramObjects name = some (mapParam name, M) ∧ M % 128 = 0 ∧ M + 128 ≤ 2 ^ 64 ∧
      L.tensorMaps M = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧ base % 16 = 0 := by
    split_ifs
    · exact ⟨_, _, _, hpre.paramA, hpre.mapAlignment.1, hpre.mapRange.1, hpre.mapA,
        hpre.inputAlignment.1⟩
    · exact ⟨_, _, _, hpre.paramB, hpre.mapAlignment.2.1, hpre.mapRange.2.1, hpre.mapB,
        hpre.inputAlignment.2.1⟩
  have hm : tensorMap L g t (.reg (if j.val < 2 then rMapA else rMapB))
      [.reg (rLoadK b), .reg (rLoadRow b j)] .tile =
      .ok (M, ⟨1, Fp16Gemm8192.mapA base cls⟩) := by
    have h64 : M % 64 = 0 := by omega
    have h2' : M ≤ 18446744073709551488 := by omega
    split_ifs at hpar hmap_reg ⊢ <;>
    simp [tensorMap, tensorMapAddress, readValue, readReg, hmap_reg, hpar, mapParam,
      ParamObjectDecl.bytes, h1, h2', h64, hD, Fp16Gemm8192.mapA_valid hbaseAl,
      TensorMode.coordinates, bind, Except.bind, pure, Except.pure]
  have hdl : sharedEffAddr L g t true (rLoadDst b j) 0 =
      .ok ⟨.shared, g / L.block, L.sharedBase + InputRing.stageOff (b.val % 4) j.val⟩ := by
    have hreg := h.2.2.2.2.2.2.2.2.2.2.2.1
    have h32 : L.sharedBase + InputRing.stageOff (b.val % 4) j.val < 4294967296 := by omega
    have h64 : L.sharedBase + InputRing.stageOff (b.val % 4) j.val < 18446744073709551616 := by
      omega
    simp [sharedEffAddr, readReg, hreg, b32, readBits, truncBits, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32, bind, Except.bind, pure, Except.pure]
  have hml : mbarClusterLoc L g t (rFullPtr (InputRing.slotOf b)) 0 =
      .ok (InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b)) := by
    have h0 := mbarClusterLoc_ptr (L := L) (g := g) hmb_reg hg (by omega)
      (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
    simpa [InputRing.fullLoc, InputRing.slotOf] using h0
  have h128 : (L.sharedBase + InputRing.stageOff (b.val % 4) j.val) % 128 = 0 := by omega
  have hcoords : List.mapM (readBits L g t 32) [.reg (rLoadK b), .reg (rLoadRow b j)] =
      .ok [truncBits 32 (BitVec.ofNat 64 (64 * (q + b.val))),
           truncBits 32 (BitVec.ofNat 64 (loadRow m n (g / L.block % 2) j.val))] := by
    simp [readBits, readReg, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2, b32,
      bind, Except.bind, pure, Except.pure]
  have hbox := boxAligned_coords (d := Fp16Gemm8192.mapA base cls)
    (by simp [Fp16Gemm8192.mapA, encodeTiled]; rfl)
    (x1 := 64 * (q + b.val)) (x2 := loadRow m n (g / L.block % 2) j.val)
    (by omega) (by have hq : q < 128 := hi.q; have := b.isLt; omega)
  have hroute : TensorRoute L (g / L.block) true .two
      ⟨.shared, g / L.block, L.sharedBase + InputRing.stageOff (b.val % 4) j.val⟩
      (InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b)) := by
    simp only [TensorRoute, CtaInCluster, SameCtaGroup, Launch.ctaGroupRanks, InputRing.fullLoc,
      clusterOfCta_eq hpre, rankOfCta_eq hpre, hgrid, CtaGroup.size]
    refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, ?_⟩
    and_intros <;> first | decide | omega | (intro hc'; cases hc') | simp
  exact ⟨M, base, cls, hpar, hD, cpTensor_tmpl hm hdl h128 hml hcoords hbox hroute⟩

/-- A loader's TMA load event (`load b j`): exact `tensorIssue` address, stage copy, origin, and
parameter binding. -/
theorem load_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hi : Inv d) (b : Fin 8) (j : Fin 3) (hs : d.site = .load b j) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ (M base : Nat) (cls : TensorDescriptor.AllocationClass) (origin : Fin 2 → Int),
      let name := if j.val < 2 then "gemm_kernel_param_0" else "gemm_kernel_param_1"
      let sp := stageCopy (Fp16Gemm8192.mapA base cls) origin (g / L.block)
        (L.sharedBase + InputRing.stageOff (InputRing.slotOf b).val j.val)
        (InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b)) true .two
      e = ⟨Ref.refPcs.loaderPc d.site, .tensorIssue M sp⟩ ∧
      o = some (PTX.next t) ∧
      L.paramObjects name = some (mapParam name, M) ∧
      L.tensorMaps M = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧
      origin 0 = ((64 * (d.q + b.val) : Nat) : Int) ∧
      origin 1 = ((loadRow d.m d.n (g / L.block % 2) j.val : Nat) : Int) := by
  obtain ⟨M, base, cls, hpar, hD, htmpl⟩ := load_tmpl hpre hg hi b j hs h hc
  rw [htmpl] at hf
  obtain ⟨rfl, rfl⟩ := hf
  have hq : 64 * (d.q + b.val) < 2 ^ 31 := by have := hi.q; have := b.isLt; omega
  have hrow : loadRow d.m d.n (g / L.block % 2) j.val < 2 ^ 31 := by
    have := hi.m; have := hi.n; have : g / L.block % 2 < 2 := Nat.mod_lt _ (by decide)
    unfold loadRow outputRow; split_ifs <;> omega
  have htoInt : ∀ x : Nat, x < 2 ^ 31 →
      (BitVec.ofNat 32 (truncBits 32 (BitVec.ofNat 64 x)).toNat).toInt = (x : Int) := by
    intro x hx
    rw [trunc32_ofNat_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      BitVec.toInt_ofNat', Int.bmod_def]
    have h1 : ((x : Int) % (2 ^ 32 : Nat)) = x := by
      rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    push_cast at h1 ⊢; rw [h1]; split_ifs <;> omega
  refine ⟨M, base, cls, _, rfl, rfl, hpar, hD, ?_, ?_⟩
  · simpa using htoInt _ hq
  · simpa using htoInt _ hrow

/-- The arrival at block `b` names slot `b % 4`'s full barrier in the cluster's leader CTA,
expecting 98304 bytes, with arrival count 1. -/
theorem arrive_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (b : Fin 8) (hs : d.site = .arrive b) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ sc, e = ⟨Ref.refPcs.loaderPc d.site,
      .arrive (InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b)) 98304 1 true sc⟩ ∧
      o = some (PTX.next t) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩
  simp only at hs h hc hf ⊢; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  have hgrid := hpre.grid
  have hb4 : b.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hmb_reg := fullPtr_of_ready h.2.2.2.2.1.1.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
  have htx_reg := h.2.2.2.2.2.2.2.2.2.2
  have hm : mbarClusterLoc L g t (rFullPtr (InputRing.slotOf b)) 0 =
      .ok (InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b)) := by
    have h0 := mbarClusterLoc_ptr (L := L) (g := g) hmb_reg hg (by omega)
      (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
    simpa [InputRing.fullLoc, InputRing.slotOf] using h0
  have hbt : readBits L g t 32 (.reg (rArriveTx b)) = .ok (BitVec.ofNat 64 98304) := by
    simp [readBits, readReg, htx_reg, b32, trunc32_ofNat_lt (by decide : 98304 < 2 ^ 32),
      bind, Except.bind, pure, Except.pure]
  have hbc : readBits L g t 32 (.imm 1) = .ok (BitVec.ofNat 64 1) := by
    simp [readBits, trunc32_ofNat_lt (by decide : 1 < 2 ^ 32), pure, Except.pure]
  have hcode : kernel.code[Ref.refPcs.loaderPc (.arrive b)]? =
      some (Instr.mk none (.mbarArrive (rFullPtr (InputRing.slotOf b)) 0
        (.reg (rArriveTx b)) (.imm 1) true true .cta)) :=
    (code_arrive b).trans (congrArg some (arriveInstr_eq b))
  obtain ⟨sc, he, ho⟩ := site_mbar_arrive_at hc hcode (by simpa using hm) hbt hbc hf
  exact ⟨sc, he, ho⟩

/-- The loader's CLC response poll names its CTA's CLC response barrier with parity `d.cp`. -/
theorem clcWait_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hi : Inv d)
    (hs : d.site = .clcWait) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.loaderPc d.site,
      .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) d.cp ok true sc⟩ ∧
      o = some (PTX.next (setReg t (dst0Of (siteInstr .clcWait)) (.pred ok))) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩
  simp only at hs h hc hf hi ⊢; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hcp : cp < 2 := hi.cp
  have hwa : rClcWaitAddr =
      (match Cert.Shard1.instr_mbarWait_8.op with | .mbarWait _ r _ _ _ _ => r | _ => 0) := by
    kernel_rfl
  have hm := mbarLoc_b32 (L := L) (g := g) (hwa ▸ h.2.2.2.2.2.2) (by omega) (by omega)
  have hcpReg : rCp = (match Cert.Shard1.instr_mbarWait_8.op with
      | .mbarWait _ _ _ (.reg r) _ _ => r | _ => 0) := by
    kernel_rfl
  have hq : readBits L g t 32 (.reg (match Cert.Shard1.instr_mbarWait_8.op with
      | .mbarWait _ _ _ (.reg r) _ _ => r | _ => 0)) = .ok (BitVec.ofNat 64 cp) := by
    have hreg := hcpReg ▸ h.2.2.2.2.1.2.2.2.2
    simp [readBits, readReg, hreg, b32, trunc32_ofNat_lt (by omega : cp < 2 ^ 32),
      bind, Except.bind, pure, Except.pure]
  obtain ⟨ok, sc, he, ho⟩ := site_mbar_wait_at hc Cert.Shard1.code_mbarWait_8 hm hq hf
  have hmod : (BitVec.ofNat 64 cp).toNat % 2 = cp := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hmod] at he
  have hdst : dst0Of (siteInstr .clcWait) = dst0Of Cert.Shard1.instr_mbarWait_8 := by kernel_rfl
  exact ⟨ok, sc, by simpa [Bar.loc, Bar.off] using he, by rw [hdst]; exact ho⟩

/-- Semantic register destination of the loader's CLC response load. -/
abbrev rClcLoadDst : Nat :=
  match (siteInstr .clcLoad).op with
  | .mem a => match a.dsts with | some r :: _ => r | _ => 0
  | _ => 0

private theorem rClcLoadDst_eq : rClcLoadDst = 972 := by kernel_rfl

/-- The loader's CLC response read is a 16-byte acquire load from shared offset 144. -/
theorem clcLoad_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .clcLoad) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ bs, e = ⟨Ref.refPcs.loaderPc d.site,
      .rd { loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩, size := 16,
            acquire := true, scope := .cta } bs⟩ ∧
      o = some (afterLoad t [rClcLoadDst] bs) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩
  simp only at hs h hc hf ⊢; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hreg := h.2.2.2.2.2.2
  have hsub := h.2.1
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_load_0)
  have h32 : L.sharedBase + 144 < 2 ^ 32 := by omega
  have h64 : L.sharedBase + 144 < 2 ^ 64 := by omega
  have h16 : (L.sharedBase + 144) % 16 = 0 := by omega
  have htmpl : eventTmpl Prod L g t Cert.Shard1.instr_load_0.op =
      .read { loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩, size := 16,
              acquire := true, scope := .cta }
        (afterLoad t [rClcLoadDst]) := by
    have h32' : L.sharedBase + 144 < 4294967296 := by omega
    have h64' : L.sharedBase + 144 < 18446744073709551616 := by omega
    have hra : rClcLoadAddr =
        (match Cert.Shard1.instr_load_0.op with
         | .mem a => match a.addr.base with | .reg r _ => r | _ => 0
         | _ => 0) := by kernel_rfl
    rw [hra] at hreg
    simp only [Cert.Shard1.instr_load_0] at hreg
    rw [rClcLoadDst_eq]
    simp [eventTmpl, memTmpl, memTypeOk, acquireLoadTmpl, loadTmpl, effAddr, sharedEffAddr, elemAcc,
      Loc.at, readReg, readBits, hreg, b32, hsub, truncBits, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h32', Nat.mod_eq_of_lt h64', h16, DType.width, bind, Except.bind, pure,
      Except.pure, Cert.Shard1.instr_load_0, MemAccess.rule, MemAccess.locSpace?, MemAccess.regs]
  rw [htmpl] at hf
  obtain ⟨bs, -, rfl, ho⟩ := hf
  exact ⟨bs, rfl, ho⟩

/-- The loader's CLC status query reads `d.resp` and writes `r.firstCta.isSome`. -/
theorem clcStatus_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .clcStatus) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hresp : ∃ rr, d.resp = .clc rr) :
    ∃ rr, d.resp = .clc rr ∧ e = ⟨Ref.refPcs.loaderPc d.site, .clcQuery .isCanceled rr⟩ ∧
      o = some (PTX.next (setReg t (dst0Of (siteInstr .clcStatus)) (.pred rr.firstCta.isSome)))
        := by
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hc hf hresp ⊢; subst hs
  obtain ⟨rr, rfl⟩ := hresp
  have hrr : rClcResp =
      (match Cert.Shard1.instr_clc_0.op with | .clcQuery _ _ (.reg r) => r | _ => 0) := by
    kernel_rfl
  have hr : readValue L g t 128 (.reg (match Cert.Shard1.instr_clc_0.op with
      | .clcQuery _ _ (.reg r) => r | _ => 0)) = .ok (.clc rr) := by
    have hreg := hrr ▸ h.2.2.2.2.2.2
    simp [readValue, readReg, hreg, pure, Except.pure]
  obtain ⟨he, ho⟩ := site_clc_query hc Cert.Shard1.code_clc_0 hr rfl hf
  have hdst : dst0Of (siteInstr .clcStatus) = dst0Of Cert.Shard1.instr_clc_0 := by kernel_rfl
  exact ⟨rr, rfl, he, by rw [hdst]; exact ho⟩

/-- The loader's CLC first-CTA query reads cancelling `d.resp` and writes its x-coordinate. -/
theorem clcFirst_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .clcFirst) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hresp : ∃ rr, d.resp = .clc rr ∧ rr.firstCta.isSome) :
    ∃ rr c, d.resp = .clc rr ∧ rr.firstCta = some c ∧
      e = ⟨Ref.refPcs.loaderPc d.site, .clcQuery (.first .x) rr⟩ ∧
      o = some (PTX.next (setReg t rX (b32 c.1.toNat))) := by
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hc hf hresp ⊢; subst hs
  obtain ⟨rr, rfl, hsome⟩ := hresp
  obtain ⟨c, hc'⟩ : ∃ c, rr.firstCta = some c := Option.isSome_iff_exists.mp hsome
  have hrr : rClcResp =
      (match Cert.Shard1.instr_clc_1.op with | .clcQuery _ _ (.reg r) => r | _ => 0) := by
    kernel_rfl
  have hr : readValue L g t 128 (.reg (match Cert.Shard1.instr_clc_1.op with
      | .clcQuery _ _ (.reg r) => r | _ => 0)) = .ok (.clc rr) := by
    have hreg := hrr ▸ h.2.2.2.2.2.2.1
    simp [readValue, readReg, hreg, pure, Except.pure]
  have hv : clcQueryValue (.first .x) rr = .ok (b32 c.1.toNat) := by
    simp [clcQueryValue, hc', b32, pure, Except.pure]
  obtain ⟨he, ho⟩ := site_clc_query hc Cert.Shard1.code_clc_1 hr hv hf
  have hrx : rX = dst0Of Cert.Shard1.instr_clc_1 := by kernel_rfl
  exact ⟨rr, c, rfl, hc', he, by rw [hrx]; exact ho⟩

/-- The loader's CLC proxy fence. -/
theorem clcFence_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .clcFence)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.loaderPc d.site, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      o = some (PTX.next t) := by
  rw [hs] at hc hf ⊢
  exact site_fence_proxy hc Cert.Shard1.code_fence_2 hf

/-- The loader's CLC acknowledgement arrives on the leader CTA's ack barrier with count 1. -/
theorem ack_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ sc, e = ⟨Ref.refPcs.loaderPc d.site,
      .arrive (Bar.loc L (2 * (g / L.block / 2)) ⟨.clc, 0, false⟩) 0 1 true sc⟩ ∧
      o = some (PTX.next t) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩
  simp only at hs h hc hf ⊢; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg
  have hgrid := hpre.grid
  have hm := mbarClusterLoc_ptr (L := L) (g := g) h.2.2.2.2.2.2.1 hg (by omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  have hbt : readBits L g t 32 (.imm 0) = .ok (BitVec.ofNat 64 0) := by
    simp [readBits, trunc32_ofNat_lt (by decide : 0 < 2 ^ 32), pure, Except.pure]
  have hbc : readBits L g t 32 (.imm 1) = .ok (BitVec.ofNat 64 1) := by
    simp [readBits, trunc32_ofNat_lt (by decide : 1 < 2 ^ 32), pure, Except.pure]
  have hra : rAckAddr =
      (match Cert.Shard1.instr_mbarArrive_8.op with | .mbarArrive r _ _ _ _ _ _ _ => r | _ => 0) :=
    by kernel_rfl
  obtain ⟨sc, he, ho⟩ := site_mbar_arrive_at hc Cert.Shard1.code_mbarArrive_8
    (hra ▸ hm) hbt hbc hf
  exact ⟨sc, by simpa [Bar.loc, Bar.off] using he, ho⟩

/-- The loader's tail drain at slot `i` polls slot `i`'s empty barrier with parity 1. -/
theorem drain_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (i : Fin 4)
    (hs : d.site = .drain i) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.loaderPc d.site,
      .wait (InputRing.emptyLoc L (g / L.block) i) 1 ok true sc⟩ ∧
      o = some (PTX.next (setReg t (rDrainPred i) (.pred ok))) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩
  simp only at hs h hc hf ⊢; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hi4 := i.isLt
  have hm := mbarLoc_b32 (L := L) (g := g) h.2.2.2.2.2.2.1 (by omega) (by omega)
  have hq : readBits L g t 32 (.reg rDrainPar) = .ok (BitVec.ofNat 64 1) := by
    simp [readBits, readReg, h.2.2.2.2.2.2.2, b32, trunc32_ofNat_lt (by decide : 1 < 2 ^ 32),
      bind, Except.bind, pure, Except.pure]
  have hcode : kernel.code[Ref.refPcs.loaderPc (.drain i)]? =
      some (Instr.mk none (.mbarWait (rDrainPred i) (rDrainAddr i) 0 (.reg rDrainPar) true .cta)) :=
    (code_drain i).trans (congrArg some (drainInstr_eq i))
  obtain ⟨ok, sc, he, ho⟩ := site_mbar_wait_at hc hcode hm hq hf
  exact ⟨ok, sc, he, ho⟩

theorem exitArrive_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .exitArrive)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.loaderPc d.site, .cluster (.arrive true true)⟩ ∧ o = some (PTX.next t) := by
  rw [hs] at hc hf ⊢; exact site_cluster hc Cert.Shard4.code_bar_20 hf

theorem exitWait_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .exitWait)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.loaderPc d.site, .cluster (.wait true)⟩ ∧ o = some (PTX.next t) := by
  rw [hs] at hc hf ⊢; exact site_cluster hc Cert.Shard4.code_bar_21 hf

theorem exit_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .exit)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.loaderPc d.site, .exit⟩ ∧ o = none := by
  rw [hs] at hc hf ⊢; exact site_ret hc Cert.Shard4.code_exit_0 hf

/-- No site of the loader has an undefined-behaviour template, given `Pre`, `Inv`, and `QueryResp`.
-/
theorem tmpl_ok {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d)
    (h : AtD L g d t) (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hq : QueryResp d) (f : Fault) :
    eventTmpl Prod L g t ins.op ≠ .ub f := by
  intro hub
  have hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op)
      ⟨Ref.refPcs.loaderPc d.site, .ub f⟩ none := by rw [hub]; exact ⟨rfl, rfl⟩
  cases hs : d.site with
  | wait b => obtain ⟨_, _, he, -⟩ := wait_event_step hpre b hs h hc hf; cases he
  | load b j =>
    obtain ⟨_, _, _, -, -, htmpl⟩ := load_tmpl hpre hg hi b j hs h hc
    rw [htmpl] at hub; cases hub
  | arrive b => obtain ⟨_, he, -⟩ := arrive_event_step hpre hg b hs h hc hf; cases he
  | clcWait => obtain ⟨_, _, he, -⟩ := clcWait_event_step hpre hi hs h hc hf; cases he
  | clcLoad => obtain ⟨_, he, -⟩ := clcLoad_event hpre hs h hc hf; cases he
  | clcStatus => obtain ⟨_, -, he, -⟩ := clcStatus_event hs h hc hf (hq.1 hs); cases he
  | clcFirst => obtain ⟨_, _, -, -, he, -⟩ := clcFirst_event hs h hc hf (hq.2 hs); cases he
  | clcFence => obtain ⟨he, -⟩ := clcFence_event hs hc hf; cases he
  | ack => obtain ⟨_, he, -⟩ := ack_event_step hpre hg hs h hc hf; cases he
  | drain i => obtain ⟨_, _, he, -⟩ := drain_event_step hpre i hs h hc hf; cases he
  | exitArrive => obtain ⟨he, -⟩ := exitArrive_event hs hc hf; cases he
  | exitWait => obtain ⟨he, -⟩ := exitWait_event hs hc hf; cases he
  | exit => obtain ⟨he, -⟩ := exit_event hs hc hf; cases he

/-! ## Top-level freshness & PC-offset certificates (discharged once by `decide`) -/

private theorem nextWait_fresh : ∀ i : Fin 7,
    let b : Fin 8 := ⟨i.val, by omega⟩
    let b' : Fin 8 := ⟨i.val + 1, by omega⟩
    let tTo := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.arrive b) + 4))
    freshFrom [rShared b', rWaitAddr b', rWaitPar b', tTo] (kLoopKeep b) = true ∧
    rShared b' ≠ rWaitAddr b' ∧ rShared b' ≠ rWaitPar b' ∧ rShared b' ≠ tTo ∧
    rWaitAddr b' ≠ rWaitPar b' ∧ rWaitAddr b' ≠ tTo ∧ rWaitPar b' ≠ tTo ∧
    Ref.refPcs.loaderPc (.arrive b) + 5 = Ref.refPcs.loaderPc (.wait b') := by decide

private theorem waitFail_fresh : ∀ b : Fin 8,
    freshFrom [rWaitPred b] (rWaitAddr b :: rWaitPar b :: kLoopKeep b) = true := by decide

private theorem waitOk13_wf : ∀ i : Fin 3,
    let b : Fin 8 := ⟨i.val + 1, by omega⟩
    let wpc := Ref.refPcs.loaderPc (.wait b)
    let t1 := dst0Of (shard1Instr (wpc + 4))
    let t2 := dst0Of (shard1Instr (wpc + 5))
    let fp := rFullPtr ⟨i.val + 1, by omega⟩
    let kSrc := if i.val = 0 then rLoadK 0 else rLoadK 1
    freshFrom [rWaitPred b, rLoadK b, t1, t2, rLoadRow b 0, fp, rLoadDst b 0]
      [rWarp, rParamA, rParamB, rFullPtr 0, rCp, rRow0, rRow1, rColB, rQ,
       rMapA, rMapB, rShared b] = true ∧
    freshFrom [rWaitPred b, t1, t2, rLoadRow b 0, fp, rLoadDst b 0] [rLoadK b, kSrc] = true ∧
    freshFrom [rWaitPred b, rLoadK b, t1, t2, fp, rLoadDst b 0] [rLoadRow b 0] = true ∧
    freshFrom [rWaitPred b, rLoadK b, t1, t2, rLoadRow b 0, rLoadDst b 0] [fp] = true ∧
    freshFrom [rWaitPred b, rLoadK b, t1, t2, rLoadRow b 0, fp, rLoadDst b 0]
      (if i.val = 0 then [] else if i.val = 1 then [rFullPtr 1, rLoadK 1]
       else [rFullPtr 1, rFullPtr 2, rLoadK 1]) = true ∧
    t1 ≠ t2 ∧ wpc + 9 = Ref.refPcs.loaderPc (.load b 0) := by decide

private theorem waitOk47_wf : ∀ i : Fin 4,
    let b : Fin 8 := ⟨i.val + 4, by omega⟩
    let wpc := Ref.refPcs.loaderPc (.wait b)
    let t1 := dst0Of (shard1Instr (wpc + 4))
    let t2 := dst0Of (shard1Instr (wpc + 5))
    freshFrom [rWaitPred b, rLoadK b, t1, t2, rLoadRow b 0, rLoadDst b 0]
      [rWarp, rParamA, rParamB, rFullPtr 0, rFullPtr 1, rFullPtr 2, rFullPtr 3,
       rCp, rRow0, rRow1, rColB, rQ, rMapA, rMapB, rLoadK 1, rShared b] = true ∧
    freshFrom [t1, t2, rLoadRow b 0, rLoadDst b 0] [rLoadK b] = true ∧
    freshFrom [rLoadDst b 0] [rLoadRow b 0] = true ∧
    wpc + 8 = Ref.refPcs.loaderPc (.load b 0) := by decide

private theorem load01_wf : ∀ b : Fin 8,
    let pc := Ref.refPcs.loaderPc (.load b 0)
    let t1 := dst0Of (shard1Instr (pc + 1))
    let t2 := dst0Of (shard1Instr (pc + 2))
    freshFrom [t1, t2, rLoadRow b 1, rLoadDst b 1] (kLoopKeep b) = true ∧
    rLoadRow b 1 ≠ rLoadDst b 1 ∧ pc + 5 = Ref.refPcs.loaderPc (.load b 1) := by decide

private theorem load12_wf : ∀ i : Fin 7,
    let b : Fin 8 := ⟨i.val + 1, by omega⟩
    let pc := Ref.refPcs.loaderPc (.load b 1)
    let t1 := dst0Of (shard1Instr (pc + 1))
    let t2 := dst0Of (shard1Instr (pc + 2))
    freshFrom [t1, t2, rLoadRow b 2, rLoadDst b 2] (kLoopKeep b) = true ∧
    rLoadRow b 2 ≠ rLoadDst b 2 ∧ pc + 5 = Ref.refPcs.loaderPc (.load b 2) := by decide

private theorem load2_wf : ∀ b : Fin 8,
    let pc := Ref.refPcs.loaderPc (.load b 2)
    let apc := Ref.refPcs.loaderPc (.arrive b)
    let t1 := dst0Of (shard1Instr (pc + 1))
    let tp := dst0Of (shard1Instr (pc + 2))
    freshFrom [t1, tp, rArriveTx b] (kLoopKeep b) = true ∧
    pc + 4 = apc - 1 ∧ apc - 1 + 1 = apc := by decide

private theorem drainFail_fresh : ∀ i : Fin 4,
    freshFrom [rDrainPred i] [rWarp, rSharedDrain, rDrainAddr i, rDrainPar] = true := by decide

private theorem drainNext_wf : ∀ k : Fin 3,
    let j : Fin 4 := ⟨k.val, by omega⟩
    let j' : Fin 4 := ⟨k.val + 1, by omega⟩
    freshFrom [rDrainPred j, rDrainAddr j'] [rWarp, rSharedDrain, rDrainPar] = true ∧
    Ref.refPcs.loaderPc (.drain j) + 4 = Ref.refPcs.loaderPc (.drain j') := by decide

/-! ## Parametric step proofs via `UnrollSpec` + `unroll_runPath_sound` -/

private theorem afterBlock_lt {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t : TState} (hpre : Pre P L mem0) (b : Fin 8) (hb : b.val + 1 < 8)
    (hpc : t.pc = Ref.refPcs.loaderPc (.arrive b) + 1) (hsub : t.sub = 0)
    (hacc : t.acc = []) (hf : t.fault = none)
    (hkl : KLoopRegs L g d t)
    (hA : t.regs rMapA = some (.ptr 64 true (.param "gemm_kernel_param_0") 0))
    (hB : t.regs rMapB = some (.ptr 64 true (.param "gemm_kernel_param_1") 0))
    (hk0 : b.val = 0 → t.regs (rLoadK 0) = some (b32 (64 * d.q)))
    (hk1 : 1 ≤ b.val → t.regs (rLoadK 1) = some (b32 (64 * (d.q + 1))))
    (hfp : FullPtrsReady L g b.val t) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g { d with site := .wait ⟨b.val + 1, hb⟩ } t' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  let idx : Fin 7 := ⟨b.val, by omega⟩
  let b' : Fin 8 := ⟨b.val + 1, hb⟩
  have hb_eq : (⟨idx.val, by omega⟩ : Fin 8) = b := Fin.ext rfl
  have hb'_eq : (⟨idx.val + 1, by omega⟩ : Fin 8) = b' := Fin.ext rfl
  obtain ⟨hfresh, hs1, hs2, hs3, ha1, ha2, hp1, hpcEnd⟩ := nextWait_fresh idx
  simp only [hb_eq, hb'_eq] at hfresh hs1 hs2 hs3 ha1 ha2 hp1 hpcEnd
  have hrun := unroll_runPath_sound (A := Prod) (L := L) (g := g)
    (spec := nextWaitSpec) (P := fun r => idx = r) (init := fun _ => t)
    (Q := fun _ t' => AtD L g { d with site := .wait b' } t')
    nextWaitSpec_ok
    (fun r _ hr => by
      rcases hr with rfl
      have hb4' : b'.val % 4 < 4 := Nat.mod_lt _ (by decide)
      have hp32 : InputRing.producerParity b' < 2 ^ 32 := by
        unfold InputRing.producerParity; split_ifs <;> omega
      let tTo := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.arrive b) + 4))
      let t1 := PTX.next (setReg t (rShared b') (b32 L.sharedBase))
      let t2 := PTX.next (setReg t1 (rWaitAddr b') (b32 (L.sharedBase + (40 + 8 * (b'.val % 4)))))
      let t3 := PTX.next (setReg t2 (rWaitPar b') (b32 (InputRing.producerParity b')))
      let tEnd := PTX.next (setReg t3 tTo (b32 10000000))
      refine ⟨tEnd, ?_, ?_⟩
      · dsimp only [nextWaitSpec]; rw [hb_eq, hb'_eq]
        refine execPath_step hpc (step_mov_shared hf (by omega)) ?_
        refine execPath_step (by simp [PTX.next, setReg, hpc])
          (step_add_imm hf next_setReg_eq (by dsimp; omega)) ?_
        refine execPath_step (by simp [PTX.next, setReg, hpc])
          (step_mov_imm hf hp32) ?_
        refine execPath_step (by simp [PTX.next, setReg, hpc])
          (step_mov_imm hf (by decide)) ?_
        rfl
      · have hbv : b'.val = b.val + 1 := rfl
        have hkeep : ∀ k ∈ kLoopKeep b, tEnd.regs k = t.regs k := by
          intro k hk
          simp only [tEnd, t3, t2, t1, PTX.next,
            setReg_ne (fresh_ne hfresh (r := tTo) (by dsimp only [tTo]; mem_here) hk),
            setReg_ne (fresh_ne hfresh (r := rWaitPar b') (by mem_here) hk),
            setReg_ne (fresh_ne hfresh (r := rWaitAddr b') (by mem_here) hk),
            setReg_ne (fresh_ne hfresh (r := rShared b') (by mem_here) hk)]
        refine ⟨by simp [tEnd, t3, t2, t1, PTX.next, setReg, hpc]; omega,
          hsub, hacc, hf, ?_⟩
        refine ⟨kLoopRegs_of_eq hkl rfl rfl rfl rfl (fun k hk => hkeep k (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals dsimp only [kLoopKeep]; mem_here)),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [tEnd, t3, t2, t1, tTo, PTX.next, setReg_ne hs3, setReg_ne hs2, setReg_ne hs1,
            setReg_eq]
        · simp only [tEnd, t3, t2, t1, tTo, PTX.next, setReg_ne ha2, setReg_ne ha1, setReg_eq,
            Nat.add_assoc]
        · simp only [tEnd, t3, t2, t1, tTo, PTX.next, setReg_ne hp1, setReg_eq]
        · intro _; rw [hkeep rMapA (by dsimp only [kLoopKeep]; mem_here)]; exact hA
        · intro _; rw [hkeep rMapB (by dsimp only [kLoopKeep]; mem_here)]; exact hB
        · intro hb1; rw [hkeep (rLoadK 0) (by dsimp only [kLoopKeep]; mem_here)];
          exact hk0 (by omega)
        · intro hb2; rw [hkeep (rLoadK 1) (by dsimp only [kLoopKeep]; mem_here)];
          exact hk1 (by omega)
        · have : b'.val - 1 = b.val := by omega
          rw [this]
          exact fullPtrsReady_of_eq hfp (fun k hk => hkeep k (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl
            all_goals dsimp only [kLoopKeep]; mem_here))
    ) (List.mem_finRange idx) rfl
  obtain ⟨t', hr, ht'⟩ := hrun
  exact ⟨t', run_rtg hr, ht'⟩

/-- From `arrivePc 7 + 1` (either after `arrive 7` or after non-leader `load 7 2`), increment `q`
by 8 and either loop to `wait 0` or enter `clcWait`. -/
private theorem trip_end {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    (hpre : Pre P L mem0) (hi : Inv d)
    (hpc : t.pc = Ref.refPcs.loaderPc (.arrive 7) + 1) (hsub : t.sub = 0)
    (hacc : t.acc = []) (hf : t.fault = none)
    (hkl : KLoopRegs L g d t) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g (endOfTrip d) t' ∧ Inv (endOfTrip d) := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hq := hi.q; have hq8 := hi.q8
  have hpc0 : t.pc = 344 := by rw [hpc]; rfl
  -- Step 1: 344 (q := q + 8), 345 (p34 := q ≠ 128), 346 (@p34 bra 115)
  have h344 := step_add_imm (L := L) (g := g) (d := rQ) (s := rQ) (a := d.q) (k := 8)
    hf hkl.2.2.2.2 (by omega)
  have h345 : execInstr Prod L g
      (iInt (.setp .ne none) (.int .b 32) 34 [.reg rQ, .imm 128])
      (PTX.next (setReg t rQ (b32 (d.q + 8)))) =
      some (PTX.next (setReg (PTX.next (setReg t rQ (b32 (d.q + 8))))
        34 (.pred (decide (d.q + 8 ≠ 128))))) := by
    apply execInstr_unguarded (by simp [PTX.next, setReg, hf]) rfl
    rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
    have h128v : (truncBits 32 (128#64)).toNat = 128 := by decide
    simp [execInt, DType.width, DType.kind?, compare, readBits, readReg, PTX.next, setReg, b32,
      trunc32_ofNat_lt (by omega : d.q + 8 < 2 ^ 32), h128v,
      Nat.mod_eq_of_lt (by omega : d.q + 8 < 18446744073709551616),
      bind, Except.bind, pure, Except.pure]
    congr 3; simp; omega
  by_cases hlast : d.q + 8 < 128
  · have hne : decide (d.q + 8 ≠ 128) = true := by simp; omega
    rw [hne] at h345
    have hev : ∃ t', execPath Prod L g
        (Cert.Paths1.path_mbarArrive_7_branch ++ Cert.Paths1.path_entry_33) t = some t' ∧
        AtD L g { d with site := .wait 0, q := d.q + 8 } t' := by
      dsimp only [Cert.Paths1.path_mbarArrive_7_branch, Cert.Paths1.path_entry_97,
        Cert.Paths1.path_entry_33, List.cons_append, List.nil_append]
      refine ⟨_,
        execPath_step hpc0 h344
          (execPath_step (by simp [PTX.next, setReg, hpc0]) h345
          (execPath_step (by simp [PTX.next, setReg, hpc0])
            (step_bra_guarded_true (by simp [PTX.next, setReg, hf]) (by simp [PTX.next, setReg]))
          (execPath_step rfl (step_mov_shared (by simp [PTX.next, setReg, hf]) (by omega))
          (execPath_step (by simp [PTX.next, setReg])
            (step_add_imm (by simp [PTX.next, setReg, hf]) next_setReg_eq (by dsimp; omega))
          (execPath_step (by simp [PTX.next, setReg])
            (step_mov_imm (by simp [PTX.next, setReg, hf]) (by decide))
          (execPath_step (by simp [PTX.next, setReg])
            (step_mov_imm (by simp [PTX.next, setReg, hf]) (by decide))
          rfl)))))), ?_⟩
      refine ⟨rfl, hsub, hacc, hf, ?_⟩
      have hfk : freshFrom [rQ, 34, 670, 656, 657, 658]
          [rWarp, rParamA, rParamB, rFullPtr 0, rCp, rRow0, rRow1, rColB] = true := by decide
      refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
        by simp, by simp, by simp, by simp, ⟨by simp, by simp, by simp⟩⟩
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 658) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 657) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 656) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 670) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rWarp) (by decide) (by decide))]
        exact hkl.1.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 658) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 657) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 656) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 670) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rParamA) (by decide) (by decide))]
        exact hkl.1.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 658) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 657) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 656) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 670) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rParamB) (by decide) (by decide))]
        exact hkl.1.2.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 658) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 657) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 656) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 670) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rFullPtr 0) (by decide) (by decide))]
        exact hkl.1.2.2.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 658) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 657) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 656) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 670) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rCp) (by decide) (by decide))]
        exact hkl.1.2.2.2.2
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 658) (k := rRow0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 657) (k := rRow0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 656) (k := rRow0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 670) (k := rRow0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rRow0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rRow0) (by decide) (by decide))]
        exact hkl.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 658) (k := rRow1) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 657) (k := rRow1) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 656) (k := rRow1) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 670) (k := rRow1) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rRow1) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rRow1) (by decide) (by decide))]
        exact hkl.2.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 658) (k := rColB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 657) (k := rColB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 656) (k := rColB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 670) (k := rColB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rColB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rColB) (by decide) (by decide))]
        exact hkl.2.2.2.1
      · simp only [PTX.next,
          setReg_ne (by decide : rQ ≠ 658), setReg_ne (by decide : rQ ≠ 657),
          setReg_ne (by decide : rQ ≠ 656), setReg_ne (by decide : rQ ≠ 670),
          setReg_ne (by decide : rQ ≠ 34), setReg_eq]
      · rw [show rShared 0 = 670 by decide]
        simp only [PTX.next, setReg_ne (by decide : (670 : Nat) ≠ 658),
          setReg_ne (by decide : (670 : Nat) ≠ 657), setReg_ne (by decide : (670 : Nat) ≠ 656),
          setReg_eq]
      · rw [show rWaitAddr 0 = 656 by decide]
        simp only [PTX.next, setReg_ne (by decide : (656 : Nat) ≠ 658),
          setReg_ne (by decide : (656 : Nat) ≠ 657), setReg_eq, Fin.val_zero, Nat.zero_mod,
          Nat.mul_zero, Nat.add_zero]
      · rw [show rWaitPar 0 = 657 by decide]
        simp only [PTX.next, setReg_ne (by decide : (657 : Nat) ≠ 658), setReg_eq]; rfl
    obtain ⟨t', hev, ht'⟩ := hev
    have hr := runPath_generic
      (checkCodeTable_append Cert.Paths1.path_mbarArrive_7_branch_ok
        Cert.Paths1.path_entry_33_ok) hev
    refine ⟨t', run_rtg hr, ?_, ?_⟩
    · simpa [endOfTrip, hlast] using ht'
    · simp only [endOfTrip, hlast, ↓reduceIte]
      exact ⟨hi.m, hi.n, hlast, by show (d.q + 8) % 8 = 0; omega, hi.cp, hi.x⟩
  · have hne : decide (d.q + 8 ≠ 128) = false := by simp; omega
    rw [hne] at h345
    have hev : ∃ t', execPath Prod L g
        (Cert.Paths1.path_mbarArrive_7_branch ++ Cert.Paths1.path_entry_98) t = some t' ∧
        AtD L g { d with site := .clcWait } t' := by
      dsimp only [Cert.Paths1.path_mbarArrive_7_branch, Cert.Paths1.path_entry_97,
        Cert.Paths1.path_entry_98, List.cons_append, List.nil_append]
      refine ⟨_,
        execPath_step hpc0 h344
          (execPath_step (by simp [PTX.next, setReg, hpc0]) h345
          (execPath_step (by simp [PTX.next, setReg, hpc0])
            (step_bra_guarded_false (by exact hf) next_setReg_eq)
          (execPath_step (by simp [skip, PTX.next, setReg, hpc0])
            (step_mov_shared (by exact hf) (by omega))
          (execPath_step (by simp [skip, PTX.next, setReg, hpc0])
            (step_add_imm (by exact hf) next_setReg_eq (by dsimp; omega))
          (execPath_step (by simp [skip, PTX.next, setReg, hpc0])
            (step_mov_imm (by exact hf) (by decide))
          rfl))))), ?_⟩
      have hfk : freshFrom [rQ, 34, 821, 812, 813]
          [rWarp, rParamA, rParamB, rFullPtr 0, rCp] = true := by decide
      refine ⟨by simp [skip, PTX.next, setReg, hpc0]; rfl, rfl, rfl, hf, ⟨?_, ?_, ?_, ?_, ?_⟩,
        ?_, ?_⟩
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 813) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 812) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 821) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rWarp) (by decide) (by decide))]
        exact hkl.1.1
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 813) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 812) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 821) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rParamA) (by decide) (by decide))]
        exact hkl.1.2.1
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 813) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 812) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 821) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rParamB) (by decide) (by decide))]
        exact hkl.1.2.2.1
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 813) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 812) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 821) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rFullPtr 0) (by decide) (by decide))]
        exact hkl.1.2.2.2.1
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 813) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 812) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 821) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 34) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := rQ) (k := rCp) (by decide) (by decide))]
        exact hkl.1.2.2.2.2
      · rw [show rSharedClc = 821 by decide]
        simp only [skip, PTX.next, setReg_ne (by decide : (821 : Nat) ≠ 813),
          setReg_ne (by decide : (821 : Nat) ≠ 812), setReg_eq]
      · rw [show rClcWaitAddr = 812 by decide]
        simp only [skip, PTX.next, setReg_ne (by decide : (812 : Nat) ≠ 813), setReg_eq]
    obtain ⟨t', hev, ht'⟩ := hev
    have hr := runPath_generic
      (checkCodeTable_append Cert.Paths1.path_mbarArrive_7_branch_ok
        Cert.Paths1.path_entry_98_ok) hev
    refine ⟨t', run_rtg hr, ?_, ?_⟩
    · simpa [endOfTrip, hlast] using ht'
    · simp only [endOfTrip, hlast, ↓reduceIte]
      exact ⟨hi.m, hi.n, hi.q, hi.q8, hi.cp, hi.x⟩

/-- `step_wait`: both failed poll (via `waitFailSpec`) and successful poll (block 0 via `Paths1`,
blocks 1..3 via `waitOk13Spec`, blocks 4..7 via `waitOk47Spec`). -/
private theorem step_wait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (b : Fin 8)
    (hs : d.site = .wait b) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  obtain ⟨ok, sc, rfl, ho⟩ := wait_event_step hpre b hs h hc hf
  obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hi ⊢; subst hs
  have hm : m < 16 := hi.m; have hn : n < 32 := hi.n; have hq : q < 128 := hi.q
  have hrank : (g / L.block) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases ok with
  | false =>
    have hfresh := waitFail_fresh b
    have hrun := unroll_runPath_sound (A := Prod) (L := L) (g := g)
      (spec := waitFailSpec) (P := fun r => b = r)
      (init := fun _ => PTX.next (setReg t (rWaitPred b) (.pred false)))
      (Q := fun _ t' => AtD L g ⟨.wait b, m, n, q, cp, resp, x⟩ t')
      waitFailSpec_ok
      (fun r _ hr => by
        rcases hr with rfl
        let tEnd := { skip (PTX.next (setReg t (rWaitPred b) (.pred false))) with
          pc := Ref.refPcs.loaderPc (.wait b) }
        refine ⟨tEnd, ?_, ?_⟩
        · dsimp only [waitFailSpec]
          refine execPath_step (by simp [PTX.next, setReg, h.1])
            (step_bra_guarded_false h.2.2.2.1 next_setReg_eq) ?_
          refine execPath_step (by simp [skip, PTX.next, setReg, h.1])
            (step_bra h.2.2.2.1) ?_
          rfl
        · have hkeep : ∀ k ∈ rWaitAddr b :: rWaitPar b :: kLoopKeep b, tEnd.regs k = t.regs k := by
            intro k hk
            simp only [tEnd, skip, PTX.next,
              setReg_ne (fresh_ne hfresh (r := rWaitPred b)
                (by mem_here) hk)]
          refine ⟨rfl, rfl, rfl, h.2.2.2.1, ?_⟩
          refine ⟨kLoopRegs_of_eq h.2.2.2.2.1 rfl rfl rfl rfl (fun k hk => hkeep k (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals dsimp only [kLoopKeep]; mem_here)),
            by rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]; exact h.2.2.2.2.2.1,
            by rw [hkeep _ (by mem_here)]; exact h.2.2.2.2.2.2.1,
            by rw [hkeep _ (by mem_here)]; exact h.2.2.2.2.2.2.2.1,
            fun h1 => by
              rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]
              exact h.2.2.2.2.2.2.2.2.1 h1,
            fun h1 => by
              rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]
              exact h.2.2.2.2.2.2.2.2.2.1 h1,
            fun h1 => by
              rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]
              exact h.2.2.2.2.2.2.2.2.2.2.1 h1,
            fun h2 => by
              rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]
              exact h.2.2.2.2.2.2.2.2.2.2.2.1 h2,
            fullPtrsReady_of_eq h.2.2.2.2.2.2.2.2.2.2.2.2 (fun k hk => hkeep k (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl
              all_goals dsimp only [kLoopKeep]; mem_here))⟩
      ) (List.mem_finRange b) rfl
    obtain ⟨t', hr, ht'⟩ := hrun
    exact ⟨_, t', by simp [next], run_rtg hr, ht', hi⟩
  | true =>
    by_cases hb0 : b.val = 0
    · have hb : b = 0 := Fin.ext hb0; subst hb
      have hev : ∃ t', execPath Prod L g
          (Cert.Paths1.path_mbarWait_0_branch ++ Cert.Paths1.path_entry_36)
          (PTX.next (setReg t (rWaitPred 0) (.pred true))) = some t' ∧
          AtD L g ⟨.load 0 0, m, n, q, cp, resp, x⟩ t' := by
        let t0 := { PTX.next (setReg t (rWaitPred 0) (.pred true)) with pc := 122 }
        let t1 := PTX.next (setReg t0 (rLoadK 0) (b32 (q * 2 ^ 6)))
        let t2 := PTX.next (setReg t1 659 (b32 ((g / L.block) % 2)))
        let t3 := PTX.next (setReg t2 671 (b32 ((g / L.block) % 2 * 2 ^ 8)))
        let t4 := PTX.next (setReg t3 (rLoadRow 0 0) (b32 (512 * m + (g / L.block) % 2 * 2 ^ 8)))
        let t5 := PTX.next (setReg t4 rMapA (.ptr 64 true (.param "gemm_kernel_param_0") 0))
        let t6 := PTX.next (setReg t5 (rLoadDst 0 0) (b32 (L.sharedBase + 1024)))
        have hcvta : execInstr Prod L g
            (Instr.mk none (.addr (.cvta false .param 64 rMapA (.reg rParamA)))) t4 = some t5 := by
          have hrp : t4.regs rParamA = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) := by
            simp only [t4, t3, t2, t1, t0, PTX.next,
              setReg_ne (by decide : rParamA ≠ rLoadRow 0 0),
              setReg_ne (by decide : rParamA ≠ 671),
              setReg_ne (by decide : rParamA ≠ 659),
              setReg_ne (by decide : rParamA ≠ rLoadK 0),
              setReg_ne (by decide : rParamA ≠ rWaitPred 0)]
            exact h.2.2.2.2.1.1.2.1
          apply execInstr_unguarded (show t4.fault = none from h.2.2.2.1) rfl
          rw [prod_execLocalA, PTX.execLocal_cvta (by rfl)]
          simp [execCvta, readValue, readReg, hrp, t5, bind, Except.bind, pure, Except.pure]
        refine ⟨t6, ?_, ?_⟩
        · dsimp only [Cert.Paths1.path_mbarWait_0_branch, Cert.Paths1.path_entry_34,
            Cert.Paths1.path_entry_36, List.cons_append, List.nil_append]
          refine execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
            (step_bra_guarded_true h.2.2.2.1 (next_setReg_eq' (by decide))) ?_
          refine execPath_step rfl
            (step_shl_imm h.2.2.2.1 (by
              simp only [PTX.next]
              exact h.2.2.2.2.1.2.2.2.2) (by decide) (by dsimp; omega)) ?_
          refine execPath_step (by simp [PTX.next, setReg])
            (step_mov_rank hpre h.2.2.2.1) ?_
          refine execPath_step (by simp [PTX.next, setReg])
            (step_shl_imm h.2.2.2.1 next_setReg_eq (by decide) (by dsimp; omega)) ?_
          refine execPath_step (by simp [PTX.next, setReg])
            (step_add_reg h.2.2.2.1 (by simp only [PTX.next]; exact h.2.2.2.2.1.2.1)
              next_setReg_eq (by dsimp; omega)) ?_
          refine execPath_step (by simp [PTX.next, setReg]) hcvta ?_
          refine execPath_step (by simp [t5, t4, t3, t2, t1, t0, PTX.next, setReg])
            (step_add_imm h.2.2.2.1 (by
              simp only [t5, t4, t3, t2, t1, t0, PTX.next]
              exact h.2.2.2.2.2.1) (by dsimp; omega)) ?_
          rfl
        · have hkeep0 : ∀ k ∈ [rWarp, rParamA, rParamB, rFullPtr 0, rCp, rRow0, rRow1, rColB,
              rQ, rShared 0], t6.regs k = t.regs k := by
            have hf0 : freshFrom [rWaitPred 0, rLoadK 0, 659, 671, rLoadRow 0 0, rMapA,
              rLoadDst 0 0]
                [rWarp, rParamA, rParamB, rFullPtr 0, rCp, rRow0, rRow1, rColB, rQ,
                  rShared 0] = true :=
              by decide
            intro k hk
            simp only [t6, t5, t4, t3, t2, t1, t0, PTX.next,
              setReg_ne (fresh_ne hf0 (r := rLoadDst 0 0) (by mem_here) hk),
              setReg_ne (fresh_ne hf0 (r := rMapA) (by mem_here) hk),
              setReg_ne (fresh_ne hf0 (r := rLoadRow 0 0) (by mem_here) hk),
              setReg_ne (fresh_ne hf0 (r := 671) (by mem_here) hk),
              setReg_ne (fresh_ne hf0 (r := 659) (by mem_here) hk),
              setReg_ne (fresh_ne hf0 (r := rLoadK 0) (by mem_here) hk),
              setReg_ne (fresh_ne hf0 (r := rWaitPred 0) (by mem_here) hk)]
          refine ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          refine ⟨kLoopRegs_of_eq h.2.2.2.2.1 rfl rfl rfl rfl (fun k hk => hkeep0 k (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals mem_here)),
            by rw [hkeep0 _ (by mem_here)]; exact h.2.2.2.2.2.1,
            by simp only [t6, t5, PTX.next,
              setReg_ne (by decide : rMapA ≠ rLoadDst 0 0), setReg_eq],
            by simp,
            by simp only [t6, t5, t4, t3, t2, t1, PTX.next,
                setReg_ne (by decide : rLoadK 0 ≠ rLoadDst 0 0),
                setReg_ne (by decide : rLoadK 0 ≠ rMapA),
                setReg_ne (by decide : rLoadK 0 ≠ rLoadRow 0 0),
                setReg_ne (by decide : rLoadK 0 ≠ 671),
                setReg_ne (by decide : rLoadK 0 ≠ 659), setReg_eq,
                Fin.val_zero, Nat.add_zero, show q * 2 ^ 6 = 64 * q by omega],
            by simp, ⟨by simp, by simp, by simp⟩,
            by simp only [t6, PTX.next, setReg_eq, InputRing.stageOff]; rfl,
            by simp only [t6, t5, t4, PTX.next,
                setReg_ne (by decide : rLoadRow 0 0 ≠ rLoadDst 0 0),
                setReg_ne (by decide : rLoadRow 0 0 ≠ rMapA), setReg_eq,
                loadRow, outputRow,
                show 512 * m + (g / L.block) % 2 * 2 ^ 8 =
                  512 * m + 256 * (g / L.block % 2) + 0 by omega]; rfl⟩
      obtain ⟨t', hev, ht'⟩ := hev
      have hr := runPath_generic
        (checkCodeTable_append Cert.Paths1.path_mbarWait_0_branch_ok
          Cert.Paths1.path_entry_36_ok) hev
      exact ⟨_, t', by simp [next], run_rtg hr, ht', hi.withSite _⟩
    · by_cases hb3 : b.val ≤ 3
      · let idx : Fin 3 := ⟨b.val - 1, by omega⟩
        have hb_eq : (⟨idx.val + 1, by omega⟩ : Fin 8) = b := Fin.ext (by simp [idx]; omega)
        obtain ⟨hfBase, hfK, hfRow, hfFp, hfPrev, ht12, hpcEnd⟩ := waitOk13_wf idx
        rw [hb_eq] at hfBase hfK hfRow hfFp hfPrev hpcEnd
        have hrun := unroll_runPath_sound (A := Prod) (L := L) (g := g)
          (spec := waitOk13Spec) (P := fun r => idx = r)
          (init := fun _ => PTX.next (setReg t (rWaitPred b) (.pred true)))
          (Q := fun _ t' => AtD L g ⟨.load b 0, m, n, q, cp, resp, x⟩ t')
          waitOk13Spec_ok
          (fun r _ hr => by
            rcases hr with rfl
            let wpc := Ref.refPcs.loaderPc (.wait b)
            let kSrc := if idx.val = 0 then rLoadK 0 else rLoadK 1
            let kOff : Nat := if idx.val = 0 then 64 else 64 * idx.val
            let t1 := dst0Of (shard1Instr (wpc + 4))
            let t2 := dst0Of (shard1Instr (wpc + 5))
            let fp := rFullPtr ⟨idx.val + 1, by omega⟩
            have hbv : b.val = idx.val + 1 := congrArg Fin.val hb_eq.symm
            have hkSrcVal : t.regs kSrc =
                some (b32 (if idx.val = 0 then 64 * q else 64 * (q + 1))) := by
              by_cases hi0 : idx.val = 0
              · simp only [kSrc, hi0, ↓reduceIte]
                exact h.2.2.2.2.2.2.2.2.2.2.1 (by omega)
              · simp only [kSrc, hi0, ↓reduceIte]
                exact h.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
            have hkSum : (if idx.val = 0 then 64 * q else 64 * (q + 1)) + kOff = 64 * (q + b.val)
              := by
              simp only [kOff]; split_ifs <;> omega
            have hst : InputRing.stageOff (b.val % 4) 0 ≤ 181248 := by
              unfold InputRing.stageOff; split_ifs <;> omega
            let t0 := { PTX.next (setReg t (rWaitPred b) (.pred true)) with pc := wpc + 3 }
            let t1s := PTX.next (setReg t0 (rLoadK b)
              (b32 ((if idx.val = 0 then 64 * q else 64 * (q + 1)) + kOff)))
            let t2s := PTX.next (setReg t1s t1 (b32 ((g / L.block) % 2)))
            let t3s := PTX.next (setReg t2s t2 (b32 ((g / L.block) % 2 * 2 ^ 8)))
            let t4s := PTX.next (setReg t3s (rLoadRow b 0)
              (b32 (512 * m + (g / L.block) % 2 * 2 ^ 8)))
            let t5s := PTX.next (setReg t4s fp
              (.ptr 32 false (.shared (g / L.block) (2 * (g / L.block / 2)))
                (BitVec.ofNat 64 (L.sharedBase + 8 + 8 * 0 + 8 * (idx.val + 1)))))
            let t6s := PTX.next (setReg t5s (rLoadDst b 0)
              (b32 (L.sharedBase + InputRing.stageOff (b.val % 4) 0)))
            refine ⟨t6s, ?_, ?_⟩
            · dsimp only [waitOk13Spec]; rw [hb_eq]
              refine execPath_step (by simp [PTX.next, setReg, h.1])
                (step_bra_guarded_true h.2.2.2.1 next_setReg_eq) ?_
              refine execPath_step rfl
                (step_add_imm h.2.2.2.1
                  (by rw [show (if idx.val = 0 then rLoadK 0 else rLoadK 1) = kSrc from rfl]
                      simp only [PTX.next,
                        setReg_ne (fresh_ne hfK (r := rWaitPred b) (k := kSrc)
                          (by mem_here)
                          (by dsimp only [kSrc]; mem_here))]
                      exact hkSrcVal)
                  (by dsimp; omega)) ?_
              refine execPath_step (by simp [PTX.next, setReg])
                (step_mov_rank hpre h.2.2.2.1) ?_
              refine execPath_step (by simp [PTX.next, setReg])
                (step_shl_imm h.2.2.2.1 next_setReg_eq (by decide) (by dsimp; omega)) ?_
              refine execPath_step (by simp [PTX.next, setReg])
                (step_add_reg h.2.2.2.1
                  (by simp only [PTX.next,
                        setReg_ne (fresh_ne hfBase
                            (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.wait b) + 5)))
                          (k := rRow0) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase
                            (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.wait b) + 4)))
                          (k := rRow0) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rLoadK b)
                          (k := rRow0) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rWaitPred b)
                          (k := rRow0) (by mem_here) (by mem_here))]
                      exact h.2.2.2.2.1.2.1)
                  next_setReg_eq (by dsimp; omega)) ?_
              refine execPath_step (by simp [PTX.next, setReg])
                (step_add_sharedPtr h.2.2.2.1
                  (by simp only [PTX.next,
                        setReg_ne (fresh_ne hfBase (r := rLoadRow b 0)
                          (k := rFullPtr 0) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase
                            (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.wait b) + 5)))
                          (k := rFullPtr 0) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase
                            (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.wait b) + 4)))
                          (k := rFullPtr 0) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rLoadK b)
                          (k := rFullPtr 0) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rWaitPred b)
                          (k := rFullPtr 0) (by mem_here) (by mem_here))]
                      exact h.2.2.2.2.1.1.2.2.2.1)
                  (by dsimp; omega) (by dsimp; omega)) ?_
              refine execPath_step (by simp [PTX.next, setReg])
                (step_add_imm h.2.2.2.1
                  (by simp only [PTX.next,
                        setReg_ne (fresh_ne hfBase (r := rFullPtr ⟨idx.val + 1, by omega⟩)
                          (k := rShared b) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rLoadRow b 0)
                          (k := rShared b) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase
                            (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.wait b) + 5)))
                          (k := rShared b) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase
                            (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.wait b) + 4)))
                          (k := rShared b) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rLoadK b)
                          (k := rShared b) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rWaitPred b)
                          (k := rShared b) (by mem_here) (by mem_here))]
                      exact h.2.2.2.2.2.1)
                  (by dsimp; rw [← hbv]; omega)) ?_
              simp only [execPath, t6s, t5s, t4s, t3s, t2s, t1s, t0, fp, t2, t1, wpc, kOff]
              congr 3; rw [hbv]
            · have hkeepB : ∀ k ∈ [rWarp, rParamA, rParamB, rFullPtr 0, rCp, rRow0, rRow1, rColB,
                  rQ, rMapA, rMapB, rShared b], t6s.regs k = t.regs k := by
                intro k hk
                simp only [t6s, t5s, t4s, t3s, t2s, t1s, t0, PTX.next,
                  setReg_ne (fresh_ne hfBase (r := rLoadDst b 0) (by mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := fp) (by dsimp only [fp]; mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := rLoadRow b 0) (by mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := t2) (by dsimp only [t2, wpc]; mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := t1) (by dsimp only [t1, wpc]; mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := rLoadK b) (by mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := rWaitPred b) (by mem_here) hk)]
              have hkeepPrev : ∀ k ∈ (if idx.val = 0 then []
                else if idx.val = 1 then [rFullPtr 1, rLoadK 1]
                  else [rFullPtr 1, rFullPtr 2, rLoadK 1]), t6s.regs k = t.regs k := by
                intro k hk
                simp only [t6s, t5s, t4s, t3s, t2s, t1s, t0, PTX.next,
                  setReg_ne (fresh_ne hfPrev (r := rLoadDst b 0) (by mem_here) hk),
                  setReg_ne (fresh_ne hfPrev (r := fp) (by dsimp only [fp]; mem_here) hk),
                  setReg_ne (fresh_ne hfPrev (r := rLoadRow b 0) (by mem_here) hk),
                  setReg_ne (fresh_ne hfPrev (r := t2) (by dsimp only [t2, wpc]; mem_here) hk),
                  setReg_ne (fresh_ne hfPrev (r := t1) (by dsimp only [t1, wpc]; mem_here) hk),
                  setReg_ne (fresh_ne hfPrev (r := rLoadK b) (by mem_here) hk),
                  setReg_ne (fresh_ne hfPrev (r := rWaitPred b) (by mem_here) hk)]
              refine ⟨by simp [t6s, t5s, t4s, t3s, t2s, t1s, t0, PTX.next, setReg]; omega,
                h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
              refine ⟨kLoopRegs_of_eq h.2.2.2.2.1 rfl rfl rfl rfl (fun k hk => hkeepB k (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals mem_here)),
                by rw [hkeepB _ (by mem_here)]; exact h.2.2.2.2.2.1,
                by rw [hkeepB _ (by mem_here)]; exact h.2.2.2.2.2.2.2.2.1 (by omega),
                fun _ => by rw [hkeepB _ (by mem_here)]; exact h.2.2.2.2.2.2.2.2.2.1 (by omega),
                ?_, ?_, ?_, ?_, ?_⟩
              · simp only [t6s, t5s, t4s, t3s, t2s, t1s, PTX.next,
                  setReg_ne (fresh_ne hfK (r := rLoadDst b 0)
                    (k := rLoadK b) (by mem_here) (by mem_here)),
                  setReg_ne (fresh_ne hfK (r := fp)
                    (k := rLoadK b) (by dsimp only [fp]; mem_here) (by mem_here)),
                  setReg_ne (fresh_ne hfK (r := rLoadRow b 0)
                    (k := rLoadK b) (by mem_here) (by mem_here)),
                  setReg_ne (fresh_ne hfK (r := t2)
                    (k := rLoadK b) (by dsimp only [t2, wpc]; mem_here) (by mem_here)),
                  setReg_ne (fresh_ne hfK (r := t1)
                    (k := rLoadK b)
                      (by dsimp only [t1, wpc]; mem_here) (by mem_here)), setReg_eq, hkSum]
              · intro hb2
                have hne0 : idx.val ≠ 0 := by omega
                have hmem : rLoadK 1 ∈ (if idx.val = 0 then []
                  else if idx.val = 1 then [rFullPtr 1, rLoadK 1]
                    else [rFullPtr 1, rFullPtr 2, rLoadK 1]) := by
                  simp only [hne0, ↓reduceIte]; split_ifs <;> simp
                rw [hkeepPrev _ hmem]
                exact h.2.2.2.2.2.2.2.2.2.2.2.1 hb2
              · have hfpNew : t6s.regs fp = some (fullPtr L g (idx.val + 1)) := by
                  simp only [t6s, t5s, PTX.next,
                    setReg_ne (fresh_ne hfFp (r := rLoadDst b 0) (k := fp)
                      (by mem_here)
                      (by dsimp only [fp]; mem_here)),
                    setReg_eq, fullPtr, Nat.mul_zero, Nat.add_zero]
                refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
                · by_cases hi0 : idx.val = 0
                  · have : fp = rFullPtr 1 := by simp [fp, hi0]
                    rw [← this, hfpNew, hi0]
                  · have hmem : rFullPtr 1 ∈ (if idx.val = 0 then []
                    else if idx.val = 1 then [rFullPtr 1, rLoadK 1]
                        else [rFullPtr 1, rFullPtr 2, rLoadK 1]) := by
                      simp only [hi0, ↓reduceIte]; split_ifs <;> mem_here
                    rw [hkeepPrev _ hmem]
                    exact h.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
                · by_cases hi1 : idx.val = 1
                  · have : fp = rFullPtr 2 := by simp [fp, hi1]
                    rw [← this, hfpNew, hi1]
                  · have hi2 : idx.val = 2 := by omega
                    have hmem : rFullPtr 2 ∈ (if idx.val = 0 then []
                      else if idx.val = 1 then [rFullPtr 1, rLoadK 1]
                        else [rFullPtr 1, rFullPtr 2, rLoadK 1]) := by
                      simp only [hi2, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide,
                        ↓reduceIte,
                        List.mem_cons, eq_self, true_or, or_true]
                    rw [hkeepPrev _ hmem]
                    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
                · have hi2 : idx.val = 2 := by omega
                  have : fp = rFullPtr 3 := by simp [fp, hi2]
                  rw [← this, hfpNew, hi2]
              · simp only [t6s, PTX.next, setReg_eq, Fin.val_zero]
              · simp only [t6s, t5s, t4s, PTX.next,
                  setReg_ne (fresh_ne hfRow (r := rLoadDst b 0) (k := rLoadRow b 0)
                    (by mem_here)
                    (by mem_here)),
                  setReg_ne (fresh_ne hfRow (r := fp) (k := rLoadRow b 0)
                    (by dsimp only [fp]; mem_here)
                    (by mem_here)), setReg_eq,
                  loadRow, outputRow, Fin.val_zero,
                  show 512 * m + (g / L.block) % 2 * 2 ^ 8 =
                    512 * m + 256 * (g / L.block % 2) + 0 by omega]
                rfl
          ) (List.mem_finRange idx) rfl
        obtain ⟨t', hr, ht'⟩ := hrun
        exact ⟨_, t', by simp [next], run_rtg hr, ht', hi.withSite _⟩
      · -- b ∈ {4, 5, 6, 7} via `waitOk47Spec`
        let idx : Fin 4 := ⟨b.val - 4, by omega⟩
        have hb_eq : (⟨idx.val + 4, by omega⟩ : Fin 8) = b := Fin.ext (by simp [idx]; omega)
        obtain ⟨hfBase, hfK, hfRow, hpcEnd⟩ := waitOk47_wf idx
        rw [hb_eq] at hfBase hfK hfRow hpcEnd
        have hrun := unroll_runPath_sound (A := Prod) (L := L) (g := g)
          (spec := waitOk47Spec) (P := fun r => idx = r)
          (init := fun _ => PTX.next (setReg t (rWaitPred b) (.pred true)))
          (Q := fun _ t' => AtD L g ⟨.load b 0, m, n, q, cp, resp, x⟩ t')
          waitOk47Spec_ok
          (fun r _ hr => by
            rcases hr with rfl
            let wpc := Ref.refPcs.loaderPc (.wait b)
            let kOff : Nat := 64 * (idx.val + 3)
            let t1 := dst0Of (shard1Instr (wpc + 4))
            let t2 := dst0Of (shard1Instr (wpc + 5))
            have hbv : b.val = idx.val + 4 := congrArg Fin.val hb_eq.symm
            have hkSum : 64 * (q + 1) + kOff = 64 * (q + b.val) := by
              simp only [kOff]; omega
            have hst : InputRing.stageOff (b.val % 4) 0 ≤ 181248 := by
              unfold InputRing.stageOff; split_ifs <;> omega
            let t0 := { PTX.next (setReg t (rWaitPred b) (.pred true)) with pc := wpc + 3 }
            let t1s := PTX.next (setReg t0 (rLoadK b) (b32 (64 * (q + 1) + kOff)))
            let t2s := PTX.next (setReg t1s t1 (b32 ((g / L.block) % 2)))
            let t3s := PTX.next (setReg t2s t2 (b32 ((g / L.block) % 2 * 2 ^ 8)))
            let t4s := PTX.next (setReg t3s (rLoadRow b 0)
              (b32 (512 * m + (g / L.block) % 2 * 2 ^ 8)))
            let t5s := PTX.next (setReg t4s (rLoadDst b 0)
              (b32 (L.sharedBase + InputRing.stageOff (b.val % 4) 0)))
            refine ⟨t5s, ?_, ?_⟩
            · dsimp only [waitOk47Spec]; rw [hb_eq]
              refine execPath_step (by simp [PTX.next, setReg, h.1])
                (step_bra_guarded_true h.2.2.2.1 next_setReg_eq) ?_
              refine execPath_step rfl
                (step_add_imm h.2.2.2.1
                  (by simp only [PTX.next,
                        setReg_ne (fresh_ne hfBase (r := rWaitPred b) (k := rLoadK 1)
                          (by mem_here)
                          (by mem_here))]
                      exact h.2.2.2.2.2.2.2.2.2.2.2.1 (by omega))
                  (by dsimp; omega)) ?_
              refine execPath_step (by simp [PTX.next, setReg])
                (step_mov_rank hpre h.2.2.2.1) ?_
              refine execPath_step (by simp [PTX.next, setReg])
                (step_shl_imm h.2.2.2.1 next_setReg_eq (by decide) (by dsimp; omega)) ?_
              refine execPath_step (by simp [PTX.next, setReg])
                (step_add_reg h.2.2.2.1
                  (by simp only [PTX.next,
                        setReg_ne (fresh_ne hfBase
                            (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.wait b) + 5)))
                          (k := rRow0) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase
                            (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.wait b) + 4)))
                          (k := rRow0) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rLoadK b)
                          (k := rRow0) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rWaitPred b)
                          (k := rRow0) (by mem_here) (by mem_here))]
                      exact h.2.2.2.2.1.2.1)
                  next_setReg_eq (by dsimp; omega)) ?_
              refine execPath_step (by simp [PTX.next, setReg])
                (step_add_imm h.2.2.2.1
                  (by simp only [PTX.next,
                        setReg_ne (fresh_ne hfBase (r := rLoadRow b 0)
                          (k := rShared b) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase
                            (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.wait b) + 5)))
                          (k := rShared b) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase
                            (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.wait b) + 4)))
                          (k := rShared b) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rLoadK b)
                          (k := rShared b) (by mem_here) (by mem_here)),
                        setReg_ne (fresh_ne hfBase (r := rWaitPred b)
                          (k := rShared b) (by mem_here) (by mem_here))]
                      exact h.2.2.2.2.2.1)
                  (by dsimp; rw [← hbv]; omega)) ?_
              dsimp only [t5s, t4s, t3s, t2s, t1s, t0, t2, t1, wpc, kOff]
              rw [← hbv]; rfl
            · have hkeepB : ∀ k ∈ [rWarp, rParamA, rParamB, rFullPtr 0, rFullPtr 1, rFullPtr 2,
                  rFullPtr 3, rCp, rRow0, rRow1, rColB, rQ, rMapA, rMapB, rLoadK 1, rShared b],
                  t5s.regs k = t.regs k := by
                intro k hk
                simp only [t5s, t4s, t3s, t2s, t1s, t0, PTX.next,
                  setReg_ne (fresh_ne hfBase (r := rLoadDst b 0) (by mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := rLoadRow b 0) (by mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := t2) (by dsimp only [t2, wpc]; mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := t1) (by dsimp only [t1, wpc]; mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := rLoadK b) (by mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := rWaitPred b) (by mem_here) hk)]
              refine ⟨by simp [t5s, t4s, t3s, t2s, t1s, t0, PTX.next, setReg]; omega,
                h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
              refine ⟨kLoopRegs_of_eq h.2.2.2.2.1 rfl rfl rfl rfl (fun k hk => hkeepB k (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals mem_here)),
                by rw [hkeepB _ (by mem_here)]; exact h.2.2.2.2.2.1,
                by rw [hkeepB _ (by mem_here)]; exact h.2.2.2.2.2.2.2.2.1 (by omega),
                fun _ => by rw [hkeepB _ (by mem_here)]; exact h.2.2.2.2.2.2.2.2.2.1 (by omega),
                ?_,
                fun _ => by rw [hkeepB _ (by mem_here)]; exact h.2.2.2.2.2.2.2.2.2.2.2.1 (by omega),
                ?_,
                by simp only [t5s, PTX.next, setReg_eq, Fin.val_zero], ?_⟩
              · simp only [t5s, t4s, t3s, t2s, t1s, PTX.next,
                  setReg_ne (fresh_ne hfK (r := rLoadDst b 0)
                    (k := rLoadK b) (by mem_here) (by mem_here)),
                  setReg_ne (fresh_ne hfK (r := rLoadRow b 0)
                    (k := rLoadK b) (by mem_here) (by mem_here)),
                  setReg_ne (fresh_ne hfK (r := t2)
                    (k := rLoadK b) (by dsimp only [t2, wpc]; mem_here) (by mem_here)),
                  setReg_ne (fresh_ne hfK (r := t1)
                    (k := rLoadK b)
                      (by dsimp only [t1, wpc]; mem_here) (by mem_here)), setReg_eq, hkSum]
              · have hfp3 : FullPtrsReady L g b.val t :=
                  ⟨fun _ => h.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega),
                   fun _ => h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega),
                   fun _ => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega)⟩
                exact fullPtrsReady_of_eq hfp3 (fun k hk => hkeepB k (by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                  rcases hk with rfl | rfl | rfl
                  all_goals mem_here))
              · simp only [t5s, t4s, PTX.next,
                  setReg_ne (fresh_ne hfRow (r := rLoadDst b 0) (k := rLoadRow b 0)
                    (by mem_here)
                    (by mem_here)), setReg_eq,
                  loadRow, outputRow, Fin.val_zero,
                  show 512 * m + (g / L.block) % 2 * 2 ^ 8 =
                    512 * m + 256 * (g / L.block % 2) + 0 by omega]
                rfl
          ) (List.mem_finRange idx) rfl
        obtain ⟨t', hr, ht'⟩ := hrun
        exact ⟨_, t', by simp [next], run_rtg hr, ht', hi.withSite _⟩

/-- `step_load`: all 24 loads via `load01Spec`, `load12Spec`, `load2BranchSpec`, `load2ArriveSpec`,
plus `afterBlock_lt` / `trip_end`. -/
private theorem step_load {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (b : Fin 8) (j : Fin 3) (hs : d.site = .load b j) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  obtain ⟨_, _, _, _, -, ho, -, -, -, -⟩ := load_event_step hpre hg hi b j hs h hc hf
  obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hi ⊢; subst hs
  have hm : m < 16 := hi.m; have hn : n < 32 := hi.n; have hq : q < 128 := hi.q
  have hrank : (g / L.block) % 2 < 2 := Nat.mod_lt _ (by decide)
  match j with
  | ⟨0, _⟩ =>
    obtain ⟨hfBase, hRowDst, hpcEnd⟩ := load01_wf b
    have hrun := unroll_runPath_sound (A := Prod) (L := L) (g := g)
      (spec := load01Spec) (P := fun r => b = r) (init := fun _ => PTX.next t)
      (Q := fun _ t' => AtD L g ⟨.load b 1, m, n, q, cp, resp, x⟩ t')
      load01Spec_ok
      (fun r _ hr => by
        rcases hr with rfl
        let pc := Ref.refPcs.loaderPc (.load b 0)
        let t1 := dst0Of (shard1Instr (pc + 1))
        let t2 := dst0Of (shard1Instr (pc + 2))
        have hst : InputRing.stageOff (b.val % 4) 1 ≤ 181248 := by
          unfold InputRing.stageOff; split_ifs <;> omega
        let t1s := PTX.next (setReg (PTX.next t) t1 (b32 ((g / L.block) % 2)))
        let t2s := PTX.next (setReg t1s t2 (b32 ((g / L.block) % 2 * 2 ^ 8)))
        let t3s := PTX.next (setReg t2s (rLoadRow b 1)
          (b32 (512 * m + 128 + (g / L.block) % 2 * 2 ^ 8)))
        let t4s := PTX.next (setReg t3s (rLoadDst b 1)
          (b32 (L.sharedBase + InputRing.stageOff (b.val % 4) 1)))
        refine ⟨t4s, ?_, ?_⟩
        · dsimp only [load01Spec]
          refine execPath_step (by simp [PTX.next, h.1]) (step_mov_rank hpre h.2.2.2.1) ?_
          refine execPath_step (by simp [PTX.next, setReg, h.1])
            (step_shl_imm h.2.2.2.1 next_setReg_eq (by decide) (by dsimp; omega)) ?_
          refine execPath_step (by simp [PTX.next, setReg, h.1])
            (step_add_reg h.2.2.2.1
              (by simp only [PTX.next,
                    setReg_ne (fresh_ne hfBase
                      (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.load b 0) + 2)))
                      (k := rRow1) (by mem_here) (by dsimp only [kLoopKeep]; mem_here)),
                    setReg_ne (fresh_ne hfBase
                      (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.load b 0) + 1)))
                      (k := rRow1) (by mem_here) (by dsimp only [kLoopKeep]; mem_here))]
                  exact h.2.2.2.2.1.2.2.1)
              next_setReg_eq (by dsimp; omega)) ?_
          refine execPath_step (by simp [PTX.next, setReg, h.1])
            (step_add_imm h.2.2.2.1
              (by simp only [PTX.next,
                    setReg_ne (fresh_ne hfBase (r := rLoadRow b 1)
                      (k := rShared b) (by mem_here) (by dsimp only [kLoopKeep]; mem_here)),
                    setReg_ne (fresh_ne hfBase
                        (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.load b 0) + 2)))
                      (k := rShared b) (by mem_here) (by dsimp only [kLoopKeep]; mem_here)),
                    setReg_ne (fresh_ne hfBase
                        (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.load b 0) + 1)))
                      (k := rShared b) (by mem_here) (by dsimp only [kLoopKeep]; mem_here))]
                  exact h.2.2.2.2.2.1)
              (by dsimp; omega)) ?_
          simp only [execPath, t4s, t3s, t2s, t1s, t2, t1, pc]
        · have hkeep : ∀ k ∈ kLoopKeep b, t4s.regs k = t.regs k := by
            intro k hk
            simp only [t4s, t3s, t2s, t1s, PTX.next,
              setReg_ne (fresh_ne hfBase (r := rLoadDst b 1) (by mem_here) hk),
              setReg_ne (fresh_ne hfBase (r := rLoadRow b 1) (by mem_here) hk),
              setReg_ne (fresh_ne hfBase (r := t2) (by dsimp only [t2, pc]; mem_here) hk),
              setReg_ne (fresh_ne hfBase (r := t1) (by dsimp only [t1, pc]; mem_here) hk)]
          refine ⟨by simp [t4s, t3s, t2s, t1s, PTX.next, setReg, h.1]; omega,
            h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          refine ⟨kLoopRegs_of_eq h.2.2.2.2.1 rfl rfl rfl rfl (fun k hk => hkeep k (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals dsimp only [kLoopKeep]; mem_here)),
            by rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]; exact h.2.2.2.2.2.1,
            by rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]; exact h.2.2.2.2.2.2.1,
            fun h1 => by
              rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]
              exact h.2.2.2.2.2.2.2.1 (by rcases h1 with h1 | h1; exact .inl h1; omega),
            by rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]; exact h.2.2.2.2.2.2.2.2.1,
            fun h2 => by
              rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]
              exact h.2.2.2.2.2.2.2.2.2.1 h2,
            fullPtrsReady_of_eq h.2.2.2.2.2.2.2.2.2.2.1 (fun k hk => hkeep k (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl
              all_goals dsimp only [kLoopKeep]; mem_here)),
            by simp only [t4s, PTX.next, setReg_eq, Fin.val_one], ?_⟩
          simp only [t4s, t3s, PTX.next, setReg_ne hRowDst, setReg_eq, loadRow, outputRow,
            show 512 * m + 128 + (g / L.block) % 2 * 2 ^ 8 =
              512 * m + 256 * (g / L.block % 2) + 128 * 1 + 0 by omega]
          rfl
      ) (List.mem_finRange b) rfl
    obtain ⟨t', hr, ht'⟩ := hrun
    exact ⟨_, t', by simp [next], run_rtg hr, ht', hi.withSite _⟩
  | ⟨1, _⟩ =>
    by_cases hb0 : b.val = 0
    · have hb : b = 0 := Fin.ext hb0; subst hb
      have hev : ∃ t', execPath Prod L g Cert.Paths1.path_bulkCopy_1_to_bulkCopy_2 (PTX.next t) =
          some t' ∧ AtD L g ⟨.load 0 2, m, n, q, cp, resp, x⟩ t' := by
        let t1s := PTX.next (setReg (PTX.next t) 666 (b32 ((g / L.block) % 2)))
        let t2s := PTX.next (setReg t1s 673 (b32 ((g / L.block) % 2 * 2 ^ 7)))
        let t3s := PTX.next (setReg t2s (rLoadRow 0 2) (b32 (256 * n + (g / L.block) % 2 * 2 ^ 7)))
        let t4s := PTX.next (setReg t3s rMapB (.ptr 64 true (.param "gemm_kernel_param_1") 0))
        let t5s := PTX.next (setReg t4s (rLoadDst 0 2) (b32 (L.sharedBase + 132096)))
        have hcvta : execInstr Prod L g
            (Instr.mk none (.addr (.cvta false .param 64 rMapB (.reg rParamB)))) t3s = some t4s
              := by
          have hrp : t3s.regs rParamB = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) := by
            simp only [t3s, t2s, t1s, PTX.next,
              setReg_ne (by decide : rParamB ≠ rLoadRow 0 2),
              setReg_ne (by decide : rParamB ≠ 673), setReg_ne (by decide : rParamB ≠ 666)]
            exact h.2.2.2.2.1.1.2.2.1
          apply execInstr_unguarded (show t3s.fault = none from h.2.2.2.1) rfl
          rw [prod_execLocalA, PTX.execLocal_cvta (by rfl)]
          simp [execCvta, readValue, readReg, hrp, t4s, bind, Except.bind, pure, Except.pure]
        refine ⟨t5s, ?_, ?_⟩
        · dsimp only [Cert.Paths1.path_bulkCopy_1_to_bulkCopy_2, Cert.Paths1.path_entry_38]
          refine execPath_step (by simp [PTX.next, h.1]; rfl) (step_mov_rank hpre h.2.2.2.1) ?_
          refine execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
            (step_shl_imm h.2.2.2.1 next_setReg_eq (by decide) (by dsimp; omega)) ?_
          refine execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
            (step_add_reg h.2.2.2.1 (by simp only [PTX.next]; exact h.2.2.2.2.1.2.2.2.1)
              next_setReg_eq (by dsimp; omega)) ?_
          refine execPath_step (by simp [PTX.next, setReg, h.1]; rfl) hcvta ?_
          refine execPath_step (by simp [t4s, t3s, t2s, t1s, PTX.next, setReg, h.1]; rfl)
            (step_add_imm h.2.2.2.1 (by
              simp only [t4s, t3s, t2s, t1s, PTX.next]
              exact h.2.2.2.2.2.1) (by dsimp; omega)) ?_
          rfl
        · have hkeep0 : ∀ k ∈ [rWarp, rParamA, rParamB, rFullPtr 0, rCp, rRow0, rRow1, rColB,
              rQ, rShared 0, rMapA, rLoadK 0], t5s.regs k = t.regs k := by
            have hf0 : freshFrom [666, 673, rLoadRow 0 2, rMapB, rLoadDst 0 2]
                [rWarp, rParamA, rParamB, rFullPtr 0, rCp, rRow0, rRow1, rColB, rQ,
                 rShared 0, rMapA, rLoadK 0] = true := by decide
            intro k hk
            simp only [t5s, t4s, t3s, t2s, t1s, PTX.next,
              setReg_ne (fresh_ne hf0 (r := rLoadDst 0 2) (by mem_here) hk),
              setReg_ne (fresh_ne hf0 (r := rMapB) (by mem_here) hk),
              setReg_ne (fresh_ne hf0 (r := rLoadRow 0 2) (by mem_here) hk),
              setReg_ne (fresh_ne hf0 (r := 673) (by mem_here) hk),
              setReg_ne (fresh_ne hf0 (r := 666) (by mem_here) hk)]
          refine ⟨by simp [t5s, t4s, t3s, t2s, t1s, PTX.next, setReg, h.1]; rfl,
            h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          refine ⟨kLoopRegs_of_eq h.2.2.2.2.1 rfl rfl rfl rfl (fun k hk => hkeep0 k (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals mem_here)),
            by rw [hkeep0 _ (by mem_here)]; exact h.2.2.2.2.2.1,
            by rw [hkeep0 _ (by mem_here)]; exact h.2.2.2.2.2.2.1,
            fun _ => by simp only [t5s, t4s, PTX.next,
              setReg_ne (by decide : rMapB ≠ rLoadDst 0 2), setReg_eq],
            by rw [hkeep0 _ (by mem_here)]; exact h.2.2.2.2.2.2.2.2.1,
            by simp, ⟨by simp, by simp, by simp⟩,
            by simp only [t5s, PTX.next, setReg_eq, InputRing.stageOff]; rfl,
            by simp only [t5s, t4s, t3s, PTX.next,
                setReg_ne (by decide : rLoadRow 0 2 ≠ rLoadDst 0 2),
                setReg_ne (by decide : rLoadRow 0 2 ≠ rMapB), setReg_eq, loadRow,
                show 256 * n + (g / L.block) % 2 * 2 ^ 7 =
                  256 * n + 128 * (g / L.block % 2) by omega]; rfl⟩
      obtain ⟨t', hev, ht'⟩ := hev
      exact ⟨_, t', by simp [next],
        run_rtg (runPath_generic Cert.Paths1.path_bulkCopy_1_to_bulkCopy_2_ok hev), ht',
          hi.withSite _⟩
    · let idx : Fin 7 := ⟨b.val - 1, by omega⟩
      have hb_eq : (⟨idx.val + 1, by omega⟩ : Fin 8) = b := Fin.ext (by simp [idx]; omega)
      obtain ⟨hfBase, hRowDst, hpcEnd⟩ := load12_wf idx
      simp only [hb_eq] at hfBase hRowDst hpcEnd
      have hrun := unroll_runPath_sound (A := Prod) (L := L) (g := g)
        (spec := load12Spec) (P := fun r => idx = r) (init := fun _ => PTX.next t)
        (Q := fun _ t' => AtD L g ⟨.load b 2, m, n, q, cp, resp, x⟩ t')
        load12Spec_ok
        (fun r _ hr => by
          rcases hr with rfl
          have hbv : b.val = idx.val + 1 := congrArg Fin.val hb_eq.symm
          let pc := Ref.refPcs.loaderPc (.load b 1)
          let t1 := dst0Of (shard1Instr (pc + 1))
          let t2 := dst0Of (shard1Instr (pc + 2))
          have hst : InputRing.stageOff (b.val % 4) 2 ≤ 181248 := by
            unfold InputRing.stageOff; split_ifs <;> omega
          let t1s := PTX.next (setReg (PTX.next t) t1 (b32 ((g / L.block) % 2)))
          let t2s := PTX.next (setReg t1s t2 (b32 ((g / L.block) % 2 * 2 ^ 7)))
          let t3s := PTX.next (setReg t2s (rLoadRow b 2)
            (b32 (256 * n + (g / L.block) % 2 * 2 ^ 7)))
          let t4s := PTX.next (setReg t3s (rLoadDst b 2)
            (b32 (L.sharedBase + InputRing.stageOff (b.val % 4) 2)))
          refine ⟨t4s, ?_, ?_⟩
          · dsimp only [load12Spec]; rw [hb_eq]
            refine execPath_step (by simp [PTX.next, h.1]) (step_mov_rank hpre h.2.2.2.1) ?_
            refine execPath_step (by simp [PTX.next, setReg, h.1])
              (step_shl_imm h.2.2.2.1 next_setReg_eq (by decide) (by dsimp; omega)) ?_
            refine execPath_step (by simp [PTX.next, setReg, h.1])
              (step_add_reg h.2.2.2.1
                (by simp only [PTX.next,
                      setReg_ne (fresh_ne hfBase
                        (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.load b 1) + 2)))
                        (k := rColB) (by mem_here) (by dsimp only [kLoopKeep]; mem_here)),
                      setReg_ne (fresh_ne hfBase
                        (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.load b 1) + 1)))
                        (k := rColB) (by mem_here) (by dsimp only [kLoopKeep]; mem_here))]
                    exact h.2.2.2.2.1.2.2.2.1)
                next_setReg_eq (by dsimp; omega)) ?_
            refine execPath_step (by simp [PTX.next, setReg, h.1])
              (step_add_imm h.2.2.2.1
                (by simp only [PTX.next,
                      setReg_ne (fresh_ne hfBase (r := rLoadRow b 2)
                        (k := rShared b) (by mem_here) (by dsimp only [kLoopKeep]; mem_here)),
                      setReg_ne (fresh_ne hfBase
                          (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.load b 1) + 2)))
                        (k := rShared b) (by mem_here) (by dsimp only [kLoopKeep]; mem_here)),
                      setReg_ne (fresh_ne hfBase
                          (r := dst0Of (shard1Instr (Ref.refPcs.loaderPc (.load b 1) + 1)))
                        (k := rShared b) (by mem_here) (by dsimp only [kLoopKeep]; mem_here))]
                    exact h.2.2.2.2.2.1)
                (by dsimp; rw [← hbv]; omega)) ?_
            have hst' : InputRing.stageOff ((idx.val + 1) % 4) 2 =
                InputRing.stageOff (b.val % 4) 2 := by rw [← hbv]
            simp only [execPath, t4s, t3s, t2s, t1s, t2, t1, pc, hst']
          · have hkeep : ∀ k ∈ kLoopKeep b, t4s.regs k = t.regs k := by
              intro k hk
              simp only [t4s, t3s, t2s, t1s, PTX.next,
                setReg_ne (fresh_ne hfBase (r := rLoadDst b 2) (by mem_here) hk),
                setReg_ne (fresh_ne hfBase (r := rLoadRow b 2) (by mem_here) hk),
                setReg_ne (fresh_ne hfBase (r := t2) (by dsimp only [t2, pc]; mem_here) hk),
                setReg_ne (fresh_ne hfBase (r := t1) (by dsimp only [t1, pc]; mem_here) hk)]
            refine ⟨by simp [t4s, t3s, t2s, t1s, PTX.next, setReg, h.1]; omega,
              h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
            refine ⟨kLoopRegs_of_eq h.2.2.2.2.1 rfl rfl rfl rfl (fun k hk => hkeep k (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                all_goals dsimp only [kLoopKeep]; mem_here)),
              by rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]; exact h.2.2.2.2.2.1,
              by rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]; exact h.2.2.2.2.2.2.1,
              fun _ => by
                rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]
                exact h.2.2.2.2.2.2.2.1 (.inl (by omega)),
              by rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]; exact h.2.2.2.2.2.2.2.2.1,
              fun h2 => by
                rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]
                exact h.2.2.2.2.2.2.2.2.2.1 h2,
              fullPtrsReady_of_eq h.2.2.2.2.2.2.2.2.2.2.1 (fun k hk => hkeep k (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl | rfl
                all_goals dsimp only [kLoopKeep]; mem_here)),
              by simp only [t4s, PTX.next, setReg_eq, Fin.val_two], ?_⟩
            simp only [t4s, t3s, PTX.next, setReg_ne hRowDst, setReg_eq, loadRow,
              show 256 * n + (g / L.block) % 2 * 2 ^ 7 = 256 * n + 128 * (g / L.block % 2) by omega]
            rfl
        ) (List.mem_finRange idx) rfl
      obtain ⟨t', hr, ht'⟩ := hrun
      exact ⟨_, t', by simp [next], run_rtg hr, ht', hi.withSite _⟩
  | ⟨2, _⟩ =>
    obtain ⟨hfBase, hpcFall, hpcArr⟩ := load2_wf b
    by_cases hlead : (g / L.block) % 2 = 0
    · have hbr := unroll_runPath_sound (A := Prod) (L := L) (g := g)
        (spec := load2BranchSpec) (P := fun r => b = r) (init := fun _ => PTX.next t)
        (Q := fun _ t1 => t1.pc = Ref.refPcs.loaderPc (.arrive b) - 1 ∧ t1.sub = 0 ∧
          t1.acc = [] ∧ t1.fault = none ∧ ∀ k ∈ kLoopKeep b, t1.regs k = t.regs k)
        load2BranchSpec_ok
        (fun r _ hr => by
          rcases hr with rfl
          let pc := Ref.refPcs.loaderPc (.load b 2)
          let t1 := dst0Of (shard1Instr (pc + 1))
          let tp := dst0Of (shard1Instr (pc + 2))
          let t1s := PTX.next (setReg (PTX.next t) t1 (b32 ((g / L.block) % 2)))
          let t2s := PTX.next (setReg t1s tp (.pred (decide ((g / L.block) % 2 ≠ 0))))
          refine ⟨skip t2s, ?_, ?_⟩
          · dsimp only [load2BranchSpec]
            refine execPath_step (by simp [PTX.next, h.1]) (step_mov_rank hpre h.2.2.2.1) ?_
            refine execPath_step (by simp [PTX.next, setReg, h.1])
              (step_setp_ne_zero h.2.2.2.1 next_setReg_eq (by dsimp; omega)) ?_
            refine execPath_step (by simp [PTX.next, setReg, h.1])
              (step_bra_guarded_false h.2.2.2.1 (by simp only [PTX.next, setReg_eq, hlead]; rfl)) ?_
            simp only [execPath, t2s, t1s, tp, t1, pc]
          · refine ⟨by simp [t2s, t1s, skip, PTX.next, setReg, h.1]; omega, rfl, rfl, h.2.2.2.1,
              fun k hk => by
                simp only [t2s, t1s, skip, PTX.next,
                  setReg_ne (fresh_ne hfBase (r := tp) (by dsimp only [tp, pc]; mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := t1) (by dsimp only [t1, pc]; mem_here) hk)]⟩
        ) (List.mem_finRange b) rfl
      obtain ⟨t1, hr1, ht1pc, ht1sub, ht1acc, ht1f, ht1regs⟩ := hbr
      have harr := unroll_runPath_sound (A := Prod) (L := L) (g := g)
        (spec := load2ArriveSpec) (P := fun r => b = r) (init := fun _ => t1)
        (Q := fun _ t2 => AtD L g ⟨.arrive b, m, n, q, cp, resp, x⟩ t2)
        load2ArriveSpec_ok
        (fun r _ hr => by
          rcases hr with rfl
          let t2s := PTX.next (setReg t1 (rArriveTx b) (b32 98304))
          refine ⟨t2s, ?_, ?_⟩
          · dsimp only [load2ArriveSpec]
            refine execPath_step ht1pc (step_mov_imm ht1f (by decide)) ?_
            rfl
          · have hkeep : ∀ k ∈ kLoopKeep b, t2s.regs k = t.regs k := by
              intro k hk
              simp only [t2s, PTX.next, setReg_ne (fresh_ne hfBase (r := rArriveTx b)
                (by mem_here) hk)]
              exact ht1regs k hk
            refine ⟨by simp [t2s, PTX.next, setReg, ht1pc, hpcArr], ht1sub, ht1acc, ht1f, ?_⟩
            refine ⟨kLoopRegs_of_eq h.2.2.2.2.1 rfl rfl rfl rfl (fun k hk => hkeep k (by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                all_goals dsimp only [kLoopKeep]; mem_here)),
              by rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]; exact h.2.2.2.2.2.2.1,
              by
                rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]
                exact h.2.2.2.2.2.2.2.1 (.inr rfl),
              fun hb0 => by
                rw [hkeep _ (by dsimp only [kLoopKeep]; mem_here)]
                have : b = 0 := Fin.ext hb0; subst this
                simpa using h.2.2.2.2.2.2.2.2.1,
              fun hb1 => by
                rw [hkeep _ (by simp [kLoopKeep])]
                by_cases hb1' : b.val = 1
                · have : b = 1 := Fin.ext hb1'; subst this
                  exact h.2.2.2.2.2.2.2.2.1
                · exact h.2.2.2.2.2.2.2.2.2.1 (by omega),
              fullPtrsReady_of_eq h.2.2.2.2.2.2.2.2.2.2.1 (fun k hk => hkeep k (by
                simp only [kLoopKeep, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; tauto)),
              by simp only [t2s, PTX.next, setReg_eq]⟩
        ) (List.mem_finRange b) rfl
      obtain ⟨t2, hr2, ht2⟩ := harr
      exact ⟨_, t2, by simp [next, leader, hlead], (run_rtg hr1).trans (run_rtg hr2), ht2,
        hi.withSite _⟩
    · -- non-leader: jump to `arrivePc b + 1`
      have hbr := unroll_runPath_sound (A := Prod) (L := L) (g := g)
        (spec := load2BranchSpec) (P := fun r => b = r) (init := fun _ => PTX.next t)
        (Q := fun _ t1 => t1.pc = Ref.refPcs.loaderPc (.arrive b) + 1 ∧ t1.sub = 0 ∧
          t1.acc = [] ∧ t1.fault = none ∧ ∀ k ∈ kLoopKeep b, t1.regs k = t.regs k)
        load2BranchSpec_ok
        (fun r _ hr => by
          rcases hr with rfl
          let pc := Ref.refPcs.loaderPc (.load b 2)
          let t1 := dst0Of (shard1Instr (pc + 1))
          let tp := dst0Of (shard1Instr (pc + 2))
          let t1s := PTX.next (setReg (PTX.next t) t1 (b32 ((g / L.block) % 2)))
          let t2s := PTX.next (setReg t1s tp (.pred (decide ((g / L.block) % 2 ≠ 0))))
          refine ⟨{ t2s with pc := Ref.refPcs.loaderPc (.arrive b) + 1 }, ?_, ?_⟩
          · dsimp only [load2BranchSpec]
            refine execPath_step (by simp [PTX.next, h.1]) (step_mov_rank hpre h.2.2.2.1) ?_
            refine execPath_step (by simp [PTX.next, setReg, h.1])
              (step_setp_ne_zero h.2.2.2.1 next_setReg_eq (by dsimp; omega)) ?_
            refine execPath_step (by simp [PTX.next, setReg, h.1])
              (step_bra_guarded_true h.2.2.2.1
                (by simp only [PTX.next, setReg_eq]; simp [hlead])) ?_
            simp only [execPath, t2s, t1s, tp, t1, pc]
          · refine ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1,
              fun k hk => by
                simp only [t2s, t1s, PTX.next,
                  setReg_ne (fresh_ne hfBase (r := tp) (by dsimp only [tp, pc]; mem_here) hk),
                  setReg_ne (fresh_ne hfBase (r := t1) (by dsimp only [t1, pc]; mem_here) hk)]⟩
        ) (List.mem_finRange b) rfl
      obtain ⟨t1, hr1, ht1pc, ht1sub, ht1acc, ht1f, ht1regs⟩ := hbr
      have hkl1 := kLoopRegs_of_eq h.2.2.2.2.1 rfl rfl rfl rfl (fun k hk => ht1regs k (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals dsimp only [kLoopKeep]; mem_here))
      by_cases hb : b.val + 1 < 8
      · obtain ⟨t2, hr2, ht2⟩ := afterBlock_lt hpre b hb ht1pc ht1sub ht1acc ht1f hkl1
          (by rw [ht1regs _ (by dsimp only [kLoopKeep]; mem_here)]; exact h.2.2.2.2.2.2.1)
          (by
            rw [ht1regs _ (by dsimp only [kLoopKeep]; mem_here)]
            exact h.2.2.2.2.2.2.2.1 (.inr rfl))
          (fun hb0 => by
            rw [ht1regs _ (by dsimp only [kLoopKeep]; mem_here)]
            have : b = 0 := Fin.ext hb0; subst this; simpa using h.2.2.2.2.2.2.2.2.1)
          (fun hb1 => by
            rw [ht1regs _ (by dsimp only [kLoopKeep]; mem_here)]
            by_cases hb1' : b.val = 1
            · have : b = 1 := Fin.ext hb1'; subst this; exact h.2.2.2.2.2.2.2.2.1
            · exact h.2.2.2.2.2.2.2.2.2.1 (by omega))
          (fullPtrsReady_of_eq h.2.2.2.2.2.2.2.2.2.2.1 (fun k hk => ht1regs k (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl
            all_goals dsimp only [kLoopKeep]; mem_here)))
        exact ⟨_, t2, by simp [next, leader, hlead, hb], (run_rtg hr1).trans hr2, ht2,
          hi.withSite _⟩
      · have hb7 : b = 7 := Fin.ext (by omega); subst hb7
        obtain ⟨t2, hr2, ht2, hi2⟩ := trip_end hpre hi ht1pc ht1sub ht1acc ht1f hkl1
        exact ⟨_, t2, by simp [next, leader, hlead], (run_rtg hr1).trans hr2, ht2, hi2⟩

/-- `step_arrive`: shares `afterBlock_lt` (for `b < 7`) and `trip_end` (for `b = 7`). -/
private theorem step_arrive {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (b : Fin 8) (hs : d.site = .arrive b) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d' := by
  obtain ⟨_, -, ho⟩ := arrive_event_step hpre hg b hs h hc hf
  obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hi ⊢; subst hs
  by_cases hb : b.val + 1 < 8
  · obtain ⟨t', hr, ht'⟩ := afterBlock_lt (t := PTX.next t) hpre b hb
      (by simp [PTX.next, h.1]) h.2.1
      h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1
    exact ⟨_, t', by simp [next, hb], hr, ht', hi.withSite _⟩
  · have hb7 : b = 7 := Fin.ext (by omega); subst hb7
    obtain ⟨t', hr, ht', hi'⟩ := trip_end (t := PTX.next t) hpre hi (by simp [PTX.next, h.1]) h.2.1
      h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    exact ⟨_, t', by simp [next], hr, ht', hi'⟩

/-! ## CLC & Drain & Exit step proofs -/

private theorem step_clcWait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .clcWait) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  obtain ⟨ok, sc, rfl, ho⟩ := clcWait_event_step hpre hi hs h hc hf
  obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hi ⊢; subst hs
  cases ok with
  | false =>
    have hev : ∃ t', execPath Prod L g
        (Cert.Paths1.path_mbarWait_8_branch ++ Cert.Paths1.path_entry_100)
        (PTX.next (setReg t (dst0Of Cert.Shard1.instr_mbarWait_8) (.pred false))) = some t' ∧
        AtD L g ⟨.clcWait, m, n, q, cp, resp, x⟩ t' := by
      let tEnd :=
        { skip (PTX.next (setReg t (dst0Of Cert.Shard1.instr_mbarWait_8) (.pred false))) with
        pc := 350 }
      refine ⟨tEnd, ?_, ?_⟩
      · dsimp only [Cert.Paths1.path_mbarWait_8_branch, Cert.Paths1.path_entry_99,
          Cert.Paths1.path_entry_100, List.cons_append, List.nil_append]
        refine execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
          (step_bra_guarded_false h.2.2.2.1 (next_setReg_eq' (by decide))) ?_
        refine execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
          (step_bra h.2.2.2.1) ?_
        rfl
      · refine ⟨rfl, rfl, rfl, h.2.2.2.1, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · simp only [tEnd, skip, PTX.next,
          setReg_ne (by decide : rWarp ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.1.1
        · simp only [tEnd, skip, PTX.next,
          setReg_ne (by decide : rParamA ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.1.2.1
        · simp only [tEnd, skip, PTX.next,
          setReg_ne (by decide : rParamB ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.1.2.2.1
        · simp only [tEnd, skip, PTX.next,
          setReg_ne (by decide : rFullPtr 0 ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.1.2.2.2.1
        · simp only [tEnd, skip, PTX.next,
          setReg_ne (by decide : rCp ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.1.2.2.2.2
        · simp only [tEnd, skip, PTX.next,
          setReg_ne (by decide : rSharedClc ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.2.1
        · simp only [tEnd, skip, PTX.next,
          setReg_ne (by decide : rClcWaitAddr ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.2.2
    obtain ⟨t', hev, ht'⟩ := hev
    exact ⟨_, t', by simp [next],
      run_rtg (runPath_generic (checkCodeTable_append Cert.Paths1.path_mbarWait_8_branch_ok
        Cert.Paths1.path_entry_100_ok) hev), ht', hi⟩
  | true =>
    have hev : ∃ t', execPath Prod L g
        (Cert.Paths1.path_mbarWait_8_branch ++ Cert.Paths1.path_entry_101)
        (PTX.next (setReg t (dst0Of Cert.Shard1.instr_mbarWait_8) (.pred true))) = some t' ∧
        AtD L g ⟨.clcLoad, m, n, q, cp, resp, x⟩ t' := by
      let t0 :=
        { PTX.next (setReg t (dst0Of Cert.Shard1.instr_mbarWait_8) (.pred true)) with pc := 353 }
      let t1 := PTX.next (setReg t0 rClcLoadAddr (b32 (L.sharedBase + 144)))
      refine ⟨t1, ?_, ?_⟩
      · dsimp only [Cert.Paths1.path_mbarWait_8_branch, Cert.Paths1.path_entry_99,
          Cert.Paths1.path_entry_101, List.cons_append, List.nil_append]
        refine execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
          (step_bra_guarded_true h.2.2.2.1 (next_setReg_eq' (by decide))) ?_
        refine execPath_step rfl
          (step_add_imm h.2.2.2.1 (by
            simp only [PTX.next]
            exact h.2.2.2.2.2.1) (by dsimp; omega)) ?_
        rfl
      · refine ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, by simp only [t1,
        PTX.next, setReg_eq]⟩
        · simp only [t1, t0, PTX.next, setReg_ne (by decide : rWarp ≠ rClcLoadAddr),
            setReg_ne (by decide : rWarp ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.1.1
        · simp only [t1, t0, PTX.next, setReg_ne (by decide : rParamA ≠ rClcLoadAddr),
            setReg_ne (by decide : rParamA ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.1.2.1
        · simp only [t1, t0, PTX.next, setReg_ne (by decide : rParamB ≠ rClcLoadAddr),
            setReg_ne (by decide : rParamB ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.1.2.2.1
        · simp only [t1, t0, PTX.next, setReg_ne (by decide : rFullPtr 0 ≠ rClcLoadAddr),
            setReg_ne (by decide : rFullPtr 0 ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.1.2.2.2.1
        · simp only [t1, t0, PTX.next, setReg_ne (by decide : rCp ≠ rClcLoadAddr),
            setReg_ne (by decide : rCp ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.1.2.2.2.2
        · simp only [t1, t0, PTX.next, setReg_ne (by decide : rSharedClc ≠ rClcLoadAddr),
            setReg_ne (by decide : rSharedClc ≠ dst0Of Cert.Shard1.instr_mbarWait_8)]
          exact h.2.2.2.2.2.1
    obtain ⟨t', hev, ht'⟩ := hev
    exact ⟨_, t', by simp [next],
      run_rtg (runPath_generic (checkCodeTable_append Cert.Paths1.path_mbarWait_8_branch_ok
        Cert.Paths1.path_entry_101_ok) hev), ht', hi.withSite _⟩

private theorem step_clcLoad {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .clcLoad) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    (next L g d e = some none ∨
      ∃ d' t', next L g d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d') ∨
    (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) := by
  obtain ⟨bs, rfl, ho⟩ := clcLoad_event hpre hs h hc hf
  obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hi ⊢; subst hs
  have hc355 := codeTable_at Cert.Paths1.path_load_0_to_clc_0_ok (i := 0) rfl
  have hc356 := codeTable_at Cert.Paths1.path_load_0_to_clc_0_ok (i := 1) rfl
  have hc357 := Cert.Shard1.code_clc_0
  have hr := Flow.response_step (K := kernel) (A := Prod) (L := L) (g := g) (bs := bs)
    (pc := Ref.refPcs.loaderPc .clcLoad) (by decide) hc355 hc356 hc357 h.1 h.2.1 h.2.2.1 h.2.2.2.1
    prod_noUnpack128 prod_noPack128
  cases hq : Flow.responseOf bs with
  | none => rw [rClcLoadDst_eq]; exact .inr ⟨by simp [next, hq], hr.2 (Flow.responseOf_none.mp hq)⟩
  | some rr =>
    obtain ⟨t', hl, hpc, hsub, hacc, hf', hd, hframe⟩ := hr.1 rr (Flow.responseOf_some.mp hq)
    rw [rClcLoadDst_eq]
    refine .inl (.inr ⟨⟨.clcStatus, m, n, q, cp, .clc rr, x⟩, t', by simp [next, hq], hl,
      ⟨by rw [hpc]; rfl, hsub, hacc, hf', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hd⟩,
      ⟨hi.m, hi.n, hi.q, hi.q8, hi.cp, hi.x⟩⟩)
    · rw [hframe rWarp (by decide)]; exact h.2.2.2.2.1.1
    · rw [hframe rParamA (by decide)]; exact h.2.2.2.2.1.2.1
    · rw [hframe rParamB (by decide)]; exact h.2.2.2.2.1.2.2.1
    · rw [hframe (rFullPtr 0) (by decide)]; exact h.2.2.2.2.1.2.2.2.1
    · rw [hframe rCp (by decide)]; exact h.2.2.2.2.1.2.2.2.2
    · rw [hframe rSharedClc (by decide)]; exact h.2.2.2.2.2.1

private theorem step_clcStatus {L : Launch} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hs : d.site = .clcStatus) (hi : Inv d)
    (h : AtD L g d t) (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d' := by
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hc hf hi ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_clc_0)
  obtain ⟨rr, v, hread, hqv, rfl, rfl⟩ := fires_clcQuery hf
  have hresp : resp = .clc rr := by
    have hreg := h.2.2.2.2.2.2
    have hrr : rClcResp = 973 := by kernel_rfl
    rw [hrr] at hreg
    simp only [readValue, readReg, hreg, pure, Except.pure] at hread
    exact Except.ok.inj hread
  subst hresp
  simp only [clcQueryValue] at hqv; cases hqv
  have hix : Inv ⟨.clcFirst, m, n, q, cp, .clc rr, none32⟩ :=
    ⟨hi.m, hi.n, hi.q, hi.q8, hi.cp, show none32 < 2 ^ 32 by decide⟩
  have hselp : ∀ b : Bool,
      execInstr Prod L g
        (iInt .selp (.int .b 32) 816 [.imm 1, .imm 0, .reg Cert.Regs.reg_clc_0_dst])
        (PTX.next (setReg t Cert.Regs.reg_clc_0_dst (.pred b))) =
      some (PTX.next (setReg (PTX.next (setReg t Cert.Regs.reg_clc_0_dst (.pred b)))
        816 (b32 (if b then 1 else 0)))) := by
    intro b
    apply execInstr_unguarded (by simp [PTX.next, setReg, h.2.2.2.1]) rfl
    rw [prod_execLocalA, PTX.execLocal_selp (by rfl)]
    cases b <;> simp [execMove, DType.width, Value.bytes, readBits, readReg, readValue,
      PTX.next, setReg, b32, show truncBits 32 (1#64) = 1#64 by decide,
      show truncBits 32 (0#64) = 0#64 by decide, bind, Except.bind, pure, Except.pure]
  have hneg1 : execInstr Prod L g (iMov (.int .b 32) 815 (.imm (-1)))
      (PTX.next (setReg (PTX.next (setReg t Cert.Regs.reg_clc_0_dst (.pred rr.firstCta.isSome)))
        816 (b32 (if rr.firstCta.isSome then 1 else 0)))) =
      some (PTX.next (setReg
        (PTX.next (setReg (PTX.next (setReg t Cert.Regs.reg_clc_0_dst (.pred rr.firstCta.isSome)))
          816 (b32 (if rr.firstCta.isSome then 1 else 0))))
        815 (b32 none32))) := by
    apply execInstr_unguarded (by simp [PTX.next, setReg, h.2.2.2.1]) rfl
    rw [prod_execLocalA, PTX.execLocal_move (by rfl)]
    have hff : truncBits 32 (18446744073709551615#64) = BitVec.ofNat 64 none32 := by decide
    simp [execMove, readValue, readBits, DType.width, Value.bytes, PTX.next, setReg, b32, hff,
      bind, Except.bind, pure, Except.pure]
  cases hfc : rr.firstCta with
  | some c =>
    rw [hfc] at hneg1
    have hev : ∃ t', execPath Prod L g Cert.Paths1.path_clc_0_to_clc_1
        (PTX.next (setReg t Cert.Regs.reg_clc_0_dst (.pred true))) = some t' ∧
        AtD L g ⟨.clcFirst, m, n, q, cp, .clc rr, none32⟩ t' := by
      dsimp only [Cert.Paths1.path_clc_0_to_clc_1, Cert.Paths1.path_entry_103]
      refine ⟨_,
        execPath_step (by simp [PTX.next, setReg, h.1]; rfl) (hselp true)
          (execPath_step (by simp [PTX.next, setReg, h.1]; rfl) (by simpa using hneg1)
          (execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
            (step_setp_ne_zero (a := 1) (by simp [PTX.next, setReg, h.2.2.2.1])
              (by simp [PTX.next, setReg]) (by decide))
          rfl)), ?_⟩
      have hfk : freshFrom [Cert.Regs.reg_clc_0_dst, 816, 815, 988]
          [rWarp, rParamA, rParamB, rFullPtr 0, rCp, rSharedClc, rClcResp] = true := by decide
      refine ⟨by simp [PTX.next, setReg, h.1]; decide, h.2.1, h.2.2.1, h.2.2.2.1,
        ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rWarp) (by decide) (by decide))]
        exact h.2.2.2.2.1.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rParamA) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rParamB) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rFullPtr 0) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.2.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rCp) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.2.2.2
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rSharedClc) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rSharedClc) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rSharedClc) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rSharedClc) (by decide) (by decide))]
        exact h.2.2.2.2.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rClcResp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rClcResp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rClcResp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rClcResp) (by decide) (by decide))]
        exact h.2.2.2.2.2.2
      · rw [show rClcFirstGuard = 988 by decide]; simp only [PTX.next, setReg_eq]; rfl
    obtain ⟨t', hev, ht'⟩ := hev
    exact ⟨_, t', by simp [next, hfc],
      run_rtg (runPath_generic Cert.Paths1.path_clc_0_to_clc_1_ok hev), ht', hix⟩
  | none =>
    rw [hfc] at hneg1
    have hcodeSkip : checkCodeTable kernel
        (Cert.Paths1.path_clc_0_to_clc_1 ++ [(Cert.Shard1.pc_clc_1, Cert.Shard1.instr_clc_1)]) :=
      checkCodeTable_append Cert.Paths1.path_clc_0_to_clc_1_ok
        (by simp [checkCodeTable]; exact Cert.Shard1.code_clc_1)
    have hev : ∃ t', execPath Prod L g
        (Cert.Paths1.path_clc_0_to_clc_1 ++ [(Cert.Shard1.pc_clc_1, Cert.Shard1.instr_clc_1)])
        (PTX.next (setReg t Cert.Regs.reg_clc_0_dst (.pred false))) = some t' ∧
        AtD L g ⟨.clcFence, m, n, q, cp, .clc rr, none32⟩ t' := by
      dsimp only [Cert.Paths1.path_clc_0_to_clc_1, Cert.Paths1.path_entry_103,
        Cert.Shard1.pc_clc_1, Cert.Shard1.instr_clc_1, List.cons_append, List.nil_append]
      refine ⟨_,
        execPath_step (by simp [PTX.next, setReg, h.1]; rfl) (hselp false)
          (execPath_step (by simp [PTX.next, setReg, h.1]; rfl) (by simpa using hneg1)
          (execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
            (step_setp_ne_zero (a := 0) (by exact h.2.2.2.1)
              (by simp [PTX.next, setReg]) (by decide))
          (execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
            (execInstr_guarded_skip (by exact h.2.2.2.1)
              (by simp only [PTX.next, setReg_eq]; rfl))
          rfl))), ?_⟩
      have hfk : freshFrom [Cert.Regs.reg_clc_0_dst, 816, 815, 988]
          [rWarp, rParamA, rParamB, rFullPtr 0, rCp, rSharedClc] = true := by decide
      refine ⟨by simp [skip, PTX.next, setReg, h.1]; decide, rfl, rfl, h.2.2.2.1,
        ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rWarp) (by decide) (by decide))]
        exact h.2.2.2.2.1.1
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rParamA) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.1
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rParamB) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.2.1
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rFullPtr 0) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.2.2.1
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rCp) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.2.2.2
      · simp only [skip, PTX.next,
          setReg_ne (fresh_ne hfk (r := 988) (k := rSharedClc) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 815) (k := rSharedClc) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := 816) (k := rSharedClc) (by decide) (by decide)),
          setReg_ne (fresh_ne hfk (r := Cert.Regs.reg_clc_0_dst)
            (k := rSharedClc) (by decide) (by decide))]
        exact h.2.2.2.2.2.1
      · rw [show rX = 815 by decide]
        simp only [skip, PTX.next, setReg_ne (by decide : (815 : Nat) ≠ 988), setReg_eq]
    obtain ⟨t', hev, ht'⟩ := hev
    exact ⟨_, t', by simp [next, hfc], run_rtg (runPath_generic hcodeSkip hev), ht',
      ⟨hix.m, hix.n, hix.q, hix.q8, hix.cp, hix.x⟩⟩

private theorem step_clcFirst {L : Launch} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hs : d.site = .clcFirst) (hi : Inv d)
    (h : AtD L g d t) (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d' := by
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hc hf hi ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_clc_1)
  obtain ⟨rr, v, hread, hqv, rfl, rfl⟩ := fires_clcQuery hf
  have hresp : resp = .clc rr := by
    have hreg := h.2.2.2.2.2.2.1
    have hrr : rClcResp = 973 := by kernel_rfl
    rw [hrr] at hreg
    simp only [readValue, readReg, hreg, pure, Except.pure] at hread
    exact Except.ok.inj hread
  subst hresp
  obtain ⟨⟨cx, cy, cz⟩, hfc⟩ : ∃ c, rr.firstCta = some c := by
    cases hfc : rr.firstCta with
    | none => simp [clcQueryValue, hfc] at hqv
    | some c => exact ⟨c, rfl⟩
  simp only [clcQueryValue, hfc, pure, Except.pure] at hqv; cases hqv
  refine ⟨⟨.clcFence, m, n, q, cp, .clc rr, cx.toNat⟩,
    PTX.next (setReg t rX (b32 cx.toNat)), by simp [next, hfc], .refl,
    ⟨by simp [PTX.next, setReg, h.1]; rfl, h.2.1, h.2.2.1, h.2.2.2.1,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, by simp [PTX.next, setReg]⟩,
    ⟨hi.m, hi.n, hi.q, hi.q8, hi.cp, cx.isLt⟩⟩
  · simp only [PTX.next, setReg_ne (by decide : rWarp ≠ rX)]
    exact h.2.2.2.2.1.1
  · simp only [PTX.next, setReg_ne (by decide : rParamA ≠ rX)]
    exact h.2.2.2.2.1.2.1
  · simp only [PTX.next, setReg_ne (by decide : rParamB ≠ rX)]
    exact h.2.2.2.2.1.2.2.1
  · simp only [PTX.next, setReg_ne (by decide : rFullPtr 0 ≠ rX)]
    exact h.2.2.2.2.1.2.2.2.1
  · simp only [PTX.next, setReg_ne (by decide : rCp ≠ rX)]
    exact h.2.2.2.2.1.2.2.2.2
  · simp only [PTX.next, setReg_ne (by decide : rSharedClc ≠ rX)]
    exact h.2.2.2.2.2.1

private theorem step_clcFence {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .clcFence) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  obtain ⟨-, ho⟩ := clcFence_event hs hc hf
  obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hi ⊢; subst hs
  have hmapa : execInstr Prod L g
      (Instr.mk none (.addr (.mapa false 32 rAckAddr (.reg 817) (.reg 818))))
      (PTX.next (setReg (PTX.next (setReg (PTX.next t) 817 (b32 (L.sharedBase + 128))))
        818 (b32 0))) =
      some (PTX.next (setReg
        (PTX.next (setReg (PTX.next (setReg (PTX.next t) 817 (b32 (L.sharedBase + 128))))
          818 (b32 0)))
        rAckAddr (ackPtr L g))) := by
    apply execInstr_unguarded (by simp [PTX.next, setReg, h.2.2.2.1]) rfl
    rw [prod_execLocalA, PTX.execLocal_shared (by rfl)]
    have hl := Flow.readSharedAddress_b32 (L := L) (g := g)
      (t := PTX.next (setReg (PTX.next (setReg (PTX.next t) 817 (b32 (L.sharedBase + 128))))
        818 (b32 0))) (r := 817) (x := L.sharedBase + 128)
      hg (cta_lt hpre hg) (by omega) (by simp [PTX.next, setReg])
    have hr : readBits L g
        (PTX.next (setReg (PTX.next (setReg (PTX.next t) 817 (b32 (L.sharedBase + 128))))
          818 (b32 0))) 32 (.reg 818) = .ok (BitVec.ofNat 64 0) := by
      simp [readBits, readReg, PTX.next, setReg, b32, trunc32_ofNat_lt (by decide : 0 < 2 ^ 32),
        bind, Except.bind, pure, Except.pure]
    simp [execSharedAddress, hl, hr, map_zero hpre hg, ackPtr, bind, Except.bind, pure, Except.pure]
  have hev : ∃ t', execPath Prod L g Cert.Paths1.path_fence_2_to_mbarArrive_8 (PTX.next t) =
      some t' ∧ AtD L g ⟨.ack, m, n, q, cp, resp, x⟩ t' := by
    dsimp only [Cert.Paths1.path_fence_2_to_mbarArrive_8, Cert.Paths1.path_entry_104]
    refine ⟨_,
      execPath_step (by simp [PTX.next, h.1]; rfl)
        (step_add_imm h.2.2.2.1 h.2.2.2.2.2.1 (by dsimp; omega))
        (execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
          (step_mov_imm h.2.2.2.1 (by decide))
        (execPath_step (by simp [PTX.next, setReg, h.1]; rfl) hmapa
        (execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
          (step_mov_imm h.2.2.2.1 (by decide))
        (execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
          (step_setp_ne_zero h.2.2.2.1 next_setReg_eq (by decide))
        rfl)))), ?_⟩
    refine ⟨by simp [PTX.next, setReg, h.1]; decide,
      h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, ?_, ?_⟩
    · have hf : freshFrom [817, 818, rAckAddr, 820, 989]
          [rWarp, rParamA, rParamB, rFullPtr 0, rCp] = true := by decide
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [PTX.next,
          setReg_ne (fresh_ne hf (r := 989) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 820) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := rAckAddr) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 818) (k := rWarp) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 817) (k := rWarp) (by decide) (by decide))]
        exact h.2.2.2.2.1.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hf (r := 989) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 820) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := rAckAddr) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 818) (k := rParamA) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 817) (k := rParamA) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hf (r := 989) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 820) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := rAckAddr) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 818) (k := rParamB) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 817) (k := rParamB) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hf (r := 989) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 820) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := rAckAddr) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 818) (k := rFullPtr 0) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 817) (k := rFullPtr 0) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.2.2.1
      · simp only [PTX.next,
          setReg_ne (fresh_ne hf (r := 989) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 820) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := rAckAddr) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 818) (k := rCp) (by decide) (by decide)),
          setReg_ne (fresh_ne hf (r := 817) (k := rCp) (by decide) (by decide))]
        exact h.2.2.2.2.1.2.2.2.2
    · simp only [PTX.next,
        setReg_ne (by decide : rX ≠ 989), setReg_ne (by decide : rX ≠ 820),
        setReg_ne (by decide : rX ≠ rAckAddr), setReg_ne (by decide : rX ≠ 818),
        setReg_ne (by decide : rX ≠ 817)]
      exact h.2.2.2.2.2.2
    · simp only [PTX.next, setReg_ne (by decide : rAckAddr ≠ 989),
        setReg_ne (by decide : rAckAddr ≠ 820), setReg_eq]
    · rw [show rAckGuard = 989 by decide]; simp only [PTX.next, setReg_eq]; rfl
  obtain ⟨t', hev, ht'⟩ := hev
  exact ⟨_, t', by simp [next],
    run_rtg (runPath_generic Cert.Paths1.path_fence_2_to_mbarArrive_8_ok hev), ht', hi.withSite _⟩

private theorem claimM_bits (x : Nat) (hx : x < 1024) :
    ((x / 2 ^ 6) &&& 8) ||| ((x / 2 ^ 1) &&& 7) = x / 512 % 2 * 8 + x / 2 % 8 := by
  have hlo : (x / 2 ^ 1) &&& 7 = x / 2 % 8 := by
    rw [show (7 : Nat) = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hhi : (x / 2 ^ 6) &&& 8 = x / 512 % 2 * 8 := by
    have hy : x / 64 < 16 := by omega
    have hdiv : x / 512 = (x / 64) / 8 := by omega
    rw [show 2 ^ 6 = 64 by rfl, hdiv]
    generalize x / 64 = y at hy ⊢; revert y hy; decide
  rw [hlo, hhi]
  have ha : x / 512 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : x / 2 % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize x / 512 % 2 = a at ha ⊢
  generalize x / 2 % 8 = b at hb ⊢
  revert a b ha hb; decide

private theorem claimN_bits (x : Nat) (_hx : x < 1024) :
    (x / 2 ^ 4) &&& 31 = x / 16 % 32 := by
  rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem step_ack {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  obtain ⟨_, -, ho⟩ := ack_event_step hpre hg hs h hc hf
  obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hi ⊢; subst hs
  have hcp : cp < 2 := hi.cp
  have hx : x < 2 ^ 32 := hi.x
  -- Helper for 369 (`setp.eq 35, 815, -1`)
  have hrx0 : t.regs 815 = some (b32 x) := by
    rw [← show rX = 815 by decide]; exact h.2.2.2.2.2.1
  have hnoneIff : ((x : Int) = 4294967295) ↔ (x = none32) := by unfold none32; omega
  have h369 : execInstr Prod L g (iInt (.setp .eq none) (.int .b 32) 35 [.reg 815, .imm (-1)])
      (PTX.next t) =
      some (PTX.next (setReg (PTX.next t) 35 (.pred (decide (x = none32))))) := by
    apply execInstr_unguarded (show (PTX.next t).fault = none from h.2.2.2.1) rfl
    rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
    have hff : (truncBits 32 (18446744073709551615#64)).toNat = none32 := by decide
    simp [execInt, DType.width, DType.kind?, compare, readBits, readReg, PTX.next, hrx0,
      b32, trunc32_ofNat_lt hx, hff, Nat.mod_eq_of_lt (by omega : x < 18446744073709551616),
      hnoneIff, bind, Except.bind, pure, Except.pure]
  -- Helper for 382 (`setp.ne 37, 815, -1`) and 383 (`xor rCp, rCp, 1`)
  have h382 : ∀ t0 : TState, t0.fault = none → t0.regs 815 = some (b32 x) →
      execInstr Prod L g (iInt (.setp .ne none) (.int .b 32) 37 [.reg 815, .imm (-1)]) t0 =
      some (PTX.next (setReg t0 37 (.pred (decide (x ≠ none32))))) := by
    intro t0 hf0 hrx
    apply execInstr_unguarded hf0 rfl
    rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
    have hff : (truncBits 32 (18446744073709551615#64)).toNat = none32 := by decide
    simp [execInt, DType.width, DType.kind?, compare, readBits, readReg, hrx, b32,
      trunc32_ofNat_lt hx, hff, Nat.mod_eq_of_lt (by omega : x < 18446744073709551616),
      hnoneIff, bind, Except.bind, pure, Except.pure]
  have h383 : ∀ t0 : TState, t0.fault = none → t0.regs rCp = some (b32 cp) →
      execInstr Prod L g (iInt .xor (.int .b 32) rCp [.reg rCp, .imm 1]) t0 =
      some (PTX.next (setReg t0 rCp (b32 (1 - cp)))) := by
    intro t0 hf0 hrcp
    apply execInstr_unguarded hf0 rfl
    rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
    have hfl : truncBits 32 (BitVec.ofNat 64 cp) ^^^ truncBits 32 (1#64) =
        BitVec.ofNat 64 (1 - cp) := by
      have : cp = 0 ∨ cp = 1 := by omega
      rcases this with rfl | rfl <;> decide
    simp [execInt, DType.width, readBits, readReg, hrcp, b32, hfl,
      bind, Except.bind, pure, Except.pure]
  by_cases hnone : x = none32
  · subst hnone
    have hev : ∃ t', execPath Prod L g
        (Cert.Paths1.path_mbarArrive_8_branch ++ Cert.Paths1.path_entry_108 ++
         Cert.Paths1.path_entry_109) (PTX.next t) = some t' ∧
        AtD L g ⟨.drain 0, m, n, q, cp, resp, none32⟩ t' := by
      dsimp only [Cert.Paths1.path_mbarArrive_8_branch, Cert.Paths1.path_entry_105,
        Cert.Paths1.path_entry_108, Cert.Paths1.path_entry_109, List.cons_append, List.nil_append]
      refine ⟨_,
        execPath_step (by simp [PTX.next, h.1]; rfl) (by simpa using h369)
          (execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
            (step_bra_guarded_true (by exact h.2.2.2.1) next_setReg_eq)
          (execPath_step rfl
            (h382 _ (by exact h.2.2.2.1)
              (by simp only [PTX.next, setReg_ne (by decide : (815 : Nat) ≠ 35)]; exact hrx0))
          (execPath_step (by simp [PTX.next, setReg])
            (h383 _ (by exact h.2.2.2.1)
              (by simp only [PTX.next, setReg_ne (by decide : rCp ≠ 37),
                    setReg_ne (by decide : rCp ≠ 35)]; exact h.2.2.2.2.1.2.2.2.2))
          (execPath_step (by simp [PTX.next, setReg])
            (step_bra_guarded_false (by exact h.2.2.2.1)
              (by simp only [PTX.next, setReg_ne (by decide : (37 : Nat) ≠ rCp), setReg_eq]; rfl))
          (execPath_step (by simp [skip, PTX.next, setReg])
            (step_mov_shared (by exact h.2.2.2.1) (by omega))
          (execPath_step (by simp [skip, PTX.next, setReg])
            (step_add_imm (by exact h.2.2.2.1) next_setReg_eq (by dsimp; omega))
          (execPath_step (by simp [skip, PTX.next, setReg])
            (step_mov_imm (by exact h.2.2.2.1) (by decide))
          (execPath_step (by simp [skip, PTX.next, setReg])
            (step_mov_imm (by exact h.2.2.2.1) (by decide))
          rfl)))))))), ?_⟩
      refine ⟨by simp [skip, PTX.next, setReg]; decide, rfl, rfl, h.2.2.2.1, ?_, ?_, ?_, ?_⟩
      · simp only [skip, PTX.next,
          setReg_ne (by decide : rWarp ≠ 829), setReg_ne (by decide : rWarp ≠ 828),
          setReg_ne (by decide : rWarp ≠ 827), setReg_ne (by decide : rWarp ≠ 833),
          setReg_ne (by decide : rWarp ≠ rCp), setReg_ne (by decide : rWarp ≠ 37),
          setReg_ne (by decide : rWarp ≠ 35)]
        exact h.2.2.2.2.1.1
      · rw [show rSharedDrain = 833 by decide]
        simp only [skip, PTX.next, setReg_ne (by decide : (833 : Nat) ≠ 829),
          setReg_ne (by decide : (833 : Nat) ≠ 828), setReg_ne (by decide : (833 : Nat) ≠ 827),
          setReg_eq]
      · rw [show rDrainAddr 0 = 827 by decide]
        simp only [skip, PTX.next, setReg_ne (by decide : (827 : Nat) ≠ 829),
          setReg_ne (by decide : (827 : Nat) ≠ 828), setReg_eq, Fin.val_zero, Nat.mul_zero,
          Nat.add_zero]
      · rw [show rDrainPar = 828 by decide]
        simp only [skip, PTX.next, setReg_ne (by decide : (828 : Nat) ≠ 829), setReg_eq]
    obtain ⟨t', hev, ht'⟩ := hev
    have hcode := checkCodeTable_append
      (checkCodeTable_append Cert.Paths1.path_mbarArrive_8_branch_ok Cert.Paths1.path_entry_108_ok)
      Cert.Paths1.path_entry_109_ok
    exact ⟨_, t', by simp [next], run_rtg (runPath_generic hcode hev), ht', hi.withSite _⟩
  · -- x ≠ none32: compute (claimM x, claimN x), flip cp, enter wait 0
    have hmn := claim_lt x
    -- From PC 382 with rM = claimM x, rN = claimN x -> wait 0
    have htail : ∀ t1 : TState,
        t1.pc = 382 → t1.sub = 0 → t1.acc = [] → t1.fault = none →
        LoopInvRegs L g ⟨.ack, m, n, q, cp, resp, x⟩ t1 →
        t1.regs 815 = some (b32 x) →
        t1.regs 879 = some (b32 (claimM x)) →
        t1.regs 878 = some (b32 (claimN x)) →
        ∃ t2, Relation.ReflTransGen (Tau kernel Prod L g) t1 t2 ∧
          AtD L g ⟨.wait 0, claimM x, claimN x, 0, 1 - cp, resp, x⟩ t2 := by
      intro t1 hpc1 hsub1 hacc1 hf1 hli1 hrx1 hrm1 hrn1
      have h112 : ∀ t0 : TState, t0.fault = none → t0.regs rRow0 = some (b32 (512 * claimM x)) →
          execInstr Prod L g (iInt .or (.int .b 32) rRow1 [.reg rRow0, .imm 128]) t0 =
          some (PTX.next (setReg t0 rRow1 (b32 (512 * claimM x + 128)))) := by
        intro t0 hf0 hr0
        apply execInstr_unguarded hf0 rfl
        rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
        have hrb : BitVec.ofNat 64 (512 * claimM x) ||| truncBits 32 (128#64) =
            BitVec.ofNat 64 (512 * claimM x + 128) := by
          have hm : claimM x < 16 := hmn.1
          generalize claimM x = mm at hm ⊢; revert mm hm; decide
        simp [execInt, DType.width, readBits, readReg, hr0, b32,
          trunc32_ofNat_lt (by omega : 512 * claimM x < 2 ^ 32), hrb,
          bind, Except.bind, pure, Except.pure]
      have hev : ∃ t2, execPath Prod L g
          (Cert.Paths1.path_entry_108 ++ Cert.Paths1.path_entry_32 ++
            Cert.Paths1.path_entry_33) t1 =
          some t2 ∧ AtD L g ⟨.wait 0, claimM x, claimN x, 0, 1 - cp, resp, x⟩ t2 := by
        dsimp only [Cert.Paths1.path_entry_108, Cert.Paths1.path_entry_32,
          Cert.Paths1.path_entry_33, List.cons_append, List.nil_append]
        refine ⟨_,
          execPath_step hpc1 (h382 _ hf1 hrx1)
            (execPath_step (by simp [PTX.next, setReg, hpc1])
              (h383 _ (by exact hf1)
                (by simp only [PTX.next, setReg_ne (by decide : rCp ≠ 37)]; exact hli1.2.2.2.2))
            (execPath_step (by simp [PTX.next, setReg, hpc1])
              (step_bra_guarded_true (by exact hf1)
                (by simp only [PTX.next,
                  setReg_ne (by decide : (37 : Nat) ≠ rCp), setReg_eq]; simp [hnone]))
            (execPath_step rfl
              (step_shl_imm (by exact hf1)
                (by simp only [PTX.next, setReg_ne (by decide : (879 : Nat) ≠ rCp),
                      setReg_ne (by decide : (879 : Nat) ≠ 37)]; exact hrm1)
                (by decide) (by dsimp; omega))
            (execPath_step (by simp [PTX.next, setReg])
              (h112 _ (by exact hf1)
                (by rw [show rRow0 = 49 by decide]; simp only [PTX.next, setReg_eq,
                      show claimM x * 2 ^ 9 = 512 * claimM x by omega]))
            (execPath_step (by simp [PTX.next, setReg])
              (step_shl_imm (by exact hf1)
                (by simp only [PTX.next, setReg_ne (by decide : (878 : Nat) ≠ rRow1),
                      setReg_ne (by decide : (878 : Nat) ≠ 49),
                      setReg_ne (by decide : (878 : Nat) ≠ rCp),
                      setReg_ne (by decide : (878 : Nat) ≠ 37)]; exact hrn1)
                (by decide) (by dsimp; omega))
            (execPath_step (by simp [PTX.next, setReg]) (step_mov_imm (by exact hf1) (by decide))
            (execPath_step (by simp [PTX.next, setReg]) (step_mov_shared (by exact hf1) (by omega))
            (execPath_step (by simp [PTX.next, setReg])
              (step_add_imm (by exact hf1) next_setReg_eq (by dsimp; omega))
            (execPath_step (by simp [PTX.next, setReg]) (step_mov_imm (by exact hf1) (by decide))
            (execPath_step (by simp [PTX.next, setReg]) (step_mov_imm (by exact hf1) (by decide))
            rfl)))))))))), ?_⟩
        have hfk : freshFrom [37, rCp, 49, rRow1, 51, 877, 670, 656, 657, 658]
            [rWarp, rParamA, rParamB, rFullPtr 0] = true := by decide
        refine ⟨rfl, hsub1, hacc1, hf1, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, by simp, by simp, by simp, by simp, ⟨by simp, by simp, by simp⟩⟩
        · simp only [PTX.next,
            setReg_ne (fresh_ne hfk (r := 658) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 657) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 656) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 670) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 877) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 51) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := rRow1) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 49) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := rCp) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 37) (k := rWarp) (by decide) (by decide))]
          exact hli1.1
        · simp only [PTX.next,
            setReg_ne (fresh_ne hfk (r := 658) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 657) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 656) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 670) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 877) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 51) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := rRow1) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 49) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := rCp) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 37) (k := rParamA) (by decide) (by decide))]
          exact hli1.2.1
        · simp only [PTX.next,
            setReg_ne (fresh_ne hfk (r := 658) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 657) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 656) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 670) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 877) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 51) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := rRow1) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 49) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := rCp) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 37) (k := rParamB) (by decide) (by decide))]
          exact hli1.2.2.1
        · simp only [PTX.next,
            setReg_ne (fresh_ne hfk (r := 658) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 657) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 656) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 670) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 877) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 51) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := rRow1) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 49) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := rCp) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hfk (r := 37) (k := rFullPtr 0) (by decide) (by decide))]
          exact hli1.2.2.2.1
        · simp only [PTX.next,
            setReg_ne (by decide : rCp ≠ 658), setReg_ne (by decide : rCp ≠ 657),
            setReg_ne (by decide : rCp ≠ 656), setReg_ne (by decide : rCp ≠ 670),
            setReg_ne (by decide : rCp ≠ 877), setReg_ne (by decide : rCp ≠ 51),
            setReg_ne (by decide : rCp ≠ rRow1), setReg_ne (by decide : rCp ≠ 49), setReg_eq]
        · rw [show rRow0 = 49 by decide]
          simp only [PTX.next,
            setReg_ne (by decide : (49 : Nat) ≠ 658), setReg_ne (by decide : (49 : Nat) ≠ 657),
            setReg_ne (by decide : (49 : Nat) ≠ 656), setReg_ne (by decide : (49 : Nat) ≠ 670),
            setReg_ne (by decide : (49 : Nat) ≠ 877), setReg_ne (by decide : (49 : Nat) ≠ 51),
            setReg_ne (by decide : (49 : Nat) ≠ rRow1), setReg_eq,
            show claimM x * 2 ^ 9 = 512 * claimM x by omega]
        · simp only [PTX.next,
            setReg_ne (by decide : rRow1 ≠ 658), setReg_ne (by decide : rRow1 ≠ 657),
            setReg_ne (by decide : rRow1 ≠ 656), setReg_ne (by decide : rRow1 ≠ 670),
            setReg_ne (by decide : rRow1 ≠ 877), setReg_ne (by decide : rRow1 ≠ 51), setReg_eq]
        · rw [show rColB = 51 by decide]
          simp only [PTX.next,
            setReg_ne (by decide : (51 : Nat) ≠ 658), setReg_ne (by decide : (51 : Nat) ≠ 657),
            setReg_ne (by decide : (51 : Nat) ≠ 656), setReg_ne (by decide : (51 : Nat) ≠ 670),
            setReg_ne (by decide : (51 : Nat) ≠ 877), setReg_eq,
            show claimN x * 2 ^ 8 = 256 * claimN x by omega]
        · rw [show rQ = 877 by decide]
          simp only [PTX.next,
            setReg_ne (by decide : (877 : Nat) ≠ 658), setReg_ne (by decide : (877 : Nat) ≠ 657),
            setReg_ne (by decide : (877 : Nat) ≠ 656), setReg_ne (by decide : (877 : Nat) ≠ 670),
            setReg_eq]
        · rw [show rShared 0 = 670 by decide]
          simp only [PTX.next, setReg_ne (by decide : (670 : Nat) ≠ 658),
            setReg_ne (by decide : (670 : Nat) ≠ 657), setReg_ne (by decide : (670 : Nat) ≠ 656),
            setReg_eq]
        · rw [show rWaitAddr 0 = 656 by decide]
          simp only [PTX.next, setReg_ne (by decide : (656 : Nat) ≠ 658),
            setReg_ne (by decide : (656 : Nat) ≠ 657), setReg_eq, Fin.val_zero, Nat.zero_mod,
            Nat.mul_zero, Nat.add_zero]
        · rw [show rWaitPar 0 = 657 by decide]
          simp only [PTX.next, setReg_ne (by decide : (657 : Nat) ≠ 658), setReg_eq]; rfl
      obtain ⟨t2, hev, ht2⟩ := hev
      have hcode := checkCodeTable_append
        (checkCodeTable_append Cert.Paths1.path_entry_108_ok Cert.Paths1.path_entry_32_ok)
        Cert.Paths1.path_entry_33_ok
      exact ⟨t2, run_rtg (runPath_generic hcode hev), ht2⟩
    -- Now run 369..374 (and 375..381 when x ≤ 1023) to reach PC 382
    have h371 : ∀ t0 : TState, t0.fault = none → t0.regs 815 = some (b32 x) →
        execInstr Prod L g (iInt (.setp .gt none) (.int .u 32) 36 [.reg 815, .imm 1023]) t0 =
        some (PTX.next (setReg t0 36 (.pred (decide (x > 1023))))) := by
      intro t0 hf0 hrx
      apply execInstr_unguarded hf0 rfl
      rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
      have h1023 : (truncBits 32 (1023#64)).toNat = 1023 := by decide
      simp [execInt, DType.width, DType.kind?, compare, readBits, readReg, hrx, b32,
        trunc32_ofNat_lt hx, h1023, Nat.mod_eq_of_lt (by omega : x < 18446744073709551616),
        bind, Except.bind, pure, Except.pure]
    have h373 : ∀ t0 : TState, t0.fault = none → t0.regs 878 = some (b32 0) →
        execInstr Prod L g (iMov (.int .b 32) 879 (.reg 878)) t0 =
        some (PTX.next (setReg t0 879 (b32 0))) := by
      intro t0 hf0 h878
      apply execInstr_unguarded hf0 rfl
      rw [prod_execLocalA, PTX.execLocal_move (by rfl)]
      simp [execMove, readValue, readReg, DType.width, Value.bytes, h878, b32,
        bind, Except.bind, pure, Except.pure]
    by_cases hbig : x > 1023
    · have h0 : claimM x = 0 ∧ claimN x = 0 := by simp [claimM, claimN, hbig]
      have hev : ∃ t1, execPath Prod L g
          (Cert.Paths1.path_mbarArrive_8_branch ++ Cert.Paths1.path_entry_106) (PTX.next t) =
          some t1 ∧ t1.pc = 382 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
          LoopInvRegs L g ⟨.ack, m, n, q, cp, resp, x⟩ t1 ∧ t1.regs 815 = some (b32 x) ∧
          t1.regs 879 = some (b32 (claimM x)) ∧ t1.regs 878 = some (b32 (claimN x)) := by
        dsimp only [Cert.Paths1.path_mbarArrive_8_branch, Cert.Paths1.path_entry_105,
          Cert.Paths1.path_entry_106, List.cons_append, List.nil_append]
        refine ⟨_,
          execPath_step (by simp [PTX.next, h.1]; rfl) h369
            (execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
              (step_bra_guarded_false (by exact h.2.2.2.1) (by simp [PTX.next, setReg, hnone]))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (h371 _ (by exact h.2.2.2.1) (by simpa [skip, PTX.next, setReg] using hrx0))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (step_mov_imm (by exact h.2.2.2.1) (by decide))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (h373 _ (by exact h.2.2.2.1) (by simp [skip, PTX.next, setReg]))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (step_bra_guarded_true (by exact h.2.2.2.1) (by simp [skip, PTX.next, setReg, hbig]))
            rfl))))),
          rfl, rfl, rfl, h.2.2.2.1, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · simp only [skip, PTX.next,
            setReg_ne (by decide : rWarp ≠ 879), setReg_ne (by decide : rWarp ≠ 878),
            setReg_ne (by decide : rWarp ≠ 36), setReg_ne (by decide : rWarp ≠ 35)]
          exact h.2.2.2.2.1.1
        · simp only [skip, PTX.next,
            setReg_ne (by decide : rParamA ≠ 879), setReg_ne (by decide : rParamA ≠ 878),
            setReg_ne (by decide : rParamA ≠ 36), setReg_ne (by decide : rParamA ≠ 35)]
          exact h.2.2.2.2.1.2.1
        · simp only [skip, PTX.next,
            setReg_ne (by decide : rParamB ≠ 879), setReg_ne (by decide : rParamB ≠ 878),
            setReg_ne (by decide : rParamB ≠ 36), setReg_ne (by decide : rParamB ≠ 35)]
          exact h.2.2.2.2.1.2.2.1
        · simp only [skip, PTX.next,
            setReg_ne (by decide : rFullPtr 0 ≠ 879), setReg_ne (by decide : rFullPtr 0 ≠ 878),
            setReg_ne (by decide : rFullPtr 0 ≠ 36), setReg_ne (by decide : rFullPtr 0 ≠ 35)]
          exact h.2.2.2.2.1.2.2.2.1
        · simp only [skip, PTX.next,
            setReg_ne (by decide : rCp ≠ 879), setReg_ne (by decide : rCp ≠ 878),
            setReg_ne (by decide : rCp ≠ 36), setReg_ne (by decide : rCp ≠ 35)]
          exact h.2.2.2.2.1.2.2.2.2
        · simpa [skip, PTX.next, setReg] using hrx0
        · simp [skip, PTX.next, setReg, h0.1]
        · simp [skip, PTX.next, setReg, h0.2]
      obtain ⟨t1, hev, hpc1, hsub1, hacc1, hf1, hli1, hrx1, hrm1, hrn1⟩ := hev
      obtain ⟨t2, hr2, ht2⟩ := htail t1 hpc1 hsub1 hacc1 hf1 hli1 hrx1 hrm1 hrn1
      have hcode := checkCodeTable_append Cert.Paths1.path_mbarArrive_8_branch_ok
        Cert.Paths1.path_entry_106_ok
      exact ⟨⟨.wait 0, claimM x, claimN x, 0, 1 - cp, resp, x⟩, t2, by simp [next, hnone],
        (run_rtg (runPath_generic hcode hev)).trans hr2, ht2,
        ⟨hmn.1, hmn.2, show (0 : Nat) < 128 by decide, rfl, by dsimp; omega, hx⟩⟩
    · have hx1024 : x < 1024 := by omega
      have hcm : claimM x = x / 512 % 2 * 8 + x / 2 % 8 := by simp [claimM, hbig]
      have hcn : claimN x = x / 16 % 32 := by simp [claimN, hbig]
      have hshr : ∀ (t0 : TState) (d s k : Nat), t0.fault = none → t0.regs s = some (b32 x) →
          k < 32 →
          execInstr Prod L g (iInt .shr (.int .u 32) d [.reg s, .imm k]) t0 =
          some (PTX.next (setReg t0 d (b32 (x / 2 ^ k)))) := by
        intro t0 d0 s0 k hf0 hs0 hk
        have hkto : (truncBits 32 (BitVec.ofNat 64 k)).toNat = k := by
          rw [trunc32_ofNat_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hdiv : BitVec.ofNat 64 x >>> k = BitVec.ofNat 64 (x / 2 ^ k) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.shiftRight_eq_div_pow]
          have hd : x / 2 ^ k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
          rw [Nat.mod_eq_of_lt (by omega : x / 2 ^ k < 2 ^ 64)]
        apply execInstr_unguarded hf0 rfl
        rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
        simp [execInt, DType.width, DType.kind?, readBits, readReg, hs0, b32, trunc32_ofNat_lt hx,
          hkto, show ¬ 32 ≤ k by omega, hdiv, bind, Except.bind, pure, Except.pure]
      have hand : ∀ (t0 : TState) (d s a mask : Nat), t0.fault = none →
          t0.regs s = some (b32 a) → a < 2 ^ 32 → mask < 2 ^ 32 →
          execInstr Prod L g (iInt .and (.int .b 32) d [.reg s, .imm mask]) t0 =
          some (PTX.next (setReg t0 d (b32 (a &&& mask)))) := by
        intro t0 d0 s0 a mask hf0 hs0 ha hm'
        have ham : BitVec.ofNat 64 a &&& BitVec.ofNat 64 mask =
            BitVec.ofNat 64 (a &&& mask) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : mask < 2 ^ 64)]
          have hlt : a &&& mask < 2 ^ 32 := Nat.and_lt_two_pow a hm'
          rw [Nat.mod_eq_of_lt (by omega : a &&& mask < 2 ^ 64)]
        apply execInstr_unguarded hf0 rfl
        rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
        simp only [execInt, DType.width, readBits, readReg, hs0, b32,
          show ¬ (32 = 1) by decide, ↓reduceIte, trunc32_ofNat_lt ha, trunc32_ofInt_ofNat hm',
          bind, Except.bind, pure, Except.pure]
        rw [ham]
      have hor : ∀ (t0 : TState), t0.fault = none →
          t0.regs 823 = some (b32 ((x / 2 ^ 6) &&& 8)) →
          t0.regs 825 = some (b32 ((x / 2 ^ 1) &&& 7)) →
          execInstr Prod L g (iInt .or (.int .b 32) 879 [.reg 823, .reg 825]) t0 =
          some (PTX.next (setReg t0 879 (b32 (claimM x)))) := by
        intro t0 hf0 h823 h825
        have horEq : ((x / 2 ^ 6) &&& 8) ||| ((x / 2 ^ 1) &&& 7) = claimM x := by
          rw [hcm]; exact claimM_bits x hx1024
        have ha1 : (x / 2 ^ 6) &&& 8 < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
        have ha2 : (x / 2 ^ 1) &&& 7 < 2 ^ 32 := Nat.and_lt_two_pow _ (by decide)
        have hbv : BitVec.ofNat 64 ((x / 2 ^ 6) &&& 8) ||| BitVec.ofNat 64 ((x / 2 ^ 1) &&& 7) =
            BitVec.ofNat 64 (claimM x) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : ((x / 2 ^ 6) &&& 8) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : ((x / 2 ^ 1) &&& 7) < 2 ^ 64), horEq,
            Nat.mod_eq_of_lt (by omega : claimM x < 2 ^ 64)]
        apply execInstr_unguarded hf0 rfl
        rw [prod_execLocalA, PTX.execLocal_int (by rfl)]
        simp only [execInt, DType.width, readBits, readReg, h823, h825, b32,
          show ¬ (32 = 1) by decide, ↓reduceIte, trunc32_ofNat_lt ha1, trunc32_ofNat_lt ha2,
          bind, Except.bind, pure, Except.pure]
        rw [hbv]
      have hnEq : (x / 2 ^ 4) &&& 31 = claimN x := by
        rw [hcn]; exact claimN_bits x hx1024
      have hev : ∃ t1, execPath Prod L g
          (Cert.Paths1.path_mbarArrive_8_branch ++ Cert.Paths1.path_entry_106 ++
           Cert.Paths1.path_entry_107) (PTX.next t) = some t1 ∧
          t1.pc = 382 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
          LoopInvRegs L g ⟨.ack, m, n, q, cp, resp, x⟩ t1 ∧ t1.regs 815 = some (b32 x) ∧
          t1.regs 879 = some (b32 (claimM x)) ∧ t1.regs 878 = some (b32 (claimN x)) := by
        dsimp only [Cert.Paths1.path_mbarArrive_8_branch, Cert.Paths1.path_entry_105,
          Cert.Paths1.path_entry_106, Cert.Paths1.path_entry_107, List.cons_append, List.nil_append]
        refine ⟨_,
          execPath_step (by simp [PTX.next, h.1]; rfl) h369
            (execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
              (step_bra_guarded_false (by exact h.2.2.2.1) (by simp [PTX.next, setReg, hnone]))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (h371 _ (by exact h.2.2.2.1) (by simpa [skip, PTX.next, setReg] using hrx0))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (step_mov_imm (by exact h.2.2.2.1) (by decide))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (h373 _ (by exact h.2.2.2.1) (by simp [skip, PTX.next, setReg]))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (step_bra_guarded_false (by exact h.2.2.2.1) (by simp [skip, PTX.next, setReg, hbig]))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (hshr _ 822 815 6 (by exact h.2.2.2.1)
                (by simpa [skip, PTX.next, setReg] using hrx0) (by decide))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (hand _ 823 822 _ 8 (by exact h.2.2.2.1) next_setReg_eq (by omega) (by decide))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (hshr _ 824 815 1 (by exact h.2.2.2.1)
                (by simpa [skip, PTX.next, setReg] using hrx0) (by decide))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (hand _ 825 824 _ 7 (by exact h.2.2.2.1) next_setReg_eq (by omega) (by decide))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (hor _ (by exact h.2.2.2.1)
                (by simp only [skip, PTX.next, setReg_ne (by decide : (823 : Nat) ≠ 825),
                      setReg_ne (by decide : (823 : Nat) ≠ 824), setReg_eq])
                next_setReg_eq)
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (hshr _ 826 815 4 (by exact h.2.2.2.1)
                (by simpa [skip, PTX.next, setReg] using hrx0) (by decide))
            (execPath_step (by simp [skip, PTX.next, setReg, h.1]; rfl)
              (hand _ 878 826 _ 31 (by exact h.2.2.2.1) next_setReg_eq (by omega) (by decide))
            rfl)))))))))))),
          by simp [skip, PTX.next, setReg, h.1]; decide,
          rfl, rfl, h.2.2.2.1, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
          by simp [skip, PTX.next, setReg], by simp only [skip, PTX.next, setReg_eq, hnEq]⟩
        · have hf : freshFrom [35, 36, 878, 879, 822, 823, 824, 825, 826] [rWarp] = true :=
          by decide
          simp only [skip, PTX.next,
            setReg_ne (fresh_ne hf (r := 878) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 826) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 879) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 825) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 824) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 823) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 822) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 36) (k := rWarp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 35) (k := rWarp) (by decide) (by decide))]
          exact h.2.2.2.2.1.1
        · have hf : freshFrom [35, 36, 878, 879, 822, 823, 824, 825, 826] [rParamA] = true :=
          by decide
          simp only [skip, PTX.next,
            setReg_ne (fresh_ne hf (r := 878) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 826) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 879) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 825) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 824) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 823) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 822) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 36) (k := rParamA) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 35) (k := rParamA) (by decide) (by decide))]
          exact h.2.2.2.2.1.2.1
        · have hf : freshFrom [35, 36, 878, 879, 822, 823, 824, 825, 826] [rParamB] = true :=
          by decide
          simp only [skip, PTX.next,
            setReg_ne (fresh_ne hf (r := 878) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 826) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 879) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 825) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 824) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 823) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 822) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 36) (k := rParamB) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 35) (k := rParamB) (by decide) (by decide))]
          exact h.2.2.2.2.1.2.2.1
        · have hf : freshFrom [35, 36, 878, 879, 822, 823, 824, 825, 826] [rFullPtr 0] = true :=
          by decide
          simp only [skip, PTX.next,
            setReg_ne (fresh_ne hf (r := 878) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 826) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 879) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 825) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 824) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 823) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 822) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 36) (k := rFullPtr 0) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 35) (k := rFullPtr 0) (by decide) (by decide))]
          exact h.2.2.2.2.1.2.2.2.1
        · have hf : freshFrom [35, 36, 878, 879, 822, 823, 824, 825, 826] [rCp] = true := by decide
          simp only [skip, PTX.next,
            setReg_ne (fresh_ne hf (r := 878) (k := rCp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 826) (k := rCp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 879) (k := rCp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 825) (k := rCp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 824) (k := rCp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 823) (k := rCp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 822) (k := rCp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 36) (k := rCp) (by decide) (by decide)),
            setReg_ne (fresh_ne hf (r := 35) (k := rCp) (by decide) (by decide))]
          exact h.2.2.2.2.1.2.2.2.2
        · simpa [skip, PTX.next, setReg] using hrx0
      obtain ⟨t1, hev, hpc1, hsub1, hacc1, hf1, hli1, hrx1, hrm1, hrn1⟩ := hev
      obtain ⟨t2, hr2, ht2⟩ := htail t1 hpc1 hsub1 hacc1 hf1 hli1 hrx1 hrm1 hrn1
      have hcode := checkCodeTable_append
        (checkCodeTable_append Cert.Paths1.path_mbarArrive_8_branch_ok
          Cert.Paths1.path_entry_106_ok)
        Cert.Paths1.path_entry_107_ok
      exact ⟨⟨.wait 0, claimM x, claimN x, 0, 1 - cp, resp, x⟩, t2, by simp [next, hnone],
        (run_rtg (runPath_generic hcode hev)).trans hr2, ht2,
        ⟨hmn.1, hmn.2, show (0 : Nat) < 128 by decide, rfl, by dsimp; omega, hx⟩⟩

private theorem rExitPred_eq : rExitPred = 42 := by kernel_rfl

/-- `step_drain`: failed poll via `drainFailSpec`, slots 0..2 via `drainNextSpec`, slot 3 to
`exitArrive` via `Paths1` + `Paths4`. -/
private theorem step_drain {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (i : Fin 4)
    (hs : d.site = .drain i) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  obtain ⟨ok, sc, rfl, ho⟩ := drain_event_step hpre i hs h hc hf
  obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩
  simp only at hs h hi ⊢; subst hs
  cases ok with
  | false =>
    have hfresh := drainFail_fresh i
    have hrun := unroll_runPath_sound (A := Prod) (L := L) (g := g)
      (spec := drainFailSpec) (P := fun r => i = r)
      (init := fun _ => PTX.next (setReg t (rDrainPred i) (.pred false)))
      (Q := fun _ t' => AtD L g ⟨.drain i, m, n, q, cp, resp, x⟩ t')
      drainFailSpec_ok
      (fun r _ hr => by
        rcases hr with rfl
        let tEnd := { skip (PTX.next (setReg t (rDrainPred i) (.pred false))) with
          pc := Ref.refPcs.loaderPc (.drain i) }
        refine ⟨tEnd, ?_, ?_⟩
        · dsimp only [drainFailSpec]
          refine execPath_step (by simp [PTX.next, setReg, h.1])
            (step_bra_guarded_false h.2.2.2.1 setReg_eq) ?_
          refine execPath_step (by simp [skip, PTX.next, setReg, h.1])
            (step_bra h.2.2.2.1) ?_
          rfl
        · refine ⟨rfl, rfl, rfl, h.2.2.2.1, ?_, ?_, ?_, ?_⟩
          · simp only [tEnd, skip, PTX.next,
              setReg_ne (fresh_ne hfresh (r := rDrainPred i) (k := rWarp)
                (by mem_here)
                (by mem_here))]
            exact h.2.2.2.2.1
          · simp only [tEnd, skip, PTX.next,
              setReg_ne (fresh_ne hfresh (r := rDrainPred i) (k := rSharedDrain)
                (by mem_here)
                (by mem_here))]
            exact h.2.2.2.2.2.1
          · simp only [tEnd, skip, PTX.next,
              setReg_ne (fresh_ne hfresh (r := rDrainPred i) (k := rDrainAddr i)
                (by mem_here)
                (by mem_here))]
            exact h.2.2.2.2.2.2.1
          · simp only [tEnd, skip, PTX.next,
              setReg_ne (fresh_ne hfresh (r := rDrainPred i) (k := rDrainPar)
                (by mem_here)
                (by mem_here))]
            exact h.2.2.2.2.2.2.2
      ) (List.mem_finRange i) rfl
    obtain ⟨t', hr, ht'⟩ := hrun
    exact ⟨_, t', by simp [next], run_rtg hr, ht', hi⟩
  | true =>
    by_cases hi3 : i.val + 1 < 4
    · let idx : Fin 3 := ⟨i.val, by omega⟩
      let i' : Fin 4 := ⟨i.val + 1, hi3⟩
      have hi_eq : (⟨idx.val, by omega⟩ : Fin 4) = i := Fin.ext rfl
      have hi'_eq : (⟨idx.val + 1, by omega⟩ : Fin 4) = i' := Fin.ext rfl
      obtain ⟨hfBase, hpcEnd⟩ := drainNext_wf idx
      rw [hi_eq, hi'_eq] at hfBase hpcEnd
      have hrun := unroll_runPath_sound (A := Prod) (L := L) (g := g)
        (spec := drainNextSpec) (P := fun r => idx = r)
        (init := fun _ => PTX.next (setReg t (rDrainPred i) (.pred true)))
        (Q := fun _ t' => AtD L g ⟨.drain i', m, n, q, cp, resp, x⟩ t')
        drainNextSpec_ok
        (fun r _ hr => by
          rcases hr with rfl
          let t0 := { PTX.next (setReg t (rDrainPred i) (.pred true)) with
            pc := Ref.refPcs.loaderPc (.drain i) + 3 }
          let t1 := PTX.next (setReg t0 (rDrainAddr i') (b32 (L.sharedBase + (40 + 8 * i'.val))))
          refine ⟨t1, ?_, ?_⟩
          · dsimp only [drainNextSpec]; rw [hi_eq, hi'_eq]
            refine execPath_step (by simp [PTX.next, setReg, h.1])
              (step_bra_guarded_true h.2.2.2.1 next_setReg_eq) ?_
            refine execPath_step rfl
              (step_add_imm h.2.2.2.1
                (by simp only [PTX.next,
                      setReg_ne (fresh_ne hfBase (r := rDrainPred i) (k := rSharedDrain)
                        (by mem_here) (by mem_here))]
                    exact h.2.2.2.2.2.1)
                (by dsimp; omega)) ?_
            rfl
          · refine ⟨by simp [t1, t0, PTX.next, setReg]; omega,
              h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, ?_, ?_⟩
            · simp only [t1, t0, PTX.next,
                setReg_ne (fresh_ne hfBase (r := rDrainAddr i') (k := rWarp)
                  (by mem_here)
                  (by mem_here)),
                setReg_ne (fresh_ne hfBase (r := rDrainPred i) (k := rWarp)
                  (by mem_here)
                  (by mem_here))]
              exact h.2.2.2.2.1
            · simp only [t1, t0, PTX.next,
                setReg_ne (fresh_ne hfBase (r := rDrainAddr i') (k := rSharedDrain)
                  (by mem_here)
                  (by mem_here)),
                setReg_ne (fresh_ne hfBase (r := rDrainPred i) (k := rSharedDrain)
                  (by mem_here)
                  (by mem_here))]
              exact h.2.2.2.2.2.1
            · simp only [t1, PTX.next, setReg_eq, Nat.add_assoc]
            · simp only [t1, t0, PTX.next,
                setReg_ne (fresh_ne hfBase (r := rDrainAddr i') (k := rDrainPar)
                  (by mem_here)
                  (by mem_here)),
                setReg_ne (fresh_ne hfBase (r := rDrainPred i) (k := rDrainPar)
                  (by mem_here)
                  (by mem_here))]
              exact h.2.2.2.2.2.2.2
        ) (List.mem_finRange idx) rfl
      obtain ⟨t', hr, ht'⟩ := hrun
      exact ⟨_, t', by simp [next, hi3, i'], run_rtg hr, ht', hi.withSite _⟩
    · have hi3' : i = 3 := Fin.ext (by omega); subst hi3'
      have hev : ∃ t', execPath Prod L g
          (Cert.Paths1.path_mbarWait_12_branch ++ Cert.Paths1.path_entry_121 ++
           Cert.Paths4.path_entry_247)
          (PTX.next (setReg t (rDrainPred 3) (.pred true))) = some t' ∧
          AtD L g ⟨.exitArrive, m, n, q, cp, resp, x⟩ t' := by
        let t0 := { PTX.next (setReg t (rDrainPred 3) (.pred true)) with pc := 404 }
        let t1 := { t0 with pc := 1087 }
        let t2 := PTX.next (setReg t1 42 (.pred (decide (11 ≠ 0))))
        refine ⟨t2, ?_, ?_⟩
        · dsimp only [Cert.Paths1.path_mbarWait_12_branch, Cert.Paths1.path_entry_119,
            Cert.Paths1.path_entry_121, Cert.Paths4.path_entry_247,
            List.cons_append, List.nil_append]
          refine execPath_step (by simp [PTX.next, setReg, h.1]; rfl)
            (step_bra_guarded_true h.2.2.2.1 (next_setReg_eq' (by decide))) ?_
          refine execPath_step rfl (step_bra h.2.2.2.1) ?_
          refine execPath_step rfl
            (step_setp_ne_zero h.2.2.2.1 (by
              have hrw : t1.regs rWarp = some (b32 11) := by
                simp only [t1, t0, PTX.next, setReg_ne (by decide : rWarp ≠ rDrainPred 3)]
                exact h.2.2.2.2.1
              rw [show rWarp = 48 by decide] at hrw; exact hrw) (by decide)) ?_
          rfl
        · refine ⟨rfl, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          rw [rExitPred_eq]
          simp only [t2, PTX.next, setReg_eq]; rfl
      obtain ⟨t', hev, ht'⟩ := hev
      have hcode := checkCodeTable_append
        (checkCodeTable_append Cert.Paths1.path_mbarWait_12_branch_ok Cert.Paths1.path_entry_121_ok)
        Cert.Paths4.path_entry_247_ok
      exact ⟨_, t', by simp [next], run_rtg (runPath_generic hcode hev), ht', hi.withSite _⟩

/-! ## Master loader step theorem (`step_loader`) -/

/-- **Pure-PCC loader transition soundness**: for every loader state `d` satisfying `Inv d ∧
ArriveLead L g d` and concrete state `AtD L g d t`, any firing event into `some u` satisfies the
exact `SiteMachine.StepAt.step` obligation. -/
theorem step_loader {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hi : Inv d ∧ ArriveLead L g d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    (next L g d e = some none ∨
      ∃ d' t', next L g d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
        AtD L g d' t' ∧ Inv d' ∧ ArriveLead L g d') ∨
    (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) := by
  have wrap : ∀ {d' t'}, next L g d e = some (some d') →
      Relation.ReflTransGen (Tau kernel Prod L g) u t' → AtD L g d' t' → Inv d' →
      (next L g d e = some none ∨
        ∃ d' t', next L g d e = some (some d') ∧
          Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
          AtD L g d' t' ∧ Inv d' ∧ ArriveLead L g d') ∨
      (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) :=
    fun hn hr ht hi' => .inl (.inr ⟨_, _, hn, hr, ht, hi', next_arriveLead hi.2 hn⟩)
  cases hs : d.site with
  | wait b =>
    obtain ⟨d', t', hn, hr, ht, hi'⟩ := step_wait hpre b hs hi.1 h hc hf
    exact wrap hn hr ht hi'
  | load b j =>
    obtain ⟨d', t', hn, hr, ht, hi'⟩ := step_load hpre hg b j hs hi.1 h hc hf
    exact wrap hn hr ht hi'
  | arrive b =>
    obtain ⟨d', t', hn, hr, ht, hi'⟩ := step_arrive hpre hg b hs hi.1 h hc hf
    exact wrap hn hr ht hi'
  | clcWait =>
    obtain ⟨d', t', hn, hr, ht, hi'⟩ := step_clcWait hpre hs hi.1 h hc hf
    exact wrap hn hr ht hi'
  | clcLoad =>
    rcases step_clcLoad hpre hs hi.1 h hc hf with (hn | ⟨d', t', hn, hr, ht, hi'⟩) | hd
    · exact .inl (.inl hn)
    · exact wrap hn hr ht hi'
    · exact .inr hd
  | clcStatus =>
    obtain ⟨d', t', hn, hr, ht, hi'⟩ := step_clcStatus hs hi.1 h hc hf
    exact wrap hn hr ht hi'
  | clcFirst =>
    obtain ⟨d', t', hn, hr, ht, hi'⟩ := step_clcFirst hs hi.1 h hc hf
    exact wrap hn hr ht hi'
  | clcFence =>
    obtain ⟨d', t', hn, hr, ht, hi'⟩ := step_clcFence hpre hg hs hi.1 h hc hf
    exact wrap hn hr ht hi'
  | ack =>
    obtain ⟨d', t', hn, hr, ht, hi'⟩ := step_ack hpre hg hs hi.1 h hc hf
    exact wrap hn hr ht hi'
  | drain i =>
    obtain ⟨d', t', hn, hr, ht, hi'⟩ := step_drain hpre i hs hi.1 h hc hf
    exact wrap hn hr ht hi'
  | exitArrive =>
    obtain ⟨-, ho⟩ := exitArrive_event hs hc hf
    obtain rfl := Option.some.inj ho
    rcases d with ⟨s, m, n, q, cp, resp, x⟩
    simp only at hs h hi ⊢; subst hs
    exact wrap (d' := ⟨.exitWait, m, n, q, cp, resp, x⟩) (by simp [next]) .refl
      ⟨by simp only [PTX.next, h.1]; decide, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      (hi.1.withSite _)
  | exitWait =>
    obtain ⟨-, ho⟩ := exitWait_event hs hc hf
    obtain rfl := Option.some.inj ho
    rcases d with ⟨s, m, n, q, cp, resp, x⟩
    simp only at hs h hi ⊢; subst hs
    have hev : ∃ t', execPath Prod L g Cert.Paths4.path_bar_21_branch (PTX.next t) = some t' ∧
        AtD L g ⟨.exit, m, n, q, cp, resp, x⟩ t' := by
      refine ⟨{ PTX.next t with pc := 1096 }, ?_, rfl, h.2.1, h.2.2.1, h.2.2.2.1, trivial⟩
      dsimp only [Cert.Paths4.path_bar_21_branch, Cert.Paths4.path_entry_248]
      refine execPath_step (by simp only [PTX.next, h.1]; decide)
        (step_bra_guarded_true h.2.2.2.1 (by
          have hp := h.2.2.2.2; rw [rExitPred_eq] at hp; exact hp)) ?_
      rfl
    obtain ⟨t', hev, ht'⟩ := hev
    exact wrap (by simp [next])
      (run_rtg (runPath_generic Cert.Paths4.path_bar_21_branch_ok hev)) ht' (hi.1.withSite _)
  | exit =>
    exfalso
    rw [hs] at hc hf
    exact site_ret_succ hc Cert.Shard4.code_exit_0 hf

end
end PTX.Kernels.Fp16Gemm8192.Proof.Loader
