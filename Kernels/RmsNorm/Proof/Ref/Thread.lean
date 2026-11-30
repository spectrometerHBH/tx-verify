-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RmsNorm.Proof.Contracts
import Kernels.RmsNorm.Proof.Cert.Exhaustive
import Kernels.RmsNorm.Proof.Cert.Shard0
import Kernels.RmsNorm.Proof.Cert.Shard1
import Kernels.RmsNorm.Proof.Cert.Regs
import Kernels.RmsNorm.Proof.Cert.Paths0
import Kernels.RmsNorm.Proof.Cert.Paths1
import Kernels.RmsNorm.Proof.Ref.Pieces
import Kernels.RmsNorm.Proof.Ref.Blocks
import Kernels.RmsNorm.Proof.Ref.FactsInv
import Kernels.RmsNorm.Proof.Ref.FactsStep
import Kernels.RmsNorm.Proof.Ref.FactsA
import Kernels.RmsNorm.Proof.Ref.FactsB
import Kernels.RmsNorm.Proof.Ref.FactsC
import Kernels.RmsNorm.Proof.Protocol.Pos
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.SiteStep
import Lemmas.V5.SafetyKit
import Lemmas.V5.ThreadKit
import Lemmas.V5.Frame
import Lemmas.V5.Kernel.Bound
import Tactics.ExecRun
import Mathlib.Tactic.IntervalCases

public section

/-! # `rmsnorm`: Pure-PCC v5.3 thread refinement (`Ref/Thread.lean`)

Certifies all 33 event sites and all 31 local basic-block paths directly against `Cert/`'s sharded
O(N) site/path tables and semantic register anchors using `pcc_run`, `SiteStep`, and `Ref/Blocks`,
and exports `pcs`, `noTma`, `tcGroupUniform`, and `thread_facts : ThreadFacts pcs P L X`. -/

namespace PTX.Kernels.RmsNorm.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core
open PTX.V5.Cert
open PTX.Kernels.RmsNorm.Proof.Cert
open PTX.Kernels.RmsNorm.Proof.Ref

noncomputable section

local notation "Prod" => [Assumptions.idealArith, Assumptions.exactApprox]

/-! ### 1. Public site PCs and static kernel flags -/

/-- Concrete site PCs anchored to `Cert/Shard0` and `Cert/Shard1`. -/
def pcs : SitePcs where
  shfl0 := Shard0.pc_shfl_0
  ldxa := Shard0.pc_load_0
  stxa0 := Shard0.pc_store_0
  stxa1 := Shard0.pc_store_1
  ldxb := Shard0.pc_load_1
  stxb0 := Shard0.pc_store_2
  stxb1 := Shard0.pc_store_3
  bfa0 := Shard0.pc_shfl_1
  bfa1 := Shard0.pc_shfl_2
  bfa2 := Shard0.pc_shfl_3
  bfa3 := Shard0.pc_shfl_4
  bfa4 := Shard0.pc_shfl_5
  stws := Shard0.pc_store_4
  bar0 := Shard0.pc_bar_0
  ldws := Shard0.pc_load_2
  bfb0 := Shard0.pc_shfl_6
  bfb1 := Shard0.pc_shfl_7
  bfb2 := Shard0.pc_shfl_8
  bfb3 := Shard0.pc_shfl_9
  bfb4 := Shard0.pc_shfl_10
  stts := Shard0.pc_store_5
  bar1 := Shard0.pc_bar_1
  ldts := Shard0.pc_load_3
  ldwa := Shard0.pc_load_4
  ldsa0 := Shard0.pc_load_5
  ldsa1 := Shard0.pc_load_6
  stoa := Shard0.pc_store_6
  ldwb := Shard0.pc_load_7
  ldsb0 := Shard0.pc_load_8
  ldsb1 := Shard0.pc_load_9
  stob := Shard1.pc_store_7
  bar2 := Shard1.pc_bar_2
  exit := Shard1.pc_exit_0

private def pcsVal : SitePcs :=
  ⟨Shard0.pc_shfl_0, Shard0.pc_load_0, Shard0.pc_store_0, Shard0.pc_store_1, Shard0.pc_load_1,
   Shard0.pc_store_2, Shard0.pc_store_3, Shard0.pc_shfl_1, Shard0.pc_shfl_2, Shard0.pc_shfl_3,
   Shard0.pc_shfl_4, Shard0.pc_shfl_5, Shard0.pc_store_4, Shard0.pc_bar_0, Shard0.pc_load_2,
   Shard0.pc_shfl_6, Shard0.pc_shfl_7, Shard0.pc_shfl_8, Shard0.pc_shfl_9, Shard0.pc_shfl_10,
   Shard0.pc_store_5, Shard0.pc_bar_1, Shard0.pc_load_3, Shard0.pc_load_4, Shard0.pc_load_5,
   Shard0.pc_load_6, Shard0.pc_store_6, Shard0.pc_load_7, Shard0.pc_load_8, Shard0.pc_load_9,
   Shard1.pc_store_7, Shard1.pc_bar_2, Shard1.pc_exit_0⟩

private theorem pcs_eq : pcs = pcsVal := rfl

theorem noTma : kernel.NoTma := by
  unfold Kernel.NoTma; decide +kernel

theorem tcGroupUniform : kernel.TcGroupUniform := by
  unfold Kernel.TcGroupUniform; decide +kernel

private theorem noBarArrive : kernel.NoBarArrive := by
  unfold Kernel.NoBarArrive; decide +kernel

private theorem bar0_aligned : kernel.alignedAt pcsVal.bar0 = true := by
  simp only [Kernel.alignedAt, pcsVal, kernel, code_bar_0]; rfl

private theorem bar1_aligned : kernel.alignedAt pcsVal.bar1 = true := by
  simp only [Kernel.alignedAt, pcsVal, kernel, code_bar_1]; rfl

private theorem bar2_aligned : kernel.alignedAt pcsVal.bar2 = true := by
  simp only [Kernel.alignedAt, pcsVal, kernel, code_bar_2]; rfl

/-! ### 2. Minimal site-live register facts (semantic anchors only) -/

private def rowBaseFacts (P : Params) (g : Nat) (d : D) : List (Nat × Value) :=
  let tid := g % 256
  let r := row g d.i
  [(reg_param_0, b64 P.I),
   (reg_param_1, b64 P.O),
   (reg_param_3, b32 P.Bt),
   (reg_tid, b32 tid),
   (reg_lane, b32 (tid % 32)),
   (reg_row, b32 r),
   (reg_elem, b32 (4096 * r + 8 * tid)),
   (reg_load_4_addr, b64 (P.W + 16 * tid)),
   (reg_load_7_addr, b64 (P.W + 16 * tid + 4096)),
   (reg_store_4_addr, b32 (P.S + 4 * (tid / 32) + 16384)),
   (reg_store_0_addr, b32 (P.S + 32 * tid)),
   (reg_store_1_addr, b32 (P.S + 32 * tid + 16)),
   (reg_store_2_addr, b32 (P.S + 32 * tid + 8192)),
   (reg_store_3_addr, b32 (P.S + 32 * tid + 8208))]

private def rowBaseRegs : List Nat :=
  [reg_param_0, reg_param_1, reg_param_3, reg_tid, reg_lane, reg_row, reg_elem,
   reg_load_4_addr, reg_load_7_addr, reg_store_4_addr, reg_store_0_addr, reg_store_1_addr,
   reg_store_2_addr, reg_store_3_addr]

private theorem holds_frame_rowBase {R R' : Nat → Option Value} {d : D} {ws : List Nat}
    (h : Holds R (rowBaseFacts P g d)) (hfr : ∀ r, r ∉ ws → R' r = R r)
    (hdisj : (rowBaseRegs.all fun r => !ws.contains r) = true) :
    Holds R' (rowBaseFacts P g d) :=
  holds_frame h hfr (by simpa [rowBaseFacts, rowBaseRegs] using hdisj)

private theorem holds_rowBase_of {R R' : Nat → Option Value} {d : D}
    (h : Holds R (rowBaseFacts P g d)) (heq : ∀ r ∈ rowBaseRegs, R' r = R r) :
    Holds R' (rowBaseFacts P g d) := by
  simp only [rowBaseFacts, Holds] at h ⊢
  refine ⟨(heq _ (by decide)).trans h.1, (heq _ (by decide)).trans h.2.1,
    (heq _ (by decide)).trans h.2.2.1, (heq _ (by decide)).trans h.2.2.2.1,
    (heq _ (by decide)).trans h.2.2.2.2.1, (heq _ (by decide)).trans h.2.2.2.2.2.1,
    (heq _ (by decide)).trans h.2.2.2.2.2.2.1, (heq _ (by decide)).trans h.2.2.2.2.2.2.2.1,
    (heq _ (by decide)).trans h.2.2.2.2.2.2.2.2.1, (heq _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.1,
    (heq _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.1,
    (heq _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (heq _ (by decide)).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, trivial⟩

private def siteFacts (P : Params) (g : Nat) (d : D) : List (Nat × Value) :=
  let tid := g % 256
  let o := off g d.i
  let c := cpair d.tt
  let w := d.raw
  let b := rowBaseFacts P g d
  match d.site with
  | .shfl0 =>
    [(reg_param_0, b64 P.I), (reg_param_1, b64 P.O), (reg_param_2, b64 P.W),
     (reg_param_3, b32 P.Bt), (reg_tid, b32 tid), (reg_shfl_0_val, b32 (tid / 32))]
  | .ldxa =>
    [(reg_load_0_addr, b64 (P.I + o)), (reg_load_0_addr_rhs, b64 o),
     (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .stxa0 =>
    [(reg_store_0_src0, xw d.xa 0), (reg_store_0_src1, xw d.xa 1),
     (reg_store_0_src2, xw d.xa 2), (reg_store_0_src3, xw d.xa 3),
     (reg_store_1_src0, xw d.xa 4), (reg_store_1_src1, xw d.xa 5),
     (reg_store_1_src2, xw d.xa 6), (reg_store_1_src3, xw d.xa 7),
     (reg_ssq_tile0, fmaRun d.xa 8 z0),
     (reg_load_0_addr, b64 (P.I + o)), (reg_load_0_addr_rhs, b64 o),
     (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .stxa1 =>
    [(reg_store_1_src0, xw d.xa 4), (reg_store_1_src1, xw d.xa 5),
     (reg_store_1_src2, xw d.xa 6), (reg_store_1_src3, xw d.xa 7),
     (reg_ssq_tile0, fmaRun d.xa 8 z0),
     (reg_load_0_addr, b64 (P.I + o)), (reg_load_0_addr_rhs, b64 o),
     (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .ldxb =>
    [(reg_load_1_addr, b64 (P.I + o + 4096)), (reg_ssq_tile0, fmaRun d.xa 8 z0),
     (reg_load_0_addr_rhs, b64 o),
     (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .stxb0 =>
    [(reg_store_2_src0, xw d.xb 0), (reg_store_2_src1, xw d.xb 1),
     (reg_store_2_src2, xw d.xb 2), (reg_store_2_src3, xw d.xb 3),
     (reg_store_3_src0, xw d.xb 4), (reg_store_3_src1, xw d.xb 5),
     (reg_store_3_src2, xw d.xb 6), (reg_store_3_src3, xw d.xb 7),
     (reg_shfl_1_src0, ssqV d), (reg_load_0_addr_rhs, b64 o),
     (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .stxb1 =>
    [(reg_store_3_src0, xw d.xb 4), (reg_store_3_src1, xw d.xb 5),
     (reg_store_3_src2, xw d.xb 6), (reg_store_3_src3, xw d.xb 7),
     (reg_shfl_1_src0, ssqV d), (reg_load_0_addr_rhs, b64 o),
     (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .bfa 0 =>
    [(reg_shfl_1_src0, ssqV d), (reg_shfl_1_src1, b32 16),
     (reg_shfl_1_src2, b32 31), (reg_shfl_1_src3, b32 4294967295),
     (reg_load_0_addr_rhs, b64 o), (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .bfa 1 =>
    [(reg_shfl_2_src0, bsumV (ssqV d) d.ra 1), (reg_shfl_2_src1, b32 8),
     (reg_shfl_1_src2, b32 31), (reg_shfl_1_src3, b32 4294967295),
     (reg_load_0_addr_rhs, b64 o), (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .bfa 2 =>
    [(reg_shfl_3_src0, bsumV (ssqV d) d.ra 2), (reg_shfl_3_src1, b32 4),
     (reg_shfl_1_src2, b32 31), (reg_shfl_1_src3, b32 4294967295),
     (reg_load_0_addr_rhs, b64 o), (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .bfa 3 =>
    [(reg_shfl_4_src0, bsumV (ssqV d) d.ra 3), (reg_shfl_4_src1, b32 2),
     (reg_shfl_1_src2, b32 31), (reg_shfl_1_src3, b32 4294967295),
     (reg_load_0_addr_rhs, b64 o), (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .bfa _ =>
    [(reg_shfl_5_src0, bsumV (ssqV d) d.ra 4), (reg_shfl_5_src1, b32 1),
     (reg_shfl_1_src2, b32 31), (reg_shfl_1_src3, b32 4294967295),
     (reg_load_0_addr_rhs, b64 o), (reg_pred_lane_nz, .pred (decide (tid % 32 ≠ 0)))] ++ b
  | .stws =>
    [(reg_store_4_val, bsumV (ssqV d) d.ra 5), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .bar0 =>
    [(reg_bar_0_src0, b32 0), (reg_bar_0_src1, b32 256),
     (reg_pred_warp_gt0, .pred (decide (31 < tid))), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .ldws =>
    [(reg_load_2_addr, b32 (P.S + 4 * (tid % 32) + 16384)), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .bfb 0 =>
    [(reg_shfl_6_src0, d.u), (reg_shfl_6_src1, b32 16),
     (reg_shfl_6_src2, b32 31), (reg_shfl_6_src3, b32 4294967295),
     (reg_pred_lane_nz2, .pred (decide (tid % 32 ≠ 0))), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .bfb 1 =>
    [(reg_shfl_7_src0, bsumV d.u d.rb 1), (reg_shfl_7_src1, b32 8),
     (reg_shfl_6_src2, b32 31), (reg_shfl_6_src3, b32 4294967295),
     (reg_pred_lane_nz2, .pred (decide (tid % 32 ≠ 0))), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .bfb 2 =>
    [(reg_shfl_8_src0, bsumV d.u d.rb 2), (reg_shfl_8_src1, b32 4),
     (reg_shfl_6_src2, b32 31), (reg_shfl_6_src3, b32 4294967295),
     (reg_pred_lane_nz2, .pred (decide (tid % 32 ≠ 0))), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .bfb 3 =>
    [(reg_shfl_9_src0, bsumV d.u d.rb 3), (reg_shfl_9_src1, b32 2),
     (reg_shfl_6_src2, b32 31), (reg_shfl_6_src3, b32 4294967295),
     (reg_pred_lane_nz2, .pred (decide (tid % 32 ≠ 0))), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .bfb _ =>
    [(reg_shfl_10_src0, bsumV d.u d.rb 4), (reg_shfl_10_src1, b32 1),
     (reg_shfl_6_src2, b32 31), (reg_shfl_6_src3, b32 4294967295),
     (reg_pred_lane_nz2, .pred (decide (tid % 32 ≠ 0))), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .stts =>
    [(reg_store_5_addr, b32 (P.S + 16384)), (reg_store_5_val, bsumV d.u d.rb 5),
     (reg_load_0_addr_rhs, b64 o)] ++ b
  | .bar1 =>
    [(reg_bar_1_src0, b32 0), (reg_bar_1_src1, b32 256), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .ldts =>
    [(reg_load_3_addr, b32 (P.S + 16384)), (reg_bar_1_src1, b32 256),
     (reg_load_0_addr_rhs, b64 o)] ++ b
  | .ldwa =>
    [(reg_cpair, c), (reg_bar_1_src1, b32 256), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .ldsa0 =>
    [(reg_load_4_dst0, w.getD 0 (b32 0)), (reg_load_4_dst1, w.getD 1 (b32 0)),
     (reg_load_4_dst2, w.getD 2 (b32 0)), (reg_load_4_dst3, w.getD 3 (b32 0)),
     (reg_cpair, c), (reg_bar_1_src1, b32 256), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .ldsa1 =>
    [(reg_load_5_dst0, d.rs0.getD 0 (b32 0)), (reg_load_5_dst1, d.rs0.getD 1 (b32 0)),
     (reg_load_5_dst2, d.rs0.getD 2 (b32 0)), (reg_load_5_dst3, d.rs0.getD 3 (b32 0)),
     (reg_load_4_dst0, w.getD 0 (b32 0)), (reg_load_4_dst1, w.getD 1 (b32 0)),
     (reg_load_4_dst2, w.getD 2 (b32 0)), (reg_load_4_dst3, w.getD 3 (b32 0)),
     (reg_cpair, c), (reg_bar_1_src1, b32 256), (reg_load_0_addr_rhs, b64 o)] ++ b
  | .stoa =>
    [(reg_store_6_addr, b64 (P.O + o)),
     (reg_store_6_src0, outV w d.rs0 d.rs1 c 0), (reg_store_6_src1, outV w d.rs0 d.rs1 c 1),
     (reg_store_6_src2, outV w d.rs0 d.rs1 c 2), (reg_store_6_src3, outV w d.rs0 d.rs1 c 3),
     (reg_cpair, c), (reg_bar_1_src1, b32 256)] ++ b
  | .ldwb =>
    [(reg_store_6_addr, b64 (P.O + o)), (reg_cpair, c), (reg_bar_1_src1, b32 256)] ++ b
  | .ldsb0 =>
    [(reg_load_7_dst0, w.getD 0 (b32 0)), (reg_load_7_dst1, w.getD 1 (b32 0)),
     (reg_load_7_dst2, w.getD 2 (b32 0)), (reg_load_7_dst3, w.getD 3 (b32 0)),
     (reg_store_6_addr, b64 (P.O + o)), (reg_cpair, c), (reg_bar_1_src1, b32 256)] ++ b
  | .ldsb1 =>
    [(reg_load_8_dst0, d.rs0.getD 0 (b32 0)), (reg_load_8_dst1, d.rs0.getD 1 (b32 0)),
     (reg_load_8_dst2, d.rs0.getD 2 (b32 0)), (reg_load_8_dst3, d.rs0.getD 3 (b32 0)),
     (reg_load_7_dst0, w.getD 0 (b32 0)), (reg_load_7_dst1, w.getD 1 (b32 0)),
     (reg_load_7_dst2, w.getD 2 (b32 0)), (reg_load_7_dst3, w.getD 3 (b32 0)),
     (reg_store_6_addr, b64 (P.O + o)), (reg_cpair, c), (reg_bar_1_src1, b32 256)] ++ b
  | .stob =>
    [(reg_store_7_addr, b64 (P.O + o + 4096)),
     (reg_store_7_src0, outV w d.rs0 d.rs1 c 0), (reg_store_7_src1, outV w d.rs0 d.rs1 c 1),
     (reg_store_7_src2, outV w d.rs0 d.rs1 c 2), (reg_store_7_src3, outV w d.rs0 d.rs1 c 3),
     (reg_bar_1_src1, b32 256)] ++ b
  | .bar2 =>
    [(reg_bar_2_src0, b32 1), (reg_bar_2_src1, b32 256)] ++ b
  | .exit => []

private theorem holds_append (regs : Nat → Option Value) (xs ys : List (Nat × Value)) :
    Holds regs (xs ++ ys) ↔ Holds regs xs ∧ Holds regs ys := by
  induction xs with
  | nil => simp [Holds]
  | cons p xs ih =>
    obtain ⟨r, v⟩ := p
    simp [Holds, ih, and_assoc]

private def code (P : Params) (L : Launch) (g : Nat) : SiteMachine .inline kernel Prod L g where
  D := D
  init := { site := .shfl0 }
  pc := fun d => pcsVal.pc d.site
  sub := D.sub
  acc := D.acc
  AtD d t := t.pc = pcsVal.pc d.site ∧
    t.sub = d.sub ∧ t.acc = d.acc ∧ t.fault = none ∧
    Holds t.regs (siteFacts P g d)
  atD_pc := (·.1)
  atD_fault := (·.2.2.2.1)
  guardOk d := SiteGuardTrue (siteFacts P g d)
  guardOk_sound h hg := guardHolds_of_facts h.2.2.2.2 hg
  inv := Inv P g
  next := next P g

private abbrev Cont (P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) : Prop :=
  (∃ d' t', next P g d e = some (some d') ∧ Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      (code P L g).AtD d' t' ∧ Inv P g d') ∨
    (next P g d e = none ∧ Core.Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u)

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

private theorem atD_of {d : D} {t : TState} (hs : d.sub = 0) (ha : d.acc = [])
    (h : PTX.V5.Cert.At t (pcsVal.pc d.site) (siteFacts P g d)) : (code P L g).AtD d t :=
  ⟨h.1, by rw [h.2.1]; exact hs.symm, by rw [h.2.2.1]; exact ha.symm, h.2.2.2.1, h.2.2.2.2⟩

private theorem site_ok (d : D) (hi : Inv P g d) :
    ∃ ins, kernel.code[pcsVal.pc d.site]? = some ins ∧
      ins.op.isLocal = false ∧ SiteGuardTrue (siteFacts P g d) ins.guard := by
  rcases hs : d.site with _ | _ | _ | _ | _ | _ | _ | k | _ | _ | _ | k | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _
  · exact ⟨_, code_shfl_0, rfl, trivial⟩
  · exact ⟨_, code_load_0, rfl, trivial⟩
  · exact ⟨_, code_store_0, rfl, trivial⟩
  · exact ⟨_, code_store_1, rfl, trivial⟩
  · exact ⟨_, code_load_1, rfl, trivial⟩
  · exact ⟨_, code_store_2, rfl, trivial⟩
  · exact ⟨_, code_store_3, rfl, trivial⟩
  · have hk := hi.bfa _ hs; interval_cases k
    · exact ⟨_, code_shfl_1, rfl, trivial⟩
    · exact ⟨_, code_shfl_2, rfl, trivial⟩
    · exact ⟨_, code_shfl_3, rfl, trivial⟩
    · exact ⟨_, code_shfl_4, rfl, trivial⟩
    · exact ⟨_, code_shfl_5, rfl, trivial⟩
  · exact ⟨_, code_store_4, rfl, trivial⟩
  · exact ⟨_, code_bar_0, rfl, trivial⟩
  · exact ⟨_, code_load_2, rfl, trivial⟩
  · have hk := (hi.bfb _ hs).1; interval_cases k
    · exact ⟨_, code_shfl_6, rfl, trivial⟩
    · exact ⟨_, code_shfl_7, rfl, trivial⟩
    · exact ⟨_, code_shfl_8, rfl, trivial⟩
    · exact ⟨_, code_shfl_9, rfl, trivial⟩
    · exact ⟨_, code_shfl_10, rfl, trivial⟩
  · exact ⟨_, code_store_5, rfl, trivial⟩
  · exact ⟨_, code_bar_1, rfl, trivial⟩
  · exact ⟨_, code_load_3, rfl, trivial⟩
  · exact ⟨_, code_load_4, rfl, trivial⟩
  · exact ⟨_, code_load_5, rfl, trivial⟩
  · exact ⟨_, code_load_6, rfl, trivial⟩
  · exact ⟨_, code_store_6, rfl, trivial⟩
  · exact ⟨_, code_load_7, rfl, trivial⟩
  · exact ⟨_, code_load_8, rfl, trivial⟩
  · exact ⟨_, code_load_9, rfl, trivial⟩
  · exact ⟨_, code_store_7, rfl, trivial⟩
  · exact ⟨_, code_bar_2, rfl, trivial⟩
  · exact ⟨_, code_exit_0, rfl, trivial⟩

private theorem site_tmpl_shfl_bfly {t : TState} {ins : Instr} {pc dd a b c m : Nat}
    {va : Value} {vb : Nat} (hb32 : L.block % 32 = 0)
    (hc : kernel.code[pc]? = some ins)
    (hcode : kernel.code[pc]? = some (Instr.mk none
      (.warp (WarpInstr.mk (.shfl .bfly) (some (.int .b 32)) [some dd]
        [.reg a, .reg b, .reg c] (some (.reg m))))))
    (ha : t.regs a = some va) (hbytes : va.bytes = 4)
    (hb : t.regs b = some (b32 vb)) (hblt : vb < 2 ^ 32)
    (hc' : t.regs c = some (b32 31)) (hm : t.regs m = some (b32 4294967295)) :
    eventTmpl Prod L g t ins.op =
      .shfl .bfly va vb 31 (fun recv _ => PTX.next (setReg t dd recv)) := by
  obtain rfl := Option.some.inj (hc.symm.trans hcode)
  exact holds_shfl_bfly hb32 ha hbytes hb hblt hc' hm

private theorem site_tmpl_aux (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr}
    (hi : Inv P g d) (h : (code P L g).AtD d t) (hc : kernel.code[pcsVal.pc d.site]? = some ins) :
    SiteTmpl P g d (eventTmpl Prod L g t ins.op) := by
  have hB := hpre.hyp.block; have hS := hpre.hyp.shared; have hSE := hpre.hyp.sharedEnd
  have hSA := hpre.hyp.sharedAlign; have hIE := hpre.hyp.inEnd; have hIA := hpre.hyp.inAlign
  have hOE := hpre.hyp.outEnd; have hOA := hpre.hyp.outAlign; have hWE := hpre.hyp.wEnd
  have hWA := hpre.hyp.wAlign; have hb32 : L.block % 32 = 0 := by omega
  have hsub : t.sub = d.sub := h.2.1
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  rcases hs : d.site with _ | _ | _ | _ | _ | _ | _ | k | _ | _ | _ | k | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _
  all_goals simp only [SiteTmpl, hs]
  all_goals rw [hs] at hc
  all_goals simp only [siteFacts, hs] at hF
  · simp only [Holds] at hF
    exact ⟨_, tmpl_shfl_idx (A := Prod) (L := L) (g := g) (p := some _) hc code_shfl_0
      readBits_imm_neg1 (by decide) hb32 (readValue_reg_b32 hF.2.2.2.2.2.1) rfl
      (readBits_imm_nat (by decide)) (readBits_imm_nat (by decide))⟩
  · have hrow := hi.row (by simp [hs, Site.inRow])
    simp only [holds_append, Holds] at hF
    exact ⟨_, by
      rw [tmpl_load_global_vec (A := Prod) (L := L) (g := g) hc code_load_0 (hreg := hF.1.1)
        (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
        (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega)]
      simp [vacc, hsub, DType.width]; rfl⟩
  · have hsub4 := hi.sub.1 (by simp [hs, Site.vec])
    simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨h0, h1, h2, h3, -⟩ := hF.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hs0, -⟩ := hF.2
    interval_cases d.sub
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_0
        (hsub := by simp [hsub]) (hreg := hs0)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h0),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_0
        (hsub := by simp [hsub]) (hreg := hs0)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h1),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_0
        (hsub := by simp [hsub]) (hreg := hs0)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h2),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_0
        (hsub := by simp [hsub]) (hreg := hs0)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h3),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
  · have hsub4 := hi.sub.1 (by simp [hs, Site.vec])
    simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨h0, h1, h2, h3, -⟩ := hF.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs1, -⟩ := hF.2
    interval_cases d.sub
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_1
        (hsub := by simp [hsub]) (hreg := hs1)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h0),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_1
        (hsub := by simp [hsub]) (hreg := hs1)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h1),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_1
        (hsub := by simp [hsub]) (hreg := hs1)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h2),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_1
        (hsub := by simp [hsub]) (hreg := hs1)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h3),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
  · have hrow := hi.row (by simp [hs, Site.inRow])
    simp only [holds_append, Holds] at hF
    exact ⟨_, by simpa [vacc, hsub, Int.toNat_zero, Nat.add_zero, DType.width]
      using (tmpl_load_global_vec (A := Prod) (L := L)
      (g := g) hc code_load_1 (hreg := hF.1.1)
      (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
      (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega))⟩
  · have hsub4 := hi.sub.1 (by simp [hs, Site.vec])
    simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨h0, h1, h2, h3, -⟩ := hF.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs2, -⟩ := hF.2
    interval_cases d.sub
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_2
        (hsub := by simp [hsub]) (hreg := hs2)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h0),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_2
        (hsub := by simp [hsub]) (hreg := hs2)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h1),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_2
        (hsub := by simp [hsub]) (hreg := hs2)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h2),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_2
        (hsub := by simp [hsub]) (hreg := hs2)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h3),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
  · have hsub4 := hi.sub.1 (by simp [hs, Site.vec])
    simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨h0, h1, h2, h3, -⟩ := hF.1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hs3, -⟩ := hF.2
    interval_cases d.sub
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_3
        (hsub := by simp [hsub]) (hreg := hs3)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h0),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_3
        (hsub := by simp [hsub]) (hreg := hs3)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h1),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_3
        (hsub := by simp [hsub]) (hreg := hs3)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h2),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
    · exact ⟨_, by rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc code_store_3
        (hsub := by simp [hsub]) (hreg := hs3)
          (ha := by show _ + 0 < 2 ^ 32; omega)
          (hal := by show (_ + 0) % 16 = 0; omega) (hv := h3),
        storeValue_of_bytes (xw_bytes _ _)]; simp [vacc, hsub, hB, DType.width]; rfl⟩
  · have hk5 := hi.bfa k hs
    interval_cases k <;> simp only [holds_append, Holds] at hF
    · exact ⟨_, site_tmpl_shfl_bfly hb32 hc code_shfl_1 hF.1.1 (ssqV_bytes d)
        hF.1.2.1 (by decide) hF.1.2.2.1 hF.1.2.2.2.1⟩
    · exact ⟨_, site_tmpl_shfl_bfly hb32 hc code_shfl_2 hF.1.1 (bsumV_bytes (ssqV_bytes d) d.ra 1)
        hF.1.2.1 (by decide) hF.1.2.2.1 hF.1.2.2.2.1⟩
    · exact ⟨_, site_tmpl_shfl_bfly hb32 hc code_shfl_3 hF.1.1 (bsumV_bytes (ssqV_bytes d) d.ra 2)
        hF.1.2.1 (by decide) hF.1.2.2.1 hF.1.2.2.2.1⟩
    · exact ⟨_, site_tmpl_shfl_bfly hb32 hc code_shfl_4 hF.1.1 (bsumV_bytes (ssqV_bytes d) d.ra 3)
        hF.1.2.1 (by decide) hF.1.2.2.1 hF.1.2.2.2.1⟩
    · exact ⟨_, site_tmpl_shfl_bfly hb32 hc code_shfl_5 hF.1.1 (bsumV_bytes (ssqV_bytes d) d.ra 4)
        hF.1.2.1 (by decide) hF.1.2.2.1 hF.1.2.2.2.1⟩
  · have hsub0 : t.sub = 0 := hsub.trans (hi.sub.2 (by simp [hs, Site.vec]))
    simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨hv, -⟩ := hF.1; obtain ⟨-, -, -, -, -, -, -, -, -, hst4, -⟩ := hF.2
    exact ⟨_, by
      rw [tmpl_store_shared (A := Prod) (L := L) (g := g) hc code_store_4 (hsub := hsub0)
        (hreg := hst4) (ha := by show _ + 0 < 2 ^ 32; omega)
        (hal := by show (_ + 0) % 4 = 0; omega) (hv := hv)]
      simp only [DType.width]; rw [storeValue_of_bytes (bsumV_bytes (ssqV_bytes d) d.ra 5)]
      simp [hB]; rfl⟩
  · simp only [holds_append, Holds] at hF
    exact ⟨_, by simpa [hB] using (tmpl_bar_sync_n (A := Prod) (L := L) (g := g) hc code_bar_0
      (Ref.readBits_b32 hF.1.1 (by decide)) (by decide) (Ref.readBits_b32 hF.1.2.1 (by decide))
        (by decide))⟩
  · have hsub0 : t.sub = 0 := hsub.trans (hi.sub.2 (by simp [hs, Site.vec]))
    have h8 := hi.ldws hs
    simp only [holds_append, Holds] at hF
    exact ⟨_, by simpa [hB, Nat.add_zero, DType.width] using (tmpl_load_shared (A := Prod)
      (L := L) (g := g) hc code_load_2
      (hsub := hsub0) (hreg := hF.1.1) (ha := by show _ + 0 < 2 ^ 32; omega)
      (hal := by show (_ + 0) % 4 = 0; omega))⟩
  · have hk5 := (hi.bfb k hs).1
    interval_cases k <;> simp only [holds_append, Holds] at hF
    · exact ⟨_, site_tmpl_shfl_bfly hb32 hc code_shfl_6 hF.1.1 (hi.u hs)
        hF.1.2.1 (by decide) hF.1.2.2.1 hF.1.2.2.2.1⟩
    · exact ⟨_, site_tmpl_shfl_bfly hb32 hc code_shfl_7 hF.1.1 (addV_bytes _ _)
        hF.1.2.1 (by decide) hF.1.2.2.1 hF.1.2.2.2.1⟩
    · exact ⟨_, site_tmpl_shfl_bfly hb32 hc code_shfl_8 hF.1.1 (addV_bytes _ _)
        hF.1.2.1 (by decide) hF.1.2.2.1 hF.1.2.2.2.1⟩
    · exact ⟨_, site_tmpl_shfl_bfly hb32 hc code_shfl_9 hF.1.1 (addV_bytes _ _)
        hF.1.2.1 (by decide) hF.1.2.2.1 hF.1.2.2.2.1⟩
    · exact ⟨_, site_tmpl_shfl_bfly hb32 hc code_shfl_10 hF.1.1 (addV_bytes _ _)
        hF.1.2.1 (by decide) hF.1.2.2.1 hF.1.2.2.2.1⟩
  · have hsub0 : t.sub = 0 := hsub.trans (hi.sub.2 (by simp [hs, Site.vec]))
    simp only [holds_append, Holds] at hF
    exact ⟨_, by
      rw [tmpl_store_shared (A := Prod) (L := L) (g := g) hc code_store_5 (hsub := hsub0)
        (hreg := hF.1.1) (ha := by show _ + 0 < 2 ^ 32; omega)
        (hal := by show (_ + 0) % 4 = 0; omega) (hv := hF.1.2.1)]
      simp only [DType.width]; rw [storeValue_of_bytes (addV_bytes _ _)]
      simp [hB]; rfl⟩
  · simp only [holds_append, Holds] at hF
    exact ⟨_, by simpa [hB] using (tmpl_bar_sync_n (A := Prod) (L := L) (g := g) hc code_bar_1
      (Ref.readBits_b32 hF.1.1 (by decide)) (by decide) (Ref.readBits_b32 hF.1.2.1 (by decide))
        (by decide))⟩
  · have hsub0 : t.sub = 0 := hsub.trans (hi.sub.2 (by simp [hs, Site.vec]))
    simp only [holds_append, Holds] at hF
    exact ⟨_, by simpa [hB, Nat.add_zero, DType.width] using (tmpl_load_shared (A := Prod)
      (L := L) (g := g) hc code_load_3
      (hsub := hsub0) (hreg := hF.1.1) (ha := by show _ + 0 < 2 ^ 32; omega)
      (hal := by show (_ + 0) % 4 = 0; omega))⟩
  · simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨-, -, -, -, -, -, -, hld4, -⟩ := hF.2
    exact ⟨_, by
      rw [tmpl_load_global_vec (A := Prod) (L := L) (g := g) hc code_load_4 (hreg := hld4)
        (ha := by show _ + 0 < 2 ^ 64; omega) (hal := by show (_ + 0) % 16 = 0; omega)]
      simp [vacc, hsub, DType.width]; rfl⟩
  · simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hs0, -⟩ := hF.2
    exact ⟨_, by
      rw [tmpl_load_shared_vec (A := Prod) (L := L) (g := g) hc code_load_5 (hreg := hs0)
        (ha := by show _ + 0 < 2 ^ 32; omega) (hal := by show (_ + 0) % 16 = 0; omega)]
      simp [vacc, hsub, hB, DType.width]; rfl⟩
  · simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs1, -⟩ := hF.2
    exact ⟨_, by simpa [vacc, hsub, hB, Int.toNat_zero, Nat.add_zero, DType.width]
      using (tmpl_load_shared_vec (A := Prod)
      (L := L) (g := g) hc code_load_6 (hreg := hs1) (ha := by show _ + 0 < 2 ^ 32; omega)
      (hal := by show (_ + 0) % 16 = 0; omega))⟩
  · have hrow := hi.row (by simp [hs, Site.inRow])
    have hsub4 := hi.sub.1 (by simp [hs, Site.vec])
    simp only [holds_append, Holds] at hF
    obtain ⟨haddr, h0, h1, h2, h3, -⟩ := hF.1
    interval_cases d.sub
    · exact ⟨_, by
        rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_6
          (hsub := by simp [hsub]) (hreg := haddr)
          (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
          (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h0)]
        simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
        simp [vacc, hsub]; rfl⟩
    · exact ⟨_, by
        rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_6
          (hsub := by simp [hsub]) (hreg := haddr)
          (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
          (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h1)]
        simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
        simp [vacc, hsub]; rfl⟩
    · exact ⟨_, by
        rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_6
          (hsub := by simp [hsub]) (hreg := haddr)
          (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
          (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h2)]
        simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
        simp [vacc, hsub]; rfl⟩
    · exact ⟨_, by
        rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_6
          (hsub := by simp [hsub]) (hreg := haddr)
          (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
          (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h3)]
        simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
        simp [vacc, hsub]; rfl⟩
  · simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨-, -, -, -, -, -, -, -, hld7, -⟩ := hF.2
    exact ⟨_, by simpa [vacc, hsub, Int.toNat_zero, Nat.add_zero, DType.width]
      using (tmpl_load_global_vec (A := Prod) (L := L)
      (g := g) hc code_load_7 (hreg := hld7) (ha := by show _ + 0 < 2 ^ 64; omega)
      (hal := by show (_ + 0) % 16 = 0; omega))⟩
  · simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs2, -⟩ := hF.2
    exact ⟨_, by simpa [vacc, hsub, hB, Int.toNat_zero, Nat.add_zero, DType.width]
      using (tmpl_load_shared_vec (A := Prod)
      (L := L) (g := g) hc code_load_8 (hreg := hs2) (ha := by show _ + 0 < 2 ^ 32; omega)
      (hal := by show (_ + 0) % 16 = 0; omega))⟩
  · simp only [rowBaseFacts, holds_append, Holds] at hF
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hs3, -⟩ := hF.2
    exact ⟨_, by simpa [vacc, hsub, hB, Int.toNat_zero, Nat.add_zero, DType.width]
      using (tmpl_load_shared_vec (A := Prod)
      (L := L) (g := g) hc code_load_9 (hreg := hs3) (ha := by show _ + 0 < 2 ^ 32; omega)
      (hal := by show (_ + 0) % 16 = 0; omega))⟩
  · have hrow := hi.row (by simp [hs, Site.inRow])
    have hsub4 := hi.sub.1 (by simp [hs, Site.vec])
    simp only [holds_append, Holds] at hF
    obtain ⟨haddr, h0, h1, h2, h3, -⟩ := hF.1
    interval_cases d.sub
    · exact ⟨_, by
        rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_7
          (hsub := by simp [hsub]) (hreg := haddr)
          (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
          (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h0)]
        simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
        simp [vacc, hsub]; rfl⟩
    · exact ⟨_, by
        rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_7
          (hsub := by simp [hsub]) (hreg := haddr)
          (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
          (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h1)]
        simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
        simp [vacc, hsub]; rfl⟩
    · exact ⟨_, by
        rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_7
          (hsub := by simp [hsub]) (hreg := haddr)
          (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
          (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h2)]
        simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
        simp [vacc, hsub]; rfl⟩
    · exact ⟨_, by
        rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_7
          (hsub := by simp [hsub]) (hreg := haddr)
          (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
          (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h3)]
        simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
        simp [vacc, hsub]; rfl⟩
  · simp only [holds_append, Holds] at hF
    exact ⟨_, by simpa [hB] using (tmpl_bar_sync_n (A := Prod) (L := L) (g := g) hc code_bar_2
      (Ref.readBits_b32 hF.1.1 (by decide)) (by decide) (Ref.readBits_b32 hF.1.2.1 (by decide))
      (by decide))⟩
  · exact tmpl_ret (A := Prod) (L := L) (g := g) hc code_exit_0

private theorem tmplOk (hpre : Pre P L mem0) : (code P L g).TmplOk := fun d t ins hat hi hc _ => by
  have hm := site_tmpl_aux hpre hi hat hc
  rcases hs : d.site <;> simp only [SiteTmpl, hs] at hm <;>
    (first | rw [hm] | obtain ⟨_, h'⟩ := hm; rw [h']) <;> simp

section

variable {t : TState}

private theorem afterLoad_mid {ds : List Nat} {bs : List (Option Byte)} {v : Value}
    (hv : rebuild 3 bs = .ok v) (h : t.sub + 1 < ds.length) :
    afterLoad t ds bs = { t with sub := t.sub + 1, acc := t.acc ++ [v] } := by
  simp [afterLoad, hv, h]

private theorem afterLoad_last {ds : List Nat} {bs : List (Option Byte)} {v : Value}
    (hv : rebuild 3 bs = .ok v) (h : ¬ t.sub + 1 < ds.length) :
    afterLoad t ds bs = { setRegs t ds (t.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] } :=
      by
  simp [afterLoad, hv, h]

private theorem afterLoad_fault {ds : List Nat} {bs : List (Option Byte)} {f : Fault}
    (hv : rebuild 3 bs = .error f) : (afterLoad t ds bs).fault = some f := by
  simp [afterLoad, hv]

private theorem afterStore_mid {srcs : List Opnd} (h : t.sub + 1 < srcs.length) :
    afterStore t srcs = { t with sub := t.sub + 1 } := by
  simp [afterStore, h]

private theorem afterStore_last {srcs : List Opnd} (h : ¬ t.sub + 1 < srcs.length) :
    afterStore t srcs = { t with pc := t.pc + 1, sub := 0 } := by
  simp [afterStore, h]

end

/-! ### 3. Vector load / store generic mid-step helpers -/

private theorem siteFacts_sub_acc (d : D) (s : Nat) (a : List Value) :
    siteFacts P g { d with sub := s, acc := a } = siteFacts P g d := by
  rcases d with ⟨site, sub, acc, i, raw, rs0, rs1, xa, xb, ra, u, rb, tt⟩
  cases site <;> rfl

private theorem step_load_mid {d : D} {t u : TState} {e : Event} {a : Acc} {ds : List Nat}
    {k : List Value → Option D} (hv : d.site.vload = true)
    (hn : ∀ e, next P g d e = loadNext d e k) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hl : ds.length = 4) (hsub : d.sub + 1 < 4)
    (hf : Fires (pcsVal.pc d.site) (.read a (afterLoad t ds)) e (some u)) :
    Cont P L g d e u := by
  obtain ⟨bs, -, rfl, hu⟩ := hf
  cases hu
  cases hb : rebuild 3 bs with
  | error f =>
    exact .inr ⟨by simp [hn, loadNext, hb],
      Core.Machine.dead_of_fault (f := f) (afterLoad_fault hb)⟩
  | ok v =>
    have hlt : t.sub + 1 < ds.length := by rw [h.2.1, hl]; exact hsub
    refine .inl ⟨{ d with sub := d.sub + 1, acc := d.acc ++ [v] }, afterLoad t ds bs,
      by simp [hn, loadNext, hb, hsub], .refl,
      ⟨by rw [afterLoad_mid hb hlt]; exact h.1,
       by rw [afterLoad_mid hb hlt]; exact congrArg (· + 1) h.2.1,
       by rw [afterLoad_mid hb hlt]; exact congrArg (· ++ [v]) h.2.2.1,
       by rw [afterLoad_mid hb hlt]; exact h.2.2.2.1,
       by rw [afterLoad_mid hb hlt]; show Holds t.regs (siteFacts P g { d with sub := _, acc := _ })
          rw [siteFacts_sub_acc]; exact h.2.2.2.2⟩, ?_⟩
    refine ⟨⟨fun _ => hsub, fun hv' => by
      exfalso; cases hs : d.site <;> simp_all [Site.vload, Site.vec]⟩, ?_,
      hi.row, hi.exit, hi.bfa, hi.bfb, hi.ldws, hi.stts, hi.stws, hi.u, hi.raw⟩
    have ha := hi.acc
    simp only [hv, ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at ha ⊢
    omega

private theorem load_last {d : D} {t u : TState} {e : Event} {a : Acc} {ds : List Nat}
    {k : List Value → Option D}
    (hn : ∀ e, next P g d e = loadNext d e k) (h : (code P L g).AtD d t)
    (hl : ds.length = 4) (h3 : d.sub = 3)
    (hf : Fires (pcsVal.pc d.site) (.read a (afterLoad t ds)) e (some u)) :
    ∃ bs, e = ⟨pcsVal.pc d.site, .rd a bs⟩ ∧
      ((next P g d e = none ∧ Core.Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) ∨
        ∃ v, next P g d e = (k (d.acc ++ [v])).map some ∧
          u = { setRegs t ds (d.acc ++ [v]) with pc := t.pc + 1, sub := 0, acc := [] }) := by
  obtain ⟨bs, -, rfl, hu⟩ := hf
  cases hu
  refine ⟨bs, rfl, ?_⟩
  cases hb : rebuild 3 bs with
  | error f =>
    exact .inl ⟨by simp [hn, loadNext, hb],
      Core.Machine.dead_of_fault (f := f) (afterLoad_fault hb)⟩
  | ok v =>
    refine .inr ⟨v, by simp [hn, loadNext, hb, h3], ?_⟩
    have htsub : t.sub = d.sub := h.2.1
    have hlt : ¬ t.sub + 1 < ds.length := by omega
    rw [afterLoad_last hb hlt, h.2.2.1]

private theorem step_store_mid {d d' : D} {t u : TState} {e : Event} {a : Acc} {bs : List Byte}
    {srcs : List Opnd} (hvec : d.site.vec = true) (hnv : d.site.vload = false)
    (hn : next P g d e = storeNext d d') (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hl : srcs.length = 4) (hsub : d.sub + 1 < 4)
    (hf : Fires (pcsVal.pc d.site) (.write a bs (afterStore t srcs)) e (some u)) :
    Cont P L g d e u := by
  obtain ⟨rfl, hu⟩ := hf
  cases hu
  have htsub : t.sub = d.sub := h.2.1
  have hlt : t.sub + 1 < srcs.length := by omega
  refine .inl ⟨{ d with sub := d.sub + 1 }, afterStore t srcs,
    by simp [hn, storeNext, hsub], .refl,
    ⟨by rw [afterStore_mid hlt]; exact h.1,
     by rw [afterStore_mid hlt]; exact congrArg (· + 1) h.2.1,
     by rw [afterStore_mid hlt]; exact h.2.2.1,
     by rw [afterStore_mid hlt]; exact h.2.2.2.1,
     by rw [afterStore_mid hlt]
        show Holds t.regs (siteFacts P g { d with sub := d.sub + 1, acc := d.acc })
        rw [siteFacts_sub_acc]; exact h.2.2.2.2⟩, ?_⟩
  refine ⟨⟨fun _ => hsub, fun hv' => by simp [hvec] at hv'⟩, ?_,
    hi.row, hi.exit, hi.bfa, hi.bfb, hi.ldws, hi.stts, hi.stws, hi.u, hi.raw⟩
  have ha := hi.acc
  simpa [hnv] using ha

/-! ### 4. Footprint runner, `start`, and pure / butterfly / scalar site steps -/

private theorem run_fp (L : Launch) (g : Nat) {startPc endPc : Nat} {path : List (Nat × Instr)}
    {t : TState} {init out : List (Nat × Value)} {cf' : Option Bool}
    (htbl : checkCodeTable kernel path) (hpc : t.pc = startPc) (hsub : t.sub = 0)
    (hacc : t.acc = []) (hf : t.fault = none) (hinit : Holds t.regs init)
    (hev : execPath Prod L g path ⟨startPc, toRegsOver init t.regs, t.cf, 0, [], none⟩ =
      some ⟨endPc, toRegsOver out t.regs, cf', 0, [], none⟩) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      t'.pc = endPc ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      t'.regs = toRegsOver out t.regs ∧
      (∀ r, r ∉ out.map Prod.fst → t'.regs r = t.regs r) := by
  have hinitCert : PTX.V5.Cert.Holds t.regs init := by
    clear hev
    induction init with
    | nil => trivial
    | cons fact rest ih =>
      obtain ⟨r, v⟩ := fact
      exact ⟨hinit.1, ih hinit.2⟩
  obtain ⟨t', hrun, h1, h2, h3, h4, h5, h6⟩ :=
    runPath_footprint htbl hpc hf hinitCert (by rw [hsub, hacc]; exact hev)
  exact ⟨t', V5.Core.run_rtg hrun, h1, h2, h3, h4, h5, h6⟩

private theorem tid_sreg (hpre : Pre P L mem0) :
    sregValue L g { name := .tid, dim := some .x } = some (g % 256) := by
  have htid := Launch.oneDim_tidOf hpre.hyp.oneDimLaunch.1 g
  simp [sregValue, htid, hpre.hyp.block, Dim3.get]

private theorem prod_mem (L : Launch) (g : Nat) (t : TState) (m : MemAccess) :
    execLocalA Prod L g t (.mem m) = execLocal L g t (.mem m) :=
  Core.execLocalA_of_noSeg_noRule
      ((by v5_hooks_off : Core.NoSegments Prod).segFreeAt)
    (localRule_none (by simp [Assumption.FloatForm.ofOp]) (by simp [Assumption.ApproxForm.ofOp])
      L g t)

private theorem prod_move (L : Launch) (g : Nat) (t : TState) (m : MoveInstr) :
    execLocalA Prod L g t (.move m) = execLocal L g t (.move m) :=
  Core.execLocalA_of_noSeg_noRule
      ((by v5_hooks_off : Core.NoSegments Prod).segFreeAt)
    (localRule_none (by simp [Assumption.FloatForm.ofOp]) (by simp [Assumption.ApproxForm.ofOp])
      L g t)

private theorem prod_int (L : Launch) (g : Nat) (t : TState) (i : IntInstr) :
    execLocalA Prod L g t (.int i) = execLocal L g t (.int i) :=
  Core.execLocalA_of_noSeg_noRule
      ((by v5_hooks_off : Core.NoSegments Prod).segFreeAt)
    (localRule_none (by simp [Assumption.FloatForm.ofOp]) (by simp [Assumption.ApproxForm.ofOp])
      L g t)

private theorem prod_bra (L : Launch) (g : Nat) (t : TState) (target : Nat) (u : Bool) :
    execLocalA Prod L g t (.bra target u) = execLocal L g t (.bra target u) :=
  Core.execLocalA_of_noSeg_noRule
      ((by v5_hooks_off : Core.NoSegments Prod).segFreeAt) (localRule_bra L g t target u)

private theorem ctaid_sreg (hpre : Pre P L mem0) :
    sregValue L g { name := .ctaid, dim := some .x } = some (g / 256) := by
  have hcta := Launch.oneDim_ctaidOf hpre.hyp.oneDimLaunch.1 (g / L.block)
  have hB := hpre.hyp.block
  rw [hB] at hcta
  simp [sregValue, hB, hcta, Dim3.get]

private theorem start (hpre : Pre P L mem0) :
    ∃ t, Relation.ReflTransGen (Tau kernel Prod L g) {} t ∧
      (code P L g).AtD (code P L g).init t ∧ Inv P g (code P L g).init := by
  have hsr := tid_sreg (g := g) hpre
  have hBt := hpre.hyp.batch
  have hIE := hpre.hyp.inEnd; have hOE := hpre.hyp.outEnd; have hWE := hpre.hyp.wEnd
  have hev : ∃ t', execPath Prod L g path_entry_0 {} = some t' ∧
      PTX.V5.Cert.At t' (pcsVal.pc .shfl0) (siteFacts P g { site := .shfl0 }) := by
    apply Exists.intro
    refine ⟨?_, ?_⟩
    · dsimp only [path_entry_0]
      pcc_run [prod_mem, prod_move, prod_int, hsr,
        hpre.hyp.param0, hpre.hyp.param1, hpre.hyp.param2, hpre.hyp.param3]
    · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
      simp only [siteFacts, Holds, reg_param_0, reg_param_1, reg_param_2, reg_param_3, reg_tid,
        reg_shfl_0_val, toRegs_cons, Nat.reduceBEq,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, b32, b64, trunc64_idem,
        trunc32_ofNat_lt (by omega : P.Bt < 2 ^ 32),
        trunc32_ofNat_lt (by omega : g % 256 < 2 ^ 32), true_and, and_true]
      simp only [Option.some.injEq, Value.bits.injEq, true_and]; apply BitVec.eq_of_toNat_eq
      rw [show (truncBits 32 (BitVec.ofInt 64 5)).toNat = 5 by decide]
      simp only [show ¬ 32 ≤ 5 by decide, ↓reduceIte, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      have h1 : g % 256 < 2 ^ 64 := by omega
      have h4 : g % 256 / 32 < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h4]
  obtain ⟨t', hev, hAt⟩ := hev
  refine ⟨t', V5.Core.run_rtg (runPath_generic path_entry_0_ok hev), atD_of rfl rfl hAt, ?_⟩
  show Inv P g { site := .shfl0 }
  exact ⟨⟨by simp [Site.vec], fun _ => rfl⟩, rfl, by simp [Site.inRow], by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

private theorem toSigned32_lt_iff {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (toSigned 32 (BitVec.ofNat 64 a) < toSigned 32 (BitVec.ofNat 64 b)) ↔ a < b := by
  have ha64 : a < 2 ^ 64 := by omega
  have hb64 : b < 2 ^ 64 := by omega
  simp only [toSigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64]
  split_ifs <;> omega

private theorem toSigned32_ge_iff {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (toSigned 32 (BitVec.ofNat 64 a) ≥ toSigned 32 (BitVec.ofNat 64 b)) ↔ b ≤ a := by
  have ha64 : a < 2 ^ 64 := by omega
  have hb64 : b < 2 ^ 64 := by omega
  simp only [toSigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64]
  split_ifs <;> omega

private theorem toSigned32_ofNat_lt {a : Nat} (ha : a < 2 ^ 31) :
    toSigned 32 (BitVec.ofNat 64 a) = (a : Int) := by
  have ha64 : a < 2 ^ 64 := by omega
  simp only [toSigned, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64]
  split_ifs <;> omega

private theorem step_setp_ge_s32 {t : TState} {p a b va vb : Nat}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.int ⟨.setp .ge none, .int .s 32, false, [some p], [.reg a, .reg b]⟩)))
    (hf : t.fault = none) (ha : t.regs a = some (b32 va)) (hb : t.regs b = some (b32 vb))
    (hva : va < 2 ^ 31) (hvb : vb < 2 ^ 31) :
    Tau kernel Prod L g t (PTX.next (setReg t p (.pred (decide (vb ≤ va))))) :=
  tau_of_execLocalA hc hf rfl (by
    rw [prod_int]
    have hcmp : PTX.compare .ge .s 32 (BitVec.ofNat 64 va) (BitVec.ofNat 64 vb) =
        decide (vb ≤ va) := by
      simp only [PTX.compare, toSigned32_ofNat_lt hva, toSigned32_ofNat_lt hvb,
        ge_iff_le, Nat.cast_le]
    simp [execLocal, Op.rule, IntInstr.rule, DType.intLanes?, DType.kind?, Cmp.intOk, execInt,
      readBits, readReg, ha, hb, DType.width, pure, Except.pure, bind, Except.bind, b32,
      trunc32_ofNat_lt (by omega : va < 2 ^ 32), trunc32_ofNat_lt (by omega : vb < 2 ^ 32), hcmp])

private theorem step_setp_lt_s32 {t : TState} {p a b va vb : Nat}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.int ⟨.setp .lt none, .int .s 32, false, [some p], [.reg a, .reg b]⟩)))
    (hf : t.fault = none) (ha : t.regs a = some (b32 va)) (hb : t.regs b = some (b32 vb))
    (hva : va < 2 ^ 31) (hvb : vb < 2 ^ 31) :
    Tau kernel Prod L g t (PTX.next (setReg t p (.pred (decide (va < vb))))) :=
  tau_of_execLocalA hc hf rfl (by
    rw [prod_int]
    have hcmp : PTX.compare .lt .s 32 (BitVec.ofNat 64 va) (BitVec.ofNat 64 vb) =
        decide (va < vb) := by
      simp only [PTX.compare, toSigned32_ofNat_lt hva, toSigned32_ofNat_lt hvb, Nat.cast_lt]
    simp [execLocal, Op.rule, IntInstr.rule, DType.intLanes?, DType.kind?, Cmp.intOk, execInt,
      readBits, readReg, ha, hb, DType.width, pure, Except.pure, bind, Except.bind, b32,
      trunc32_ofNat_lt (by omega : va < 2 ^ 32), trunc32_ofNat_lt (by omega : vb < 2 ^ 32), hcmp])

private theorem step_bra_take {t : TState} {p target : Nat}
    (hc : kernel.code[t.pc]? = some (Instr.mk (some (p, false)) (.bra target false)))
    (hf : t.fault = none) (hp : t.regs p = some (.pred true)) :
    Tau kernel Prod L g t { t with pc := target } := by
  simp only [Tau, out, hf, hc, guardHolds, readReg, hp, pure, Except.pure, bind, Except.bind,
    Bool.bne_false, ↓reduceIte, Op.isLocal, prod_bra, execLocal, Op.rule, execBranch]

private theorem step_bra_skip {t : TState} {p target : Nat}
    (hc : kernel.code[t.pc]? = some (Instr.mk (some (p, false)) (.bra target false)))
    (hf : t.fault = none) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hp : t.regs p = some (.pred false)) :
    Tau kernel Prod L g t (PTX.next t) := by
  simp only [Tau, out, hf, hc, guardHolds, readReg, hp, pure, Except.pure, bind, Except.bind,
    bne_self_eq_false, PTX.skip]
  cases t; simp_all [PTX.next]

private theorem trunc32_ofInt_nat {i : Int} {n : Nat} (hi : i = n) (hn : n < 2 ^ 32) :
    truncBits 32 (BitVec.ofInt 64 i) = BitVec.ofNat 64 n := by
  subst hi; rw [BitVec.ofInt_natCast]; exact trunc32_ofNat_lt hn

private theorem trunc64_ofInt_nat {i : Int} {n : Nat} (hi : i = n) :
    truncBits 64 (BitVec.ofInt 64 i) = BitVec.ofNat 64 n := by
  subst hi; rw [BitVec.ofInt_natCast]; exact trunc64_idem _

private theorem step_shfl0 (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t u : TState}
    {ins : Instr} {e : Event} (hs : d.site = .shfl0) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hB := hpre.hyp.block; have hS := hpre.hyp.shared; have hSE := hpre.hyp.sharedEnd
  have hBt := hpre.hyp.batch; have hIE := hpre.hyp.inEnd; have hOE := hpre.hyp.outEnd
  have hWE := hpre.hyp.wEnd; have hb32 : L.block % 32 = 0 := by omega
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  rw [hs] at hc; simp only [siteFacts, hs, Holds] at hF
  obtain ⟨hI, hO, hW, hBtR, htid, hval, -⟩ := hF
  have htm := tmpl_shfl_idx (A := Prod) (L := L) (g := g) (p := some reg_shfl_0_dst1)
    hc code_shfl_0 readBits_imm_neg1 (by decide) hb32
    (readValue_reg_b32 hval) rfl (readBits_imm_nat (by decide)) (readBits_imm_nat (by decide))
  rw [htm] at hf
  obtain ⟨recv, ok, rfl, hu⟩ := hf
  cases hu
  have hpc : (PTX.next (setReg (setReg t reg_shfl_0_dst0 recv) reg_shfl_0_dst1 (.pred ok))).pc =
      7 := by
    have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_0] at this
    simp [PTX.next, setReg, this]
  have hsub : (PTX.next (setReg (setReg t reg_shfl_0_dst0 recv) reg_shfl_0_dst1 (.pred ok))).sub =
      0 := by
    have := h.2.1; have h0 := hi.sub.2 (by simp [hs, Site.vec])
    change t.sub = d.sub at this; simp [PTX.next, setReg]; omega
  have hacc : (PTX.next (setReg (setReg t reg_shfl_0_dst0 recv) reg_shfl_0_dst1 (.pred ok))).acc =
      [] := by
    have := h.2.2.1; have ha := hi.acc; simp [hs, Site.vload] at ha
    simp [PTX.next, setReg]; rw [this]; exact ha
  have hflt : (PTX.next (setReg (setReg t reg_shfl_0_dst0 recv) reg_shfl_0_dst1 (.pred ok))).fault =
      none := by simp [PTX.next, setReg, h.2.2.2.1]
  have hcta := ctaid_sreg (g := g) hpre
  have hgcta : g / 256 < 152 := by
    have hG := hpre.hyp.grid; unfold Launch.threads at hg; rw [hG, hB] at hg; omega
  let t0 := PTX.next (setReg (setReg t reg_shfl_0_dst0 recv) reg_shfl_0_dst1 (.pred ok))
  -- PC 7: mov.u32 reg_row, %ctaid.x
  have hp1_1 : checkCodeTable kernel (path_entry_1.take 1) := by
    have h := path_entry_1_ok; unfold checkCodeTable at h ⊢
    rw [List.map_take, List.map_take]; exact congrArg (List.take 1) h
  obtain ⟨t1, hrun0, hpc1, hsub1, hacc1, hf1, hregs1, hfr1⟩ :=
    run_fp L g hp1_1 (t := t0) hpc hsub hacc hflt (init := []) trivial
      (by dsimp only [path_entry_1, List.take]
          pcc_run [prod_move, hcta, trunc32_ofNat_lt (by omega : g / 256 < 2 ^ 32)])
  have hrow1 : t1.regs reg_row = some (b32 (g / 256)) := by
    rw [hregs1]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
  have hBt1 : t1.regs reg_param_3 = some (b32 P.Bt) :=
    (hfr1 _ (by simp)).trans (by simp [t0, PTX.next, setReg, Function.update_of_ne, hBtR])
  by_cases hlt : g / 256 < P.Bt
  · have s1 : Tau kernel Prod L g t1 (PTX.next (setReg t1 2 (.pred false))) := by
      have := step_setp_ge_s32 (L := L) (g := g)
        (by rw [hpc1]; exact codeTable_at path_entry_1_ok (i := 1) rfl) hf1
        hrow1 hBt1 (by omega) (by omega)
      rwa [decide_eq_false (by omega : ¬ P.Bt ≤ g / 256)] at this
    let t2 := PTX.next (setReg t1 2 (.pred false))
    have s2 : Tau kernel Prod L g t2 (PTX.next t2) :=
      step_bra_skip
        (by simp [t2, PTX.next, setReg, hpc1]; exact codeTable_at path_entry_1_ok (i := 2) rfl)
        (by simp [t2, PTX.next, setReg, hf1]) (by simp [t2, PTX.next, setReg, hsub1])
        (by simp [t2, PTX.next, setReg, hacc1]) (by simp [t2, PTX.next, setReg])
    let t3 := PTX.next t2
    have hpc3 : t3.pc = 10 := by simp [t3, t2, PTX.next, setReg, hpc1]
    have hsub3 : t3.sub = 0 := by simp [t3, t2, PTX.next, setReg, hsub1]
    have hacc3 : t3.acc = [] := by simp [t3, t2, PTX.next, setReg, hacc1]
    have hf3 : t3.fault = none := by simp [t3, t2, PTX.next, setReg, hf1]
    have hinit : Holds t3.regs
        [(reg_param_0, b64 P.I), (reg_param_1, b64 P.O), (reg_param_2, b64 P.W),
         (reg_param_3, b32 P.Bt), (reg_tid, b32 (g % 256)), (reg_shfl_0_val, b32 (g % 256 / 32)),
         (reg_row, b32 (g / 256))] := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · simp only [t3, t2, PTX.next, setReg, Function.update_of_ne (by decide : reg_param_0 ≠ 2)]
        exact (hfr1 _ (by simp)).trans (by simp [t0, PTX.next, setReg, Function.update_of_ne, hI])
      · simp only [t3, t2, PTX.next, setReg, Function.update_of_ne (by decide : reg_param_1 ≠ 2)]
        exact (hfr1 _ (by simp)).trans (by simp [t0, PTX.next, setReg, Function.update_of_ne, hO])
      · simp only [t3, t2, PTX.next, setReg, Function.update_of_ne (by decide : reg_param_2 ≠ 2)]
        exact (hfr1 _ (by simp)).trans (by simp [t0, PTX.next, setReg, Function.update_of_ne, hW])
      · simp only [t3, t2, PTX.next, setReg, Function.update_of_ne (by decide : reg_param_3 ≠ 2)]
        exact hBt1
      · simp only [t3, t2, PTX.next, setReg, Function.update_of_ne (by decide : reg_tid ≠ 2)]
        exact (hfr1 _ (by simp)).trans (by simp [t0, PTX.next, setReg, Function.update_of_ne, htid])
      · simp only [t3, t2, PTX.next, setReg, Function.update_of_ne (by decide : reg_shfl_0_val ≠ 2)]
        exact (hfr1 _ (by simp)).trans (by simp [t0, PTX.next, setReg, Function.update_of_ne, hval])
      · simp only [t3, t2, PTX.next, setReg, Function.update_of_ne (by decide : reg_row ≠ 2)]
        exact hrow1
    obtain ⟨t', hrun3, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
      run_fp L g (checkCodeTable_append path_entry_2_ok path_entry_3_ok)
        hpc3 hsub3 hacc3 hf3 hinit
        (by
          dsimp only [path_entry_2, path_entry_3]
          pcc_run [prod_move, prod_int, hS,
            trunc32_ofNat_lt (by omega : g / 256 < 2 ^ 32),
            trunc32_ofNat_lt (by omega : P.Bt < 2 ^ 32),
            trunc32_ofNat_lt (by omega : g % 256 < 2 ^ 32),
            trunc32_ofNat_lt (by omega : P.S < 2 ^ 32)])
    have hrun : Relation.ReflTransGen (Tau kernel Prod L g) t0 t' :=
      (hrun0.trans (.single s1)).trans ((Relation.ReflTransGen.single s2).trans hrun3)
    have hsub0 : d.sub = 0 := hi.sub.2 (by simp [hs, Site.vec])
    refine .inl ⟨{ d with site := .ldxa, i := 0 }, t', by simp [next, hs, hlt], hrun,
      atD_of hsub0 (by
        have := hi.acc; simp [hs, Site.vload] at this; exact this)
        ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
    · rw [hregs']
      simp only [siteFacts, rowBaseFacts, holds_append, Holds, b32, b64, off, row,
        Nat.mul_zero, Nat.add_zero]
      have ht1 : g % 256 < 2 ^ 32 := by omega
      have ht2 : 8 * (g % 256) < 4096 := by omega
      have hmod31 : ∀ n, n &&& 31 = n % 32 := fun n => Nat.and_two_pow_sub_one_eq_mod n 5
      have hlor : g / 256 * 4096 ||| g % 256 * 8 = g / 256 * 4096 + g % 256 * 8 := by
        rw [Nat.mul_comm (g % 256) 8]; exact lor_4096 ht2
      have hbv := fun {a b : BitVec 64} (h : a.toNat = b.toNat) =>
        congrArg (fun x => some (Value.bits 64 x)) (BitVec.eq_of_toNat_eq h)
      have hbv32 := fun {a b : BitVec 64} (h : a.toNat = b.toNat) =>
        congrArg (fun x => some (Value.bits 32 x)) (BitVec.eq_of_toNat_eq h)
      have ht0 := trunc32_ofInt_nat (i := 0) (n := 0) rfl (by omega)
      have ht2c := trunc32_ofInt_nat (i := 2) (n := 2) rfl (by omega)
      have ht3c := trunc32_ofInt_nat (i := 3) (n := 3) rfl (by omega)
      have ht5c := trunc32_ofInt_nat (i := 5) (n := 5) rfl (by omega)
      have ht12c := trunc32_ofInt_nat (i := 12) (n := 12) rfl (by omega)
      have ht16c := trunc32_ofInt_nat (i := 16) (n := 16) rfl (by omega)
      have ht31c := trunc32_ofInt_nat (i := 31) (n := 31) rfl (by omega)
      have ht8192 := trunc32_ofInt_nat (i := 8192) (n := 8192) rfl (by omega)
      have ht8208 := trunc32_ofInt_nat (i := 8208) (n := 8208) rfl (by omega)
      have ht16384 := trunc32_ofInt_nat (i := 16384) (n := 16384) rfl (by omega)
      have ht4096 := trunc64_ofInt_nat (i := 4096) (n := 4096) rfl
      have hne_us : (some IType.u == some IType.s) = false := by decide
      have hsh3 : (BitVec.ofNat 64 3).toNat = 3 := by decide
      have hsh5 : (BitVec.ofNat 64 5).toNat = 5 := by decide
      have hsh12 : (BitVec.ofNat 64 12).toNat = 12 := by decide
      have hsh16 : (BitVec.ofNat 64 16).toNat = 16 := by decide
      have hsh2 : (BitVec.ofNat 64 2).toNat = 2 := by decide
      have hsh31 : (BitVec.ofNat 64 31).toNat = 31 := by decide
      have hsh0 : (BitVec.ofNat 64 0).toNat = 0 := by decide
      have helem0 : (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 12)).toNat
          then 0 else truncBits 32 (BitVec.ofNat 64 (g / 256) <<<
            (truncBits 32 (BitVec.ofInt 64 12)).toNat)) |||
          truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0
          else truncBits 32 (BitVec.ofNat 64 (g % 256) <<<
            (truncBits 32 (BitVec.ofInt 64 3)).toNat))).toNat =
          4096 * (g / 256) + 8 * (g % 256) := by
        simp only [ht12c, ht3c, hsh12, hsh3, show ¬ (32 ≤ 12) by omega, show ¬ (32 ≤ 3) by omega,
          ↓reduceIte]
        simp only [truncBits, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq, show 2 ^ 12 = 4096 by omega, show 2 ^ 3 = 8 by omega,
          Nat.mod_eq_of_lt (by omega : g / 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g / 256 * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g / 256 * 4096 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : g % 256 * 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 8 < 2 ^ 32), hlor]
        omega
      have htr32 : ∀ x : BitVec 64, (truncBits 32 x).toNat = x.toNat % 2 ^ 32 := fun x => by
        simp only [truncBits, BitVec.toNat_ofNat]; omega
      have helem : (truncBits 32 (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 12)).toNat
          then 0 else truncBits 32 (BitVec.ofNat 64 (g / 256) <<<
            (truncBits 32 (BitVec.ofInt 64 12)).toNat)) |||
          truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0
          else truncBits 32 (BitVec.ofNat 64 (g % 256) <<<
            (truncBits 32 (BitVec.ofInt 64 3)).toNat)))).toNat =
          4096 * (g / 256) + 8 * (g % 256) := by
        rw [htr32, helem0]; omega
      have hlaneV : (BitVec.ofNat 64 (g % 256) &&& truncBits 32 (BitVec.ofInt 64 31)).toNat =
          g % 256 % 32 := by
        simp only [ht31c, BitVec.toNat_and, BitVec.toNat_ofNat, hsh31,
          Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64), hmod31]
      refine ⟨⟨?_, ?_, ?_, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        trivial⟩
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv
        simp only [hne_us, Bool.false_eq_true, ↓reduceIte, ht2c, hsh2, trunc64_idem,
          BitVec.toNat_add, BitVec.toNat_ofNat, helem]; omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv
        simp only [hne_us, Bool.false_eq_true, ↓reduceIte, ht2c, hsh2,
          BitVec.toNat_ofNat, helem]; omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]
        simp only [Option.some.injEq, Value.pred.injEq, decide_eq_decide, ht0, hsh0]
        rw [show (truncBits 32 (BitVec.ofNat 64 (g % 256) &&&
            truncBits 32 (BitVec.ofInt 64 31))).toNat = g % 256 % 32 by
          rw [htr32, hlaneV]; omega]
        omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]
      · simp only [PTX.V5.Tactics.reduceToRegsOver]
      · simp only [PTX.V5.Tactics.reduceToRegsOver]
      · simp only [PTX.V5.Tactics.reduceToRegsOver]
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv32
        simp only [hlaneV, BitVec.toNat_ofNat]; omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv32
        rw [helem0]; simp only [BitVec.toNat_ofNat]; omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv
        simp only [hne_us, Bool.false_eq_true, ↓reduceIte, ht2c, hsh2, ht3c, hsh3,
          show ¬ (32 ≤ 3) by omega, ↓reduceIte, trunc64_idem]
        simp only [truncBits, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq, show 2 ^ 3 = 8 by omega,
          Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 8 < 2 ^ 32)]; omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv
        simp only [hne_us, Bool.false_eq_true, ↓reduceIte, ht2c, hsh2, ht3c, hsh3, ht4096,
          show ¬ (32 ≤ 3) by omega, ↓reduceIte, trunc64_idem]
        simp only [truncBits, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq, show 2 ^ 3 = 8 by omega,
          Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 8 < 2 ^ 32)]; omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv32
        simp only [ht2c, hsh2, ht16384, show ¬ (32 ≤ 2) by omega, ↓reduceIte]
        simp only [truncBits, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq, show 2 ^ 2 = 4 by omega,
          Nat.mod_eq_of_lt (by omega : g % 256 / 32 < 2 ^ 64)]; omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv32
        simp only [ht5c, hsh5, show ¬ (32 ≤ 5) by omega, ↓reduceIte]
        simp only [truncBits, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq, show 2 ^ 5 = 32 by omega,
          Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 32 < 2 ^ 32)]; omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv32
        simp only [ht5c, hsh5, ht16c, show ¬ (32 ≤ 5) by omega, ↓reduceIte]
        simp only [truncBits, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq, show 2 ^ 5 = 32 by omega,
          Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 32 < 2 ^ 32)]; omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv32
        simp only [ht5c, hsh5, ht8192, show ¬ (32 ≤ 5) by omega, ↓reduceIte]
        simp only [truncBits, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq, show 2 ^ 5 = 32 by omega,
          Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 32 < 2 ^ 32)]; omega
      · simp only [PTX.V5.Tactics.reduceToRegsOver]; apply hbv32
        simp only [ht5c, hsh5, ht8208, show ¬ (32 ≤ 5) by omega, ↓reduceIte]
        simp only [truncBits, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq, show 2 ^ 5 = 32 by omega,
          Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g % 256 * 32 < 2 ^ 32)]; omega
    · refine ⟨⟨fun _ => by simp [hsub0], fun h' => by simp [Site.vec] at h'⟩,
        by simp [Site.vload, hsub0]; have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha,
        fun _ => by simp [row]; exact hlt, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp⟩
  · have s1 : Tau kernel Prod L g t1 (PTX.next (setReg t1 2 (.pred true))) := by
      have := step_setp_ge_s32 (L := L) (g := g)
        (by rw [hpc1]; exact codeTable_at path_entry_1_ok (i := 1) rfl) hf1
        hrow1 hBt1 (by omega) (by omega)
      rwa [decide_eq_true (by omega : P.Bt ≤ g / 256)] at this
    let t2 := PTX.next (setReg t1 2 (.pred true))
    have s2 : Tau kernel Prod L g t2 { t2 with pc := 294 } :=
      step_bra_take
        (by simp [t2, PTX.next, setReg, hpc1]; exact codeTable_at path_entry_1_ok (i := 2) rfl)
        (by simp [t2, PTX.next, setReg, hf1]) (by simp [t2, PTX.next, setReg])
    have hrun : Relation.ReflTransGen (Tau kernel Prod L g) t0 { t2 with pc := 294 } :=
      (hrun0.trans (.single s1)).trans (.single s2)
    refine .inl ⟨{ d with site := .exit }, { t2 with pc := 294 }, by simp [next, hs, hlt],
      hrun, atD_of (hi.sub.2 (by simp [hs, Site.vec]))
        (by have := hi.acc; simp [hs, Site.vload] at this; exact this)
        ⟨rfl, by simp [t2, PTX.next, setReg, hsub1],
         by simp [t2, PTX.next, setReg, hacc1],
         by simp [t2, PTX.next, setReg, hf1], trivial⟩, ?_⟩
    refine ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
      by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
      by simp [Site.inRow], fun _ => by omega, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp⟩

/-! ### 5. Store, barrier, scalar load, and butterfly steps -/

private theorem step_store_shared_zero {d : D} {s' : Site} {t u : TState} {ins : Instr} {e : Event}
    {addr r0 r1 r2 r3 a : Nat} {v0 v1 v2 v3 : Value}
    (hs : d.site.vec = true) (hnv : d.site.vload = false)
    (hn : ∀ e, next P g d e = storeNext d { d with site := s', sub := 0 })
    (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hcode : kernel.code[pcsVal.pc d.site]? = some (Instr.mk none (.mem
      { kind := .store, space := some (.shared .cta), sem := .weak, elem := .float .f32, vec := 4,
        addr := { base := .reg addr 32 }, srcs := [.reg r0, .reg r1, .reg r2, .reg r3] })))
    (haddr : t.regs addr = some (b32 a)) (ha : a < 2 ^ 32) (hal : a % 16 = 0)
    (hr0 : t.regs r0 = some v0) (hr1 : t.regs r1 = some v1)
    (hr2 : t.regs r2 = some v2) (hr3 : t.regs r3 = some v3)
    (hb0 : v0.bytes = 4) (hb1 : v1.bytes = 4) (hb2 : v2.bytes = 4) (hb3 : v3.bytes = 4)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hdone : d.sub = 3 → ∀ u', u' = { t with pc := t.pc + 1, sub := 0 } →
      ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u' t' ∧
        (code P L g).AtD { d with site := s', sub := 0 } t' ∧
        Inv P g { d with site := s', sub := 0 }) : Cont P L g d e u := by
  have hsub4 := hi.sub.1 hs
  have htsub : t.sub = d.sub := h.2.1
  have htm : ∃ bs, eventTmpl Prod L g t ins.op =
      .write (vacc .shared (g / L.block) a d.sub) bs
        (afterStore t [.reg r0, .reg r1, .reg r2, .reg r3]) := by
    interval_cases d.sub
    · refine ⟨v0.toBytes, ?_⟩
      rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc hcode
        (hw := by simp [DType.width]) (hsub := by simp [htsub]) (hreg := haddr) (ha := ha)
          (hal := by simpa [DType.width] using hal) (hv := hr0)]; simp only [DType.width];
          rw [storeValue_of_bytes hb0]; simp [vacc, htsub]
    · refine ⟨v1.toBytes, ?_⟩
      rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc hcode
        (hw := by simp [DType.width]) (hsub := by simp [htsub]) (hreg := haddr) (ha := ha)
          (hal := by simpa [DType.width] using hal) (hv := hr1)]; simp only [DType.width];
          rw [storeValue_of_bytes hb1]; simp [vacc, htsub]
    · refine ⟨v2.toBytes, ?_⟩
      rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc hcode
        (hw := by simp [DType.width]) (hsub := by simp [htsub]) (hreg := haddr) (ha := ha)
          (hal := by simpa [DType.width] using hal) (hv := hr2)]; simp only [DType.width];
          rw [storeValue_of_bytes hb2]; simp [vacc, htsub]
    · refine ⟨v3.toBytes, ?_⟩
      rw [tmpl_store_shared_vec (A := Prod) (L := L) (g := g) hc hcode
        (hw := by simp [DType.width]) (hsub := by simp [htsub]) (hreg := haddr) (ha := ha)
          (hal := by simpa [DType.width] using hal) (hv := hr3)]; simp only [DType.width];
          rw [storeValue_of_bytes hb3]; simp [vacc, htsub]
  obtain ⟨bs, htm⟩ := htm
  rw [htm] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_store_mid hs hnv (hn e) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by omega
    obtain ⟨rfl, hu⟩ := hf
    cases hu
    have hnl : ¬ t.sub + 1 < ([Opnd.reg r0, .reg r1, .reg r2, .reg r3]).length := by simp; omega
    obtain ⟨t', hrun, hat', hi'⟩ := hdone h3 _ rfl
    rw [afterStore_last hnl]
    exact .inl ⟨{ d with site := s', sub := 0 }, t', by simp [hn, storeNext, h3], hrun, hat', hi'⟩

private theorem step_store_global_zero {d : D} {s' : Site} {t u : TState} {ins : Instr} {e : Event}
    {addr r0 r1 r2 r3 a : Nat} {v0 v1 v2 v3 : Value}
    (hs : d.site.vec = true) (hnv : d.site.vload = false)
    (hn : ∀ e, next P g d e = storeNext d { d with site := s', sub := 0, raw := d.raw })
    (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hcode : kernel.code[pcsVal.pc d.site]? = some (Instr.mk none (.mem
      { kind := .store, space := some .global, sem := .weak, elem := .int .b 32, vec := 4,
        addr := { base := .reg addr 64 }, srcs := [.reg r0, .reg r1, .reg r2, .reg r3] })))
    (haddr : t.regs addr = some (b64 a)) (ha : a < 2 ^ 64) (hal : a % 16 = 0)
    (hr0 : t.regs r0 = some v0) (hr1 : t.regs r1 = some v1)
    (hr2 : t.regs r2 = some v2) (hr3 : t.regs r3 = some v3)
    (hb0 : v0.bytes = 4) (hb1 : v1.bytes = 4) (hb2 : v2.bytes = 4) (hb3 : v3.bytes = 4)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hdone : d.sub = 3 → ∀ u', u' = { t with pc := t.pc + 1, sub := 0 } →
      ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u' t' ∧
        (code P L g).AtD { d with site := s', sub := 0 } t' ∧
        Inv P g { d with site := s', sub := 0 }) : Cont P L g d e u := by
  have hsub4 := hi.sub.1 hs
  have htsub : t.sub = d.sub := h.2.1
  have htm : ∃ bs, eventTmpl Prod L g t ins.op =
      .write (vacc .global 0 a d.sub) bs
        (afterStore t [.reg r0, .reg r1, .reg r2, .reg r3]) := by
    interval_cases d.sub
    · refine ⟨v0.toBytes, ?_⟩
      rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc hcode
        (hw := by simp [DType.width]) (hsub := by simp [htsub]) (hreg := haddr) (ha := ha)
          (hal := by simpa [DType.width] using hal) (hv := hr0)]; simp only [DType.width];
          rw [storeValue_of_bytes hb0]; simp [vacc, htsub]
    · refine ⟨v1.toBytes, ?_⟩
      rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc hcode
        (hw := by simp [DType.width]) (hsub := by simp [htsub]) (hreg := haddr) (ha := ha)
          (hal := by simpa [DType.width] using hal) (hv := hr1)]; simp only [DType.width];
          rw [storeValue_of_bytes hb1]; simp [vacc, htsub]
    · refine ⟨v2.toBytes, ?_⟩
      rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc hcode
        (hw := by simp [DType.width]) (hsub := by simp [htsub]) (hreg := haddr) (ha := ha)
          (hal := by simpa [DType.width] using hal) (hv := hr2)]; simp only [DType.width];
          rw [storeValue_of_bytes hb2]; simp [vacc, htsub]
    · refine ⟨v3.toBytes, ?_⟩
      rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc hcode
        (hw := by simp [DType.width]) (hsub := by simp [htsub]) (hreg := haddr) (ha := ha)
          (hal := by simpa [DType.width] using hal) (hv := hr3)]; simp only [DType.width];
          rw [storeValue_of_bytes hb3]; simp [vacc, htsub]
  obtain ⟨bs, htm⟩ := htm
  rw [htm] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_store_mid hs hnv (hn e) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by omega
    obtain ⟨rfl, hu⟩ := hf
    cases hu
    have hnl : ¬ t.sub + 1 < ([Opnd.reg r0, .reg r1, .reg r2, .reg r3]).length := by simp; omega
    obtain ⟨t', hrun, hat', hi'⟩ := hdone h3 _ rfl
    rw [afterStore_last hnl]
    exact .inl ⟨{ d with site := s', sub := 0 }, t', by simp [hn, storeNext, h3], hrun, hat', hi'⟩

private theorem step_stxa0 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .stxa0) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hssq, ha0, har, hp3, -⟩ := hF.1
  have hbase : Holds t.regs (rowBaseFacts P g d) := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hs0, -⟩ := hB2
  rw [hs] at hc
  refine step_store_shared_zero (s' := .stxa1) (by simp [hs, Site.vec]) (by simp [hs, Site.vload])
    (fun _ => by simp [next, hs]) hi h (by rw [hs]; exact hc) (by rw [hs]; exact code_store_0)
    hs0 (by omega) (by omega) h0 h1 h2 h3 (xw_bytes _ _) (xw_bytes _ _) (xw_bytes _ _)
    (xw_bytes _ _) hf fun _ u' hu' => ?_
  subst hu'
  refine ⟨_, .refl, ?_, ?_⟩
  · refine atD_of rfl (by have := hi.acc; simp [hs, Site.vload] at this; exact this) ?_
    refine ⟨by
      have := h.1
      simp [hs, SitePcs.pc, pcsVal, Shard0.pc_store_0, Shard0.pc_store_1] at this ⊢; omega,
      rfl, by have := h.2.2.1; have ha := hi.acc; simp [hs, Site.vload] at ha; rw [this]; exact ha,
      h.2.2.2.1, ?_⟩
    simp only [siteFacts, holds_append, Holds]
    exact ⟨⟨h4, h5, h6, h7, hssq, ha0, har, hp3, trivial⟩, hbase⟩
  · exact ⟨⟨fun _ => by simp, fun h' => by simp [Site.vec] at h'⟩,
      by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
      fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp⟩

private theorem step_stxa1 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .stxa1) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign
  have hIE := hpre.hyp.inEnd; have hrow := hi.row (by simp [hs, Site.inRow])
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨h4, h5, h6, h7, hssq, ha0, har, hp3, -⟩ := hF.1
  have hbase : Holds t.regs (rowBaseFacts P g d) := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hs1, -⟩ := hB2
  rw [hs] at hc
  refine step_store_shared_zero (s' := .ldxb) (by simp [hs, Site.vec]) (by simp [hs, Site.vload])
    (fun _ => by simp [next, hs]) hi h (by rw [hs]; exact hc) (by rw [hs]; exact code_store_1)
    hs1 (by omega) (by omega) h4 h5 h6 h7 (xw_bytes _ _) (xw_bytes _ _) (xw_bytes _ _)
    (xw_bytes _ _) hf fun _ u' hu' => ?_
  subst hu'
  have hpc : ({ t with pc := t.pc + 1, sub := 0 } : TState).pc = 60 := by
    have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_store_1] at this ⊢; omega
  have hacc : ({ t with pc := t.pc + 1, sub := 0 } : TState).acc = [] := by
    have := h.2.2.1; have ha := hi.acc; simp [hs, Site.vload] at ha
    rw [this]; exact ha
  have hinit : Holds ({ t with pc := t.pc + 1, sub := 0 } : TState).regs
      [(reg_load_0_addr, b64 (P.I + off g d.i))] := ⟨ha0, trivial⟩
  obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
    run_fp L g path_entry_5_ok hpc rfl hacc h.2.2.2.1 hinit
      (by dsimp only [path_entry_5]; pcc_run [prod_int])
  refine ⟨t', hrun, atD_of rfl (by have := hi.acc; simp [hs, Site.vload] at this; exact this)
    ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
  · simp only [siteFacts, holds_append, Holds]
    refine ⟨⟨?_, (hfr' _ (by simp)).trans hssq, (hfr' _ (by simp)).trans har,
      (hfr' _ (by simp)).trans hp3, trivial⟩,
      holds_frame_rowBase hbase hfr' (by simp; decide)⟩
    rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b64]
    simp only [Option.some.injEq, Value.bits.injEq, true_and]; apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    unfold row at hrow; unfold off row; omega
  · exact ⟨⟨fun _ => by simp, fun h' => by simp [Site.vec] at h'⟩,
      by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
      fun _ => hrow, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

private theorem step_stxb0 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .stxb0) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hssq, har, hp3, -⟩ := hF.1
  have hbase : Holds t.regs (rowBaseFacts P g d) := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs2, -⟩ := hB2
  rw [hs] at hc
  refine step_store_shared_zero (s' := .stxb1) (by simp [hs, Site.vec]) (by simp [hs, Site.vload])
    (fun _ => by simp [next, hs]) hi h (by rw [hs]; exact hc) (by rw [hs]; exact code_store_2)
    hs2 (by omega) (by omega) h0 h1 h2 h3 (xw_bytes _ _) (xw_bytes _ _) (xw_bytes _ _)
    (xw_bytes _ _) hf fun _ u' hu' => ?_
  subst hu'
  refine ⟨_, .refl, ?_, ?_⟩
  · refine atD_of rfl (by have := hi.acc; simp [hs, Site.vload] at this; exact this) ?_
    refine ⟨by
      have := h.1
      simp [hs, SitePcs.pc, pcsVal, Shard0.pc_store_2, Shard0.pc_store_3] at this ⊢; omega,
      rfl, by have := h.2.2.1; have ha := hi.acc; simp [hs, Site.vload] at ha; rw [this]; exact ha,
      h.2.2.2.1, ?_⟩
    simp only [siteFacts, holds_append, Holds]
    exact ⟨⟨h4, h5, h6, h7, hssq, har, hp3, trivial⟩, hbase⟩
  · exact ⟨⟨fun _ => by simp, fun h' => by simp [Site.vec] at h'⟩,
      by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
      fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp⟩

private theorem step_stxb1 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .stxb1) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨h4, h5, h6, h7, hssq, har, hp3, -⟩ := hF.1
  have hbase : Holds t.regs (rowBaseFacts P g d) := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hs3, -⟩ := hB2
  rw [hs] at hc
  refine step_store_shared_zero (s' := .bfa 0) (by simp [hs, Site.vec]) (by simp [hs, Site.vload])
    (fun _ => by simp [next, hs]) hi h (by rw [hs]; exact hc) (by rw [hs]; exact code_store_3)
    hs3 (by omega) (by omega) h4 h5 h6 h7 (xw_bytes _ _) (xw_bytes _ _) (xw_bytes _ _)
    (xw_bytes _ _) hf fun _ u' hu' => ?_
  subst hu'
  have hpc : ({ t with pc := t.pc + 1, sub := 0 } : TState).pc = 92 := by
    have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_store_3] at this ⊢; omega
  have hacc : ({ t with pc := t.pc + 1, sub := 0 } : TState).acc = [] := by
    have := h.2.2.1; have ha := hi.acc; simp [hs, Site.vload] at ha
    rw [this]; exact ha
  obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
    run_fp L g path_entry_7_ok hpc rfl hacc h.2.2.2.1 (init := []) trivial
      (by dsimp only [path_entry_7]; pcc_run [prod_move])
  refine ⟨t', hrun, atD_of rfl (by have := hi.acc; simp [hs, Site.vload] at this; exact this)
    ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
  · simp only [siteFacts, holds_append, Holds]
    refine ⟨⟨(hfr' _ (by simp)).trans hssq, ?_, ?_, ?_, (hfr' _ (by simp)).trans har,
      (hfr' _ (by simp)).trans hp3, trivial⟩, holds_frame_rowBase hbase hfr' (by simp; decide)⟩
    all_goals
      rw [hregs']
      simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
      decide
  · exact ⟨⟨by simp [Site.vec], fun _ => rfl⟩,
      by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
      fun _ => hi.row (by simp [hs, Site.inRow]), by simp, fun _ h' => by cases h'; decide,
      by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- Framed 2-instruction butterfly step (rounds 0..3): `add.ftz.f32 d, a, b; mov.b32 c, imm`. -/
private theorem run_bf_mid {t : TState} {pc dd a b cc : Nat} {imm : Int} {va vb : Value}
    (hpc : t.pc = pc) (hf : t.fault = none) (ha : t.regs a = some va) (hb : t.regs b = some vb)
    (hc0 : kernel.code[pc]? = some (Instr.mk none
      (.float { addI true with dsts := [some dd], srcs := [.reg a, .reg b] })))
    (hc1 : kernel.code[pc + 1]? = some (Instr.mk none
      (.move ⟨.scalar, .int .b 32, [some cc], [.imm imm]⟩)))
    (hne : cc ≠ dd) :
    ∃ t', RunD L g t t' ((floatE (addI true) [va, vb]).toBool = true) ∧
      t'.pc = pc + 2 ∧ t'.sub = t.sub ∧ t'.acc = t.acc ∧ t'.fault = none ∧
      t'.regs dd = some (addV va vb) ∧
      t'.regs cc = some (.bits 32 (truncBits 32 (BitVec.ofInt 64 imm))) ∧
      (∀ r, r ∉ [dd, cc] → t'.regs r = t.regs r) := by
  have s0 := stepD_add (L := L) (g := g) (hpc ▸ hc0) hf ha hb
  let t1 := PTX.next (setReg t dd (addV va vb))
  have s1 := step_mov32_imm (L := L) (g := g) (t := t1)
    (by simpa [t1, PTX.next, setReg, hpc] using hc1) (by simpa [t1, PTX.next, setReg] using hf)
  refine ⟨_, s0.trans_rtg (.single s1), by simp [t1, PTX.next, setReg, hpc],
    by simp [t1, PTX.next, setReg], by simp [t1, PTX.next, setReg],
    by simp [t1, PTX.next, setReg, hf], by simp [t1, PTX.next, setReg, hne.symm],
    by simp [t1, PTX.next, setReg], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [t1, PTX.next, setReg, hr.1, hr.2]⟩

private theorem bsumV_update {q : Value} {r : Nat → Value} {y : Value} :
    ∀ {k m : Nat}, m ≤ k → bsumV q (Function.update r k y) m = bsumV q r m
  | _, 0, _ => rfl
  | k, m + 1, h => by
    simp only [bsumV, bsumV_update (by omega : m ≤ k), Function.update_of_ne (by omega : m ≠ k)]

private theorem bsumV_succ_update {q : Value} {r : Nat → Value} {k : Nat} {y : Value} :
    bsumV q (Function.update r k y) (k + 1) = addV (bsumV q r k) y := by
  simp only [bsumV, bsumV_update (le_refl k), Function.update_self]

private theorem step_bfa (hpre : Pre P L mem0) {d : D} {k : Nat} {t u : TState} {ins : Instr}
    {e : Event} (hs : d.site = .bfa k) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hb32 : L.block % 32 = 0 := by have := hpre.hyp.block; omega
  have hk5 := hi.bfa k hs
  have h0 : t.sub = 0 := h.2.1.trans (hi.sub.2 (by simp [hs, Site.vec]))
  have ha0 : t.acc = [] := by
    have ha := hi.acc; simp [hs, Site.vload] at ha
    rw [h.2.2.1]; exact ha
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  rw [hs] at hc
  interval_cases k
  · simp only [siteFacts, hs, holds_append, Holds] at hF
    obtain ⟨hva, h16, h31, hm1, har, hp3, -⟩ := hF.1; have hbase := hF.2
    rw [site_tmpl_shfl_bfly hb32 hc code_shfl_1 hva (ssqV_bytes d) h16 (by decide) h31 hm1] at hf
    obtain ⟨recv, ok, rfl, hu⟩ := hf; cases hu
    obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hsum, hoff, hfr'⟩ :=
      run_bf_mid (L := L) (g := g) (t := PTX.next (setReg t reg_shfl_1_dst0 recv)) (va := ssqV d)
        (vb := recv)
        (hpc := by
          have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_1] at this;
          simp [PTX.next, setReg, this])
        (hf := by simp [PTX.next, setReg, h.2.2.2.1])
        (ha := by simp [PTX.next, setReg, hva]) (hb := by simp [PTX.next, setReg])
        (hc0 := codeTable_at path_entry_8_ok (i := 0) rfl)
        (hc1 := codeTable_at path_entry_8_ok (i := 1) rfl) (by decide)
    by_cases hok : (floatE (addI true) [ssqV d, recv]).toBool = true
    · refine .inl ⟨bfaNext g d 0 recv, t', by simp [next, hs, bsumV, hok], hrun.1 hok,
        atD_of (by simp [bfaNext]; exact hi.sub.2 (by simp [hs, Site.vec])) (by
          simp [bfaNext]; have := hi.acc; simp [hs, Site.vload] at this; exact this)
          ⟨hpc', hsub'.trans (by simp [PTX.next, setReg, h0]),
           hacc'.trans (by simp [PTX.next, setReg, ha0]), hflt', ?_⟩, ?_⟩
      · show Holds t'.regs (siteFacts P g
          { d with site := .bfa 1, ra := Function.update d.ra 0 recv })
        simp only [siteFacts, holds_append, Holds]
        have hfr2 : ∀ r, r ∉ [reg_shfl_1_dst0, reg_shfl_2_src0, reg_shfl_2_src1] →
            t'.regs r = t.regs r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hfr' r (by simp [hr.2.1, hr.2.2])).trans (by simp [PTX.next, setReg, hr.1])
        refine ⟨⟨by rw [bsumV_succ_update]; exact hsum, by simpa [b32, truncBits] using hoff,
          (hfr2 _ (by decide)).trans h31, (hfr2 _ (by decide)).trans hm1,
          (hfr2 _ (by decide)).trans har, (hfr2 _ (by decide)).trans hp3, trivial⟩,
          holds_frame_rowBase hbase hfr2 (by decide)⟩
      · exact ⟨⟨by simp [bfaNext, Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [bfaNext, Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp [bfaNext],
          fun _ h' => by simp [bfaNext] at h'; omega, by simp [bfaNext], by simp [bfaNext],
          by simp [bfaNext], by simp [bfaNext], by simp [bfaNext], by simp [bfaNext]⟩
    · exact .inr ⟨by simp [next, hs, bsumV, hok], hrun.2 hok⟩
  · simp only [siteFacts, hs, holds_append, Holds] at hF
    obtain ⟨hva, h8, h31, hm1, har, hp3, -⟩ := hF.1; have hbase := hF.2
    rw [site_tmpl_shfl_bfly hb32 hc code_shfl_2 hva (bsumV_bytes (ssqV_bytes d) d.ra 1)
      h8 (by decide) h31 hm1] at hf
    obtain ⟨recv, ok, rfl, hu⟩ := hf; cases hu
    obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hsum, hoff, hfr'⟩ :=
      run_bf_mid (L := L) (g := g) (t := PTX.next (setReg t reg_shfl_2_dst0 recv))
        (va := bsumV (ssqV d) d.ra 1) (vb := recv)
        (hpc := by
          have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_2] at this;
          simp [PTX.next, setReg, this])
        (hf := by simp [PTX.next, setReg, h.2.2.2.1])
        (ha := by simp [PTX.next, setReg, hva]) (hb := by simp [PTX.next, setReg])
        (hc0 := codeTable_at path_entry_9_ok (i := 0) rfl)
        (hc1 := codeTable_at path_entry_9_ok (i := 1) rfl) (by decide)
    by_cases hok : (floatE (addI true) [bsumV (ssqV d) d.ra 1, recv]).toBool = true
    · refine .inl ⟨bfaNext g d 1 recv, t', by simp [next, hs, hok], hrun.1 hok,
        atD_of (by simp [bfaNext]; exact hi.sub.2 (by simp [hs, Site.vec])) (by
          simp [bfaNext]; have := hi.acc; simp [hs, Site.vload] at this; exact this)
          ⟨hpc', hsub'.trans (by simp [PTX.next, setReg, h0]),
           hacc'.trans (by simp [PTX.next, setReg, ha0]), hflt', ?_⟩, ?_⟩
      · show Holds t'.regs (siteFacts P g
          { d with site := .bfa 2, ra := Function.update d.ra 1 recv })
        simp only [siteFacts, holds_append, Holds]
        have hfr2 : ∀ r, r ∉ [reg_shfl_2_dst0, reg_shfl_3_src0, reg_shfl_3_src1] →
            t'.regs r = t.regs r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hfr' r (by simp [hr.2.1, hr.2.2])).trans (by simp [PTX.next, setReg, hr.1])
        refine ⟨⟨by rw [bsumV_succ_update]; exact hsum, by simpa [b32, truncBits] using hoff,
          (hfr2 _ (by decide)).trans h31, (hfr2 _ (by decide)).trans hm1,
          (hfr2 _ (by decide)).trans har, (hfr2 _ (by decide)).trans hp3, trivial⟩,
          holds_frame_rowBase hbase hfr2 (by decide)⟩
      · exact ⟨⟨by simp [bfaNext, Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [bfaNext, Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp [bfaNext],
          fun _ h' => by simp [bfaNext] at h'; omega, by simp [bfaNext], by simp [bfaNext],
          by simp [bfaNext], by simp [bfaNext], by simp [bfaNext], by simp [bfaNext]⟩
    · exact .inr ⟨by simp [next, hs, hok], hrun.2 hok⟩
  · simp only [siteFacts, hs, holds_append, Holds] at hF
    obtain ⟨hva, h4, h31, hm1, har, hp3, -⟩ := hF.1; have hbase := hF.2
    rw [site_tmpl_shfl_bfly hb32 hc code_shfl_3 hva (bsumV_bytes (ssqV_bytes d) d.ra 2)
      h4 (by decide) h31 hm1] at hf
    obtain ⟨recv, ok, rfl, hu⟩ := hf; cases hu
    obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hsum, hoff, hfr'⟩ :=
      run_bf_mid (L := L) (g := g) (t := PTX.next (setReg t reg_shfl_3_dst0 recv))
        (va := bsumV (ssqV d) d.ra 2) (vb := recv)
        (hpc := by
          have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_3] at this;
          simp [PTX.next, setReg, this])
        (hf := by simp [PTX.next, setReg, h.2.2.2.1])
        (ha := by simp [PTX.next, setReg, hva]) (hb := by simp [PTX.next, setReg])
        (hc0 := codeTable_at path_entry_10_ok (i := 0) rfl)
        (hc1 := codeTable_at path_entry_10_ok (i := 1) rfl) (by decide)
    by_cases hok : (floatE (addI true) [bsumV (ssqV d) d.ra 2, recv]).toBool = true
    · refine .inl ⟨bfaNext g d 2 recv, t', by simp [next, hs, hok], hrun.1 hok,
        atD_of (by simp [bfaNext]; exact hi.sub.2 (by simp [hs, Site.vec])) (by
          simp [bfaNext]; have := hi.acc; simp [hs, Site.vload] at this; exact this)
          ⟨hpc', hsub'.trans (by simp [PTX.next, setReg, h0]),
           hacc'.trans (by simp [PTX.next, setReg, ha0]), hflt', ?_⟩, ?_⟩
      · show Holds t'.regs (siteFacts P g
          { d with site := .bfa 3, ra := Function.update d.ra 2 recv })
        simp only [siteFacts, holds_append, Holds]
        have hfr2 : ∀ r, r ∉ [reg_shfl_3_dst0, reg_shfl_4_src0, reg_shfl_4_src1] →
            t'.regs r = t.regs r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hfr' r (by simp [hr.2.1, hr.2.2])).trans (by simp [PTX.next, setReg, hr.1])
        refine ⟨⟨by rw [bsumV_succ_update]; exact hsum, by simpa [b32, truncBits] using hoff,
          (hfr2 _ (by decide)).trans h31, (hfr2 _ (by decide)).trans hm1,
          (hfr2 _ (by decide)).trans har, (hfr2 _ (by decide)).trans hp3, trivial⟩,
          holds_frame_rowBase hbase hfr2 (by decide)⟩
      · exact ⟨⟨by simp [bfaNext, Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [bfaNext, Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp [bfaNext],
          fun _ h' => by simp [bfaNext] at h'; omega, by simp [bfaNext], by simp [bfaNext],
          by simp [bfaNext], by simp [bfaNext], by simp [bfaNext], by simp [bfaNext]⟩
    · exact .inr ⟨by simp [next, hs, hok], hrun.2 hok⟩
  · simp only [siteFacts, hs, holds_append, Holds] at hF
    obtain ⟨hva, h2, h31, hm1, har, hp3, -⟩ := hF.1; have hbase := hF.2
    rw [site_tmpl_shfl_bfly hb32 hc code_shfl_4 hva (bsumV_bytes (ssqV_bytes d) d.ra 3)
      h2 (by decide) h31 hm1] at hf
    obtain ⟨recv, ok, rfl, hu⟩ := hf; cases hu
    obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hsum, hoff, hfr'⟩ :=
      run_bf_mid (L := L) (g := g) (t := PTX.next (setReg t reg_shfl_4_dst0 recv))
        (va := bsumV (ssqV d) d.ra 3) (vb := recv)
        (hpc := by
          have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_4] at this;
          simp [PTX.next, setReg, this])
        (hf := by simp [PTX.next, setReg, h.2.2.2.1])
        (ha := by simp [PTX.next, setReg, hva]) (hb := by simp [PTX.next, setReg])
        (hc0 := codeTable_at path_entry_11_ok (i := 0) rfl)
        (hc1 := codeTable_at path_entry_11_ok (i := 1) rfl) (by decide)
    by_cases hok : (floatE (addI true) [bsumV (ssqV d) d.ra 3, recv]).toBool = true
    · refine .inl ⟨bfaNext g d 3 recv, t', by simp [next, hs, hok], hrun.1 hok,
        atD_of (by simp [bfaNext]; exact hi.sub.2 (by simp [hs, Site.vec])) (by
          simp [bfaNext]; have := hi.acc; simp [hs, Site.vload] at this; exact this)
          ⟨hpc', hsub'.trans (by simp [PTX.next, setReg, h0]),
           hacc'.trans (by simp [PTX.next, setReg, ha0]), hflt', ?_⟩, ?_⟩
      · show Holds t'.regs (siteFacts P g
          { d with site := .bfa 4, ra := Function.update d.ra 3 recv })
        simp only [siteFacts, holds_append, Holds]
        have hfr2 : ∀ r, r ∉ [reg_shfl_4_dst0, reg_shfl_5_src0, reg_shfl_5_src1] →
            t'.regs r = t.regs r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hfr' r (by simp [hr.2.1, hr.2.2])).trans (by simp [PTX.next, setReg, hr.1])
        refine ⟨⟨by rw [bsumV_succ_update]; exact hsum, by simpa [b32, truncBits] using hoff,
          (hfr2 _ (by decide)).trans h31, (hfr2 _ (by decide)).trans hm1,
          (hfr2 _ (by decide)).trans har, (hfr2 _ (by decide)).trans hp3, trivial⟩,
          holds_frame_rowBase hbase hfr2 (by decide)⟩
      · exact ⟨⟨by simp [bfaNext, Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [bfaNext, Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp [bfaNext],
          fun _ h' => by simp [bfaNext] at h'; omega, by simp [bfaNext], by simp [bfaNext],
          by simp [bfaNext], by simp [bfaNext], by simp [bfaNext], by simp [bfaNext]⟩
    · exact .inr ⟨by simp [next, hs, hok], hrun.2 hok⟩
  · simp only [siteFacts, hs, holds_append, Holds] at hF
    obtain ⟨hva, h1, h31, hm1, har, hp3, -⟩ := hF.1; have hbase := hF.2
    rw [site_tmpl_shfl_bfly hb32 hc code_shfl_5 hva (bsumV_bytes (ssqV_bytes d) d.ra 4)
      h1 (by decide) h31 hm1] at hf
    obtain ⟨recv, ok, rfl, hu⟩ := hf; cases hu
    let u1 := PTX.next (setReg t reg_shfl_5_dst0 recv)
    have hu1pc : u1.pc = 108 := by
      have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_5] at this;
        simp [u1, PTX.next, setReg, this]
    have s0 := stepD_add (L := L) (g := g) (t := u1)
      (va := bsumV (ssqV d) d.ra 4) (vb := recv)
      (by rw [hu1pc]; exact codeTable_at path_entry_12_ok (i := 0) rfl)
      (by simp [u1, PTX.next, setReg, h.2.2.2.1])
      (by simp [u1, PTX.next, setReg, hva]) (by simp [u1, PTX.next, setReg])
    by_cases hok : (floatE (addI true) [bsumV (ssqV d) d.ra 4, recv]).toBool = true
    · let t1 := PTX.next (setReg u1 reg_store_4_val (addV (bsumV (ssqV d) d.ra 4) recv))
      have hpc1 : t1.pc = 109 := by simp [t1, PTX.next, setReg, hu1pc]
      have hsub1 : t1.sub = 0 := by simp [t1, u1, PTX.next, setReg, h0]
      have hacc1 : t1.acc = [] := by simp [t1, u1, PTX.next, setReg, ha0]
      have hflt1 : t1.fault = none := by simp [t1, u1, PTX.next, setReg, h.2.2.2.1]
      have hfr1 : ∀ r, r ∉ [reg_shfl_5_dst0, reg_store_4_val] → t1.regs r = t.regs r :=
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [t1, u1, PTX.next, setReg, hr.1, hr.2]
      have hp12_tail : checkCodeTable kernel path_entry_12.tail := by
        have h12 := path_entry_12_ok
        simp only [path_entry_12, List.tail, checkCodeTable, List.map_cons,
          List.cons.injEq] at h12 ⊢
        exact h12.2
      by_cases hl0 : g % 32 = 0
      · have hpf : t1.regs reg_pred_lane_nz = some (.pred false) := by
          rw [hfr1 _ (by decide), hp3]; simp [hl0]
        obtain ⟨t', hrun2, hpc', hsub', hacc', hflt', hregs', hfr2⟩ :=
          run_fp L g hp12_tail hpc1 hsub1 hacc1 hflt1
            (init := [(reg_pred_lane_nz, .pred false)]) ⟨hpf, trivial⟩
            (by dsimp only [path_entry_12, List.tail]; pcc_run [prod_bra])
        have hfr3 : ∀ r, r ∉ [reg_shfl_5_dst0, reg_store_4_val, reg_pred_lane_nz] →
            t'.regs r = t.regs r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hfr2 r (by simp [hr.2.2])).trans (hfr1 r (by simp [hr.1, hr.2.1]))
        have hbf : bfaNext g d 4 recv =
            { d with site := .stws, ra := Function.update d.ra 4 recv } := by
          simp [bfaNext, show g % 256 % 32 = 0 by omega]
        refine .inl ⟨bfaNext g d 4 recv, t', by simp [next, hs, hok],
          (s0.1 hok).trans hrun2, atD_of (by rw [hbf]; exact hi.sub.2 (by simp [hs, Site.vec]))
            (by rw [hbf]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha])
            ⟨by rw [hbf]; exact hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
        · rw [hbf]; simp only [siteFacts, holds_append, Holds]
          refine ⟨⟨?_, (hfr3 _ (by simp)).trans har, trivial⟩,
            holds_frame_rowBase hbase hfr3 (by simp; decide)⟩
          rw [hfr2 _ (by simp)]
          simp [t1, u1, PTX.next, setReg, bsumV_succ_update, ssqV]
        · rw [hbf]
          exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
            by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
            fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
            by simp, fun _ => by omega, by simp, by simp⟩
      · have hpt : t1.regs reg_pred_lane_nz = some (.pred true) := by
          rw [hfr1 _ (by decide), hp3]; simp [hl0]
        have htid : t1.regs reg_tid = some (b32 (g % 256)) := by
          rw [hfr1 _ (by decide)]
          have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2; exact hB2.2.2.2.1
        obtain ⟨t', hrun2, hpc', hsub', hacc', hflt', hregs', hfr2⟩ :=
          run_fp L g (checkCodeTable_append hp12_tail path_entry_13_ok)
            hpc1 hsub1 hacc1 hflt1
            (init := [(reg_pred_lane_nz, .pred true), (reg_tid, b32 (g % 256))])
            ⟨hpt, htid, trivial⟩
            (by dsimp only [path_entry_12, List.tail, path_entry_13]
                pcc_run [prod_move, prod_int, prod_bra])
        have hfr2' : ∀ r, r ∉ [reg_pred_warp_gt0, reg_bar_0_src0, reg_bar_0_src1] →
            t'.regs r = t1.regs r := fun r hr => by
          by_cases h1 : r = reg_pred_lane_nz
          · subst h1; rw [hregs', hpt]; simp only [PTX.V5.Tactics.reduceToRegsOver]
          · by_cases h2 : r = reg_tid
            · subst h2; rw [hregs', htid]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
            · exact hfr2 r (by simp only [List.map_cons, List.map_nil, List.mem_cons,
                List.not_mem_nil, or_false, not_or] at hr ⊢; exact ⟨h1, hr.1, h2, hr.2.1, hr.2.2⟩)
        have hfr3 := frame_trans hfr1 hfr2'
        have hbf : bfaNext g d 4 recv =
            { d with site := .bar0, ra := Function.update d.ra 4 recv } := by
          simp [bfaNext, hl0]
        refine .inl ⟨bfaNext g d 4 recv, t', by simp [next, hs, hok],
          (s0.1 hok).trans hrun2, atD_of (by rw [hbf]; exact hi.sub.2 (by simp [hs, Site.vec]))
            (by rw [hbf]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha])
            ⟨by rw [hbf]; exact hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
        · rw [hbf]; simp only [siteFacts, holds_append, Holds]
          refine ⟨⟨?_, ?_, ?_, (hfr3 _ (by simp)).trans har, trivial⟩,
            holds_frame_rowBase hbase hfr3 (by decide)⟩
          · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
          · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
          · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver]
            simp only [show (truncBits 32 (BitVec.ofInt 64 31)).toNat = 31 by decide,
              trunc32_ofNat_lt (by omega : g % 256 < 2 ^ 32), BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64)]
        · rw [hbf]
          exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
            by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
            fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
            by simp, by simp, by simp, by simp⟩
    · exact .inr ⟨by simp [next, hs, hok], s0.2 hok⟩

private theorem step_stws (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .stws) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign
  have h0 : t.sub = 0 := h.2.1.trans (hi.sub.2 (by simp [hs, Site.vec]))
  have ha0 : t.acc = [] := by
    have ha := hi.acc; simp [hs, Site.vload] at ha; rw [h.2.2.1]; exact ha
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨hv, har, -⟩ := hF.1; have hbase := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, htid, -, -, -, -, -, hst4, -⟩ := hB2
  rw [hs] at hc
  rw [tmpl_store_shared (A := Prod) (L := L) (g := g) hc code_store_4 (hsub := h0)
    (hreg := hst4) (ha := by show _ + 0 < 2 ^ 32; omega)
    (hal := by show (_ + 0) % 4 = 0; omega) (hv := hv)] at hf
  simp only [DType.width] at hf
  rw [storeValue_of_bytes (bsumV_bytes (ssqV_bytes d) d.ra 5)] at hf
  obtain ⟨rfl, hu⟩ := hf
  have hst_eq : afterStore t [.reg reg_store_4_val] = PTX.next t := by
    rw [afterStore_last (by simp [h0])]; cases t; simp [PTX.next] at h0 ⊢; exact h0.symm
  rw [hst_eq] at hu; cases hu
  have hpc : (PTX.next t).pc = 111 := by
    have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_store_4] at this
    simp [PTX.next, this]
  obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
    run_fp L g path_entry_13_ok hpc (by simpa [PTX.next] using h0) (by simpa [PTX.next] using ha0)
      (by simpa [PTX.next] using h.2.2.2.1) (init := [(reg_tid, b32 (g % 256))]) ⟨htid, trivial⟩
      (by dsimp only [path_entry_13]; pcc_run [prod_move, prod_int])
  have hfr2 : ∀ r, r ∉ [reg_pred_warp_gt0, reg_bar_0_src0, reg_bar_0_src1] →
      t'.regs r = t.regs r := fun r hr => by
    by_cases h1 : r = reg_tid
    · subst h1; rw [hregs', htid]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
    · exact hfr' r (by simp only [List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hr ⊢; exact ⟨hr.1, h1, hr.2.1, hr.2.2⟩)
  refine .inl ⟨{ d with site := .bar0 }, t', by simp [next, hs], hrun,
    atD_of (hi.sub.2 (by simp [hs, Site.vec]))
      (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
      ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
  · simp only [siteFacts, holds_append, Holds]
    refine ⟨⟨?_, ?_, ?_, (hfr2 _ (by decide)).trans har, trivial⟩,
      holds_frame_rowBase hbase hfr2 (by decide)⟩
    · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
    · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
    · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver]
      simp only [show (truncBits 32 (BitVec.ofInt 64 31)).toNat = 31 by decide,
        trunc32_ofNat_lt (by omega : g % 256 < 2 ^ 32), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64)]
  · exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
      by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
      fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp⟩

private theorem step_bar0 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .bar0) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hS := hpre.hyp.shared; have hSE := hpre.hyp.sharedEnd
  have h0 : t.sub = 0 := h.2.1.trans (hi.sub.2 (by simp [hs, Site.vec]))
  have ha0 : t.acc = [] := by
    have ha := hi.acc; simp [hs, Site.vload] at ha; rw [h.2.2.1]; exact ha
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨hb0, hb1, hp4, har, -⟩ := hF.1; have hbase := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, htid, hlane, -⟩ := hB2
  rw [hs] at hc
  rw [tmpl_bar_sync_n (A := Prod) (L := L) (g := g) hc code_bar_0
    (Ref.readBits_b32 hb0 (by decide)) (by decide) (Ref.readBits_b32 hb1 (by decide))
    (by decide)] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  have hpc : (PTX.next t).pc = 115 := by
    have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_bar_0] at this
    simp [PTX.next, this]
  by_cases hw0 : 31 < g % 256
  · have hp4t : t.regs reg_pred_warp_gt0 = some (.pred true) := by simpa [hw0] using hp4
    obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
      run_fp L g (checkCodeTable_append path_entry_14_ok path_entry_24_ok) hpc
        (by simpa [PTX.next] using h0) (by simpa [PTX.next] using ha0)
        (by simpa [PTX.next] using h.2.2.2.1)
        (init := [(reg_pred_warp_gt0, .pred true)]) ⟨hp4t, trivial⟩
        (by dsimp only [path_entry_14, path_entry_24]; pcc_run [prod_move, prod_bra])
    refine .inl ⟨{ d with site := .bar1 }, t', by simp [next, hs, hw0], hrun,
      atD_of (hi.sub.2 (by simp [hs, Site.vec]))
        (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
        ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
    · simp only [siteFacts, holds_append, Holds]
      refine ⟨⟨?_, ?_, (hfr' _ (by simp)).trans har, trivial⟩,
        holds_frame_rowBase hbase hfr' (by simp; decide)⟩
      · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
      · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
    · exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
        by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
        fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
        by simp, by simp, by simp, by simp⟩
  · have hp4f : t.regs reg_pred_warp_gt0 = some (.pred false) := by simpa [hw0] using hp4
    have h24 : ((g % 256 &&& 24) ≠ 0) ↔ ¬ (g % 256 < 8) := by
      have hlt : g % 256 < 32 := by omega
      have : ∀ n < 32, ((n &&& 24) ≠ 0) ↔ ¬ (n < 8) := by decide
      exact this (g % 256) hlt
    have hand_eq : (BitVec.ofNat 64 (g % 256) &&&
        truncBits 32 (BitVec.ofInt 64 24)) = BitVec.ofNat 64 (g % 256 &&& 24) := by
      apply BitVec.eq_of_toNat_eq
      simp only [truncBits, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
        Nat.mod_eq_of_lt (by omega : g % 256 < 2 ^ 64)]
      have hlt : g % 256 < 32 := by omega
      have hmod : ∀ n < 32, (n &&& 24) % 2 ^ 64 = n &&& 24 := by decide
      exact (hmod (g % 256) hlt).symm
    have hlt_and : g % 256 &&& 24 < 2 ^ 32 := by
      have hlt : g % 256 < 32 := by omega
      have : ∀ n < 32, n &&& 24 < 2 ^ 32 := by decide
      exact this (g % 256) hlt
    have hne_iff : ((↑(BitVec.ofNat 64 (g % 256 &&& 24)).toNat : Int) ≠
        ↑(truncBits 32 (BitVec.ofInt 64 0)).toNat) ↔ ¬ (g % 256 < 8) := by
      have hlt : g % 256 < 32 := by omega
      have hmod : ∀ n < 32, (n &&& 24) % 2 ^ 64 = n &&& 24 := by decide
      simp only [show (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 by decide,
        BitVec.toNat_ofNat, hmod (g % 256) hlt]
      rw [← h24]; omega
    by_cases h8 : g % 256 < 8
    · have hp5f : ¬ ((↑(BitVec.ofNat 64 (g % 256 &&& 24)).toNat : Int) ≠
          ↑(truncBits 32 (BitVec.ofInt 64 0)).toNat) := by
        rw [hne_iff]; exact not_not.mpr h8
      obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
        run_fp L g (checkCodeTable_append path_entry_14_ok
          (checkCodeTable_append path_entry_15_ok path_entry_16_ok)) hpc
          (by simpa [PTX.next] using h0) (by simpa [PTX.next] using ha0)
          (by simpa [PTX.next] using h.2.2.2.1)
          (init := [(reg_pred_warp_gt0, .pred false), (reg_tid, b32 (g % 256)),
            (reg_lane, b32 (g % 256 % 32))])
          ⟨hp4f, htid, hlane, trivial⟩
          (by dsimp only [path_entry_14, path_entry_15, path_entry_16]
              pcc_run [prod_move, prod_int, prod_bra, hS, hand_eq, eq_false hp5f, decide_false,
                trunc32_ofNat_lt (by omega : g % 256 < 2 ^ 32),
                trunc32_ofNat_lt hlt_and,
                trunc32_ofNat_lt (by omega : g % 256 % 32 < 2 ^ 32),
                trunc32_ofNat_lt (by omega : P.S < 2 ^ 32)])
      have hfr_clean : ∀ r, r ∈ rowBaseRegs → t'.regs r = t.regs r := fun r hr => by
        by_cases h1 : r = reg_tid
        · subst h1; rw [hregs', htid]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
        · by_cases h2 : r = reg_lane
          · subst h2; rw [hregs', hlane]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
          · exact hfr' r (by simp only [List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false, not_or]; revert r hr h1 h2; decide)
      refine .inl ⟨{ d with site := .ldws }, t', by simp [next, hs, hw0, h8], hrun,
        atD_of (hi.sub.2 (by simp [hs, Site.vec]))
          (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
          ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
      · simp only [siteFacts, holds_append, Holds]
        refine ⟨⟨?_, (hfr' _ (by simp)).trans har, trivial⟩, holds_rowBase_of hbase hfr_clean⟩
        rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
        simp only [Option.some.injEq, Value.bits.injEq, true_and]; apply BitVec.eq_of_toNat_eq
        simp only [show truncBits 32 (BitVec.ofInt 64 2) = BitVec.ofNat 64 2 by decide,
          show truncBits 32 (BitVec.ofInt 64 16384) = BitVec.ofNat 64 16384 by decide,
          show (BitVec.ofNat 64 2).toNat = 2 by decide, show ¬ (32 ≤ 2) by decide, ↓reduceIte]
        simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
          Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
        omega
      · exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp,
          fun _ => h8, by simp, by simp, by simp, by simp⟩
    · have hp5t : (↑(BitVec.ofNat 64 (g % 256 &&& 24)).toNat : Int) ≠
          ↑(truncBits 32 (BitVec.ofInt 64 0)).toNat := by
        rw [hne_iff]; exact h8
      obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
        run_fp L g (checkCodeTable_append path_entry_14_ok
          (checkCodeTable_append path_entry_15_ok path_entry_17_ok)) hpc
          (by simpa [PTX.next] using h0) (by simpa [PTX.next] using ha0)
          (by simpa [PTX.next] using h.2.2.2.1)
          (init := [(reg_pred_warp_gt0, .pred false), (reg_tid, b32 (g % 256)),
            (reg_lane, b32 (g % 256 % 32))])
          ⟨hp4f, htid, hlane, trivial⟩
          (by dsimp only [path_entry_14, path_entry_15, path_entry_17]
              pcc_run [prod_move, prod_int, prod_bra, hand_eq, eq_true hp5t, decide_true,
                trunc32_ofNat_lt (by omega : g % 256 < 2 ^ 32),
                trunc32_ofNat_lt hlt_and,
                trunc32_ofNat_lt (by omega : g % 256 % 32 < 2 ^ 32)])
      have hfr_clean : ∀ r, r ∈ rowBaseRegs → t'.regs r = t.regs r := fun r hr => by
        by_cases h1 : r = reg_tid
        · subst h1; rw [hregs', htid]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
        · by_cases h2 : r = reg_lane
          · subst h2; rw [hregs', hlane]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
          · exact hfr' r (by simp only [List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false, not_or]; revert r hr h1 h2; decide)
      refine .inl ⟨{ d with site := .bfb 0, u := b32 0 }, t', by simp [next, hs, hw0, h8], hrun,
        atD_of (hi.sub.2 (by simp [hs, Site.vec]))
          (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
          ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
      · simp only [siteFacts, holds_append, Holds]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, (hfr' _ (by simp)).trans har, trivial⟩,
          holds_rowBase_of hbase hfr_clean⟩
        · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
        · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
        · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
        · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
        · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver]
          simp only [Option.some.injEq, Value.pred.injEq, decide_eq_decide,
            show truncBits 32 (BitVec.ofInt 64 0) = BitVec.ofNat 64 0 by decide,
            BitVec.toNat_ofNat, Nat.zero_mod,
            Nat.mod_eq_of_lt (by omega : g % 256 % 32 < 2 ^ 64)]
          omega
      · exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp,
          fun _ h' => by cases h'; exact ⟨by decide, by omega⟩,
          by simp, by simp, by simp, fun _ => rfl, by simp⟩

private theorem step_ldws (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .ldws) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hB := hpre.hyp.block; have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign
  have h8 := hi.ldws hs
  have h0 : t.sub = 0 := h.2.1.trans (hi.sub.2 (by simp [hs, Site.vec]))
  have ha0 : t.acc = [] := by
    have ha := hi.acc; simp [hs, Site.vload] at ha; rw [h.2.2.1]; exact ha
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨haddr, har, -⟩ := hF.1; have hbase := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, -, hlane, -⟩ := hB2
  rw [hs] at hc
  rw [tmpl_load_shared (A := Prod) (L := L) (g := g) hc code_load_2 (hsub := h0)
    (hreg := haddr) (ha := by show _ + 0 < 2 ^ 32; omega)
    (hal := by show (_ + 0) % 4 = 0; omega)] at hf
  obtain ⟨bs, -, rfl, hu⟩ := hf; cases hu
  cases hb : rebuild 3 bs with
  | error f =>
    exact .inr ⟨by simp [next, hs, hb],
      Core.Machine.dead_of_fault (f := f) (afterLoad_fault hb)⟩
  | ok v =>
    have hnl : ¬ t.sub + 1 < ([reg_load_2_dst0]).length := by simp [h0]
    have hu_eq : afterLoad t [reg_load_2_dst0] bs =
        { setReg t reg_load_2_dst0 v with pc := t.pc + 1, sub := 0, acc := [] } := by
      rw [afterLoad_last hb hnl, ha0]; rfl
    rw [hu_eq]
    have hpc : ({ setReg t reg_load_2_dst0 v with pc := t.pc + 1, sub := 0, acc := [] } :
        TState).pc = 125 := by
      have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_load_2] at this ⊢; omega
    have hflt : ({ setReg t reg_load_2_dst0 v with pc := t.pc + 1, sub := 0, acc := [] } :
        TState).fault = none := by simp [setReg, h.2.2.2.1]
    have hinit : Holds ({ setReg t reg_load_2_dst0 v with pc := t.pc + 1, sub := 0, acc := [] } :
        TState).regs [(reg_lane, b32 (g % 256 % 32))] := by
      simp [Holds, setReg, Function.update_of_ne, hlane]
    obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
      run_fp L g path_entry_17_ok hpc rfl rfl hflt hinit
        (by dsimp only [path_entry_17]; pcc_run [prod_move, prod_int,
          trunc32_ofNat_lt (by omega : g % 256 % 32 < 2 ^ 32)])
    have hfr_clean : ∀ r, r ∈ rowBaseRegs → t'.regs r = t.regs r := fun r hr => by
      by_cases h1 : r = reg_lane
      · subst h1; rw [hregs', hlane]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
      · exact (hfr' r (by simp only [List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, not_or]; revert r hr h1; decide)).trans
          (by simp [setReg, Function.update_of_ne (by revert r hr; decide : r ≠ reg_load_2_dst0)])
    have hv_reg : t'.regs reg_shfl_6_src0 = some v := by
      rw [hfr' _ (by simp)]; simp [setReg, reg_shfl_6_src0, reg_load_2_dst0]
    by_cases hvb : v.bytes = 4
    · refine .inl ⟨{ d with site := .bfb 0, u := v }, t', by simp [next, hs, hb, hvb], hrun,
        atD_of (hi.sub.2 (by simp [hs, Site.vec]))
          (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
          ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
      · simp only [siteFacts, holds_append, Holds]
        refine ⟨⟨hv_reg, ?_, ?_, ?_, ?_,
          (hfr' _ (by simp)).trans (by simp [setReg, Function.update_of_ne, har]), trivial⟩,
          holds_rowBase_of hbase hfr_clean⟩
        · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
        · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
        · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
        · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver]
          simp only [Option.some.injEq, Value.pred.injEq, decide_eq_decide,
            show truncBits 32 (BitVec.ofInt 64 0) = BitVec.ofNat 64 0 by decide,
            BitVec.toNat_ofNat, Nat.zero_mod,
            Nat.mod_eq_of_lt (by omega : g % 256 % 32 < 2 ^ 64)]
          omega
      · exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp,
          fun _ h' => by cases h'; exact ⟨by decide, by omega⟩,
          by simp, by simp, by simp, fun _ => hvb, by simp⟩
    · refine .inr ⟨by simp [next, hs, hb, hvb], t', .typeMismatch, hrun, ?_⟩
      have hb32 : L.block % 32 = 0 := by omega
      have h16 : t'.regs reg_shfl_6_src1 = some (b32 16) := by
        rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
      have h31 : t'.regs reg_shfl_6_src2 = some (b32 31) := by
        rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
      have hm1 : t'.regs reg_shfl_6_src3 = some (b32 4294967295) := by
        rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
      have hra : readValue L g t' 32 (.reg reg_shfl_6_src0) = .ok v := by
        simp [readValue, readReg, hv_reg, pure, Except.pure]
      simp only [out, hflt', hpc', show (129 : Nat) = Shard0.pc_shfl_6 from rfl, kernel,
        code_shfl_6, guardHolds, pure, Except.pure, Op.isLocal, Bool.false_eq_true, ↓reduceIte,
        eventTmpl, warpTmpl, shflTmpl, WarpInstr.rule, hra, Ref.readBits_b32 h16 (by decide),
        Ref.readBits_b32 h31 (by decide), Ref.readBits_b32 hm1 (by decide), hb32, hvb,
        BitVec.toNat_ofNat, show 4294967295 % 2 ^ 64 = 2 ^ 32 - 1 by decide, ↓reduceIte]
      rfl

private theorem step_bfb (hpre : Pre P L mem0) {d : D} {k : Nat} {t u : TState} {ins : Instr}
    {e : Event} (hs : d.site = .bfb k) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hb32 : L.block % 32 = 0 := by have := hpre.hyp.block; omega
  have hS := hpre.hyp.shared; have hSE := hpre.hyp.sharedEnd
  obtain ⟨hk5, hw0⟩ := hi.bfb k hs
  have h0 : t.sub = 0 := h.2.1.trans (hi.sub.2 (by simp [hs, Site.vec]))
  have ha0 : t.acc = [] := by
    have ha := hi.acc; simp [hs, Site.vload] at ha; rw [h.2.2.1]; exact ha
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  rw [hs] at hc
  interval_cases k
  · simp only [siteFacts, hs, holds_append, Holds] at hF
    obtain ⟨hva, h16, h31, hm1, hp6, har, -⟩ := hF.1; have hbase := hF.2
    rw [site_tmpl_shfl_bfly hb32 hc code_shfl_6 hva (hi.u hs) h16 (by decide) h31 hm1] at hf
    obtain ⟨recv, ok, rfl, hu⟩ := hf; cases hu
    obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hsum, hoff, hfr'⟩ :=
      run_bf_mid (L := L) (g := g) (t := PTX.next (setReg t reg_shfl_6_dst0 recv))
        (va := d.u) (vb := recv)
        (hpc := by have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_6] at this
                   simp [PTX.next, setReg, this])
        (hf := by simp [PTX.next, setReg, h.2.2.2.1])
        (ha := by simp [PTX.next, setReg, hva]) (hb := by simp [PTX.next, setReg])
        (hc0 := codeTable_at path_entry_18_ok (i := 0) rfl)
        (hc1 := codeTable_at path_entry_18_ok (i := 1) rfl) (by decide)
    by_cases hok : (floatE (addI true) [d.u, recv]).toBool = true
    · refine .inl ⟨bfbNext g d 0 recv, t', by simp [next, hs, bsumV, hok], hrun.1 hok,
        atD_of (by simp [bfbNext]; exact hi.sub.2 (by simp [hs, Site.vec]))
          (by simp [bfbNext]; have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
          ⟨hpc', hsub'.trans (by simp [PTX.next, setReg, h0]),
           hacc'.trans (by simp [PTX.next, setReg, ha0]), hflt', ?_⟩, ?_⟩
      · show Holds t'.regs (siteFacts P g
          { d with site := .bfb 1, rb := Function.update d.rb 0 recv })
        simp only [siteFacts, holds_append, Holds]
        have hfr2 : ∀ r, r ∉ [reg_shfl_6_dst0, reg_shfl_7_src0, reg_shfl_7_src1] →
            t'.regs r = t.regs r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hfr' r (by simp [hr.2.1, hr.2.2])).trans (by simp [PTX.next, setReg, hr.1])
        refine ⟨⟨by rw [bsumV_succ_update]; exact hsum, by simpa [b32, truncBits] using hoff,
          (hfr2 _ (by decide)).trans h31, (hfr2 _ (by decide)).trans hm1,
          (hfr2 _ (by decide)).trans hp6, (hfr2 _ (by decide)).trans har, trivial⟩,
          holds_frame_rowBase hbase hfr2 (by decide)⟩
      · exact ⟨⟨by simp [bfbNext, Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [bfbNext, Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp [bfbNext], by simp [bfbNext],
          fun _ h' => by simp [bfbNext] at h'; exact ⟨by omega, hw0⟩,
          by simp [bfbNext], by simp [bfbNext], by simp [bfbNext], by simp [bfbNext],
          by simp [bfbNext]⟩
    · exact .inr ⟨by simp [next, hs, bsumV, hok], hrun.2 hok⟩
  · simp only [siteFacts, hs, holds_append, Holds] at hF
    obtain ⟨hva, h8, h31, hm1, hp6, har, -⟩ := hF.1; have hbase := hF.2
    rw [site_tmpl_shfl_bfly hb32 hc code_shfl_7 hva (addV_bytes _ _) h8 (by decide) h31 hm1] at hf
    obtain ⟨recv, ok, rfl, hu⟩ := hf; cases hu
    obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hsum, hoff, hfr'⟩ :=
      run_bf_mid (L := L) (g := g) (t := PTX.next (setReg t reg_shfl_7_dst0 recv))
        (va := bsumV d.u d.rb 1) (vb := recv)
        (hpc := by have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_7] at this
                   simp [PTX.next, setReg, this])
        (hf := by simp [PTX.next, setReg, h.2.2.2.1])
        (ha := by simp [PTX.next, setReg, hva]) (hb := by simp [PTX.next, setReg])
        (hc0 := codeTable_at path_entry_19_ok (i := 0) rfl)
        (hc1 := codeTable_at path_entry_19_ok (i := 1) rfl) (by decide)
    by_cases hok : (floatE (addI true) [bsumV d.u d.rb 1, recv]).toBool = true
    · refine .inl ⟨bfbNext g d 1 recv, t', by simp [next, hs, hok], hrun.1 hok,
        atD_of (by simp [bfbNext]; exact hi.sub.2 (by simp [hs, Site.vec]))
          (by simp [bfbNext]; have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
          ⟨hpc', hsub'.trans (by simp [PTX.next, setReg, h0]),
           hacc'.trans (by simp [PTX.next, setReg, ha0]), hflt', ?_⟩, ?_⟩
      · show Holds t'.regs (siteFacts P g
          { d with site := .bfb 2, rb := Function.update d.rb 1 recv })
        simp only [siteFacts, holds_append, Holds]
        have hfr2 : ∀ r, r ∉ [reg_shfl_7_dst0, reg_shfl_8_src0, reg_shfl_8_src1] →
            t'.regs r = t.regs r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hfr' r (by simp [hr.2.1, hr.2.2])).trans (by simp [PTX.next, setReg, hr.1])
        refine ⟨⟨by rw [bsumV_succ_update]; exact hsum, by simpa [b32, truncBits] using hoff,
          (hfr2 _ (by decide)).trans h31, (hfr2 _ (by decide)).trans hm1,
          (hfr2 _ (by decide)).trans hp6, (hfr2 _ (by decide)).trans har, trivial⟩,
          holds_frame_rowBase hbase hfr2 (by decide)⟩
      · exact ⟨⟨by simp [bfbNext, Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [bfbNext, Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp [bfbNext], by simp [bfbNext],
          fun _ h' => by simp [bfbNext] at h'; exact ⟨by omega, hw0⟩,
          by simp [bfbNext], by simp [bfbNext], by simp [bfbNext], by simp [bfbNext],
          by simp [bfbNext]⟩
    · exact .inr ⟨by simp [next, hs, hok], hrun.2 hok⟩
  · simp only [siteFacts, hs, holds_append, Holds] at hF
    obtain ⟨hva, h4, h31, hm1, hp6, har, -⟩ := hF.1; have hbase := hF.2
    rw [site_tmpl_shfl_bfly hb32 hc code_shfl_8 hva (addV_bytes _ _) h4 (by decide) h31 hm1] at hf
    obtain ⟨recv, ok, rfl, hu⟩ := hf; cases hu
    obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hsum, hoff, hfr'⟩ :=
      run_bf_mid (L := L) (g := g) (t := PTX.next (setReg t reg_shfl_8_dst0 recv))
        (va := bsumV d.u d.rb 2) (vb := recv)
        (hpc := by have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_8] at this
                   simp [PTX.next, setReg, this])
        (hf := by simp [PTX.next, setReg, h.2.2.2.1])
        (ha := by simp [PTX.next, setReg, hva]) (hb := by simp [PTX.next, setReg])
        (hc0 := codeTable_at path_entry_20_ok (i := 0) rfl)
        (hc1 := codeTable_at path_entry_20_ok (i := 1) rfl) (by decide)
    by_cases hok : (floatE (addI true) [bsumV d.u d.rb 2, recv]).toBool = true
    · refine .inl ⟨bfbNext g d 2 recv, t', by simp [next, hs, hok], hrun.1 hok,
        atD_of (by simp [bfbNext]; exact hi.sub.2 (by simp [hs, Site.vec]))
          (by simp [bfbNext]; have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
          ⟨hpc', hsub'.trans (by simp [PTX.next, setReg, h0]),
           hacc'.trans (by simp [PTX.next, setReg, ha0]), hflt', ?_⟩, ?_⟩
      · show Holds t'.regs (siteFacts P g
          { d with site := .bfb 3, rb := Function.update d.rb 2 recv })
        simp only [siteFacts, holds_append, Holds]
        have hfr2 : ∀ r, r ∉ [reg_shfl_8_dst0, reg_shfl_9_src0, reg_shfl_9_src1] →
            t'.regs r = t.regs r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hfr' r (by simp [hr.2.1, hr.2.2])).trans (by simp [PTX.next, setReg, hr.1])
        refine ⟨⟨by rw [bsumV_succ_update]; exact hsum, by simpa [b32, truncBits] using hoff,
          (hfr2 _ (by decide)).trans h31, (hfr2 _ (by decide)).trans hm1,
          (hfr2 _ (by decide)).trans hp6, (hfr2 _ (by decide)).trans har, trivial⟩,
          holds_frame_rowBase hbase hfr2 (by decide)⟩
      · exact ⟨⟨by simp [bfbNext, Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [bfbNext, Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp [bfbNext], by simp [bfbNext],
          fun _ h' => by simp [bfbNext] at h'; exact ⟨by omega, hw0⟩,
          by simp [bfbNext], by simp [bfbNext], by simp [bfbNext], by simp [bfbNext],
          by simp [bfbNext]⟩
    · exact .inr ⟨by simp [next, hs, hok], hrun.2 hok⟩
  · simp only [siteFacts, hs, holds_append, Holds] at hF
    obtain ⟨hva, h2, h31, hm1, hp6, har, -⟩ := hF.1; have hbase := hF.2
    rw [site_tmpl_shfl_bfly hb32 hc code_shfl_9 hva (addV_bytes _ _) h2 (by decide) h31 hm1] at hf
    obtain ⟨recv, ok, rfl, hu⟩ := hf; cases hu
    obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hsum, hoff, hfr'⟩ :=
      run_bf_mid (L := L) (g := g) (t := PTX.next (setReg t reg_shfl_9_dst0 recv))
        (va := bsumV d.u d.rb 3) (vb := recv)
        (hpc := by have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_9] at this
                   simp [PTX.next, setReg, this])
        (hf := by simp [PTX.next, setReg, h.2.2.2.1])
        (ha := by simp [PTX.next, setReg, hva]) (hb := by simp [PTX.next, setReg])
        (hc0 := codeTable_at path_entry_21_ok (i := 0) rfl)
        (hc1 := codeTable_at path_entry_21_ok (i := 1) rfl) (by decide)
    by_cases hok : (floatE (addI true) [bsumV d.u d.rb 3, recv]).toBool = true
    · refine .inl ⟨bfbNext g d 3 recv, t', by simp [next, hs, hok], hrun.1 hok,
        atD_of (by simp [bfbNext]; exact hi.sub.2 (by simp [hs, Site.vec]))
          (by simp [bfbNext]; have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
          ⟨hpc', hsub'.trans (by simp [PTX.next, setReg, h0]),
           hacc'.trans (by simp [PTX.next, setReg, ha0]), hflt', ?_⟩, ?_⟩
      · show Holds t'.regs (siteFacts P g
          { d with site := .bfb 4, rb := Function.update d.rb 3 recv })
        simp only [siteFacts, holds_append, Holds]
        have hfr2 : ∀ r, r ∉ [reg_shfl_9_dst0, reg_shfl_10_src0, reg_shfl_10_src1] →
            t'.regs r = t.regs r := fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          exact (hfr' r (by simp [hr.2.1, hr.2.2])).trans (by simp [PTX.next, setReg, hr.1])
        refine ⟨⟨by rw [bsumV_succ_update]; exact hsum, by simpa [b32, truncBits] using hoff,
          (hfr2 _ (by decide)).trans h31, (hfr2 _ (by decide)).trans hm1,
          (hfr2 _ (by decide)).trans hp6, (hfr2 _ (by decide)).trans har, trivial⟩,
          holds_frame_rowBase hbase hfr2 (by decide)⟩
      · exact ⟨⟨by simp [bfbNext, Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
          by simp [bfbNext, Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp [bfbNext], by simp [bfbNext],
          fun _ h' => by simp [bfbNext] at h'; exact ⟨by omega, hw0⟩,
          by simp [bfbNext], by simp [bfbNext], by simp [bfbNext], by simp [bfbNext],
          by simp [bfbNext]⟩
    · exact .inr ⟨by simp [next, hs, hok], hrun.2 hok⟩
  · simp only [siteFacts, hs, holds_append, Holds] at hF
    obtain ⟨hva, h1, h31, hm1, hp6, har, -⟩ := hF.1; have hbase := hF.2
    rw [site_tmpl_shfl_bfly hb32 hc code_shfl_10 hva (addV_bytes _ _) h1 (by decide) h31 hm1] at hf
    obtain ⟨recv, ok, rfl, hu⟩ := hf; cases hu
    let u1 := PTX.next (setReg t reg_shfl_10_dst0 recv)
    have hu1pc : u1.pc = 142 := by
      have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_shfl_10] at this
      simp [u1, PTX.next, setReg, this]
    have s0 := stepD_add (L := L) (g := g) (t := u1)
      (va := bsumV d.u d.rb 4) (vb := recv)
      (by rw [hu1pc]; exact codeTable_at path_entry_22_ok (i := 0) rfl)
      (by simp [u1, PTX.next, setReg, h.2.2.2.1])
      (by simp [u1, PTX.next, setReg, hva]) (by simp [u1, PTX.next, setReg])
    by_cases hok : (floatE (addI true) [bsumV d.u d.rb 4, recv]).toBool = true
    · let t1 := PTX.next (setReg u1 reg_store_5_val (addV (bsumV d.u d.rb 4) recv))
      have hpc1 : t1.pc = 143 := by simp [t1, PTX.next, setReg, hu1pc]
      have hsub1 : t1.sub = 0 := by simp [t1, u1, PTX.next, setReg, h0]
      have hacc1 : t1.acc = [] := by simp [t1, u1, PTX.next, setReg, ha0]
      have hflt1 : t1.fault = none := by simp [t1, u1, PTX.next, setReg, h.2.2.2.1]
      have hfr1 : ∀ r, r ∉ [reg_shfl_10_dst0, reg_store_5_val] → t1.regs r = t.regs r :=
        fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [t1, u1, PTX.next, setReg, hr.1, hr.2]
      have hp22_tail : checkCodeTable kernel path_entry_22.tail := by
        have h22 := path_entry_22_ok
        simp only [path_entry_22, List.tail, checkCodeTable, List.map_cons,
          List.cons.injEq] at h22 ⊢
        exact h22.2
      by_cases ht0 : g % 256 = 0
      · have hpf : t1.regs reg_pred_lane_nz2 = some (.pred false) := by
          rw [hfr1 _ (by decide), hp6]; simp [ht0]
        obtain ⟨t', hrun2, hpc', hsub', hacc', hflt', hregs', hfr2⟩ :=
          run_fp L g (checkCodeTable_append hp22_tail path_entry_23_ok)
            hpc1 hsub1 hacc1 hflt1 (init := [(reg_pred_lane_nz2, .pred false)]) ⟨hpf, trivial⟩
            (by dsimp only [path_entry_22, List.tail, path_entry_23]
                pcc_run [prod_move, prod_int, prod_bra, hS,
                  trunc32_ofNat_lt (by omega : P.S < 2 ^ 32)])
        have hfr3 := frame_trans hfr1 hfr2
        have hbf : bfbNext g d 4 recv =
            { d with site := .stts, rb := Function.update d.rb 4 recv } := by
          simp [bfbNext, ht0]
        refine .inl ⟨bfbNext g d 4 recv, t', by simp [next, hs, hok],
          (s0.1 hok).trans hrun2, atD_of (by rw [hbf]; exact hi.sub.2 (by simp [hs, Site.vec]))
            (by rw [hbf]; have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
            ⟨by rw [hbf]; exact hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
        · rw [hbf]; simp only [siteFacts, holds_append, Holds]
          refine ⟨⟨?_, ?_, (hfr3 _ (by simp)).trans har, trivial⟩,
            holds_frame_rowBase hbase hfr3 (by simp; decide)⟩
          · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
            simp only [Option.some.injEq, Value.bits.injEq, true_and]; apply BitVec.eq_of_toNat_eq
            simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
            omega
          · rw [hfr2 _ (by simp)]
            simp [t1, u1, PTX.next, setReg, bsumV_succ_update]
        · rw [hbf]
          exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
            by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
            fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
            fun _ => by omega, by simp, by simp, by simp⟩
      · have hpt : t1.regs reg_pred_lane_nz2 = some (.pred true) := by
          have hmod : g % 256 % 32 = g % 256 := Nat.mod_eq_of_lt hw0
          rw [hfr1 _ (by decide), hp6]; simp [hmod, ht0]
        obtain ⟨t', hrun2, hpc', hsub', hacc', hflt', hregs', hfr2⟩ :=
          run_fp L g (checkCodeTable_append hp22_tail path_entry_24_ok)
            hpc1 hsub1 hacc1 hflt1 (init := [(reg_pred_lane_nz2, .pred true)]) ⟨hpt, trivial⟩
            (by dsimp only [path_entry_22, List.tail, path_entry_24]
                pcc_run [prod_move, prod_bra])
        have hfr3 := frame_trans hfr1 hfr2
        have hbf : bfbNext g d 4 recv =
            { d with site := .bar1, rb := Function.update d.rb 4 recv } := by
          simp [bfbNext, ht0]
        refine .inl ⟨bfbNext g d 4 recv, t', by simp [next, hs, hok],
          (s0.1 hok).trans hrun2, atD_of (by rw [hbf]; exact hi.sub.2 (by simp [hs, Site.vec]))
            (by rw [hbf]; have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
            ⟨by rw [hbf]; exact hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
        · rw [hbf]; simp only [siteFacts, holds_append, Holds]
          refine ⟨⟨?_, ?_, (hfr3 _ (by simp)).trans har, trivial⟩,
            holds_frame_rowBase hbase hfr3 (by simp; decide)⟩
          · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
          · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
        · rw [hbf]
          exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
            by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
            fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
            by simp, by simp, by simp, by simp⟩
    · exact .inr ⟨by simp [next, hs, hok], s0.2 hok⟩

private theorem step_stts (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .stts) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign
  have h0 : t.sub = 0 := h.2.1.trans (hi.sub.2 (by simp [hs, Site.vec]))
  have ha0 : t.acc = [] := by
    have ha := hi.acc; simp [hs, Site.vload] at ha; rw [h.2.2.1]; exact ha
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨haddr, hv, har, -⟩ := hF.1; have hbase := hF.2
  rw [hs] at hc
  rw [tmpl_store_shared (A := Prod) (L := L) (g := g) hc code_store_5 (hsub := h0)
    (hreg := haddr) (ha := by show _ + 0 < 2 ^ 32; omega)
    (hal := by show (_ + 0) % 4 = 0; omega) (hv := hv)] at hf
  simp only [DType.width] at hf
  rw [storeValue_of_bytes (addV_bytes _ _)] at hf
  obtain ⟨rfl, hu⟩ := hf
  have hst_eq : afterStore t [.reg reg_store_5_val] = PTX.next t := by
    rw [afterStore_last (by simp [h0])]; cases t; simp [PTX.next] at h0 ⊢; exact h0.symm
  rw [hst_eq] at hu; cases hu
  have hpc : (PTX.next t).pc = 147 := by
    have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_store_5] at this
    simp [PTX.next, this]
  obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
    run_fp L g path_entry_24_ok hpc (by simpa [PTX.next] using h0) (by simpa [PTX.next] using ha0)
      (by simpa [PTX.next] using h.2.2.2.1) (init := []) trivial
      (by dsimp only [path_entry_24]; pcc_run [prod_move])
  refine .inl ⟨{ d with site := .bar1 }, t', by simp [next, hs], hrun,
    atD_of (hi.sub.2 (by simp [hs, Site.vec]))
      (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
      ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
  · simp only [siteFacts, holds_append, Holds]
    refine ⟨⟨?_, ?_, (hfr' _ (by simp)).trans har, trivial⟩,
      holds_frame_rowBase hbase hfr' (by simp; decide)⟩
    · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
    · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
  · exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
      by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
      fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp⟩

private theorem step_bar1 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .bar1) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hS := hpre.hyp.shared; have hSE := hpre.hyp.sharedEnd
  have h0 : t.sub = 0 := h.2.1.trans (hi.sub.2 (by simp [hs, Site.vec]))
  have ha0 : t.acc = [] := by
    have ha := hi.acc; simp [hs, Site.vload] at ha; rw [h.2.2.1]; exact ha
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨hb0, hb1, har, -⟩ := hF.1; have hbase := hF.2
  rw [hs] at hc
  rw [tmpl_bar_sync_n (A := Prod) (L := L) (g := g) hc code_bar_1
    (Ref.readBits_b32 hb0 (by decide)) (by decide) (Ref.readBits_b32 hb1 (by decide))
    (by decide)] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  have hpc : (PTX.next t).pc = 150 := by
    have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_bar_1] at this
    simp [PTX.next, this]
  obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
    run_fp L g path_entry_25_ok hpc (by simpa [PTX.next] using h0) (by simpa [PTX.next] using ha0)
      (by simpa [PTX.next] using h.2.2.2.1) (init := []) trivial
      (by dsimp only [path_entry_25]; pcc_run [prod_move, prod_int, hS,
        trunc32_ofNat_lt (by omega : P.S < 2 ^ 32)])
  refine .inl ⟨{ d with site := .ldts }, t', by simp [next, hs], hrun,
    atD_of (hi.sub.2 (by simp [hs, Site.vec]))
      (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
      ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
  · simp only [siteFacts, holds_append, Holds]
    refine ⟨⟨?_, (hfr' _ (by simp)).trans hb1, (hfr' _ (by simp)).trans har, trivial⟩,
      holds_frame_rowBase hbase hfr' (by simp; decide)⟩
    rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
    simp only [Option.some.injEq, Value.bits.injEq, true_and]; apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  · exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
      by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
      fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp⟩

private theorem step_ldts (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .ldts) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign
  have h0 : t.sub = 0 := h.2.1.trans (hi.sub.2 (by simp [hs, Site.vec]))
  have ha0 : t.acc = [] := by
    have ha := hi.acc; simp [hs, Site.vload] at ha; rw [h.2.2.1]; exact ha
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨haddr, hb1, har, -⟩ := hF.1; have hbase := hF.2
  rw [hs] at hc
  rw [tmpl_load_shared (A := Prod) (L := L) (g := g) hc code_load_3 (hsub := h0)
    (hreg := haddr) (ha := by show _ + 0 < 2 ^ 32; omega)
    (hal := by show (_ + 0) % 4 = 0; omega)] at hf
  obtain ⟨bs, -, rfl, hu⟩ := hf; cases hu
  cases hb : rebuild 3 bs with
  | error f =>
    exact .inr ⟨by simp [next, hs, hb],
      Core.Machine.dead_of_fault (f := f) (afterLoad_fault hb)⟩
  | ok v =>
    have hnl : ¬ t.sub + 1 < ([reg_load_3_dst0]).length := by simp [h0]
    have hu_eq : afterLoad t [reg_load_3_dst0] bs =
        { setReg t reg_load_3_dst0 v with pc := t.pc + 1, sub := 0, acc := [] } := by
      rw [afterLoad_last hb hnl, ha0]; rfl
    rw [hu_eq]
    let t0 : TState := { setReg t reg_load_3_dst0 v with pc := t.pc + 1, sub := 0, acc := [] }
    have hpc0 : t0.pc = 153 := by
      have := h.1; simp [t0, hs, SitePcs.pc, pcsVal, Shard0.pc_load_3] at this ⊢; omega
    have hf0 : t0.fault = none := by simp [t0, setReg, h.2.2.2.1]
    -- PC 153: mov.b32 275, 0f45800000
    have s0 : Tau kernel Prod L g t0 (PTX.next (setReg t0 275 c4096w)) :=
      tau_of_execLocalA (by rw [hpc0]; exact codeTable_at path_entry_26_ok (i := 0) rfl) hf0 rfl
        (by
          rw [prod_move]
          simp [execLocal, Op.rule, MoveInstr.rule, execMove, DType.width, Value.bytes, pure,
            Except.pure, bind, Except.bind, readBits, readValue, c4096w, b32])
    let t1 := PTX.next (setReg t0 275 c4096w)
    have hpc1 : t1.pc = 154 := by simp [t1, PTX.next, setReg, hpc0]
    have hflt1 : t1.fault = none := by simp [t1, PTX.next, setReg, hf0]
    have hc4096 : t1.regs 275 = some c4096w := by simp [t1, PTX.next, setReg]
    have hv1 : t1.regs reg_load_3_dst0 = some v := by
      simp [t1, t0, PTX.next, setReg, reg_load_3_dst0]
    -- PC 154: div.approx.ftz.f32
    have s1 := stepD_div (L := L) (g := g) (t := t1) (va := v) (vb := c4096w)
      (by rw [hpc1]; exact codeTable_at path_entry_26_ok (i := 1) rfl) hflt1 hv1 hc4096
    let t2 := PTX.next (setReg t1 276 (divV v))
    -- PC 155: add.ftz.f32 ..., 0f358637BD
    have s2 := stepD_add_imm (L := L) (g := g) (t := t2) (va := divV v)
      (by simp [t2, PTX.next, setReg, hpc1]; exact codeTable_at path_entry_26_ok (i := 2) rfl)
      (by simp [t2, PTX.next, setReg, hflt1]) (by simp [t2, PTX.next, setReg])
    let t3 := PTX.next (setReg t2 277 (addV (divV v) epsw))
    -- PC 156: rsqrt.approx.ftz.f32
    have s3 := stepD_rsqrt (L := L) (g := g) (t := t3) (va := addV (divV v) epsw)
      (by simp [t3, t2, PTX.next, setReg, hpc1]; exact codeTable_at path_entry_26_ok (i := 3) rfl)
      (by simp [t3, t2, PTX.next, setReg, hflt1]) (by simp [t3, PTX.next, setReg])
    let t4 := PTX.next (setReg t3 278 (rrV v))
    -- PC 157: mov.b64 reg_cpair, {rr, rr}
    have s4 := step_pack_ok (L := L) (g := g) (t := t4) (va := rrV v) (vb := rrV v)
      (by
        simp [t4, t3, t2, PTX.next, setReg, hpc1]
        exact codeTable_at path_entry_26_ok (i := 4) rfl)
      (by simp [t4, t3, t2, PTX.next, setReg, hflt1])
      (by simp [t4, PTX.next, setReg]) (by simp [t4, PTX.next, setReg]) (rrV_bytes v) (rrV_bytes v)
    let t5 := PTX.next (setReg t4 reg_cpair (cpair v))
    have hrunAll : RunD L g t0 t5 (ttOk v = true) := by
      have h12 := (s1.trans fun _ => s2).trans fun _ => s3
      have h13 := (RunD.rtg_trans (.single s0) h12).trans_rtg (.single s4)
      exact h13.iff (by simp [ttOk, Bool.and_eq_true, and_assoc])
    by_cases hok : ttOk v = true
    · have hfrAll : ∀ r, r ∉ [reg_load_3_dst0, 275, 276, 277, 278, reg_cpair] →
          t5.regs r = t.regs r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [t5, t4, t3, t2, t1, t0, PTX.next, setReg,
          Function.update_of_ne hr.2.2.2.2.2, Function.update_of_ne hr.2.2.2.2.1,
          Function.update_of_ne hr.2.2.2.1, Function.update_of_ne hr.2.2.1,
          Function.update_of_ne hr.2.1, Function.update_of_ne hr.1]
      refine .inl ⟨{ d with site := .ldwa, tt := v, raw := [] }, t5, by simp [next, hs, hb, hok],
        hrunAll.1 hok, atD_of (hi.sub.2 (by simp [hs, Site.vec]))
          (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
          ⟨by simp [t5, t4, t3, t2, PTX.next, setReg, hpc1, SitePcs.pc, pcsVal, Shard0.pc_load_4],
           by simp [t5, t4, t3, t2, t1, t0, PTX.next, setReg],
           by simp [t5, t4, t3, t2, t1, t0, PTX.next, setReg],
           by simp [t5, t4, t3, t2, PTX.next, setReg, hflt1], ?_⟩, ?_⟩
      · simp only [siteFacts, holds_append, Holds]
        refine ⟨⟨by simp [t5, PTX.next, setReg], (hfrAll _ (by decide)).trans hb1,
          (hfrAll _ (by decide)).trans har, trivial⟩,
          holds_frame_rowBase hbase hfrAll (by decide)⟩
      · exact ⟨⟨fun _ => by simp [hi.sub.2 (by simp [hs, Site.vec])],
          fun h' => by simp [Site.vec] at h'⟩,
          by simp [Site.vload, hi.sub.2 (by simp [hs, Site.vec])]
             have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
          by simp, by simp, by simp, by simp⟩
    · exact .inr ⟨by simp [next, hs, hb, hok], hrunAll.2 hok⟩

private theorem step_ldwa (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .ldwa) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hWE := hpre.hyp.wEnd; have hWA := hpre.hyp.wAlign
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨hcp, hb1, har, -⟩ := hF.1; have hbase := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, -, -, -, -, hld4, -⟩ := hB2
  rw [hs] at hc
  rw [tmpl_load_global_vec (A := Prod) (L := L) (g := g) hc code_load_4 (hreg := hld4)
    (ha := by show _ + 0 < 2 ^ 64; omega) (hal := by show (_ + 0) % 16 = 0; omega)] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_load_mid
      (k := fun vs => some { d with site := .ldsa0, sub := 0, acc := [], raw := vs })
      (by simp [hs, Site.vload]) (fun _ => by simp [next, hs]) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by have := hi.sub.1 (by simp [hs, Site.vec]); omega
    obtain ⟨bs, rfl, hdead | ⟨v, hn, hu⟩⟩ :=
      load_last (ds := [reg_load_4_dst0, reg_load_4_dst1, reg_load_4_dst2, reg_load_4_dst3])
        (k := fun vs => some { d with site := .ldsa0, sub := 0, acc := [], raw := vs })
        (fun _ => by simp [next, hs]) h rfl h3 hf
    · exact .inr hdead
    · subst hu
      have hlen : (d.acc ++ [v]).length = 4 := by
        have ha := hi.acc; simp [hs, Site.vload, h3] at ha; simp [ha]
      have hfr : ∀ r, r ∉ [reg_load_4_dst0, reg_load_4_dst1, reg_load_4_dst2, reg_load_4_dst3] →
          (setRegs t [reg_load_4_dst0, reg_load_4_dst1, reg_load_4_dst2, reg_load_4_dst3]
            (d.acc ++ [v])).regs r = t.regs r := fun r hr => by
        obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, d.acc ++ [v] = [v0, v1, v2, v3] := by
          rcases hlist : d.acc ++ [v] with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
            simp [hlist] at hlen
          exact ⟨v0, v1, v2, v3, rfl⟩
        rw [hv]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [setRegs, setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      refine .inl ⟨{ d with site := .ldsa0, sub := 0, acc := [], raw := d.acc ++ [v] }, _, hn,
        .refl, atD_of rfl rfl ⟨by
          have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_load_4,
            Shard0.pc_load_5] at this ⊢
          omega, rfl, rfl, by simp [setRegs_fault, h.2.2.2.1], ?_⟩, ?_⟩
      · simp only [siteFacts, holds_append, Holds]
        obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, d.acc ++ [v] = [v0, v1, v2, v3] := by
          rcases hlist : d.acc ++ [v] with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
            simp [hlist] at hlen
          exact ⟨v0, v1, v2, v3, rfl⟩
        refine ⟨⟨?_, ?_, ?_, ?_, (hfr _ (by decide)).trans hcp, (hfr _ (by decide)).trans hb1,
          (hfr _ (by decide)).trans har, trivial⟩, holds_frame_rowBase hbase hfr (by decide)⟩
        all_goals (rw [hv]; simp [setRegs, setReg, Function.update_of_ne])
      · exact ⟨⟨fun _ => by simp, fun h' => by simp [Site.vec] at h'⟩, by simp [Site.vload],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
          by simp, by simp, by simp, ⟨fun _ => hlen, by simp⟩⟩

private theorem step_ldsa0 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .ldsa0) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨hw0, hw1, hw2, hw3, hcp, hb1, har, -⟩ := hF.1; have hbase := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hs0, -⟩ := hB2
  rw [hs] at hc
  rw [tmpl_load_shared_vec (A := Prod) (L := L) (g := g) hc code_load_5 (hreg := hs0)
    (ha := by show _ + 0 < 2 ^ 32; omega) (hal := by show (_ + 0) % 16 = 0; omega)] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_load_mid
      (k := fun vs => some { d with site := .ldsa1, sub := 0, acc := [], rs0 := vs })
      (by simp [hs, Site.vload]) (fun _ => by simp [next, hs]) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by have := hi.sub.1 (by simp [hs, Site.vec]); omega
    obtain ⟨bs, rfl, hdead | ⟨v, hn, hu⟩⟩ :=
      load_last (ds := [reg_load_5_dst0, reg_load_5_dst1, reg_load_5_dst2, reg_load_5_dst3])
        (k := fun vs => some { d with site := .ldsa1, sub := 0, acc := [], rs0 := vs })
        (fun _ => by simp [next, hs]) h rfl h3 hf
    · exact .inr hdead
    · subst hu
      have hlen : (d.acc ++ [v]).length = 4 := by
        have ha := hi.acc; simp [hs, Site.vload, h3] at ha; simp [ha]
      have hfr : ∀ r, r ∉ [reg_load_5_dst0, reg_load_5_dst1, reg_load_5_dst2, reg_load_5_dst3] →
          (setRegs t [reg_load_5_dst0, reg_load_5_dst1, reg_load_5_dst2, reg_load_5_dst3]
            (d.acc ++ [v])).regs r = t.regs r := fun r hr => by
        obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, d.acc ++ [v] = [v0, v1, v2, v3] := by
          rcases hlist : d.acc ++ [v] with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
            simp [hlist] at hlen
          exact ⟨v0, v1, v2, v3, rfl⟩
        rw [hv]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [setRegs, setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      refine .inl ⟨{ d with site := .ldsa1, sub := 0, acc := [], rs0 := d.acc ++ [v] }, _, hn,
        .refl, atD_of rfl rfl ⟨by
          have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_load_5,
            Shard0.pc_load_6] at this ⊢
          omega, rfl, rfl, by simp [setRegs_fault, h.2.2.2.1], ?_⟩, ?_⟩
      · simp only [siteFacts, holds_append, Holds]
        obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, d.acc ++ [v] = [v0, v1, v2, v3] := by
          rcases hlist : d.acc ++ [v] with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
            simp [hlist] at hlen
          exact ⟨v0, v1, v2, v3, rfl⟩
        refine ⟨⟨?_, ?_, ?_, ?_, (hfr _ (by decide)).trans hw0, (hfr _ (by decide)).trans hw1,
          (hfr _ (by decide)).trans hw2, (hfr _ (by decide)).trans hw3,
          (hfr _ (by decide)).trans hcp, (hfr _ (by decide)).trans hb1,
          (hfr _ (by decide)).trans har, trivial⟩, holds_frame_rowBase hbase hfr (by decide)⟩
        all_goals (rw [hv]; simp [setRegs, setReg, Function.update_of_ne])
      · exact ⟨⟨fun _ => by simp, fun h' => by simp [Site.vec] at h'⟩, by simp [Site.vload],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
          by simp, by simp, by simp, ⟨by simp, fun _ => ⟨hi.raw.1 (by simp [hs]), hlen⟩⟩⟩

private theorem step_stoa (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .stoa) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hOE := hpre.hyp.outEnd; have hOA := hpre.hyp.outAlign
  have hrow := hi.row (by simp [hs, Site.inRow])
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨haddr, h0, h1, h2, h3, hcp, hb1, -⟩ := hF.1; have hbase := hF.2
  rw [hs] at hc
  have hsub4 := hi.sub.1 (by simp [hs, Site.vec])
  have htsub : t.sub = d.sub := h.2.1
  have htm : ∃ bs, eventTmpl Prod L g t ins.op =
      .write (vacc .global 0 (P.O + off g d.i) d.sub) bs
        (afterStore t [.reg reg_store_6_src0, .reg reg_store_6_src1,
          .reg reg_store_6_src2, .reg reg_store_6_src3]) := by
    interval_cases d.sub
    · refine ⟨(outV d.raw d.rs0 d.rs1 (cpair d.tt) 0).toBytes, ?_⟩
      rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_6
        (hsub := by simp [htsub]) (hreg := haddr)
        (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
        (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h0)]
      simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
      simp [vacc, htsub]
    · refine ⟨(outV d.raw d.rs0 d.rs1 (cpair d.tt) 1).toBytes, ?_⟩
      rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_6
        (hsub := by simp [htsub]) (hreg := haddr)
        (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
        (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h1)]
      simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
      simp [vacc, htsub]
    · refine ⟨(outV d.raw d.rs0 d.rs1 (cpair d.tt) 2).toBytes, ?_⟩
      rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_6
        (hsub := by simp [htsub]) (hreg := haddr)
        (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
        (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h2)]
      simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
      simp [vacc, htsub]
    · refine ⟨(outV d.raw d.rs0 d.rs1 (cpair d.tt) 3).toBytes, ?_⟩
      rw [tmpl_store_global_vec (A := Prod) (L := L) (g := g) hc code_store_6
        (hsub := by simp [htsub]) (hreg := haddr)
        (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
        (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega) (hv := h3)]
      simp only [DType.width]; rw [storeValue_of_bytes (outV_bytes _ _ _ _ _)]
      simp [vacc, htsub]
  obtain ⟨bs, htm⟩ := htm
  rw [htm] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_store_mid (d' := { d with site := .ldwb, sub := 0, raw := [] })
      (by simp [hs, Site.vec]) (by simp [hs, Site.vload])
      (by simp [next, hs]) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by omega
    obtain ⟨rfl, hu⟩ := hf; cases hu
    have hnl : ¬ t.sub + 1 < ([Opnd.reg reg_store_6_src0, .reg reg_store_6_src1,
        .reg reg_store_6_src2, .reg reg_store_6_src3]).length := by simp; omega
    rw [afterStore_last hnl]
    refine .inl ⟨{ d with site := .ldwb, sub := 0, raw := [] }, _,
      by simp [next, hs, storeNext, h3], .refl,
      atD_of rfl (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
        ⟨by
          have := h.1
          simp [hs, SitePcs.pc, pcsVal, Shard0.pc_store_6, Shard0.pc_load_7] at this ⊢; omega,
         rfl, by have ha := hi.acc; simp [hs, Site.vload] at ha; rw [h.2.2.1]; exact ha,
         h.2.2.2.1, ?_⟩, ?_⟩
    · simp only [siteFacts, holds_append, Holds]
      exact ⟨⟨haddr, hcp, hb1, trivial⟩, hbase⟩
    · exact ⟨⟨fun _ => by simp, fun h' => by simp [Site.vec] at h'⟩,
        by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
        fun _ => hrow, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

private theorem step_ldwb (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .ldwb) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hWE := hpre.hyp.wEnd; have hWA := hpre.hyp.wAlign
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨haddr, hcp, hb1, -⟩ := hF.1; have hbase := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, -, -, -, -, -, hld7, -⟩ := hB2
  rw [hs] at hc
  rw [tmpl_load_global_vec (A := Prod) (L := L) (g := g) hc code_load_7 (hreg := hld7)
    (ha := by show _ + 0 < 2 ^ 64; omega) (hal := by show (_ + 0) % 16 = 0; omega)] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_load_mid
      (k := fun vs => some { d with site := .ldsb0, sub := 0, acc := [], raw := vs })
      (by simp [hs, Site.vload]) (fun _ => by simp [next, hs]) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by have := hi.sub.1 (by simp [hs, Site.vec]); omega
    obtain ⟨bs, rfl, hdead | ⟨v, hn, hu⟩⟩ :=
      load_last (ds := [reg_load_7_dst0, reg_load_7_dst1, reg_load_7_dst2, reg_load_7_dst3])
        (k := fun vs => some { d with site := .ldsb0, sub := 0, acc := [], raw := vs })
        (fun _ => by simp [next, hs]) h rfl h3 hf
    · exact .inr hdead
    · subst hu
      have hlen : (d.acc ++ [v]).length = 4 := by
        have ha := hi.acc; simp [hs, Site.vload, h3] at ha; simp [ha]
      have hfr : ∀ r, r ∉ [reg_load_7_dst0, reg_load_7_dst1, reg_load_7_dst2, reg_load_7_dst3] →
          (setRegs t [reg_load_7_dst0, reg_load_7_dst1, reg_load_7_dst2, reg_load_7_dst3]
            (d.acc ++ [v])).regs r = t.regs r := fun r hr => by
        obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, d.acc ++ [v] = [v0, v1, v2, v3] := by
          rcases hlist : d.acc ++ [v] with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
            simp [hlist] at hlen
          exact ⟨v0, v1, v2, v3, rfl⟩
        rw [hv]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [setRegs, setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      refine .inl ⟨{ d with site := .ldsb0, sub := 0, acc := [], raw := d.acc ++ [v] }, _, hn,
        .refl, atD_of rfl rfl ⟨by
          have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_load_7,
            Shard0.pc_load_8] at this ⊢
          omega, rfl, rfl, by simp [setRegs_fault, h.2.2.2.1], ?_⟩, ?_⟩
      · simp only [siteFacts, holds_append, Holds]
        obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, d.acc ++ [v] = [v0, v1, v2, v3] := by
          rcases hlist : d.acc ++ [v] with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
            simp [hlist] at hlen
          exact ⟨v0, v1, v2, v3, rfl⟩
        refine ⟨⟨?_, ?_, ?_, ?_, (hfr _ (by decide)).trans haddr, (hfr _ (by decide)).trans hcp,
          (hfr _ (by decide)).trans hb1, trivial⟩, holds_frame_rowBase hbase hfr (by decide)⟩
        all_goals (rw [hv]; simp [setRegs, setReg, Function.update_of_ne])
      · exact ⟨⟨fun _ => by simp, fun h' => by simp [Site.vec] at h'⟩, by simp [Site.vload],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
          by simp, by simp, by simp, ⟨fun _ => hlen, by simp⟩⟩

private theorem step_ldsb0 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .ldsb0) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨hw0, hw1, hw2, hw3, haddr, hcp, hb1, -⟩ := hF.1; have hbase := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs2, -⟩ := hB2
  rw [hs] at hc
  rw [tmpl_load_shared_vec (A := Prod) (L := L) (g := g) hc code_load_8 (hreg := hs2)
    (ha := by show _ + 0 < 2 ^ 32; omega) (hal := by show (_ + 0) % 16 = 0; omega)] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_load_mid
      (k := fun vs => some { d with site := .ldsb1, sub := 0, acc := [], rs0 := vs })
      (by simp [hs, Site.vload]) (fun _ => by simp [next, hs]) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by have := hi.sub.1 (by simp [hs, Site.vec]); omega
    obtain ⟨bs, rfl, hdead | ⟨v, hn, hu⟩⟩ :=
      load_last (ds := [reg_load_8_dst0, reg_load_8_dst1, reg_load_8_dst2, reg_load_8_dst3])
        (k := fun vs => some { d with site := .ldsb1, sub := 0, acc := [], rs0 := vs })
        (fun _ => by simp [next, hs]) h rfl h3 hf
    · exact .inr hdead
    · subst hu
      have hlen : (d.acc ++ [v]).length = 4 := by
        have ha := hi.acc; simp [hs, Site.vload, h3] at ha; simp [ha]
      have hfr : ∀ r, r ∉ [reg_load_8_dst0, reg_load_8_dst1, reg_load_8_dst2, reg_load_8_dst3] →
          (setRegs t [reg_load_8_dst0, reg_load_8_dst1, reg_load_8_dst2, reg_load_8_dst3]
            (d.acc ++ [v])).regs r = t.regs r := fun r hr => by
        obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, d.acc ++ [v] = [v0, v1, v2, v3] := by
          rcases hlist : d.acc ++ [v] with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
            simp [hlist] at hlen
          exact ⟨v0, v1, v2, v3, rfl⟩
        rw [hv]; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [setRegs, setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      refine .inl ⟨{ d with site := .ldsb1, sub := 0, acc := [], rs0 := d.acc ++ [v] }, _, hn,
        .refl, atD_of rfl rfl ⟨by
          have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard0.pc_load_8,
            Shard0.pc_load_9] at this ⊢
          omega, rfl, rfl, by simp [setRegs_fault, h.2.2.2.1], ?_⟩, ?_⟩
      · simp only [siteFacts, holds_append, Holds]
        obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, d.acc ++ [v] = [v0, v1, v2, v3] := by
          rcases hlist : d.acc ++ [v] with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
            simp [hlist] at hlen
          exact ⟨v0, v1, v2, v3, rfl⟩
        refine ⟨⟨?_, ?_, ?_, ?_, (hfr _ (by decide)).trans hw0, (hfr _ (by decide)).trans hw1,
          (hfr _ (by decide)).trans hw2, (hfr _ (by decide)).trans hw3,
          (hfr _ (by decide)).trans haddr, (hfr _ (by decide)).trans hcp,
          (hfr _ (by decide)).trans hb1, trivial⟩, holds_frame_rowBase hbase hfr (by decide)⟩
        all_goals (rw [hv]; simp [setRegs, setReg, Function.update_of_ne])
      · exact ⟨⟨fun _ => by simp, fun h' => by simp [Site.vec] at h'⟩, by simp [Site.vload],
          fun _ => hi.row (by simp [hs, Site.inRow]), by simp, by simp, by simp, by simp,
          by simp, by simp, by simp, ⟨by simp, fun _ => ⟨hi.raw.1 (by simp [hs]), hlen⟩⟩⟩

private theorem step_stob (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .stob) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hOE := hpre.hyp.outEnd; have hOA := hpre.hyp.outAlign
  have hrow := hi.row (by simp [hs, Site.inRow])
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨haddr, h0, h1, h2, h3, hb1, -⟩ := hF.1; have hbase := hF.2
  rw [hs] at hc
  refine step_store_global_zero (s' := .bar2) (by simp [hs, Site.vec]) (by simp [hs, Site.vload])
    (fun _ => by simp [next, hs]) hi h (by rw [hs]; exact hc) (by rw [hs]; exact code_store_7)
    haddr (by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
    (by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega)
    h0 h1 h2 h3 (outV_bytes _ _ _ _ _) (outV_bytes _ _ _ _ _) (outV_bytes _ _ _ _ _)
    (outV_bytes _ _ _ _ _) hf fun _ u' hu' => ?_
  subst hu'
  have hpc : ({ t with pc := t.pc + 1, sub := 0 } : TState).pc = 288 := by
    have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard1.pc_store_7] at this ⊢; omega
  have hacc : ({ t with pc := t.pc + 1, sub := 0 } : TState).acc = [] := by
    have ha := hi.acc; simp [hs, Site.vload] at ha; rw [h.2.2.1]; exact ha
  obtain ⟨t', hrun, hpc', hsub', hacc', hflt', hregs', hfr'⟩ :=
    run_fp L g path_entry_29_ok hpc rfl hacc h.2.2.2.1 (init := []) trivial
      (by dsimp only [path_entry_29]; pcc_run [prod_move])
  refine ⟨t', hrun, atD_of rfl (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
    ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
  · simp only [siteFacts, holds_append, Holds]
    refine ⟨⟨?_, (hfr' _ (by simp)).trans hb1, trivial⟩,
      holds_frame_rowBase hbase hfr' (by simp; decide)⟩
    rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]; decide
  · exact ⟨⟨by simp [Site.vec], fun _ => rfl⟩,
      by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
      fun _ => hrow, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

private theorem step_bar2_add_row {g i : Nat} (hrow : row g i < 2 ^ 20) :
    truncBits 32 (BitVec.ofNat 64 (row g i) + truncBits 32 (BitVec.ofInt 64 152)) =
      BitVec.ofNat 64 (row g (i + 1)) := by
  rw [trunc32_ofInt_nat (i := 152) (n := 152) rfl (by omega)]; apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold row at hrow ⊢; omega

private theorem step_bar2_add_elem {g i : Nat} (hrow : row g i + 152 < 2 ^ 20) :
    truncBits 32 (BitVec.ofNat 64 (4096 * row g i + 8 * (g % 256)) +
        truncBits 32 (BitVec.ofInt 64 622592)) =
      BitVec.ofNat 64 (4096 * row g (i + 1) + 8 * (g % 256)) := by
  rw [trunc32_ofInt_nat (i := 622592) (n := 622592) rfl (by omega)]; apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold row at hrow ⊢; omega

private theorem step_bar2_loop (hpre : Pre P L mem0) {d : D} {t : TState}
    (hs : d.site = .bar2) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (h0 : t.sub = 0) (ha0 : t.acc = []) (hbase : Holds t.regs (rowBaseFacts P g d))
    (hpc : (PTX.next t).pc = 290) (hlt : row g (d.i + 1) < P.Bt) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) (PTX.next t) t' ∧
      (code P L g).AtD { d with site := .ldxa, i := d.i + 1 } t' ∧
      Inv P g { d with site := .ldxa, i := d.i + 1 } := by
  have hBt := hpre.hyp.batch; have hIE := hpre.hyp.inEnd
  have hrow := hi.row (by simp [hs, Site.inRow])
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨hI, -, hBtR, -, hlane, hrowR, helemR, -⟩ := hB2
  have hrow1_lt : row g (d.i + 1) < 2 ^ 31 := by unfold row at hrow ⊢; omega
  have hadd_row := step_bar2_add_row (g := g) (i := d.i) (by omega)
  have hadd_elem := step_bar2_add_elem (g := g) (i := d.i) (by omega)
  -- PCs 290..291: add.s32 reg_row, 152; add.s32 reg_elem, 622592
  have hp30_2 : checkCodeTable kernel (path_entry_30.take 2) := by
    have h := path_entry_30_ok; unfold checkCodeTable at h ⊢
    rw [List.map_take, List.map_take]; exact congrArg (List.take 2) h
  obtain ⟨t1, hrun1, hpc1, hsub1, hacc1, hflt1, hregs1, hfr1⟩ :=
    run_fp L g hp30_2 hpc (by simpa [PTX.next] using h0) (by simpa [PTX.next] using ha0)
      (by simpa [PTX.next] using h.2.2.2.1)
      (init := [(reg_row, b32 (row g d.i)), (reg_elem, b32 (4096 * row g d.i + 8 * (g % 256)))])
      ⟨hrowR, helemR, trivial⟩
      (by dsimp only [path_entry_30, List.take]
          pcc_run [prod_int, hadd_row, hadd_elem,
            trunc32_ofNat_lt (by unfold row at hrow ⊢; omega : row g d.i < 2 ^ 32),
            trunc32_ofNat_lt (by unfold row at hrow ⊢; omega :
              4096 * row g d.i + 8 * (g % 256) < 2 ^ 32)])
  have hrow1 : t1.regs reg_row = some (b32 (row g (d.i + 1))) := by
    rw [hregs1]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
  have helem1 : t1.regs reg_elem = some (b32 (4096 * row g (d.i + 1) + 8 * (g % 256))) := by
    rw [hregs1]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
  have hBt1 : t1.regs reg_param_3 = some (b32 P.Bt) := (hfr1 _ (by simp)).trans hBtR
  -- PC 292: setp.lt.s32 7, reg_row, reg_param_3
  have s2 : Tau kernel Prod L g t1 (PTX.next (setReg t1 7 (.pred true))) := by
    have := step_setp_lt_s32 (L := L) (g := g)
      (by rw [hpc1]; exact codeTable_at path_entry_30_ok (i := 2) rfl) hflt1
      hrow1 hBt1 hrow1_lt (by omega)
    rwa [decide_eq_true hlt] at this
  let t2 := PTX.next (setReg t1 7 (.pred true))
  -- PC 293: @%p7 bra 26
  have s3 : Tau kernel Prod L g t2 { t2 with pc := 26 } :=
    step_bra_take (by
      simp [t2, PTX.next, setReg, hpc1]
      exact codeTable_at path_entry_30_ok (i := 3) rfl)
      (by simp [t2, PTX.next, setReg, hflt1]) (by simp [t2, PTX.next, setReg])
  let t3 := { t2 with pc := 26 }
  have hfr03 : ∀ r, r ∉ [7, reg_elem, reg_row] → t3.regs r = t.regs r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [t3, t2, PTX.next, setReg, Function.update_of_ne hr.1]
    exact hfr1 r (by simp [hr.2.1, hr.2.2])
  -- PCs 26..28: path_entry_3
  obtain ⟨t', hrun3, hpc', hsub', hacc', hflt', hregs', hfr3⟩ :=
    run_fp L g path_entry_3_ok (t := t3) rfl (by simp [t3, t2, PTX.next, setReg, hsub1])
      (by simp [t3, t2, PTX.next, setReg, hacc1]) (by simp [t3, t2, PTX.next, setReg, hflt1])
      (init := [(reg_param_0, b64 P.I), (reg_lane, b32 (g % 256 % 32)),
        (reg_elem, b32 (4096 * row g (d.i + 1) + 8 * (g % 256)))])
      ⟨(hfr03 _ (by decide)).trans hI, (hfr03 _ (by decide)).trans hlane,
       by simp [t3, t2, PTX.next, setReg, Function.update_of_ne, helem1], trivial⟩
      (by dsimp only [path_entry_3]
          pcc_run [prod_int, show (some IType.u == some IType.s) = false by decide,
            Bool.false_eq_true, trunc32_ofNat_lt (by omega : g % 256 % 32 < 2 ^ 32),
            trunc32_ofNat_lt (by unfold row at hrow ⊢; omega :
              4096 * row g (d.i + 1) + 8 * (g % 256) < 2 ^ 32)])
  have hrun : Relation.ReflTransGen (Tau kernel Prod L g) (PTX.next t) t' :=
    ((hrun1.trans (.single s2)).trans (.single s3)).trans hrun3
  have hfr0 : ∀ r, r ∉ [reg_load_0_addr, reg_load_0_addr_rhs, reg_pred_lane_nz,
      reg_param_0, reg_lane, reg_elem, 7, reg_row] → t'.regs r = t.regs r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (hfr3 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
      hr.2.2.2.2.2.1])).trans (hfr03 r (by simp [hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2]))
  refine ⟨t', hrun,
    atD_of (hi.sub.2 (by simp [hs, Site.vec]))
      (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
      ⟨hpc', hsub', hacc', hflt', ?_⟩, ?_⟩
  · simp only [siteFacts, holds_append, Holds]
    refine ⟨⟨?_, ?_, ?_, trivial⟩, ?_⟩
    · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b64]
      simp only [Option.some.injEq, Value.bits.injEq, true_and]; apply BitVec.eq_of_toNat_eq
      simp only [trunc32_ofInt_nat (i := 2) (n := 2) rfl (by omega),
        show (BitVec.ofNat 64 2).toNat = 2 by decide]
      simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold row at hlt ⊢; omega :
          4096 * row g (d.i + 1) + 8 * (g % 256) < 2 ^ 64)]
      unfold row at hlt ⊢; unfold off row; omega
    · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b64]
      simp only [Option.some.injEq, Value.bits.injEq, true_and]; apply BitVec.eq_of_toNat_eq
      simp only [trunc32_ofInt_nat (i := 2) (n := 2) rfl (by omega),
        show (BitVec.ofNat 64 2).toNat = 2 by decide]
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold row at hlt ⊢; omega :
          4096 * row g (d.i + 1) + 8 * (g % 256) < 2 ^ 64)]
      unfold row at hlt ⊢; unfold off row; omega
    · rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver]
      simp only [Option.some.injEq, Value.pred.injEq, decide_eq_decide,
        trunc32_ofInt_nat (i := 0) (n := 0) rfl (by omega),
        BitVec.toNat_ofNat, Nat.zero_mod,
        Nat.mod_eq_of_lt (by omega : g % 256 % 32 < 2 ^ 64)]
      omega
    · simp only [rowBaseFacts, Holds] at hbase ⊢
      refine ⟨by rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b64],
        (hfr0 _ (by decide)).trans hbase.2.1,
        (hfr0 _ (by decide)).trans hbase.2.2.1,
        (hfr0 _ (by decide)).trans hbase.2.2.2.1,
        by rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32],
        (hfr3 _ (by simp)).trans (by simp [t3, t2, PTX.next, setReg, Function.update_of_ne, hrow1]),
        by rw [hregs']; simp only [PTX.V5.Tactics.reduceToRegsOver, b32],
        (hfr0 _ (by decide)).trans hbase.2.2.2.2.2.2.2.1,
        (hfr0 _ (by decide)).trans hbase.2.2.2.2.2.2.2.2.1,
        (hfr0 _ (by decide)).trans hbase.2.2.2.2.2.2.2.2.2.1,
        (hfr0 _ (by decide)).trans hbase.2.2.2.2.2.2.2.2.2.2.1,
        (hfr0 _ (by decide)).trans hbase.2.2.2.2.2.2.2.2.2.2.2.1,
        (hfr0 _ (by decide)).trans hbase.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (hfr0 _ (by decide)).trans hbase.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        trivial⟩
  · exact ⟨⟨fun _ => by simp [hi.sub.2 (by simp [hs, Site.vec])],
      fun h' => by simp [Site.vec] at h'⟩,
      by simp [Site.vload, hi.sub.2 (by simp [hs, Site.vec])]
         have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
      fun _ => hlt, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

private theorem step_bar2_exit (hpre : Pre P L mem0) {d : D} {t : TState}
    (hs : d.site = .bar2) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (h0 : t.sub = 0) (ha0 : t.acc = []) (hbase : Holds t.regs (rowBaseFacts P g d))
    (hpc : (PTX.next t).pc = 290) (hlt : ¬ row g (d.i + 1) < P.Bt) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) (PTX.next t) t' ∧
      (code P L g).AtD { d with site := .exit, i := d.i + 1 } t' ∧
      Inv P g { d with site := .exit, i := d.i + 1 } := by
  have hBt := hpre.hyp.batch
  have hrow := hi.row (by simp [hs, Site.inRow])
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, hBtR, -, -, hrowR, helemR, -⟩ := hB2
  have hrow1_lt : row g (d.i + 1) < 2 ^ 31 := by unfold row at hrow ⊢; omega
  have hadd_row := step_bar2_add_row (g := g) (i := d.i) (by omega)
  have hadd_elem := step_bar2_add_elem (g := g) (i := d.i) (by omega)
  have hp30_2 : checkCodeTable kernel (path_entry_30.take 2) := by
    have h := path_entry_30_ok; unfold checkCodeTable at h ⊢
    rw [List.map_take, List.map_take]; exact congrArg (List.take 2) h
  obtain ⟨t1, hrun1, hpc1, hsub1, hacc1, hflt1, hregs1, hfr1⟩ :=
    run_fp L g hp30_2 hpc (by simpa [PTX.next] using h0) (by simpa [PTX.next] using ha0)
      (by simpa [PTX.next] using h.2.2.2.1)
      (init := [(reg_row, b32 (row g d.i)), (reg_elem, b32 (4096 * row g d.i + 8 * (g % 256)))])
      ⟨hrowR, helemR, trivial⟩
      (by dsimp only [path_entry_30, List.take]
          pcc_run [prod_int, hadd_row, hadd_elem,
            trunc32_ofNat_lt (by unfold row at hrow ⊢; omega : row g d.i < 2 ^ 32),
            trunc32_ofNat_lt (by unfold row at hrow ⊢; omega :
              4096 * row g d.i + 8 * (g % 256) < 2 ^ 32)])
  have hrow1 : t1.regs reg_row = some (b32 (row g (d.i + 1))) := by
    rw [hregs1]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
  have hBt1 : t1.regs reg_param_3 = some (b32 P.Bt) := (hfr1 _ (by simp)).trans hBtR
  have s2 : Tau kernel Prod L g t1 (PTX.next (setReg t1 7 (.pred false))) := by
    have := step_setp_lt_s32 (L := L) (g := g)
      (by rw [hpc1]; exact codeTable_at path_entry_30_ok (i := 2) rfl) hflt1
      hrow1 hBt1 hrow1_lt (by omega)
    rwa [decide_eq_false hlt] at this
  let t2 := PTX.next (setReg t1 7 (.pred false))
  have s3 : Tau kernel Prod L g t2 (PTX.next t2) :=
    step_bra_skip (by
      simp [t2, PTX.next, setReg, hpc1]
      exact codeTable_at path_entry_30_ok (i := 3) rfl)
      (by simp [t2, PTX.next, setReg, hflt1]) (by simp [t2, PTX.next, setReg, hsub1])
      (by simp [t2, PTX.next, setReg, hacc1]) (by simp [t2, PTX.next, setReg])
  refine ⟨PTX.next t2, (hrun1.trans (.single s2)).trans (.single s3),
    atD_of (hi.sub.2 (by simp [hs, Site.vec]))
      (by have ha := hi.acc; simp [hs, Site.vload] at ha; exact ha)
      ⟨by simp [t2, PTX.next, setReg, hpc1, SitePcs.pc, pcsVal, Shard1.pc_exit_0],
       by simp [t2, PTX.next, setReg, hsub1],
       by simp [t2, PTX.next, setReg, hacc1],
       by simp [t2, PTX.next, setReg, hflt1], trivial⟩, ?_⟩
  exact ⟨⟨by simp [Site.vec], fun _ => hi.sub.2 (by simp [hs, Site.vec])⟩,
    by simp [Site.vload]; have ha := hi.acc; simp [hs, Site.vload] at ha; simp [ha],
    by simp [Site.inRow], fun _ => by dsimp only; simp only [row] at hlt; omega, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp⟩

private theorem step_bar2 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .bar2) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have h0 : t.sub = 0 := h.2.1.trans (hi.sub.2 (by simp [hs, Site.vec]))
  have ha0 : t.acc = [] := by
    have ha := hi.acc; simp [hs, Site.vload] at ha; rw [h.2.2.1]; exact ha
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨hb0, hb1, -⟩ := hF.1; have hbase := hF.2
  rw [hs] at hc
  rw [tmpl_bar_sync_n (A := Prod) (L := L) (g := g) hc code_bar_2
    (Ref.readBits_b32 hb0 (by decide)) (by decide) (Ref.readBits_b32 hb1 (by decide))
    (by decide)] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  have hpc : (PTX.next t).pc = 290 := by
    have := h.1; simp [hs, SitePcs.pc, pcsVal, Shard1.pc_bar_2] at this
    simp [PTX.next, this]
  by_cases hlt : row g (d.i + 1) < P.Bt
  · obtain ⟨t', hrun, hat', hi'⟩ := step_bar2_loop hpre hs hi h h0 ha0 hbase hpc hlt
    exact .inl ⟨{ d with site := .ldxa, i := d.i + 1 }, t', by simp [next, hs, hlt],
      hrun, hat', hi'⟩
  · obtain ⟨t', hrun, hat', hi'⟩ := step_bar2_exit hpre hs hi h h0 ha0 hbase hpc hlt
    exact .inl ⟨{ d with site := .exit, i := d.i + 1 }, t', by simp [next, hs, hlt],
      hrun, hat', hi'⟩

/-! ### 5. Tile-math steps (`step_ldxa`, `step_ldxb`, `step_ldsa1`, `step_ldsb1`) -/

private theorem step_ldxa (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .ldxa) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hIE := hpre.hyp.inEnd; have hIA := hpre.hyp.inAlign
  have hrow := hi.row (by simp [hs, Site.inRow])
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨haddr, har, hp3, -⟩ := hF.1; have hbase := hF.2
  rw [hs] at hc
  rw [tmpl_load_global_vec (A := Prod) (L := L) (g := g) hc code_load_0 (hreg := haddr)
    (ha := by unfold row at hrow; unfold off row; show _ + 0 < 2 ^ 64; omega)
    (hal := by unfold row at hrow; unfold off row; show (_ + 0) % 16 = 0; omega)] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_load_mid
      (k := fun vs => if xOk vs z0 then some
          { d with site := .stxa0, sub := 0, acc := [], xa := vs }
        else none)
      (by simp [hs, Site.vload]) (fun _ => by simp [next, hs]) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by have := hi.sub.1 (by simp [hs, Site.vec]); omega
    obtain ⟨bs, rfl, hdead | ⟨v, hn, hu⟩⟩ :=
      load_last (ds := [reg_load_0_dst0, reg_load_0_dst1, reg_load_0_dst2, reg_load_0_dst3])
        (k := fun vs => if xOk vs z0 then some
          { d with site := .stxa0, sub := 0, acc := [], xa := vs }
          else none)
        (fun _ => by simp [next, hs]) h rfl h3 hf
    · exact .inr hdead
    · subst hu
      set vs := d.acc ++ [v]
      have hlen : vs.length = 4 := by
        have ha := hi.acc; simp [hs, Site.vload, h3] at ha; simp [vs, ha]
      obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, vs = [v0, v1, v2, v3] := by
        rcases hlist : vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
          simp [hlist] at hlen
        exact ⟨v0, v1, v2, v3, rfl⟩
      let t0 : TState := { setRegs t [reg_load_0_dst0, reg_load_0_dst1, reg_load_0_dst2,
          reg_load_0_dst3] vs with pc := t.pc + 1, sub := 0, acc := [] }
      have hpc0 : t0.pc = 30 := by
        have := h.1; simp [t0, hs, SitePcs.pc, pcsVal, Shard0.pc_load_0] at this ⊢; omega
      have hf0 : t0.fault = none := by simp [t0, setRegs_fault, h.2.2.2.1]
      have hfr0 : ∀ r, r ∉ [reg_load_0_dst0, reg_load_0_dst1, reg_load_0_dst2,
          reg_load_0_dst3] → t0.regs r = t.regs r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [t0, hv, setRegs, setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      have hv0 : t0.regs reg_load_0_dst0 = some v0 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv1 : t0.regs reg_load_0_dst1 = some v1 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv2 : t0.regs reg_load_0_dst2 = some v2 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv3 : t0.regs reg_load_0_dst3 = some v3 := by
        simp [t0, hv, setRegs, setReg]
      -- 4x unpack + widen + widen (PCs 30..41)
      obtain ⟨t1, r1, pc1, sub1, acc1, f1, x0, x1, fr1⟩ :=
        block_unpack_widen2 (L := L) (g := g) hpc0 hf0 hv0
          (codeTable_at path_entry_4_ok (i := 0) rfl)
          (codeTable_at path_entry_4_ok (i := 1) rfl)
          (codeTable_at path_entry_4_ok (i := 2) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t2, r2, pc2, sub2, acc2, f2, x2, x3, fr2⟩ :=
        block_unpack_widen2 (L := L) (g := g) pc1 f1 ((fr1 _ (by decide)).trans hv1)
          (codeTable_at path_entry_4_ok (i := 3) rfl)
          (codeTable_at path_entry_4_ok (i := 4) rfl)
          (codeTable_at path_entry_4_ok (i := 5) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t3, r3, pc3, sub3, acc3, f3, x4, x5, fr3⟩ :=
        block_unpack_widen2 (L := L)
          (g := g) pc2 f2 ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans hv2))
          (codeTable_at path_entry_4_ok (i := 6) rfl)
          (codeTable_at path_entry_4_ok (i := 7) rfl)
          (codeTable_at path_entry_4_ok (i := 8) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t4, r4, pc4, sub4, acc4, f4, x6, x7, fr4⟩ :=
        block_unpack_widen2 (L := L) (g := g) pc3 f3
          ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans hv3)))
          (codeTable_at path_entry_4_ok (i := 9) rfl)
          (codeTable_at path_entry_4_ok (i := 10) rfl)
          (codeTable_at path_entry_4_ok (i := 11) rfl) (by decide) (by decide) (by decide)
      have hx0 : t4.regs _ = some (xw vs 0) :=
        ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans x0))).trans
          (by simp [xw, halfOf, hv])
      have hx1 : t4.regs _ = some (xw vs 1) :=
        ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans x1))).trans
          (by simp [xw, halfOf, hv])
      have hx2 : t4.regs _ = some (xw vs 2) :=
        ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans x2)).trans
          (by simp [xw, halfOf, hv])
      have hx3 : t4.regs _ = some (xw vs 3) :=
        ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans x3)).trans
          (by simp [xw, halfOf, hv])
      have hx4 : t4.regs _ = some (xw vs 4) :=
        ((fr4 _ (by decide)).trans x4).trans (by simp [xw, halfOf, hv])
      have hx5 : t4.regs _ = some (xw vs 5) :=
        ((fr4 _ (by decide)).trans x5).trans (by simp [xw, halfOf, hv])
      have hx6 : t4.regs _ = some (xw vs 6) := x6.trans (by simp [xw, halfOf, hv])
      have hx7 : t4.regs _ = some (xw vs 7) := x7.trans (by simp [xw, halfOf, hv])
      -- 1x fma(0f0)+mov + 7x fma+mov (PCs 42..57)
      obtain ⟨t5, r5, pc5, sub5, acc5, f5, a0, m0, fr5⟩ :=
        block_fma_imm_mov (L := L) (g := g) pc4 f4 hx0 (xw_bytes vs 0)
          (codeTable_at path_entry_4_ok (i := 12) rfl)
          (codeTable_at path_entry_4_ok (i := 13) rfl) (by decide) (by decide)
      obtain ⟨t6, r6, pc6, sub6, acc6, f6, a1, m1, fr6⟩ :=
        block_fma_mov (L := L) (g := g) pc5 f5 ((fr5 _ (by decide)).trans hx1) (xw_bytes vs 1) a0
          (codeTable_at path_entry_4_ok (i := 14) rfl)
          (codeTable_at path_entry_4_ok (i := 15) rfl) (by decide) (by decide)
      obtain ⟨t7, r7, pc7, sub7, acc7, f7, a2, m2, fr7⟩ :=
        block_fma_mov (L := L)
          (g := g) pc6 f6 ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hx2))
          (xw_bytes vs 2) a1
          (codeTable_at path_entry_4_ok (i := 16) rfl)
          (codeTable_at path_entry_4_ok (i := 17) rfl) (by decide) (by decide)
      obtain ⟨t8, r8, pc8, sub8, acc8, f8, a3, m3, fr8⟩ :=
        block_fma_mov (L := L) (g := g) pc7 f7
          ((fr7 _ (by decide)).trans ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hx3)))
          (xw_bytes vs 3) a2
          (codeTable_at path_entry_4_ok (i := 18) rfl)
          (codeTable_at path_entry_4_ok (i := 19) rfl) (by decide) (by decide)
      obtain ⟨t9, r9, pc9, sub9, acc9, f9, a4, m4, fr9⟩ :=
        block_fma_mov (L := L) (g := g) pc8 f8
          ((fr8 _ (by decide)).trans ((fr7 _ (by decide)).trans
            ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hx4))))
          (xw_bytes vs 4) a3
          (codeTable_at path_entry_4_ok (i := 20) rfl)
          (codeTable_at path_entry_4_ok (i := 21) rfl) (by decide) (by decide)
      obtain ⟨t10, r10, pc10, sub10, acc10, f10, a5, m5, fr10⟩ :=
        block_fma_mov (L := L) (g := g) pc9 f9
          ((fr9 _ (by decide)).trans ((fr8 _ (by decide)).trans ((fr7 _ (by decide)).trans
            ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hx5)))))
          (xw_bytes vs 5) a4
          (codeTable_at path_entry_4_ok (i := 22) rfl)
          (codeTable_at path_entry_4_ok (i := 23) rfl) (by decide) (by decide)
      obtain ⟨t11, r11, pc11, sub11, acc11, f11, a6, m6, fr11⟩ :=
        block_fma_mov (L := L) (g := g) pc10 f10
          ((fr10 _ (by decide)).trans ((fr9 _ (by decide)).trans ((fr8 _ (by decide)).trans
            ((fr7 _ (by decide)).trans ((fr6 _ (by decide)).trans ((fr5 _
              (by decide)).trans hx6))))))
          (xw_bytes vs 6) a5
          (codeTable_at path_entry_4_ok (i := 24) rfl)
          (codeTable_at path_entry_4_ok (i := 25) rfl) (by decide) (by decide)
      obtain ⟨t12, r12, pc12, sub12, acc12, f12, a7, m7, fr12⟩ :=
        block_fma_mov (L := L) (g := g) pc11 f11
          ((fr11 _ (by decide)).trans ((fr10 _ (by decide)).trans ((fr9 _ (by decide)).trans
            ((fr8 _ (by decide)).trans ((fr7 _ (by decide)).trans
              ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hx7)))))))
          (xw_bytes vs 7) a6
          (codeTable_at path_entry_4_ok (i := 26) rfl)
          (codeTable_at path_entry_4_ok (i := 27) rfl) (by decide) (by decide)
      have hrunAll : RunD L g t0 t12 (xOk vs z0 = true) := by
        have h12 := (((((((((((r1.trans fun _ => r2).trans fun _ => r3).trans fun _ => r4).trans
          fun _ => r5).trans fun _ => r6).trans fun _ => r7).trans fun _ => r8).trans
          fun _ => r9).trans fun _ => r10).trans fun _ => r11).trans fun _ => r12)
        exact h12.iff (by
          simp only [xOk, halfOf, fmaRun, Bool.and_eq_true, and_assoc, Nat.reduceDiv, Nat.reduceMod,
            Nat.one_ne_zero, ↓reduceIte, hv, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, iff_self])
      by_cases hok : xOk vs z0 = true
      · have hfrAll := frame_trans hfr0 (frame_trans fr1 (frame_trans fr2 (frame_trans fr3
          (frame_trans fr4 (frame_trans fr5 (frame_trans fr6 (frame_trans fr7
            (frame_trans fr8 (frame_trans fr9 (frame_trans fr10 (frame_trans fr11 fr12)))))))))))
        have hfrM := frame_trans fr6 (frame_trans fr7 (frame_trans fr8 (frame_trans fr9
          (frame_trans fr10 (frame_trans fr11 fr12)))))
        refine .inl ⟨{ d with site := .stxa0, sub := 0, acc := [], xa := vs }, t12,
          by rw [hn]; simp [hok], hrunAll.1 hok, atD_of rfl rfl ⟨by
            simp [pc12, SitePcs.pc, pcsVal, Shard0.pc_store_0],
            by simp [sub12, sub11, sub10, sub9, sub8, sub7, sub6, sub5, sub4, sub3, sub2, sub1, t0],
            by simp [acc12, acc11, acc10, acc9, acc8, acc7, acc6, acc5, acc4, acc3, acc2, acc1, t0],
            f12, ?_⟩, ?_⟩
        · simp only [siteFacts, holds_append, Holds]
          refine ⟨⟨(hfrM _ (by decide)).trans m0,
            (frame_trans fr7 (frame_trans fr8 (frame_trans fr9 (frame_trans fr10
              (frame_trans fr11 fr12)))) _ (by decide)).trans m1,
            (frame_trans fr8 (frame_trans fr9 (frame_trans fr10
              (frame_trans fr11 fr12))) _ (by decide)).trans m2,
            (frame_trans fr9 (frame_trans fr10 (frame_trans fr11 fr12)) _ (by decide)).trans m3,
            (frame_trans fr10 (frame_trans fr11 fr12) _ (by decide)).trans m4,
            (frame_trans fr11 fr12 _ (by decide)).trans m5,
            (fr12 _ (by decide)).trans m6, m7,
            a7, (hfrAll _ (by decide)).trans haddr, (hfrAll _ (by decide)).trans har,
            (hfrAll _ (by decide)).trans hp3, trivial⟩,
            holds_frame_rowBase hbase hfrAll (by decide)⟩
        · exact ⟨⟨fun _ => by simp, fun h' => by simp [Site.vec] at h'⟩, by simp [Site.vload],
            fun _ => hrow, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
      · exact .inr ⟨by rw [hn]; simp [hok], hrunAll.2 hok⟩

private theorem step_ldxb (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .ldxb) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hIE := hpre.hyp.inEnd; have hIA := hpre.hyp.inAlign
  have hrow := hi.row (by simp [hs, Site.inRow])
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨haddr, haccR, har, hp3, -⟩ := hF.1; have hbase := hF.2
  rw [hs] at hc
  rw [tmpl_load_global_vec (A := Prod) (L := L) (g := g) hc code_load_1 (hreg := haddr)
    (ha := by unfold row at hrow; unfold off row; show _ + 4096 < 2 ^ 64; omega)
    (hal := by unfold row at hrow; unfold off row; show (_ + 4096) % 16 = 0; omega)] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_load_mid
      (k := fun vs => if xOk vs (fmaRun d.xa 8 z0) then
          some { d with site := .stxb0, sub := 0, acc := [], xb := vs } else none)
      (by simp [hs, Site.vload]) (fun _ => by simp [next, hs]) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by have := hi.sub.1 (by simp [hs, Site.vec]); omega
    obtain ⟨bs, rfl, hdead | ⟨v, hn, hu⟩⟩ :=
      load_last (ds := [reg_load_1_dst0, reg_load_1_dst1, reg_load_1_dst2, reg_load_1_dst3])
        (k := fun vs => if xOk vs (fmaRun d.xa 8 z0) then
            some { d with site := .stxb0, sub := 0, acc := [], xb := vs } else none)
        (fun _ => by simp [next, hs]) h rfl h3 hf
    · exact .inr hdead
    · subst hu
      set vs := d.acc ++ [v]
      have hlen : vs.length = 4 := by
        have ha := hi.acc; simp [hs, Site.vload, h3] at ha; simp [vs, ha]
      obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, vs = [v0, v1, v2, v3] := by
        rcases hlist : vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
          simp [hlist] at hlen
        exact ⟨v0, v1, v2, v3, rfl⟩
      let t0 : TState := { setRegs t [reg_load_1_dst0, reg_load_1_dst1, reg_load_1_dst2,
          reg_load_1_dst3] vs with pc := t.pc + 1, sub := 0, acc := [] }
      have hpc0 : t0.pc = 62 := by
        have := h.1; simp [t0, hs, SitePcs.pc, pcsVal, Shard0.pc_load_1] at this ⊢; omega
      have hf0 : t0.fault = none := by simp [t0, setRegs_fault, h.2.2.2.1]
      have hfr0 : ∀ r, r ∉ [reg_load_1_dst0, reg_load_1_dst1, reg_load_1_dst2,
          reg_load_1_dst3] → t0.regs r = t.regs r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [t0, hv, setRegs, setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      have hv0 : t0.regs reg_load_1_dst0 = some v0 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv1 : t0.regs reg_load_1_dst1 = some v1 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv2 : t0.regs reg_load_1_dst2 = some v2 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv3 : t0.regs reg_load_1_dst3 = some v3 := by
        simp [t0, hv, setRegs, setReg]
      -- 4x unpack + widen + widen (PCs 62..73)
      obtain ⟨t1, r1, pc1, sub1, acc1, f1, x0, x1, fr1⟩ :=
        block_unpack_widen2 (L := L) (g := g) hpc0 hf0 hv0
          (codeTable_at path_entry_6_ok (i := 0) rfl)
          (codeTable_at path_entry_6_ok (i := 1) rfl)
          (codeTable_at path_entry_6_ok (i := 2) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t2, r2, pc2, sub2, acc2, f2, x2, x3, fr2⟩ :=
        block_unpack_widen2 (L := L) (g := g) pc1 f1 ((fr1 _ (by decide)).trans hv1)
          (codeTable_at path_entry_6_ok (i := 3) rfl)
          (codeTable_at path_entry_6_ok (i := 4) rfl)
          (codeTable_at path_entry_6_ok (i := 5) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t3, r3, pc3, sub3, acc3, f3, x4, x5, fr3⟩ :=
        block_unpack_widen2 (L := L)
          (g := g) pc2 f2 ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans hv2))
          (codeTable_at path_entry_6_ok (i := 6) rfl)
          (codeTable_at path_entry_6_ok (i := 7) rfl)
          (codeTable_at path_entry_6_ok (i := 8) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t4, r4, pc4, sub4, acc4, f4, x6, x7, fr4⟩ :=
        block_unpack_widen2 (L := L) (g := g) pc3 f3
          ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans hv3)))
          (codeTable_at path_entry_6_ok (i := 9) rfl)
          (codeTable_at path_entry_6_ok (i := 10) rfl)
          (codeTable_at path_entry_6_ok (i := 11) rfl) (by decide) (by decide) (by decide)
      have hfr14 := frame_trans hfr0 (frame_trans fr1 (frame_trans fr2 (frame_trans fr3 fr4)))
      have hx0 : t4.regs _ = some (xw vs 0) :=
        ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans x0))).trans
          (by simp [xw, halfOf, hv])
      have hx1 : t4.regs _ = some (xw vs 1) :=
        ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans x1))).trans
          (by simp [xw, halfOf, hv])
      have hx2 : t4.regs _ = some (xw vs 2) :=
        ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans x2)).trans
          (by simp [xw, halfOf, hv])
      have hx3 : t4.regs _ = some (xw vs 3) :=
        ((fr4 _ (by decide)).trans ((fr3 _ (by decide)).trans x3)).trans
          (by simp [xw, halfOf, hv])
      have hx4 : t4.regs _ = some (xw vs 4) :=
        ((fr4 _ (by decide)).trans x4).trans (by simp [xw, halfOf, hv])
      have hx5 : t4.regs _ = some (xw vs 5) :=
        ((fr4 _ (by decide)).trans x5).trans (by simp [xw, halfOf, hv])
      have hx6 : t4.regs _ = some (xw vs 6) := x6.trans (by simp [xw, halfOf, hv])
      have hx7 : t4.regs _ = some (xw vs 7) := x7.trans (by simp [xw, halfOf, hv])
      -- 8x fma+mov (PCs 74..89)
      obtain ⟨t5, r5, pc5, sub5, acc5, f5, a0, m0, fr5⟩ :=
        block_fma_mov (L := L) (g := g) pc4 f4 hx0 (xw_bytes vs 0)
          ((hfr14 _ (by decide)).trans haccR)
          (codeTable_at path_entry_6_ok (i := 12) rfl)
          (codeTable_at path_entry_6_ok (i := 13) rfl) (by decide) (by decide)
      obtain ⟨t6, r6, pc6, sub6, acc6, f6, a1, m1, fr6⟩ :=
        block_fma_mov (L := L) (g := g) pc5 f5 ((fr5 _ (by decide)).trans hx1) (xw_bytes vs 1) a0
          (codeTable_at path_entry_6_ok (i := 14) rfl)
          (codeTable_at path_entry_6_ok (i := 15) rfl) (by decide) (by decide)
      obtain ⟨t7, r7, pc7, sub7, acc7, f7, a2, m2, fr7⟩ :=
        block_fma_mov (L := L)
          (g := g) pc6 f6 ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hx2))
          (xw_bytes vs 2) a1
          (codeTable_at path_entry_6_ok (i := 16) rfl)
          (codeTable_at path_entry_6_ok (i := 17) rfl) (by decide) (by decide)
      obtain ⟨t8, r8, pc8, sub8, acc8, f8, a3, m3, fr8⟩ :=
        block_fma_mov (L := L) (g := g) pc7 f7
          ((fr7 _ (by decide)).trans ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hx3)))
          (xw_bytes vs 3) a2
          (codeTable_at path_entry_6_ok (i := 18) rfl)
          (codeTable_at path_entry_6_ok (i := 19) rfl) (by decide) (by decide)
      obtain ⟨t9, r9, pc9, sub9, acc9, f9, a4, m4, fr9⟩ :=
        block_fma_mov (L := L) (g := g) pc8 f8
          ((fr8 _ (by decide)).trans ((fr7 _ (by decide)).trans
            ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hx4))))
          (xw_bytes vs 4) a3
          (codeTable_at path_entry_6_ok (i := 20) rfl)
          (codeTable_at path_entry_6_ok (i := 21) rfl) (by decide) (by decide)
      obtain ⟨t10, r10, pc10, sub10, acc10, f10, a5, m5, fr10⟩ :=
        block_fma_mov (L := L) (g := g) pc9 f9
          ((fr9 _ (by decide)).trans ((fr8 _ (by decide)).trans ((fr7 _ (by decide)).trans
            ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hx5)))))
          (xw_bytes vs 5) a4
          (codeTable_at path_entry_6_ok (i := 22) rfl)
          (codeTable_at path_entry_6_ok (i := 23) rfl) (by decide) (by decide)
      obtain ⟨t11, r11, pc11, sub11, acc11, f11, a6, m6, fr11⟩ :=
        block_fma_mov (L := L) (g := g) pc10 f10
          ((fr10 _ (by decide)).trans ((fr9 _ (by decide)).trans ((fr8 _ (by decide)).trans
            ((fr7 _ (by decide)).trans ((fr6 _ (by decide)).trans ((fr5 _
              (by decide)).trans hx6))))))
          (xw_bytes vs 6) a5
          (codeTable_at path_entry_6_ok (i := 24) rfl)
          (codeTable_at path_entry_6_ok (i := 25) rfl) (by decide) (by decide)
      obtain ⟨t12, r12, pc12, sub12, acc12, f12, a7, m7, fr12⟩ :=
        block_fma_mov (L := L) (g := g) pc11 f11
          ((fr11 _ (by decide)).trans ((fr10 _ (by decide)).trans ((fr9 _ (by decide)).trans
            ((fr8 _ (by decide)).trans ((fr7 _ (by decide)).trans
              ((fr6 _ (by decide)).trans ((fr5 _ (by decide)).trans hx7)))))))
          (xw_bytes vs 7) a6
          (codeTable_at path_entry_6_ok (i := 26) rfl)
          (codeTable_at path_entry_6_ok (i := 27) rfl) (by decide) (by decide)
      have hrunAll : RunD L g t0 t12 (xOk vs (fmaRun d.xa 8 z0) = true) := by
        have h12 := (((((((((((r1.trans fun _ => r2).trans fun _ => r3).trans fun _ => r4).trans
          fun _ => r5).trans fun _ => r6).trans fun _ => r7).trans fun _ => r8).trans
          fun _ => r9).trans fun _ => r10).trans fun _ => r11).trans fun _ => r12)
        refine h12.iff ?_
        generalize fmaRun d.xa 8 z0 = z
        simp only [xOk, halfOf, fmaRun, Bool.and_eq_true, and_assoc, Nat.reduceDiv, Nat.reduceMod,
          Nat.one_ne_zero, ↓reduceIte, hv, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, iff_self]
      by_cases hok : xOk vs (fmaRun d.xa 8 z0) = true
      · have hfrAll := frame_trans hfr14 (frame_trans fr5 (frame_trans fr6 (frame_trans fr7
          (frame_trans fr8 (frame_trans fr9 (frame_trans fr10 (frame_trans fr11 fr12)))))))
        have hfrM := frame_trans fr6 (frame_trans fr7 (frame_trans fr8 (frame_trans fr9
          (frame_trans fr10 (frame_trans fr11 fr12)))))
        refine .inl ⟨{ d with site := .stxb0, sub := 0, acc := [], xb := vs }, t12,
          by rw [hn]; simp [hok], hrunAll.1 hok, atD_of rfl rfl ⟨by
            simp [pc12, SitePcs.pc, pcsVal, Shard0.pc_store_2],
            by simp [sub12, sub11, sub10, sub9, sub8, sub7, sub6, sub5, sub4, sub3, sub2, sub1, t0],
            by simp [acc12, acc11, acc10, acc9, acc8, acc7, acc6, acc5, acc4, acc3, acc2, acc1, t0],
            f12, ?_⟩, ?_⟩
        · simp only [siteFacts, holds_append, Holds]
          refine ⟨⟨(hfrM _ (by decide)).trans m0,
            (frame_trans fr7 (frame_trans fr8 (frame_trans fr9 (frame_trans fr10
              (frame_trans fr11 fr12)))) _ (by decide)).trans m1,
            (frame_trans fr8 (frame_trans fr9 (frame_trans fr10
              (frame_trans fr11 fr12))) _ (by decide)).trans m2,
            (frame_trans fr9 (frame_trans fr10 (frame_trans fr11 fr12)) _ (by decide)).trans m3,
            (frame_trans fr10 (frame_trans fr11 fr12) _ (by decide)).trans m4,
            (frame_trans fr11 fr12 _ (by decide)).trans m5,
            (fr12 _ (by decide)).trans m6, m7,
            a7, (hfrAll _ (by decide)).trans har, (hfrAll _ (by decide)).trans hp3, trivial⟩,
            holds_frame_rowBase hbase hfrAll (by decide)⟩
        · exact ⟨⟨fun _ => by simp, fun h' => by simp [Site.vec] at h'⟩, by simp [Site.vload],
            fun _ => hrow, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
      · exact .inr ⟨by rw [hn]; simp [hok], hrunAll.2 hok⟩

private theorem step_add64_reg {t : TState} {dd a b : Nat} {va vb : Nat}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.int ⟨.add, .int .s 64, false, [some dd], [.reg a, .reg b]⟩)))
    (hf : t.fault = none) (ha : t.regs a = some (b64 va)) (hb : t.regs b = some (b64 vb))
    (_hsum : va + vb < 2 ^ 64) :
    Tau kernel Prod L g t (PTX.next (setReg t dd (b64 (va + vb)))) :=
  tau_of_execLocalA hc hf rfl (by
    rw [prod_int]
    have heq : BitVec.ofNat 64 va + BitVec.ofNat 64 vb = BitVec.ofNat 64 (va + vb) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp [execLocal, Op.rule, IntInstr.rule, execInt, readBits, readValue, readReg, ha, hb,
      DType.width, pure, Except.pure, bind, Except.bind, trunc64_idem, b64, heq])

private theorem step_add64_imm {t : TState} {dd a : Nat} {va : Nat} {imm : Int} {n : Nat}
    (hc : kernel.code[t.pc]? = some (Instr.mk none
      (.int ⟨.add, .int .s 64, false, [some dd], [.reg a, .imm imm]⟩)))
    (hf : t.fault = none) (ha : t.regs a = some (b64 va)) (hi : imm = n)
    (_hsum : va + n < 2 ^ 64) :
    Tau kernel Prod L g t (PTX.next (setReg t dd (b64 (va + n)))) :=
  tau_of_execLocalA hc hf rfl (by
    rw [prod_int]
    have heq : BitVec.ofNat 64 va + BitVec.ofNat 64 n = BitVec.ofNat 64 (va + n) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp [execLocal, Op.rule, IntInstr.rule, execInt, readBits, readValue, readReg, ha,
      DType.width, pure, Except.pure, bind, Except.bind, trunc64_idem,
      trunc64_ofInt_nat hi, b64, heq])

private theorem step_ldsa1 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .ldsa1) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign; have hOE := hpre.hyp.outEnd
  have hrow := hi.row (by simp [hs, Site.inRow])
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨hr0, hr1, hr2, hr3, hw0, hw1, hw2, hw3, hcp, hb1, har, -⟩ := hF.1
  have hbase := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, hO, -, -, -, -, -, -, -, -, -, hs1, -⟩ := hB2
  rw [hs] at hc
  rw [tmpl_load_shared_vec (A := Prod) (L := L) (g := g) hc code_load_6 (hreg := hs1)
    (ha := by show _ + 0 < 2 ^ 32; omega) (hal := by show (_ + 0) % 16 = 0; omega)] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_load_mid
      (k := fun vs => if tileOk d.raw d.rs0 vs (cpair d.tt) then some (tileA d vs) else none)
      (by simp [hs, Site.vload]) (fun _ => by simp [next, hs]) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by have := hi.sub.1 (by simp [hs, Site.vec]); omega
    obtain ⟨bs, rfl, hdead | ⟨v, hn, hu⟩⟩ :=
      load_last (ds := [reg_load_6_dst0, reg_load_6_dst1, reg_load_6_dst2, reg_load_6_dst3])
        (k := fun vs => if tileOk d.raw d.rs0 vs (cpair d.tt) then some (tileA d vs) else none)
        (fun _ => by simp [next, hs]) h rfl h3 hf
    · exact .inr hdead
    · subst hu
      set vs := d.acc ++ [v]
      have hlen : vs.length = 4 := by
        have ha := hi.acc; simp [hs, Site.vload, h3] at ha; simp [vs, ha]
      obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, vs = [v0, v1, v2, v3] := by
        rcases hlist : vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
          simp [hlist] at hlen
        exact ⟨v0, v1, v2, v3, rfl⟩
      let t0 : TState := { setRegs t [reg_load_6_dst0, reg_load_6_dst1, reg_load_6_dst2,
          reg_load_6_dst3] vs with pc := t.pc + 1, sub := 0, acc := [] }
      have hpc0 : t0.pc = 161 := by
        have := h.1; simp [t0, hs, SitePcs.pc, pcsVal, Shard0.pc_load_6] at this ⊢; omega
      have hf0 : t0.fault = none := by simp [t0, setRegs_fault, h.2.2.2.1]
      have hfr0 : ∀ r, r ∉ [reg_load_6_dst0, reg_load_6_dst1, reg_load_6_dst2,
          reg_load_6_dst3] → t0.regs r = t.regs r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [t0, hv, setRegs, setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      have hv0 : t0.regs reg_load_6_dst0 = some v0 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv1 : t0.regs reg_load_6_dst1 = some v1 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv2 : t0.regs reg_load_6_dst2 = some v2 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv3 : t0.regs reg_load_6_dst3 = some v3 := by
        simp [t0, hv, setRegs, setReg]
      -- 4x unpack + widen + widen on weights (PCs 161..172)
      obtain ⟨t1, r1, pc1, sub1, acc1, f1, x0, x1, fr1⟩ :=
        block_unpack_widen2 (L := L) (g := g) hpc0 hf0 ((hfr0 _ (by decide)).trans hw0)
          (codeTable_at path_entry_27_ok (i := 0) rfl)
          (codeTable_at path_entry_27_ok (i := 1) rfl)
          (codeTable_at path_entry_27_ok (i := 2) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t2, r2, pc2, sub2, acc2, f2, x2, x3, fr2⟩ :=
        block_unpack_widen2 (L := L) (g := g) pc1 f1
          ((fr1 _ (by decide)).trans ((hfr0 _ (by decide)).trans hw1))
          (codeTable_at path_entry_27_ok (i := 3) rfl)
          (codeTable_at path_entry_27_ok (i := 4) rfl)
          (codeTable_at path_entry_27_ok (i := 5) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t3, r3, pc3, sub3, acc3, f3, x4, x5, fr3⟩ :=
        block_unpack_widen2 (L := L) (g := g) pc2 f2
          ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans ((hfr0 _ (by decide)).trans hw2)))
          (codeTable_at path_entry_27_ok (i := 6) rfl)
          (codeTable_at path_entry_27_ok (i := 7) rfl)
          (codeTable_at path_entry_27_ok (i := 8) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t4, r4, pc4, sub4, acc4, f4, x6, x7, fr4⟩ :=
        block_unpack_widen2 (L := L) (g := g) pc3 f3
          ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans
            ((fr1 _ (by decide)).trans ((hfr0 _ (by decide)).trans hw3))))
          (codeTable_at path_entry_27_ok (i := 9) rfl)
          (codeTable_at path_entry_27_ok (i := 10) rfl)
          (codeTable_at path_entry_27_ok (i := 11) rfl) (by decide) (by decide) (by decide)
      have hfr14 := frame_trans fr1 (frame_trans fr2 (frame_trans fr3 fr4))
      have hfr04 := frame_trans hfr0 hfr14
      -- 4x pack + mul2 + unpack64 + mov + mov (PCs 173..192)
      obtain ⟨t5, r5, pc5, sub5, acc5, f5, l10, h10, fr5⟩ :=
        block_pack_mul_unpack (L := L) (g := g) pc4 f4
          ((hfr04 _ (by decide)).trans hr0) ((hfr04 _ (by decide)).trans hr1)
          ((hfr04 _ (by decide)).trans hcp)
          (codeTable_at path_entry_27_ok (i := 12) rfl)
          (codeTable_at path_entry_27_ok (i := 13) rfl)
          (codeTable_at path_entry_27_ok (i := 14) rfl)
          (codeTable_at path_entry_27_ok (i := 15) rfl)
          (codeTable_at path_entry_27_ok (i := 16) rfl)
          (by decide) (by decide) (by decide) (by decide)
      have hfr05 := frame_trans hfr04 fr5
      obtain ⟨t6, r6, pc6, sub6, acc6, f6, l11, h11, fr6⟩ :=
        block_pack_mul_unpack (L := L) (g := g) pc5 f5
          ((hfr05 _ (by decide)).trans hr2) ((hfr05 _ (by decide)).trans hr3)
          ((hfr05 _ (by decide)).trans hcp)
          (codeTable_at path_entry_27_ok (i := 17) rfl)
          (codeTable_at path_entry_27_ok (i := 18) rfl)
          (codeTable_at path_entry_27_ok (i := 19) rfl)
          (codeTable_at path_entry_27_ok (i := 20) rfl)
          (codeTable_at path_entry_27_ok (i := 21) rfl)
          (by decide) (by decide) (by decide) (by decide)
      have hfr16 := frame_trans hfr14 (frame_trans fr5 fr6)
      have hfr06 := frame_trans hfr0 hfr16
      obtain ⟨t7, r7, pc7, sub7, acc7, f7, l12, h12, fr7⟩ :=
        block_pack_mul_unpack (L := L) (g := g) pc6 f6
          ((hfr16 _ (by decide)).trans hv0) ((hfr16 _ (by decide)).trans hv1)
          ((hfr06 _ (by decide)).trans hcp)
          (codeTable_at path_entry_27_ok (i := 22) rfl)
          (codeTable_at path_entry_27_ok (i := 23) rfl)
          (codeTable_at path_entry_27_ok (i := 24) rfl)
          (codeTable_at path_entry_27_ok (i := 25) rfl)
          (codeTable_at path_entry_27_ok (i := 26) rfl)
          (by decide) (by decide) (by decide) (by decide)
      have hfr17 := frame_trans hfr16 fr7
      have hfr07 := frame_trans hfr0 hfr17
      obtain ⟨t8, r8, pc8, sub8, acc8, f8, l13, h13, fr8⟩ :=
        block_pack_mul_unpack (L := L) (g := g) pc7 f7
          ((hfr17 _ (by decide)).trans hv2) ((hfr17 _ (by decide)).trans hv3)
          ((hfr07 _ (by decide)).trans hcp)
          (codeTable_at path_entry_27_ok (i := 27) rfl)
          (codeTable_at path_entry_27_ok (i := 28) rfl)
          (codeTable_at path_entry_27_ok (i := 29) rfl)
          (codeTable_at path_entry_27_ok (i := 30) rfl)
          (codeTable_at path_entry_27_ok (i := 31) rfl)
          (by decide) (by decide) (by decide) (by decide)
      have hfr58 := frame_trans fr5 (frame_trans fr6 (frame_trans fr7 fr8))
      have hfr28 := frame_trans fr2 (frame_trans fr3 (frame_trans fr4 hfr58))
      have hfr38 := frame_trans fr3 (frame_trans fr4 hfr58)
      have hfr48 := frame_trans fr4 hfr58
      have hfr68 := frame_trans fr6 (frame_trans fr7 fr8)
      have hfr78 := frame_trans fr7 fr8
      have hl10 : t8.regs _ = some (ml1 d.rs0 vs (cpair d.tt) 0) :=
        (hfr68 _ (by decide)).trans l10
      have hh10 : t8.regs _ = some (mh1 d.rs0 vs (cpair d.tt) 0) :=
        (hfr68 _ (by decide)).trans h10
      have hl11 : t8.regs _ = some (ml1 d.rs0 vs (cpair d.tt) 1) :=
        (hfr78 _ (by decide)).trans l11
      have hh11 : t8.regs _ = some (mh1 d.rs0 vs (cpair d.tt) 1) :=
        (hfr78 _ (by decide)).trans h11
      have hl12 : t8.regs _ = some (ml1 d.rs0 vs (cpair d.tt) 2) :=
        ((fr8 _ (by decide)).trans l12).trans (by simp [ml1, mm1, pw, hv])
      have hh12 : t8.regs _ = some (mh1 d.rs0 vs (cpair d.tt) 2) :=
        ((fr8 _ (by decide)).trans h12).trans (by simp [mh1, mm1, pw, hv])
      have hl13 : t8.regs _ = some (ml1 d.rs0 vs (cpair d.tt) 3) :=
        l13.trans (by simp [ml1, mm1, pw, hv])
      have hh13 : t8.regs _ = some (mh1 d.rs0 vs (cpair d.tt) 3) :=
        h13.trans (by simp [mh1, mm1, pw, hv])
      have hx0 : t8.regs _ = some (xw d.raw 0) :=
        ((hfr28 _ (by decide)).trans x0).trans (by simp [xw, halfOf])
      have hx1 : t8.regs _ = some (xw d.raw 1) :=
        ((hfr28 _ (by decide)).trans x1).trans (by simp [xw, halfOf])
      have hx2 : t8.regs _ = some (xw d.raw 2) :=
        ((hfr38 _ (by decide)).trans x2).trans (by simp [xw, halfOf])
      have hx3 : t8.regs _ = some (xw d.raw 3) :=
        ((hfr38 _ (by decide)).trans x3).trans (by simp [xw, halfOf])
      have hx4 : t8.regs _ = some (xw d.raw 4) :=
        ((hfr48 _ (by decide)).trans x4).trans (by simp [xw, halfOf])
      have hx5 : t8.regs _ = some (xw d.raw 5) :=
        ((hfr48 _ (by decide)).trans x5).trans (by simp [xw, halfOf])
      have hx6 : t8.regs _ = some (xw d.raw 6) :=
        ((hfr58 _ (by decide)).trans x6).trans (by simp [xw, halfOf])
      have hx7 : t8.regs _ = some (xw d.raw 7) :=
        ((hfr58 _ (by decide)).trans x7).trans (by simp [xw, halfOf])
      -- 4x pack2 + mul2 + unpack64 + mov + mov (PCs 193..216)
      obtain ⟨t9, r9, pc9, sub9, acc9, f9, l20, h20, fr9⟩ :=
        block_pack2_mul_unpack (L := L) (g := g) pc8 f8 hl10 hh10 hx0 hx1
          (ml1_bytes _ _ _ 0) (mh1_bytes _ _ _ 0) (xw_bytes _ 0) (xw_bytes _ 1)
          (codeTable_at path_entry_27_ok (i := 32) rfl)
          (codeTable_at path_entry_27_ok (i := 33) rfl)
          (codeTable_at path_entry_27_ok (i := 34) rfl)
          (codeTable_at path_entry_27_ok (i := 35) rfl)
          (codeTable_at path_entry_27_ok (i := 36) rfl)
          (codeTable_at path_entry_27_ok (i := 37) rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨t10, r10, pc10, sub10, acc10, f10, l21, h21, fr10⟩ :=
        block_pack2_mul_unpack (L := L) (g := g) pc9 f9
          ((fr9 _ (by decide)).trans hl11) ((fr9 _ (by decide)).trans hh11)
          ((fr9 _ (by decide)).trans hx2) ((fr9 _ (by decide)).trans hx3)
          (ml1_bytes _ _ _ 1) (mh1_bytes _ _ _ 1) (xw_bytes _ 2) (xw_bytes _ 3)
          (codeTable_at path_entry_27_ok (i := 38) rfl)
          (codeTable_at path_entry_27_ok (i := 39) rfl)
          (codeTable_at path_entry_27_ok (i := 40) rfl)
          (codeTable_at path_entry_27_ok (i := 41) rfl)
          (codeTable_at path_entry_27_ok (i := 42) rfl)
          (codeTable_at path_entry_27_ok (i := 43) rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hfr910 := frame_trans fr9 fr10
      obtain ⟨t11, r11, pc11, sub11, acc11, f11, l22, h22, fr11⟩ :=
        block_pack2_mul_unpack (L := L) (g := g) pc10 f10
          ((hfr910 _ (by decide)).trans hl12) ((hfr910 _ (by decide)).trans hh12)
          ((hfr910 _ (by decide)).trans hx4) ((hfr910 _ (by decide)).trans hx5)
          (ml1_bytes _ _ _ 2) (mh1_bytes _ _ _ 2) (xw_bytes _ 4) (xw_bytes _ 5)
          (codeTable_at path_entry_27_ok (i := 44) rfl)
          (codeTable_at path_entry_27_ok (i := 45) rfl)
          (codeTable_at path_entry_27_ok (i := 46) rfl)
          (codeTable_at path_entry_27_ok (i := 47) rfl)
          (codeTable_at path_entry_27_ok (i := 48) rfl)
          (codeTable_at path_entry_27_ok (i := 49) rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hfr911 := frame_trans hfr910 fr11
      obtain ⟨t12, r12, pc12, sub12, acc12, f12, l23, h23, fr12⟩ :=
        block_pack2_mul_unpack (L := L) (g := g) pc11 f11
          ((hfr911 _ (by decide)).trans hl13) ((hfr911 _ (by decide)).trans hh13)
          ((hfr911 _ (by decide)).trans hx6) ((hfr911 _ (by decide)).trans hx7)
          (ml1_bytes _ _ _ 3) (mh1_bytes _ _ _ 3) (xw_bytes _ 6) (xw_bytes _ 7)
          (codeTable_at path_entry_27_ok (i := 50) rfl)
          (codeTable_at path_entry_27_ok (i := 51) rfl)
          (codeTable_at path_entry_27_ok (i := 52) rfl)
          (codeTable_at path_entry_27_ok (i := 53) rfl)
          (codeTable_at path_entry_27_ok (i := 54) rfl)
          (codeTable_at path_entry_27_ok (i := 55) rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hfr1012 := frame_trans fr10 (frame_trans fr11 fr12)
      have hfr1112 := frame_trans fr11 fr12
      -- 4x cvtPair (PCs 217..220)
      obtain ⟨t13, r13, pc13, sub13, acc13, f13, o0, fr13⟩ :=
        block_cvtPair (L := L) (g := g) pc12 f12
          ((hfr1012 _ (by decide)).trans h20) ((hfr1012 _ (by decide)).trans l20)
          (codeTable_at path_entry_27_ok (i := 56) rfl)
      obtain ⟨t14, r14, pc14, sub14, acc14, f14, o1, fr14⟩ :=
        block_cvtPair (L := L) (g := g) pc13 f13
          ((fr13 _ (by decide)).trans ((hfr1112 _ (by decide)).trans h21))
          ((fr13 _ (by decide)).trans ((hfr1112 _ (by decide)).trans l21))
          (codeTable_at path_entry_27_ok (i := 57) rfl)
      obtain ⟨t15, r15, pc15, sub15, acc15, f15, o2, fr15⟩ :=
        block_cvtPair (L := L) (g := g) pc14 f14
          ((fr14 _ (by decide)).trans ((fr13 _ (by decide)).trans ((fr12 _ (by decide)).trans h22)))
          ((fr14 _ (by decide)).trans ((fr13 _ (by decide)).trans ((fr12 _ (by decide)).trans l22)))
          (codeTable_at path_entry_27_ok (i := 58) rfl)
      obtain ⟨t16, r16, pc16, sub16, acc16, f16, o3, fr16⟩ :=
        block_cvtPair (L := L) (g := g) pc15 f15
          ((fr15 _ (by decide)).trans ((fr14 _ (by decide)).trans ((fr13 _ (by decide)).trans h23)))
          ((fr15 _ (by decide)).trans ((fr14 _ (by decide)).trans ((fr13 _ (by decide)).trans l23)))
          (codeTable_at path_entry_27_ok (i := 59) rfl)
      have hfr1316 : ∀ r, r ∉ [reg_store_6_src0, reg_store_6_src1, reg_store_6_src2,
          reg_store_6_src3] → t16.regs r = t12.regs r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        exact (fr16 r hr.2.2.2).trans ((fr15 r hr.2.2.1).trans
          ((fr14 r hr.2.1).trans (fr13 r hr.1)))
      have hfr016 := frame_trans (frame_trans hfr07 fr8)
        (frame_trans (frame_trans hfr911 fr12) hfr1316)
      -- PC 221: add.s64 reg_store_6_addr, reg_param_1, reg_load_0_addr_rhs
      have s17 : Tau kernel Prod L g t16
          (PTX.next (setReg t16 reg_store_6_addr (b64 (P.O + off g d.i)))) :=
        step_add64_reg (by rw [pc16]; exact codeTable_at path_entry_27_ok (i := 60) rfl) f16
          ((hfr016 _ (by decide)).trans hO) ((hfr016 _ (by decide)).trans har)
          (by unfold row at hrow; unfold off row; omega)
      let t17 := PTX.next (setReg t16 reg_store_6_addr (b64 (P.O + off g d.i)))
      have hfr17 : ∀ r, r ∉ [reg_store_6_addr] → t17.regs r = t16.regs r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        simp [t17, PTX.next, setReg, Function.update_of_ne hr]
      have hfrAll := frame_trans hfr016 hfr17
      have hrunAll : RunD L g t0 t17 (tileOk d.raw d.rs0 vs (cpair d.tt) = true) := by
        have h16 := (((((((((((((((r1.trans fun _ => r2).trans fun _ => r3).trans
          fun _ => r4).trans fun _ => r5).trans fun _ => r6).trans fun _ => r7).trans
          fun _ => r8).trans fun _ => r9).trans fun _ => r10).trans fun _ => r11).trans
          fun _ => r12).trans fun _ => r13).trans fun _ => r14).trans fun _ => r15).trans
          fun _ => r16).trans_rtg (.single s17)
        exact h16.iff (by
          simp only [tileOk, tileW, tileP, tileQ, tileC, halfOf, pw, ml1, mh1, mm1, ml2, mh2, mm2,
            Bool.and_eq_true, and_assoc, Nat.reduceDiv, Nat.reduceMod, Nat.one_ne_zero,
            ↓reduceIte, hv, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, iff_self])
      by_cases hok : tileOk d.raw d.rs0 vs (cpair d.tt) = true
      · refine .inl ⟨tileA d vs, t17, by rw [hn]; simp [hok], hrunAll.1 hok,
          atD_of rfl rfl ⟨by simp [t17, PTX.next, setReg, tileA, pc16, SitePcs.pc, pcsVal,
            Shard0.pc_store_6],
            by simp [t17, PTX.next, setReg, sub16, sub15, sub14, sub13, sub12, sub11, sub10,
              sub9, sub8, sub7, sub6, sub5, sub4, sub3, sub2, sub1, t0],
            by simp [t17, PTX.next, setReg, acc16, acc15, acc14, acc13, acc12, acc11, acc10,
              acc9, acc8, acc7, acc6, acc5, acc4, acc3, acc2, acc1, t0],
            by simp [t17, PTX.next, setReg, f16], ?_⟩, ?_⟩
        · simp only [siteFacts, tileA, holds_append, Holds]
          refine ⟨⟨by simp [t17, PTX.next, setReg],
            (hfr17 _ (by decide)).trans ((fr16 _ (by decide)).trans
              ((fr15 _ (by decide)).trans ((fr14 _ (by decide)).trans o0))),
            (hfr17 _ (by decide)).trans ((fr16 _ (by decide)).trans
              ((fr15 _ (by decide)).trans o1)),
            (hfr17 _ (by decide)).trans ((fr16 _ (by decide)).trans o2),
            (hfr17 _ (by decide)).trans o3,
            (hfrAll _ (by decide)).trans hcp, (hfrAll _ (by decide)).trans hb1, trivial⟩,
            holds_frame_rowBase hbase hfrAll (by decide)⟩
        · exact ⟨⟨fun _ => by simp [tileA], fun h' => by simp [tileA, Site.vec] at h'⟩,
            by simp [tileA, Site.vload], fun _ => hrow, by simp [tileA], by simp [tileA],
            by simp [tileA], by simp [tileA], by simp [tileA], by simp [tileA], by simp [tileA],
            by simp [tileA]⟩
      · exact .inr ⟨by rw [hn]; simp [hok], hrunAll.2 hok⟩

private theorem step_ldsb1 (hpre : Pre P L mem0) {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .ldsb1) (hi : Inv P g d) (h : (code P L g).AtD d t)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  have hSE := hpre.hyp.sharedEnd; have hSA := hpre.hyp.sharedAlign; have hOE := hpre.hyp.outEnd
  have hrow := hi.row (by simp [hs, Site.inRow])
  have hF : Holds t.regs (siteFacts P g d) := h.2.2.2.2
  simp only [siteFacts, hs, holds_append, Holds] at hF
  obtain ⟨hr0, hr1, hr2, hr3, hw0, hw1, hw2, hw3, haddr6, hcp, hb1, -⟩ := hF.1
  have hbase := hF.2
  have hB2 := hbase; simp only [rowBaseFacts, Holds] at hB2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hs3, -⟩ := hB2
  rw [hs] at hc
  rw [tmpl_load_shared_vec (A := Prod) (L := L) (g := g) hc code_load_9 (hreg := hs3)
    (ha := by show _ + 0 < 2 ^ 32; omega) (hal := by show (_ + 0) % 16 = 0; omega)] at hf
  by_cases hlt : d.sub + 1 < 4
  · exact step_load_mid
      (k := fun vs => if tileOk d.raw d.rs0 vs (cpair d.tt) then some (tileB d vs) else none)
      (by simp [hs, Site.vload]) (fun _ => by simp [next, hs]) hi h rfl hlt hf
  · have h3 : d.sub = 3 := by have := hi.sub.1 (by simp [hs, Site.vec]); omega
    obtain ⟨bs, rfl, hdead | ⟨v, hn, hu⟩⟩ :=
      load_last (ds := [reg_load_9_dst0, reg_load_9_dst1, reg_load_9_dst2, reg_load_9_dst3])
        (k := fun vs => if tileOk d.raw d.rs0 vs (cpair d.tt) then some (tileB d vs) else none)
        (fun _ => by simp [next, hs]) h rfl h3 hf
    · exact .inr hdead
    · subst hu
      set vs := d.acc ++ [v]
      have hlen : vs.length = 4 := by
        have ha := hi.acc; simp [hs, Site.vload, h3] at ha; simp [vs, ha]
      obtain ⟨v0, v1, v2, v3, hv⟩ : ∃ v0 v1 v2 v3, vs = [v0, v1, v2, v3] := by
        rcases hlist : vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
          simp [hlist] at hlen
        exact ⟨v0, v1, v2, v3, rfl⟩
      let t0 : TState := { setRegs t [reg_load_9_dst0, reg_load_9_dst1, reg_load_9_dst2,
          reg_load_9_dst3] vs with pc := t.pc + 1, sub := 0, acc := [] }
      have hpc0 : t0.pc = 226 := by
        have := h.1; simp [t0, hs, SitePcs.pc, pcsVal, Shard0.pc_load_9] at this ⊢; omega
      have hf0 : t0.fault = none := by simp [t0, setRegs_fault, h.2.2.2.1]
      have hfr0 : ∀ r, r ∉ [reg_load_9_dst0, reg_load_9_dst1, reg_load_9_dst2,
          reg_load_9_dst3] → t0.regs r = t.regs r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [t0, hv, setRegs, setReg, Function.update_of_ne, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
      have hv0 : t0.regs reg_load_9_dst0 = some v0 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv1 : t0.regs reg_load_9_dst1 = some v1 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv2 : t0.regs reg_load_9_dst2 = some v2 := by
        simp [t0, hv, setRegs, setReg, Function.update_of_ne]
      have hv3 : t0.regs reg_load_9_dst3 = some v3 := by
        simp [t0, hv, setRegs, setReg]
      -- 4x unpack + widen + widen on weights (PCs 226..237, path_entry_28a indices 0..11)
      obtain ⟨t1, r1, pc1, sub1, acc1, f1, x0, x1, fr1⟩ :=
        block_unpack_widen2 (L := L) (g := g) hpc0 hf0 ((hfr0 _ (by decide)).trans hw0)
          (codeTable_at path_entry_28a_ok (i := 0) rfl)
          (codeTable_at path_entry_28a_ok (i := 1) rfl)
          (codeTable_at path_entry_28a_ok (i := 2) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t2, r2, pc2, sub2, acc2, f2, x2, x3, fr2⟩ :=
        block_unpack_widen2 (L := L) (g := g) pc1 f1
          ((fr1 _ (by decide)).trans ((hfr0 _ (by decide)).trans hw1))
          (codeTable_at path_entry_28a_ok (i := 3) rfl)
          (codeTable_at path_entry_28a_ok (i := 4) rfl)
          (codeTable_at path_entry_28a_ok (i := 5) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t3, r3, pc3, sub3, acc3, f3, x4, x5, fr3⟩ :=
        block_unpack_widen2 (L := L) (g := g) pc2 f2
          ((fr2 _ (by decide)).trans ((fr1 _ (by decide)).trans ((hfr0 _ (by decide)).trans hw2)))
          (codeTable_at path_entry_28a_ok (i := 6) rfl)
          (codeTable_at path_entry_28a_ok (i := 7) rfl)
          (codeTable_at path_entry_28a_ok (i := 8) rfl) (by decide) (by decide) (by decide)
      obtain ⟨t4, r4, pc4, sub4, acc4, f4, x6, x7, fr4⟩ :=
        block_unpack_widen2 (L := L) (g := g) pc3 f3
          ((fr3 _ (by decide)).trans ((fr2 _ (by decide)).trans
            ((fr1 _ (by decide)).trans ((hfr0 _ (by decide)).trans hw3))))
          (codeTable_at path_entry_28a_ok (i := 9) rfl)
          (codeTable_at path_entry_28a_ok (i := 10) rfl)
          (codeTable_at path_entry_28a_ok (i := 11) rfl) (by decide) (by decide) (by decide)
      have hfr14 := frame_trans fr1 (frame_trans fr2 (frame_trans fr3 fr4))
      have hfr04 := frame_trans hfr0 hfr14
      -- 4x pack + mul2 + unpack64 + mov + mov (PCs 238..257: 28a 12..29 + 28b 0..1)
      obtain ⟨t5, r5, pc5, sub5, acc5, f5, l10, h10, fr5⟩ :=
        block_pack_mul_unpack (L := L) (g := g) pc4 f4
          ((hfr04 _ (by decide)).trans hr0) ((hfr04 _ (by decide)).trans hr1)
          ((hfr04 _ (by decide)).trans hcp)
          (codeTable_at path_entry_28a_ok (i := 12) rfl)
          (codeTable_at path_entry_28a_ok (i := 13) rfl)
          (codeTable_at path_entry_28a_ok (i := 14) rfl)
          (codeTable_at path_entry_28a_ok (i := 15) rfl)
          (codeTable_at path_entry_28a_ok (i := 16) rfl)
          (by decide) (by decide) (by decide) (by decide)
      have hfr05 := frame_trans hfr04 fr5
      obtain ⟨t6, r6, pc6, sub6, acc6, f6, l11, h11, fr6⟩ :=
        block_pack_mul_unpack (L := L) (g := g) pc5 f5
          ((hfr05 _ (by decide)).trans hr2) ((hfr05 _ (by decide)).trans hr3)
          ((hfr05 _ (by decide)).trans hcp)
          (codeTable_at path_entry_28a_ok (i := 17) rfl)
          (codeTable_at path_entry_28a_ok (i := 18) rfl)
          (codeTable_at path_entry_28a_ok (i := 19) rfl)
          (codeTable_at path_entry_28a_ok (i := 20) rfl)
          (codeTable_at path_entry_28a_ok (i := 21) rfl)
          (by decide) (by decide) (by decide) (by decide)
      have hfr16 := frame_trans hfr14 (frame_trans fr5 fr6)
      have hfr06 := frame_trans hfr0 hfr16
      obtain ⟨t7, r7, pc7, sub7, acc7, f7, l12, h12, fr7⟩ :=
        block_pack_mul_unpack (L := L) (g := g) pc6 f6
          ((hfr16 _ (by decide)).trans hv0) ((hfr16 _ (by decide)).trans hv1)
          ((hfr06 _ (by decide)).trans hcp)
          (codeTable_at path_entry_28a_ok (i := 22) rfl)
          (codeTable_at path_entry_28a_ok (i := 23) rfl)
          (codeTable_at path_entry_28a_ok (i := 24) rfl)
          (codeTable_at path_entry_28a_ok (i := 25) rfl)
          (codeTable_at path_entry_28a_ok (i := 26) rfl)
          (by decide) (by decide) (by decide) (by decide)
      have hfr17 := frame_trans hfr16 fr7
      have hfr07 := frame_trans hfr0 hfr17
      obtain ⟨t8, r8, pc8, sub8, acc8, f8, l13, h13, fr8⟩ :=
        block_pack_mul_unpack (L := L) (g := g) pc7 f7
          ((hfr17 _ (by decide)).trans hv2) ((hfr17 _ (by decide)).trans hv3)
          ((hfr07 _ (by decide)).trans hcp)
          (codeTable_at path_entry_28a_ok (i := 27) rfl)
          (codeTable_at path_entry_28a_ok (i := 28) rfl)
          (codeTable_at path_entry_28a_ok (i := 29) rfl)
          (codeTable_at path_entry_28b_ok (i := 0) rfl)
          (codeTable_at path_entry_28b_ok (i := 1) rfl)
          (by decide) (by decide) (by decide) (by decide)
      have hfr58 := frame_trans fr5 (frame_trans fr6 (frame_trans fr7 fr8))
      have hfr28 := frame_trans fr2 (frame_trans fr3 (frame_trans fr4 hfr58))
      have hfr38 := frame_trans fr3 (frame_trans fr4 hfr58)
      have hfr48 := frame_trans fr4 hfr58
      have hfr68 := frame_trans fr6 (frame_trans fr7 fr8)
      have hfr78 := frame_trans fr7 fr8
      have hl10 : t8.regs _ = some (ml1 d.rs0 vs (cpair d.tt) 0) :=
        (hfr68 _ (by decide)).trans l10
      have hh10 : t8.regs _ = some (mh1 d.rs0 vs (cpair d.tt) 0) :=
        (hfr68 _ (by decide)).trans h10
      have hl11 : t8.regs _ = some (ml1 d.rs0 vs (cpair d.tt) 1) :=
        (hfr78 _ (by decide)).trans l11
      have hh11 : t8.regs _ = some (mh1 d.rs0 vs (cpair d.tt) 1) :=
        (hfr78 _ (by decide)).trans h11
      have hl12 : t8.regs _ = some (ml1 d.rs0 vs (cpair d.tt) 2) :=
        ((fr8 _ (by decide)).trans l12).trans (by simp [ml1, mm1, pw, hv])
      have hh12 : t8.regs _ = some (mh1 d.rs0 vs (cpair d.tt) 2) :=
        ((fr8 _ (by decide)).trans h12).trans (by simp [mh1, mm1, pw, hv])
      have hl13 : t8.regs _ = some (ml1 d.rs0 vs (cpair d.tt) 3) :=
        l13.trans (by simp [ml1, mm1, pw, hv])
      have hh13 : t8.regs _ = some (mh1 d.rs0 vs (cpair d.tt) 3) :=
        h13.trans (by simp [mh1, mm1, pw, hv])
      have hx0 : t8.regs _ = some (xw d.raw 0) :=
        ((hfr28 _ (by decide)).trans x0).trans (by simp [xw, halfOf])
      have hx1 : t8.regs _ = some (xw d.raw 1) :=
        ((hfr28 _ (by decide)).trans x1).trans (by simp [xw, halfOf])
      have hx2 : t8.regs _ = some (xw d.raw 2) :=
        ((hfr38 _ (by decide)).trans x2).trans (by simp [xw, halfOf])
      have hx3 : t8.regs _ = some (xw d.raw 3) :=
        ((hfr38 _ (by decide)).trans x3).trans (by simp [xw, halfOf])
      have hx4 : t8.regs _ = some (xw d.raw 4) :=
        ((hfr48 _ (by decide)).trans x4).trans (by simp [xw, halfOf])
      have hx5 : t8.regs _ = some (xw d.raw 5) :=
        ((hfr48 _ (by decide)).trans x5).trans (by simp [xw, halfOf])
      have hx6 : t8.regs _ = some (xw d.raw 6) :=
        ((hfr58 _ (by decide)).trans x6).trans (by simp [xw, halfOf])
      have hx7 : t8.regs _ = some (xw d.raw 7) :=
        ((hfr58 _ (by decide)).trans x7).trans (by simp [xw, halfOf])
      -- 4x pack2 + mul2 + unpack64 + mov + mov (PCs 258..281: path_entry_28b indices 2..25)
      obtain ⟨t9, r9, pc9, sub9, acc9, f9, l20, h20, fr9⟩ :=
        block_pack2_mul_unpack (L := L) (g := g) pc8 f8 hl10 hh10 hx0 hx1
          (ml1_bytes _ _ _ 0) (mh1_bytes _ _ _ 0) (xw_bytes _ 0) (xw_bytes _ 1)
          (codeTable_at path_entry_28b_ok (i := 2) rfl)
          (codeTable_at path_entry_28b_ok (i := 3) rfl)
          (codeTable_at path_entry_28b_ok (i := 4) rfl)
          (codeTable_at path_entry_28b_ok (i := 5) rfl)
          (codeTable_at path_entry_28b_ok (i := 6) rfl)
          (codeTable_at path_entry_28b_ok (i := 7) rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨t10, r10, pc10, sub10, acc10, f10, l21, h21, fr10⟩ :=
        block_pack2_mul_unpack (L := L) (g := g) pc9 f9
          ((fr9 _ (by decide)).trans hl11) ((fr9 _ (by decide)).trans hh11)
          ((fr9 _ (by decide)).trans hx2) ((fr9 _ (by decide)).trans hx3)
          (ml1_bytes _ _ _ 1) (mh1_bytes _ _ _ 1) (xw_bytes _ 2) (xw_bytes _ 3)
          (codeTable_at path_entry_28b_ok (i := 8) rfl)
          (codeTable_at path_entry_28b_ok (i := 9) rfl)
          (codeTable_at path_entry_28b_ok (i := 10) rfl)
          (codeTable_at path_entry_28b_ok (i := 11) rfl)
          (codeTable_at path_entry_28b_ok (i := 12) rfl)
          (codeTable_at path_entry_28b_ok (i := 13) rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hfr910 := frame_trans fr9 fr10
      obtain ⟨t11, r11, pc11, sub11, acc11, f11, l22, h22, fr11⟩ :=
        block_pack2_mul_unpack (L := L) (g := g) pc10 f10
          ((hfr910 _ (by decide)).trans hl12) ((hfr910 _ (by decide)).trans hh12)
          ((hfr910 _ (by decide)).trans hx4) ((hfr910 _ (by decide)).trans hx5)
          (ml1_bytes _ _ _ 2) (mh1_bytes _ _ _ 2) (xw_bytes _ 4) (xw_bytes _ 5)
          (codeTable_at path_entry_28b_ok (i := 14) rfl)
          (codeTable_at path_entry_28b_ok (i := 15) rfl)
          (codeTable_at path_entry_28b_ok (i := 16) rfl)
          (codeTable_at path_entry_28b_ok (i := 17) rfl)
          (codeTable_at path_entry_28b_ok (i := 18) rfl)
          (codeTable_at path_entry_28b_ok (i := 19) rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hfr911 := frame_trans hfr910 fr11
      obtain ⟨t12, r12, pc12, sub12, acc12, f12, l23, h23, fr12⟩ :=
        block_pack2_mul_unpack (L := L) (g := g) pc11 f11
          ((hfr911 _ (by decide)).trans hl13) ((hfr911 _ (by decide)).trans hh13)
          ((hfr911 _ (by decide)).trans hx6) ((hfr911 _ (by decide)).trans hx7)
          (ml1_bytes _ _ _ 3) (mh1_bytes _ _ _ 3) (xw_bytes _ 6) (xw_bytes _ 7)
          (codeTable_at path_entry_28b_ok (i := 20) rfl)
          (codeTable_at path_entry_28b_ok (i := 21) rfl)
          (codeTable_at path_entry_28b_ok (i := 22) rfl)
          (codeTable_at path_entry_28b_ok (i := 23) rfl)
          (codeTable_at path_entry_28b_ok (i := 24) rfl)
          (codeTable_at path_entry_28b_ok (i := 25) rfl)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hfr1012 := frame_trans fr10 (frame_trans fr11 fr12)
      have hfr1112 := frame_trans fr11 fr12
      -- 4x cvtPair (PCs 282..285: path_entry_28b indices 26..29)
      obtain ⟨t13, r13, pc13, sub13, acc13, f13, o0, fr13⟩ :=
        block_cvtPair (L := L) (g := g) pc12 f12
          ((hfr1012 _ (by decide)).trans h20) ((hfr1012 _ (by decide)).trans l20)
          (codeTable_at path_entry_28b_ok (i := 26) rfl)
      obtain ⟨t14, r14, pc14, sub14, acc14, f14, o1, fr14⟩ :=
        block_cvtPair (L := L) (g := g) pc13 f13
          ((fr13 _ (by decide)).trans ((hfr1112 _ (by decide)).trans h21))
          ((fr13 _ (by decide)).trans ((hfr1112 _ (by decide)).trans l21))
          (codeTable_at path_entry_28b_ok (i := 27) rfl)
      obtain ⟨t15, r15, pc15, sub15, acc15, f15, o2, fr15⟩ :=
        block_cvtPair (L := L) (g := g) pc14 f14
          ((fr14 _ (by decide)).trans ((fr13 _ (by decide)).trans ((fr12 _ (by decide)).trans h22)))
          ((fr14 _ (by decide)).trans ((fr13 _ (by decide)).trans ((fr12 _ (by decide)).trans l22)))
          (codeTable_at path_entry_28b_ok (i := 28) rfl)
      obtain ⟨t16, r16, pc16, sub16, acc16, f16, o3, fr16⟩ :=
        block_cvtPair (L := L) (g := g) pc15 f15
          ((fr15 _ (by decide)).trans ((fr14 _ (by decide)).trans ((fr13 _ (by decide)).trans h23)))
          ((fr15 _ (by decide)).trans ((fr14 _ (by decide)).trans ((fr13 _ (by decide)).trans l23)))
          (codeTable_at path_entry_28b_ok (i := 29) rfl)
      have hfr1316 : ∀ r, r ∉ [reg_store_7_src0, reg_store_7_src1, reg_store_7_src2,
          reg_store_7_src3] → t16.regs r = t12.regs r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        exact (fr16 r hr.2.2.2).trans ((fr15 r hr.2.2.1).trans
          ((fr14 r hr.2.1).trans (fr13 r hr.1)))
      have hfr016 := frame_trans (frame_trans hfr07 fr8)
        (frame_trans (frame_trans hfr911 fr12) hfr1316)
      -- PC 286: add.s64 reg_store_7_addr, reg_store_6_addr, 4096
      have s17 : Tau kernel Prod L g t16
          (PTX.next (setReg t16 reg_store_7_addr (b64 (P.O + off g d.i + 4096)))) :=
        step_add64_imm (by rw [pc16]; exact codeTable_at path_entry_28b_ok (i := 30) rfl) f16
          ((hfr016 _ (by decide)).trans haddr6) (n := 4096) rfl
          (by unfold row at hrow; unfold off row; omega)
      let t17 := PTX.next (setReg t16 reg_store_7_addr (b64 (P.O + off g d.i + 4096)))
      have hfr17 : ∀ r, r ∉ [reg_store_7_addr] → t17.regs r = t16.regs r := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        simp [t17, PTX.next, setReg, Function.update_of_ne hr]
      have hfrAll := frame_trans hfr016 hfr17
      have hrunAll : RunD L g t0 t17 (tileOk d.raw d.rs0 vs (cpair d.tt) = true) := by
        have h16 := (((((((((((((((r1.trans fun _ => r2).trans fun _ => r3).trans
          fun _ => r4).trans fun _ => r5).trans fun _ => r6).trans fun _ => r7).trans
          fun _ => r8).trans fun _ => r9).trans fun _ => r10).trans fun _ => r11).trans
          fun _ => r12).trans fun _ => r13).trans fun _ => r14).trans fun _ => r15).trans
          fun _ => r16).trans_rtg (.single s17)
        exact h16.iff (by
          simp only [tileOk, tileW, tileP, tileQ, tileC, halfOf, pw, ml1, mh1, mm1, ml2, mh2, mm2,
            Bool.and_eq_true, and_assoc, Nat.reduceDiv, Nat.reduceMod, Nat.one_ne_zero,
            ↓reduceIte, hv, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, iff_self])
      by_cases hok : tileOk d.raw d.rs0 vs (cpair d.tt) = true
      · refine .inl ⟨tileB d vs, t17, by rw [hn]; simp [hok], hrunAll.1 hok,
          atD_of rfl rfl ⟨by simp [t17, PTX.next, setReg, tileB, pc16, SitePcs.pc, pcsVal,
            Shard1.pc_store_7],
            by simp [t17, PTX.next, setReg, sub16, sub15, sub14, sub13, sub12, sub11, sub10,
              sub9, sub8, sub7, sub6, sub5, sub4, sub3, sub2, sub1, t0],
            by simp [t17, PTX.next, setReg, acc16, acc15, acc14, acc13, acc12, acc11, acc10,
              acc9, acc8, acc7, acc6, acc5, acc4, acc3, acc2, acc1, t0],
            by simp [t17, PTX.next, setReg, f16], ?_⟩, ?_⟩
        · simp only [siteFacts, tileB, holds_append, Holds]
          refine ⟨⟨by simp [t17, PTX.next, setReg],
            (hfr17 _ (by decide)).trans ((fr16 _ (by decide)).trans
              ((fr15 _ (by decide)).trans ((fr14 _ (by decide)).trans o0))),
            (hfr17 _ (by decide)).trans ((fr16 _ (by decide)).trans
              ((fr15 _ (by decide)).trans o1)),
            (hfr17 _ (by decide)).trans ((fr16 _ (by decide)).trans o2),
            (hfr17 _ (by decide)).trans o3,
            (hfrAll _ (by decide)).trans hb1, trivial⟩,
            holds_frame_rowBase hbase hfrAll (by decide)⟩
        · exact ⟨⟨fun _ => by simp [tileB], fun h' => by simp [tileB, Site.vec] at h'⟩,
            by simp [tileB, Site.vload], fun _ => hrow, by simp [tileB], by simp [tileB],
            by simp [tileB], by simp [tileB], by simp [tileB], by simp [tileB], by simp [tileB],
            by simp [tileB]⟩
      · exact .inr ⟨by rw [hn]; simp [hok], hrunAll.2 hok⟩

/-! ### 6. Soundness, run invariant, rank bound, and `thread_facts` -/

private theorem step_exit {d : D} {t u : TState} {ins : Instr} {e : Event}
    (hs : d.site = .exit) (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    Cont P L g d e u := by
  rw [hs] at hc hf
  exact (site_ret_succ hc code_exit_0 hf).elim

private theorem sound (hpre : Pre P L mem0) (hg : g < L.threads) : (code P L g).Sound where
  start := start hpre
  steps := fun d => ⟨site_ok d, fun ins hat hi hc hf => by
    suffices h : Cont P L g d _ _ from h.elim (fun h1 => .inl (.inr h1)) .inr
    rcases hs : d.site with _ | _ | _ | _ | _ | _ | _ | k | _ | _ | _ | k | _ | _ | _ | _ | _ | _ |
      _ | _ | _ | _ | _ | _ | _
    · exact step_shfl0 hpre hg hs hi hat hc hf
    · exact step_ldxa hpre hs hi hat hc hf
    · exact step_stxa0 hpre hs hi hat hc hf
    · exact step_stxa1 hpre hs hi hat hc hf
    · exact step_ldxb hpre hs hi hat hc hf
    · exact step_stxb0 hpre hs hi hat hc hf
    · exact step_stxb1 hpre hs hi hat hc hf
    · exact step_bfa hpre hs hi hat hc hf
    · exact step_stws hpre hs hi hat hc hf
    · exact step_bar0 hpre hs hi hat hc hf
    · exact step_ldws hpre hs hi hat hc hf
    · exact step_bfb hpre hs hi hat hc hf
    · exact step_stts hpre hs hi hat hc hf
    · exact step_bar1 hpre hs hi hat hc hf
    · exact step_ldts hpre hs hi hat hc hf
    · exact step_ldwa hpre hs hi hat hc hf
    · exact step_ldsa0 hpre hs hi hat hc hf
    · exact step_ldsa1 hpre hs hi hat hc hf
    · exact step_stoa hpre hs hi hat hc hf
    · exact step_ldwb hpre hs hi hat hc hf
    · exact step_ldsb0 hpre hs hi hat hc hf
    · exact step_ldsb1 hpre hs hi hat hc hf
    · exact step_stob hpre hs hi hat hc hf
    · exact step_bar2 hpre hs hi hat hc hf
    · exact step_exit hs hc hf⟩

private theorem site_event (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (code P L g).AtD d t) (hi : Inv P g d)
    (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e o) :
    SiteEvent pcsVal P g d e :=
  ⟨eventTmpl Prod L g t ins.op, o, site_tmpl_aux hpre hi hat hc, hf⟩

private theorem runFacts_step (hpre : Pre P L mem0) {d d' : D} {pre : List Event} {e : Event}
    {t : TState} {ins : Instr} {o : Option TState} (hJ : RunFacts P g d pre)
    (hat : (code P L g).AtD d t) (hc : kernel.code[pcsVal.pc d.site]? = some ins)
    (hf : Fires (pcsVal.pc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hn : next P g d e = some (some d')) : RunFacts P g d' (pre ++ [e]) := by
  have hev : SiteEvent pcsVal P g d e := site_event hpre hat hJ.1 hc hf
  rcases hs : d.site with _ | _ | _ | _ | _ | _ | _ | k | _ | _ | _ | k | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _
  · exact rf_shfl0 hJ hs hev hn
  · exact rf_ldxa hJ hs hev hn
  · exact rf_stxa0 hJ hs hev hn
  · exact rf_stxa1 hJ hs hev hn
  · exact rf_ldxb hJ hs hev hn
  · exact rf_stxb0 hJ hs hev hn
  · exact rf_stxb1 hJ hs hev hn
  · exact rf_bfa hJ hs hev hn
  · exact rf_stws hJ hs hev hn
  · exact rf_bar0 hJ hs hev hn
  · exact rf_ldws hJ hs hev hn
  · exact rf_bfb hJ hs hev hn
  · exact rf_stts hJ hs hev hn
  · exact rf_bar1 hJ hs hev hn
  · exact rf_ldts hJ hs hev hn
  · exact rf_ldwa hJ hs hev hn
  · exact rf_ldsa0 hJ hs hev hn
  · exact rf_ldsa1 hJ hs hev hn
  · exact rf_stoa hJ hs hev hn
  · exact rf_ldwb hJ hs hev hn
  · exact rf_ldsb0 hJ hs hev hn
  · exact rf_ldsb1 hJ hs hev hn
  · exact rf_stob hJ hs hev hn
  · exact rf_bar2 hJ hs hev hn
  · simp [next, hs] at hn

private theorem runFacts_init : RunFacts P g ({ site := .shfl0 } : D) [] := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  · exact ⟨⟨by simp [Site.vec], fun _ => rfl⟩, by simp [Site.vload], by simp [Site.inRow],
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · constructor <;> intro h <;> simp [Site.inRow, Site.vload] at h

private theorem loadNext_ne {d : D} {e : Event} {k : List Value → Option D} :
    loadNext d e k ≠ some none := by
  unfold loadNext
  repeat' split
  all_goals simp

private theorem next_ne (g : Nat) (d : D) (e : Event) : next P g d e ≠ some none := by
  unfold next
  split
  all_goals first
    | exact loadNext_ne
    | (unfold storeNext; split <;> simp)
    | (repeat' split) <;> simp

private def rank (P : Params) (d : D) : Nat :=
  match d.site with
  | .shfl0 => 80 * (P.Bt + 1) + 1
  | .exit => 0
  | _ => 80 * (P.Bt - d.i) + (80 - d.ord)

private theorem loadNext_cases {d d' : D} {e : Event} {k : List Value → Option D}
    (h : loadNext d e k = some (some d')) :
    (d'.site = d.site ∧ d'.sub = d.sub + 1 ∧ d.sub + 1 < 4 ∧ d'.i = d.i) ∨
    ∃ vs, k vs = some d' := by
  unfold loadNext at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  split_ifs at h with hlt
  · cases h; exact .inl ⟨rfl, rfl, hlt, rfl⟩
  · obtain ⟨d'', hk', h'⟩ := Option.map_eq_some_iff.mp h
    cases h'
    exact .inr ⟨_, hk'⟩

private theorem storeNext_cases {d d0 d' : D} (h : storeNext d d0 = some (some d')) :
    (d'.site = d.site ∧ d'.sub = d.sub + 1 ∧ d.sub + 1 < 4 ∧ d'.i = d.i) ∨ d' = d0 := by
  unfold storeNext at h
  split_ifs at h with hlt
  · cases h; exact .inl ⟨rfl, rfl, hlt, rfl⟩
  · cases h; exact .inr rfl

local macro "rk_omega" : tactic => `(tactic| first
  | (simp_all [rank, D.ord, row]; done)
  | (simp_all [rank, D.ord, row]; omega))

local macro "rk_close" : tactic => `(tactic| first
  | (rcases loadNext_cases (by assumption) with ⟨h1, h2, h3, h4⟩ | ⟨vs, hk⟩
     · simp only [rank, D.ord, h1, h2, h4, *]; omega
     · (try split at hk) <;> first | (cases hk; done) |
          (cases hk; simp [rank, D.ord, tileA, tileB, *] <;> omega))
  | (rcases storeNext_cases (by assumption) with ⟨h1, h2, h3, h4⟩ | rfl
     · simp only [rank, D.ord, h1, h2, h4, *]; omega
     · simp [rank, D.ord, *]; omega))

private theorem rank_step {g : Nat} {d d' : D} {e : Event} (h : next P g d e = some (some d')) :
    rank P d' + (if e.counts then 1 else 0) ≤ rank P d := by
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  suffices rank P d' + 1 ≤ rank P d by omega
  rcases hs : d.site with _ | _ | _ | _ | _ | _ | _ | k | _ | _ | _ | k | _ | _ | _ | _ | _ | _ |
    _ | _ | _ | _ | _ | _ | _ <;> simp only [next, hs] at h
  all_goals first
    | rk_close
    | ((repeat' split at h) <;> (try simp only [reduceCtorEq] at h) <;>
        (try (simp only [Option.some.injEq] at h; subst h)) <;> (try unfold bfaNext) <;>
        (try unfold bfbNext) <;> (try split_ifs) <;> rk_omega)

private theorem stateAt_eq (P : Params) (L : Launch) (X : Execution) (g : Nat) :
    ∀ k, Frame.stateAt (code P L) X g k = stateAt P X g k
  | 0 => rfl
  | k + 1 => by
    by_cases hlt : k < (X.tr g).length
    · have he : X.get (g, k) = some ((X.tr g)[k]'hlt) := List.getElem?_eq_getElem hlt
      rw [Frame.stateAt_succ he, stateAt_succ he, stateAt_eq P L X g k]
      cases stateAt P X g k with
      | none => rfl
      | some σ => cases σ <;> rfl
    · have he : (X.tr g)[k]? = none := List.getElem?_eq_none (by omega)
      simp only [Frame.stateAt, stateAt, List.take_add_one, he, Option.toList_none,
        List.append_nil]
      exact stateAt_eq P L X g k

private theorem run_facts {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat} {d : D}
    (hσ : stateAt P X g k = some (some d)) : RunFacts P g d ((X.tr g).take k) := by
  have htr := (sound hpre hg).machine.produces (hX.thr g hg)
  rw [← stateAt_eq P L X g k] at hσ
  refine Domain.SiteMachine.run_inv (sound hpre hg) htr (RunFacts P g) runFacts_init
    ?_ (.inl rfl) k d hσ
  intro d d' pre e t ins o hJ hat _ hc hf hn
  exact runFacts_step hpre hJ hat hc hf hn

/-- **Per-thread refinement facts of a consistent execution.** -/
theorem thread_facts {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ThreadFacts pcs P L X := by
  have hC : ∀ g < L.threads, (code P L g).Sound := fun g hg => sound hpre hg
  have ht : Frame.Tracked (code P L) X := Frame.tracked_of_next fun g d e => next_ne g d e
  have hst : ∀ {g k : Nat} {e : Event}, X.get (g, k) = some e →
      (∀ pc f, e ≠ ⟨pc, .ub f⟩) → ∃ d, stateAt P X g k = some (some d) := by
    intro g k e he hne
    obtain ⟨d, hσ⟩ := Frame.event_state hC hX ht he hne
    exact ⟨d, by rwa [← stateAt_eq P L X g k]⟩
  refine ⟨fun g k hg => by rw [← stateAt_eq P L X g k]; exact ht g k hg, hst,
    fun hg hσ => (run_facts hpre hX hg hσ).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    noTma, noBarArrive, bar0_aligned, bar1_aligned, bar2_aligned⟩
  · intro g k e d hg he hσ
    rw [← stateAt_eq P L X g k] at hσ
    obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Frame.fired_site hC hX he hσ (.inl rfl)
    exact site_event hpre hat hinv hc hf
  · intro g k d hg hk hσ
    have h := (run_facts hpre hX hg hσ).2.1
    rwa [List.length_take, Nat.min_eq_left hk] at h
  · intro g k d hg hσ
    obtain ⟨-, -, h0, h1, hs, -, -⟩ := run_facts hpre hX hg hσ
    exact ⟨h0, h1, hs⟩
  · intro g k d hg hσ
    exact (run_facts hpre hX hg hσ).2.2.2.2.2.1
  · intro g k hg hk hσ
    rw [← stateAt_eq P L X g k] at hσ
    obtain ⟨j, d, hj, hσj, hσj'⟩ := Frame.first_stop ht hg hσ
    obtain ⟨e, he⟩ : ∃ e, X.get (g, j) = some e :=
      ⟨_, List.getElem?_eq_getElem (show j < (X.tr g).length by omega)⟩
    refine ⟨j, d, e, hj, by rwa [← stateAt_eq P L X g j], he, ?_⟩
    rw [Frame.stateAt_succ he, hσj] at hσj'
    exact hσj'
  · intro g k pc f hg he
    rw [← stateAt_eq P L X g k]
    exact ub_after_stop hC hX ht (tmplOk hpre) he
  · intro g t d hg hr hσ
    rw [← stateAt_eq P L X g (X.tr g).length] at hσ
    obtain ⟨t1, ins, hl, hat, hinv, hc, hout⟩ := Frame.end_at hC hg hr hσ (.inl rfl)
    exact ⟨t1, eventTmpl Prod L g t1 ins.op, hl, hat.1, hout, site_tmpl_aux hpre hinv hat hc⟩
  · intro g hg
    have hcnt := Frame.count_le hC hX hg ht (rank P) (fun _ => false) 0
      fun _ d d' e _ _ _ hn => by simpa using rank_step hn
    simpa [rank, code] using hcnt

end
end PTX.Kernels.RmsNorm.Proof
