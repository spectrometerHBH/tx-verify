-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Consumer
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Entry
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Load
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Support.Cluster
public import Lemmas.Flow.StoreBytes
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.SiteStep
import Lemmas.V5.SiteStep.Tc
import Tactics.ExecRun

public section

/-! # Pure-PCC v5.3 consumer epilogue (8× slices), exit, and master `step_cons`
(`Ref/ConsumerV5Epilogue.lean`)

Discharges all 8 epilogue slices (`drain`, `barA`, 4× `store`, `barB`, `fence`, `tma`, `commit`)
parametrically over `k : Fin 8` using `UnrollSpec` + `unroll_runPath_sound` (zero `fin_cases`
bloat), proves the exit sequence (`finalDrain` .. `exit`), and exports the master `step_cons`
theorem for all `Consumer.Site` constructors. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Consumer
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Cert

noncomputable section

/-! ## Parametric epilogue code & `UnrollSpec` tables over `k : Fin 8` -/

private def shardAt (pc : Nat) : Option Instr :=
  Cert.Shard4.shardCode[pc - Cert.Shard4.basePc]?

private theorem regAt_shard? {pc : Nat} {f : Instr → Nat}
    (hle : Cert.Shard4.basePc ≤ pc)
    (hlt : pc - Cert.Shard4.basePc < Cert.Shard4.shardCode.length) :
    regAt pc f = ((shardAt pc).map f).getD 0 := by
  have hcode := PTX.V5.Cert.codeSlice_getElem? Cert.Shard4.shardCode_ok hlt
  rw [show Cert.Shard4.basePc + (pc - Cert.Shard4.basePc) = pc by omega] at hcode
  unfold shardAt
  rw [List.getElem?_eq_getElem hlt]
  simp [regAt, hcode]

private def storeAddrShard (b : Fin 2) (i : Fin 4) : Nat :=
  ((shardAt (Ref.refPcs.consPc (.store ⟨b.val, by omega⟩ i 0))).map memAddrReg).getD 0

private def storeSrcsShard (k : Fin 8) (i : Fin 4) : List Nat :=
  (List.finRange 4).map fun el =>
    ((shardAt (Ref.refPcs.consPc (.store k i 0))).map (memSrcReg el.val)).getD 0

private def tmaMapShard (k : Fin 8) : Nat :=
  ((shardAt (Ref.refPcs.consPc (.tma k))).map tmaMapReg).getD 0

private def tmaC1Shard (k : Fin 8) : Nat :=
  ((shardAt (Ref.refPcs.consPc (.tma k))).map (tmaCoordReg 0)).getD 0

private def tmaC2Shard (k : Fin 8) : Nat :=
  ((shardAt (Ref.refPcs.consPc (.tma k))).map (tmaCoordReg 1)).getD 0

private def tmaSrcShard (k : Fin 8) : Nat :=
  ((shardAt (Ref.refPcs.consPc (.tma k))).map tmaSrcReg).getD 0

private def tmaPolicyShard (k : Fin 8) : Nat :=
  ((shardAt (Ref.refPcs.consPc (.tma k))).map tmaPolicyReg).getD 0

private def epiLeadPredShard (k : Fin 8) : Nat :=
  ((shardAt (Ref.refPcs.consPc (.barB k) + 1)).map guardReg).getD 0

private def postTmaPredShard (k : Fin 8) : Nat :=
  ((shardAt (Ref.refPcs.consPc (.tma k) + 1)).map (dstReg 0)).getD 0

private def epiTmp (k : Fin 8) (idx : Nat) : Nat :=
  ((shardAt (Ref.refPcs.consPc (.fence k) + 1 + idx)).map (dstReg 0)).getD 0

private theorem rStoreAddr_shard (b : Fin 2) (i : Fin 4) : rStoreAddr b i = storeAddrShard b i := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.store ⟨b.val, by omega⟩ i 0) := by
    revert b i; decide +kernel
  have hlt : Ref.refPcs.consPc (.store ⟨b.val, by omega⟩ i 0) - Cert.Shard4.basePc <
      Cert.Shard4.shardCode.length := by revert b i; decide +kernel
  rw [rStoreAddr, storeAddrShard]; exact regAt_shard? hle hlt

private theorem rStoreSrc_shard (k : Fin 8) (i el : Fin 4) :
    rStoreSrc k i el = (storeSrcsShard k i).getD el.val 0 := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.store k i 0) := by
    revert k i; decide +kernel
  have hlt : Ref.refPcs.consPc (.store k i 0) - Cert.Shard4.basePc <
      Cert.Shard4.shardCode.length := by revert k i; decide +kernel
  rw [rStoreSrc, regAt_shard? hle hlt, storeSrcsShard]
  simp [List.getD_eq_getElem?_getD, el.isLt]

private theorem rTmaMap_shard (k : Fin 8) : rTmaMap k = tmaMapShard k := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.tma k) := by revert k; decide +kernel
  have hlt : Ref.refPcs.consPc (.tma k) - Cert.Shard4.basePc < Cert.Shard4.shardCode.length := by
    revert k; decide +kernel
  rw [rTmaMap, tmaMapShard]; exact regAt_shard? hle hlt

private theorem rTmaC1_shard (k : Fin 8) : rTmaC1 k = tmaC1Shard k := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.tma k) := by revert k; decide +kernel
  have hlt : Ref.refPcs.consPc (.tma k) - Cert.Shard4.basePc < Cert.Shard4.shardCode.length := by
    revert k; decide +kernel
  rw [rTmaC1, tmaC1Shard]; exact regAt_shard? hle hlt

private theorem rTmaC2_shard (k : Fin 8) : rTmaC2 k = tmaC2Shard k := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.tma k) := by revert k; decide +kernel
  have hlt : Ref.refPcs.consPc (.tma k) - Cert.Shard4.basePc < Cert.Shard4.shardCode.length := by
    revert k; decide +kernel
  rw [rTmaC2, tmaC2Shard]; exact regAt_shard? hle hlt

private theorem rTmaPolicy_shard (k : Fin 8) : rTmaPolicy k = tmaPolicyShard k := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.tma k) := by revert k; decide +kernel
  have hlt : Ref.refPcs.consPc (.tma k) - Cert.Shard4.basePc < Cert.Shard4.shardCode.length := by
    revert k; decide +kernel
  rw [rTmaPolicy, tmaPolicyShard]; exact regAt_shard? hle hlt

private theorem rEpiLeadPred_shard (k : Fin 8) : rEpiLeadPred k = epiLeadPredShard k := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.barB k) + 1 := by revert k; decide +kernel
  have hlt : Ref.refPcs.consPc (.barB k) + 1 - Cert.Shard4.basePc <
      Cert.Shard4.shardCode.length := by revert k; decide +kernel
  rw [rEpiLeadPred, epiLeadPredShard]; exact regAt_shard? hle hlt

private theorem rStageBase_tma (k : Fin 8) :
    rStageBase ⟨k.val % 2, by omega⟩ = tmaSrcShard k := by
  have hle : Cert.Shard4.basePc ≤ Ref.refPcs.consPc (.tma ⟨k.val % 2, by omega⟩) := by
    revert k; decide +kernel
  have hlt : Ref.refPcs.consPc (.tma ⟨k.val % 2, by omega⟩) - Cert.Shard4.basePc <
      Cert.Shard4.shardCode.length := by revert k; decide +kernel
  rw [rStageBase, regAt_shard? hle hlt]
  revert k; decide +kernel

private theorem rOutBarId_eq : rOutBarId = Cert.Regs.reg_bar_4_val := by
  simp [rOutBarId, regAt, Ref.refPcs, Cert.Shard4.code_bar_4,
    Cert.Shard4.instr_bar_4, barIdReg, opndReg, Cert.Regs.reg_bar_4_val]

private theorem rLoopPred_eq : rLoopPred = 19 := by
  have h := codeTable_at Cert.Paths4.path_entry_246_ok (i := 4) rfl
  simp [rLoopPred, regAt, Ref.refPcs, h, guardReg]

private theorem rWarpNz_eq : rWarpNz = 42 := by
  have h := codeTable_at Cert.Paths4.path_entry_248_ok (i := 0) rfl
  simp [rWarpNz, regAt, Ref.refPcs, h, guardReg]

private theorem rBaseAddr_eq : rBaseAddr = Cert.Regs.reg_load_4_addr := by
  simp [rBaseAddr, regAt, Ref.refPcs, Cert.Shard4.code_load_4,
    Cert.Shard4.instr_load_4, memAddrReg, Cert.Regs.reg_load_4_addr]

private theorem rBaseVal_eq : rBaseVal = Cert.Regs.reg_load_4_dst := by
  simp [rBaseVal, regAt, Ref.refPcs, Cert.Shard4.code_load_4,
    Cert.Shard4.instr_load_4, memDstReg, Cert.Regs.reg_load_4_dst]

private theorem rDeallocCols_eq : rDeallocCols = Cert.Regs.reg_tc_39_src1 := by
  simp [rDeallocCols, regAt, Ref.refPcs, Cert.Shard4.code_tc_39,
    Cert.Shard4.instr_tc_39, tcDeallocColsReg, opndReg, Cert.Regs.reg_tc_39_src1]

/-- Disjointness of register `r` from all packed f16x2 registers (`PackedPrefix`). -/
private def notPackReg (r : Nat) : Bool :=
  (List.finRange 8).all fun k =>
    (List.finRange 4).all fun i =>
      (List.finRange 4).all fun el =>
        r != (storeSrcsShard k i).getD el.val 0

/-- Disjointness of register `r` from `BaseRegs`, `SetupRegs`, `LoopRegs`, and `PackedPrefix`. -/
private def notEpiLive (r : Nat) : Bool :=
  r != 47 && r != 48 && r != 894 && notSetupReg r &&
  r != 887 && r != 888 && r != 889 && r != 890 && r != 892 && r != 891 && r != 143 &&
  notPackReg r

/-- Check PC adjacency and register disjointness for epilogue slice `k : Fin 8`. -/
private def checkEpiSlice (k : Fin 8) : Bool :=
  let b := Cert.Shard4.basePc
  let pcDr := Ref.refPcs.consPc (.drain k)
  let pcBA := Ref.refPcs.consPc (.barA k)
  let pcBB := Ref.refPcs.consPc (.barB k)
  let pcFn := Ref.refPcs.consPc (.fence k)
  let pcTm := Ref.refPcs.consPc (.tma k)
  let pcCm := Ref.refPcs.consPc (.commit k)
  decide (b ≤ pcDr ∧ pcBA = pcDr + 1 ∧ pcBB = pcBA + 5 ∧ pcFn = pcBB + 2 ∧
    pcCm = pcTm + 2) &&
  ((List.finRange 4).all fun i =>
    decide (Ref.refPcs.consPc (.store k i 0) = pcBA + 1 + i.val)) &&
  (notEpiLive (postTmaPredShard k)) &&
  (if h : k.val + 1 < 8 then
    decide (Ref.refPcs.consPc (.drain ⟨k.val + 1, h⟩) = pcCm + 1 ∧
      postTmaPredShard k = epiLeadPredShard ⟨k.val + 1, h⟩)
   else decide (postTmaPredShard k = 19))

private theorem all_epiSlices_ok : ∀ k : Fin 8, checkEpiSlice k = true := by
  decide +kernel

private def epiSitesSpec : UnrollSpec (Fin 8) where
  rows := List.finRange 8
  tmpl k :=
    let barOp : Op := .barSyncN (.reg Cert.Regs.reg_bar_4_val) (.imm 128) true
    [(Ref.refPcs.consPc (.drain k), ⟨none, .bulkWait .read 1⟩),
     (Ref.refPcs.consPc (.barA k), ⟨none, barOp⟩),
     (Ref.refPcs.consPc (.barB k), ⟨none, barOp⟩),
     (Ref.refPcs.consPc (.fence k),
       ⟨none, .fence (.proxy (.async (some (.shared .cta))) none none)⟩),
     (Ref.refPcs.consPc (.tma k),
       ⟨none, .cpTensorStore (.reg (tmaMapShard k))
         [.reg (tmaC1Shard k), .reg (tmaC2Shard k)] (tmaSrcShard k) 0
         (some (.reg (tmaPolicyShard k))) .tile none⟩),
     (Ref.refPcs.consPc (.commit k), ⟨none, .bulkCommit⟩)]

private theorem epiSitesSpec_ok : checkUnrollCode kernel epiSitesSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard4.shardCode_ok
    (pcs := epiSitesSpec.allEntries.map Prod.fst) (by kernel_rfl)

private def epiStoreSpec : UnrollSpec (Fin 8 × Fin 4) where
  rows := (List.finRange 8).flatMap fun k => (List.finRange 4).map fun i => (k, i)
  tmpl p :=
    let k := p.1; let i := p.2
    [(Ref.refPcs.consPc (.store k i 0),
      ⟨none, .mem
        { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int .u 32,
          vec := 4, addr := ⟨.reg (storeAddrShard ⟨k.val % 2, by omega⟩ i) 32, 0⟩,
          srcs := (storeSrcsShard k i).map .reg }⟩)]

private theorem epiStoreSpec_ok : checkUnrollCode kernel epiStoreSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard4.shardCode_ok
    (pcs := epiStoreSpec.allEntries.map Prod.fst) (by kernel_rfl)

private theorem code_drain_k (k : Fin 8) :
    kernel.code[Ref.refPcs.consPc (.drain k)]? = some ⟨none, .bulkWait .read 1⟩ :=
  codeTable_at (checkUnrollCode_row epiSitesSpec_ok (List.mem_finRange k)) (i := 0) rfl

private theorem code_barA_k (k : Fin 8) :
    kernel.code[Ref.refPcs.consPc (.barA k)]? =
      some ⟨none, .barSyncN (.reg Cert.Regs.reg_bar_4_val) (.imm 128) true⟩ :=
  codeTable_at (checkUnrollCode_row epiSitesSpec_ok (List.mem_finRange k)) (i := 1) rfl

private theorem code_barB_k (k : Fin 8) :
    kernel.code[Ref.refPcs.consPc (.barB k)]? =
      some ⟨none, .barSyncN (.reg Cert.Regs.reg_bar_4_val) (.imm 128) true⟩ :=
  codeTable_at (checkUnrollCode_row epiSitesSpec_ok (List.mem_finRange k)) (i := 2) rfl

private theorem code_fence_k (k : Fin 8) :
    kernel.code[Ref.refPcs.consPc (.fence k)]? =
      some ⟨none, .fence (.proxy (.async (some (.shared .cta))) none none)⟩ :=
  codeTable_at (checkUnrollCode_row epiSitesSpec_ok (List.mem_finRange k)) (i := 3) rfl

private theorem code_tma_k (k : Fin 8) :
    kernel.code[Ref.refPcs.consPc (.tma k)]? =
      some ⟨none, .cpTensorStore (.reg (tmaMapShard k))
        [.reg (tmaC1Shard k), .reg (tmaC2Shard k)] (tmaSrcShard k) 0
        (some (.reg (tmaPolicyShard k))) .tile none⟩ :=
  codeTable_at (checkUnrollCode_row epiSitesSpec_ok (List.mem_finRange k)) (i := 4) rfl

private theorem code_commit_k (k : Fin 8) :
    kernel.code[Ref.refPcs.consPc (.commit k)]? = some ⟨none, .bulkCommit⟩ :=
  codeTable_at (checkUnrollCode_row epiSitesSpec_ok (List.mem_finRange k)) (i := 5) rfl

private theorem code_store_ki (k : Fin 8) (i : Fin 4) :
    kernel.code[Ref.refPcs.consPc (.store k i 0)]? =
      some ⟨none, .mem
        { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int .u 32,
          vec := 4, addr := ⟨.reg (storeAddrShard ⟨k.val % 2, by omega⟩ i) 32, 0⟩,
          srcs := (storeSrcsShard k i).map .reg }⟩ :=
  codeTable_at (checkUnrollCode_row epiStoreSpec_ok
    (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)) (i := 0) rfl

/-! ## `UnrollSpec` certificates for `barB` branch, `fence → tma`, and `post-tma` -/

/-- `UnrollSpec` #1: the 1-instruction `@%p_{11+k} bra (pc_tma k + 1)` after `barB k`. -/
private def barBBranchSpec : UnrollSpec (Fin 8) where
  rows := List.finRange 8
  tmpl k := [(Ref.refPcs.consPc (.barB k) + 1,
    ⟨some (epiLeadPredShard k, false), .bra (Ref.refPcs.consPc (.tma k) + 1) false⟩)]

private theorem barBBranchSpec_ok : checkUnrollCode kernel barBBranchSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard4.shardCode_ok
    (pcs := barBBranchSpec.allEntries.map Prod.fst) (by kernel_rfl)

/-- `UnrollSpec` #2: the 1-instruction `setp.ne.b32` at `pc_tma k + 1` before `commit k`. -/
private def postTmaSpec : UnrollSpec (Fin 8) where
  rows := List.finRange 8
  tmpl k :=
    if k.val + 1 < 8 then
      [(Ref.refPcs.consPc (.tma k) + 1,
        ⟨none, .int ⟨.setp .ne none, .int .b 32, false,
          [some (postTmaPredShard k)], [.reg 53, .imm 0]⟩⟩)]
    else
      [(Ref.refPcs.consPc (.tma k) + 1,
        ⟨none, .int ⟨.setp .ne none, .int .b 32, false,
          [some (postTmaPredShard k)], [.reg 143, .imm (-1)]⟩⟩)]

private theorem postTmaSpec_ok : checkUnrollCode kernel postTmaSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard4.shardCode_ok
    (pcs := postTmaSpec.allEntries.map Prod.fst) (by kernel_rfl)

/-- `UnrollSpec` #3: the 8-instruction (`k = 0`) or 9-instruction (`k = 1..7`) coordinate +
`cvta.param` + cache-policy setup between `fence k` and `tma k`. -/
private def fenceToTmaSpec : UnrollSpec (Fin 8) where
  rows := List.finRange 8
  tmpl k :=
    let pc0 := Ref.refPcs.consPc (.fence k) + 1
    if k.val = 0 then
      [(pc0 + 0, ⟨none, .int ⟨.shl, .int .b 32, false,
          [some (tmaC1Shard k)], [.reg 888, .imm 8]⟩⟩),
       (pc0 + 1, ⟨none, .int ⟨.shl, .int .b 32, false,
          [some (epiTmp k 1)], [.reg 887, .imm 9]⟩⟩),
       (pc0 + 2, ⟨none, .move ⟨.scalar, .int .u 32,
          [some (epiTmp k 2)], [.sreg ⟨.clusterCtaid, some .x⟩]⟩⟩),
       (pc0 + 3, ⟨none, .int ⟨.shl, .int .b 32, false,
          [some (epiTmp k 3)], [.reg (epiTmp k 2), .imm 8]⟩⟩),
       (pc0 + 4, ⟨none, .int ⟨.or, .int .b 32, false,
          [some (epiTmp k 4)], [.reg (epiTmp k 1), .reg 54]⟩⟩),
       (pc0 + 5, ⟨none, .int ⟨.add, .int .s 32, false,
          [some (tmaC2Shard k)], [.reg (epiTmp k 4), .reg (epiTmp k 3)]⟩⟩),
       (pc0 + 6, ⟨none, .addr (.cvta false .param 64 (tmaMapShard k) (.reg 894))⟩),
       (pc0 + 7, ⟨none, .move ⟨.scalar, .int .b 64,
          [some (tmaPolicyShard k)], [.imm 1364590687093260288]⟩⟩)]
    else
      [(pc0 + 0, ⟨none, .int ⟨.shl, .int .b 32, false,
          [some (epiTmp k 0)], [.reg 888, .imm 8]⟩⟩),
       (pc0 + 1, ⟨none, .int ⟨.or, .int .b 32, false,
          [some (tmaC1Shard k)], [.reg (epiTmp k 0), .imm (32 * k.val : Int)]⟩⟩),
       (pc0 + 2, ⟨none, .int ⟨.shl, .int .b 32, false,
          [some (epiTmp k 2)], [.reg 887, .imm 9]⟩⟩),
       (pc0 + 3, ⟨none, .move ⟨.scalar, .int .u 32,
          [some (epiTmp k 3)], [.sreg ⟨.clusterCtaid, some .x⟩]⟩⟩),
       (pc0 + 4, ⟨none, .int ⟨.shl, .int .b 32, false,
          [some (epiTmp k 4)], [.reg (epiTmp k 3), .imm 8]⟩⟩),
       (pc0 + 5, ⟨none, .int ⟨.or, .int .b 32, false,
          [some (epiTmp k 5)], [.reg (epiTmp k 2), .reg 54]⟩⟩),
       (pc0 + 6, ⟨none, .int ⟨.add, .int .s 32, false,
          [some (tmaC2Shard k)], [.reg (epiTmp k 5), .reg (epiTmp k 4)]⟩⟩),
       (pc0 + 7, ⟨none, .addr (.cvta false .param 64 (tmaMapShard k) (.reg 894))⟩),
       (pc0 + 8, ⟨none, .move ⟨.scalar, .int .b 64,
          [some (tmaPolicyShard k)], [.imm 1364590687093260288]⟩⟩)]

private theorem fenceToTmaSpec_ok : checkUnrollCode kernel fenceToTmaSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard4.shardCode_ok
    (pcs := fenceToTmaSpec.allEntries.map Prod.fst) (by kernel_rfl)

/-! ## Event-spec lemmas for Epilogue & Exit sites -/

theorem tmpl_drain {L : Launch} {g : Nat} {t : TState} {ins : Instr} (k : Fin 8)
    (hc : kernel.code[Ref.refPcs.consPc (.drain k)]? = some ins) :
    eventTmpl Prod L g t ins.op = .bulkWait .read 1 (PTX.next t) :=
  tmpl_bulk_wait hc (code_drain_k k)

theorem tmpl_barA {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (k : Fin 8) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .barA k) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op = .bar (tidOf L g / 32 / 4 + 10) (PTX.next t) (some 128) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans (code_barA_k k))
  have hid : t.regs Cert.Regs.reg_bar_4_val = some (b32 (tidOf L g / 32 / 4 + 10)) := by
    rw [← rOutBarId_eq]; exact hat.2.2.2.2.2.1.2.2.1
  have hlt : ¬ (16 ≤ tidOf L g / 32 / 4 + 10) := by omega
  have hblk : L.block = 384 := hpre.block
  have hmod : (tidOf L g / 32 / 4 + 10) % 18446744073709551616 = tidOf L g / 32 / 4 + 10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [eventTmpl, barTmpl, readBits, readReg, hid, b32,
    trunc32_ofNat_lt (n := tidOf L g / 32 / 4 + 10) (by omega),
    BitVec.toNat_ofNat, hmod, show (truncBits 32 128#64).toNat = 128 by decide, hlt, hblk,
    bind, Except.bind, pure, Except.pure]

theorem tmpl_barB {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (k : Fin 8) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .barB k) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op = .bar (tidOf L g / 32 / 4 + 10) (PTX.next t) (some 128) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans (code_barB_k k))
  have hid : t.regs Cert.Regs.reg_bar_4_val = some (b32 (tidOf L g / 32 / 4 + 10)) := by
    rw [← rOutBarId_eq]; exact hat.2.2.2.2.2.1.2.2.1
  have hlt : ¬ (16 ≤ tidOf L g / 32 / 4 + 10) := by omega
  have hblk : L.block = 384 := hpre.block
  have hmod : (tidOf L g / 32 / 4 + 10) % 18446744073709551616 = tidOf L g / 32 / 4 + 10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [eventTmpl, barTmpl, readBits, readReg, hid, b32,
    trunc32_ofNat_lt (n := tidOf L g / 32 / 4 + 10) (by omega),
    BitVec.toNat_ofNat, hmod, show (truncBits 32 128#64).toNat = 128 by decide, hlt, hblk,
    bind, Except.bind, pure, Except.pure]

/-- Exact event template of `store k i el`: writes `(storeWord d.acc k i el).toBytes` (4 bytes) to
`L.sharedBase + stagingOff (tidOf L g) (k.val % 2) i.val el.val` (no-UB under `Pre` and
`tid < 256`). -/
theorem tmpl_store {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (k : Fin 8) (i el : Fin 4) (hpre : Pre P L mem0) (htid : tidOf L g < 256)
    (hs : d.site = .store k i el) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op =
      .write
        { loc := ⟨.shared, g / L.block,
            L.sharedBase + stagingOff (tidOf L g) (k.val % 2) i.val el.val⟩,
          size := 4, elem := el.val }
        (storeWord d.acc k.val i.val el.val).toBytes
        (if el.val + 1 < 4 then { t with sub := el.val + 1 }
         else { t with pc := t.pc + 1, sub := 0 }) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans (code_store_ki k i))
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have hst := stage_lt (tidOf L g) htid i.val i.isLt
  have hsub : t.sub = el.val := hat.2.1
  have haddr : t.regs (storeAddrShard ⟨k.val % 2, by omega⟩ i) =
      some (b32 (L.sharedBase + 197632 + 8192 * (k.val % 2) + 2 * stage (tidOf L g) i.val)) := by
    rw [← rStoreAddr_shard ⟨k.val % 2, by omega⟩ i]
    exact hat.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 ⟨k.val % 2, by omega⟩ i
  have hpack := hat.2.2.2.2.2.2.2.2
    ⟨2 * k.val + i.val / 2, by omega⟩ (by omega) ⟨4 * (i.val % 2) + el.val, by omega⟩
  have hidx1 : (2 * k.val + i.val / 2) / 2 = k.val := by omega
  have hidx2 : 2 * ((2 * k.val + i.val / 2) % 2) + (4 * (i.val % 2) + el.val) / 4 = i.val := by
    omega
  have hidx3 : (4 * (i.val % 2) + el.val) % 4 = el.val := by omega
  have hacc1 : 16 * (2 * k.val + i.val / 2) + 2 * (4 * (i.val % 2) + el.val) =
      32 * k.val + 8 * i.val + 2 * el.val := by omega
  have hsrc_val : t.regs ((storeSrcsShard k i).getD el.val 0) =
      some (storeWord acc k.val i.val el.val) := by
    rw [← rStoreSrc_shard k i el]
    unfold rPackReg at hpack
    simp only [hidx1, hidx2, hidx3, hacc1] at hpack
    exact hpack
  have hlen4 : (storeSrcsShard k i).length = 4 := by simp [storeSrcsShard]
  have haddr_lt : L.sharedBase + 197632 + 8192 * (k.val % 2) + 2 * stage (tidOf L g) i.val <
      2 ^ 32 := by omega
  have hmod64 : (L.sharedBase + 197632 + 8192 * (k.val % 2) + 2 * stage (tidOf L g) i.val) %
      18446744073709551616 =
      L.sharedBase + 197632 + 8192 * (k.val % 2) + 2 * stage (tidOf L g) i.val :=
    Nat.mod_eq_of_lt (by omega)
  have heff : effAddr L g t .shared (storeAddrShard ⟨k.val % 2, by omega⟩ i) 0 =
      .ok ⟨.shared, g / L.block,
        L.sharedBase + 197632 + 8192 * (k.val % 2) + 2 * stage (tidOf L g) i.val⟩ := by
    simp [effAddr, sharedEffAddr, readBits, readReg, haddr, b32,
      trunc32_ofNat_lt haddr_lt, BitVec.toNat_ofNat, hmod64, bind, Except.bind, pure, Except.pure]
  have hal16 : (L.sharedBase + 197632 + 8192 * (k.val % 2) + 2 * stage (tidOf L g) i.val) %
      (4 * 4) = 0 := by
    unfold stage; omega
  have helem : elemAcc ⟨.shared, g / L.block,
      L.sharedBase + 197632 + 8192 * (k.val % 2) + 2 * stage (tidOf L g) i.val⟩ 4 4 el.val =
      .ok { loc := ⟨.shared, g / L.block,
              L.sharedBase + stagingOff (tidOf L g) (k.val % 2) i.val el.val⟩,
            size := 4, elem := el.val } := by
    have h1 := elemAcc_ok (loc := ⟨.shared, g / L.block,
      L.sharedBase + 197632 + 8192 * (k.val % 2) + 2 * stage (tidOf L g) i.val⟩)
      (n := 4) (count := 4) (j := el.val) (by decide) hal16
    rw [h1]; unfold Loc.at stagingOff; dsimp only; congr 3; omega
  have hsrc_at : ((storeSrcsShard k i).map Opnd.reg)[el.val]? =
      some (.reg ((storeSrcsShard k i).getD el.val 0)) := by
    rw [List.getElem?_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega)]; rfl
  have hsv : storeValue 32 (storeWord acc k.val i.val el.val) =
      .ok (storeWord acc k.val i.val el.val) :=
    storeValue_of_bytes (Flow.cvtPairV_bytes _ _)
  let ma : MemAccess :=
    { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int .u 32,
      vec := 4, addr := ⟨.reg (storeAddrShard ⟨k.val % 2, by omega⟩ i) 32, 0⟩,
      srcs := (storeSrcsShard k i).map .reg }
  have hrule : ma.rule = some .threadAccess := by
    simp [ma, MemAccess.rule, MemAccess.weakOk, memTypeOk, MemExt.ok,
      MemAccess.baseOk, DType.width, hlen4]
  change eventTmpl Prod L g t (.mem ma) = _
  simp only [eventTmpl, memTmpl, hrule, ma, MemAccess.locSpace?, DType.width,
    storeTmpl, List.length_map, hlen4, hsub, or_true, and_self, ↓reduceIte]
  rw [heff]
  simp only [bind, Except.bind, hsrc_at, readValue, readReg, hsrc_val, hsv, pure, Except.pure]
  rw [show elemAcc ⟨.shared, g / L.block,
      L.sharedBase + 197632 + 8192 * (k.val % 2) + 2 * stage (tidOf L g) i.val⟩
      (32 / 8) 4 el.val =
      .ok { loc := ⟨.shared, g / L.block,
              L.sharedBase + stagingOff (tidOf L g) (k.val % 2) i.val el.val⟩,
            size := 4, elem := el.val } from helem]
  simp only [afterStore, List.length_map, hlen4, hsub]

theorem tmpl_fence {L : Launch} {g : Nat} {t : TState} {ins : Instr} (k : Fin 8)
    (hc : kernel.code[Ref.refPcs.consPc (.fence k)]? = some ins) :
    eventTmpl Prod L g t ins.op = .fenceProxy (.async (some (.shared .cta))) none (PTX.next t) :=
  tmpl_fence_proxy hc (code_fence_k k)

/-- Exact event template of `tma k` for all `k : Fin 8` (no-UB under `Pre`, `Inv`, `tid < 256`). -/
theorem tmpl_tma {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (k : Fin 8) (hpre : Pre P L mem0) (hi : Inv d) (htid : tidOf L g < 256)
    (hs : d.site = .tma k) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    let x1 := 256 * d.n + 32 * k.val
    let x2 := 512 * d.m + 128 * (tidOf L g / 32 / 4) + 256 * ((g / L.block) % 2)
    let st := L.sharedBase + stagingBase (tidOf L g) (k.val % 2)
    eventTmpl Prod L g t ins.op =
      .tensorStore P.dMap
        ⟨⟨1, Fp16Gemm8192.mapD P.dBase P.dClass, fun axis =>
          (BitVec.ofNat 32 ([truncBits 32 (BitVec.ofNat 64 x1),
            truncBits 32 (BitVec.ofNat 64 x2)].getD axis.val 0).toNat).toInt,
          ⟨.shared, g / L.block, st⟩, none⟩, none⟩
        (PTX.next t) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans (code_tma_k k))
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have h1 := hpre.mapAlignment.2.2
  have h2 := hpre.mapRange.2.2
  have hm_lt : m < 16 := hi.m
  have hn_lt : n < 32 := hi.n
  have hk_lt : k.val < 8 := k.isLt
  have hw2 : tidOf L g / 32 / 4 < 2 := by omega
  have hr2 : (g / L.block) % 2 < 2 := by omega
  obtain ⟨hmap, hc1, hc2, hpol⟩ := hat.2.2.2.2.2.2.2.2
  rw [rTmaMap_shard k] at hmap; rw [rTmaC1_shard k] at hc1
  rw [rTmaC2_shard k] at hc2; rw [rTmaPolicy_shard k] at hpol
  have hsrc : t.regs (tmaSrcShard k) =
      some (b32 (L.sharedBase + stagingBase (tidOf L g) (k.val % 2))) := by
    rw [← rStageBase_tma k]
    rcases (by omega : k.val % 2 = 0 ∨ k.val % 2 = 1) with hk0 | hk1
    · have := hat.2.2.2.2.2.1.2.2.2.2.2.2.1
      simpa [hk0, stagingBase, Nat.add_assoc] using this
    · have := hat.2.2.2.2.2.1.2.2.2.2.2.2.2.1
      have h' : L.sharedBase + 205824 + 16384 * (tidOf L g / 32 / 4) =
          L.sharedBase + stagingBase (tidOf L g) 1 := by unfold stagingBase; omega
      simpa [hk1, h'] using this
  have htm : tensorMap L g t (.reg (tmaMapShard k))
      [.reg (tmaC1Shard k), .reg (tmaC2Shard k)] .tile =
      .ok (P.dMap, ⟨1, Fp16Gemm8192.mapD P.dBase P.dClass⟩) := by
    have h64 : P.dMap % 64 = 0 := by omega
    have h2' : P.dMap ≤ 18446744073709551488 := by omega
    simp [tensorMap, tensorMapAddress, readValue, readReg, hmap, hpre.paramD, mapParam,
      ParamObjectDecl.bytes, h1, h2', h64, hpre.mapD,
      Fp16Gemm8192.mapD_valid hpre.inputAlignment.2.2, TensorMode.coordinates,
      bind, Except.bind, pure, Except.pure]
  have hst_lt : L.sharedBase + stagingBase (tidOf L g) (k.val % 2) < 2 ^ 32 := by
    unfold stagingBase; omega
  have hst_128 : (L.sharedBase + stagingBase (tidOf L g) (k.val % 2)) % 128 = 0 := by
    unfold stagingBase; omega
  have hsh : sharedEffAddr L g t false (tmaSrcShard k) 0 =
      .ok ⟨.shared, g / L.block, L.sharedBase + stagingBase (tidOf L g) (k.val % 2)⟩ := by
    have hmod : (L.sharedBase + stagingBase (tidOf L g) (k.val % 2)) % 18446744073709551616 =
        L.sharedBase + stagingBase (tidOf L g) (k.val % 2) := Nat.mod_eq_of_lt (by omega)
    simp [sharedEffAddr, readBits, readReg, hsrc, b32, trunc32_ofNat_lt hst_lt,
      BitVec.toNat_ofNat, hmod, bind, Except.bind, pure, Except.pure]
  have hcs : ([.reg (tmaC1Shard k), .reg (tmaC2Shard k)] : List Opnd).mapM (readBits L g t 32) =
      .ok [truncBits 32 (BitVec.ofNat 64 (256 * n + 32 * k.val)),
           truncBits 32 (BitVec.ofNat 64 (512 * m + 128 * (tidOf L g / 32 / 4) +
             256 * ((g / L.block) % 2)))] := by
    simp [readBits, readReg, hc1, hc2, b32, bind, Except.bind, pure, Except.pure]
  have hcp : cachePolicyRead L g t (some (.reg (tmaPolicyShard k))) = .ok () := by
    simp [cachePolicyRead, readBits, readReg, hpol, b64, bind, Except.bind, pure, Except.pure]
  have hbv_toInt : ∀ v : Nat, v < 2 ^ 31 → (BitVec.ofNat 32 v).toInt = (v : Int) := by
    intro v hv; simp [BitVec.toInt]; omega
  have horig0 : (BitVec.ofNat 32 ([truncBits 32 (BitVec.ofNat 64 (256 * n + 32 * k.val)),
      truncBits 32 (BitVec.ofNat 64 (512 * m + 128 * (tidOf L g / 32 / 4) +
        256 * ((g / L.block) % 2)))].getD 0 0).toNat).toInt = (256 * n + 32 * k.val : Nat) := by
    rw [List.getD_cons_zero, trunc32_ofNat_lt (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), hbv_toInt _ (by omega)]
  have horig1 : (BitVec.ofNat 32 ([truncBits 32 (BitVec.ofNat 64 (256 * n + 32 * k.val)),
      truncBits 32 (BitVec.ofNat 64 (512 * m + 128 * (tidOf L g / 32 / 4) +
        256 * ((g / L.block) % 2)))].getD 1 0).toNat).toInt =
      (512 * m + 128 * (tidOf L g / 32 / 4) + 256 * ((g / L.block) % 2) : Nat) := by
    rw [List.getD_cons_succ, List.getD_cons_zero, trunc32_ofNat_lt (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), hbv_toInt _ (by omega)]
  have horig : ∀ axis : Fin 2, 0 ≤ (BitVec.ofNat 32 ([truncBits 32 (BitVec.ofNat 64
      (256 * n + 32 * k.val)), truncBits 32 (BitVec.ofNat 64 (512 * m + 128 * (tidOf L g / 32 / 4) +
      256 * ((g / L.block) % 2)))].getD axis.val 0).toNat).toInt := by
    intro axis; fin_cases axis
    · simp only [horig0]; omega
    · simp only [horig1]; omega
  have hbox : requireBoxAligned (TensorMode.tile.transfer (Fp16Gemm8192.mapD P.dBase P.dClass))
      (fun axis : Fin 2 => (BitVec.ofNat 32 ([truncBits 32 (BitVec.ofNat 64
        (256 * n + 32 * k.val)), truncBits 32 (BitVec.ofNat 64 (512 * m +
        128 * (tidOf L g / 32 / 4) + 256 * ((g / L.block) % 2)))].getD axis.val 0).toNat).toInt) =
      .ok () := by
    refine (requireBoxAligned_eq_ok _ _).2 ?_
    simp only [TensorDescriptor.BoxAligned, TensorMode.transfer, Fp16Gemm8192.mapD, encodeTiled,
      TensorDescriptor.Format.bytes, Fin.val_zero, horig0]
    omega
  refine tmpl_cp_tensor_store hc (code_tma_k k) ?_
  simp only [tensorStoreSpec, htm, hsh, hst_128, hcs, horig, hcp,
    bind, Except.bind, pure, Except.pure]
  rw [hbox]
  simp only [TensorMode.transfer, TensorMode.rowCoordinates, Option.all_none,
    true_or, forall_const, ↓reduceIte]

theorem tmpl_commit {L : Launch} {g : Nat} {t : TState} {ins : Instr} (k : Fin 8)
    (hc : kernel.code[Ref.refPcs.consPc (.commit k)]? = some ins) :
    eventTmpl Prod L g t ins.op = .bulkCommit (PTX.next t) :=
  tmpl_bulk_commit hc (code_commit_k k)

theorem tmpl_finalDrain {L : Launch} {g : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[Ref.refPcs.consPc .finalDrain]? = some ins) :
    eventTmpl Prod L g t ins.op = .bulkWait .full 0 (PTX.next t) :=
  tmpl_bulk_wait hc Cert.Shard4.code_bulkCopy_48

theorem tmpl_exitArrive {L : Launch} {g : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[Ref.refPcs.consPc .exitArrive]? = some ins) :
    eventTmpl Prod L g t ins.op = .cluster (.arrive true true) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_20); rfl

theorem tmpl_exitWait {L : Launch} {g : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[Ref.refPcs.consPc .exitWait]? = some ins) :
    eventTmpl Prod L g t ins.op = .cluster (.wait true) (PTX.next t) := by
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_21); rfl

theorem tmpl_relinquish {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState} {ins : Instr}
    (hpre : Pre P L mem0) (hc : kernel.code[Ref.refPcs.consPc .relinquish]? = some ins) :
    eventTmpl Prod L g t ins.op = .tc (.resource .two none .relinquish) (PTX.next t) :=
  tmpl_tc_relinquish hc Cert.Shard4.code_tc_38 (by rw [hpre.block])

private theorem tmpl_ldBase_exact {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t : TState} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .ldBase) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op =
      .read { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 }
        (afterLoad t [Cert.Regs.reg_load_4_dst]) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat hc ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_4)
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment
  have haddr : t.regs Cert.Regs.reg_load_4_addr = some (b32 L.sharedBase) := by
    rw [← rBaseAddr_eq]; exact hat.2.2.2.2.2
  have heff : effAddr L g t .shared Cert.Regs.reg_load_4_addr 0 =
      .ok ⟨.shared, g / L.block, L.sharedBase⟩ := by
    simp [effAddr, sharedEffAddr, readBits, readReg, haddr, b32,
      trunc32_ofNat_lt (n := L.sharedBase) (by omega), BitVec.toNat_ofNat,
      bind, Except.bind, pure, Except.pure,
      Nat.mod_eq_of_lt (show L.sharedBase < 18446744073709551616 by omega)]
  have helem : elemAcc ⟨.shared, g / L.block, L.sharedBase⟩ 4 1 t.sub =
      .ok { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 } := by
    rw [hat.2.1]; change elemAcc ⟨.shared, g / L.block, L.sharedBase⟩ 4 1 0 = _
    have h := elemAcc_ok (loc := ⟨.shared, g / L.block, L.sharedBase⟩) (n := 4) (count := 1)
      (j := 0) (by decide) (by dsimp only; omega)
    simpa [Loc.at] using h
  have hrule : (match Cert.Shard4.instr_load_4.op with
      | .mem m => m.rule | _ => none) = some .threadAccess := by decide
  simp only [eventTmpl, memTmpl, Cert.Shard4.instr_load_4, MemAccess.locSpace?,
    MemAccess.regs, DType.width, loadTmpl, List.filterMap, id_eq]
  rw [show MemAccess.rule _ = some .threadAccess from hrule]
  simp only [true_or, and_self, ↓reduceIte]
  rw [show effAddr L g t .shared 873 0 = .ok ⟨.shared, g / L.block, L.sharedBase⟩ from heff]
  simp only [bind, Except.bind, List.length_singleton]
  have helem' : elemAcc ⟨.shared, g / L.block, L.sharedBase⟩ (32 / 8) 1 t.sub =
      .ok { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 } := helem
  rw [helem']; rfl

theorem tmpl_ldBase {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .ldBase) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    ∃ k, eventTmpl Prod L g t ins.op =
      .read { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 } k :=
  ⟨_, tmpl_ldBase_exact hpre hs hat hc⟩

theorem tmpl_dealloc {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {w : Nat} {bv : BitVec 64} (hpre : Pre P L mem0) (hs : d.site = .dealloc)
    (hb : d.base = .bits w bv) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) :
    eventTmpl Prod L g t ins.op =
      .tc (.resource .two none (.dealloc (truncBits 32 bv).toNat 512)) (PTX.next t) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hb hat hc ⊢; subst hs; subst hb
  have hba : t.regs Cert.Regs.reg_tc_39_val = some (.bits w bv) := by
    rw [show Cert.Regs.reg_tc_39_val = rBaseVal from rBaseVal_eq.symm]
    exact hat.2.2.2.2.2.1
  have hnc : t.regs Cert.Regs.reg_tc_39_src1 = some (b32 512) := by
    rw [← rDeallocCols_eq]; exact hat.2.2.2.2.2.2
  have ha : readBits L g t 32 (.reg Cert.Regs.reg_tc_39_val) = .ok (truncBits 32 bv) := by
    simp [readBits, readReg, hba, bind, Except.bind, pure, Except.pure]
  have hn : readBits L g t 32 (.reg Cert.Regs.reg_tc_39_src1) = .ok (BitVec.ofNat 64 512) := by
    simp [readBits, readReg, hnc, b32, trunc32_ofNat_lt (n := 512) (by decide),
      bind, Except.bind, pure, Except.pure]
  have h512 : (BitVec.ofNat 64 512).toNat = 512 := by decide
  have htmpl := tmpl_tc_dealloc (A := Prod) hc Cert.Shard4.code_tc_39 (by rw [hpre.block])
    ha hn (by rw [h512]; decide)
  rwa [h512] at htmpl

theorem tmpl_exit {L : Launch} {g : Nat} {t : TState} {ins : Instr}
    (hc : kernel.code[Ref.refPcs.consPc .exit]? = some ins) :
    eventTmpl Prod L g t ins.op = .exit :=
  tmpl_ret hc Cert.Shard4.code_exit_0

/-! ## Parametric step lemmas for the 8× epilogue slices -/

private theorem packedPrefix_frame {acc : Nat → Value} {m : List (Nat × Value)} {t : TState}
    {pc' : Nat} {cf' : Option Bool} {sub' : Nat} {acc' : List Value} {fault' : Option Fault}
    (h : PackedPrefix acc 16 t) (hdisj : (m.map Prod.fst).all notPackReg = true) :
    PackedPrefix acc 16 ⟨pc', toRegsOver m t.regs, cf', sub', acc', fault'⟩ := by
  intro j hj p
  have hne : ∀ q ∈ m, q.1 ≠ rPackReg j p := fun q hq => by
    have h1 := List.all_eq_true.mp hdisj q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
    unfold notPackReg at h1
    simp only [List.all_eq_true, bne_iff_ne] at h1
    let k : Fin 8 := ⟨j.val / 2, by omega⟩
    let i : Fin 4 := ⟨2 * (j.val % 2) + p.val / 4, by omega⟩
    let el : Fin 4 := ⟨p.val % 4, by omega⟩
    have h2 := h1 k (List.mem_finRange k) i (List.mem_finRange i) el (List.mem_finRange el)
    rwa [← rStoreSrc_shard k i el] at h2
  dsimp only
  rw [regs_frame (List.all_eq_true.mpr fun q hq => bne_iff_ne.mpr (hne q hq))]
  exact h j hj p

private theorem bv_coord1 (n : Nat) (hn : n < 32) (k : Fin 8) :
    ((if 32 ≤ (truncBits 32 8#64).toNat then 0#64
      else truncBits 32 (truncBits 32 (BitVec.ofNat 64 n) <<< (truncBits 32 8#64).toNat)) =
      BitVec.ofNat 64 (256 * n)) ∧
    (k.val ≠ 0 →
      truncBits 32 (BitVec.ofNat 64 (256 * n)) |||
        truncBits 32 (BitVec.ofInt 64 (32 * k.val : Int)) =
        BitVec.ofNat 64 (256 * n + 32 * k.val)) := by
  revert n hn k; decide +kernel

private theorem bv_shl9 (m : Nat) (hm : m < 16) :
    (if 32 ≤ (truncBits 32 9#64).toNat then 0#64
      else truncBits 32 (truncBits 32 (BitVec.ofNat 64 m) <<< (truncBits 32 9#64).toNat)) =
      BitVec.ofNat 64 (512 * m) := by
  revert m hm; decide +kernel

private theorem bv_shl8r (rk : Nat) (hrk : rk < 2) :
    (if 32 ≤ (truncBits 32 8#64).toNat then 0#64
      else truncBits 32 (truncBits 32 (BitVec.ofNat 64 rk) <<< (truncBits 32 8#64).toNat)) =
      BitVec.ofNat 64 (256 * rk) := by
  revert rk hrk; decide +kernel

private theorem bv_or54 (m : Nat) (hm : m < 16) (wg : Nat) (hwg : wg < 2) :
    truncBits 32 (BitVec.ofNat 64 (512 * m)) ||| truncBits 32 (BitVec.ofNat 64 (128 * wg)) =
      BitVec.ofNat 64 (512 * m + 128 * wg) := by
  revert m hm wg hwg; decide +kernel

private theorem bv_add2 (m : Nat) (hm : m < 16) (wg : Nat) (hwg : wg < 2) (rk : Nat)
    (hrk : rk < 2) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 (512 * m + 128 * wg)) +
      truncBits 32 (BitVec.ofNat 64 (256 * rk))) =
      BitVec.ofNat 64 (512 * m + 128 * wg + 256 * rk) := by
  revert m hm wg hwg rk hrk; decide +kernel

private theorem bv_ne_none32 {x : Nat} (hx : x < 2 ^ 32) :
    PTX.compare Cmp.ne IType.b 32 (truncBits 32 (BitVec.ofNat 64 x))
      (truncBits 32 (BitVec.ofInt 64 (-1))) = decide (x ≠ Loader.none32) := by
  have hm1 : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = Loader.none32 := by decide
  rw [trunc32_ofNat_lt hx]
  simp only [PTX.compare, hm1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.cast_inj, decide_not]

private theorem bv_lead_ne (tid : Nat) (htid : tid < 256) :
    PTX.compare Cmp.ne IType.b 32
      (truncBits 32 (BitVec.ofNat 64 ((tid / 32 % 4) ||| (tid % 32))))
      (truncBits 32 (BitVec.ofInt 64 0)) =
      decide (((tid / 32 % 4) ||| (tid % 32)) ≠ 0) := by
  revert tid htid; decide +kernel

private theorem bv_lead_ne_int (tid : Nat) (htid : tid < 256) :
    decide (((truncBits 32 (BitVec.ofNat 64 ((tid / 32 % 4) ||| (tid % 32)))).toNat : Int) ≠
      ((truncBits 32 (BitVec.ofInt 64 0)).toNat : Int)) =
      decide (((tid / 32 % 4) ||| (tid % 32)) ≠ 0) := by
  revert tid htid; decide +kernel

private theorem bv_warp_ne_int (tid : Nat) (htid : tid < 256) :
    decide (((truncBits 32 (BitVec.ofNat 64 (tid / 32))).toNat : Int) ≠
      ((truncBits 32 (BitVec.ofInt 64 0)).toNat : Int)) =
      decide (tid / 32 ≠ 0) := by
  revert tid htid; decide +kernel

theorem step_drain [CodeParams] {L : Launch} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr} (k : Fin 8) (hs : d.site = .drain k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_drain k hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  have hpc : Ref.refPcs.consPc (.barA k) = Ref.refPcs.consPc (.drain k) + 1 := by
    have h := all_epiSlices_ok k; unfold checkEpiSlice at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2.1
  exact .inl (.inr ⟨⟨.barA k, m, n, m', n', cp, ap, resp, x, acc, base⟩, PTX.next t,
    by simp [next], .refl,
    ⟨by simp [PTX.next, hat.1, hpc], by simp [PTX.next, hat.2.1, Site.sub],
     by simp [PTX.next, hat.2.2.1], by simp [PTX.next, hat.2.2.2.1],
     hat.2.2.2.2.1, hat.2.2.2.2.2⟩,
    ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

theorem step_barA [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (k : Fin 8) (hpre : Pre P L mem0)
    (htid : tidOf L g < 256) (hs : d.site = .barA k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_barA k hpre htid rfl hat hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  have hpc : Ref.refPcs.consPc (.store k 0 0) = Ref.refPcs.consPc (.barA k) + 1 := by
    have h := all_epiSlices_ok k; unfold checkEpiSlice at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    simpa using h.1.1.2 0 (List.mem_finRange 0)
  exact .inl (.inr ⟨⟨.store k 0 0, m, n, m', n', cp, ap, resp, x, acc, base⟩, PTX.next t,
    by simp [next], .refl,
    ⟨by simp [PTX.next, hat.1, hpc], by simp [PTX.next, hat.2.1, Site.sub],
     by simp [PTX.next, hat.2.2.1], by simp [PTX.next, hat.2.2.2.1],
     hat.2.2.2.2.1, hat.2.2.2.2.2⟩,
    ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

theorem step_store [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (k : Fin 8) (i el : Fin 4) (hpre : Pre P L mem0)
    (htid : tidOf L g < 256) (hs : d.site = .store k i el) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_store k i el hpre htid rfl hat hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  by_cases hel : el.val + 1 < 4
  · exact .inl (.inr ⟨⟨.store k i ⟨el.val + 1, hel⟩, m, n, m', n', cp, ap, resp, x, acc, base⟩,
      _, by simp [next, hel], .refl,
      ⟨by simp [hel, hat.1, Ref.refPcs], by simp [hel, Site.sub], by simp [hel, hat.2.2.1],
       by simp [hel, hat.2.2.2.1], by simp only [hel, ↓reduceIte]; exact hat.2.2.2.2.1,
       by simp only [hel, ↓reduceIte]; exact hat.2.2.2.2.2⟩,
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)
  · by_cases hi' : i.val + 1 < 4
    · have hpc : Ref.refPcs.consPc (.store k ⟨i.val + 1, hi'⟩ 0) =
          Ref.refPcs.consPc (.store k i 0) + 1 := by
        have h := all_epiSlices_ok k; unfold checkEpiSlice at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        have h1 := h.1.1.2 i (List.mem_finRange i)
        have h2 := h.1.1.2 ⟨i.val + 1, hi'⟩ (List.mem_finRange _)
        dsimp at h1 h2; omega
      exact .inl (.inr ⟨⟨.store k ⟨i.val + 1, hi'⟩ 0, m, n, m', n', cp, ap, resp, x, acc, base⟩,
        _, by simp [next, hel, hi'], .refl,
        ⟨by simp only [hel, ↓reduceIte, hat.1, hpc]; rfl,
         by simp [hel, Site.sub],
         by simp [hel, hat.2.2.1],
         by simp [hel, hat.2.2.2.1],
         by simp only [hel, ↓reduceIte]; exact hat.2.2.2.2.1,
         by simp only [hel, ↓reduceIte]; exact hat.2.2.2.2.2⟩,
        ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)
    · have hi3 : i.val = 3 := by have := i.isLt; omega
      have hpc : Ref.refPcs.consPc (.barB k) = Ref.refPcs.consPc (.store k i 0) + 1 := by
        have h := all_epiSlices_ok k; unfold checkEpiSlice at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
        have h1 := h.1.1.2 i (List.mem_finRange i)
        have hbb := h.1.1.1.2.2.1
        omega
      exact .inl (.inr ⟨⟨.barB k, m, n, m', n', cp, ap, resp, x, acc, base⟩, _,
        by simp [next, hel, hi'], .refl,
        ⟨by simp only [hel, ↓reduceIte, hat.1, hpc]; rfl,
         by simp [hel, Site.sub],
         by simp [hel, hat.2.2.1],
         by simp [hel, hat.2.2.2.1],
         by simp only [hel, ↓reduceIte]; exact hat.2.2.2.2.1,
         by simp only [hel, ↓reduceIte]; exact hat.2.2.2.2.2⟩,
        ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

private theorem tstate_mk_eq {pc1 pc2 : Nat} {r1 r2 : Nat → Option Value} {cf : Option Bool}
    (hpc : pc1 = pc2) (hregs : r1 = r2) :
    (⟨pc1, r1, cf, 0, [], none⟩ : TState) = ⟨pc2, r2, cf, 0, [], none⟩ := by
  subst hpc; subst hregs; rfl

private theorem update_toRegsOver (m : List (Nat × Value)) (regs : Nat → Option Value)
    (r : Nat) (v : Value) :
    Function.update (toRegsOver m regs) r (some v) = toRegsOver ((r, v) :: m) regs := by
  funext x; dsimp only [Function.update, toRegsOver]
  by_cases h : x = r
  · subst h; simp
  · simp [h]

private theorem update_eq_toRegsOver_singleton (regs : Nat → Option Value) (r : Nat) (v : Value) :
    Function.update regs r (some v) = toRegsOver [(r, v)] regs := by
  funext x; dsimp only [Function.update, toRegsOver]
  by_cases h : x = r
  · subst h; simp
  · simp [h]

/-- Shared parametric `postTmaSpec` runner via `unroll_runPath_sound` over `k : Fin 8`. -/
private theorem run_postTma {L : Launch} {g : Nat} {d : D} {t : TState} (k : Fin 8)
    (htid : tidOf L g < 256) (hi : Inv d)
    (hpc : t.pc = Ref.refPcs.consPc (.tma k) + 1) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none) (hbase : BaseRegs L g t) (hsetup : SetupRegs L g t)
    (hloop : LoopRegs d t) (hpack : PackedPrefix d.acc 16 t) (hab : d.afterBar = true) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g { d with site := .commit k } t' := by
  have hpc_cm : Ref.refPcs.consPc (.commit k) = Ref.refPcs.consPc (.tma k) + 2 := by
    have h := all_epiSlices_ok k; unfold checkEpiSlice at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2.2.2.2
  have hdisj_all : notEpiLive (postTmaPredShard k) = true := by
    have h := all_epiSlices_ok k; unfold checkEpiSlice at h
    simp only [Bool.and_eq_true] at h; exact h.1.2
  have hdisj_ne : postTmaPredShard k ≠ 47 ∧ postTmaPredShard k ≠ 48 ∧
      postTmaPredShard k ≠ 894 ∧
      notSetupReg (postTmaPredShard k) = true ∧
      postTmaPredShard k ≠ 887 ∧ postTmaPredShard k ≠ 888 ∧ postTmaPredShard k ≠ 889 ∧
      postTmaPredShard k ≠ 890 ∧ postTmaPredShard k ≠ 892 ∧ postTmaPredShard k ≠ 891 ∧
      postTmaPredShard k ≠ 143 ∧ notPackReg (postTmaPredShard k) = true := by
    unfold notEpiLive at hdisj_all
    simp only [Bool.and_eq_true, bne_iff_ne] at hdisj_all
    exact ⟨hdisj_all.1.1.1.1.1.1.1.1.1.1.1, hdisj_all.1.1.1.1.1.1.1.1.1.1.2,
      hdisj_all.1.1.1.1.1.1.1.1.1.2, hdisj_all.1.1.1.1.1.1.1.1.2,
      hdisj_all.1.1.1.1.1.1.1.2, hdisj_all.1.1.1.1.1.1.2, hdisj_all.1.1.1.1.1.2,
      hdisj_all.1.1.1.1.2, hdisj_all.1.1.1.2, hdisj_all.1.1.2, hdisj_all.1.2, hdisj_all.2⟩
  have hstep : ∀ k' ∈ postTmaSpec.rows, k' = k →
      ∃ t', execPath Prod L g (postTmaSpec.tmpl k') t = some t' ∧
        AtD L g { d with site := .commit k' } t' := by
    intro k' _ hk'; subst k'
    have hts : t = ⟨Ref.refPcs.consPc (.tma k) + 1, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
      state_toRegsOver hpc hsub hacc hflt
    by_cases hk : k.val + 1 < 8
    · have hlead : t.regs 53 = some (b32 ((tidOf L g / 32 % 4) ||| (tidOf L g % 32))) := by
        have := hsetup.1
        rwa [show rLead = 53 by
          rw [rLead, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel] at this
      have hpred_eq : postTmaPredShard k = epiLeadPredShard ⟨k.val + 1, hk⟩ := by
        have h := all_epiSlices_ok k; unfold checkEpiSlice at h
        simp only [Bool.and_eq_true, hk, ↓reduceDIte, decide_eq_true_eq] at h; exact h.2.2
      let v : Value := .pred (decide (((tidOf L g / 32 % 4) ||| (tidOf L g % 32)) ≠ 0))
      have hev : execPath Prod L g (postTmaSpec.tmpl k) t =
          some ⟨Ref.refPcs.consPc (.tma k) + 2,
            toRegsOver [(postTmaPredShard k, v)] t.regs, t.cf, 0, [], none⟩ := by
        rw [hts]; simp only [postTmaSpec, hk, ↓reduceIte]
        refine execPath_step rfl (execInstr_unguarded rfl rfl ?_) rfl
        rw [execLocalA_prod_int, execLocal_int (by rfl)]
        simp only [execInt, DType.width, DType.kind?, readBits, readReg, toRegsOver, hlead, b32,
          bv_lead_ne (tidOf L g) htid, PTX.next, setReg, bind, Except.bind, pure, Except.pure,
          Option.getD_some]
        have hpc2 : Ref.refPcs.consPc (.tma k) + 1 + 1 = Ref.refPcs.consPc (.tma k) + 2 := by omega
        rw [hpc2, show Function.update (fun x => t.regs x) (postTmaPredShard k) (some v) =
          toRegsOver [(postTmaPredShard k, v)] t.regs from update_eq_toRegsOver_singleton _ _ _]
        rfl
      refine ⟨_, hev, hpc_cm.symm, rfl, rfl, rfl,
        baseRegs_frame hbase (by simp [hdisj_ne.1, hdisj_ne.2.1, hdisj_ne.2.2.1]),
        setupRegs_frame hsetup (by simp [hdisj_ne.2.2.2.1]),
        loopRegs_frame hloop (by simp [hdisj_ne.2.2.2.2.1, hdisj_ne.2.2.2.2.2.1,
          hdisj_ne.2.2.2.2.2.2.1, hdisj_ne.2.2.2.2.2.2.2.1, hdisj_ne.2.2.2.2.2.2.2.2.1,
          hdisj_ne.2.2.2.2.2.2.2.2.2.1, hdisj_ne.2.2.2.2.2.2.2.2.2.2.1])
          rfl rfl rfl rfl rfl rfl rfl (fun _ => hab),
        packedPrefix_frame hpack (by simp [hdisj_ne.2.2.2.2.2.2.2.2.2.2.2]), ?_⟩
      simp only [hk, ↓reduceDIte]
      rw [rEpiLeadPred_shard ⟨k.val + 1, hk⟩, ← hpred_eq]
      simp [toRegsOver, v]
    · have hx : t.regs 143 = some (b32 d.x) := by
        have := (hloop.2.2.2.2 hab).2.2
        rwa [show rX = 143 by
          rw [rX, regAt_shard? (by decide) (by decide +kernel)]; decide +kernel] at this
      have hpred_eq : postTmaPredShard k = 19 := by
        have h := all_epiSlices_ok k; unfold checkEpiSlice at h
        simp only [Bool.and_eq_true, hk, ↓reduceDIte, decide_eq_true_eq] at h; exact h.2
      let v : Value := .pred (decide (d.x ≠ Loader.none32))
      have hev : execPath Prod L g (postTmaSpec.tmpl k) t =
          some ⟨Ref.refPcs.consPc (.tma k) + 2,
            toRegsOver [(postTmaPredShard k, v)] t.regs, t.cf, 0, [], none⟩ := by
        rw [hts]; simp only [postTmaSpec, hk, ↓reduceIte]
        refine execPath_step rfl (execInstr_unguarded rfl rfl ?_) rfl
        rw [execLocalA_prod_int, execLocal_int (by rfl)]
        simp only [execInt, DType.width, DType.kind?, readBits, readReg, toRegsOver, hx, b32,
          bv_ne_none32 hi.x, PTX.next, setReg, bind, Except.bind, pure, Except.pure,
          Option.getD_some]
        have hpc2 : Ref.refPcs.consPc (.tma k) + 1 + 1 = Ref.refPcs.consPc (.tma k) + 2 := by omega
        rw [hpc2, show Function.update (fun x => t.regs x) (postTmaPredShard k) (some v) =
          toRegsOver [(postTmaPredShard k, v)] t.regs from update_eq_toRegsOver_singleton _ _ _]
        rfl
      refine ⟨_, hev, hpc_cm.symm, rfl, rfl, rfl,
        baseRegs_frame hbase (by simp [hdisj_ne.1, hdisj_ne.2.1, hdisj_ne.2.2.1]),
        setupRegs_frame hsetup (by simp [hdisj_ne.2.2.2.1]),
        loopRegs_frame hloop (by simp [hdisj_ne.2.2.2.2.1, hdisj_ne.2.2.2.2.2.1,
          hdisj_ne.2.2.2.2.2.2.1, hdisj_ne.2.2.2.2.2.2.2.1, hdisj_ne.2.2.2.2.2.2.2.2.1,
          hdisj_ne.2.2.2.2.2.2.2.2.2.1, hdisj_ne.2.2.2.2.2.2.2.2.2.2.1])
          rfl rfl rfl rfl rfl rfl rfl (fun _ => hab),
        packedPrefix_frame hpack (by simp [hdisj_ne.2.2.2.2.2.2.2.2.2.2.2]), ?_⟩
      simp only [hk, ↓reduceDIte]
      rw [rLoopPred_eq, ← hpred_eq]
      simp [toRegsOver, v]
  obtain ⟨t', hrun, hat'⟩ := unroll_runPath_sound postTmaSpec_ok hstep (List.mem_finRange k) rfl
  exact ⟨t', run_rtg hrun, hat'⟩

/-- Parametric `barB k` step lemma via `UnrollSpec` + `unroll_runPath_sound` (ZERO `fin_cases`!). -/
theorem step_barB [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (k : Fin 8) (hpre : Pre P L mem0)
    (htid : tidOf L g < 256) (hs : d.site = .barB k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_barB k hpre htid rfl hat hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  let d0 : D := ⟨.barB k, m, n, m', n', cp, ap, resp, x, acc, base⟩
  have hpc_fn : Ref.refPcs.consPc (.fence k) = Ref.refPcs.consPc (.barB k) + 2 := by
    have h := all_epiSlices_ok k; unfold checkEpiSlice at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2.2.2.1
  have hp_reg : t.regs (epiLeadPredShard k) =
      some (.pred (decide (((tidOf L g / 32 % 4) ||| (tidOf L g % 32)) ≠ 0))) := by
    rw [← rEpiLeadPred_shard k]; exact hat.2.2.2.2.2.2.2.1
  by_cases hfirst : first L g = true
  · have hlead0 : ((tidOf L g / 32 % 4) ||| (tidOf L g % 32)) = 0 := by simpa [first] using hfirst
    have hpred_f : decide (((tidOf L g / 32 % 4) ||| (tidOf L g % 32)) ≠ 0) = false := by
      simp [hlead0]
    have hstep : ∀ k' ∈ barBBranchSpec.rows, k' = k →
        ∃ t', execPath Prod L g (barBBranchSpec.tmpl k') (PTX.next t) = some t' ∧
          AtD L g { d0 with site := .fence k' } t' := by
      intro k' _ hk'; subst k'
      refine ⟨skip (PTX.next t), ?_, ?_⟩
      · refine execPath_step (by simp [PTX.next, hat.1]) (execInstr_guarded_skip
          (by simp [PTX.next, hat.2.2.2.1])
          (by rw [PTX.next]; dsimp only; rw [hp_reg, hpred_f])) rfl
      · exact ⟨by simp [skip, PTX.next, hat.1, hpc_fn],
          by simp [skip, PTX.next, hat.2.1, Site.sub],
          by simp [skip, PTX.next, hat.2.2.1], by simp [skip, PTX.next, hat.2.2.2.1],
          hat.2.2.2.2.1, hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hat.2.2.2.2.2.2.2.2⟩
    obtain ⟨t', hrun, hat'⟩ :=
      unroll_runPath_sound barBBranchSpec_ok hstep (List.mem_finRange k) rfl
    exact .inl (.inr ⟨{ d0 with site := .fence k }, t', by simp [next, hfirst, d0],
      run_rtg hrun, hat', ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)
  · have hleadne : ((tidOf L g / 32 % 4) ||| (tidOf L g % 32)) ≠ 0 := by
      simpa [first] using hfirst
    have hpred_t : decide (((tidOf L g / 32 % 4) ||| (tidOf L g % 32)) ≠ 0) = true := by
      simp [hleadne]
    have hstep : ∀ k' ∈ barBBranchSpec.rows, k' = k →
        ∃ t', execPath Prod L g (barBBranchSpec.tmpl k') (PTX.next t) = some t' ∧
          t' = { PTX.next t with pc := Ref.refPcs.consPc (.tma k') + 1 } := by
      intro k' _ hk'; subst k'
      refine ⟨{ PTX.next t with pc := Ref.refPcs.consPc (.tma k) + 1 }, ?_, rfl⟩
      refine execPath_step (by simp [PTX.next, hat.1]) (execInstr_guarded_take
        (by simp [PTX.next, hat.2.2.2.1])
        (by rw [PTX.next]; dsimp only; rw [hp_reg, hpred_t]; rfl) rfl
        (by rw [execLocalA_prod_bra, execLocal_bra]; rfl)) rfl
    obtain ⟨t1, hrun1, ht1⟩ :=
      unroll_runPath_sound barBBranchSpec_ok hstep (List.mem_finRange k) rfl
    subst ht1
    obtain ⟨t2, hrtg2, hat2⟩ := run_postTma (d := d0)
      (t := { PTX.next t with pc := Ref.refPcs.consPc (.tma k) + 1 }) k htid hi rfl
      (by simp [PTX.next, hat.2.1, Site.sub]) (by simp [PTX.next, hat.2.2.1])
      (by simp [PTX.next, hat.2.2.2.1])
      hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.2 rfl
    exact .inl (.inr ⟨{ d0 with site := .commit k }, t2, by simp [next, hfirst, d0],
      (run_rtg hrun1).trans hrtg2, hat2, ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

/-- Parametric `fence k` step via `UnrollSpec` + `unroll_runPath_sound` (ZERO `fin_cases`!). -/
theorem step_fence [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (k : Fin 8) (hpre : Pre P L mem0)
    (htid : tidOf L g < 256) (hs : d.site = .fence k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_fence k hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  let d0 : D := ⟨.fence k, m, n, m', n', cp, ap, resp, x, acc, base⟩
  have hm_lt : m < 16 := hi.m
  have hn_lt : n < 32 := hi.n
  have hk_lt : k.val < 8 := k.isLt
  have hsr_rank : sregValue L g { name := .clusterCtaid, dim := some .x } =
      some ((g / L.block) % 2) := by
    simp [sregValue, Launch.oneDim_clusterCtaidOf hpre.oneDimLaunch.1,
      Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster, Dim3.get]
  have hm : t.regs 887 = some (b32 m) := by
    have := hat.2.2.2.2.2.2.1.1; rwa [show rM = 887 by decide +kernel] at this
  have hn : t.regs 888 = some (b32 n) := by
    have := hat.2.2.2.2.2.2.1.2.1; rwa [show rN = 888 by decide +kernel] at this
  have h54 : t.regs 54 = some (b32 (128 * (tidOf L g / 32 / 4))) := by
    have := hat.2.2.2.2.2.1.2.2.2.2.2.1; rwa [show rRowOff = 54 by decide +kernel] at this
  have h894 : t.regs 894 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) := by
    have := hat.2.2.2.2.1.2.2; rwa [show rParam2 = 894 by decide +kernel] at this
  have hdisj : ∀ k' : Fin 8,
      let rs := if k'.val = 0 then
        [tmaC1Shard k', epiTmp k' 1, epiTmp k' 2, epiTmp k' 3, epiTmp k' 4,
         tmaC2Shard k', tmaMapShard k', tmaPolicyShard k']
      else
        [epiTmp k' 0, tmaC1Shard k', epiTmp k' 2, epiTmp k' 3, epiTmp k' 4,
         epiTmp k' 5, tmaC2Shard k', tmaMapShard k', tmaPolicyShard k']
      rs.Nodup ∧ rs.all notEpiLive = true ∧
      Ref.refPcs.consPc (.fence k') + 1 + rs.length = Ref.refPcs.consPc (.tma k') := by
    decide +kernel
  have hstep : ∀ k' ∈ fenceToTmaSpec.rows, k' = k →
      ∃ t', execPath Prod L g (fenceToTmaSpec.tmpl k') (PTX.next t) = some t' ∧
        AtD L g { d0 with site := .tma k' } t' := by
    intro k' _ hk'; subst k'
    have ⟨hnd, hall, hpc_end⟩ := hdisj k
    have hc1 := bv_coord1 n hi.n k
    have hsh9 := bv_shl9 m hi.m
    have hsh8r := bv_shl8r ((g / L.block) % 2) (by omega)
    have hor54 := bv_or54 m hi.m (tidOf L g / 32 / 4) (by omega)
    have hadd2 := bv_add2 m hi.m (tidOf L g / 32 / 4) (by omega) ((g / L.block) % 2) (by omega)
    have hts : PTX.next t = ⟨Ref.refPcs.consPc (.fence k) + 1, toRegsOver [] t.regs, t.cf, 0, [],
        none⟩ :=
      state_toRegsOver (by simp [PTX.next, hat.1]) (by simp [PTX.next, hat.2.1, Site.sub])
        (by simp [PTX.next, hat.2.2.1]) (by simp [PTX.next, hat.2.2.2.1])
    have hne_all : ∀ r ∈ (if k.val = 0 then
          [tmaC1Shard k, epiTmp k 1, epiTmp k 2, epiTmp k 3, epiTmp k 4,
           tmaC2Shard k, tmaMapShard k, tmaPolicyShard k]
        else
          [epiTmp k 0, tmaC1Shard k, epiTmp k 2, epiTmp k 3, epiTmp k 4,
           epiTmp k 5, tmaC2Shard k, tmaMapShard k, tmaPolicyShard k]),
        notEpiLive r = true := List.all_eq_true.mp hall
    -- Evaluate the 8 or 9 instructions uniformly using `execPath_step` + `setReg`
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte] at hnd hall hpc_end hne_all
      have hnd' : ∀ i j : Fin 8, i ≠ j →
          ([tmaC1Shard k, epiTmp k 1, epiTmp k 2, epiTmp k 3, epiTmp k 4,
            tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].getD i.val 0) ≠
          ([tmaC1Shard k, epiTmp k 1, epiTmp k 2, epiTmp k 3, epiTmp k 4,
            tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].getD j.val 0) := by
        intro i j hij
        have h1 := List.nodup_iff_injective_getElem.mp hnd
        intro heq
        apply hij; apply Fin.ext
        have := @h1 ⟨i.val, by simp [i.isLt]⟩ ⟨j.val, by simp [j.isLt]⟩
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i.val < [tmaC1Shard k, epiTmp k 1, epiTmp k 2, epiTmp k 3,
            epiTmp k 4, tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].length by simp [i.isLt]),
          List.getElem?_eq_getElem (show j.val < [tmaC1Shard k, epiTmp k 1, epiTmp k 2, epiTmp k 3,
            epiTmp k 4, tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].length by simp [j.isLt]),
          Option.getD_some] at heq
        exact congrArg Fin.val (this heq)
      let c1v := b32 (256 * n)
      let c2v := b32 (512 * m + 128 * (tidOf L g / 32 / 4) + 256 * ((g / L.block) % 2))
      let mapv : Value := .ptr 64 true (.param "gemm_kernel_param_2") 0
      let polv := b64 1364590687093260288
      let m0 : List (Nat × Value) :=
        [(tmaPolicyShard k, polv), (tmaMapShard k, mapv), (tmaC2Shard k, c2v),
         (epiTmp k 4, b32 (512 * m + 128 * (tidOf L g / 32 / 4))),
         (epiTmp k 3, b32 (256 * ((g / L.block) % 2))),
         (epiTmp k 2, b32 ((g / L.block) % 2)),
         (epiTmp k 1, b32 (512 * m)),
         (tmaC1Shard k, c1v)]
      have hdisj_k : ∀ r ∈ [tmaC1Shard k, epiTmp k 1, epiTmp k 2, epiTmp k 3, epiTmp k 4,
          tmaC2Shard k, tmaMapShard k, tmaPolicyShard k],
          r ≠ 887 ∧ r ≠ 888 ∧ r ≠ 54 ∧ r ≠ 894 := fun r hr => by
        have h1 := hne_all r hr; unfold notEpiLive at h1; unfold notSetupReg at h1
        simp only [Bool.and_eq_true, bne_iff_ne] at h1
        exact ⟨h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.2.1.1.1.1.1.2,
          h1.1.1.1.1.1.1.1.1.1.2⟩
      have hev : execPath Prod L g (fenceToTmaSpec.tmpl k) (PTX.next t) =
          some ⟨Ref.refPcs.consPc (.tma k), toRegsOver m0 t.regs, t.cf, 0, [], none⟩ := by
        rw [hts]; simp only [fenceToTmaSpec, hk0, ↓reduceIte]
        have hpc8 : Ref.refPcs.consPc (.fence k) + 1 + 8 = Ref.refPcs.consPc (.tma k) := by
          simpa using hpc_end
        -- Step through all 8 instructions cleanly
        apply execPath_step rfl (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          simp [execInt, DType.width, readBits, readReg, toRegsOver, hn, b32, hc1.1,
            PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          simp [execInt, DType.width, readBits, readReg,
            Function.update_of_ne (Ne.symm (hdisj_k (tmaC1Shard k) (by simp)).1), hm, b32, hsh9,
            PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_move, execLocal_move (by rfl)]
          simp [execMove, readValue, readBits, hsr_rank, SReg.width, DType.width, Value.bytes,
            PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          simp [execInt, DType.width, readBits, readReg, truncBits_idem, hsh8r,
            PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          have h13 : epiTmp k 1 ≠ epiTmp k 3 := by
            simpa using hnd' ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
          have h12 : epiTmp k 1 ≠ epiTmp k 2 := by
            simpa using hnd' ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
          simp [execInt, DType.width, readBits, readReg,
            Function.update_of_ne h13, Function.update_of_ne h12,
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 3) (by simp)).2.2.1),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 2) (by simp)).2.2.1),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 1) (by simp)).2.2.1),
            Function.update_of_ne (Ne.symm (hdisj_k (tmaC1Shard k) (by simp)).2.2.1),
            h54, b32, hor54, PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          have h34 : epiTmp k 3 ≠ epiTmp k 4 := by
            simpa using hnd' ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
          simp [execInt, DType.width, readValue, readBits, readReg,
            Function.update_of_ne h34, hadd2, PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_addr, execLocal_cvta (by rfl)]
          simp [execCvta, readValue, readReg,
            Function.update_of_ne (Ne.symm (hdisj_k (tmaC2Shard k) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 4) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 3) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 2) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 1) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (tmaC1Shard k) (by simp)).2.2.2),
            h894, PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_move, execLocal_move (by rfl)]
          simp [execMove, readValue, readBits, DType.width, Value.bytes, PTX.next, setReg]; rfl))
        refine congrArg some (tstate_mk_eq (by omega) ?_)
        have htrunc_r : truncBits 32 (BitVec.ofNat 64 ((g / L.block) % 2)) =
            BitVec.ofNat 64 ((g / L.block) % 2) := trunc32_ofNat_lt (by omega)
        have htrunc_p : truncBits 64 1364590687093260288#64 =
            BitVec.ofNat 64 1364590687093260288 := by decide
        rw [htrunc_r, htrunc_p]
        change Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (toRegsOver [] t.regs)
            (tmaC1Shard k) (some c1v))
            (epiTmp k 1) (some (b32 (512 * m))))
            (epiTmp k 2) (some (b32 ((g / L.block) % 2))))
            (epiTmp k 3) (some (b32 (256 * ((g / L.block) % 2)))))
            (epiTmp k 4) (some (b32 (512 * m + 128 * (tidOf L g / 32 / 4)))))
            (tmaC2Shard k) (some c2v))
            (tmaMapShard k) (some mapv))
            (tmaPolicyShard k) (some polv) = toRegsOver m0 t.regs
        repeat rw [update_toRegsOver]
      have hall_m0 : (m0.map Prod.fst).all notEpiLive = true := by
        simp only [m0, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true]
        exact ⟨hne_all _ (by simp), hne_all _ (by simp), hne_all _ (by simp),
          hne_all _ (by simp), hne_all _ (by simp), hne_all _ (by simp),
          hne_all _ (by simp), hne_all _ (by simp)⟩
      refine ⟨_, hev, rfl, rfl, rfl, rfl,
        baseRegs_frame hat.2.2.2.2.1 (List.all_eq_true.mpr fun r hr => by
          have h1 := List.all_eq_true.mp hall_m0 r hr; unfold notEpiLive at h1
          simp only [Bool.and_eq_true] at h1 ⊢
          exact h1.1.1.1.1.1.1.1.1.1),
        setupRegs_frame hat.2.2.2.2.2.1 (List.all_eq_true.mpr fun r hr => by
          have h1 := List.all_eq_true.mp hall_m0 r hr; unfold notEpiLive at h1
          simp only [Bool.and_eq_true] at h1; exact h1.1.1.1.1.1.1.1.1.2),
        loopRegs_frame hat.2.2.2.2.2.2.1 (List.all_eq_true.mpr fun r hr => by
          have h1 := List.all_eq_true.mp hall_m0 r hr; unfold notEpiLive at h1
          simp only [Bool.and_eq_true] at h1 ⊢
          exact ⟨⟨⟨⟨⟨⟨h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2⟩, h1.1.1.1.1.1.2⟩,
            h1.1.1.1.1.2⟩, h1.1.1.1.2⟩, h1.1.1.2⟩, h1.1.2⟩)
          rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl),
        packedPrefix_frame hat.2.2.2.2.2.2.2 (List.all_eq_true.mpr fun r hr => by
          have h1 := List.all_eq_true.mp hall_m0 r hr; unfold notEpiLive at h1
          simp only [Bool.and_eq_true] at h1; exact h1.2), ?_⟩
      have hne_get : ∀ i j : Fin 8, i ≠ j →
          ([tmaC1Shard k, epiTmp k 1, epiTmp k 2, epiTmp k 3, epiTmp k 4,
            tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].getD i.val 0) ≠
          ([tmaC1Shard k, epiTmp k 1, epiTmp k 2, epiTmp k 3, epiTmp k 4,
            tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].getD j.val 0) := hnd'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [rTmaMap_shard k]
        have h67 : tmaMapShard k ≠ tmaPolicyShard k := by
          simpa using hne_get ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)
        simp [m0, toRegsOver, h67, mapv]
      · rw [rTmaC1_shard k]
        have h01 : tmaC1Shard k ≠ epiTmp k 1 := by
          simpa using hne_get ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        have h02 : tmaC1Shard k ≠ epiTmp k 2 := by
          simpa using hne_get ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
        have h03 : tmaC1Shard k ≠ epiTmp k 3 := by
          simpa using hne_get ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
        have h04 : tmaC1Shard k ≠ epiTmp k 4 := by
          simpa using hne_get ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
        have h05 : tmaC1Shard k ≠ tmaC2Shard k := by
          simpa using hne_get ⟨0, by decide⟩ ⟨5, by decide⟩ (by decide)
        have h06 : tmaC1Shard k ≠ tmaMapShard k := by
          simpa using hne_get ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide)
        have h07 : tmaC1Shard k ≠ tmaPolicyShard k := by
          simpa using hne_get ⟨0, by decide⟩ ⟨7, by decide⟩ (by decide)
        simp [m0, toRegsOver, d0, hk0, c1v, h01, h02, h03, h04, h05, h06, h07]
      · rw [rTmaC2_shard k]
        have h56 : tmaC2Shard k ≠ tmaMapShard k := by
          simpa using hne_get ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide)
        have h57 : tmaC2Shard k ≠ tmaPolicyShard k := by
          simpa using hne_get ⟨5, by decide⟩ ⟨7, by decide⟩ (by decide)
        simp [m0, toRegsOver, d0, c2v, h56, h57]
      · rw [rTmaPolicy_shard k]; simp [m0, toRegsOver, polv]
    · simp only [hk0, ↓reduceIte] at hnd hall hpc_end hne_all
      have hnd' : ∀ i j : Fin 9, i ≠ j →
          ([epiTmp k 0, tmaC1Shard k, epiTmp k 2, epiTmp k 3, epiTmp k 4,
            epiTmp k 5, tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].getD i.val 0) ≠
          ([epiTmp k 0, tmaC1Shard k, epiTmp k 2, epiTmp k 3, epiTmp k 4,
            epiTmp k 5, tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].getD j.val 0) := by
        intro i j hij
        have h1 := List.nodup_iff_injective_getElem.mp hnd
        intro heq
        apply hij; apply Fin.ext
        have := @h1 ⟨i.val, by simp [i.isLt]⟩ ⟨j.val, by simp [j.isLt]⟩
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i.val < [epiTmp k 0, tmaC1Shard k, epiTmp k 2, epiTmp k 3,
            epiTmp k 4, epiTmp k 5, tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].length by
              simp [i.isLt]),
          List.getElem?_eq_getElem (show j.val < [epiTmp k 0, tmaC1Shard k, epiTmp k 2, epiTmp k 3,
            epiTmp k 4, epiTmp k 5, tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].length by
              simp [j.isLt]),
          Option.getD_some] at heq
        exact congrArg Fin.val (this heq)
      let c1v := b32 (256 * n + 32 * k.val)
      let c2v := b32 (512 * m + 128 * (tidOf L g / 32 / 4) + 256 * ((g / L.block) % 2))
      let mapv : Value := .ptr 64 true (.param "gemm_kernel_param_2") 0
      let polv := b64 1364590687093260288
      let m0 : List (Nat × Value) :=
        [(tmaPolicyShard k, polv), (tmaMapShard k, mapv), (tmaC2Shard k, c2v),
         (epiTmp k 5, b32 (512 * m + 128 * (tidOf L g / 32 / 4))),
         (epiTmp k 4, b32 (256 * ((g / L.block) % 2))),
         (epiTmp k 3, b32 ((g / L.block) % 2)),
         (epiTmp k 2, b32 (512 * m)),
         (tmaC1Shard k, c1v),
         (epiTmp k 0, b32 (256 * n))]
      have hdisj_k : ∀ r ∈ [epiTmp k 0, tmaC1Shard k, epiTmp k 2, epiTmp k 3, epiTmp k 4,
          epiTmp k 5, tmaC2Shard k, tmaMapShard k, tmaPolicyShard k],
          r ≠ 887 ∧ r ≠ 888 ∧ r ≠ 54 ∧ r ≠ 894 := fun r hr => by
        have h1 := hne_all r hr; unfold notEpiLive at h1; unfold notSetupReg at h1
        simp only [Bool.and_eq_true, bne_iff_ne] at h1
        exact ⟨h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.1.1.2.1.1.1.1.1.2,
          h1.1.1.1.1.1.1.1.1.1.2⟩
      have hev : execPath Prod L g (fenceToTmaSpec.tmpl k) (PTX.next t) =
          some ⟨Ref.refPcs.consPc (.tma k), toRegsOver m0 t.regs, t.cf, 0, [], none⟩ := by
        rw [hts]; simp only [fenceToTmaSpec, hk0, ↓reduceIte]
        have hpc9 : Ref.refPcs.consPc (.fence k) + 1 + 9 = Ref.refPcs.consPc (.tma k) := by
          simpa using hpc_end
        apply execPath_step rfl (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          simp [execInt, DType.width, readBits, readReg, toRegsOver, hn, b32, hc1.1,
            PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          simp [execInt, DType.width, readBits, readReg, hc1.2 hk0, PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          simp [execInt, DType.width, readBits, readReg,
            Function.update_of_ne (Ne.symm (hdisj_k (tmaC1Shard k) (by simp)).1),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 0) (by simp)).1),
            hm, b32, hsh9, PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_move, execLocal_move (by rfl)]
          simp [execMove, readValue, readBits, hsr_rank, SReg.width, DType.width, Value.bytes,
            PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          simp [execInt, DType.width, readBits, readReg, truncBits_idem, hsh8r,
            PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          have h24 : epiTmp k 2 ≠ epiTmp k 4 := by
            simpa using hnd' ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide)
          have h23 : epiTmp k 2 ≠ epiTmp k 3 := by
            simpa using hnd' ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
          simp [execInt, DType.width, readBits, readReg,
            Function.update_of_ne h24, Function.update_of_ne h23,
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 4) (by simp)).2.2.1),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 3) (by simp)).2.2.1),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 2) (by simp)).2.2.1),
            Function.update_of_ne (Ne.symm (hdisj_k (tmaC1Shard k) (by simp)).2.2.1),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 0) (by simp)).2.2.1),
            h54, b32, hor54, PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_int, execLocal_int (by rfl)]
          have h45 : epiTmp k 4 ≠ epiTmp k 5 := by
            simpa using hnd' ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
          simp [execInt, DType.width, readValue, readBits, readReg,
            Function.update_of_ne h45, hadd2, PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_addr, execLocal_cvta (by rfl)]
          simp [execCvta, readValue, readReg,
            Function.update_of_ne (Ne.symm (hdisj_k (tmaC2Shard k) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 5) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 4) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 3) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 2) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (tmaC1Shard k) (by simp)).2.2.2),
            Function.update_of_ne (Ne.symm (hdisj_k (epiTmp k 0) (by simp)).2.2.2),
            h894, PTX.next, setReg]; rfl))
        apply execPath_step (by dsimp only) (execInstr_unguarded rfl rfl (by
          rw [execLocalA_prod_move, execLocal_move (by rfl)]
          simp [execMove, readValue, readBits, DType.width, Value.bytes, PTX.next, setReg]; rfl))
        refine congrArg some (tstate_mk_eq (by omega) ?_)
        have htrunc_r : truncBits 32 (BitVec.ofNat 64 ((g / L.block) % 2)) =
            BitVec.ofNat 64 ((g / L.block) % 2) := trunc32_ofNat_lt (by omega)
        have htrunc_p : truncBits 64 1364590687093260288#64 =
            BitVec.ofNat 64 1364590687093260288 := by decide
        rw [htrunc_r, htrunc_p]
        change Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (toRegsOver [] t.regs)
            (epiTmp k 0) (some (b32 (256 * n))))
            (tmaC1Shard k) (some c1v))
            (epiTmp k 2) (some (b32 (512 * m))))
            (epiTmp k 3) (some (b32 ((g / L.block) % 2))))
            (epiTmp k 4) (some (b32 (256 * ((g / L.block) % 2)))))
            (epiTmp k 5) (some (b32 (512 * m + 128 * (tidOf L g / 32 / 4)))))
            (tmaC2Shard k) (some c2v))
            (tmaMapShard k) (some mapv))
            (tmaPolicyShard k) (some polv) = toRegsOver m0 t.regs
        repeat rw [update_toRegsOver]
      have hall_m0 : (m0.map Prod.fst).all notEpiLive = true := by
        simp only [m0, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true]
        exact ⟨hne_all _ (by simp), hne_all _ (by simp), hne_all _ (by simp),
          hne_all _ (by simp), hne_all _ (by simp), hne_all _ (by simp),
          hne_all _ (by simp), hne_all _ (by simp), hne_all _ (by simp)⟩
      refine ⟨_, hev, rfl, rfl, rfl, rfl,
        baseRegs_frame hat.2.2.2.2.1 (List.all_eq_true.mpr fun r hr => by
          have h1 := List.all_eq_true.mp hall_m0 r hr; unfold notEpiLive at h1
          simp only [Bool.and_eq_true] at h1 ⊢
          exact h1.1.1.1.1.1.1.1.1.1),
        setupRegs_frame hat.2.2.2.2.2.1 (List.all_eq_true.mpr fun r hr => by
          have h1 := List.all_eq_true.mp hall_m0 r hr; unfold notEpiLive at h1
          simp only [Bool.and_eq_true] at h1; exact h1.1.1.1.1.1.1.1.1.2),
        loopRegs_frame hat.2.2.2.2.2.2.1 (List.all_eq_true.mpr fun r hr => by
          have h1 := List.all_eq_true.mp hall_m0 r hr; unfold notEpiLive at h1
          simp only [Bool.and_eq_true] at h1 ⊢
          exact ⟨⟨⟨⟨⟨⟨h1.1.1.1.1.1.1.1.2, h1.1.1.1.1.1.1.2⟩, h1.1.1.1.1.1.2⟩,
            h1.1.1.1.1.2⟩, h1.1.1.1.2⟩, h1.1.1.2⟩, h1.1.2⟩)
          rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl),
        packedPrefix_frame hat.2.2.2.2.2.2.2 (List.all_eq_true.mpr fun r hr => by
          have h1 := List.all_eq_true.mp hall_m0 r hr; unfold notEpiLive at h1
          simp only [Bool.and_eq_true] at h1; exact h1.2), ?_⟩
      have hne_get : ∀ i j : Fin 9, i ≠ j →
          ([epiTmp k 0, tmaC1Shard k, epiTmp k 2, epiTmp k 3, epiTmp k 4,
            epiTmp k 5, tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].getD i.val 0) ≠
          ([epiTmp k 0, tmaC1Shard k, epiTmp k 2, epiTmp k 3, epiTmp k 4,
            epiTmp k 5, tmaC2Shard k, tmaMapShard k, tmaPolicyShard k].getD j.val 0) := hnd'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [rTmaMap_shard k]
        have h78 : tmaMapShard k ≠ tmaPolicyShard k := by
          simpa using hne_get ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
        simp [m0, toRegsOver, h78, mapv]
      · rw [rTmaC1_shard k]
        have h12 : tmaC1Shard k ≠ epiTmp k 2 := by
          simpa using hne_get ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
        have h13 : tmaC1Shard k ≠ epiTmp k 3 := by
          simpa using hne_get ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
        have h14 : tmaC1Shard k ≠ epiTmp k 4 := by
          simpa using hne_get ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide)
        have h15 : tmaC1Shard k ≠ epiTmp k 5 := by
          simpa using hne_get ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide)
        have h16 : tmaC1Shard k ≠ tmaC2Shard k := by
          simpa using hne_get ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
        have h17 : tmaC1Shard k ≠ tmaMapShard k := by
          simpa using hne_get ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide)
        have h18 : tmaC1Shard k ≠ tmaPolicyShard k := by
          simpa using hne_get ⟨1, by decide⟩ ⟨8, by decide⟩ (by decide)
        simp [m0, toRegsOver, d0, c1v, h12, h13, h14, h15, h16, h17, h18]
      · rw [rTmaC2_shard k]
        have h67 : tmaC2Shard k ≠ tmaMapShard k := by
          simpa using hne_get ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide)
        have h68 : tmaC2Shard k ≠ tmaPolicyShard k := by
          simpa using hne_get ⟨6, by decide⟩ ⟨8, by decide⟩ (by decide)
        simp [m0, toRegsOver, d0, c2v, h67, h68]
      · rw [rTmaPolicy_shard k]; simp [m0, toRegsOver, polv]
  obtain ⟨t', hrun, hat'⟩ :=
    unroll_runPath_sound fenceToTmaSpec_ok hstep (List.mem_finRange k) rfl
  exact .inl (.inr ⟨{ d0 with site := .tma k }, t', by simp [next, d0],
    run_rtg hrun, hat', ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

/-- Parametric `tma k` step lemma via `UnrollSpec` + `unroll_runPath_sound` (ZERO `fin_cases`!). -/
theorem step_tma [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (k : Fin 8) (hpre : Pre P L mem0)
    (htid : tidOf L g < 256) (hs : d.site = .tma k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_tma k hpre hi htid rfl hat hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  let d0 : D := ⟨.tma k, m, n, m', n', cp, ap, resp, x, acc, base⟩
  obtain ⟨t', hrtg, hat'⟩ := run_postTma (d := d0) (t := PTX.next t) k htid hi
    (by simp [PTX.next, hat.1]) (by simp [PTX.next, hat.2.1, Site.sub])
    (by simp [PTX.next, hat.2.2.1]) (by simp [PTX.next, hat.2.2.2.1])
    hat.2.2.2.2.1 hat.2.2.2.2.2.1 hat.2.2.2.2.2.2.1 hat.2.2.2.2.2.2.2.1 rfl
  exact .inl (.inr ⟨{ d0 with site := .commit k }, t', by simp [next, d0],
    hrtg, hat', ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

/-- **Parametric `commit k` step lemma (`k < 7` → `drain (k+1)`; `k = 7` → `finalDrain` or
`clcWait`).** -/
theorem step_commit [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (k : Fin 8) (hpre : Pre P L mem0)
    (htid : tidOf L g < 256) (hs : d.site = .commit k) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_commit k hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  by_cases hk : k.val + 1 < 8
  · have hpc : Ref.refPcs.consPc (.drain ⟨k.val + 1, hk⟩) =
        Ref.refPcs.consPc (.commit k) + 1 := by
      have h := all_epiSlices_ok k; unfold checkEpiSlice at h
      simp only [Bool.and_eq_true, hk, ↓reduceDIte, decide_eq_true_eq] at h; exact h.2.1
    have hpred := hat.2.2.2.2.2.2.2.2
    simp only [hk, ↓reduceDIte] at hpred
    exact .inl (.inr ⟨⟨.drain ⟨k.val + 1, hk⟩, m, n, m', n', cp, ap, resp, x, acc, base⟩,
      PTX.next t, by simp [next, hk], .refl,
      ⟨by simp [PTX.next, hat.1, hpc], by simp [PTX.next, hat.2.1, Site.sub],
       by simp [PTX.next, hat.2.2.1], by simp [PTX.next, hat.2.2.2.1],
       hat.2.2.2.2.1, hat.2.2.2.2.2.1, hat.2.2.2.2.2.2.1, hpred, hat.2.2.2.2.2.2.2.1⟩,
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)
  · have hk7 : k = ⟨7, by decide⟩ := Fin.ext (by have := k.isLt; dsimp at hk ⊢; omega)
    subst hk7
    let d0 : D := ⟨.commit ⟨7, by decide⟩, m, n, m', n', cp, ap, resp, x, acc, base⟩
    have hbase := hpre.sharedRange; unfold sharedBytes at hbase
    have hts : PTX.next t = ⟨1081, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
      state_toRegsOver (by simp [PTX.next, hat.1, Ref.refPcs])
        (by simp [PTX.next, hat.2.1, Site.sub]) (by simp [PTX.next, hat.2.2.1])
        (by simp [PTX.next, hat.2.2.2.1])
    have hcp : t.regs 889 = some (b32 cp) := by
      have := hat.2.2.2.2.2.2.1.2.2.1; rwa [show rCp = 889 by decide +kernel] at this
    have hap : t.regs 890 = some (b32 ap) := by
      have := hat.2.2.2.2.2.2.1.2.2.2.1; rwa [show rAp = 890 by decide +kernel] at this
    have hm' : t.regs 892 = some (b32 m') := by
      have := (hat.2.2.2.2.2.2.1.2.2.2.2 rfl).1; rwa [show rM' = 892 by decide +kernel] at this
    have hn' : t.regs 891 = some (b32 n') := by
      have := (hat.2.2.2.2.2.2.1.2.2.2.2 rfl).2.1; rwa [show rN' = 891 by decide +kernel] at this
    have hp19 : t.regs 19 = some (.pred (decide (x ≠ Loader.none32))) := by
      have := hat.2.2.2.2.2.2.2.2
      simp only [show ¬(7 + 1 < 8) by decide, ↓reduceDIte] at this
      rwa [rLoopPred_eq] at this
    have hxor : ∀ p < 2, truncBits 32 (BitVec.ofNat 64 p) ^^^ truncBits 32 (BitVec.ofInt 64 1) =
        BitVec.ofNat 64 (1 - p) := by decide +kernel
    by_cases hxn : x = Loader.none32
    · have hbr : decide (x ≠ Loader.none32) = false := by simp [hxn]
      have hev : ∃ t', execPath Prod L g Cert.Paths4.path_entry_246 (PTX.next t) = some t' ∧
          AtD L g { d0 with site := .finalDrain } t' := by
        apply Exists.intro
        refine ⟨?_, ?_⟩
        · rw [hts]; dsimp only [Cert.Paths4.path_entry_246]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hap, hxor ap hi.ap]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hcp, hxor cp hi.cp]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hm']
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hn']
          apply execPath_step rfl (execInstr_guarded_skip rfl
            (by simp only [PTX.V5.Tactics.reduceToRegsOver, hp19, hbr]))
          rfl
        · exact ⟨rfl, rfl, rfl, rfl,
            baseRegs_frame hat.2.2.2.2.1 (by simp only [List.map_cons, List.map_nil]; decide),
            trivial⟩
      obtain ⟨t', hev, hat'⟩ := hev
      exact .inl (.inr ⟨{ d0 with site := .finalDrain }, t', by simp [next, hxn, d0],
        run_rtg (runPath_generic Cert.Paths4.path_entry_246_ok hev), hat',
        ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)
    · have hbr : decide (x ≠ Loader.none32) = true := by simp [hxn]
      have hlead : t.regs 53 = some (b32 ((tidOf L g / 32 % 4) ||| (tidOf L g % 32))) := by
        have := hat.2.2.2.2.2.1.1; rwa [show rLead = 53 by decide +kernel] at this
      let d' : D := { d0 with site := .clcWait, m := m', n := n', cp := 1 - cp, ap := 1 - ap }
      have hev : ∃ t',
          execPath Prod L g (Cert.Paths4.path_entry_246 ++ Cert.Paths4.path_entry_192)
          (PTX.next t) = some t' ∧ AtD L g d' t' := by
        apply Exists.intro
        refine ⟨?_, ?_⟩
        · rw [hts]
          dsimp only [Cert.Paths4.path_entry_246, Cert.Paths4.path_entry_192,
            List.cons_append, List.nil_append]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hap, hxor ap hi.ap]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hcp, hxor cp hi.cp]
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hm']
          pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hn']
          apply execPath_step rfl (execInstr_guarded_take rfl
            (by simp only [PTX.V5.Tactics.reduceToRegsOver, hp19, hbr]; rfl) rfl
            (by rw [execLocalA_prod_bra, execLocal_bra]; rfl))
          pcc_run [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
            execLocalA_prod_addr, hlead, Nat.add_zero]
        · refine ⟨rfl, rfl, rfl, rfl,
            baseRegs_frame hat.2.2.2.2.1 (by simp only [List.map_cons, List.map_nil]; decide),
            setupRegs_frame hat.2.2.2.2.2.1 (by simp only [List.map_cons, List.map_nil]; decide),
            ?_, ?_, ?_, ?_⟩
          · refine ⟨?_, ?_, ?_, ?_, fun h => by simp [d', D.afterBar] at h⟩
            · rw [show rM = 887 by decide +kernel]
              simp only [PTX.V5.Tactics.reduceToRegsOver, d', b32]
            · rw [show rN = 888 by decide +kernel]
              simp only [PTX.V5.Tactics.reduceToRegsOver, d', b32]
            · rw [show rCp = 889 by decide +kernel]
              simp only [PTX.V5.Tactics.reduceToRegsOver, d', b32]
            · rw [show rAp = 890 by decide +kernel]
              simp only [PTX.V5.Tactics.reduceToRegsOver, d', b32]
          · rw [show rClcWaitAddr = 140 by decide +kernel]
            simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
            have h104 : truncBits 32 (truncBits 32 (BitVec.ofNat 64 L.sharedBase) +
                truncBits 32 (BitVec.ofInt 64 104)) = BitVec.ofNat 64 (L.sharedBase + 104) := by
              rw [trunc32_ofNat_lt (by omega),
                show truncBits 32 (BitVec.ofInt 64 104) = BitVec.ofNat 64 104 by decide]
              have h1 : BitVec.ofNat 64 L.sharedBase + BitVec.ofNat 64 104 =
                  BitVec.ofNat 64 (L.sharedBase + 104) := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [h1, trunc32_ofNat_lt (by omega)]
            exact congrArg some (congrArg (Value.bits 32) h104)
          · rw [show rSharedBase = 146 by decide +kernel]
            simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
            exact congrArg some (congrArg (Value.bits 32) (trunc32_ofNat_lt (by omega)))
          · rw [show rLeadPred0 = 8 by decide +kernel]
            simp only [PTX.V5.Tactics.reduceToRegsOver]
            exact congrArg (some ∘ Value.pred) (bv_lead_ne_int (tidOf L g) htid)
      obtain ⟨t', hev, hat'⟩ := hev
      exact .inl (.inr ⟨d', t', by simp [next, hxn, d', d0],
        run_rtg (runPath_generic (checkCodeTable_append Cert.Paths4.path_entry_246_ok
          Cert.Paths4.path_entry_192_ok) hev),
        hat', ⟨hi.m', hi.n', hi.m', hi.n', by dsimp [d']; have := hi.cp; omega,
          by dsimp [d']; have := hi.ap; omega, hi.x⟩⟩)

/-! ## Step lemmas for Exit sites (`finalDrain` .. `exit`) -/

theorem step_finalDrain [CodeParams] {L : Launch} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr} (htid : tidOf L g < 256) (hs : d.site = .finalDrain) (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_finalDrain hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  have hts : PTX.next t = ⟨1087, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
    state_toRegsOver (by simp [PTX.next, hat.1, Ref.refPcs])
      (by simp [PTX.next, hat.2.1, Site.sub]) (by simp [PTX.next, hat.2.2.1])
      (by simp [PTX.next, hat.2.2.2.1])
  have hw : t.regs 48 = some (b32 (tidOf L g / 32)) := by
    have := hat.2.2.2.2.1.2.1; rwa [show rWarp = 48 by decide +kernel] at this
  let d' : D := ⟨.exitArrive, m, n, m', n', cp, ap, resp, x, acc, base⟩
  have hev : ∃ t', execPath Prod L g Cert.Paths4.path_entry_247 (PTX.next t) = some t' ∧
      AtD L g d' t' := by
    apply Exists.intro
    refine ⟨?_, ?_⟩
    · rw [hts]; dsimp only [Cert.Paths4.path_entry_247]
      pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
        execLocalA_prod_addr, hw]
      rfl
    · refine ⟨rfl, rfl, rfl, rfl,
        baseRegs_frame hat.2.2.2.2.1 (by simp only [List.map_cons, List.map_nil]; decide), ?_⟩
      dsimp only [SiteRegs, d']; rw [rWarpNz_eq]
      simp only [PTX.V5.Tactics.reduceToRegsOver]
      exact congrArg (some ∘ Value.pred) (bv_warp_ne_int (tidOf L g) htid)
  obtain ⟨t', hev, hat'⟩ := hev
  exact .inl (.inr ⟨d', t', by simp [next, d'],
    run_rtg (runPath_generic Cert.Paths4.path_entry_247_ok hev), hat',
    ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

theorem step_exitArrive [CodeParams] {L : Launch} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hs : d.site = .exitArrive) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_exitArrive hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  exact .inl (.inr ⟨⟨.exitWait, m, n, m', n', cp, ap, resp, x, acc, base⟩, PTX.next t,
    by simp [next], .refl,
    ⟨by simp [PTX.next, hat.1, Ref.refPcs],
     by simp [PTX.next, hat.2.1, Site.sub], by simp [PTX.next, hat.2.2.1],
     by simp [PTX.next, hat.2.2.2.1], hat.2.2.2.2.1, hat.2.2.2.2.2⟩,
    ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

theorem step_exitWait [CodeParams] {L : Launch} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hs : d.site = .exitWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_exitWait hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  have hts : PTX.next t = ⟨1090, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
    state_toRegsOver (by simp [PTX.next, hat.1, Ref.refPcs])
      (by simp [PTX.next, hat.2.1, Site.sub]) (by simp [PTX.next, hat.2.2.1])
      (by simp [PTX.next, hat.2.2.2.1])
  have h42 : t.regs 42 = some (.pred (decide (tidOf L g / 32 ≠ 0))) := by
    have := hat.2.2.2.2.2; dsimp only [SiteRegs] at this; rwa [rWarpNz_eq] at this
  by_cases hw0 : tidOf L g / 32 = 0
  · have hbr : decide (tidOf L g / 32 ≠ 0) = false := by simp [hw0]
    have hev : ∃ t', execPath Prod L g Cert.Paths4.path_entry_248 (PTX.next t) = some t' ∧
        AtD L g ⟨.relinquish, m, n, m', n', cp, ap, resp, x, acc, base⟩ t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [hts]; dsimp only [Cert.Paths4.path_entry_248]
        apply execPath_step rfl (execInstr_guarded_skip rfl
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, h42, hbr]))
        rfl
      · exact ⟨rfl, rfl, rfl, rfl, baseRegs_frame hat.2.2.2.2.1 (by decide), trivial⟩
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨⟨.relinquish, m, n, m', n', cp, ap, resp, x, acc, base⟩, t',
      by simp [next, hw0], run_rtg (runPath_generic Cert.Paths4.path_entry_248_ok hev), hat',
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)
  · have hbr : decide (tidOf L g / 32 ≠ 0) = true := by simp [hw0]
    have hev : ∃ t', execPath Prod L g Cert.Paths4.path_entry_248 (PTX.next t) = some t' ∧
        AtD L g ⟨.exit, m, n, m', n', cp, ap, resp, x, acc, base⟩ t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [hts]; dsimp only [Cert.Paths4.path_entry_248]
        apply execPath_step rfl (execInstr_guarded_take rfl
          (by simp only [PTX.V5.Tactics.reduceToRegsOver, h42, hbr]; rfl) rfl
          (by rw [execLocalA_prod_bra, execLocal_bra]; rfl))
        rfl
      · exact ⟨rfl, rfl, rfl, rfl, baseRegs_frame hat.2.2.2.2.1 (by decide), trivial⟩
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨⟨.exit, m, n, m', n', cp, ap, resp, x, acc, base⟩, t',
      by simp [next, hw0], run_rtg (runPath_generic Cert.Paths4.path_entry_248_ok hev), hat',
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

theorem step_relinquish [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .relinquish)
    (hi : Inv d) (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_relinquish hpre hc] at hf
  obtain ⟨rfl, hu⟩ := hf; cases hu
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hts : PTX.next t = ⟨1092, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
    state_toRegsOver (by simp [PTX.next, hat.1, Ref.refPcs])
      (by simp [PTX.next, hat.2.1, Site.sub]) (by simp [PTX.next, hat.2.2.1])
      (by simp [PTX.next, hat.2.2.2.1])
  have hev : ∃ t', execPath Prod L g Cert.Paths4.path_entry_249 (PTX.next t) = some t' ∧
      AtD L g ⟨.ldBase, m, n, m', n', cp, ap, resp, x, acc, base⟩ t' := by
    apply Exists.intro
    refine ⟨?_, ?_⟩
    · rw [hts]; dsimp only [Cert.Paths4.path_entry_249]
      pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
        execLocalA_prod_addr, Nat.add_zero]
      rfl
    · refine ⟨rfl, rfl, rfl, rfl,
        baseRegs_frame hat.2.2.2.2.1 (by simp only [List.map_cons, List.map_nil]; decide), ?_⟩
      dsimp only [SiteRegs]; rw [rBaseAddr_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
      exact congrArg some (congrArg (Value.bits 32) (trunc32_ofNat_lt (by omega)))
  obtain ⟨t', hev, hat'⟩ := hev
  exact .inl (.inr ⟨⟨.ldBase, m, n, m', n', cp, ap, resp, x, acc, base⟩, t', by simp [next],
    run_rtg (runPath_generic Cert.Paths4.path_entry_249_ok hev), hat',
    ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

theorem step_ldBase [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .ldBase)
    (hi : Inv d) (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  rw [tmpl_ldBase_exact hpre rfl hat hc] at hf
  obtain ⟨bs, _, rfl, hu⟩ := hf; cases hu
  cases hreb : rebuild 3 bs with
  | error f =>
    have hfault : (afterLoad t [Cert.Regs.reg_load_4_dst] bs).fault = some f := by
      simp [afterLoad, hat.2.1, hreb]
    exact .inr ⟨by simp [next, hreb], Machine.dead_of_ub (f := f) (by simp [out, hfault])⟩
  | ok v =>
    set t1 := PTX.next (setReg t Cert.Regs.reg_load_4_dst v) with ht1
    have hal : afterLoad t [Cert.Regs.reg_load_4_dst] bs = t1 := by
      simp [afterLoad, hat.2.1, Site.sub, hat.2.2.1, hreb, ht1, PTX.next, setRegs, setReg]
    rw [hal]
    have ht1s : t1 = ⟨1094, toRegsOver [] t1.regs, t1.cf, 0, [], none⟩ :=
      state_toRegsOver (by simp [ht1, PTX.next, setReg, hat.1, Ref.refPcs])
        (by simp [ht1, PTX.next, setReg, hat.2.1, Site.sub])
        (by simp [ht1, PTX.next, setReg, hat.2.2.1])
        (by simp [ht1, PTX.next, setReg, hat.2.2.2.1])
    have hbase1 : BaseRegs L g t1 := baseRegs_next (baseRegs_setReg hat.2.2.2.2.1 (by decide))
    have hev : ∃ t', execPath Prod L g Cert.Paths4.path_entry_250 t1 = some t' ∧
        AtD L g ⟨.dealloc, m, n, m', n', cp, ap, resp, x, acc, v⟩ t' := by
      apply Exists.intro
      refine ⟨?_, ?_⟩
      · rw [ht1s]; dsimp only [Cert.Paths4.path_entry_250]
        pcc_step [execLocalA_prod_int, execLocalA_prod_move, execLocalA_prod_bra,
          execLocalA_prod_addr]
        rfl
      · refine ⟨rfl, rfl, rfl, rfl,
          baseRegs_frame hbase1 (by simp only [List.map_cons, List.map_nil]; decide), ?_, ?_⟩
        · rw [rBaseVal_eq]; simp [ht1, PTX.next, setReg]
        · rw [rDeallocCols_eq]; simp only [PTX.V5.Tactics.reduceToRegsOver, b32]
          exact congrArg some (congrArg (Value.bits 32) (by decide))
    obtain ⟨t', hev, hat'⟩ := hev
    exact .inl (.inr ⟨⟨.dealloc, m, n, m', n', cp, ap, resp, x, acc, v⟩, t',
      by simp [next, hreb],
      run_rtg (runPath_generic Cert.Paths4.path_entry_250_ok hev), hat',
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

theorem step_dealloc [CodeParams] {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .dealloc)
    (hi : Inv d) (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hi hat hc hf ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_39)
  have hnc : t.regs Cert.Regs.reg_tc_39_src1 = some (b32 512) := by
    rw [← rDeallocCols_eq]; exact hat.2.2.2.2.2.2
  cases hr : readBits L g t 32 (.reg Cert.Regs.reg_tc_39_val) with
  | error f =>
    simp [eventTmpl, tcTmpl, Cert.Shard4.instr_tc_39,
      show L.block % 32 = 0 by rw [hpre.block],
      hr, bind, Except.bind, ofExec, Fires] at hf
  | ok bv =>
    have hn : readBits L g t 32 (.reg Cert.Regs.reg_tc_39_src1) = .ok (BitVec.ofNat 64 512) := by
      simp [readBits, readReg, hnc, b32, trunc32_ofNat_lt (n := 512) (by decide),
        bind, Except.bind, pure, Except.pure]
    have h512 : (BitVec.ofNat 64 512).toNat = 512 := by decide
    rw [tmpl_tc_dealloc (A := Prod) hc Cert.Shard4.code_tc_39 (by rw [hpre.block])
      hr hn (by rw [h512]; decide)] at hf
    obtain ⟨rfl, hu⟩ := hf; cases hu
    exact .inl (.inr ⟨⟨.exit, m, n, m', n', cp, ap, resp, x, acc, base⟩, PTX.next t,
      by simp [next], .refl,
      ⟨by simp [PTX.next, hat.1, Ref.refPcs],
       by simp [PTX.next, hat.2.1, Site.sub], by simp [PTX.next, hat.2.2.1],
       by simp [PTX.next, hat.2.2.2.1], hat.2.2.2.2.1, trivial⟩,
      ⟨hi.m, hi.n, hi.m', hi.n', hi.cp, hi.ap, hi.x⟩⟩)

theorem step_exit [CodeParams] {L : Launch} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hs : d.site = .exit) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hc hf ⊢; subst hs
  exact (site_ret_succ hc Cert.Shard4.code_exit_0 hf).elim

/-! ## Master Consumer step theorem (`step_cons`) -/

/-- **Master Pure-PCC consumer step theorem**: dispatches every `Consumer.Site` constructor to its
corresponding V5 step lemma. -/
theorem step_cons [cp : CodeParams] (hchunk : cp.chunkOk = Consumer.chunkOk)
    {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState} {e : Event}
    {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads) (htid : tidOf L g < 256)
    (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ConsStep L g d e u := by
  cases hs : d.site with
  | setMaxReg => exact step_setMaxReg hpre hg htid hs hi hat hc hf
  | clcWait => exact step_clcWait hpre hs hi hat hc hf
  | clcLoad => exact step_clcLoad hpre hs hi hat hc hf
  | clcStatus => exact step_clcStatus hs hi hat hc hf
  | clcFirst => exact step_clcFirst hs hi hat hc hf
  | clcFence => exact step_clcFence hs hi hat hc hf
  | clcBar => exact step_clcBar hpre hg htid hs hi hat hc hf
  | ack => exact step_ack hpre hg htid hs hi hat hc hf
  | accWait => exact step_accWait hpre htid hs hi hat hc hf
  | load j => exact step_load j hpre htid hs hi hat hc hf
  | loadWait j => exact step_loadWait hchunk j hpre hg htid hs hi hat hc hf
  | accArrive => exact step_accArrive hpre hg htid hs hi hat hc hf
  | drain k => exact step_drain k hs hi hat hc hf
  | barA k => exact step_barA k hpre htid hs hi hat hc hf
  | store k i el => exact step_store k i el hpre htid hs hi hat hc hf
  | barB k => exact step_barB k hpre htid hs hi hat hc hf
  | fence k => exact step_fence k hpre htid hs hi hat hc hf
  | tma k => exact step_tma k hpre htid hs hi hat hc hf
  | commit k => exact step_commit k hpre htid hs hi hat hc hf
  | finalDrain => exact step_finalDrain htid hs hi hat hc hf
  | exitArrive => exact step_exitArrive hs hi hat hc hf
  | exitWait => exact step_exitWait hs hi hat hc hf
  | relinquish => exact step_relinquish hpre hs hi hat hc hf
  | ldBase => exact step_ldBase hpre hs hi hat hc hf
  | dealloc => exact step_dealloc hpre hs hi hat hc hf
  | exit => exact step_exit hs hc hf

end
end PTX.Kernels.Fp16Gemm8192.Proof.Consumer
