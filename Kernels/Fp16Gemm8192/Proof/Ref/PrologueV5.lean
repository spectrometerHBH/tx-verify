-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Prologue
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Paths0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Paths1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Paths2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Paths3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.Flow.Local
import Lemmas.Flow.Scalars
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Tc
import Tactics.ExecRun

public section

/-! # Pure-PCC v5.3 prologue refinement (`Ref/PrologueV5.lean`)

Certifies the prologue's opening run (`start_atD`), all intra-prologue transitions (`step_pro`),
all role-entry handoffs (`handoff_cons`, `handoff_sched`, `handoff_mma`, `handoff_loader`),
`allocWrite_no_wr`, and per-site event specifications using `pcc_run`, `UnrollSpec` +
`unroll_runPath_sound` (for the 18× unrolled `mbarInit` block), and
`Lemmas.V5.SiteStep.{Sync, Tma, Tc}`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Prologue
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Cert
open PTX.Kernels.Fp16Gemm8192.Proof.Cert

noncomputable section

/-! ### 1. Zero-premise `Prod` local-execution reducers & semantic register anchors -/

private theorem execLocalA_prod_of {L : Launch} {g : Nat} {t : TState} {op : Op}
    (h : Assumption.FloatForm.ofOp op = none) :
    execLocalA Prod L g t op = execLocal L g t op :=
  execLocalA_of_noSeg_noRule
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> rfl)
    (prod_localRule_none h L g t)

private theorem execLocalA_prod_move (L : Launch) (g : Nat) (t : TState) (m : MoveInstr) :
    execLocalA Prod L g t (.move m) = execLocal L g t (.move m) :=
  execLocalA_prod_of rfl

private theorem execLocalA_prod_int_all (L : Launch) (g : Nat) (t : TState) (i : IntInstr) :
    execLocalA Prod L g t (.int i) = execLocal L g t (.int i) :=
  execLocalA_prod_of rfl

private theorem execLocalA_prod_int (L : Launch) (g : Nat) (t : TState) (i : IntInstr)
    (_h : (match i.op with | .setp .. => false | _ => true) = true) :
    execLocalA Prod L g t (.int i) = execLocal L g t (.int i) :=
  execLocalA_prod_of rfl

private theorem execLocalA_prod_setp_ne_b32 (L : Launch) (g : Nat) (t : TState)
    (d : Nat) (s0 s1 : Opnd) :
    execLocalA Prod L g t
        (Op.int {
          op := IntOp.setp Cmp.ne none, ty := DType.int IType.b 32,
          dsts := [some d], srcs := [s0, s1] }) =
      (do
        let a ← readBits L g t 32 s0
        let b ← readBits L g t 32 s1
        pure (PTX.next (setReg t d (Value.pred (decide (a.toNat ≠ b.toNat)))))) := by
  rw [execLocalA_prod_int_all, execLocal_int (by rfl)]
  simp only [execInt, DType.width, DType.kind?, Option.getD, bind, Except.bind, pure, Except.pure]
  cases readBits L g t 32 s0 with
  | error e => rfl
  | ok a =>
    cases readBits L g t 32 s1 with
    | error e => rfl
    | ok b =>
      have h : PTX.compare .ne .b 32 a b = decide (a.toNat ≠ b.toNat) := by
        simp only [PTX.compare]; exact decide_eq_decide.mpr (by omega)
      simp only [h]

private theorem execLocalA_prod_setp_eq_b32 (L : Launch) (g : Nat) (t : TState)
    (d : Nat) (s0 s1 : Opnd) :
    execLocalA Prod L g t
        (Op.int {
          op := IntOp.setp Cmp.eq none, ty := DType.int IType.b 32,
          dsts := [some d], srcs := [s0, s1] }) =
      (do
        let a ← readBits L g t 32 s0
        let b ← readBits L g t 32 s1
        pure (PTX.next (setReg t d (Value.pred (decide (a.toNat = b.toNat)))))) := by
  rw [execLocalA_prod_int_all, execLocal_int (by rfl)]
  simp only [execInt, DType.width, DType.kind?, Option.getD, bind, Except.bind, pure, Except.pure]
  cases readBits L g t 32 s0 with
  | error e => rfl
  | ok a =>
    cases readBits L g t 32 s1 with
    | error e => rfl
    | ok b =>
      have h : PTX.compare .eq .b 32 a b = decide (a.toNat = b.toNat) := by
        simp only [PTX.compare]; exact decide_eq_decide.mpr (by omega)
      simp only [h]

private theorem execLocalA_prod_setp_gt_u32 (L : Launch) (g : Nat) (t : TState)
    (d : Nat) (s0 s1 : Opnd) :
    execLocalA Prod L g t
        (Op.int {
          op := IntOp.setp Cmp.gt none, ty := DType.int IType.u 32,
          dsts := [some d], srcs := [s0, s1] }) =
      (do
        let a ← readBits L g t 32 s0
        let b ← readBits L g t 32 s1
        pure (PTX.next (setReg t d (Value.pred (decide (b.toNat < a.toNat)))))) := by
  rw [execLocalA_prod_int_all, execLocal_int (by rfl)]
  simp only [execInt, DType.width, DType.kind?, Option.getD, bind, Except.bind, pure, Except.pure]
  cases readBits L g t 32 s0 with
  | error e => rfl
  | ok a =>
    cases readBits L g t 32 s1 with
    | error e => rfl
    | ok b =>
      have h : PTX.compare .gt .u 32 a b = decide (b.toNat < a.toNat) := by
        simp only [PTX.compare]; exact decide_eq_decide.mpr (by omega)
      simp only [h]

private theorem execLocalA_prod_addr (L : Launch) (g : Nat) (t : TState) (a : AddrInstr) :
    execLocalA Prod L g t (.addr a) = execLocal L g t (.addr a) :=
  execLocalA_prod_of rfl

private theorem execLocalA_prod_bra (L : Launch) (g : Nat) (t : TState) (tgt : Nat) (u : Bool) :
    execLocalA Prod L g t (.bra tgt u) = execLocal L g t (.bra tgt u) :=
  execLocalA_prod_of rfl

private theorem execLocalA_prod_prefetch (L : Launch) (g : Nat) (t : TState) (gen : Bool)
    (w : Nat) (opnd : Opnd) :
    execLocalA Prod L g t (.prefetchTensorMap gen w opnd) =
      execLocal L g t (.prefetchTensorMap gen w opnd) :=
  execLocalA_prod_of rfl

private theorem execLocalA_prod_cvt_u64_u32 (L : Launch) (g : Nat) (t : TState)
    (d : Nat) (s : Opnd) :
    execLocalA Prod L g t (.cvt
      { dst := .int .u 64, src := .int .u 32, rnd := none, ftz := false, sat := false,
        relu := false, satfinite := false, pzo := false, scaled := false, pack := false,
        d := d, ext := .same, srcs := [s] }) =
    execLocal L g t (.cvt
      { dst := .int .u 64, src := .int .u 32, rnd := none, ftz := false, sat := false,
        relu := false, satfinite := false, pzo := false, scaled := false, pack := false,
        d := d, ext := .same, srcs := [s] }) :=
  execLocalA_prod_of rfl

private abbrev rDstOf (xs : List (Nat × Instr)) (k : Nat) : Nat :=
  match xs[k]? with
  | some (_, ins) =>
    match ins.op with
    | .move m => match m.dsts with | some r :: _ => r | _ => 0
    | .int i => match i.dsts with | some r :: _ => r | _ => 0
    | .addr (.mapa _ _ d _ _) => d
    | .addr (.cvta _ _ _ d _) => d
    | .cvt c => c.d
    | _ => 0
  | none => 0

private abbrev rParam0 : Nat := rDstOf Paths0.path_entry_0 0
private abbrev rParam1 : Nat := rDstOf Paths0.path_entry_0 1
private abbrev rParam2 : Nat := rDstOf Paths0.path_entry_0 2
private abbrev rTid : Nat := rDstOf Paths0.path_entry_0 3
private abbrev rElectFlag : Nat := rDstOf Paths0.path_entry_2 1
private abbrev rSmemBase : Nat := rDstOf Paths0.path_entry_6 0
private abbrev rClusterFull0 : Nat := rDstOf Paths0.path_entry_24 6
private abbrev rRoleElectFlag : Nat := rDstOf Paths0.path_entry_29 1

private abbrev rSchedElectFlag : Nat := rDstOf Paths2.path_entry_122 1
private abbrev rMmaElectFlag : Nat := rDstOf Paths3.path_entry_141 1
private abbrev rExitNonZeroWarp : Nat := rDstOf Paths4.path_entry_247 0
private abbrev rLoaderCta : Nat := rDstOf Paths1.path_entry_31 0
private abbrev rLoaderN : Nat := rDstOf Paths1.path_entry_31 2
private abbrev rLoaderFull0Ptr : Nat := rDstOf Paths1.path_entry_31 3
private abbrev rLoaderM : Nat := rDstOf Paths1.path_entry_31 9
private abbrev rLoaderCp : Nat := rDstOf Paths1.path_entry_31 10
private abbrev rLoaderRowA0 : Nat := rDstOf Paths1.path_entry_32 0
private abbrev rLoaderRowA1 : Nat := rDstOf Paths1.path_entry_32 1
private abbrev rLoaderColB : Nat := rDstOf Paths1.path_entry_32 2
private abbrev rLoaderQ : Nat := rDstOf Paths1.path_entry_32 3
private abbrev rLoaderSmem : Nat := rDstOf Paths1.path_entry_33 0

/-- Normalize a local semantic register anchor in a hypothesis to its concrete `Nat`. -/
local macro "norm_reg" h:ident : tactic =>
  `(tactic| dsimp only [rParam0, rParam1, rParam2, rTid, rElectFlag, rSmemBase, rClusterFull0,
    rRoleElectFlag, rSchedElectFlag, rMmaElectFlag, rExitNonZeroWarp, rLoaderCta, rLoaderN,
    rLoaderFull0Ptr, rLoaderM, rLoaderCp, rLoaderRowA0, rLoaderRowA1, rLoaderColB, rLoaderQ,
    rLoaderSmem, rDstOf,
    Paths0.path_entry_0, Paths0.path_entry_2, Paths0.path_entry_6, Paths0.path_entry_24,
    Paths0.path_entry_29, Paths1.path_entry_31, Paths1.path_entry_32, Paths1.path_entry_33,
    Paths2.path_entry_122, Paths3.path_entry_141, Paths4.path_entry_247,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at $h:ident)

/-- Like `pcc_run`, routing `setp.{ne,eq}.b32` and `setp.gt.u32` through clean `Nat` decidability
so guarded branches simplify directly without `PTX.compare` instance leakage. -/
local macro "pcc_run_br" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| pcc_run [$ts,*, execLocalA_prod_setp_ne_b32, execLocalA_prod_setp_eq_b32,
    execLocalA_prod_setp_gt_u32])

/-- Preserve a register through `toRegsOver` when its key is not in the written map. -/
private theorem over_pres {m : List (Nat × Value)} {base : Nat → Option Value} {r : Nat}
    {v : Option Value} (h : base r = v)
    (hfr : r ∉ m.map Prod.fst := by
      dsimp only [List.map, rParam0, rParam1, rParam2, rTid, rElectFlag, rSmemBase, rClusterFull0,
        rRoleElectFlag, rSchedElectFlag, rMmaElectFlag, rExitNonZeroWarp, rLoaderCta, rLoaderN,
        rLoaderFull0Ptr, rLoaderM, rLoaderCp, rLoaderRowA0, rLoaderRowA1, rLoaderColB, rLoaderQ,
        rLoaderSmem, rDstOf,
        Paths0.path_entry_0, Paths0.path_entry_2, Paths0.path_entry_6, Paths0.path_entry_24,
        Paths0.path_entry_29, Paths1.path_entry_31, Paths1.path_entry_32, Paths1.path_entry_33,
        Paths2.path_entry_122, Paths3.path_entry_141, Paths4.path_entry_247,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      decide) :
    toRegsOver m base r = v :=
  (toRegsOver_frame hfr).trans h

private theorem regParam0_eq : regParam0 = rParam0 := by
  simp only [regParam0, dstRegAt, codeTable_at Paths0.path_entry_0_ok (i := 0) rfl]; rfl
private theorem regParam1_eq : regParam1 = rParam1 := by
  simp only [regParam1, dstRegAt, codeTable_at Paths0.path_entry_0_ok (i := 1) rfl]; rfl
private theorem regParam2_eq : regParam2 = rParam2 := by
  simp only [regParam2, dstRegAt, codeTable_at Paths0.path_entry_0_ok (i := 2) rfl]; rfl
private theorem regTid_eq : regTid = rTid := by
  simp only [regTid, dstRegAt, codeTable_at Paths0.path_entry_0_ok (i := 3) rfl]; rfl
private theorem regShflVal_eq : regShflVal = Regs.reg_shfl_0_val := by
  simp [regShflVal, warpSrc0At, Ref.refPcs, Shard0.code_shfl_0, Shard0.instr_shfl_0]
private theorem regWarp_eq : regWarp = Regs.reg_shfl_0_dst := by
  simp [regWarp, dstRegAt, Ref.refPcs, Shard0.code_shfl_0, Shard0.instr_shfl_0]
private theorem regShflPred_eq : regShflPred = Regs.reg_shfl_0_dst1 := by
  simp [regShflPred, warpDst1At, Ref.refPcs, Shard0.code_shfl_0, Shard0.instr_shfl_0]
private theorem regElectFlag_eq : regElectFlag = rElectFlag := by
  simp only [regElectFlag, dstRegAt, Ref.refPcs, show Shard0.pc_elect_0 - 1 = 9 from rfl,
    codeTable_at Paths0.path_entry_2_ok (i := 1) rfl]; rfl
private theorem regElectMask_eq : regElectMask = Regs.reg_elect_0_val := by
  simp [regElectMask, warpMaskAt, Ref.refPcs, Shard0.code_elect_0, Shard0.instr_elect_0]
private theorem regElectPred_eq : regElectPred = Regs.reg_elect_0_dst := by
  simp [regElectPred, warpDst1At, Ref.refPcs, Shard0.code_elect_0, Shard0.instr_elect_0]
private theorem regSmemBase_eq : regSmemBase = rSmemBase := by
  simp only [regSmemBase, dstRegAt, show Ref.refPcs.proPc (.init 0) - 3 = 29 from rfl,
    codeTable_at Paths0.path_entry_6_ok (i := 0) rfl]; rfl
private theorem regInitOne_eq : regInitOne = Regs.reg_mbarInit_0_val := by
  simp [regInitOne, mbarInitCntAt, Ref.refPcs, Shard0.code_mbarInit_0, Shard0.instr_mbarInit_0]
private theorem regClusterFull0_eq : regClusterFull0 = rClusterFull0 := by
  simp only [regClusterFull0, dstRegAt, Ref.refPcs, show Shard0.pc_tc_0 - 4 = 76 from rfl,
    codeTable_at Paths0.path_entry_24_ok (i := 6) rfl]; rfl
private theorem regTcAddr_eq : regTcAddr = Regs.reg_tc_0_addr := by
  simp [regTcAddr, tcAllocAddrAt, Ref.refPcs, Shard0.code_tc_0, Shard0.instr_tc_0]
private theorem regTcCols_eq : regTcCols = Regs.reg_tc_0_val := by
  simp [regTcCols, tcAllocColsAt, Ref.refPcs, Shard0.code_tc_0, Shard0.instr_tc_0]
private theorem regRoleElectFlag_eq : regRoleElectFlag = rRoleElectFlag := by
  simp only [regRoleElectFlag, dstRegAt, Ref.refPcs, show Shard0.pc_elect_1 - 1 = 95 from rfl,
    codeTable_at Paths0.path_entry_29_ok (i := 1) rfl]; rfl
private theorem regRoleElectMask_eq : regRoleElectMask = Regs.reg_elect_1_val := by
  simp [regRoleElectMask, warpMaskAt, Ref.refPcs, Shard0.code_elect_1, Shard0.instr_elect_1]
private theorem regRoleElectPred_eq : regRoleElectPred = Regs.reg_elect_1_dst := by
  simp [regRoleElectPred, warpDst1At, Ref.refPcs, Shard0.code_elect_1, Shard0.instr_elect_1]

private theorem regSchedElectMask_eq : regSchedElectMask = Regs.reg_elect_2_val := by
  simp [regSchedElectMask, warpMaskAt, Ref.refPcs, Shard2.code_elect_2, Shard2.instr_elect_2]
private theorem regSchedElectFlag_eq : regSchedElectFlag = rSchedElectFlag := by
  simp only [regSchedElectFlag, dstRegAt, Ref.refPcs, show Shard2.pc_elect_2 - 1 = 406 from rfl,
    codeTable_at Paths2.path_entry_122_ok (i := 1) rfl]; rfl
private theorem regMmaElectMask_eq : regMmaElectMask = Regs.reg_elect_3_val := by
  simp [regMmaElectMask, warpMaskAt, Ref.refPcs, Shard3.code_elect_3, Shard3.instr_elect_3]
private theorem regMmaElectFlag_eq : regMmaElectFlag = rMmaElectFlag := by
  simp only [regMmaElectFlag, dstRegAt, Ref.refPcs, show Shard3.pc_elect_3 - 1 = 458 from rfl,
    codeTable_at Paths3.path_entry_141_ok (i := 1) rfl]; rfl
private theorem regExitNonZeroWarp_eq : regExitNonZeroWarp = rExitNonZeroWarp := by
  simp only [regExitNonZeroWarp, dstRegAt, Ref.refPcs, show Shard4.pc_bar_20 - 1 = 1087 from rfl,
    codeTable_at Paths4.path_entry_247_ok (i := 0) rfl]; rfl
private theorem regLoaderWait0Addr_eq : regLoaderWait0Addr = Regs.reg_mbarWait_0_addr := by
  simp [regLoaderWait0Addr, mbarWaitAddrAt, Ref.refPcs, Shard1.code_mbarWait_0,
    Shard1.instr_mbarWait_0]
private theorem regLoaderWait0Par_eq : regLoaderWait0Par = Regs.reg_mbarWait_0_src0 := by
  simp [regLoaderWait0Par, mbarWaitParAt, Ref.refPcs, Shard1.code_mbarWait_0,
    Shard1.instr_mbarWait_0]
private theorem regLoaderWait0Tim_eq : regLoaderWait0Tim = Regs.reg_mbarWait_0_src1 := by
  simp only [regLoaderWait0Tim, dstRegAt, show Ref.refPcs.loaderPc (.wait 0) - 1 = 118 from rfl,
    codeTable_at Paths1.path_entry_33_ok (i := 3) rfl]
private theorem regLoaderFull0_eq : regLoaderFull0 = Regs.reg_mbarArrive_0_addr := by
  simp [regLoaderFull0, mbarArriveAddrAt, Ref.refPcs, Shard1.code_mbarArrive_0,
    Shard1.instr_mbarArrive_0]
private theorem regLoaderM_eq : regLoaderM = rLoaderM := by
  simp only [regLoaderM, dstRegAt, show Ref.refPcs.loaderPc (.wait 0) - 10 = 109 from rfl,
    codeTable_at Paths1.path_entry_31_ok (i := 9) rfl]; rfl
private theorem regLoaderN_eq : regLoaderN = rLoaderN := by
  simp only [regLoaderN, dstRegAt, show Ref.refPcs.loaderPc (.wait 0) - 17 = 102 from rfl,
    codeTable_at Paths1.path_entry_31_ok (i := 2) rfl]; rfl
private theorem regLoaderRowA0_eq : regLoaderRowA0 = rLoaderRowA0 := by
  simp only [regLoaderRowA0, dstRegAt, show Ref.refPcs.loaderPc (.wait 0) - 8 = 111 from rfl,
    codeTable_at Paths1.path_entry_32_ok (i := 0) rfl]; rfl
private theorem regLoaderRowA1_eq : regLoaderRowA1 = rLoaderRowA1 := by
  simp only [regLoaderRowA1, dstRegAt, show Ref.refPcs.loaderPc (.wait 0) - 7 = 112 from rfl,
    codeTable_at Paths1.path_entry_32_ok (i := 1) rfl]; rfl
private theorem regLoaderColB_eq : regLoaderColB = rLoaderColB := by
  simp only [regLoaderColB, dstRegAt, show Ref.refPcs.loaderPc (.wait 0) - 6 = 113 from rfl,
    codeTable_at Paths1.path_entry_32_ok (i := 2) rfl]; rfl
private theorem regLoaderQ_eq : regLoaderQ = rLoaderQ := by
  simp only [regLoaderQ, dstRegAt, show Ref.refPcs.loaderPc (.wait 0) - 5 = 114 from rfl,
    codeTable_at Paths1.path_entry_32_ok (i := 3) rfl]; rfl
private theorem regLoaderCp_eq : regLoaderCp = rLoaderCp := by
  simp only [regLoaderCp, dstRegAt, show Ref.refPcs.loaderPc (.wait 0) - 9 = 110 from rfl,
    codeTable_at Paths1.path_entry_31_ok (i := 10) rfl]; rfl
private theorem regLoaderSmem_eq : regLoaderSmem = rLoaderSmem := by
  simp only [regLoaderSmem, dstRegAt, show Ref.refPcs.loaderPc (.wait 0) - 4 = 115 from rfl,
    codeTable_at Paths1.path_entry_33_ok (i := 0) rfl]; rfl

/-! ### 2. Bit-arithmetic & state helpers -/

private theorem state_toRegsOver {t : TState} {pc : Nat}
    (hpc : t.pc = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none) :
    t = ⟨pc, toRegsOver [] t.regs, t.cf, 0, [], none⟩ := by
  cases t; subst hpc hsub hacc hflt; rfl

private theorem next_toRegsOver {t : TState} {pc : Nat}
    (hpc : t.pc + 1 = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none) :
    PTX.next t = ⟨pc, toRegsOver [] t.regs, t.cf, 0, [], none⟩ := by
  cases t; simp only [PTX.next] at *; subst hpc hsub hacc hflt; rfl

private theorem next_setReg_toRegsOver {t : TState} {pc r : Nat} {v : Value}
    (hpc : t.pc + 1 = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none) :
    PTX.next (setReg t r v) = ⟨pc, toRegsOver [(r, v)] t.regs, t.cf, 0, [], none⟩ := by
  cases t; simp only [PTX.next, setReg] at *; subst hpc hsub hacc hflt
  simp only [TState.mk.injEq, true_and, and_true]
  funext k; simp only [toRegsOver, Function.update]; split_ifs with h <;> simp_all

private theorem next_setReg2_toRegsOver {t : TState} {pc r1 r2 : Nat} {v1 v2 : Value}
    (hpc : t.pc + 1 = pc) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none) :
    PTX.next (setReg (setReg t r1 v1) r2 v2) =
      ⟨pc, toRegsOver (insReg r2 v2 [(r1, v1)]) t.regs, t.cf, 0, [], none⟩ := by
  cases t; simp only [PTX.next, setReg] at *; subst hpc hsub hacc hflt
  simp only [TState.mk.injEq, true_and, and_true]
  funext k
  rw [← update_toRegsOver]
  simp only [toRegsOver, Function.update]
  split_ifs with h1 h2 <;> simp_all

private theorem tid_lt {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0) :
    g % L.block < 2 ^ 32 := by
  have := Nat.mod_lt g (show L.block > 0 by rw [hpre.block]; omega)
  rw [hpre.block] at this ⊢; omega

private theorem trunc32_ofNat_lt {n : Nat} (hn : n < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have h64 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h64]

private theorem trunc64_ofNat_lt {n : Nat} (hn : n < 2 ^ 64) :
    truncBits 64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv_shr5 {x : Nat} (hx : x < 2 ^ 32) :
    (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 5)).toNat then 0
     else BitVec.ofNat 64 x >>> (truncBits 32 (BitVec.ofInt 64 5)).toNat) =
      BitVec.ofNat 64 (x / 32) := by
  have h5 : (truncBits 32 (BitVec.ofInt 64 5)).toNat = 5 := by decide
  rw [h5, ite_eq_right (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

private theorem tid_or {L : Launch} {x : Nat} (hx : x < 2 ^ 32) :
    truncBits 32
        (truncBits 32
            (truncBits 32 (truncBits 32 0#64 * truncBits 32 1#64 + truncBits 32 0#64) *
              truncBits 32 (BitVec.ofNat 64 L.block)) |||
          truncBits 32 (BitVec.ofNat 64 x)) = BitVec.ofNat 64 x := by
  have h0 : truncBits 32 (truncBits 32 0#64 * truncBits 32 1#64 + truncBits 32 0#64) = 0#64 := by
    decide
  have hz : truncBits 32 (0#64 : BitVec 64) = 0#64 := by decide
  have hm : ∀ y : BitVec 64, (0#64 : BitVec 64) * y = 0#64 := fun y => by simp
  have ho : ∀ y : BitVec 64, (0#64 : BitVec 64) ||| y = y := fun y => by simp
  rw [h0, hm, hz, ho, trunc32_ofNat_lt hx, trunc32_ofNat_lt hx]

private theorem add_ofNat_32 {a k : Nat} (h : a + k < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofInt 64 k)) =
      BitVec.ofNat 64 (a + k) := by
  have hk : truncBits 32 (BitVec.ofInt 64 k) = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have h1 : (k : Int) % (2 ^ 64 : Nat) = k := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; simp only [Int.toNat_natCast]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [trunc32_ofNat_lt (by omega), hk]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a + k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

private theorem add_ofNat_32_raw {a k : Nat} (h : a + k < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a + truncBits 32 (BitVec.ofInt 64 k)) =
      BitVec.ofNat 64 (a + k) := by
  rw [← trunc32_ofNat_lt (show a < 2 ^ 32 by omega)]; exact add_ofNat_32 h

private theorem start_bits_m : ∀ c < 1024, (truncBits 32
    (truncBits 32
        (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 6)).toNat then 0
        else truncBits 32 (BitVec.ofNat 64 c) >>> (truncBits 32 (BitVec.ofInt 64 6)).toNat) &&&
      truncBits 32 (BitVec.ofInt 64 33554424)) |||
    truncBits 32
      (truncBits 32
          (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 1)).toNat then 0
          else truncBits 32 (BitVec.ofNat 64 c) >>> (truncBits 32 (BitVec.ofInt 64 1)).toNat) &&&
        truncBits 32 (BitVec.ofInt 64 7))) = BitVec.ofNat 64 (c / 512 % 2 * 8 + c / 2 % 8) := by
  decide +kernel

private theorem start_bits_n : ∀ c < 1024,
    (truncBits 32
        (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 4)).toNat then 0
        else BitVec.ofNat 64 c >>> (truncBits 32 (BitVec.ofInt 64 4)).toNat) &&&
      truncBits 32 (BitVec.ofInt 64 31)) = BitVec.ofNat 64 (c / 16 % 32) := by
  decide +kernel

private theorem row_bits_0 : ∀ m < 16,
    (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 9)).toNat then 0
     else truncBits 32 (truncBits 32 (BitVec.ofNat 64 m) <<<
       (truncBits 32 (BitVec.ofInt 64 9)).toNat)) =
      BitVec.ofNat 64 (512 * m) := by
  decide +kernel

private theorem row_bits_1 : ∀ m < 16,
    (truncBits 32 (BitVec.ofNat 64 (512 * m)) ||| truncBits 32 (BitVec.ofInt 64 128)) =
      BitVec.ofNat 64 (512 * m + 128) := by
  decide +kernel

private theorem col_bits_0 : ∀ n < 32,
    (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 8)).toNat then 0
     else truncBits 32 (truncBits 32 (BitVec.ofNat 64 n) <<<
       (truncBits 32 (BitVec.ofInt 64 8)).toNat)) =
      BitVec.ofNat 64 (256 * n) := by
  decide +kernel

private theorem claimM_of {c : Nat} (hc : c < 1024) :
    Loader.claimM c = c / 512 % 2 * 8 + c / 2 % 8 := by
  simp only [Loader.claimM]; split_ifs <;> omega

private theorem claimN_of {c : Nat} (hc : c < 1024) :
    Loader.claimN c = c / 16 % 32 := by
  simp only [Loader.claimN]; split_ifs <;> omega

private theorem warp_and_neg4 : ∀ w < 12,
    decide ((truncBits 32 (truncBits 32 (BitVec.ofNat 64 w) &&&
        truncBits 32 (BitVec.ofInt 64 (-4)))).toNat ≠
      (truncBits 32 (BitVec.ofInt 64 8)).toNat) = decide (w / 4 ≠ 2) := by
  decide +kernel

private theorem warp_gt7 : ∀ w < 8,
    decide ((truncBits 32 (BitVec.ofInt 64 7)).toNat <
      (truncBits 32 (BitVec.ofNat 64 w)).toNat) = false := by
  decide +kernel

private theorem eq_zero_zero :
    decide ((truncBits 32 (BitVec.ofNat 64 0)).toNat =
      (truncBits 32 (BitVec.ofInt 64 0)).toNat) = true := by
  decide

private theorem eq_one_zero :
    decide ((truncBits 32 (BitVec.ofInt 64 1)).toNat =
      (truncBits 32 (BitVec.ofInt 64 0)).toNat) = false := by
  decide

private theorem ne_zero_bits {w : Nat} (hw : w < 2 ^ 32) :
    decide ((truncBits 32 (BitVec.ofNat 64 w)).toNat ≠
      (truncBits 32 (BitVec.ofInt 64 0)).toNat) = decide (w ≠ 0) := by
  rw [trunc32_ofNat_lt hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega)]
  have h0 : (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 := by decide
  rw [h0]

private theorem ne_zero_bits_raw {w : Nat} (hw : w < 2 ^ 32) :
    decide ((BitVec.ofNat 64 w).toNat ≠
      (truncBits 32 (BitVec.ofInt 64 0)).toNat) = decide (w ≠ 0) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega)]
  have h0 : (truncBits 32 (BitVec.ofInt 64 0)).toNat = 0 := by decide
  rw [h0]

private theorem eq_nat_bits {w k : Nat} (hw : w < 2 ^ 32) (hk : k < 2 ^ 32) :
    decide ((truncBits 32 (BitVec.ofNat 64 w)).toNat =
      (truncBits 32 (BitVec.ofInt 64 k)).toNat) = decide (w = k) := by
  have hw' : (truncBits 32 (BitVec.ofNat 64 w)).toNat = w := by
    rw [trunc32_ofNat_lt hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega)]
  have hk' : (truncBits 32 (BitVec.ofInt 64 k)).toNat = k := by
    simp only [truncBits, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have h1 : (k : Int) % (2 ^ 64 : Nat) = k := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; simp only [Int.toNat_natCast]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hw', hk']

private theorem ne_nat_bits {w k : Nat} (hw : w < 2 ^ 32) (hk : k < 2 ^ 32) :
    decide ((truncBits 32 (BitVec.ofNat 64 w)).toNat ≠
      (truncBits 32 (BitVec.ofInt 64 k)).toNat) = decide (w ≠ k) := by
  have hw' : (truncBits 32 (BitVec.ofNat 64 w)).toNat = w := by
    rw [trunc32_ofNat_lt hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega)]
  have hk' : (truncBits 32 (BitVec.ofInt 64 k)).toNat = k := by
    simp only [truncBits, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have h1 : (k : Int) % (2 ^ 64 : Nat) = k := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; simp only [Int.toNat_natCast]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hw', hk']

/-! ### 3. `UnrollSpec` for the 18× `mbarInit` sites & 17× `init i → init (i + 1)` transitions -/

private structure InitSiteRow where
  pc : Nat
  addrReg : Nat
  cntReg : Nat

private def initSiteRows : List InitSiteRow :=
  [⟨Shard0.pc_mbarInit_0, Regs.reg_mbarInit_0_addr, Regs.reg_mbarInit_0_val⟩,
   ⟨Shard0.pc_mbarInit_1, Regs.reg_mbarInit_1_addr, Regs.reg_mbarInit_1_val⟩,
   ⟨Shard0.pc_mbarInit_2, Regs.reg_mbarInit_2_addr, Regs.reg_mbarInit_2_val⟩,
   ⟨Shard0.pc_mbarInit_3, Regs.reg_mbarInit_3_addr, Regs.reg_mbarInit_3_val⟩,
   ⟨Shard0.pc_mbarInit_4, Regs.reg_mbarInit_4_addr, Regs.reg_mbarInit_4_val⟩,
   ⟨Shard0.pc_mbarInit_5, Regs.reg_mbarInit_5_addr, Regs.reg_mbarInit_5_val⟩,
   ⟨Shard0.pc_mbarInit_6, Regs.reg_mbarInit_6_addr, Regs.reg_mbarInit_6_val⟩,
   ⟨Shard0.pc_mbarInit_7, Regs.reg_mbarInit_7_addr, Regs.reg_mbarInit_7_val⟩,
   ⟨Shard0.pc_mbarInit_8, Regs.reg_mbarInit_8_addr, Regs.reg_mbarInit_8_val⟩,
   ⟨Shard0.pc_mbarInit_9, Regs.reg_mbarInit_9_addr, Regs.reg_mbarInit_9_val⟩,
   ⟨Shard0.pc_mbarInit_10, Regs.reg_mbarInit_10_addr, Regs.reg_mbarInit_10_val⟩,
   ⟨Shard0.pc_mbarInit_11, Regs.reg_mbarInit_11_addr, Regs.reg_mbarInit_11_val⟩,
   ⟨Shard0.pc_mbarInit_12, Regs.reg_mbarInit_12_addr, Regs.reg_mbarInit_12_val⟩,
   ⟨Shard0.pc_mbarInit_13, Regs.reg_mbarInit_13_addr, Regs.reg_mbarInit_13_val⟩,
   ⟨Shard0.pc_mbarInit_14, Regs.reg_mbarInit_14_addr, Regs.reg_mbarInit_14_val⟩,
   ⟨Shard0.pc_mbarInit_15, Regs.reg_mbarInit_15_addr, Regs.reg_mbarInit_15_val⟩,
   ⟨Shard0.pc_mbarInit_16, Regs.reg_mbarInit_16_addr, Regs.reg_mbarInit_16_val⟩,
   ⟨Shard0.pc_mbarInit_17, Regs.reg_mbarInit_17_addr, Regs.reg_mbarInit_17_val⟩]

private def initSiteSpec : UnrollSpec InitSiteRow where
  tmpl r := [(r.pc, Instr.mk none (.mbarInit r.addrReg 0 (.reg r.cntReg)))]
  rows := initSiteRows

private theorem initSiteSpec_ok : checkUnrollCode kernel initSiteSpec :=
  checkCodeTable_of_slice_extractAt Shard0.shardCode_ok
    (pcs := initSiteRows.map (·.pc)) (by kernel_rfl)

private theorem initSiteRow_pc_all : checkAll (fun j : Fin 18 => j) (fun j =>
    (initSiteRows[j.val]'(by simp [initSiteRows])).pc == Ref.refPcs.proPc (.init j)) = true := by
  decide +kernel

private theorem initSiteRow_pc (i : Fin 18) :
    (initSiteRows[i.val]'(by simp [initSiteRows])).pc = Ref.refPcs.proPc (.init i) :=
  beq_iff_eq.mp (checkAll_sound initSiteRow_pc_all i)

private theorem initOffCount_all : checkAll (fun k : Fin 18 => k) (fun k =>
    decide (initOff k ≤ 168 ∧ initOff k % 8 = 0 ∧ 0 < initCount k ∧ initCount k < 2 ^ 20)) =
    true := by
  decide +kernel

/-- Parametric code lookup for all 18 `mbarInit` sites via `UnrollSpec` (zero `fin_cases`). -/
theorem code_init (i : Fin 18) :
    kernel.code[Ref.refPcs.proPc (.init i)]? =
      some (Instr.mk none (.mbarInit (regInitAddr i) 0 (.reg (regInitCnt i)))) := by
  let r := initSiteRows[i.val]'(by simp [initSiteRows])
  have hr : r ∈ initSiteSpec.rows := List.getElem_mem _
  have hc := codeTable_at (checkUnrollCode_row initSiteSpec_ok hr) (i := 0) rfl
  rw [initSiteRow_pc i] at hc
  have haddr : regInitAddr i = r.addrReg := by
    simp only [regInitAddr, mbarInitAddrAt, show Decoded.kernel = kernel from rfl, hc]
  have hcnt : regInitCnt i = r.cntReg := by
    simp only [regInitCnt, mbarInitCntAt, show Decoded.kernel = kernel from rfl, hc]
  rw [haddr, hcnt]; exact hc

private structure InitStepRow where
  pcStart : Nat
  pcEnd : Nat
  addrReg : Nat
  off : Nat
  cntLoad : Option (Nat × Nat)

private def initStepRows : List InitStepRow :=
  [⟨Shard0.pc_mbarInit_0 + 1, Shard0.pc_mbarInit_1, Regs.reg_mbarInit_1_addr, 16, none⟩,
   ⟨Shard0.pc_mbarInit_1 + 1, Shard0.pc_mbarInit_2, Regs.reg_mbarInit_2_addr, 24, none⟩,
   ⟨Shard0.pc_mbarInit_2 + 1, Shard0.pc_mbarInit_3, Regs.reg_mbarInit_3_addr, 32, none⟩,
   ⟨Shard0.pc_mbarInit_3 + 1, Shard0.pc_mbarInit_4, Regs.reg_mbarInit_4_addr, 40,
     some (Regs.reg_mbarInit_4_val, 2)⟩,
   ⟨Shard0.pc_mbarInit_4 + 1, Shard0.pc_mbarInit_5, Regs.reg_mbarInit_5_addr, 48, none⟩,
   ⟨Shard0.pc_mbarInit_5 + 1, Shard0.pc_mbarInit_6, Regs.reg_mbarInit_6_addr, 56, none⟩,
   ⟨Shard0.pc_mbarInit_6 + 1, Shard0.pc_mbarInit_7, Regs.reg_mbarInit_7_addr, 64, none⟩,
   ⟨Shard0.pc_mbarInit_7 + 1, Shard0.pc_mbarInit_8, Regs.reg_mbarInit_8_addr, 72, none⟩,
   ⟨Shard0.pc_mbarInit_8 + 1, Shard0.pc_mbarInit_9, Regs.reg_mbarInit_9_addr, 80, none⟩,
   ⟨Shard0.pc_mbarInit_9 + 1, Shard0.pc_mbarInit_10, Regs.reg_mbarInit_10_addr, 88,
     some (Regs.reg_mbarInit_10_val, 256)⟩,
   ⟨Shard0.pc_mbarInit_10 + 1, Shard0.pc_mbarInit_11, Regs.reg_mbarInit_11_addr, 96, none⟩,
   ⟨Shard0.pc_mbarInit_11 + 1, Shard0.pc_mbarInit_12, Regs.reg_mbarInit_12_addr, 104, none⟩,
   ⟨Shard0.pc_mbarInit_12 + 1, Shard0.pc_mbarInit_13, Regs.reg_mbarInit_13_addr, 112, none⟩,
   ⟨Shard0.pc_mbarInit_13 + 1, Shard0.pc_mbarInit_14, Regs.reg_mbarInit_14_addr, 120, none⟩,
   ⟨Shard0.pc_mbarInit_14 + 1, Shard0.pc_mbarInit_15, Regs.reg_mbarInit_15_addr, 128,
     some (Regs.reg_mbarInit_15_val, 10)⟩,
   ⟨Shard0.pc_mbarInit_15 + 1, Shard0.pc_mbarInit_16, Regs.reg_mbarInit_16_addr, 160, none⟩,
   ⟨Shard0.pc_mbarInit_16 + 1, Shard0.pc_mbarInit_17, Regs.reg_mbarInit_17_addr, 168, none⟩]

private def initStepTmpl (r : InitStepRow) : List (Nat × Instr) :=
  let addIns := Instr.mk none (.int
    { op := .add, ty := .int .s 32, sat := false, dsts := [some r.addrReg],
      srcs := [.reg rSmemBase, .imm (r.off : Int)] })
  match r.cntLoad with
  | none => [(r.pcStart, addIns)]
  | some (rc, cv) =>
    [(r.pcStart, addIns),
     (r.pcStart + 1, Instr.mk none (.move
       { kind := .scalar, ty := .int .b 32, dsts := [some rc], srcs := [.imm (cv : Int)] }))]

private def initStepSpec : UnrollSpec InitStepRow where
  tmpl := initStepTmpl
  rows := initStepRows

private theorem initStepSpec_ok : checkUnrollCode kernel initStepSpec :=
  checkCodeTable_of_slice_extractAt Shard0.shardCode_ok
    (pcs := initStepSpec.allEntries.map Prod.fst) (by kernel_rfl)

private def initPresRegs : List Nat :=
  [rParam0, rParam1, rParam2, rTid, Regs.reg_shfl_0_dst, rSmemBase, Regs.reg_mbarInit_0_val]

private theorem initStepMeta_ok : checkAll (fun k : Fin 17 => k) (fun k =>
    let row := initStepRows[k.val]'(by simp [initStepRows])
    let i0 : Fin 18 := ⟨k.val, by omega⟩
    let i1 : Fin 18 := ⟨k.val + 1, by omega⟩
    let s0 := initSiteRows[k.val]'(by simp [initSiteRows]; omega)
    let s1 := initSiteRows[k.val + 1]'(by simp [initSiteRows]; omega)
    row.pcStart == Ref.refPcs.proPc (.init i0) + 1 &&
    row.pcEnd == Ref.refPcs.proPc (.init i1) &&
    row.addrReg == s1.addrReg &&
    row.off == initOff i1 &&
    (row.pcEnd == row.pcStart + (match row.cntLoad with | none => 1 | some _ => 2)) &&
    (!initPresRegs.contains row.addrReg) &&
    (match row.cntLoad with
     | none =>
       (s1.cntReg == Regs.reg_mbarInit_0_val && initCount i1 == 1) ||
       (s1.cntReg == s0.cntReg && initCount i1 == initCount i0 && row.addrReg != s1.cntReg)
     | some (rc, cv) =>
       rc == s1.cntReg && cv == initCount i1 && rc != row.addrReg &&
       !initPresRegs.contains rc && decide (cv < 2 ^ 32))) = true := by
  decide +kernel

/-- Single parametric `UnrollCheck` transition across all 17 `init i → init (i + 1)` edges. -/
private theorem run_init_step {P : Params} {L : Launch} {mem0 : Mem0} {g w : Nat}
    {t : TState} (hpre : Pre P L mem0) (i : Fin 18) (hl : i.val + 1 < 18)
    (h : AtD L g ⟨.init i, w⟩ t) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) (PTX.next t) t' ∧
      AtD L g ⟨.init ⟨i.val + 1, hl⟩, w⟩ t' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  let j : Fin 17 := ⟨i.val, by omega⟩
  let r := initStepRows[j.val]'(by simp [initStepRows])
  have hr : r ∈ initStepSpec.rows := List.getElem_mem _
  have hm := checkAll_sound initStepMeta_ok j
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm
  obtain ⟨⟨⟨⟨⟨⟨hpcS, hpcE⟩, haddrEq⟩, hoffEq⟩, hlenEq⟩, haddrNotMem⟩, hcntMeta⟩ := hm
  have hnotA : ∀ reg ∈ initPresRegs, reg ≠ r.addrReg := by
    intro reg hmem heq
    have hc : initPresRegs.contains r.addrReg = true := List.contains_iff_mem.mpr (heq ▸ hmem)
    rw [haddrNotMem] at hc; cases hc
  let i1 : Fin 18 := ⟨i.val + 1, hl⟩
  have hc0 := codeTable_at (checkUnrollCode_row initSiteSpec_ok
    (List.getElem_mem (l := initSiteRows) (n := i.val) (by simp [initSiteRows]))) (i := 0) rfl
  rw [initSiteRow_pc i] at hc0
  have hc1 := codeTable_at (checkUnrollCode_row initSiteSpec_ok
    (List.getElem_mem (l := initSiteRows) (n := i.val + 1)
      (by simp [initSiteRows]; omega))) (i := 0) rfl
  rw [initSiteRow_pc i1] at hc1
  have haddr1 : regInitAddr i1 = r.addrReg := by
    simp only [regInitAddr, mbarInitAddrAt, show Decoded.kernel = kernel from rfl, hc1,
      haddrEq, r, j]
  have hcnt0 : regInitCnt i = (initSiteRows[i.val]'(by simp [initSiteRows])).cntReg := by
    simp only [regInitCnt, mbarInitCntAt, show Decoded.kernel = kernel from rfl, hc0]
  have hcnt1 : regInitCnt i1 =
      (initSiteRows[i.val + 1]'(by simp [initSiteRows]; omega)).cntReg := by
    simp only [regInitCnt, mbarInitCntAt, show Decoded.kernel = kernel from rfl, hc1]
  have hoffEq' : r.off = initOff i1 := hoffEq
  have hoffLt : L.sharedBase + r.off < 2 ^ 32 := by
    rw [hoffEq']
    have ⟨hoffLe, _, _, _⟩ := decide_eq_true_eq.mp (checkAll_sound initOffCount_all i1); omega
  obtain ⟨hpc, hsub, hacc, hflt, hp0, hp1, hp2, htid, hw, hsb, hone, _, hci⟩ := h
  simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
  rw [regParam0_eq] at hp0; rw [regParam1_eq] at hp1; rw [regParam2_eq] at hp2
  rw [regTid_eq] at htid; rw [regWarp_eq] at hw; rw [regSmemBase_eq] at hsb
  rw [regInitOne_eq] at hone
  have hsbN := hsb; norm_reg hsbN
  have hstep : ∀ row ∈ initStepSpec.rows, row = r →
      ∃ t', execPath Prod L g (initStepSpec.tmpl row) (PTX.next t) = some t' ∧
        AtD L g ⟨.init i1, w⟩ t' := by
    intro row _ hrow; subst hrow
    have hnext : PTX.next t = ⟨r.pcStart, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
      next_toRegsOver (by rw [hpc, hpcS]) hsub hacc hflt
    rw [hnext]
    dsimp only [initStepSpec, initStepTmpl]
    cases hcl : r.cntLoad with
    | none =>
      rw [hcl] at hlenEq hcntMeta
      refine ⟨_, by pcc_run [execLocalA_prod_int, hsbN, add_ofNat_32 hoffLt], ?_⟩
      simp only [AtD, sub, reduceCtorEq, ↓reduceIte,
        regParam0_eq, regParam1_eq, regParam2_eq, regTid_eq, regWarp_eq, regSmemBase_eq,
        regInitOne_eq, haddr1, hcnt1, ← hoffEq']
      have hpres : ∀ reg, reg ≠ r.addrReg →
          toRegsOver [(r.addrReg, b32 (L.sharedBase + r.off))] t.regs reg = t.regs reg :=
        fun reg hne => toRegsOver_frame (by simp [hne])
      refine ⟨by rw [← hpcE, hlenEq], trivial, trivial, trivial,
        (hpres _ (hnotA _ (by simp [initPresRegs]))).trans hp0,
        (hpres _ (hnotA _ (by simp [initPresRegs]))).trans hp1,
        (hpres _ (hnotA _ (by simp [initPresRegs]))).trans hp2,
        (hpres _ (hnotA _ (by simp [initPresRegs]))).trans htid,
        (hpres _ (hnotA _ (by simp [initPresRegs]))).trans hw,
        (hpres _ (hnotA _ (by simp [initPresRegs]))).trans hsb,
        (hpres _ (hnotA _ (by simp [initPresRegs]))).trans hone,
        by rw [← update_toRegsOver, Function.update_self]; rfl, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcntMeta
      rcases hcntMeta with ⟨hcr, hcv⟩ | ⟨⟨hcr, hcv⟩, hne⟩
      · rw [hcr, hcv]; exact (hpres _ (hnotA _ (by simp [initPresRegs]))).trans hone
      · rw [hcnt0] at hci
        have hcr' : (initSiteRows[i.val + 1]'(by simp [initSiteRows]; omega)).cntReg =
            (initSiteRows[i.val]'(by simp [initSiteRows])).cntReg := hcr
        have hne' : (initSiteRows[i.val]'(by simp [initSiteRows])).cntReg ≠ r.addrReg :=
          hcr' ▸ hne.symm
        rw [hcr', hcv]
        exact (hpres _ hne').trans hci
    | some p =>
      rcases p with ⟨rc, cv⟩
      rw [hcl] at hlenEq hcntMeta
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
        decide_eq_true_eq] at hcntMeta
      obtain ⟨⟨⟨⟨hrcEq, hcvEq⟩, hrcNeAddr⟩, hrcNotMem⟩, hcvLt⟩ := hcntMeta
      have hnotC : ∀ reg ∈ initPresRegs, reg ≠ rc := by
        intro reg hmem heq
        have hc : initPresRegs.contains rc = true := List.contains_iff_mem.mpr (heq ▸ hmem)
        rw [hrcNotMem] at hc; cases hc
      have hcvBv : truncBits 32 (BitVec.ofInt 64 (cv : Int)) = BitVec.ofNat 64 cv := by
        apply BitVec.eq_of_toNat_eq
        simp only [truncBits, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
        have h1 : (cv : Int) % (2 ^ 64 : Nat) = cv := Int.emod_eq_of_lt (by omega) (by omega)
        rw [h1]; simp only [Int.toNat_natCast]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      refine ⟨_, by pcc_run [execLocalA_prod_int, execLocalA_prod_move, hsbN,
          add_ofNat_32 hoffLt, hcvBv], ?_⟩
      simp only [AtD, sub, reduceCtorEq, ↓reduceIte,
        regParam0_eq, regParam1_eq, regParam2_eq, regTid_eq, regWarp_eq, regSmemBase_eq,
        regInitOne_eq, haddr1, hcnt1, ← hoffEq']
      have hpres : ∀ reg, reg ≠ rc → reg ≠ r.addrReg →
          toRegsOver (insReg rc (b32 cv) [(r.addrReg, b32 (L.sharedBase + r.off))]) t.regs reg =
            t.regs reg := by
        intro reg h1 h2
        rw [← update_toRegsOver, Function.update_of_ne h1]
        exact toRegsOver_frame (by simp [h2])
      refine ⟨by rw [← hpcE, hlenEq]; rfl, trivial, trivial, trivial,
        (hpres _ (hnotC _ (by simp [initPresRegs])) (hnotA _ (by simp [initPresRegs]))).trans hp0,
        (hpres _ (hnotC _ (by simp [initPresRegs])) (hnotA _ (by simp [initPresRegs]))).trans hp1,
        (hpres _ (hnotC _ (by simp [initPresRegs])) (hnotA _ (by simp [initPresRegs]))).trans hp2,
        (hpres _ (hnotC _ (by simp [initPresRegs])) (hnotA _ (by simp [initPresRegs]))).trans htid,
        (hpres _ (hnotC _ (by simp [initPresRegs])) (hnotA _ (by simp [initPresRegs]))).trans hw,
        (hpres _ (hnotC _ (by simp [initPresRegs])) (hnotA _ (by simp [initPresRegs]))).trans hsb,
        (hpres _ (hnotC _ (by simp [initPresRegs])) (hnotA _ (by simp [initPresRegs]))).trans hone,
        by rw [← update_toRegsOver, Function.update_of_ne hrcNeAddr.symm,
             ← update_toRegsOver, Function.update_self]; rfl,
        by
          have hrcEq' : rc =
              (initSiteRows[i.val + 1]'(by simp [initSiteRows]; omega)).cntReg := hrcEq
          have hcvEq' : cv = initCount i1 := hcvEq
          rw [← hrcEq', ← hcvEq', ← update_toRegsOver, Function.update_self]; rfl⟩
  obtain ⟨t', hrun, hat'⟩ := unroll_runPath_sound initStepSpec_ok hstep hr rfl
  exact ⟨t', run_rtg hrun, hat'⟩

/-! ### 4. Opening local run (`start_atD`) and shared prologue path helpers -/

/-- From the initial state `{}`, local steps reach `AtD L g ⟨.shfl, 0⟩ t` with `Inv ⟨.shfl, 0⟩`. -/
theorem start_atD {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0) :
    ∃ t, Relation.ReflTransGen (Tau kernel Prod L g) {} t ∧
      AtD L g ⟨.shfl, 0⟩ t ∧ Inv ⟨.shfl, 0⟩ := by
  have hx := tid_lt (g := g) hpre
  have hev : execPath Prod L g Paths0.path_entry_to_shfl_0 {} =
      some ⟨Shard0.pc_shfl_0, toRegs
        [(rTid, b32 (g % L.block)),
         (Regs.reg_shfl_0_val, b32 (g % L.block / 32)),
         (rParam2, .ptr 64 false (.param "gemm_kernel_param_2") 0),
         (rParam1, .ptr 64 false (.param "gemm_kernel_param_1") 0),
         (rParam0, .ptr 64 false (.param "gemm_kernel_param_0") 0)],
        none, 0, [], none⟩ := by
    dsimp only [Paths0.path_entry_to_shfl_0, Paths0.path_entry_0]
    pcc_run [execLocalA_prod_move, execLocalA_prod_int,
      sregValue, Launch.oneDim_tidOf hpre.oneDimLaunch.1 g, Dim3.get,
      trunc32_ofNat_lt hx, bv_shr5 hx]
  refine ⟨_, run_rtg (runPath_generic Paths0.path_entry_to_shfl_0_ok hev), ?_, ⟨by decide⟩⟩
  simp only [AtD, Ref.refPcs, sub, reduceCtorEq, ↓reduceIte,
    regParam0_eq, regParam1_eq, regParam2_eq, regTid_eq, regShflVal_eq]
  exact ⟨trivial, trivial, trivial, trivial, rfl, rfl, rfl, rfl, rfl⟩

/-- From PC 70 (`path_mbarInit_17_branch`), compute `clusterFull0` and branch to `.alloc` (warp 0)
or `.fence` (other warps). -/
private theorem from_pointer {P : Params} {L : Launch} {mem0 : Mem0} {g w : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hw12 : w < 12)
    (hpc : t.pc = Paths0.pc_path_mbarInit_17_branch) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none)
    (hp0 : t.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0))
    (hp1 : t.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0))
    (hp2 : t.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0))
    (htid : t.regs rTid = some (b32 (g % L.block)))
    (hw : t.regs Regs.reg_shfl_0_dst = some (b32 w)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g ⟨afterInits w, w⟩ t' := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hcta := cta_lt hpre hg
  have hsb32 : L.sharedBase < 2 ^ 32 := by omega
  have hsb64 : L.sharedBase < 2 ^ 64 := by omega
  have hsb8 : L.sharedBase + 8 < 2 ^ 64 := by omega
  have hoff : (BitVec.ofNat 64 (L.sharedBase + 8)).toNat = L.sharedBase + 8 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsb8
  have h0 : t = ⟨70, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
    state_toRegsOver hpc hsub hacc hflt
  have hc70 : checkCodeTable kernel (Paths0.path_entry_24.take 3) :=
    checkCodeTable_of_slice_extractAt Shard0.shardCode_ok (pcs := [70, 71, 72]) (by kernel_rfl)
  have hev1 : ∃ t1, execPath Prod L g (Paths0.path_entry_24.take 3) t = some t1 ∧
      t1.pc = 73 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs 5 = some (.pred (decide (w ≠ 0))) ∧
      t1.regs 903 = some (b64 L.sharedBase) ∧
      (∀ r ∈ [rParam0, rParam1, rParam2, rTid, Regs.reg_shfl_0_dst], t1.regs r = t.regs r) := by
    rw [h0]; dsimp only [Paths0.path_entry_24, List.take]
    refine ⟨_, by pcc_run_br [execLocalA_prod_int, execLocalA_prod_move,
        execLocalA_prod_cvt_u64_u32,
        hw, Nat.add_zero, trunc32_ofNat_lt hsb32, trunc64_ofNat_lt hsb64],
      rfl, rfl, rfl, rfl,
      by simp [toRegsOver, truncBits]; omega, rfl, ?_⟩
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact over_pres rfl
  obtain ⟨t1, h1, hpc1, hsub1, hacc1, hflt1, hp5_1, h903_1, hfr1⟩ := hev1
  have hcode73 := codeTable_at Paths0.path_entry_24_ok (i := 3) rfl
  have hstep73 : Tau kernel Prod L g t1
      (PTX.next (setReg t1 904
        (.ptr 64 true (.shared (g / L.block) (g / L.block)) (BitVec.ofNat 64 L.sharedBase)))) :=
    out_tau hflt1 (by rw [hpc1]; exact hcode73) rfl rfl
      (exec_cvtaShared (readSharedAddress_bits (cl := false) h903_1 (.inr rfl) hg hcta (by omega))
        (hL := prod_localRule_none (by simp [Assumption.FloatForm.ofOp]) L g t1))
  set t2 := PTX.next (setReg t1 904
    (.ptr 64 true (.shared (g / L.block) (g / L.block)) (BitVec.ofNat 64 L.sharedBase)))
  have hcode74 := codeTable_at Paths0.path_entry_24_ok (i := 4) rfl
  have h904_2 : t2.regs 904 =
      some (.ptr 64 true (.shared (g / L.block) (g / L.block)) (BitVec.ofNat 64 L.sharedBase)) := by
    simp [t2, PTX.next, setReg]
  have hstep74 : Tau kernel Prod L g t2
      (PTX.next (setReg t2 902 (.ptr 64 true (.shared (g / L.block) (g / L.block))
        (BitVec.ofNat 64 (L.sharedBase + 8))))) :=
    out_tau hflt1 (by simp [t2, PTX.next, setReg, hpc1]; exact hcode74) rfl rfl
      (exec_add_sharedPtr (ik := .s) (k := 8) h904_2 (.inr rfl) (by omega) (by decide)
        (hL := prod_localRule_none (by simp [Assumption.FloatForm.ofOp]) L g t2))
  set t3 := PTX.next (setReg t2 902
    (.ptr 64 true (.shared (g / L.block) (g / L.block)) (BitVec.ofNat 64 (L.sharedBase + 8))))
  have hcode75 := codeTable_at Paths0.path_entry_24_ok (i := 5) rfl
  have hstep75 : Tau kernel Prod L g t3 (PTX.next (setReg t3 88 (b32 0))) := by
    refine out_tau hflt1 (by simp [t3, t2, PTX.next, setReg, hpc1]; exact hcode75) rfl rfl ?_
    rw [execLocalA_prod_move, execLocal_move (by rfl)]
    simp [execMove, readValue, readBits, b32, DType.width, truncBits, bind, Except.bind, pure,
      Except.pure]; rfl
  set t4 := PTX.next (setReg t3 88 (b32 0))
  have hcode76 := codeTable_at Paths0.path_entry_24_ok (i := 6) rfl
  have h902_4 : t4.regs 902 =
      some (.ptr 64 true (.shared (g / L.block) (g / L.block))
        (BitVec.ofNat 64 (L.sharedBase + 8))) := by
    simp [t4, t3, PTX.next, setReg]
  have h88_4 : t4.regs 88 = some (b32 0) := by simp [t4, PTX.next, setReg]
  have hl := readSharedAddress_ptr (gen := true) (cl := true) h902_4 (.inr rfl) hg hcta rfl
    (.inl rfl) (.inl rfl) (by rw [hoff]; omega)
  rw [hoff] at hl
  have hstep76 : Tau kernel Prod L g t4
      (PTX.next (setReg t4 rClusterFull0
        (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))))) :=
    out_tau hflt1 (by simp [t4, t3, t2, PTX.next, setReg, hpc1]; exact hcode76) rfl rfl
      (exec_mapa hl (show readBits L g t4 32 (.reg 88) = .ok 0 by
        simp [readBits, readReg, h88_4, b32, truncBits, bind, Except.bind, pure, Except.pure])
        (map_zero hpre hg _)
        (hL := prod_localRule_none (by simp [Assumption.FloatForm.ofOp]) L g t4))
  set t5 := PTX.next (setReg t4 rClusterFull0
    (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
      (BitVec.ofNat 64 (L.sharedBase + 8))))
  have hrtg5 : Relation.ReflTransGen (Tau kernel Prod L g) t t5 :=
    ((((run_rtg (runPath_generic hc70 h1)).tail hstep73).tail hstep74).tail hstep75).tail hstep76
  have hp5_5 : t5.regs 5 = some (.pred (decide (w ≠ 0))) := by
    simp only [t5, t4, t3, t2, PTX.next, setReg]
    rw [Function.update_of_ne (by decide : (5 : Nat) ≠ rClusterFull0),
      Function.update_of_ne (by decide : (5 : Nat) ≠ 88),
      Function.update_of_ne (by decide : (5 : Nat) ≠ 902),
      Function.update_of_ne (by decide : (5 : Nat) ≠ 904), hp5_1]
  have hcf_5 : t5.regs rClusterFull0 =
      some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
        (BitVec.ofNat 64 (L.sharedBase + 8))) := by
    simp [t5, PTX.next, setReg]
  have hpres5 : ∀ r ∈ [rParam0, rParam1, rParam2, rTid, Regs.reg_shfl_0_dst],
      t5.regs r = t.regs r := by
    intro r hr
    have h1' := hfr1 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [t5, t4, t3, t2, PTX.next, setReg]
       rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
         Function.update_of_ne (by decide), Function.update_of_ne (by decide), h1'])
  have h5_over : t5 = ⟨77, toRegsOver [] t5.regs, t5.cf, 0, [], none⟩ :=
    state_toRegsOver (by simp [t5, t4, t3, t2, PTX.next, setReg, hpc1]) hsub1 hacc1 hflt1
  by_cases hw0 : w = 0
  · subst hw0
    have hc77 : checkCodeTable kernel (Paths0.path_entry_24.drop 7 ++ Paths0.path_entry_25) :=
      checkCodeTable_of_slice_extractAt Shard0.shardCode_ok (pcs := [77, 78, 79]) (by kernel_rfl)
    have hev2 : ∃ t', execPath Prod L g (Paths0.path_entry_24.drop 7 ++ Paths0.path_entry_25) t5 =
        some t' ∧ AtD L g ⟨.alloc, 0⟩ t' := by
      rw [h5_over]; dsimp only [Paths0.path_entry_24, Paths0.path_entry_25, List.drop]
      refine ⟨_, by pcc_run [execLocalA_prod_move, hp5_5, Nat.add_zero, trunc32_ofNat_lt hsb32], ?_⟩
      simp only [AtD, Ref.refPcs, sub, reduceCtorEq, ↓reduceIte,
        regParam0_eq, regParam1_eq, regParam2_eq, regTid_eq, regWarp_eq, regClusterFull0_eq,
        regTcAddr_eq, regTcCols_eq]
      exact ⟨trivial, trivial, trivial, trivial,
        over_pres ((hpres5 _ (by simp)).trans hp0),
        over_pres ((hpres5 _ (by simp)).trans hp1),
        over_pres ((hpres5 _ (by simp)).trans hp2),
        over_pres ((hpres5 _ (by simp)).trans htid),
        over_pres ((hpres5 _ (by simp)).trans hw),
        over_pres hcf_5, rfl, rfl⟩
    obtain ⟨t', h2, hat'⟩ := hev2
    exact ⟨t', hrtg5.trans (run_rtg (runPath_generic hc77 h2)), by simpa [afterInits] using hat'⟩
  · have hc77 : checkCodeTable kernel (Paths0.path_entry_24.drop 7) :=
      checkCodeTable_of_slice_extractAt Shard0.shardCode_ok (pcs := [77]) (by kernel_rfl)
    have hp5_t : t5.regs 5 = some (.pred true) := by simpa [hw0] using hp5_5
    have hev2 : ∃ t', execPath Prod L g (Paths0.path_entry_24.drop 7) t5 = some t' ∧
        AtD L g ⟨.fence, w⟩ t' := by
      rw [h5_over]; dsimp only [Paths0.path_entry_24, List.drop]
      refine ⟨_, by pcc_run [execLocalA_prod_bra, hp5_t], ?_⟩
      simp only [AtD, Ref.refPcs, sub, reduceCtorEq, ↓reduceIte,
        regParam0_eq, regParam1_eq, regParam2_eq, regTid_eq, regWarp_eq, regClusterFull0_eq]
      exact ⟨trivial, trivial, trivial, trivial,
        over_pres ((hpres5 _ (by simp)).trans hp0),
        over_pres ((hpres5 _ (by simp)).trans hp1),
        over_pres ((hpres5 _ (by simp)).trans hp2),
        over_pres ((hpres5 _ (by simp)).trans htid),
        over_pres ((hpres5 _ (by simp)).trans hw),
        over_pres hcf_5⟩
    obtain ⟨t', h2, hat'⟩ := hev2
    exact ⟨t', hrtg5.trans (run_rtg (runPath_generic hc77 h2)),
      by simpa [afterInits, hw0] using hat'⟩

/-- From PC 20 (`path_entry_branch`), test for thread 0 and reach `.init 0` or `afterInits w`. -/
private theorem from_tid {P : Params} {L : Launch} {mem0 : Mem0} {g w : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hw12 : w < 12)
    (hpc : t.pc = Paths0.pc_path_entry_branch) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none)
    (hp0 : t.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0))
    (hp1 : t.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0))
    (hp2 : t.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0))
    (htid : t.regs rTid = some (b32 (g % L.block)))
    (hw : t.regs Regs.reg_shfl_0_dst = some (b32 w)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g ⟨afterElect L g w, w⟩ t' := by
  have hx := tid_lt (g := g) hpre
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hsb32 : L.sharedBase < 2 ^ 32 := by omega
  have hsb8 : L.sharedBase + 8 < 2 ^ 32 := by omega
  have htidN := htid; norm_reg htidN
  have h0 : t = ⟨20, toRegsOver [] t.regs, t.cf, 0, [], none⟩ :=
    state_toRegsOver hpc hsub hacc hflt
  by_cases h0t : g % L.block = 0
  · have hc : checkCodeTable kernel
        (Paths0.path_entry_branch ++ Paths0.path_entry_fall_to_mbarInit_0) :=
      checkCodeTable_of_slice_extractAt Shard0.shardCode_ok
        (pcs := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]) (by kernel_rfl)
    have hneq : decide (g % L.block ≠ 0) = false := by simp [h0t]
    have hev : ∃ t', execPath Prod L g
        (Paths0.path_entry_branch ++ Paths0.path_entry_fall_to_mbarInit_0) t = some t' ∧
        AtD L g ⟨.init 0, w⟩ t' := by
      rw [h0]
      dsimp only [Paths0.path_entry_branch, Paths0.path_entry_5,
        Paths0.path_entry_fall_to_mbarInit_0, Paths0.path_entry_6]
      refine ⟨_, by pcc_run_br [execLocalA_prod_move, execLocalA_prod_int,
          sregValue, Launch.oneDim_tidOf hpre.oneDimLaunch.1 g, hpre.oneDimLaunch.1.1, Dim3.get,
          htidN, tid_or (L := L) hx, ne_zero_bits hx, ne_zero_bits_raw hx, hneq,
          Nat.add_zero, trunc32_ofNat_lt hsb32, add_ofNat_32 hsb8, add_ofNat_32_raw hsb8], ?_⟩
      have hi0A : regInitAddr 0 = Regs.reg_mbarInit_0_addr := by
        simp [regInitAddr, mbarInitAddrAt, Ref.refPcs, Shard0.code_mbarInit_0,
          Shard0.instr_mbarInit_0]
      have hi0C : regInitCnt 0 = Regs.reg_mbarInit_0_val := regInitOne_eq
      simp only [AtD, initOff, initCount,
        regParam0_eq, regParam1_eq, regParam2_eq, regTid_eq, regWarp_eq, regSmemBase_eq,
        hi0A, hi0C]
      exact ⟨rfl, rfl, trivial, trivial,
        over_pres hp0, over_pres hp1, over_pres hp2, over_pres htid, over_pres hw,
        rfl, rfl,
        by
          simp only [toRegsOver, b32]
          exact congrArg (some ∘ Value.bits 32) (add_ofNat_32_raw hsb8),
        rfl⟩
    obtain ⟨t', h1, hat'⟩ := hev
    exact ⟨t', run_rtg (runPath_generic hc h1), by simpa [afterElect, first, h0t] using hat'⟩
  · have hneq : decide (g % L.block ≠ 0) = true := by simp [h0t]
    have hev : ∃ t1, execPath Prod L g Paths0.path_entry_branch t = some t1 ∧
        t1.pc = Paths0.pc_path_mbarInit_17_branch ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
        t1.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
        t1.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
        t1.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
        t1.regs rTid = some (b32 (g % L.block)) ∧
        t1.regs Regs.reg_shfl_0_dst = some (b32 w) := by
      rw [h0]; dsimp only [Paths0.path_entry_branch, Paths0.path_entry_5]
      refine ⟨_, by pcc_run_br [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra,
          sregValue, Launch.oneDim_tidOf hpre.oneDimLaunch.1 g, hpre.oneDimLaunch.1.1, Dim3.get,
          htidN, tid_or (L := L) hx, ne_zero_bits hx, ne_zero_bits_raw hx, hneq], ?_⟩
      exact ⟨rfl, rfl, rfl, rfl,
        over_pres hp0, over_pres hp1, over_pres hp2, over_pres htid, over_pres hw⟩
    obtain ⟨t1, h1, hpc1, hsub1, hacc1, hflt1, hp0_1, hp1_1, hp2_1, htid_1, hw_1⟩ := hev
    obtain ⟨t2, h2, hat2⟩ :=
      from_pointer hpre hg hw12 hpc1 hsub1 hacc1 hflt1 hp0_1 hp1_1 hp2_1 htid_1 hw_1
    exact ⟨t2, (run_rtg (runPath_generic Paths0.path_entry_branch_ok h1)).trans h2,
      by simpa [afterElect, first, h0t] using hat2⟩

/-! ### 5. Event specifications for all 12 prologue sites & `allocWrite_no_wr` -/

/-- `allocWrite` never produces a plain `.write` template (it produces `.tcAllocStore`). -/
theorem allocWrite_no_wr {L : Launch} {g : Nat} {p : D} {t : TState}
    {a : Acc} {bs : List Byte} {u : TState}
    (hs : p.site = .allocWrite) (hat : AtD L g p t) :
    out kernel Prod L g t ≠ .ev (.write a bs u) := by
  intro hout
  have hpc : t.pc = Shard0.pc_tc_0 := by rw [hat.1, hs]; rfl
  have hsub : t.sub ≠ 0 := by simp [hat.2.1, sub, hs]
  rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hpc]; exact Shard0.code_tc_0) rfl rfl] at hout
  have htmpl : (∃ f, eventTmpl Prod L g t Shard0.instr_tc_0.op = .ub f) ∨
      ∃ dst u', eventTmpl Prod L g t Shard0.instr_tc_0.op = .tcAllocStore dst u' := by
    simp only [Shard0.instr_tc_0, eventTmpl, tcTmpl, hsub, ↓reduceIte, ofExec, bind, Except.bind,
      pure, Except.pure]
    split_ifs
    · cases effAddr L g t .shared 90 0 with
      | error _ => exact .inl ⟨_, rfl⟩
      | ok dst =>
        cases readBits L g t 32 (.reg 91) with
        | error _ => exact .inl ⟨_, rfl⟩
        | ok n =>
          by_cases h1 : dst.addr % 4 = 0
          · by_cases h2 : Tmem.validColumns n.toNat = true
            · exact .inr ⟨dst, { t with pc := t.pc + 1, sub := 0 }, by simp [h1, h2]⟩
            · exact .inl ⟨.badValue, by simp [h1, h2, throw]; rfl⟩
          · exact .inl ⟨.misaligned, by simp [h1, throw]; rfl⟩
    · exact .inl ⟨_, rfl⟩
  rcases htmpl with ⟨f, hf⟩ | ⟨dst, u', hf⟩ <;> rw [hf] at hout <;> cases hout

/-- Event spec for `.shfl`: full-mask `shfl.sync.idx.b32` broadcasting `g % L.block / 32`. -/
theorem event_shfl {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (hpre : Pre P L mem0) (hs : d.site = .shfl) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ recv ok,
      e = ⟨Ref.refPcs.proPc .shfl, .shfl .idx (b32 (g % L.block / 32)) 0 31 recv ok⟩ ∧
      o = some (PTX.next (setReg (setReg t regWarp recv) regShflPred (.pred ok))) := by
  obtain ⟨s, w⟩ := d; simp only at hs hat hc hf; subst hs
  have hb32 : L.block % 32 = 0 := by rw [hpre.block]
  have hva : t.regs Regs.reg_shfl_0_val = some (b32 (g % L.block / 32)) := by
    simpa [AtD, regShflVal_eq] using hat.2.2.2.2.2.2.2.2
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    simp [readBits, truncBits, pure, Except.pure]
  have ha : readValue L g t 32 (.reg Regs.reg_shfl_0_val) = .ok (b32 (g % L.block / 32)) := by
    simp [readValue, readReg, hva, b32, pure, Except.pure]
  have hb : readBits L g t 32 (.imm 0) = .ok 0 := by simp [readBits, truncBits, pure, Except.pure]
  have hcv : readBits L g t 32 (.imm 31) = .ok 31 := by
    simp [readBits, truncBits, pure, Except.pure]
  rw [regWarp_eq, regShflPred_eq]
  exact site_shfl_idx (p := some Regs.reg_shfl_0_dst1) hc Shard0.code_shfl_0 hm (by decide) hb32
    ha rfl hb hcv hf

/-- Event spec for `.elect`: full-mask `elect.sync` in warp 0. -/
theorem event_elect {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState}
    (hs : d.site = .elect) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ inst leader,
      e = ⟨Ref.refPcs.proPc .elect, .elect (2 ^ 32 - 1) inst leader⟩ ∧
      o = some (PTX.next (setReg t regElectPred (.pred (laneOf L g == leader)))) := by
  obtain ⟨s, w⟩ := d; simp only at hs hat hc hf; subst hs
  have hmk : t.regs Regs.reg_elect_0_val = some (b32 4294967295) := by
    simpa [AtD, regElectMask_eq] using hat.2.2.2.2.2.2.2.2.2.2
  have hm : readBits L g t 32 (.reg Regs.reg_elect_0_val) = .ok (BitVec.ofNat 64 4294967295) := by
    simp [readBits, readReg, hmk, b32, truncBits, bind, Except.bind, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 4294967295).toNat (laneOf L g) := by
    have hbit : ∀ k < 32, electMember (BitVec.ofNat 64 4294967295).toNat k := by decide +kernel
    exact hbit _ (Nat.mod_lt _ (by decide))
  rw [regElectPred_eq]
  exact site_elect hc Shard0.code_elect_0 hm hmem hf

/-- Event spec for `.init i` (parametric over `i : Fin 18`, zero `fin_cases`). -/
theorem event_init {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (hpre : Pre P L mem0) (i : Fin 18) (hs : d.site = .init i) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.proPc (.init i), .mbInit (initLoc L g i) (initCount i)⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hat hc hf; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have ⟨hoffLe, hoff8, hcntPos, hcntLt⟩ := decide_eq_true_eq.mp (checkAll_sound initOffCount_all i)
  have haddr : t.regs (regInitAddr i) = some (b32 (L.sharedBase + initOff i)) :=
    hat.2.2.2.2.2.2.2.2.2.2.2.1
  have hcnt : t.regs (regInitCnt i) = some (b32 (initCount i)) :=
    hat.2.2.2.2.2.2.2.2.2.2.2.2
  have hml := mbarLoc_b32 (L := L) (g := g) haddr (by omega)
    (by have := hpre.sharedAlignment; omega)
  have hrc : readBits L g t 32 (.reg (regInitCnt i)) = .ok (BitVec.ofNat 64 (initCount i)) :=
    readBits_b32 hcnt (by omega)
  have hcn : (BitVec.ofNat 64 (initCount i)).toNat = initCount i := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  obtain rfl := Option.some.inj (hc.symm.trans (code_init i))
  have htmpl : eventTmpl Prod L g t (.mbarInit (regInitAddr i) 0 (.reg (regInitCnt i))) =
      .mbInit (initLoc L g i) (initCount i) (PTX.next t) := by
    simp only [eventTmpl, tmaTmpl, hml, hrc, hcn,
      show 0 < initCount i ∧ initCount i < 2 ^ 20 from ⟨hcntPos, hcntLt⟩,
      bind, Except.bind, pure, Except.pure, ofExec, widenMbarScope, initLoc]
    split <;> rfl
  rw [htmpl] at hf; exact hf

/-- Event spec for `.alloc`: `tcgen05.alloc.cta_group::2` of 512 columns at `sharedBase`. -/
theorem event_alloc {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (hpre : Pre P L mem0) (hs : d.site = .alloc) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.proPc .alloc,
        .tc (.resource .two (some ⟨.shared, g / L.block, L.sharedBase⟩) (.alloc 512))⟩ ∧
      o = some (if laneOf L g = 0 then { t with sub := 1 } else PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hat hc hf; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hsub : t.sub = 0 := by simpa [sub] using hat.2.1
  have haddr : t.regs Regs.reg_tc_0_addr = some (b32 L.sharedBase) := by
    simpa [AtD, regTcAddr_eq] using hat.2.2.2.2.2.2.2.2.2.2.1
  have hcols : t.regs Regs.reg_tc_0_val = some (b32 512) := by
    simpa [AtD, regTcCols_eq] using hat.2.2.2.2.2.2.2.2.2.2.2
  have hd : effAddr L g t .shared Regs.reg_tc_0_addr 0 =
      .ok ⟨.shared, g / L.block, L.sharedBase⟩ := by
    simp only [effAddr, sharedEffAddr, readReg, haddr, b32, readBits, bind, Except.bind, pure,
      Except.pure]
    congr 2
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
      show (BitVec.ofInt 64 0).toNat = 0 from rfl, Nat.add_zero]
    omega
  have hn : readBits L g t 32 (.reg Regs.reg_tc_0_val) = .ok (BitVec.ofNat 64 512) :=
    readBits_b32 hcols (by decide)
  exact site_tc_alloc hc Shard0.code_tc_0 (by rw [hpre.block]) hd hn
    (by have := hpre.sharedAlignment; dsimp; omega) (by decide) hsub hf

/-- Event spec for `.allocWrite`: lane 0's 4-byte shared store of the allocated TMEM column. -/
theorem event_allocWrite {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (hpre : Pre P L mem0) (hs : d.site = .allocWrite) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ col, col < 2 ^ 16 ∧
      e = ⟨Ref.refPcs.proPc .allocWrite,
        .wr { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 }
          (Value.bits 32 (BitVec.ofNat 64 col)).toBytes⟩ ∧
      o = some { t with pc := t.pc + 1, sub := 0 } := by
  obtain ⟨s, w⟩ := d; simp only at hs hat hc hf; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hsub : t.sub ≠ 0 := by simp [hat.2.1, sub]
  have haddr : t.regs Regs.reg_tc_0_addr = some (b32 L.sharedBase) := by
    simpa [AtD, regTcAddr_eq] using hat.2.2.2.2.2.2.2.2.2.2.1
  have hcols : t.regs Regs.reg_tc_0_val = some (b32 512) := by
    simpa [AtD, regTcCols_eq] using hat.2.2.2.2.2.2.2.2.2.2.2
  have hd : effAddr L g t .shared Regs.reg_tc_0_addr 0 =
      .ok ⟨.shared, g / L.block, L.sharedBase⟩ := by
    simp only [effAddr, sharedEffAddr, readReg, haddr, b32, readBits, bind, Except.bind, pure,
      Except.pure]
    congr 2
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
      show (BitVec.ofInt 64 0).toNat = 0 from rfl, Nat.add_zero]
    omega
  have hn : readBits L g t 32 (.reg Regs.reg_tc_0_val) = .ok (BitVec.ofNat 64 512) :=
    readBits_b32 hcols (by decide)
  exact site_tc_alloc_store hc Shard0.code_tc_0 (by rw [hpre.block]) hd hn
    (by have := hpre.sharedAlignment; dsimp; omega) (by decide) hsub hf

/-- Event spec for `.warpBar`: full-mask `bar.warp.sync`. -/
theorem event_warpBar {L : Launch} {g : Nat} {d : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (hs : d.site = .warpBar)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ inst, e = ⟨Ref.refPcs.proPc .warpBar, .warpBar (2 ^ 32 - 1) inst⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_bar_0)
  have hm : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 := by decide
  have hmem : electMember (2 ^ 32 - 1) (laneOf L g) := by
    have hbit : ∀ k < 32, electMember (2 ^ 32 - 1) k := by decide +kernel
    exact hbit _ (Nat.mod_lt _ (by decide))
  have htmpl : eventTmpl Prod L g t Shard0.instr_bar_0.op = .warpBar (2 ^ 32 - 1) (PTX.next t) := by
    simp only [Shard0.instr_bar_0, eventTmpl, warpTmpl, WarpInstr.rule, warpBarTmpl, readBits,
      hm, hmem, ↓reduceIte, pure, Except.pure]
  rw [htmpl] at hf; exact hf

/-- Event spec for `.fence`: `fence.proxy.async.shared::cta`. -/
theorem event_fence {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState}
    (hs : d.site = .fence)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.proPc .fence, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  exact site_fence_proxy hc Shard0.code_fence_0 hf

/-- Event spec for `.fenceInit`: `fence.mbarrier_init.release.cluster`. -/
theorem event_fenceInit {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState}
    (hs : d.site = .fenceInit)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.proPc .fenceInit, .fenceMbarInit⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  exact site_fence_mbar_init hc Shard0.code_fence_1 hf

/-- Event spec for `.arrive`: `barrier.cluster.arrive.relaxed.aligned`. -/
theorem event_arrive {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState}
    (hs : d.site = .arrive)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.proPc .arrive, .cluster (.arrive true true)⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  exact site_cluster hc Shard0.code_bar_1 hf

/-- Event spec for `.wait`: `barrier.cluster.wait.acquire.aligned`. -/
theorem event_wait {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState}
    (hs : d.site = .wait)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.proPc .wait, .cluster (.wait true)⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  exact site_cluster hc Shard0.code_bar_2 hf

/-- Event spec for `.setMaxReg`: `setmaxnreg.dec.sync.aligned.u32 56`. -/
theorem event_setMaxReg {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState}
    (hs : d.site = .setMaxReg)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ inst, e = ⟨Ref.refPcs.proPc .setMaxReg, .setMaxReg false 56 inst⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨s, w⟩ := d; simp only at hs hc hf; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_setMaxReg_0)
  exact hf

/-- Event spec for `.roleElect`: full-mask `elect.sync` in warp 11. -/
theorem event_roleElect {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState}
    (hs : d.site = .roleElect) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ inst leader,
      e = ⟨Ref.refPcs.proPc .roleElect, .elect (2 ^ 32 - 1) inst leader⟩ ∧
      o = some (PTX.next (setReg t regRoleElectPred (.pred (laneOf L g == leader)))) := by
  obtain ⟨s, w⟩ := d; simp only at hs hat hc hf; subst hs
  have hmk : t.regs Regs.reg_elect_1_val = some (b32 4294967295) := by
    simpa [AtD, regRoleElectMask_eq] using hat.2.2.2.2.2.2.2.2.2.2.2
  have hm : readBits L g t 32 (.reg Regs.reg_elect_1_val) = .ok (BitVec.ofNat 64 4294967295) := by
    simp [readBits, readReg, hmk, b32, truncBits, bind, Except.bind, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 4294967295).toNat (laneOf L g) := by
    have hbit : ∀ k < 32, electMember (BitVec.ofNat 64 4294967295).toNat k := by decide +kernel
    exact hbit _ (Nat.mod_lt _ (by decide))
  rw [regRoleElectPred_eq]
  exact site_elect hc Shard0.code_elect_1 hm hmem hf

/-- No prologue site triggers UB under `Pre P L mem0` and `AtD L g d t`. -/
theorem no_ub {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    (hpre : Pre P L mem0) (hat : AtD L g d t) :
    ∀ f, out kernel Prod L g t ≠ .ev (.ub f) := by
  intro f hout
  obtain ⟨s, w⟩ := d
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  cases s with
  | shfl =>
    have hpc : t.pc = Shard0.pc_shfl_0 := hat.1
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hpc]; exact Shard0.code_shfl_0) rfl rfl] at hout
    have hva : t.regs Regs.reg_shfl_0_val = some (b32 (g % L.block / 32)) := by
      simpa [AtD, regShflVal_eq] using hat.2.2.2.2.2.2.2.2
    have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
      simp [readBits, truncBits, pure, Except.pure]
    have ha : readValue L g t 32 (.reg Regs.reg_shfl_0_val) = .ok (b32 (g % L.block / 32)) := by
      simp [readValue, readReg, hva, b32, pure, Except.pure]
    have hb : readBits L g t 32 (.imm 0) = .ok 0 := by simp [readBits, truncBits, pure, Except.pure]
    have hcv : readBits L g t 32 (.imm 31) = .ok 31 := by
      simp [readBits, truncBits, pure, Except.pure]
    rw [tmpl_shfl_idx (p := some Regs.reg_shfl_0_dst1) Shard0.code_shfl_0 Shard0.code_shfl_0
      hm (by decide) (by rw [hpre.block]) ha rfl hb hcv] at hout
    cases hout
  | elect =>
    have hpc : t.pc = Shard0.pc_elect_0 := hat.1
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hpc]; exact Shard0.code_elect_0) rfl rfl] at hout
    have hmk : t.regs Regs.reg_elect_0_val = some (b32 4294967295) := by
      simpa [AtD, regElectMask_eq] using hat.2.2.2.2.2.2.2.2.2.2
    have hm : readBits L g t 32 (.reg Regs.reg_elect_0_val) = .ok (BitVec.ofNat 64 4294967295) := by
      simp [readBits, readReg, hmk, b32, truncBits, bind, Except.bind, pure, Except.pure]
    have hmem : electMember (BitVec.ofNat 64 4294967295).toNat (laneOf L g) := by
      have hbit : ∀ k < 32, electMember (BitVec.ofNat 64 4294967295).toNat k := by decide +kernel
      exact hbit _ (Nat.mod_lt _ (by decide))
    rw [tmpl_elect Shard0.code_elect_0 Shard0.code_elect_0 hm hmem] at hout; cases hout
  | init i =>
    have hpc : t.pc = Ref.refPcs.proPc (.init i) := hat.1
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hpc]; exact code_init i) rfl rfl] at hout
    have ⟨hoffLe, hoff8, hcntPos, hcntLt⟩ :=
      decide_eq_true_eq.mp (checkAll_sound initOffCount_all i)
    have hml := mbarLoc_b32 (L := L) (g := g) hat.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
      (by have := hpre.sharedAlignment; omega)
    have hrc : readBits L g t 32 (.reg (regInitCnt i)) = .ok (BitVec.ofNat 64 (initCount i)) :=
      readBits_b32 hat.2.2.2.2.2.2.2.2.2.2.2.2 (by omega)
    have hcn : (BitVec.ofNat 64 (initCount i)).toNat = initCount i := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have htmpl : eventTmpl Prod L g t (.mbarInit (regInitAddr i) 0 (.reg (regInitCnt i))) =
        .mbInit (initLoc L g i) (initCount i) (PTX.next t) := by
      simp only [eventTmpl, tmaTmpl, hml, hrc, hcn,
        show 0 < initCount i ∧ initCount i < 2 ^ 20 from ⟨hcntPos, hcntLt⟩,
        bind, Except.bind, pure, Except.pure, ofExec, widenMbarScope, initLoc]
      split <;> rfl
    rw [htmpl] at hout; cases hout
  | alloc =>
    have hpc : t.pc = Shard0.pc_tc_0 := hat.1
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hpc]; exact Shard0.code_tc_0) rfl rfl] at hout
    have hsub : t.sub = 0 := by simpa [sub] using hat.2.1
    have haddr : t.regs Regs.reg_tc_0_addr = some (b32 L.sharedBase) := by
      simpa [AtD, regTcAddr_eq] using hat.2.2.2.2.2.2.2.2.2.2.1
    have hcols : t.regs Regs.reg_tc_0_val = some (b32 512) := by
      simpa [AtD, regTcCols_eq] using hat.2.2.2.2.2.2.2.2.2.2.2
    have hd : effAddr L g t .shared Regs.reg_tc_0_addr 0 =
        .ok ⟨.shared, g / L.block, L.sharedBase⟩ := by
      simp only [effAddr, sharedEffAddr, readReg, haddr, b32, readBits, bind, Except.bind, pure,
        Except.pure]
      congr 2
      simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
        show (BitVec.ofInt 64 0).toNat = 0 from rfl, Nat.add_zero]
      omega
    rw [tmpl_tc_alloc Shard0.code_tc_0 Shard0.code_tc_0 (by rw [hpre.block]) hd
      (readBits_b32 hcols (by decide)) (by have := hpre.sharedAlignment; dsimp; omega)
      (by decide) hsub] at hout
    cases hout
  | allocWrite =>
    have hpc : t.pc = Shard0.pc_tc_0 := hat.1
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hpc]; exact Shard0.code_tc_0) rfl rfl] at hout
    have hsub : t.sub ≠ 0 := by simp [hat.2.1, sub]
    have haddr : t.regs Regs.reg_tc_0_addr = some (b32 L.sharedBase) := by
      simpa [AtD, regTcAddr_eq] using hat.2.2.2.2.2.2.2.2.2.2.1
    have hcols : t.regs Regs.reg_tc_0_val = some (b32 512) := by
      simpa [AtD, regTcCols_eq] using hat.2.2.2.2.2.2.2.2.2.2.2
    have hd : effAddr L g t .shared Regs.reg_tc_0_addr 0 =
        .ok ⟨.shared, g / L.block, L.sharedBase⟩ := by
      simp only [effAddr, sharedEffAddr, readReg, haddr, b32, readBits, bind, Except.bind, pure,
        Except.pure]
      congr 2
      simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
        show (BitVec.ofInt 64 0).toNat = 0 from rfl, Nat.add_zero]
      omega
    rw [tmpl_tc_alloc_store Shard0.code_tc_0 Shard0.code_tc_0 (by rw [hpre.block]) hd
      (readBits_b32 hcols (by decide)) (by have := hpre.sharedAlignment; dsimp; omega)
      (by decide) hsub] at hout
    cases hout
  | warpBar =>
    have hpc : t.pc = Shard0.pc_bar_0 := hat.1
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hpc]; exact Shard0.code_bar_0) rfl rfl] at hout
    have hm : (truncBits 32 (BitVec.ofInt 64 (-1))).toNat = 2 ^ 32 - 1 := by decide
    have hmem : electMember (2 ^ 32 - 1) (laneOf L g) := by
      have hbit : ∀ k < 32, electMember (2 ^ 32 - 1) k := by decide +kernel
      exact hbit _ (Nat.mod_lt _ (by decide))
    have htmpl : eventTmpl Prod L g t Shard0.instr_bar_0.op =
        .warpBar (2 ^ 32 - 1) (PTX.next t) := by
      simp only [Shard0.instr_bar_0, eventTmpl, warpTmpl, WarpInstr.rule, warpBarTmpl, readBits,
        hm, hmem, ↓reduceIte, pure, Except.pure]
    rw [htmpl] at hout; cases hout
  | fence =>
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hat.1]; exact Shard0.code_fence_0) rfl rfl,
      tmpl_fence_proxy Shard0.code_fence_0 Shard0.code_fence_0] at hout; cases hout
  | fenceInit =>
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hat.1]; exact Shard0.code_fence_1) rfl rfl,
      tmpl_fence_mbar_init Shard0.code_fence_1 Shard0.code_fence_1] at hout; cases hout
  | arrive =>
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hat.1]; exact Shard0.code_bar_1) rfl rfl,
      tmpl_cluster Shard0.code_bar_1 Shard0.code_bar_1] at hout; cases hout
  | wait =>
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hat.1]; exact Shard0.code_bar_2) rfl rfl,
      tmpl_cluster Shard0.code_bar_2 Shard0.code_bar_2] at hout; cases hout
  | setMaxReg =>
    rw [PTX.Proof.out_event hat.2.2.2.1
      (by rw [hat.1]; exact Shard0.code_setMaxReg_0) rfl rfl] at hout
    cases hout
  | roleElect =>
    have hpc : t.pc = Shard0.pc_elect_1 := hat.1
    rw [PTX.Proof.out_event hat.2.2.2.1 (by rw [hpc]; exact Shard0.code_elect_1) rfl rfl] at hout
    have hmk : t.regs Regs.reg_elect_1_val = some (b32 4294967295) := by
      simpa [AtD, regRoleElectMask_eq] using hat.2.2.2.2.2.2.2.2.2.2.2
    have hm : readBits L g t 32 (.reg Regs.reg_elect_1_val) = .ok (BitVec.ofNat 64 4294967295) := by
      simp [readBits, readReg, hmk, b32, truncBits, bind, Except.bind, pure, Except.pure]
    have hmem : electMember (BitVec.ofNat 64 4294967295).toNat (laneOf L g) := by
      have hbit : ∀ k < 32, electMember (BitVec.ofNat 64 4294967295).toNat k := by decide +kernel
      exact hbit _ (Nat.mod_lt _ (by decide))
    rw [tmpl_elect Shard0.code_elect_1 Shard0.code_elect_1 hm hmem] at hout; cases hout

/-! ### 6. Intra-prologue transitions (`step_pro`) -/

/-- For every prologue state `d` whose `next` stays in `.inl p'`, local steps from `u` reach
`AtD L g p' t'` with `Inv p'`. -/
theorem step_pro {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d p' : D}
    {t u : TState} {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hn : next L g d e = some (some (.inl p'))) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g p' t' ∧ Inv p' := by
  obtain ⟨s, w0⟩ := d
  cases s with
  | shfl =>
    obtain ⟨recv, ok, rfl, hu⟩ := event_shfl hpre rfl hat hc hf
    rw [regWarp_eq, regShflPred_eq] at hu
    obtain rfl := Option.some.inj hu.symm
    cases recv with
    | bits wd v =>
      simp only [next] at hn
      split_ifs at hn with hv hv0
      · obtain ⟨rfl, hv12⟩ := hv
        simp only [Option.some.injEq, Sum.inl.injEq] at hn
        subst hn
        have hrecv : Value.bits 32 v = b32 0 := by
          simp only [b32]; congr 1; exact BitVec.eq_of_toNat_eq (by simpa using hv0)
        rw [hrecv]
        obtain ⟨hpc, hsub, hacc, hflt, hp0, hp1, hp2, htid, _⟩ := hat
        simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
        rw [regParam0_eq] at hp0; rw [regParam1_eq] at hp1; rw [regParam2_eq] at hp2
        rw [regTid_eq] at htid
        have hu_over := next_setReg2_toRegsOver (t := t) (pc := 6)
          (r1 := Regs.reg_shfl_0_dst) (r2 := Regs.reg_shfl_0_dst1)
          (v1 := b32 0) (v2 := .pred ok) (by rw [hpc]; rfl) hsub hacc hflt
        have hcode : checkCodeTable kernel
            (Paths0.path_shfl_0_branch ++ Paths0.path_shfl_0_fall_to_elect_0) :=
          checkCodeTable_of_slice_extractAt Shard0.shardCode_ok
            (pcs := [6, 7, 8, 9]) (by kernel_rfl)
        have hev : ∃ t', execPath Prod L g
            (Paths0.path_shfl_0_branch ++ Paths0.path_shfl_0_fall_to_elect_0)
            (PTX.next (setReg (setReg t Regs.reg_shfl_0_dst (b32 0))
              Regs.reg_shfl_0_dst1 (.pred ok))) = some t' ∧ AtD L g ⟨.elect, 0⟩ t' := by
          rw [hu_over]
          dsimp only [Paths0.path_shfl_0_branch, Paths0.path_entry_1,
            Paths0.path_shfl_0_fall_to_elect_0, Paths0.path_entry_2]
          refine ⟨_, by pcc_run_br [execLocalA_prod_int, execLocalA_prod_move], ?_⟩
          simp only [AtD, Ref.refPcs, sub, reduceCtorEq, ↓reduceIte,
            regParam0_eq, regParam1_eq, regParam2_eq, regTid_eq, regWarp_eq,
            regElectFlag_eq, regElectMask_eq]
          exact ⟨trivial, trivial, trivial, trivial,
            over_pres hp0, over_pres hp1, over_pres hp2, over_pres htid,
            rfl, rfl, rfl⟩
        obtain ⟨t', h1, hat'⟩ := hev
        exact ⟨t', run_rtg (runPath_generic hcode h1), by simpa [hv0] using hat', ⟨by omega⟩⟩
      · obtain ⟨rfl, hv12⟩ := hv
        simp only [Option.some.injEq, Sum.inl.injEq] at hn
        subst hn
        obtain ⟨w, hw⟩ : ∃ w, v.toNat = w := ⟨_, rfl⟩
        have hw12 : w < 12 := hw ▸ hv12
        have hw0' : w ≠ 0 := hw ▸ hv0
        have hrecv : Value.bits 32 v = b32 w := by rw [← hw]; simp [b32]
        rw [hrecv]
        obtain ⟨hpc, hsub, hacc, hflt, hp0, hp1, hp2, htid, _⟩ := hat
        simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
        rw [regParam0_eq] at hp0; rw [regParam1_eq] at hp1; rw [regParam2_eq] at hp2
        rw [regTid_eq] at htid
        have hu_over := next_setReg2_toRegsOver (t := t) (pc := 6)
          (r1 := Regs.reg_shfl_0_dst) (r2 := Regs.reg_shfl_0_dst1)
          (v1 := b32 w) (v2 := .pred ok) (by rw [hpc]; rfl) hsub hacc hflt
        have hneq : decide (w ≠ 0) = true := by simp [hw0']
        have hev : ∃ t1, execPath Prod L g Paths0.path_shfl_0_branch
            (PTX.next (setReg (setReg t Regs.reg_shfl_0_dst (b32 w))
              Regs.reg_shfl_0_dst1 (.pred ok))) = some t1 ∧
            t1.pc = Paths0.pc_path_entry_branch ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            t1.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
            t1.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
            t1.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
            t1.regs rTid = some (b32 (g % L.block)) ∧
            t1.regs Regs.reg_shfl_0_dst = some (b32 w) := by
          rw [hu_over]; dsimp only [Paths0.path_shfl_0_branch, Paths0.path_entry_1]
          refine ⟨_, by pcc_run_br [execLocalA_prod_int, execLocalA_prod_bra,
              ne_zero_bits (show w < 2 ^ 32 by omega), hneq], ?_⟩
          exact ⟨rfl, rfl, rfl, rfl,
            over_pres hp0, over_pres hp1, over_pres hp2, over_pres htid, rfl⟩
        obtain ⟨t1, h1, hpc1, hsub1, hacc1, hflt1, hp0_1, hp1_1, hp2_1, htid_1, hw_1⟩ := hev
        obtain ⟨t2, h2, hat2⟩ :=
          from_tid hpre hg hw12 hpc1 hsub1 hacc1 hflt1 hp0_1 hp1_1 hp2_1 htid_1 hw_1
        exact ⟨t2, (run_rtg (runPath_generic Paths0.path_shfl_0_branch_ok h1)).trans h2,
          by simpa [hw] using hat2, ⟨by omega⟩⟩
      · simp at hn
    | _ => simp [next] at hn
  | elect =>
    obtain ⟨inst, leader, rfl, hu⟩ := event_elect rfl hat hc hf
    rw [regElectPred_eq] at hu
    obtain rfl := Option.some.inj hu.symm
    simp only [next, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
    obtain ⟨hpc, hsub, hacc, hflt, hp0, hp1, hp2, htid, hw, hfl, _⟩ := hat
    simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
    rw [regParam0_eq] at hp0; rw [regParam1_eq] at hp1; rw [regParam2_eq] at hp2
    rw [regTid_eq] at htid; rw [regWarp_eq] at hw; rw [regElectFlag_eq] at hfl
    have hflN := hfl; norm_reg hflN
    have hp0N := hp0; norm_reg hp0N
    have hp1N := hp1; norm_reg hp1N
    have hp2N := hp2; norm_reg hp2N
    have hu_over := next_setReg_toRegsOver (t := t) (pc := 11) (r := Regs.reg_elect_0_dst)
      (v := .pred (laneOf L g == leader)) (by rw [hpc]; rfl) hsub hacc hflt
    have hto20 : ∃ t1, Relation.ReflTransGen (Tau kernel Prod L g)
        (PTX.next (setReg t Regs.reg_elect_0_dst (.pred (laneOf L g == leader)))) t1 ∧
        t1.pc = Paths0.pc_path_entry_branch ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
        t1.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
        t1.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
        t1.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
        t1.regs rTid = some (b32 (g % L.block)) ∧
        t1.regs Regs.reg_shfl_0_dst = some (b32 w0) := by
      cases hb : (laneOf L g == leader)
      · rw [hb] at hu_over
        have hev : ∃ t1, execPath Prod L g Paths0.path_elect_0_branch
            (PTX.next (setReg t Regs.reg_elect_0_dst (.pred false))) = some t1 ∧
            t1.pc = Paths0.pc_path_entry_branch ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            t1.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
            t1.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
            t1.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
            t1.regs rTid = some (b32 (g % L.block)) ∧
            t1.regs Regs.reg_shfl_0_dst = some (b32 w0) := by
          rw [hu_over]; dsimp only [Paths0.path_elect_0_branch, Paths0.path_entry_3]
          refine ⟨_, by pcc_run_br [execLocalA_prod_int, execLocalA_prod_bra,
              hflN, eq_zero_zero], ?_⟩
          exact ⟨rfl, rfl, rfl, rfl,
            over_pres hp0, over_pres hp1, over_pres hp2, over_pres htid, over_pres hw⟩
        obtain ⟨t1, h1, rest⟩ := hev
        exact ⟨t1, run_rtg (runPath_generic Paths0.path_elect_0_branch_ok h1), rest⟩
      · rw [hb] at hu_over
        have hcode : checkCodeTable kernel (Paths0.path_elect_0_branch ++ Paths0.path_entry_4) :=
          checkCodeTable_of_slice_extractAt Shard0.shardCode_ok
            (pcs := [11, 12, 13, 14, 15, 16, 17, 18, 19]) (by kernel_rfl)
        have hA1 := hpre.mapAlignment.1; have hA2 := hpre.mapRange.1
        have hB1 := hpre.mapAlignment.2.1; have hB2 := hpre.mapRange.2.1
        have hD1 := hpre.mapAlignment.2.2; have hD2 := hpre.mapRange.2.2
        have hev : ∃ t1, execPath Prod L g (Paths0.path_elect_0_branch ++ Paths0.path_entry_4)
            (PTX.next (setReg t Regs.reg_elect_0_dst (.pred true))) = some t1 ∧
            t1.pc = Paths0.pc_path_entry_branch ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
            t1.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
            t1.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
            t1.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
            t1.regs rTid = some (b32 (g % L.block)) ∧
            t1.regs Regs.reg_shfl_0_dst = some (b32 w0) := by
          rw [hu_over]
          dsimp only [Paths0.path_elect_0_branch, Paths0.path_entry_3, Paths0.path_entry_4]
          refine ⟨_, by pcc_run_br [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_addr,
              execLocalA_prod_prefetch, hp0N, hp1N, hp2N,
              eq_one_zero, hpre.paramA, hpre.paramB, hpre.paramD, mapParam,
              ParamObjectDecl.bytes, or_true, hA1, hA2, hB1, hB2, hD1, hD2], ?_⟩
          exact ⟨rfl, rfl, rfl, rfl,
            over_pres hp0, over_pres hp1, over_pres hp2, over_pres htid, over_pres hw⟩
        obtain ⟨t1, h1, rest⟩ := hev
        exact ⟨t1, run_rtg (runPath_generic hcode h1), rest⟩
    obtain ⟨t1, h1, hpc1, hsub1, hacc1, hflt1, hp0_1, hp1_1, hp2_1, htid_1, hw_1⟩ := hto20
    obtain ⟨t2, h2, hat2⟩ :=
      from_tid hpre hg hi.w hpc1 hsub1 hacc1 hflt1 hp0_1 hp1_1 hp2_1 htid_1 hw_1
    exact ⟨t2, h1.trans h2, hat2, ⟨hi.w⟩⟩
  | init i =>
    obtain ⟨_, hu⟩ := event_init hpre i rfl hat hc hf
    obtain rfl := Option.some.inj hu.symm
    by_cases hl : i.val + 1 < 18
    · simp only [next, hl, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
      obtain ⟨t', hrtg, hat'⟩ := run_init_step hpre i hl hat
      exact ⟨t', hrtg, hat', ⟨hi.w⟩⟩
    · simp only [next, hl, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
      have h17 : i = 17 := Fin.ext (by omega)
      subst h17
      obtain ⟨hpc, hsub, hacc, hflt, hp0, hp1, hp2, htid, hw, _, _, _, _⟩ := hat
      simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
      rw [regParam0_eq] at hp0; rw [regParam1_eq] at hp1; rw [regParam2_eq] at hp2
      rw [regTid_eq] at htid; rw [regWarp_eq] at hw
      obtain ⟨t', hrtg, hat'⟩ := from_pointer hpre hg hi.w (t := PTX.next t)
        (by simp [PTX.next, hpc]; rfl) hsub hacc hflt hp0 hp1 hp2 htid hw
      exact ⟨t', hrtg, hat', ⟨hi.w⟩⟩
  | alloc =>
    obtain ⟨rfl, hu⟩ := event_alloc hpre rfl hat hc hf
    obtain rfl := Option.some.inj hu.symm
    by_cases hl : laneOf L g = 0
    · simp only [next, hl, ↓reduceIte, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
      refine ⟨{ t with sub := 1 }, by simp only [hl, ↓reduceIte]; exact .refl, ?_, ⟨hi.w⟩⟩
      obtain ⟨hpc, _, hacc, hflt, rest⟩ := hat
      exact ⟨hpc, rfl, hacc, hflt, rest⟩
    · simp only [next, hl, ↓reduceIte, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
      refine ⟨PTX.next t, by simp only [hl, ↓reduceIte]; exact .refl, ?_, ⟨hi.w⟩⟩
      obtain ⟨hpc, hsub, hacc, hflt, hp0, hp1, hp2, htid, hw, hcf, _, _⟩ := hat
      exact ⟨by simp [PTX.next, hpc]; rfl, hsub, hacc, hflt, hp0, hp1, hp2, htid, hw, hcf⟩
  | allocWrite =>
    obtain ⟨_, _, _, hu⟩ := event_allocWrite hpre rfl hat hc hf
    obtain rfl := Option.some.inj hu.symm
    simp only [next, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
    obtain ⟨hpc, _, hacc, hflt, hp0, hp1, hp2, htid, hw, hcf, _, _⟩ := hat
    exact ⟨_, .refl, ⟨by simp [hpc]; rfl, rfl, hacc, hflt, hp0, hp1, hp2, htid, hw, hcf⟩, ⟨hi.w⟩⟩
  | warpBar =>
    obtain ⟨_, _, hu⟩ := event_warpBar rfl hc hf
    obtain rfl := Option.some.inj hu.symm
    simp only [next, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
    obtain ⟨hpc, hsub, hacc, hflt, rest⟩ := hat
    exact ⟨_, .refl, ⟨by simp [PTX.next, hpc]; rfl, hsub, hacc, hflt, rest⟩, ⟨hi.w⟩⟩
  | fence =>
    obtain ⟨_, hu⟩ := event_fence rfl hc hf
    obtain rfl := Option.some.inj hu.symm
    simp only [next, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
    obtain ⟨hpc, hsub, hacc, hflt, rest⟩ := hat
    exact ⟨_, .refl, ⟨by simp [PTX.next, hpc]; rfl, hsub, hacc, hflt, rest⟩, ⟨hi.w⟩⟩
  | fenceInit =>
    obtain ⟨_, hu⟩ := event_fenceInit rfl hc hf
    obtain rfl := Option.some.inj hu.symm
    simp only [next, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
    obtain ⟨hpc, hsub, hacc, hflt, rest⟩ := hat
    exact ⟨_, .refl, ⟨by simp [PTX.next, hpc]; rfl, hsub, hacc, hflt, rest⟩, ⟨hi.w⟩⟩
  | arrive =>
    obtain ⟨_, hu⟩ := event_arrive rfl hc hf
    obtain rfl := Option.some.inj hu.symm
    simp only [next, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
    obtain ⟨hpc, hsub, hacc, hflt, rest⟩ := hat
    exact ⟨_, .refl, ⟨by simp [PTX.next, hpc]; rfl, hsub, hacc, hflt, rest⟩, ⟨hi.w⟩⟩
  | wait =>
    obtain ⟨_, hu⟩ := event_wait rfl hc hf
    obtain rfl := Option.some.inj hu.symm
    by_cases hw4 : w0 / 4 = 2
    · simp only [next, hw4, ↓reduceIte, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
      obtain ⟨hpc, hsub, hacc, hflt, hp0, hp1, hp2, htid, hw, hcf⟩ := hat
      simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
      rw [regParam0_eq] at hp0; rw [regParam1_eq] at hp1; rw [regParam2_eq] at hp2
      rw [regTid_eq] at htid; rw [regWarp_eq] at hw; rw [regClusterFull0_eq] at hcf
      have hnext := next_toRegsOver (t := t) (pc := 86) (by rw [hpc]; rfl) hsub hacc hflt
      have hneq : decide (w0 / 4 ≠ 2) = false := by simp [hw4]
      have hev : ∃ t', execPath Prod L g Paths0.path_bar_2_branch (PTX.next t) = some t' ∧
          AtD L g ⟨.setMaxReg, w0⟩ t' := by
        rw [hnext]; dsimp only [Paths0.path_bar_2_branch, Paths0.path_entry_26]
        refine ⟨_, by pcc_run_br [execLocalA_prod_int, hw, warp_and_neg4 w0 hi.w, hneq], ?_⟩
        simp only [AtD, Ref.refPcs, sub, reduceCtorEq, ↓reduceIte,
          regParam0_eq, regParam1_eq, regParam2_eq, regTid_eq, regWarp_eq, regClusterFull0_eq]
        exact ⟨trivial, trivial, trivial, trivial,
          over_pres hp0, over_pres hp1, over_pres hp2, over_pres htid, over_pres hw, over_pres hcf⟩
      obtain ⟨t', h1, hat'⟩ := hev
      exact ⟨t', run_rtg (runPath_generic Paths0.path_bar_2_branch_ok h1), hat', ⟨hi.w⟩⟩
    · simp only [next, hw4, ↓reduceIte] at hn
      split_ifs at hn <;> simp at hn
  | setMaxReg =>
    obtain ⟨_, _, hu⟩ := event_setMaxReg rfl hc hf
    obtain rfl := Option.some.inj hu.symm
    by_cases hw11 : w0 = 11
    · subst hw11
      simp only [next, ↓reduceIte, Option.some.injEq, Sum.inl.injEq] at hn; subst hn
      obtain ⟨hpc, hsub, hacc, hflt, hp0, hp1, hp2, htid, hw, hcf⟩ := hat
      simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
      rw [regParam0_eq] at hp0; rw [regParam1_eq] at hp1; rw [regParam2_eq] at hp2
      rw [regTid_eq] at htid; rw [regWarp_eq] at hw; rw [regClusterFull0_eq] at hcf
      have hcode : checkCodeTable kernel
          (Paths0.path_setMaxReg_0_branch ++ Paths0.path_entry_28 ++
            Paths0.path_entry_fall_to_elect_1) :=
        checkCodeTable_of_slice_extractAt Shard0.shardCode_ok
          (pcs := [90, 91, 92, 93, 94, 95]) (by kernel_rfl)
      have hnext := next_toRegsOver (t := t) (pc := 90) (by rw [hpc]; rfl) hsub hacc hflt
      have hev : ∃ t', execPath Prod L g
          (Paths0.path_setMaxReg_0_branch ++ Paths0.path_entry_28 ++
            Paths0.path_entry_fall_to_elect_1) (PTX.next t) = some t' ∧
          AtD L g ⟨.roleElect, 11⟩ t' := by
        rw [hnext]
        dsimp only [Paths0.path_setMaxReg_0_branch, Paths0.path_entry_27, Paths0.path_entry_28,
          Paths0.path_entry_fall_to_elect_1, Paths0.path_entry_29]
        refine ⟨_, by pcc_run_br [execLocalA_prod_int, execLocalA_prod_move, hw], ?_⟩
        simp only [AtD, Ref.refPcs, sub, reduceCtorEq, ↓reduceIte,
          regParam0_eq, regParam1_eq, regParam2_eq, regTid_eq, regWarp_eq, regClusterFull0_eq,
          regRoleElectFlag_eq, regRoleElectMask_eq]
        exact ⟨trivial, trivial, trivial, trivial,
          over_pres hp0, over_pres hp1, over_pres hp2, over_pres htid, over_pres hw, over_pres hcf,
          rfl, rfl⟩
      obtain ⟨t', h1, hat'⟩ := hev
      exact ⟨t', run_rtg (runPath_generic hcode h1), hat', ⟨hi.w⟩⟩
    · simp only [next, hw11, ↓reduceIte] at hn
      split_ifs at hn <;> simp at hn
  | roleElect =>
    obtain ⟨_, _, rfl, _⟩ := event_roleElect rfl hat hc hf
    simp only [next] at hn
    split_ifs at hn <;> simp at hn

/-! ### 7. Role-entry handoffs (`handoff_cons`, `handoff_sched`, `handoff_mma`, `handoff_loader`) -/

/-- Consumer handoff at `.wait` (`w < 8 ∧ w = tid / 32`): reaches `consPc .setMaxReg`. -/
theorem handoff_cons {L : Launch} {g w : Nat} {t u : TState} {e : Event} {ins : Instr}
    (hw8 : w < 8) (hwt : w = Consumer.tidOf L g / 32)
    (hat : AtD L g ⟨.wait, w⟩ t)
    (hc : kernel.code[Ref.refPcs.proPc .wait]? = some ins)
    (hf : Fires (Ref.refPcs.proPc .wait) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      t'.pc = Ref.refPcs.consPc .setMaxReg ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      t'.regs regTid = some (b32 (g % L.block)) ∧
      t'.regs regWarp = some (b32 (Consumer.tidOf L g / 32)) ∧
      t'.regs regParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
      t'.regs regParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
      t'.regs regParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
      t'.regs regClusterFull0 =
        some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by
  obtain ⟨_, hu⟩ := event_wait (d := ⟨.wait, w⟩) rfl hc hf
  obtain rfl := Option.some.inj hu.symm
  obtain ⟨hpc, hsub, hacc, hflt, hp0, hp1, hp2, htid, hw, hcf⟩ := hat
  simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
  rw [regParam0_eq] at hp0; rw [regParam1_eq] at hp1; rw [regParam2_eq] at hp2
  rw [regTid_eq] at htid; rw [regWarp_eq] at hw; rw [regClusterFull0_eq] at hcf
  have hneq : decide (w / 4 ≠ 2) = true := by simp [show w / 4 ≠ 2 by omega]
  have hnext := next_toRegsOver (t := t) (pc := 86) (by rw [hpc]; rfl) hsub hacc hflt
  have hev1 : ∃ t1, execPath Prod L g Paths0.path_bar_2_branch (PTX.next t) = some t1 ∧
      t1.pc = 617 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs rTid = some (b32 (g % L.block)) ∧
      t1.regs Regs.reg_shfl_0_dst = some (b32 w) ∧
      t1.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
      t1.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
      t1.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
      t1.regs rClusterFull0 =
        some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by
    rw [hnext]; dsimp only [Paths0.path_bar_2_branch, Paths0.path_entry_26]
    refine ⟨_, by pcc_run_br [execLocalA_prod_int, execLocalA_prod_bra, hw,
        warp_and_neg4 w (by omega), hneq], ?_⟩
    exact ⟨rfl, rfl, rfl, rfl,
      over_pres htid, over_pres hw, over_pres hp2, over_pres hp0, over_pres hp1, over_pres hcf⟩
  obtain ⟨t1, h1, hpc1, hsub1, hacc1, hflt1, htid1, hw1, hp2_1, hp0_1, hp1_1, hcf1⟩ := hev1
  have h1_over := state_toRegsOver hpc1 hsub1 hacc1 hflt1
  have hev2 : ∃ t2, execPath Prod L g Paths4.path_entry_190 t1 = some t2 ∧
      t2.pc = Ref.refPcs.consPc .setMaxReg ∧ t2.sub = 0 ∧ t2.acc = [] ∧ t2.fault = none ∧
      t2.regs regTid = some (b32 (g % L.block)) ∧
      t2.regs regWarp = some (b32 (Consumer.tidOf L g / 32)) ∧
      t2.regs regParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
      t2.regs regParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
      t2.regs regParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
      t2.regs regClusterFull0 =
        some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by
    rw [h1_over]; dsimp only [Paths4.path_entry_190]
    refine ⟨_, by pcc_run_br [execLocalA_prod_int, hw1, warp_gt7 w hw8], ?_⟩
    exact ⟨rfl, rfl, rfl, rfl,
      by rw [regTid_eq]; exact over_pres htid1,
      by rw [regWarp_eq, ← hwt]; exact over_pres hw1,
      by rw [regParam2_eq]; exact over_pres hp2_1,
      by rw [regParam0_eq]; exact over_pres hp0_1,
      by rw [regParam1_eq]; exact over_pres hp1_1,
      by rw [regClusterFull0_eq]; exact over_pres hcf1⟩
  obtain ⟨t2, h2, rest⟩ := hev2
  exact ⟨t2, (run_rtg (runPath_generic Paths0.path_bar_2_branch_ok h1)).trans
    (run_rtg (runPath_generic Paths4.path_entry_190_ok h2)), rest⟩

/-- Scheduler handoff at `.setMaxReg` (`w = 10`): reaches `schedPc .elect`. -/
theorem handoff_sched {L : Launch} {g : Nat} {t u : TState} {e : Event} {ins : Instr}
    (hat : AtD L g ⟨.setMaxReg, 10⟩ t)
    (hc : kernel.code[Ref.refPcs.proPc .setMaxReg]? = some ins)
    (hf : Fires (Ref.refPcs.proPc .setMaxReg) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      t'.pc = Ref.refPcs.schedPc .elect ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
      t'.regs regSchedElectMask = some (b32 4294967295) ∧
      t'.regs regSchedElectFlag = some (b32 0) ∧
      t'.regs regWarp = some (b32 10) ∧
      t'.regs regClusterFull0 =
        some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by
  obtain ⟨_, _, hu⟩ := event_setMaxReg (d := ⟨.setMaxReg, 10⟩) rfl hc hf
  obtain rfl := Option.some.inj hu.symm
  obtain ⟨hpc, hsub, hacc, hflt, _, _, _, _, hw, hcf⟩ := hat
  simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
  rw [regWarp_eq] at hw; rw [regClusterFull0_eq] at hcf
  have hnext := next_toRegsOver (t := t) (pc := 90) (by rw [hpc]; rfl) hsub hacc hflt
  have hev1 : ∃ t1, execPath Prod L g Paths0.path_setMaxReg_0_branch (PTX.next t) = some t1 ∧
      t1.pc = 405 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs Regs.reg_shfl_0_dst = some (b32 10) ∧
      t1.regs rClusterFull0 =
        some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by
    rw [hnext]; dsimp only [Paths0.path_setMaxReg_0_branch, Paths0.path_entry_27]
    refine ⟨_, by pcc_run_br [execLocalA_prod_int, execLocalA_prod_bra, hw], ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, over_pres hw, over_pres hcf⟩
  obtain ⟨t1, h1, hpc1, hsub1, hacc1, hflt1, hw1, hcf1⟩ := hev1
  have h1_over := state_toRegsOver hpc1 hsub1 hacc1 hflt1
  have hev2 : ∃ t2, execPath Prod L g Paths2.path_entry_122 t1 = some t2 ∧
      t2.pc = Ref.refPcs.schedPc .elect ∧ t2.sub = 0 ∧ t2.acc = [] ∧ t2.fault = none ∧
      t2.regs regSchedElectMask = some (b32 4294967295) ∧
      t2.regs regSchedElectFlag = some (b32 0) ∧
      t2.regs regWarp = some (b32 10) ∧
      t2.regs regClusterFull0 =
        some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by
    rw [h1_over]; dsimp only [Paths2.path_entry_122]
    refine ⟨_, by pcc_run [execLocalA_prod_move], ?_⟩
    exact ⟨rfl, rfl, rfl, rfl,
      by rw [regSchedElectMask_eq]; rfl,
      by rw [regSchedElectFlag_eq]; rfl,
      by rw [regWarp_eq]; exact over_pres hw1,
      by rw [regClusterFull0_eq]; exact over_pres hcf1⟩
  obtain ⟨t2, h2, rest⟩ := hev2
  exact ⟨t2, (run_rtg (runPath_generic Paths0.path_setMaxReg_0_branch_ok h1)).trans
    (run_rtg (runPath_generic Paths2.path_entry_122_ok h2)), rest⟩

/-- MMA handoff at `.setMaxReg` (`w = 8 ∨ w = 9`): reaches `mmaPc .elect` on the leader CTA or
`mmaPc .exitArrive` on the non-leader CTA. -/
theorem handoff_mma {P : Params} {L : Launch} {mem0 : Mem0} {g w : Nat} {t u : TState}
    {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hw89 : w = 8 ∨ w = 9) (hat : AtD L g ⟨.setMaxReg, w⟩ t)
    (hc : kernel.code[Ref.refPcs.proPc .setMaxReg]? = some ins)
    (hf : Fires (Ref.refPcs.proPc .setMaxReg) (eventTmpl Prod L g t ins.op) e (some u)) :
    (Loader.leader L g = true →
      ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
        t'.pc = Ref.refPcs.mmaPc .elect ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
        t'.regs regMmaElectMask = some (b32 4294967295) ∧
        t'.regs regMmaElectFlag = some (b32 0) ∧
        t'.regs regWarp = some (b32 w) ∧
        t'.regs regClusterFull0 =
          some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
            (BitVec.ofNat 64 (L.sharedBase + 8)))) ∧
    (Loader.leader L g = false →
      ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
        t'.pc = Ref.refPcs.mmaPc .exitArrive ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
        t'.regs regExitNonZeroWarp = some (.pred true) ∧
        t'.regs regWarp = some (b32 w)) := by
  obtain ⟨_, _, hu⟩ := event_setMaxReg (d := ⟨.setMaxReg, w⟩) rfl hc hf
  obtain rfl := Option.some.inj hu.symm
  obtain ⟨hpc, hsub, hacc, hflt, _, _, _, _, hw, hcf⟩ := hat
  simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
  rw [regWarp_eq] at hw; rw [regClusterFull0_eq] at hcf
  have hcode1 : checkCodeTable kernel (Paths0.path_setMaxReg_0_branch ++ Paths0.path_entry_28) :=
    checkCodeTable_of_slice_extractAt Shard0.shardCode_ok (pcs := [90, 91, 92, 93]) (by kernel_rfl)
  have hnext := next_toRegsOver (t := t) (pc := 90) (by rw [hpc]; rfl) hsub hacc hflt
  have h10 : decide ((truncBits 32 (BitVec.ofNat 64 w)).toNat =
      (truncBits 32 (BitVec.ofInt 64 10)).toNat) = false := by
    rcases hw89 with rfl | rfl <;> decide
  have h11 : decide ((truncBits 32 (BitVec.ofNat 64 w)).toNat ≠
      (truncBits 32 (BitVec.ofInt 64 11)).toNat) = true := by
    rcases hw89 with rfl | rfl <;> decide
  have hev1 : ∃ t1, execPath Prod L g (Paths0.path_setMaxReg_0_branch ++ Paths0.path_entry_28)
      (PTX.next t) = some t1 ∧
      t1.pc = 454 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
      t1.regs Regs.reg_shfl_0_dst = some (b32 w) ∧
      t1.regs rClusterFull0 =
        some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by
    rw [hnext]
    dsimp only [Paths0.path_setMaxReg_0_branch, Paths0.path_entry_27, Paths0.path_entry_28]
    refine ⟨_, by pcc_run_br [execLocalA_prod_int, execLocalA_prod_bra, hw, h10, h11], ?_⟩
    exact ⟨rfl, rfl, rfl, rfl, over_pres hw, over_pres hcf⟩
  obtain ⟨t1, h1, hpc1, hsub1, hacc1, hflt1, hw1, hcf1⟩ := hev1
  have hrtg1 := run_rtg (runPath_generic hcode1 h1)
  have h1_over := state_toRegsOver hpc1 hsub1 hacc1 hflt1
  have hrank : (g / L.block) % 2 < 2 ^ 32 := by omega
  constructor
  · intro hlead
    have hmod : (g / L.block) % 2 = 0 := by simpa [Loader.leader] using hlead
    have hneq : decide ((g / L.block) % 2 ≠ 0) = false := by simp [hmod]
    have hev2 : ∃ t2, execPath Prod L g Paths2.path_entry_140 t1 = some t2 ∧
        t2.pc = 457 ∧ t2.sub = 0 ∧ t2.acc = [] ∧ t2.fault = none ∧
        t2.regs Regs.reg_shfl_0_dst = some (b32 w) ∧
        t2.regs rClusterFull0 =
          some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
            (BitVec.ofNat 64 (L.sharedBase + 8))) := by
      rw [h1_over]; dsimp only [Paths2.path_entry_140]
      refine ⟨_, by pcc_run_br [execLocalA_prod_move, execLocalA_prod_int,
          sregValue, Launch.oneDim_clusterCtaidOf hpre.oneDimLaunch.1, Dim3.get,
          rankOfCta_eq hpre, ne_zero_bits hrank, ne_zero_bits_raw hrank, hneq], ?_⟩
      exact ⟨rfl, rfl, rfl, rfl, over_pres hw1, over_pres hcf1⟩
    obtain ⟨t2, h2, hpc2, hsub2, hacc2, hflt2, hw2, hcf2⟩ := hev2
    have h2_over := state_toRegsOver hpc2 hsub2 hacc2 hflt2
    have hev3 : ∃ t3, execPath Prod L g Paths3.path_entry_fall_to_elect_3 t2 = some t3 ∧
        t3.pc = Ref.refPcs.mmaPc .elect ∧ t3.sub = 0 ∧ t3.acc = [] ∧ t3.fault = none ∧
        t3.regs regMmaElectMask = some (b32 4294967295) ∧
        t3.regs regMmaElectFlag = some (b32 0) ∧
        t3.regs regWarp = some (b32 w) ∧
        t3.regs regClusterFull0 =
          some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
            (BitVec.ofNat 64 (L.sharedBase + 8))) := by
      rw [h2_over]; dsimp only [Paths3.path_entry_fall_to_elect_3, Paths3.path_entry_141]
      refine ⟨_, by pcc_run [execLocalA_prod_move], ?_⟩
      exact ⟨rfl, rfl, rfl, rfl,
        by rw [regMmaElectMask_eq]; rfl,
        by rw [regMmaElectFlag_eq]; rfl,
        by rw [regWarp_eq]; exact over_pres hw2,
        by rw [regClusterFull0_eq]; exact over_pres hcf2⟩
    obtain ⟨t3, h3, rest⟩ := hev3
    exact ⟨t3, (hrtg1.trans (run_rtg (runPath_generic Paths2.path_entry_140_ok h2))).trans
      (run_rtg (runPath_generic Paths3.path_entry_fall_to_elect_3_ok h3)), rest⟩
  · intro hlead
    have hmod : (g / L.block) % 2 ≠ 0 := by simpa [Loader.leader] using hlead
    have hneq : decide ((g / L.block) % 2 ≠ 0) = true := by simp [hmod]
    have hev2 : ∃ t2, execPath Prod L g Paths2.path_entry_140 t1 = some t2 ∧
        t2.pc = 1087 ∧ t2.sub = 0 ∧ t2.acc = [] ∧ t2.fault = none ∧
        t2.regs Regs.reg_shfl_0_dst = some (b32 w) := by
      rw [h1_over]; dsimp only [Paths2.path_entry_140]
      refine ⟨_, by pcc_run_br [execLocalA_prod_move, execLocalA_prod_int, execLocalA_prod_bra,
          sregValue, Launch.oneDim_clusterCtaidOf hpre.oneDimLaunch.1, Dim3.get,
          rankOfCta_eq hpre, ne_zero_bits hrank, ne_zero_bits_raw hrank, hneq], ?_⟩
      exact ⟨rfl, rfl, rfl, rfl, over_pres hw1⟩
    obtain ⟨t2, h2, hpc2, hsub2, hacc2, hflt2, hw2⟩ := hev2
    have h2_over := state_toRegsOver hpc2 hsub2 hacc2 hflt2
    have hwne0 : decide (w ≠ 0) = true := by rcases hw89 with rfl | rfl <;> decide
    have hev3 : ∃ t3, execPath Prod L g Paths4.path_entry_247 t2 = some t3 ∧
        t3.pc = Ref.refPcs.mmaPc .exitArrive ∧ t3.sub = 0 ∧ t3.acc = [] ∧ t3.fault = none ∧
        t3.regs regExitNonZeroWarp = some (.pred true) ∧
        t3.regs regWarp = some (b32 w) := by
      rw [h2_over]; dsimp only [Paths4.path_entry_247]
      refine ⟨_, by pcc_run_br [execLocalA_prod_int, hw2,
          ne_zero_bits (show w < 2 ^ 32 by omega), hwne0], ?_⟩
      exact ⟨rfl, rfl, rfl, rfl,
        by
          rw [regExitNonZeroWarp_eq]
          simp [toRegsOver, rExitNonZeroWarp, rDstOf, Paths4.path_entry_247],
        by rw [regWarp_eq]; exact over_pres hw2⟩
    obtain ⟨t3, h3, rest⟩ := hev3
    exact ⟨t3, (hrtg1.trans (run_rtg (runPath_generic Paths2.path_entry_140_ok h2))).trans
      (run_rtg (runPath_generic Paths4.path_entry_247_ok h3)), rest⟩

/-- Loader handoff at `.roleElect` (`w = 11`): the elected lane reaches `loaderPc (.wait 0)` with
all loader entry registers initialized; unelected lanes reach `loaderPc .exitArrive`. -/
theorem handoff_loader {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
    {e : Event} {ins : Instr}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hat : AtD L g ⟨.roleElect, 11⟩ t)
    (hc : kernel.code[Ref.refPcs.proPc .roleElect]? = some ins)
    (hf : Fires (Ref.refPcs.proPc .roleElect) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ inst leader,
      e = ⟨Ref.refPcs.proPc .roleElect, .elect (2 ^ 32 - 1) inst leader⟩ ∧
      (laneOf L g = leader →
        ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
          t'.pc = Ref.refPcs.loaderPc (.wait 0) ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
          t'.regs regLoaderWait0Addr = some (b32 (L.sharedBase + 40)) ∧
          t'.regs regLoaderWait0Par = some (b32 1) ∧
          t'.regs regLoaderWait0Tim = some (b32 10000000) ∧
          t'.regs regLoaderFull0 =
            some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
              (BitVec.ofNat 64 (L.sharedBase + 8))) ∧
          t'.regs regLoaderM = some (b32 (Loader.claimM (g / L.block))) ∧
          t'.regs regLoaderN = some (b32 (Loader.claimN (g / L.block))) ∧
          t'.regs regLoaderRowA0 = some (b32 (512 * Loader.claimM (g / L.block))) ∧
          t'.regs regLoaderRowA1 = some (b32 (512 * Loader.claimM (g / L.block) + 128)) ∧
          t'.regs regLoaderColB = some (b32 (256 * Loader.claimN (g / L.block))) ∧
          t'.regs regLoaderQ = some (b32 0) ∧
          t'.regs regLoaderCp = some (b32 0) ∧
          t'.regs regLoaderSmem = some (b32 L.sharedBase) ∧
          t'.regs regParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
          t'.regs regParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
          t'.regs regParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
          t'.regs regWarp = some (b32 11)) ∧
      (laneOf L g ≠ leader →
        ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
          t'.pc = Ref.refPcs.loaderPc .exitArrive ∧ t'.sub = 0 ∧ t'.acc = [] ∧ t'.fault = none ∧
          t'.regs regExitNonZeroWarp = some (.pred true) ∧
          t'.regs regWarp = some (b32 11)) := by
  obtain ⟨inst, leader, rfl, hu⟩ := event_roleElect rfl hat hc hf
  rw [regRoleElectPred_eq] at hu
  obtain rfl := Option.some.inj hu.symm
  refine ⟨inst, leader, rfl, ?_, ?_⟩
  · intro heq
    have hbase := hpre.sharedRange; unfold sharedBytes at hbase
    have hcta := cta_lt hpre hg
    have hc1024 : g / L.block < 1024 := hpre.grid ▸ hcta
    have hsb32 : L.sharedBase < 2 ^ 32 := by omega
    have hsb40 : L.sharedBase + 40 < 2 ^ 32 := by omega
    have hoff : (BitVec.ofNat 64 (L.sharedBase + 8)).toNat = L.sharedBase + 8 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨hpc, hsub, hacc, hflt, hp0, hp1, hp2, htid, hw, hcf, hfl, _⟩ := hat
    simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
    rw [regParam0_eq] at hp0; rw [regParam1_eq] at hp1; rw [regParam2_eq] at hp2
    rw [regTid_eq] at htid; rw [regWarp_eq] at hw; rw [regClusterFull0_eq] at hcf
    rw [regRoleElectFlag_eq] at hfl
    have hbe : (laneOf L g == leader) = true := by simp [heq]
    have hu_over := next_setReg_toRegsOver (t := t) (pc := 97) (r := Regs.reg_elect_1_dst)
      (v := .pred true) (by rw [hpc]; rfl) hsub hacc hflt
    rw [hbe]
    have hc100 : checkCodeTable kernel (Paths1.path_entry_31.take 3) :=
      checkCodeTable_of_slice_extractAt Shard1.shardCode_ok (pcs := [100, 101, 102]) (by kernel_rfl)
    have hev1 : ∃ t1, execPath Prod L g Paths0.path_elect_1_branch
        (PTX.next (setReg t Regs.reg_elect_1_dst (.pred true))) = some t1 ∧
        t1.pc = 100 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
        t1.regs rClusterFull0 =
          some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
            (BitVec.ofNat 64 (L.sharedBase + 8))) ∧
        t1.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
        t1.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
        t1.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
        t1.regs Regs.reg_shfl_0_dst = some (b32 11) := by
      rw [hu_over]; dsimp only [Paths0.path_elect_1_branch, Paths0.path_entry_30]
      refine ⟨_, by pcc_run_br [execLocalA_prod_move, execLocalA_prod_int, eq_one_zero], ?_⟩
      exact ⟨rfl, rfl, rfl, rfl,
        over_pres hcf, over_pres hp0, over_pres hp1, over_pres hp2, over_pres hw⟩
    obtain ⟨t1, h1, hpc1, hsub1, hacc1, hflt1, hcf1, hp0_1, hp1_1, hp2_1, hw1⟩ := hev1
    have h1_over := state_toRegsOver hpc1 hsub1 hacc1 hflt1
    have hev2 : ∃ t2, execPath Prod L g (Paths1.path_entry_31.take 3) t1 = some t2 ∧
        t2.pc = 103 ∧ t2.sub = 0 ∧ t2.acc = [] ∧ t2.fault = none ∧
        t2.regs rLoaderCta = some (b32 (g / L.block)) ∧
        t2.regs rLoaderN = some (b32 (Loader.claimN (g / L.block))) ∧
        t2.regs rClusterFull0 =
          some (.ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
            (BitVec.ofNat 64 (L.sharedBase + 8))) ∧
        t2.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
        t2.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
        t2.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
        t2.regs Regs.reg_shfl_0_dst = some (b32 11) := by
      rw [h1_over]; dsimp only [Paths1.path_entry_31, List.take]
      refine ⟨_, by pcc_run [execLocalA_prod_move, execLocalA_prod_int,
          sregValue, Launch.oneDim_ctaidOf hpre.oneDimLaunch.1, Dim3.get,
          trunc32_ofNat_lt (show g / L.block < 2 ^ 32 by omega), start_bits_n _ hc1024], ?_⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, by rw [claimN_of hc1024]; rfl,
        over_pres hcf1, over_pres hp0_1, over_pres hp1_1, over_pres hp2_1, over_pres hw1⟩
    obtain ⟨t2, h2, hpc2, hsub2, hacc2, hflt2, hcta2, hn2, hcf2, hp0_2, hp1_2, hp2_2, hw2⟩ := hev2
    have hcode103 := codeTable_at Paths1.path_entry_31_ok (i := 3) rfl
    have hl := readSharedAddress_ptr (gen := true) (cl := true) hcf2 (.inr rfl) hg
      (by rw [hpre.grid] at hcta ⊢; omega)
      (by simp only [clusterOfCta_eq hpre]; omega) (.inl rfl) (.inl rfl) (by rw [hoff]; omega)
    rw [hoff] at hl
    have hstep103 : Tau kernel Prod L g t2
        (PTX.next (setReg t2 rLoaderFull0Ptr
          (.ptr 64 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
            (BitVec.ofNat 64 (L.sharedBase + 8))))) :=
      out_tau hflt2 (by rw [hpc2]; exact hcode103) rfl rfl
        (exec_cvtaShared hl
          (hL := prod_localRule_none (by simp [Assumption.FloatForm.ofOp]) L g t2))
    set t3 := PTX.next (setReg t2 rLoaderFull0Ptr
      (.ptr 64 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
        (BitVec.ofNat 64 (L.sharedBase + 8))))
    have h925_3 : t3.regs 925 =
        some (.ptr 64 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by
      simp [t3, PTX.next, setReg, rLoaderFull0Ptr, rDstOf, Paths1.path_entry_31]
    have hcode104 := codeTable_at Paths1.path_entry_31_ok (i := 4) rfl
    have hstep104 : Tau kernel Prod L g t3
        (PTX.next (setReg t3 Regs.reg_mbarArrive_0_addr
          (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
            (BitVec.ofNat 64 (L.sharedBase + 8))))) := by
      refine out_tau hflt2 (by simp [t3, PTX.next, setReg, hpc2]; exact hcode104) rfl rfl ?_
      rw [execLocalA_prod_of rfl, execLocal_cvt (by rfl)]
      simp [execCvt, readValue, readReg, h925_3, bind, Except.bind, pure, Except.pure]
    set t3' := PTX.next (setReg t3 Regs.reg_mbarArrive_0_addr
      (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
        (BitVec.ofNat 64 (L.sharedBase + 8))))
    have h3_over : t3' = ⟨105, toRegsOver [] t3'.regs, t3'.cf, 0, [], none⟩ :=
      state_toRegsOver (by simp [t3', t3, PTX.next, setReg, hpc2]) hsub2 hacc2 hflt2
    have hc105 : checkCodeTable kernel
        (Paths1.path_entry_31.drop 5 ++ Paths1.path_entry_32 ++ Paths1.path_entry_33) :=
      checkCodeTable_of_slice_extractAt Shard1.shardCode_ok
        (pcs := [105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118])
        (by kernel_rfl)
    have hfull3 : t3'.regs Regs.reg_mbarArrive_0_addr =
        some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
          (BitVec.ofNat 64 (L.sharedBase + 8))) := by simp [t3', PTX.next, setReg]
    have hcta3 : t3'.regs rLoaderCta = some (b32 (g / L.block)) := by
      simp [t3', t3, PTX.next, setReg,
        Function.update_of_ne (by decide : rLoaderCta ≠ Regs.reg_mbarArrive_0_addr),
        Function.update_of_ne (by decide : rLoaderCta ≠ rLoaderFull0Ptr), hcta2]
    have hn3 : t3'.regs rLoaderN = some (b32 (Loader.claimN (g / L.block))) := by
      simp [t3', t3, PTX.next, setReg,
        Function.update_of_ne (by decide : rLoaderN ≠ Regs.reg_mbarArrive_0_addr),
        Function.update_of_ne (by decide : rLoaderN ≠ rLoaderFull0Ptr), hn2]
    have hp0_3 : t3'.regs rParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) := by
      simp [t3', t3, PTX.next, setReg,
        Function.update_of_ne (by decide : rParam0 ≠ Regs.reg_mbarArrive_0_addr),
        Function.update_of_ne (by decide : rParam0 ≠ rLoaderFull0Ptr), hp0_2]
    have hp1_3 : t3'.regs rParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) := by
      simp [t3', t3, PTX.next, setReg,
        Function.update_of_ne (by decide : rParam1 ≠ Regs.reg_mbarArrive_0_addr),
        Function.update_of_ne (by decide : rParam1 ≠ rLoaderFull0Ptr), hp1_2]
    have hp2_3 : t3'.regs rParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) := by
      simp [t3', t3, PTX.next, setReg,
        Function.update_of_ne (by decide : rParam2 ≠ Regs.reg_mbarArrive_0_addr),
        Function.update_of_ne (by decide : rParam2 ≠ rLoaderFull0Ptr), hp2_2]
    have hw3 : t3'.regs Regs.reg_shfl_0_dst = some (b32 11) := by
      simp [t3', t3, PTX.next, setReg,
        Function.update_of_ne (by decide : Regs.reg_shfl_0_dst ≠ rLoaderFull0Ptr), hw2]
    have hcta3N := hcta3; norm_reg hcta3N
    have hn3N := hn3; norm_reg hn3N
    have hm16 : g / L.block / 512 % 2 * 8 + g / L.block / 2 % 8 < 16 := by omega
    have hn32 : Loader.claimN (g / L.block) < 32 := by rw [claimN_of hc1024]; omega
    have hev3 : ∃ t4, execPath Prod L g
        (Paths1.path_entry_31.drop 5 ++ Paths1.path_entry_32 ++ Paths1.path_entry_33) t3' =
        some t4 ∧
        t4.pc = Ref.refPcs.loaderPc (.wait 0) ∧ t4.sub = 0 ∧ t4.acc = [] ∧ t4.fault = none ∧
        t4.regs regLoaderWait0Addr = some (b32 (L.sharedBase + 40)) ∧
        t4.regs regLoaderWait0Par = some (b32 1) ∧
        t4.regs regLoaderWait0Tim = some (b32 10000000) ∧
        t4.regs regLoaderFull0 =
          some (.ptr 32 false (.shared (g / L.block) (2 * ((g / L.block) / 2)))
            (BitVec.ofNat 64 (L.sharedBase + 8))) ∧
        t4.regs regLoaderM = some (b32 (Loader.claimM (g / L.block))) ∧
        t4.regs regLoaderN = some (b32 (Loader.claimN (g / L.block))) ∧
        t4.regs regLoaderRowA0 = some (b32 (512 * Loader.claimM (g / L.block))) ∧
        t4.regs regLoaderRowA1 = some (b32 (512 * Loader.claimM (g / L.block) + 128)) ∧
        t4.regs regLoaderColB = some (b32 (256 * Loader.claimN (g / L.block))) ∧
        t4.regs regLoaderQ = some (b32 0) ∧
        t4.regs regLoaderCp = some (b32 0) ∧
        t4.regs regLoaderSmem = some (b32 L.sharedBase) ∧
        t4.regs regParam0 = some (.ptr 64 false (.param "gemm_kernel_param_0") 0) ∧
        t4.regs regParam1 = some (.ptr 64 false (.param "gemm_kernel_param_1") 0) ∧
        t4.regs regParam2 = some (.ptr 64 false (.param "gemm_kernel_param_2") 0) ∧
        t4.regs regWarp = some (b32 11) := by
      rw [h3_over]
      dsimp only [Paths1.path_entry_31, Paths1.path_entry_32, Paths1.path_entry_33, List.drop,
        HAppend.hAppend, Append.append, List.append]
      refine ⟨_, by pcc_run [execLocalA_prod_int, execLocalA_prod_move,
          hcta3N, hn3N,
          start_bits_m _ hc1024,
          row_bits_0 _ hm16,
          row_bits_1 _ hm16,
          col_bits_0 _ hn32, Nat.add_zero, trunc32_ofNat_lt hsb32, add_ofNat_32 hsb40,
          add_ofNat_32_raw hsb40], ?_⟩
      exact ⟨rfl, rfl, rfl, rfl,
        by
          rw [regLoaderWait0Addr_eq]; simp only [toRegsOver, b32]
          exact congrArg (some ∘ Value.bits 32) (add_ofNat_32_raw hsb40),
        by rw [regLoaderWait0Par_eq]; rfl,
        by rw [regLoaderWait0Tim_eq]; rfl,
        by rw [regLoaderFull0_eq]; exact over_pres hfull3,
        by rw [regLoaderM_eq, claimM_of hc1024]; rfl,
        by rw [regLoaderN_eq]; exact over_pres hn3,
        by rw [regLoaderRowA0_eq, claimM_of hc1024]; rfl,
        by rw [regLoaderRowA1_eq, claimM_of hc1024]; rfl,
        by rw [regLoaderColB_eq]; rfl,
        by rw [regLoaderQ_eq]; rfl,
        by rw [regLoaderCp_eq]; rfl,
        by rw [regLoaderSmem_eq]; rfl,
        by rw [regParam0_eq]; exact over_pres hp0_3,
        by rw [regParam1_eq]; exact over_pres hp1_3,
        by rw [regParam2_eq]; exact over_pres hp2_3,
        by rw [regWarp_eq]; exact over_pres hw3⟩
    obtain ⟨t4, h4, rest⟩ := hev3
    exact ⟨t4,
      ((((run_rtg (runPath_generic Paths0.path_elect_1_branch_ok h1)).trans
        (run_rtg (runPath_generic hc100 h2))).tail hstep103).tail hstep104).trans
        (run_rtg (runPath_generic hc105 h4)), rest⟩
  · intro hne
    obtain ⟨hpc, hsub, hacc, hflt, _, _, _, _, hw, _, hfl, _⟩ := hat
    simp only [sub, reduceCtorEq, ↓reduceIte] at hsub
    rw [regWarp_eq] at hw; rw [regRoleElectFlag_eq] at hfl
    have hflN := hfl; norm_reg hflN
    have hbe : (laneOf L g == leader) = false := by simp [hne]
    have hu_over := next_setReg_toRegsOver (t := t) (pc := 97) (r := Regs.reg_elect_1_dst)
      (v := .pred false) (by rw [hpc]; rfl) hsub hacc hflt
    rw [hbe]
    have hev1 : ∃ t1, execPath Prod L g Paths0.path_elect_1_branch
        (PTX.next (setReg t Regs.reg_elect_1_dst (.pred false))) = some t1 ∧
        t1.pc = 1087 ∧ t1.sub = 0 ∧ t1.acc = [] ∧ t1.fault = none ∧
        t1.regs Regs.reg_shfl_0_dst = some (b32 11) := by
      rw [hu_over]; dsimp only [Paths0.path_elect_1_branch, Paths0.path_entry_30]
      refine ⟨_, by pcc_run_br [execLocalA_prod_int, execLocalA_prod_bra, hflN, eq_zero_zero], ?_⟩
      exact ⟨rfl, rfl, rfl, rfl, over_pres hw⟩
    obtain ⟨t1, h1, hpc1, hsub1, hacc1, hflt1, hw1⟩ := hev1
    have h1_over := state_toRegsOver hpc1 hsub1 hacc1 hflt1
    have hev2 : ∃ t2, execPath Prod L g Paths4.path_entry_247 t1 = some t2 ∧
        t2.pc = Ref.refPcs.loaderPc .exitArrive ∧ t2.sub = 0 ∧ t2.acc = [] ∧ t2.fault = none ∧
        t2.regs regExitNonZeroWarp = some (.pred true) ∧
        t2.regs regWarp = some (b32 11) := by
      rw [h1_over]; dsimp only [Paths4.path_entry_247]
      refine ⟨_, by pcc_run_br [execLocalA_prod_int, hw1], ?_⟩
      exact ⟨rfl, rfl, rfl, rfl,
        by
          rw [regExitNonZeroWarp_eq]
          simp [toRegsOver, rExitNonZeroWarp, rDstOf, Paths4.path_entry_247]; decide,
        by rw [regWarp_eq]; exact over_pres hw1⟩
    obtain ⟨t2, h2, rest⟩ := hev2
    exact ⟨t2, (run_rtg (runPath_generic Paths0.path_elect_1_branch_ok h1)).trans
      (run_rtg (runPath_generic Paths4.path_entry_247_ok h2)), rest⟩

end
end PTX.Kernels.Fp16Gemm8192.Proof.Prologue
