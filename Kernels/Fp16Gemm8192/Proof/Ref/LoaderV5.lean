-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Ref.Loader
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Support.TmaMma
import Kernels.Fp16Gemm8192.Proof.Ref.ClcExitV5
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Paths1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Lemmas.V5.Cert.ShardLookup
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
meta import Lean

public section

/-! # Loader event sites and certified trailing paths -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Loader
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith PTX.V5.Step

noncomputable section
set_option maxRecDepth 4096

/-- The response a state holds at its queries: any response at `clcStatus`, a cancelling one at
`clcFirst`. -/
@[expose] def QueryResp (d : D) : Prop :=
  (d.site = .clcStatus → ∃ r, d.resp = .clc r) ∧
  (d.site = .clcFirst → ∃ r, d.resp = .clc r ∧ r.firstCta.isSome)

local macro "pcc_prod" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| pcc_unroll_run [Assumptions.idealArith, Assumptions.clusterMbar, Assumptions.pollAgree,
    Assumption.clusterScopeMbarAt, Assumption.pollAgreeAt, $ts,*])

private theorem sreg_clusterCtaid {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) :
    sregValue L g { name := .clusterCtaid, dim := some .x } = some ((g / L.block) % 2) := by
  simp [sregValue, Launch.oneDim_clusterCtaidOf hpre.oneDimLaunch.1, rankOfCta_eq hpre, Dim3.get]

private theorem Inv.withSite {d : D} (h : Inv d) (s : Site) : Inv { d with site := s } :=
  ⟨h.m, h.n, h.q, h.q8, h.cp, h.x⟩

private theorem execPath_next_over {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hf : t.fault = none) :
    execPath Prod L g path (PTX.next t) =
      execPath Prod L g path ⟨t.pc + 1, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf; rfl

private theorem execPath_next_setReg {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Prod L g path (PTX.next (setReg t r v)) =
      execPath Prod L g path ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf; simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

private def loopInvList : List Nat := [rWarp, rParamA, rParamB, rFullPtr 0, rCp]
private theorem loopInv_mono {L : Launch} {g : Nat} {d d' : D} {t t' : TState}
    (h : LoopInvRegs L g d t) (hcp : d'.cp = d.cp := by rfl)
    (heq : ∀ r ∈ loopInvList, t'.regs r = t.regs r) : LoopInvRegs L g d' t' :=
  ⟨(heq _ (by simp [loopInvList])).trans h.1, (heq _ (by simp [loopInvList])).trans h.2.1,
   (heq _ (by simp [loopInvList])).trans h.2.2.1,
   (heq _ (by simp [loopInvList])).trans h.2.2.2.1,
   hcp ▸ (heq _ (by simp [loopInvList])).trans h.2.2.2.2⟩

private theorem loopInv_over {L : Launch} {g pc pc' sub : Nat} {d d' : D}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : LoopInvRegs L g d ⟨pc, regs, cf, sub, acc, none⟩) (hcp : d'.cp = d.cp := by rfl)
    (hf : loopInvList.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide +kernel) :
    LoopInvRegs L g d' ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ :=
  loopInv_mono h hcp fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

private theorem fullPtr_of_ready {L : Launch} {g : Nat} {t : TState} {b : Fin 8}
    (h0 : t.regs (rFullPtr 0) = some (fullPtr L g 0)) (hr : FullPtrsReady L g b.val t) :
    t.regs (rFullPtr (InputRing.slotOf b)) = some (fullPtr L g (b.val % 4)) := by
  fin_cases b <;> first | exact h0 | exact hr.1 (by decide) |
    exact hr.2.1 (by decide) | exact hr.2.2 (by decide)

private theorem rWarp_eq : rWarp = 48 := by kernel_rfl
private theorem rX_eq : rX = 815 := by kernel_rfl
private theorem rAckAddr_eq : rAckAddr = 819 := by kernel_rfl
private theorem rSharedClc_eq : rSharedClc = 821 := by kernel_rfl
private theorem rSharedDrain_eq : rSharedDrain = 833 := by kernel_rfl
private theorem rCp_eq : rCp = 876 := by kernel_rfl
private theorem rQ_eq : rQ = 877 := by kernel_rfl
private theorem rDrainPar_eq : rDrainPar = 828 := by kernel_rfl

/-- Local paths are certified by checking their PCs against the loader's code shard. -/
private def shardPath (pcs : List Nat) : List (Nat × Instr) :=
  pcs.map fun pc =>
    (pc, (shardInstr Cert.Shard1.shardCode Cert.Shard1.basePc pc).getD ⟨none, .ret⟩)

open Lean Meta in
dsimproc_decl reduceLoaderPath (shardPath _) := fun e => do
  let e ← zetaReduce e
  if e.hasMVar then return .continue
  return .done (← withTransparency .all (reduce e))

private theorem regs8 (i : Fin 8) :
    rShared i = [670, 689, 708, 727, 746, 766, 786, 806].getD i.val 0 ∧
    rWaitPred i = [978, 979, 980, 981, 982, 983, 984, 985].getD i.val 0 ∧
    rWaitAddr i = [656, 675, 694, 713, 732, 752, 772, 792].getD i.val 0 ∧
    rWaitPar i = [657, 676, 695, 714, 733, 753, 773, 793].getD i.val 0 ∧
    rLoadK i = [661, 680, 699, 718, 737, 757, 777, 797].getD i.val 0 ∧
    rArriveTx i = [674, 693, 712, 731, 751, 771, 791, 811].getD i.val 0 := by
  revert i; decide +kernel
private theorem regs4 (i : Fin 4) :
    rFullPtr i = [750, 770, 790, 810].getD i.val 0 ∧
    rDrainPred i = [990, 991, 992, 993].getD i.val 0 ∧
    rDrainAddr i = [827, 830, 831, 832].getD i.val 0 := by
  revert i; decide +kernel
private theorem loadRegs (b : Fin 8) (j : Fin 3) :
    rLoadDst b j =
      [660, 664, 667, 679, 683, 686, 698, 702, 705, 717, 721, 724,
       736, 740, 743, 756, 760, 763, 776, 780, 783, 796, 800, 803].getD (3 * b.val + j.val) 0 ∧
    rLoadRow b j =
      [662, 665, 668, 681, 684, 687, 700, 703, 706, 719, 722, 725,
       738, 741, 744, 758, 761, 764, 778, 781, 784, 798, 801, 804].getD (3 * b.val + j.val) 0 := by
  revert b j; decide +kernel

private theorem fixedRegs :
    rRow0 = 49 ∧ rRow1 = 50 ∧ rColB = 51 ∧ rParamA = 896 ∧
    rParamB = 895 ∧ rMapA = 927 ∧ rMapB = 928 := by decide +kernel

open Lean Meta in
dsimproc_decl reduceRegIndex (List.getD _ _ _) := fun e => do
  let v ← withTransparency .all (whnf e)
  return if v.isRawNatLit then .done v else .continue

local macro "loader_regs" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| try simp only [regs8, regs4, loadRegs, rWarp_eq, rCp_eq,
    fixedRegs, rQ_eq, rSharedDrain_eq, rDrainPar_eq, reduceRegIndex, Fin.val_mk, Fin.val_ofNat,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    Nat.reduceEqDiff, true_implies, false_implies, true_or, false_or, Nat.add_zero] $[$loc]?)

local macro "loader_table" : tactic =>
  `(tactic| exact shard_table Cert.Shard1.shardCode_ok (by kernel_rfl))

local macro "loader_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((try simp only [reduceLoaderPath]); loader_regs; pcc_prod [$ts,*]; done))

private def BlockEnd (L : Launch) (g : Nat) (d : D) (b : Fin 8) (t : TState) : Prop :=
  t.pc = Ref.refPcs.loaderPc (.arrive b) + 1 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧
    KLoopRegs L g d t ∧
    t.regs rMapA = some (.ptr 64 true (.param "gemm_kernel_param_0") 0) ∧
    t.regs rMapB = some (.ptr 64 true (.param "gemm_kernel_param_1") 0) ∧
    (b.val = 0 → t.regs (rLoadK 0) = some (b32 (64 * d.q))) ∧
    (1 ≤ b.val → t.regs (rLoadK 1) = some (b32 (64 * (d.q + 1)))) ∧
    FullPtrsReady L g b.val t

private theorem word_mod {n : Nat} (h : n < 1048576) : n % 4294967296 = n :=
  Nat.mod_eq_of_lt (by omega)
local macro "loader_post" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩; and_intros
    all_goals first
      | with_reducible rfl
      | (intro h; (try dsimp only at h); exact absurd h (by first | decide | omega))
      | ((try intro); (try dsimp only); loader_regs
         (try simp (disch := decide) only [PTX.V5.Tactics.reduceToRegsOver, $ts,*])
         (try simp (disch := first | decide | assumption | omega) only [
           PTX.V5.Tactics.reduceToRegsOver,
           pcc_arith, word_mod, trunc32_ofNat_lt, b32, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul,
           Nat.reducePow, Nat.reduceMod, Nat.reduceSub, Nat.reduceLeDiff, Nat.reduceLT,
           Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff,
           Int.ofNat_eq_natCast, ↓reduceIte, $ts,*])
         all_goals first
           | with_reducible assumption
           | (simp only [Option.some.injEq, Value.bits.injEq, true_and]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_ofNat]
              omega))))

private theorem waitInstr_eq : ∀ b : Fin 8,
    waitInstr b = ⟨none, .mbarWait (rWaitPred b) (rWaitAddr b) 0 (.reg (rWaitPar b)) true .cta⟩ :=
  fun b => by fin_cases b <;> rfl

private theorem arriveInstr_eq : ∀ b : Fin 8,
    arriveInstr b = ⟨none, .mbarArrive (rFullPtr (InputRing.slotOf b)) 0
      (.reg (rArriveTx b)) (.imm 1) true true .cta⟩ := by
  intro i; fin_cases i <;> rfl
private theorem drainInstr_eq : ∀ i : Fin 4,
    drainInstr i = ⟨none, .mbarWait (rDrainPred i) (rDrainAddr i) 0 (.reg rDrainPar) true .cta⟩ :=
  fun i => by fin_cases i <;> rfl

private theorem loadInstr_eq : ∀ (b : Fin 8) (j : Fin 3),
    loadInstr b j = ⟨none, .cpTensor true true (rLoadDst b j) 0
      (.reg (if j.val < 2 then rMapA else rMapB)) [.reg (rLoadK b), .reg (rLoadRow b j)]
      (rFullPtr (InputRing.slotOf b)) 0 none .tile⟩ := by
  intro b j; fin_cases b <;> fin_cases j <;> rfl

theorem wait_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (b : Fin 8)
    (hs : d.site = .wait b) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.loaderPc d.site,
      .wait (InputRing.emptyLoc L (g / L.block) (InputRing.slotOf b))
        (InputRing.producerParity b) ok true sc⟩ ∧
      o = some (PTX.next (setReg t (rWaitPred b) (.pred ok))) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩; simp only at hs h hc hf ⊢; subst hs
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange; have hal := hpre.sharedAlignment
  have hb4 : b.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hp32 : InputRing.producerParity b < 2 ^ 32 := by
    unfold InputRing.producerParity; split_ifs <;> omega
  obtain ⟨ok, sc, he, ho⟩ := site_mbar_wait_at hc
    ((code_wait b).trans (congrArg some (waitInstr_eq b)))
    (mbarLoc_b32 h.2.2.2.2.2.2.1 (by omega) (by omega))
    (readBits_b32 h.2.2.2.2.2.2.2.1 hp32) hf
  have hmod : (BitVec.ofNat 64 (InputRing.producerParity b)).toNat % 2 =
      InputRing.producerParity b := by unfold InputRing.producerParity; split_ifs <;> decide
  rw [hmod] at he; exact ⟨ok, sc, he, ho⟩

private theorem signedCoord {x : Nat} (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x).toInt = (x : Int) := by
  rw [BitVec.toInt_ofNat', Int.bmod_def]
  have h1 : ((x : Int) % (2 ^ 32 : Nat)) = x :=
    Int.emod_eq_of_lt (by omega) (by push_cast; omega)
  push_cast at h1 ⊢; rw [h1]; split_ifs <;> omega

private theorem boxAligned_coords {d : TensorDescriptor.Descriptor 1} (hf : d.format.bytes = 2)
    {x1 x2 : Nat} (hx1 : x1 % 8 = 0) (hx1' : x1 < 2 ^ 31) :
    TensorDescriptor.BoxAligned d (fun axis => (BitVec.ofNat 32
      ([truncBits 32 (BitVec.ofNat 64 x1), truncBits 32 (BitVec.ofNat 64 x2)].getD axis.val
        0).toNat).toInt) := by
  simp only [TensorDescriptor.BoxAligned, List.getD_cons_zero, Fin.val_zero, truncBits,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x1 < 2 ^ 32 by omega), signedCoord hx1', hf]; omega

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
  rcases d with ⟨s, m, n, q, cp, r, x⟩; simp only at hs h hc hi ⊢; subst hs
  obtain rfl := Option.some.inj
    (hc.symm.trans ((code_load b j).trans (congrArg some (loadInstr_eq b j))))
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange; have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg; have hgrid := hpre.grid
  have hb4 : b.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hstOff : InputRing.stageOff (b.val % 4) j.val ≤ 181248 ∧
      InputRing.stageOff (b.val % 4) j.val % 128 = 0 := by
    have := j.isLt; unfold InputRing.stageOff; split_ifs <;> omega
  have hmb_reg := fullPtr_of_ready h.2.2.2.2.1.1.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
  have hmap_reg : t.regs (if j.val < 2 then rMapA else rMapB) =
      some (.ptr 64 true (.param (if j.val < 2 then "gemm_kernel_param_0" else
        "gemm_kernel_param_1")) 0) := by
    have := j.isLt; split_ifs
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
      [.reg (rLoadK b), .reg (rLoadRow b j)] .tile = .ok (M, ⟨1, Fp16Gemm8192.mapA base cls⟩) := by
    have h64 : M % 64 = 0 := by omega
    have h2' : M ≤ 18446744073709551488 := by omega
    split_ifs at hpar hmap_reg ⊢ <;>
    simp [tensorMap, tensorMapAddress, readValue, readReg, hmap_reg, hpar, mapParam,
      ParamObjectDecl.bytes, h1, h2', h64, hD, Fp16Gemm8192.mapA_valid hbaseAl,
      TensorMode.coordinates, bind, Except.bind, pure, Except.pure]
  have hdl := sharedEffAddr_b32 (cluster := true) (L := L) (g := g)
    h.2.2.2.2.2.2.2.2.2.2.2.1
    (by omega : L.sharedBase + InputRing.stageOff (b.val % 4) j.val < 2 ^ 32)
  have hml : mbarClusterLoc L g t (rFullPtr (InputRing.slotOf b)) 0 =
      .ok (InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b)) := by
    simpa [InputRing.fullLoc, InputRing.slotOf] using mbarClusterLoc_ptr hmb_reg hg (by omega)
      (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  have hcoords : List.mapM (readBits L g t 32) [.reg (rLoadK b), .reg (rLoadRow b j)] =
      .ok [truncBits 32 (BitVec.ofNat 64 (64 * (q + b.val))),
           truncBits 32 (BitVec.ofNat 64 (loadRow m n (g / L.block % 2) j.val))] := by
    simp [readBits, readReg, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2, b32,
      bind, Except.bind, pure, Except.pure]
  have hq : q < 128 := hi.q
  have hbox := boxAligned_coords (d := Fp16Gemm8192.mapA base cls)
    (by simp [Fp16Gemm8192.mapA, encodeTiled]; rfl) (x1 := 64 * (q + b.val))
    (x2 := loadRow m n (g / L.block % 2) j.val) (by omega) (by have := b.isLt; omega)
  have hroute : TensorRoute L (g / L.block) true .two
      ⟨.shared, g / L.block, L.sharedBase + InputRing.stageOff (b.val % 4) j.val⟩
      (InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b)) := by
    simp only [TensorRoute, CtaInCluster, SameCtaGroup, Launch.ctaGroupRanks, InputRing.fullLoc,
      clusterOfCta_eq hpre, rankOfCta_eq hpre, hgrid, CtaGroup.size]
    refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, ?_⟩
    and_intros <;> first | decide | omega | (intro hc'; cases hc') | simp
  exact ⟨M, base, cls, hpar, hD, cpTensor_tmpl hm hdl (by dsimp; omega) hml hcoords hbox hroute⟩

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
      e = ⟨Ref.refPcs.loaderPc d.site, .tensorIssue M sp⟩ ∧ o = some (PTX.next t) ∧
      L.paramObjects name = some (mapParam name, M) ∧
      L.tensorMaps M = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧
      origin 0 = ((64 * (d.q + b.val) : Nat) : Int) ∧
      origin 1 = ((loadRow d.m d.n (g / L.block % 2) j.val : Nat) : Int) := by
  obtain ⟨M, base, cls, hpar, hD, htmpl⟩ := load_tmpl hpre hg hi b j hs h hc
  rw [htmpl] at hf; obtain ⟨rfl, rfl⟩ := hf
  have htoInt : ∀ x : Nat, x < 2 ^ 31 →
      (BitVec.ofNat 32 (truncBits 32 (BitVec.ofNat 64 x)).toNat).toInt = (x : Int) := by
    intro x hx; rw [trunc32_ofNat_lt (by omega), toNat_ofNat_of_lt (by omega), signedCoord hx]
  refine ⟨M, base, cls, _, rfl, rfl, hpar, hD, ?_, ?_⟩
  · simpa only [Fin.val_zero, List.getD_cons_zero] using
      htoInt _ (by have := hi.q; have := b.isLt; omega)
  · simpa only [Fin.val_one, List.getD_cons_succ, List.getD_cons_zero] using htoInt _ (by
      have := hi.m; have := hi.n; have : g / L.block % 2 < 2 := Nat.mod_lt _ (by decide)
      unfold loadRow outputRow; split_ifs <;> omega)

theorem arrive_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (b : Fin 8) (hs : d.site = .arrive b) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ sc, e = ⟨Ref.refPcs.loaderPc d.site,
      .arrive (InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b)) 98304 1 true sc⟩ ∧
      o = some (PTX.next t) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩; simp only at hs h hc hf ⊢; subst hs
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange; have hal := hpre.sharedAlignment
  have hcta := cta_lt hpre hg; have hgrid := hpre.grid
  have hb4 : b.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hm : mbarClusterLoc L g t (rFullPtr (InputRing.slotOf b)) 0 =
      .ok (InputRing.fullLoc L (g / L.block / 2) (InputRing.slotOf b)) := by
    simpa [InputRing.fullLoc, InputRing.slotOf] using
      mbarClusterLoc_ptr (fullPtr_of_ready h.2.2.2.2.1.1.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1) hg
        (by omega) (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  exact site_mbar_arrive_at hc ((code_arrive b).trans (congrArg some (arriveInstr_eq b)))
    (by simpa using hm) (readBits_b32 h.2.2.2.2.2.2.2.2.2.2 (by decide))
    (readBits_imm (n := 1) (by decide)) hf

theorem clcWait_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hi : Inv d)
    (hs : d.site = .clcWait) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.loaderPc d.site,
      .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) d.cp ok true sc⟩ ∧
      o = some (PTX.next (setReg t (dst0Of (siteInstr .clcWait)) (.pred ok))) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩; simp only at hs h hc hf hi ⊢; subst hs
  obtain ⟨ok, sc, he, ho⟩ := ClcExitV5.poll hpre hi.cp h.2.2.2.2.2.2 h.2.2.2.2.1.2.2.2.2 hc
    Cert.Shard1.code_mbarWait_8 hf
  exact ⟨ok, sc, by simpa [Bar.loc, Bar.off] using he, ho⟩

/-- Semantic register destination of the loader's CLC response load. -/
abbrev rClcLoadDst : Nat :=
  match (siteInstr .clcLoad).op with
  | .mem a => match a.dsts with | some r :: _ => r | _ => 0
  | _ => 0

theorem clcLoad_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .clcLoad) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ bs, e = ⟨Ref.refPcs.loaderPc d.site,
      .rd { loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩, size := 16,
            acquire := true, scope := .cta } bs⟩ ∧
      o = some (afterLoad t [rClcLoadDst] bs) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩; simp only at hs h hc hf ⊢; subst hs
  have htmpl := ClcExitV5.load_template (g := g) hpre h.2.2.2.2.2.2 h.2.1 hc
    Cert.Shard1.code_load_0 rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [htmpl] at hf; obtain ⟨bs, -, rfl, ho⟩ := hf; exact ⟨bs, rfl, ho⟩

theorem clcStatus_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .clcStatus) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hresp : ∃ rr, d.resp = .clc rr) :
    ∃ rr, d.resp = .clc rr ∧ e = ⟨Ref.refPcs.loaderPc d.site, .clcQuery .isCanceled rr⟩ ∧
      o = some (PTX.next (setReg t (dst0Of (siteInstr .clcStatus))
        (.pred rr.firstCta.isSome))) := by
  rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hc hf hresp ⊢; subst hs
  obtain ⟨rr, rfl⟩ := hresp
  obtain ⟨he, ho⟩ := ClcExitV5.status h.2.2.2.2.2.2 hc Cert.Shard1.code_clc_0 hf
  exact ⟨rr, rfl, he, ho⟩

theorem clcFirst_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .clcFirst) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hresp : ∃ rr, d.resp = .clc rr ∧ rr.firstCta.isSome) :
    ∃ rr c, d.resp = .clc rr ∧ rr.firstCta = some c ∧
      e = ⟨Ref.refPcs.loaderPc d.site, .clcQuery (.first .x) rr⟩ ∧
      o = some (PTX.next (setReg t rX (b32 c.1.toNat))) := by
  rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hc hf hresp ⊢; subst hs
  obtain ⟨rr, rfl, hsome⟩ := hresp
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨he, ho⟩ := ClcExitV5.firstX h.2.2.2.2.2.2.1 hc' hc Cert.Shard1.code_clc_1 hf
  exact ⟨rr, c, rfl, hc', he, ho⟩

theorem clcFence_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .clcFence)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.loaderPc d.site, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      o = some (PTX.next t) := by
  rw [hs] at hc hf ⊢; exact ClcExitV5.fence hc Cert.Shard1.code_fence_2 hf

theorem ack_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ sc, e = ⟨Ref.refPcs.loaderPc d.site,
      .arrive (Bar.loc L (2 * (g / L.block / 2)) ⟨.clc, 0, false⟩) 0 1 true sc⟩ ∧
      o = some (PTX.next t) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩; simp only at hs h hc hf ⊢; subst hs
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
  have hal := hpre.sharedAlignment; have hcta := cta_lt hpre hg; have hgrid := hpre.grid
  have hm := mbarClusterLoc_ptr h.2.2.2.2.2.2.1 hg (by omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  obtain ⟨sc, he, ho⟩ := site_mbar_arrive_at hc Cert.Shard1.code_mbarArrive_8
    (by simpa [rAckAddr_eq] using hm) (readBits_imm (n := 0) (by decide))
    (readBits_imm (n := 1) (by decide)) hf
  exact ⟨sc, by simpa [Bar.loc, Bar.off] using he, ho⟩

theorem drain_event_step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (i : Fin 4)
    (hs : d.site = .drain i) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.loaderPc d.site,
      .wait (InputRing.emptyLoc L (g / L.block) i) 1 ok true sc⟩ ∧
      o = some (PTX.next (setReg t (rDrainPred i) (.pred ok))) := by
  rcases d with ⟨s, m, n, q, cp, r, x⟩; simp only at hs h hc hf ⊢; subst hs
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
  have hal := hpre.sharedAlignment; have hi4 := i.isLt
  exact site_mbar_wait_at hc ((code_drain i).trans (congrArg some (drainInstr_eq i)))
    (mbarLoc_b32 h.2.2.2.2.2.2.1 (by omega) (by omega))
    (readBits_b32 h.2.2.2.2.2.2.2 (by decide)) hf

theorem exitArrive_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .exitArrive)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.loaderPc d.site, .cluster (.arrive true true)⟩ ∧ o = some (PTX.next t) := by
  rw [hs] at hc hf ⊢; exact ClcExitV5.exit_arrive hc hf

theorem exitWait_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .exitWait)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.loaderPc d.site, .cluster (.wait true)⟩ ∧ o = some (PTX.next t) := by
  rw [hs] at hc hf ⊢; exact ClcExitV5.exit_wait hc hf

theorem exit_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .exit)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.loaderPc d.site, .exit⟩ ∧ o = none := by
  rw [hs] at hc hf ⊢; exact ClcExitV5.exit_event hc hf

theorem tmpl_ok {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d)
    (h : AtD L g d t) (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hq : QueryResp d) (f : Fault) : eventTmpl Prod L g t ins.op ≠ .ub f := by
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

private abbrev LoaderStep (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) : Prop :=
  ∃ d' t', next L g d e = some (some d') ∧
    Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d'

private theorem mkStep {L : Launch} {g : Nat} {d d' : D} {e : Event} {u : TState}
    {path : List (Nat × Instr)} (hn : next L g d e = some (some d'))
    (ht : checkCodeTable kernel path) (hi' : Inv d')
    (h : ∃ t', execPath Prod L g path u = some t' ∧ AtD L g d' t') : LoaderStep L g d e u := by
  obtain ⟨t', hr, ha⟩ := ClcExitV5.run_lands ht h; exact ⟨d', t', hn, hr, ha, hi'⟩

private theorem afterBlock_lt {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t : TState} (hpre : Pre P L mem0) (b : Fin 8) (hb : b.val + 1 < 8)
    (h : BlockEnd L g d b t) :
    ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g { d with site := .wait ⟨b.val + 1, hb⟩ } t' := by
  obtain ⟨hpc, hsub, hacc, hf, hkl, hA, hB, hk0, hk1, hfp⟩ := h
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hsub hacc hf; subst pc sub acc fault
  obtain ⟨⟨hW, hPA, hPB, hF0, hCP⟩, hR0, hR1, hCB, hQ⟩ := hkl
  obtain ⟨hF1, hF2, hF3⟩ := hfp
  apply ClcExitV5.run_lands
    (path := shardPath (List.range' (Ref.refPcs.loaderPc (.arrive b) + 1) 4))
    (by fin_cases b <;> loader_table)
  fin_cases b <;> (loader_regs at *)
  all_goals try exact False.elim ((by decide : ¬ 7 + 1 < 8) hb)
  all_goals
    apply Exists.intro; constructor
    · change execPath Prod L g _ ⟨_, toRegsOver [] regs, cf, 0, [], none⟩ = _
      loader_run []
    · loader_post [hW, hPA, hPB, hF0, hCP, hR0, hR1, hCB, hQ, hA, hB,
        hk0, hk1, hF1, hF2, hF3, InputRing.producerParity]

private theorem trip_end {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    (hpre : Pre P L mem0) (hi : Inv d) (hpc : t.pc = Ref.refPcs.loaderPc (.arrive 7) + 1)
    (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none) (hkl : KLoopRegs L g d t) :
    (d.q + 8 < 128 → ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g { d with site := .wait 0, q := d.q + 8 } t') ∧
    (¬ d.q + 8 < 128 → ∃ t', Relation.ReflTransGen (Tau kernel Prod L g) t t' ∧
      AtD L g { d with site := .clcWait } t') := by
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
  have hq : d.q < 128 := hi.q; have hq8 : d.q % 8 = 0 := hi.q8
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t; simp only [Ref.refPcs] at hpc
  simp only at hsub hacc hf; subst hpc hsub hacc hf
  have hQ' : regs 877 = some (b32 d.q) := rQ_eq ▸ hkl.2.2.2.2
  have hq32 : d.q < 2 ^ 32 := by omega
  have hn32 : d.q + 8 < 2 ^ 32 := by omega
  constructor
  · intro hlt
    have hne : decide (¬ d.q + 8 = 128) = true := decide_eq_true (by omega)
    apply ClcExitV5.run_lands (Step.checkCodeTable_append
      Cert.Paths1.path_mbarArrive_7_branch_ok Cert.Paths1.path_entry_33_ok)
    change ∃ v, execPath Prod L g _ ⟨344, toRegsOver [] regs, cf, 0, [], none⟩ =
      some v ∧ AtD L g _ v
    dsimp only [Cert.Paths1.path_mbarArrive_7_branch, Cert.Paths1.path_entry_97,
      Cert.Paths1.path_entry_33, List.cons_append, List.nil_append]
    apply Exists.intro; constructor
    · pcc_prod [hQ', trunc32_ofNat_lt hq32, trunc32_ofNat_lt (by decide : 8 < 2 ^ 32),
        add_b32_lt hn32, trunc32_ofNat_lt hn32, trunc32_ofNat_lt (by decide : 128 < 2 ^ 32),
        BitVec.ofInt_ofNat, toNat_ofNat_of_lt (by omega : d.q + 8 < 2 ^ 64),
        show (128#64 : BitVec 64).toNat = 128 by decide, ne_eq, Nat.cast_inj, hne]
    · obtain ⟨⟨hW, hPA, hPB, hF0, hCP⟩, hR0, hR1, hCB, hQ⟩ := hkl
      loader_regs at *
      loader_post [hW, hPA, hPB, hF0, hCP, hR0, hR1, hCB, InputRing.producerParity]
  · intro hge
    have h128 : d.q + 8 = 128 := by omega
    apply ClcExitV5.run_lands (Step.checkCodeTable_append
      Cert.Paths1.path_mbarArrive_7_branch_ok Cert.Paths1.path_entry_98_ok)
    change ∃ v, execPath Prod L g _ ⟨344, toRegsOver [] regs, cf, 0, [], none⟩ =
      some v ∧ AtD L g _ v
    dsimp only [Cert.Paths1.path_mbarArrive_7_branch, Cert.Paths1.path_entry_97,
      Cert.Paths1.path_entry_98, List.cons_append, List.nil_append]
    apply Exists.intro; constructor
    · pcc_prod [hQ', trunc32_ofNat_lt hq32, trunc32_ofNat_lt (by decide : 8 < 2 ^ 32),
        add_b32_lt hn32, trunc32_ofNat_lt hn32, trunc32_ofNat_lt (by decide : 128 < 2 ^ 32),
        BitVec.ofInt_ofNat, h128]
    · exact ⟨rfl, rfl, rfl, rfl, loopInv_over hkl.1, by pcc_post [rSharedClc, b32, Nat.add_zero],
        by pcc_post [rClcWaitAddr, b32]⟩

private theorem offsetPointer_fullPtr {L : Launch} {g s : Nat}
    (hbase : L.sharedBase + 230400 ≤ 2 ^ 18) (hs : s < 4) :
    offsetPointer 32 (fullPtr L g 0)
      (toSigned 32 (truncBits 32 (BitVec.ofInt 64 (Int.ofNat (8 * s))))) =
      .ok (fullPtr L g s) := by
  have h :
      toSigned 32 (truncBits 32 (BitVec.ofInt 64 (Int.ofNat (8 * s)))) = (8 * s : Int) := by
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;> decide
  rw [h]
  dsimp only [fullPtr]
  rw [offsetPointer_shared_ok (Or.inl rfl) (by omega) (by omega) (by omega),
    show ((↑(L.sharedBase + 8 + 8 * 0) : Int) + 8 * ↑s).toNat = L.sharedBase + 8 + 8 * s by omega]

private def afterBlock (b : Fin 8) (d : D) : D :=
  if hb : b.val + 1 < 8 then { d with site := .wait ⟨b.val + 1, hb⟩ } else endOfTrip d

private theorem finishBlock {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {u : TState} {e : Event} {b : Fin 8} (hpre : Pre P L mem0) (hi : Inv d)
    (hn : next L g d e = some (some (afterBlock b d))) (h : BlockEnd L g d b u) :
    LoaderStep L g d e u := by
  by_cases hb : b.val + 1 < 8
  · obtain ⟨v, hr, ht⟩ := afterBlock_lt hpre b hb h
    rw [afterBlock, dite_eq_left hb] at hn
    exact ⟨_, v, hn, hr, ht, hi.withSite _⟩
  obtain rfl : b = 7 := Fin.ext (by omega)
  rw [afterBlock, dite_eq_right hb] at hn
  obtain ⟨hpc, hs, ha, hf, hk, _⟩ := h
  have h := trip_end hpre hi hpc hs ha hf hk
  by_cases hq : d.q + 8 < 128
  · obtain ⟨v, hr, ht⟩ := h.1 hq
    have hq8 : d.q % 8 = 0 := hi.q8
    rw [endOfTrip, ite_eq_left hq] at hn
    exact ⟨_, v, hn, hr, ht, ⟨hi.m, hi.n, hq, by dsimp; omega, hi.cp, hi.x⟩⟩
  · obtain ⟨v, hr, ht⟩ := h.2 hq
    rw [endOfTrip, ite_eq_right hq] at hn
    exact ⟨_, v, hn, hr, ht, hi.withSite _⟩

private abbrev LoaderCode (d : D) (ins : Instr) : Prop :=
  kernel.code[Ref.refPcs.loaderPc d.site]? = some ins

private abbrev LoaderFires (L : Launch) (g : Nat) (d : D) (t : TState) (ins : Instr)
    (e : Event) (u : TState) : Prop :=
  Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)

section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
  {t u : TState} {e : Event} {ins : Instr}

private abbrev WaitBlock (b : Fin 8) : Prop :=
  ∀ {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr}, Pre P L mem0 → d.site = .wait b →
    Inv d → AtD L g d t → LoaderCode d ins → LoaderFires L g d t ins e u → LoaderStep L g d e u

local macro "prove_wait_block" b:term : tactic => `(tactic| (
    intro P L mem0 g d t u e ins hpre hs hi h hc hf
    have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
    obtain ⟨ok, _, he, ho⟩ := wait_event_step hpre ($b : Fin 8) hs h hc hf
    have hu := Option.some.inj ho; subst e u
    rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs; subst s
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hsub, hacc, hflt, hkl, hSh, hWA, hWP, hA, hB, hk0, hk1, hfp⟩ := h
    simp only at hpc hsub hacc hflt; subst pc sub acc fault
    clear hc hf
    obtain ⟨⟨hW, hPA, hPB, hF0, hCP⟩, hR0, hR1, hCB, hQ⟩ := hkl
    obtain ⟨hF1, hF2, hF3⟩ := hfp
    have hm : m < 16 := hi.m; have hq : q < 128 := hi.q
    have hrank : g / L.block % 2 < 2 := Nat.mod_lt _ (by decide)
    cases ok with
    | false =>
      let pc := Ref.refPcs.loaderPc (.wait ($b : Fin 8))
      refine mkStep (d' := ⟨.wait ($b : Fin 8), m, n, q, cp, resp, x⟩) (by simp [next])
        (path := shardPath [pc + 1, pc + 2]) (by loader_table) hi ?_
      rw [execPath_next_setReg rfl]
      loader_regs at *
      apply Exists.intro; constructor
      · loader_run []
      · loader_post [hW, hPA, hPB, hF0, hCP, hR0, hR1, hCB, hQ, hSh, hWA, hWP,
          hA, hB, hk0, hk1, hF1, hF2, hF3]
    | true =>
      let pc := Ref.refPcs.loaderPc (.wait ($b : Fin 8))
      let stop := Ref.refPcs.loaderPc (.load ($b : Fin 8) 0)
      refine mkStep (d' := ⟨.load ($b : Fin 8) 0, m, n, q, cp, resp, x⟩) (by simp [next])
        (path := shardPath ((pc + 1) :: List.range' (pc + 3) (stop - (pc + 3))))
        (by loader_table) (hi.withSite _) ?_
      rw [execPath_next_setReg rfl]
      loader_regs at *
      try specialize hk1 (by decide)
      have h0 := offsetPointer_fullPtr (g := g) hbase (s := 1) (by decide)
      have h1 := offsetPointer_fullPtr (g := g) hbase (s := 2) (by decide)
      have h2 := offsetPointer_fullPtr (g := g) hbase (s := 3) (by decide)
      apply Exists.intro; constructor
      · loader_run [sreg_clusterCtaid hpre, hSh, hQ, hR0, hPA, hF0, hk0, hk1, h0, h1, h2]
      · loader_post [hW, hPA, hPB, hF0, hCP, hR0, hR1, hCB, hQ, hSh, hA, hB, hF1, hF2, hF3,
          hk1, InputRing.stageOff, loadRow, outputRow]))

private theorem waitBlock0 : WaitBlock 0 := by prove_wait_block 0
private theorem waitBlock1 : WaitBlock 1 := by prove_wait_block 1
private theorem waitBlock2 : WaitBlock 2 := by prove_wait_block 2
private theorem waitBlock3 : WaitBlock 3 := by prove_wait_block 3
private theorem waitBlock4 : WaitBlock 4 := by prove_wait_block 4
private theorem waitBlock5 : WaitBlock 5 := by prove_wait_block 5
private theorem waitBlock6 : WaitBlock 6 := by prove_wait_block 6
private theorem waitBlock7 : WaitBlock 7 := by prove_wait_block 7

private theorem step_wait (b : Fin 8) : WaitBlock b := by
  fin_cases b
  exacts [waitBlock0, waitBlock1, waitBlock2, waitBlock3,
    waitBlock4, waitBlock5, waitBlock6, waitBlock7]

private abbrev LoadBlock (b : Fin 8) : Prop :=
  ∀ {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr}, Pre P L mem0 → g < L.threads → ∀ j : Fin 3, d.site = .load b j →
    Inv d → AtD L g d t → LoaderCode d ins → LoaderFires L g d t ins e u → LoaderStep L g d e u

local macro "prove_load_block" b:term : tactic => `(tactic| (
    intro P L mem0 g d t u e ins hpre hg j hs hi h hc hf
    have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
    obtain ⟨_, _, _, _, -, ho, -⟩ := load_event_step hpre hg hi ($b : Fin 8) j hs h hc hf
    have hu := Option.some.inj ho; subst u
    rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs; subst s
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hsub, hacc, hflt, hkl, hSh, hA, hB, hKb, hK1, hfp, _, _⟩ := h
    simp only at hpc hsub hacc hflt; subst pc sub acc fault
    clear hc hf
    obtain ⟨⟨hW, hPA, hPB, hF0, hCP⟩, hR0, hR1, hCB, hQ⟩ := hkl
    obtain ⟨hF1, hF2, hF3⟩ := hfp
    have hm : m < 16 := hi.m; have hn : n < 32 := hi.n; have hq : q < 128 := hi.q
    have hrank : g / L.block % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases hj : j.val + 1 < 3
    · let j' : Fin 3 := ⟨j.val + 1, hj⟩
      let pc := Ref.refPcs.loaderPc (.load ($b : Fin 8) j)
      let stop := Ref.refPcs.loaderPc (.load ($b : Fin 8) j')
      refine mkStep (d' := ⟨.load ($b : Fin 8) j', m, n, q, cp, resp, x⟩)
        (by fin_cases j <;> first | rfl | exact False.elim ((by decide : ¬ 2 + 1 < 3) hj))
        (path := shardPath (List.range' (pc + 1) (stop - (pc + 1))))
        (by fin_cases j <;> loader_table) (hi.withSite _) ?_
      rw [execPath_next_over rfl]
      fin_cases j <;> try exact False.elim ((by decide : ¬ 2 + 1 < 3) hj)
      all_goals
        loader_regs at *
        apply Exists.intro; constructor
        · loader_run [sreg_clusterCtaid hpre, hSh, hR1, hCB, hPB]
        · dsimp only [j']
          loader_post [hW, hPA, hPB, hF0, hCP, hR0, hR1, hCB, hQ, hSh, hA, hB, hKb, hK1,
            hF1, hF2, hF3, InputRing.stageOff, loadRow, outputRow]
    · have hj2 : j = 2 := Fin.ext (by omega); subst j
      let pc := Ref.refPcs.loaderPc (.load ($b : Fin 8) 2)
      have hB' := hB (.inr rfl)
      have hk0 : ($b : Fin 8).val = 0 → regs (rLoadK 0) = some (b32 (64 * q)) := by
        intro hz; first | exact hKb | omega
      have hk1 : 1 ≤ ($b : Fin 8).val → regs (rLoadK 1) = some (b32 (64 * (q + 1))) := by
        intro hb; first | exact hKb | exact hK1 (by decide) | omega
      by_cases hlead : g / L.block % 2 = 0
      · refine mkStep (d' := ⟨.arrive ($b : Fin 8), m, n, q, cp, resp, x⟩)
          (by simp [next, leader, hlead]) (path := shardPath (List.range' (pc + 1) 4))
          (by loader_table) (hi.withSite _) ?_
        rw [execPath_next_over rfl]
        loader_regs at *
        apply Exists.intro; constructor
        · loader_run [sreg_clusterCtaid hpre, hlead]
        · loader_post [hW, hPA, hPB, hF0, hCP, hR0, hR1, hCB, hQ, hA, hB', hk0, hk1,
            hF1, hF2, hF3]
      · have hr : g / L.block % 2 = 1 := by omega
        have hbr : ∃ t', Relation.ReflTransGen (Tau kernel Prod L g)
            (PTX.next ⟨pc, regs, cf, 0, [], none⟩) t' ∧
            BlockEnd L g ⟨.load ($b : Fin 8) 2, m, n, q, cp, resp, x⟩ ($b : Fin 8) t' := by
          apply ClcExitV5.run_lands (path := shardPath (List.range' (pc + 1) 3))
            (by loader_table)
          rw [execPath_next_over rfl]
          loader_regs at *
          apply Exists.intro; constructor
          · loader_run [sreg_clusterCtaid hpre, hr]
          · loader_post [hW, hPA, hPB, hF0, hCP, hR0, hR1, hCB, hQ, hA, hB', hk0, hk1,
              hF1, hF2, hF3]
        obtain ⟨t', hrun, hend⟩ := hbr
        obtain ⟨d', v, hn, hv, ht, hi'⟩ :=
          finishBlock hpre hi
            (by simp [next, leader, hlead, afterBlock]) hend
        exact ⟨d', v, hn, hrun.trans hv, ht, hi'⟩))

private theorem loadBlock0 : LoadBlock 0 := by prove_load_block 0
private theorem loadBlock1 : LoadBlock 1 := by prove_load_block 1
private theorem loadBlock2 : LoadBlock 2 := by prove_load_block 2
private theorem loadBlock3 : LoadBlock 3 := by prove_load_block 3
private theorem loadBlock4 : LoadBlock 4 := by prove_load_block 4
private theorem loadBlock5 : LoadBlock 5 := by prove_load_block 5
private theorem loadBlock6 : LoadBlock 6 := by prove_load_block 6
private theorem loadBlock7 : LoadBlock 7 := by prove_load_block 7

private theorem step_load (b : Fin 8) : LoadBlock b := by
  fin_cases b
  exacts [loadBlock0, loadBlock1, loadBlock2, loadBlock3,
    loadBlock4, loadBlock5, loadBlock6, loadBlock7]

private theorem step_arrive (hpre : Pre P L mem0) (hg : g < L.threads)
    (b : Fin 8) (hs : d.site = .arrive b) (hi : Inv d) (h : AtD L g d t)
    (hc : LoaderCode d ins) (hf : LoaderFires L g d t ins e u) : LoaderStep L g d e u := by
  obtain ⟨_, -, ho⟩ := arrive_event_step hpre hg b hs h hc hf; obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hi ⊢; subst hs
  obtain ⟨hpc, hsub, hacc, hflt, hkl, hA, hB, hk0, hk1, hfp, _⟩ := h
  exact finishBlock hpre hi (by by_cases hb : b.val + 1 < 8 <;> simp [next, afterBlock, hb])
    ⟨by simp [PTX.next, hpc], hsub, hacc, hflt, hkl, hA, hB, hk0, hk1, hfp⟩

private theorem step_clcWait (hpre : Pre P L mem0)
    (hs : d.site = .clcWait) (hi : Inv d) (h : AtD L g d t)
    (hc : LoaderCode d ins) (hf : LoaderFires L g d t ins e u) : LoaderStep L g d e u := by
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
  obtain ⟨ok, sc, rfl, ho⟩ := clcWait_event_step hpre hi hs h hc hf
  obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hi ⊢; subst hs
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hW⟩ := h
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hS hW; subst hpc hsub hacc hflt
  have hS' : regs 821 = some (b32 L.sharedBase) := rSharedClc_eq ▸ hS
  let d' : D := ⟨if ok then .clcLoad else .clcWait, m, n, q, cp, resp, x⟩
  let path := Cert.Paths1.path_mbarWait_8_branch ++
    if ok then Cert.Paths1.path_entry_101 else Cert.Paths1.path_entry_100
  refine mkStep (d' := d') rfl (path := path) ?_ (hi.withSite _) ?_
  · apply Step.checkCodeTable_append Cert.Paths1.path_mbarWait_8_branch_ok
    cases ok
    · exact Cert.Paths1.path_entry_100_ok
    · exact Cert.Paths1.path_entry_101_ok
  rw [execPath_next_setReg rfl]
  cases ok <;> dsimp only [path, Cert.Paths1.path_mbarWait_8_branch,
    Cert.Paths1.path_entry_99, Cert.Paths1.path_entry_100, Cert.Paths1.path_entry_101,
    List.cons_append, List.nil_append]
  all_goals
    apply Exists.intro; constructor
    · pcc_close [Assumptions.idealArith, Assumptions.clusterMbar, Assumptions.pollAgree,
        Assumption.clusterScopeMbarAt, Assumption.pollAgreeAt, hS']
    · refine ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pcc_frame [rSharedClc, hS'], ?_⟩
      first | pcc_frame [rClcWaitAddr, hW] | pcc_post [rClcLoadAddr, b32]

private theorem step_clcStatus (hs : d.site = .clcStatus) (hi : Inv d) (h : AtD L g d t)
    (hc : LoaderCode d ins) (hf : LoaderFires L g d t ins e u) : LoaderStep L g d e u := by
  rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hi ⊢; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_clc_0)
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hResp⟩ := h
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hS hResp; subst hpc hsub hacc hflt
  obtain ⟨rr, _, rfl, hq, rfl, rfl⟩ := ClcExitV5.query_value hResp hf
  simp only [clcQueryValue, Except.ok.injEq] at hq; subst hq
  cases hfc : rr.firstCta with
  | some c =>
    refine mkStep (d' := ⟨.clcFirst, m, n, q, cp, .clc rr, none32⟩) (by simp [next, hfc])
      Cert.Paths1.path_clc_0_to_clc_1_ok ⟨hi.m, hi.n, hi.q, hi.q8, hi.cp, by dsimp; decide⟩ ?_
    rw [execPath_next_setReg rfl]; apply Exists.intro; constructor
    · dsimp only [Cert.Paths1.path_clc_0_to_clc_1, Cert.Paths1.path_entry_103]; pcc_prod []
    · exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pcc_frame [rSharedClc, hS],
        by pcc_frame [rClcResp, hResp], by pcc_post [rClcFirstGuard]⟩
  | none =>
    refine mkStep (d' := ⟨.clcFence, m, n, q, cp, .clc rr, none32⟩) (by simp [next, hfc])
      (Step.checkCodeTable_append Cert.Paths1.path_clc_0_to_clc_1_ok
        (Step.checkCodeTable_cons Cert.Shard1.code_clc_1 Step.checkCodeTable_nil))
      ⟨hi.m, hi.n, hi.q, hi.q8, hi.cp, by dsimp; decide⟩ ?_
    rw [execPath_next_setReg rfl]; apply Exists.intro; constructor
    · dsimp only [Cert.Paths1.path_clc_0_to_clc_1, Cert.Paths1.path_entry_103,
        Cert.Shard1.instr_clc_1, Cert.Shard1.pc_clc_1, List.cons_append, List.nil_append]
      pcc_prod []
    · exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pcc_frame [rSharedClc, hS],
        by pcc_post [rX, b32, none32]⟩

private theorem step_clcFence (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .clcFence) (hi : Inv d) (h : AtD L g d t)
    (hc : LoaderCode d ins) (hf : LoaderFires L g d t ins e u) : LoaderStep L g d e u := by
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
  obtain ⟨-, ho⟩ := clcFence_event hs hc hf; obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hi ⊢; subst hs
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hX⟩ := h
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hS hX; subst hpc hsub hacc hflt
  have hS' : regs 821 = some (b32 L.sharedBase) := rSharedClc_eq ▸ hS
  have hcta := cta_lt hpre hg; have hmap := map_zero hpre hg (L.sharedBase + 128)
  refine mkStep (d' := ⟨.ack, m, n, q, cp, resp, x⟩) (by simp [next])
    Cert.Paths1.path_fence_2_to_mbarArrive_8_ok (hi.withSite _) ?_
  rw [execPath_next_over rfl]; apply Exists.intro; constructor
  · dsimp only [Cert.Paths1.path_fence_2_to_mbarArrive_8, Cert.Paths1.path_entry_104]
    pcc_prod [hS', readSharedAddress, hg, hcta, true_or, true_and, and_self, hmap, ackPtr,
      trunc32_ofNat_lt (by omega : L.sharedBase < 2 ^ 32),
      trunc32_ofNat_lt (by decide : 128 < 2 ^ 32), trunc32_ofNat_lt (by decide : 0 < 2 ^ 32),
      add_b32_lt (by omega : L.sharedBase + 128 < 2 ^ 32),
      trunc32_ofNat_lt (by omega : L.sharedBase + 128 < 2 ^ 32),
      toNat_ofNat_of_lt (by omega : L.sharedBase + 128 < 2 ^ 64),
      toNat_ofNat_of_lt (by decide : 0 < 2 ^ 64),
      show L.sharedBase + 128 < 2 ^ 32 by omega, BitVec.ofInt_ofNat]
  · exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pcc_frame [rX, hX],
      by pcc_post [rAckAddr, ackPtr], by pcc_post [rAckGuard]⟩

private theorem claimM_bits (x : Nat) (hx : x < 1024) :
    ((x / 64) &&& 8) ||| ((x / 2) &&& 7) = x / 512 * 8 + x / 2 % 8 := by
  have hlo : (x / 2) &&& 7 = x / 2 % 8 := by
    rw [show (7 : Nat) = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hhi : (x / 64) &&& 8 = x / 512 * 8 := by
    have hy : x / 64 < 16 := by omega
    rw [show x / 512 = (x / 64) / 8 by omega]
    generalize x / 64 = y at hy ⊢; revert y hy; decide
  rw [hlo, hhi]
  have ha : x / 512 < 2 := by omega
  have hb : x / 2 % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize x / 512 = a at ha ⊢; generalize x / 2 % 8 = b at hb ⊢; revert a b ha hb; decide

private theorem claimN_bits (x : Nat) : (x / 16) &&& 31 = x / 16 % 32 := by
  rw [show (31 : Nat) = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem ack_claim_tail {m n q cp x : Nat} {resp : Value}
    (hbase : L.sharedBase + 230400 ≤ 2 ^ 18) (hx : x < 2 ^ 32)
    (hcp : cp < 2) (hm : claimM x < 16) (hn : claimN x < 32) (hnone : x ≠ none32)
    {regs1 : Nat → Option Value} {cf1 : Option Bool}
    (hli1 : LoopInvRegs L g ⟨.ack, m, n, q, cp, resp, x⟩ ⟨382, regs1, cf1, 0, [], none⟩)
    (hx1 : regs1 815 = some (b32 x)) (hm1 : regs1 879 = some (b32 (claimM x)))
    (hn1 : regs1 878 = some (b32 (claimN x))) :
    ∃ t2, Relation.ReflTransGen (Tau kernel Prod L g)
      ⟨382, regs1, cf1, 0, [], none⟩ t2 ∧
      AtD L g ⟨.wait 0, claimM x, claimN x, 0, 1 - cp, resp, x⟩ t2 := by
  have hne' : decide (¬ x = none32) = true := decide_eq_true hnone
  have hff : truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 none32 := by decide
  have hffN : (BitVec.ofNat 64 none32).toNat = none32 := by decide
  have hcp1 : regs1 876 = some (b32 cp) := rCp_eq ▸ hli1.2.2.2.2
  apply ClcExitV5.run_lands (Step.checkCodeTable_append
    (Step.checkCodeTable_append Cert.Paths1.path_entry_108_ok Cert.Paths1.path_entry_32_ok)
    Cert.Paths1.path_entry_33_ok)
  change ∃ v, execPath Prod L g _ ⟨382, toRegsOver [] regs1, cf1, 0, [], none⟩ =
    some v ∧ AtD L g _ v
  apply Exists.intro; constructor
  · dsimp only [Cert.Paths1.path_entry_108, Cert.Paths1.path_entry_32,
      Cert.Paths1.path_entry_33, List.cons_append, List.nil_append]
    pcc_prod [hx1, hcp1, hm1, hn1, trunc32_ofNat_lt hx,
      toNat_ofNat_of_lt (by omega : x < 2 ^ 64), hff, hffN, ne_eq, Nat.cast_inj, hne']
  · obtain ⟨hW, hPA, hPB, hF0, hCP⟩ := hli1
    loader_regs at *
    have hflip : cp ^^^ 1 = 1 - cp := (by decide : ∀ p < 2, p ^^^ 1 = 1 - p) cp hcp
    have hrow : (claimM x * 512) ||| 128 = 512 * claimM x + 128 := by
      generalize claimM x = a at hm ⊢
      revert a hm
      decide
    loader_post [hW, hPA, hPB, hF0, hCP, hflip, hrow, InputRing.producerParity]

private theorem step_ack (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (hi : Inv d) (h : AtD L g d t)
    (hc : LoaderCode d ins) (hf : LoaderFires L g d t ins e u) : LoaderStep L g d e u := by
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
  obtain ⟨_, -, ho⟩ := ack_event_step hpre hg hs h hc hf; obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hi ⊢; subst hs
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hX, _, _⟩ := h
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hX; subst hpc hsub hacc hflt
  have hcp : cp < 2 := hi.cp; have hx : x < 2 ^ 32 := hi.x
  have hX' : regs 815 = some (b32 x) := rX_eq ▸ hX
  have hCp' : regs 876 = some (b32 cp) := rCp_eq ▸ hli.2.2.2.2
  have hW' : regs 48 = some (b32 11) := rWarp_eq ▸ hli.1
  by_cases hnone : x = none32
  · subst hnone
    refine mkStep (d' := ⟨.drain 0, m, n, q, cp, resp, none32⟩) (by simp [next])
      (Step.checkCodeTable_append
        (Step.checkCodeTable_append Cert.Paths1.path_mbarArrive_8_branch_ok
          Cert.Paths1.path_entry_108_ok) Cert.Paths1.path_entry_109_ok) (hi.withSite _) ?_
    rw [execPath_next_over rfl]; apply Exists.intro; constructor
    · dsimp only [Cert.Paths1.path_mbarArrive_8_branch, Cert.Paths1.path_entry_105,
        Cert.Paths1.path_entry_108, Cert.Paths1.path_entry_109, List.cons_append, List.nil_append]
      pcc_prod [hX', hCp', none32]
    · exact ⟨rfl, rfl, rfl, rfl, by rw [rWarp_eq]; pcc_frame [hW'],
        by rw [rSharedDrain_eq]; pcc_post [b32, Nat.add_zero],
        by pcc_post [rDrainAddr, b32, Fin.val_zero, Nat.mul_zero, Nat.add_zero],
        by rw [rDrainPar_eq]; pcc_post [b32]⟩
  · have hmn : claimM x < 16 ∧ claimN x < 32 := by
      unfold claimM claimN; split_ifs <;> omega
    have hne : decide (x = none32) = false := decide_eq_false hnone
    have hff : truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 none32 := by decide
    have hffN : (BitVec.ofNat 64 none32).toNat = none32 := by decide
    let claimPath := Cert.Paths1.path_mbarArrive_8_branch ++ Cert.Paths1.path_entry_106
    let path := if x > 1023 then claimPath else claimPath ++ Cert.Paths1.path_entry_107
    have hprefix := Step.checkCodeTable_append Cert.Paths1.path_mbarArrive_8_branch_ok
      Cert.Paths1.path_entry_106_ok
    have htable : checkCodeTable kernel path := by
      dsimp only [path]; split
      · exact hprefix
      · exact Step.checkCodeTable_append hprefix Cert.Paths1.path_entry_107_ok
    have hstep : ∃ regs1 cf1,
        execPath Prod L g path ⟨369, toRegsOver [] regs, cf, 0, [], none⟩ =
          some ⟨382, regs1, cf1, 0, [], none⟩ ∧
        LoopInvRegs L g ⟨.ack, m, n, q, cp, resp, x⟩ ⟨382, regs1, cf1, 0, [], none⟩ ∧
        regs1 815 = some (b32 x) ∧ regs1 879 = some (b32 (claimM x)) ∧
        regs1 878 = some (b32 (claimN x)) := by
      have hlim : (truncBits 32 (BitVec.ofInt 64 1023)).toNat = 1023 := by decide
      by_cases hbig : x > 1023
      all_goals
        simp only [path, claimPath, hbig, ↓reduceIte, Cert.Paths1.path_mbarArrive_8_branch,
          Cert.Paths1.path_entry_105, Cert.Paths1.path_entry_106, Cert.Paths1.path_entry_107,
          List.cons_append, List.nil_append]
        apply Exists.intro; apply Exists.intro; constructor
        · pcc_prod [hX', trunc32_ofNat_lt hx, toNat_ofNat_of_lt (by omega : x < 2 ^ 64),
            hff, hffN, hlim, Nat.cast_inj, hne, hbig]
        · refine ⟨loopInv_over hli, by pcc_frame [hX'], ?_, ?_⟩
          all_goals first
            | (pcc_post [b32, claimM, claimN, hbig]; done)
            | pcc_post [b32, claimM, claimN, hbig, ite_false,
                Nat.mod_eq_of_lt (by omega : x < 4294967296),
                claimM_bits x (by omega), claimN_bits x]
    obtain ⟨regs1, cf1, hx1, hli1, hrx1, hrm1, hrn1⟩ := hstep
    obtain ⟨t2, hr2, ht2⟩ :=
      ack_claim_tail hbase hx hcp hmn.1 hmn.2 hnone hli1 hrx1 hrm1 hrn1
    exact ⟨⟨.wait 0, claimM x, claimN x, 0, 1 - cp, resp, x⟩, t2, by simp [next, hnone],
      (run_rtg (runPath_generic htable (by rw [execPath_next_over rfl]; exact hx1))).trans hr2,
      ht2, ⟨hmn.1, hmn.2, show (0 : Nat) < 128 by decide, rfl, by dsimp; omega, hx⟩⟩

private theorem step_drain (hpre : Pre P L mem0) (i : Fin 4)
    (hs : d.site = .drain i) (hi : Inv d) (h : AtD L g d t)
    (hc : LoaderCode d ins) (hf : LoaderFires L g d t ins e u) : LoaderStep L g d e u := by
  have hbase : L.sharedBase + 230400 ≤ 2 ^ 18 := hpre.sharedRange
  obtain ⟨ok, _, rfl, ho⟩ := drain_event_step hpre i hs h hc hf
  obtain rfl := Option.some.inj ho
  rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs; subst s
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hW, hS, hA, hP⟩ := h
  simp only at hpc hsub hacc hflt; subst pc sub acc fault
  clear hc hf ho
  let pc := Ref.refPcs.loaderPc (.drain i)
  cases ok with
  | false =>
    refine mkStep (d' := ⟨.drain i, m, n, q, cp, resp, x⟩) (by simp [next])
      (path := shardPath [pc + 1, pc + 2]) (by fin_cases i <;> loader_table) hi ?_
    rw [execPath_next_setReg rfl]
    fin_cases i <;> (loader_regs at *) <;> (apply Exists.intro; constructor)
    all_goals first
      | loader_run []
      | loader_post [hW, hS, hA, hP]
  | true =>
    by_cases hn : i.val + 1 < 4
    · let i' : Fin 4 := ⟨i.val + 1, hn⟩
      refine mkStep (d' := ⟨.drain i', m, n, q, cp, resp, x⟩) (by simp [next, hn, i'])
        (path := shardPath [pc + 1, pc + 3]) (by fin_cases i <;> loader_table)
        (hi.withSite _) ?_
      rw [execPath_next_setReg rfl]
      fin_cases i <;> try exact False.elim ((by decide : ¬ 3 + 1 < 4) hn)
      all_goals
        loader_regs at *
        apply Exists.intro; constructor
        · loader_run [hS]
        · loader_post [hW, hS, hP, i']
    · obtain rfl : i = 3 := Fin.ext (by omega)
      refine mkStep (d' := ⟨.exitArrive, m, n, q, cp, resp, x⟩) (by simp [next])
        (Step.checkCodeTable_append
          (Step.checkCodeTable_append Cert.Paths1.path_mbarWait_12_branch_ok
            Cert.Paths1.path_entry_121_ok) Cert.Paths4.path_entry_247_ok) (hi.withSite _) ?_
      rw [execPath_next_setReg rfl]; apply Exists.intro; constructor
      · dsimp only [Cert.Paths1.path_mbarWait_12_branch, Cert.Paths1.path_entry_119,
          Cert.Paths1.path_entry_121, Cert.Paths4.path_entry_247, List.cons_append, List.nil_append]
        pcc_prod [show regs 48 = some (b32 11) from rWarp_eq ▸ hW]
      · exact ⟨rfl, rfl, rfl, rfl, by pcc_post [rExitPred]⟩
end

private abbrev LoaderResult (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) : Prop :=
  (next L g d e = some none ∨
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
      AtD L g d' t' ∧ Inv d' ∧ ArriveLead L g d') ∨
  (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u)

/-- Every continuing loader firing satisfies the machine's step obligation. -/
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
  have wrap : LoaderStep L g d e u → LoaderResult L g d e u := by
    rintro ⟨d', t', hn, hr, ht, hi'⟩
    exact .inl (.inr ⟨d', t', hn, hr, ht, hi', next_arriveLead hi.2 hn⟩)
  cases hs : d.site with
  | wait b => exact wrap (step_wait b hpre hs hi.1 h hc hf)
  | load b j => exact wrap (step_load b hpre hg j hs hi.1 h hc hf)
  | arrive b => exact wrap (step_arrive hpre hg b hs hi.1 h hc hf)
  | clcWait => exact wrap (step_clcWait hpre hs hi.1 h hc hf)
  | clcLoad =>
    rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hi ⊢; subst hs
    obtain ⟨bs, rfl, ho⟩ := clcLoad_event hpre rfl h hc hf
    obtain rfl := Option.some.inj ho
    obtain ⟨hpc, hsub, hacc, hflt, hli, hS, _⟩ := h
    have hr := ClcExitV5.decode_response (L := L) (g := g) (bs := bs) (by decide)
      (codeTable_getElem? Cert.Paths1.path_load_0_to_clc_0_ok List.mem_cons_self)
      (codeTable_getElem? Cert.Paths1.path_load_0_to_clc_0_ok
        (List.mem_cons_of_mem _ List.mem_cons_self))
      Cert.Shard1.code_clc_0 hpc hsub hacc hflt
    cases hq' : responseOf bs with
    | none => exact .inr ⟨by simp [next, hq'], hr.2 hq'⟩
    | some rr =>
      obtain ⟨t', hl', hpc', hsub', hacc', hf', hd, hframe⟩ := hr.1 rr hq'
      exact wrap ⟨⟨.clcStatus, m, n, q, cp, .clc rr, x⟩, t', by simp [next, hq'], hl',
        ⟨by rw [hpc']; rfl, hsub', hacc', hf',
          loopInv_mono hli rfl (fun r hm => hframe r (freshFrom_iff.mp (List.all_eq_true.mp
            (by decide : loopInvList.all (freshFrom [972, 929, 930, 973]) = true) r hm))),
          (hframe rSharedClc (by decide)).trans hS, hd⟩,
        ⟨hi.1.m, hi.1.n, hi.1.q, hi.1.q8, hi.1.cp, hi.1.x⟩⟩
  | clcStatus => exact wrap (step_clcStatus hs hi.1 h hc hf)
  | clcFirst =>
    rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hi ⊢; subst hs
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_clc_1)
    obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hResp, _⟩ := h
    obtain ⟨rr, _, rfl, hq', rfl, rfl⟩ := ClcExitV5.query_value hResp hf
    obtain ⟨⟨cx, cy, cz⟩, hfc⟩ : ∃ c, rr.firstCta = some c := by
      cases hfc : rr.firstCta with
      | none => simp [clcQueryValue, hfc] at hq'
      | some c => exact ⟨c, rfl⟩
    simp only [clcQueryValue, hfc, pure, Except.pure, Except.ok.injEq] at hq'; subst hq'
    exact wrap ⟨⟨.clcFence, m, n, q, cp, .clc rr, cx.toNat⟩,
      PTX.next (setReg t rX (b32 cx.toNat)), by simp [next, hfc], .refl,
      ⟨by simp [PTX.next, setReg, hpc]; rfl, hsub, hacc, hflt,
        loopInv_mono hli rfl (fun r hm => setReg_ne (fresh_ne (List.all_eq_true.mp
          (by decide : loopInvList.all (freshFrom [rX]) = true) r hm) (by simp))),
        by rw [next_regs, setReg_ne (by decide)]; exact hS, by simp [PTX.next, setReg]⟩,
      ⟨hi.1.m, hi.1.n, hi.1.q, hi.1.q8, hi.1.cp, cx.isLt⟩⟩
  | clcFence => exact wrap (step_clcFence hpre hg hs hi.1 h hc hf)
  | ack => exact wrap (step_ack hpre hg hs hi.1 h hc hf)
  | drain i => exact wrap (step_drain hpre i hs hi.1 h hc hf)
  | exitArrive =>
    rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hi ⊢; subst hs
    obtain ⟨-, ho⟩ := exitArrive_event rfl hc hf; obtain rfl := Option.some.inj ho
    exact wrap ⟨⟨.exitWait, m, n, q, cp, resp, x⟩, PTX.next t, by simp [next], .refl,
      ⟨by simp [PTX.next, h.1]; rfl, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, hi.1.withSite _⟩
  | exitWait =>
    rcases d with ⟨s, m, n, q, cp, resp, x⟩; simp only at hs h hi ⊢; subst hs
    obtain ⟨-, ho⟩ := exitWait_event rfl hc hf; obtain rfl := Option.some.inj ho
    obtain ⟨t', hrt, hpc', hsub', hacc', hflt', -⟩ :=
      ClcExitV5.exit_wait_run ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2⟩
    exact wrap ⟨⟨.exit, m, n, q, cp, resp, x⟩, t', by simp [next], hrt,
      ⟨hpc', hsub', hacc', hflt', trivial⟩, hi.1.withSite _⟩
  | exit => exact (site_ret_succ (by rw [hs] at hc; exact hc) Cert.Shard4.code_exit_0
      (by rw [hs] at hf; exact hf)).elim

end
end PTX.Kernels.Fp16Gemm8192.Proof.Loader
