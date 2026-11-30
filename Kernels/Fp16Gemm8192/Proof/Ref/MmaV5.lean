-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Mma
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Objects
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Kernels.Fp16Gemm8192.Proof.Support.TmaMma
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Paths3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Tc
import Tactics.ExecRun

public section

/-! # Pure-PCC v5.3 MMA thread refinement (`Ref/MmaV5.lean`)

Discharges all 15 MMA site event specifications, no-UB obligations (`tmpl_ok`), and the full
`SiteMachine.StepAt` transition proof (`step_mma`) directly over `Cert.Shard3`/`Paths3`/
`Shard4`/`Paths4`/`Regs` using `pcc_run`, `UnrollSpec` + `unroll_runPath_sound` (zero `fin_cases`),
and `Lemmas.V5.SiteStep.{Mem,Sync,Tma,Tc}`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Mma
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Cert

noncomputable section

/-! ## 1. `Prod` local-execution & bit-arithmetic helpers -/

private theorem prod_noSeg (L : Launch) (g : Nat) (t : TState) :
    ∀ a ∈ Prod, a.segmentRule L g t = none := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> rfl

private theorem prod_int (L : Launch) (g : Nat) (t : TState) (i : IntInstr) :
    execLocalA Prod L g t (.int i) = execLocal L g t (.int i) :=
  execLocalA_of_noSeg_noRule (prod_noSeg L g t) (prod_localRule_none rfl L g t)

private theorem prod_move (L : Launch) (g : Nat) (t : TState) (m : MoveInstr) :
    execLocalA Prod L g t (.move m) = execLocal L g t (.move m) :=
  execLocalA_of_noSeg_noRule (prod_noSeg L g t) (prod_localRule_none rfl L g t)

private theorem prod_bra (L : Launch) (g : Nat) (t : TState) (target : Nat) (u : Bool) :
    execLocalA Prod L g t (.bra target u) = execLocal L g t (.bra target u) :=
  execLocalA_of_noSeg_noRule (prod_noSeg L g t) (prod_localRule_none rfl L g t)

private theorem prod_addr (L : Launch) (g : Nat) (t : TState) (c : AddrInstr) :
    execLocalA Prod L g t (.addr c) = execLocal L g t (.addr c) :=
  execLocalA_of_noSeg_noRule (prod_noSeg L g t) (prod_localRule_none rfl L g t)

private theorem prod_cvt_u64_u32 (L : Launch) (g : Nat) (t : TState) (d : Nat) (s : Opnd) :
    execLocalA Prod L g t (.cvt ⟨.int .u 64, .int .u 32, none, false, false, false, false, false,
        false, false, d, .same, [s]⟩) =
      execLocal L g t (.cvt ⟨.int .u 64, .int .u 32, none, false, false, false, false, false,
        false, false, d, .same, [s]⟩) :=
  execLocalA_of_noSeg_noRule (prod_noSeg L g t) (prod_localRule_none rfl L g t)

private theorem flip_bit {x : Nat} (hx : x < 2) :
    BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 (1 - x) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> decide

private theorem trunc32_lt {x : Nat} (hx : x < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

private theorem add_b32_ofNat {a b : Nat} (h : a + b < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a + BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add_b32_trunc {a b : Nat} (h : a + b < 2 ^ 32) :
    truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + truncBits 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add_b32_trunc_r {a b : Nat} (h : a + b < 2 ^ 32) :
    truncBits 32 (BitVec.ofNat 64 a + truncBits 32 (BitVec.ofNat 64 b)) =
      BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_bne_of_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hne this

private theorem truncBits_64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x.isLt]

private theorem contains_eq_false_not_mem {xs : List Nat} {x : Nat}
    (h : xs.contains x = false) : x ∉ xs := by
  simp at h; exact h

private theorem ne_of_mem_of_not_mem {xs : List Nat} {a b : Nat}
    (ha : a ∈ xs) (hb : b ∉ xs) : a ≠ b :=
  fun h => hb (h ▸ ha)

private theorem runPath_rtg {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t t' : TState}
    (hok : checkCodeTable kernel path) (hev : execPath Prod L g path t = some t') :
    Relation.ReflTransGen (Tau kernel Prod L g) t t' :=
  run_rtg (runPath_generic hok hev)

private theorem add_b64_ofNat {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

private theorem desc_shift_and {sb off : Nat} (hsb : sb % 1024 = 0) (hoff : off % 1024 = 0)
    (hsum : sb + off < 2 ^ 18) :
    truncBits 32 (BitVec.ofNat 64 (sb + off) >>> 4 &&& BitVec.ofNat 64 16320) =
      BitVec.ofNat 64 ((sb + off) / 16) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (sb + off) / 16 < 2 ^ 14 := by omega
  have hq : ((sb + off) / 16) &&& 16320 = (sb + off) / 16 := by
    obtain ⟨m, hm⟩ : ∃ m, (sb + off) / 16 = 64 * m := ⟨(sb + off) / 1024, by omega⟩
    have hm' : m < 256 := by omega
    rw [hm]
    have h64 : (64 * m) &&& 16320 = 64 * (m &&& 255) := by
      have : (64 * m) = m <<< 6 := by rw [Nat.shiftLeft_eq]; omega
      have h16 : (16320 : Nat) = 255 <<< 6 := by decide
      rw [this, h16, ← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq]; omega
    rw [h64, Nat.and_two_pow_sub_one_eq_mod m 8, Nat.mod_eq_of_lt hm']
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show sb + off < 2 ^ 64 by omega), show (2 ^ 4 : Nat) = 16 by decide, hq]
  omega

private theorem desc_or_add {u : Nat} (hu : u < 2 ^ 16) :
    BitVec.ofNat 64 u ||| BitVec.ofNat 64 descC = BitVec.ofNat 64 (descC + u) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : descC + u < 2 ^ 64 := by unfold descC; omega
  have hor : u ||| descC = descC + u := by
    have hdiv : descC = (descC / 2 ^ 16) * 2 ^ 16 := by decide
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, hdiv, Nat.mul_comm (descC / 2 ^ 16), Nat.testBit_two_pow_mul_add _ hu,
      Nat.testBit_two_pow_mul]
    by_cases hi : i < 16
    · have hge : ¬ (16 ≤ i) := by omega
      simp [hi, hge]
    · have hge : 16 ≤ i := by omega
      have h0 : u.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) hge))
      simp [hi, hge, h0]
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show u < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show descC < 2 ^ 64 by decide), hor, Nat.mod_eq_of_lt hlt]

private theorem inv_site {d d' : D} (h : Inv d) (hw : d'.w = d.w := by rfl)
    (hq : d'.q = d.q := by rfl) (hfp : d'.fp = d.fp := by rfl)
    (hap : d'.ap = d.ap := by rfl) (hcp : d'.cp = d.cp := by rfl)
    (hx : d'.x = d.x := by rfl) : Inv d' :=
  ⟨hw ▸ h.w, hq ▸ h.q, hq ▸ h.q4, hfp ▸ h.fp, hap ▸ h.ap, hcp ▸ h.cp, hx ▸ h.x⟩

private abbrev pW : Nat := Cert.Regs.reg_shfl_0_dst
private abbrev pElectFlag : Nat :=
  opDst0 (Cert.Paths3.path_elect_3_branch.getD 0 (0, ⟨none, .ret⟩)).2.op
private abbrev pClcSmem : Nat :=
  opDst0 (Cert.Paths3.path_entry_144.getD 0 (0, ⟨none, .ret⟩)).2.op
private abbrev pQ : Nat := Cert.Regs.reg_mbarArrive_11_addr_rhs
private abbrev pLoopSmem : Nat :=
  opDst0 (Cert.Paths3.path_entry_154.getD 0 (0, ⟨none, .ret⟩)).2.op
private abbrev pAccFlag : Nat :=
  opDst0 (Cert.Paths3.path_entry_153.getD 0 (0, ⟨none, .ret⟩)).2.op
private abbrev pBBase : Nat :=
  opSrc (Cert.Paths3.path_mma_1_to_mma_2.getD 0 (0, ⟨none, .ret⟩)).2.op 0
private abbrev pExitPred : Nat :=
  insGuard (Cert.Paths4.path_bar_21_branch.getD 0 (0, ⟨none, .ret⟩)).2
private abbrev pElectBra : Nat :=
  insGuard (Cert.Paths3.path_elect_3_branch.getD 2 (0, ⟨none, .ret⟩)).2
private abbrev pClcFlag : Nat :=
  opDst0 (Cert.Paths3.path_clc_5_to_clc_6.getD 0 (0, ⟨none, .ret⟩)).2.op
private abbrev pAckOne : Nat :=
  opDst0 (Cert.Paths3.path_fence_4_to_mbarArrive_11.getD 3 (0, ⟨none, .ret⟩)).2.op
private abbrev pTripPred : Nat :=
  insGuard (Cert.Paths3.path_tc_4_branch.getD 3 (0, ⟨none, .ret⟩)).2
private abbrev pExitCmp : Nat :=
  insGuard (Cert.Paths3.path_tc_5_branch.getD 3 (0, ⟨none, .ret⟩)).2

private theorem rW_eq : rW = pW := by decide +kernel
private theorem rElectFlag_eq : rElectFlag = pElectFlag := by decide +kernel
private theorem rClcSmem_eq : rClcSmem = pClcSmem := by decide +kernel
private theorem rQ_eq : rQ = pQ := by decide +kernel
private theorem rLoopSmem_eq : rLoopSmem = pLoopSmem := by decide +kernel
private theorem rAccFlag_eq : rAccFlag = pAccFlag := by decide +kernel
private theorem rBBase_eq : rBBase = pBBase := by decide +kernel
private theorem rExitPred_eq : rExitPred = pExitPred := by decide +kernel

private theorem setReg_toRegsOver {pc sub : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {r : Nat} {v : Value} :
    PTX.next (setReg ⟨pc, regs, cf, sub, acc, none⟩ r v) =
      ⟨pc + 1, toRegsOver [(r, v)] regs, cf, sub, acc, none⟩ := by
  simp only [PTX.next, setReg]
  congr 1
  funext k
  by_cases hkr : k = r
  · subst hkr; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hkr, beq_false_of_ne hkr]

private theorem loopInv_mono {L : Launch} {d d' : D} {t t' : TState}
    (h : LoopInv L d t) (hw : d'.w = d.w) (hap : d'.ap = d.ap) (hcp : d'.cp = d.cp)
    (hfp : d'.fp = d.fp)
    (hr : ∀ r ∈ [rW, rAccBar, rAccCommitBar, rTmemD, rAccPar, rClcPar, rFullPar, rBBase,
        mmaA 0 0, mmaB 0 0, mmaA 0 1, mmaB 0 1, mmaA 0 2], t'.regs r = t.regs r) :
    LoopInv L d' t' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨by rw [hw]; exact (hr _ (by simp)).trans h1,
    by rw [hw]; exact (hr _ (by simp)).trans h2,
    by rw [hw]; exact (hr _ (by simp)).trans h3,
    by rw [hw]; exact (hr _ (by simp)).trans h4,
    by rw [hap]; exact (hr _ (by simp)).trans h5,
    by rw [hcp]; exact (hr _ (by simp)).trans h6,
    by rw [hfp]; exact (hr _ (by simp)).trans h7,
    (hr _ (by simp)).trans h8,
    by rw [hw]; exact (hr _ (by simp)).trans h9,
    (hr _ (by simp)).trans h10,
    by rw [hw]; exact (hr _ (by simp)).trans h11,
    (hr _ (by simp)).trans h12,
    by rw [hw]; exact (hr _ (by simp)).trans h13⟩

private theorem loopInv_setReg {L : Launch} {d : D} {t : TState} {r : Nat} {v : Value}
    (h : LoopInv L d t)
    (hne : r ∉ [rW, rAccBar, rAccCommitBar, rTmemD, rAccPar, rClcPar, rFullPar, rBBase,
        mmaA 0 0, mmaB 0 0, mmaA 0 1, mmaB 0 1, mmaA 0 2]) :
    LoopInv L d (setReg t r v) :=
  loopInv_mono h rfl rfl rfl rfl fun r' hr' => by
    have : r' ≠ r := fun heq => hne (heq ▸ hr')
    simp [setReg, this]

private theorem loopInv_repc {L : Launch} {d d' : D} {t : TState} {pc' : Nat}
    (h : LoopInv L d t) (hw : d'.w = d.w := by rfl) (hap : d'.ap = d.ap := by rfl)
    (hcp : d'.cp = d.cp := by rfl) (hfp : d'.fp = d.fp := by rfl) :
    LoopInv L d' { t with pc := pc' } :=
  loopInv_mono h hw hap hcp hfp fun _ _ => rfl

private theorem toRegsOver_of_not_mem {m : List (Nat × Value)} {base : Nat → Option Value} {r : Nat}
    (h : (m.map Prod.fst).contains r = false) : toRegsOver m base r = base r := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rw [toRegsOver_cons]
    have hne : (r == kv.1) = false := beq_false_of_ne h.1
    rw [hne]
    exact ih h.2

private theorem regs_over_old {m : List (Nat × Value)} {base : Nat → Option Value} {r : Nat}
    {v : Option Value} (h : base r = v)
    (hdisj : (m.map Prod.fst).contains r = false := by
      simp only [List.map_cons, List.map_nil]; decide) :
    toRegsOver m base r = v :=
  (toRegsOver_of_not_mem hdisj).trans h

private theorem loopInv_over {L : Launch} {d d' : D} {pc pc' sub : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : LoopInv L d ⟨pc, regs, cf, sub, acc, none⟩)
    (hw : d'.w = d.w := by rfl) (hap : d'.ap = d.ap := by rfl)
    (hcp : d'.cp = d.cp := by rfl) (hfp : d'.fp = d.fp := by rfl)
    (hdisj : ([rW, rAccBar, rAccCommitBar, rTmemD, rAccPar, rClcPar, rFullPar, pBBase,
        mmaA 0 0, mmaB 0 0, mmaA 0 1, mmaB 0 1, mmaA 0 2].all fun r =>
          !(m.map Prod.fst).contains r) = true := by
      simp only [List.map_cons, List.map_nil]; decide) :
    LoopInv L d' ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ :=
  loopInv_mono h hw hap hcp hfp fun r hr => by
    rw [rBBase_eq] at hr
    exact toRegsOver_of_not_mem (by simpa using List.all_eq_true.mp hdisj r hr)

private theorem toRegsOver_nil_eq (regs : Nat → Option Value) : toRegsOver [] regs = regs := rfl

/-! ## 2. UnrollSpec tables & O(1) parametric certificates (zero `fin_cases`) -/

private structure FullRow where
  s : Fin 4
  pc : Nat
  pred : Nat
  addr : Nat
  mmaPc : Nat
  aReg : Nat
  bReg : Nat
  enReg : Nat

private def fullRows : List FullRow :=
  [⟨0, Cert.Shard3.pc_mbarWait_17, Cert.Regs.reg_mbarWait_17_dst, Cert.Regs.reg_mbarWait_17_addr,
      Cert.Shard3.pc_mma_0, Cert.Regs.reg_mma_0_src0, Cert.Regs.reg_mma_0_src1,
      Cert.Regs.reg_mma_0_src4⟩,
   ⟨1, Cert.Shard3.pc_mbarWait_18, Cert.Regs.reg_mbarWait_18_dst, Cert.Regs.reg_mbarWait_18_addr,
      Cert.Shard3.pc_mma_4, Cert.Regs.reg_mma_4_src0, Cert.Regs.reg_mma_4_src1,
      Cert.Regs.reg_mma_4_src4⟩,
   ⟨2, Cert.Shard3.pc_mbarWait_19, Cert.Regs.reg_mbarWait_19_dst, Cert.Regs.reg_mbarWait_19_addr,
      Cert.Shard3.pc_mma_8, Cert.Regs.reg_mma_8_src0, Cert.Regs.reg_mma_8_src1,
      Cert.Regs.reg_mma_8_src4⟩,
   ⟨3, Cert.Shard3.pc_mbarWait_20, Cert.Regs.reg_mbarWait_20_dst, Cert.Regs.reg_mbarWait_20_addr,
      Cert.Shard3.pc_mma_12, Cert.Regs.reg_mma_12_src0, Cert.Regs.reg_mma_12_src1,
      Cert.Regs.reg_mma_12_src4⟩]

private def fullRowOf (s : Fin 4) : FullRow := fullRows.getD s.val (fullRows.head (by decide))

private theorem fullRowOf_mem (s : Fin 4) : fullRowOf s ∈ fullRows := by
  match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [fullRowOf, fullRows]

private theorem fullRowOf_spec (s : Fin 4) :
    (fullRowOf s).s = s ∧ (fullRowOf s).pc = Ref.refPcs.mmaPc (.full s) ∧
    (fullRowOf s).addr = fullAddr s ∧ (fullRowOf s).mmaPc = Ref.refPcs.mmaPc (.mma s 0) ∧
    (fullRowOf s).aReg = mmaA s 0 ∧ (fullRowOf s).bReg = mmaB s 0 ∧
    (fullRowOf s).enReg = mmaEn s 0 := by
  match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def fullSiteSpec : UnrollSpec FullRow where
  rows := fullRows
  tmpl r := [(r.pc, ⟨none, .mbarWait r.pred r.addr 0 (.reg rFullPar) true .cta⟩)]

private theorem fullSiteSpec_ok : checkUnrollCode kernel fullSiteSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard3.shardCode_ok
    (pcs := fullRows.map (·.pc)) (by kernel_rfl)

private theorem fullSite_code (s : Fin 4) :
    kernel.code[Ref.refPcs.mmaPc (.full s)]? =
      some ⟨none, .mbarWait (fullRowOf s).pred (fullAddr s) 0 (.reg rFullPar) true .cta⟩ := by
  have h := codeTable_getElem? (checkUnrollCode_row fullSiteSpec_ok (fullRowOf_mem s))
    (List.mem_singleton.mpr rfl)
  obtain ⟨-, hpc, haddr, -⟩ := fullRowOf_spec s
  rwa [hpc, haddr] at h

/-- Parametric instruction lookup for all 4 `full` poll sites (zero `fin_cases`). -/
theorem code_full_site (s : Fin 4) :
    ∃ pred, kernel.code[Ref.refPcs.mmaPc (.full s)]? =
      some ⟨none, .mbarWait pred (fullAddr s) 0 (.reg rFullPar) true .cta⟩ :=
  ⟨(fullRowOf s).pred, fullSite_code s⟩

private def fullFailSpec : UnrollSpec FullRow where
  rows := fullRows
  tmpl r :=
    [(r.pc + 1, ⟨some (r.pred, false), .bra (r.pc + 3) true⟩),
     (r.pc + 2, ⟨none, .bra r.pc true⟩)]

private theorem fullFailSpec_ok : checkUnrollCode kernel fullFailSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard3.shardCode_ok
    (pcs := fullRows.flatMap fun r => [r.pc + 1, r.pc + 2]) (by kernel_rfl)

private theorem fullFail_run {L : Launch} {g : Nat} (s : Fin 4) {t : TState}
    (hpc : t.pc = (fullRowOf s).pc + 1) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none) (hp : t.regs (fullRowOf s).pred = some (.pred false)) :
    ∃ t', run kernel Prod L g 2 t = some t' ∧
      t' = { t with pc := (fullRowOf s).pc } := by
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hsub hacc hflt hp; subst hsub hacc hflt
  exact unroll_runPath_sound (K := kernel) (A := Prod) (L := L) (g := g)
    (spec := fullFailSpec) (P := fun r => pc = r.pc + 1 ∧ regs r.pred = some (.pred false))
    (init := fun _ => ⟨pc, regs, cf, 0, [], none⟩)
    (Q := fun r t' => t' = ⟨r.pc, regs, cf, 0, [], none⟩)
    fullFailSpec_ok
    (fun r _ ⟨hpc', hp'⟩ => by
      subst hpc'
      refine ⟨⟨r.pc, regs, cf, 0, [], none⟩, ?_, rfl⟩
      dsimp only [fullFailSpec]
      pcc_run [prod_bra, hp'])
    (fullRowOf_mem s) ⟨hpc, hp⟩

private def fullSuccRows : List FullRow := fullRows.tail

private def fullSuccSpec : UnrollSpec FullRow where
  rows := fullSuccRows
  tmpl r :=
    [(r.pc + 1, ⟨some (r.pred, false), .bra (r.pc + 3) true⟩),
     (r.pc + 3, ⟨none, .int ⟨.add, .int .s 64, false, [some r.aReg],
       [.reg (mmaA 0 0), .imm (2048 * r.s.val : Int)]⟩⟩),
     (r.pc + 4, ⟨none, .int ⟨.add, .int .s 64, false, [some r.bReg],
       [.reg pBBase, .imm ((descC + 1024 * r.s.val : Nat) : Int)]⟩⟩),
     (r.pc + 5, ⟨none, .int ⟨.setp .ne none, .int .b 32, false, [some r.enReg],
       [.reg pAccFlag, .imm 0]⟩⟩)]

private theorem fullSuccSpec_ok : checkUnrollCode kernel fullSuccSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard3.shardCode_ok
    (pcs := fullSuccRows.flatMap fun r => [r.pc + 1, r.pc + 3, r.pc + 4, r.pc + 5]) (by kernel_rfl)

private theorem fullSucc_row_mem {s : Fin 4} (hs : 0 < s.val) : fullRowOf s ∈ fullSuccRows := by
  match s with
  | ⟨0, _⟩ => simp at hs
  | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [fullRowOf, fullSuccRows, fullRows]

private def loopPreserved : List Nat :=
  [rW, rAccBar, rAccCommitBar, rTmemD, rAccPar, rClcPar, rFullPar, pBBase,
   mmaA 0 0, mmaB 0 0, mmaA 0 1, mmaB 0 1, mmaA 0 2,
   rClcX, pQ, pLoopSmem, rIdesc, rMask0, pAccFlag, rCommitMask]

private theorem fullSucc_disj :
    checkList fullSuccRows (fun r =>
      r.aReg != pBBase && r.aReg != pAccFlag && r.bReg != pAccFlag &&
      r.pc + 6 == r.mmaPc &&
      !(loopPreserved.contains r.aReg) &&
      !(loopPreserved.contains r.bReg) &&
      !(loopPreserved.contains r.enReg) &&
      r.aReg != r.bReg && r.aReg != r.enReg && r.bReg != r.enReg) = true := by
  decide

private theorem fullSucc_run {L : Launch} {g : Nat}
    {s : Fin 4} (hs : 0 < s.val) {w : Nat} {t : TState}
    (hpc : t.pc = (fullRowOf s).pc + 1) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none)
    (hp : t.regs (fullRowOf s).pred = some (.pred true))
    (hA0 : t.regs (mmaA 0 0) = some (b64 (aDesc L w)))
    (hB0 : t.regs pBBase = some (b64 (bBase L)))
    (hF : t.regs pAccFlag = some (b32 1)) :
    ∃ t', run kernel Prod L g 4 t = some t' ∧
      t' = { setReg (setReg (setReg t (fullRowOf s).aReg
               (b64 (aDesc L w + 2048 * s.val)))
             (fullRowOf s).bReg (b64 (descC + bBase L + 1024 * s.val)))
           (fullRowOf s).enReg (.pred true) with pc := (fullRowOf s).mmaPc } := by
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hsub hacc hflt hp hA0 hB0 hF; subst hsub hacc hflt
  have hmem := fullSucc_row_mem hs
  have h := unroll_runPath_sound (K := kernel) (A := Prod) (L := L) (g := g)
    (spec := fullSuccSpec)
    (P := fun r => pc = r.pc + 1 ∧ regs r.pred = some (.pred true))
    (init := fun _ => ⟨pc, regs, cf, 0, [], none⟩)
    (Q := fun r t' => t' = { setReg (setReg (setReg ⟨pc, regs, cf, 0, [], none⟩ r.aReg
        (b64 (aDesc L w + 2048 * r.s.val)))
        r.bReg (b64 (descC + bBase L + 1024 * r.s.val))) r.enReg (.pred true) with pc := r.mmaPc })
    fullSuccSpec_ok
    (fun r hr ⟨hpc', hp'⟩ => by
      subst hpc'
      have hd := checkList_sound fullSucc_disj hr
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hd
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hpc6⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hd
      have himmA : BitVec.ofInt 64 (2048 * (r.s.val : Int)) =
          BitVec.ofNat 64 (2048 * r.s.val) := by
        change BitVec.ofInt 64 ((2048 : Nat) * (r.s.val : Nat) : Int) = _
        rw [← Int.natCast_mul]; exact BitVec.ofInt_natCast 64 _
      have himmB : BitVec.ofInt 64 ((descC + 1024 * r.s.val : Nat) : Int) =
          BitVec.ofNat 64 (descC + 1024 * r.s.val) := BitVec.ofInt_natCast 64 _
      have hsumB : bBase L + (descC + 1024 * r.s.val) = descC + bBase L + 1024 * r.s.val := by
        omega
      refine ⟨_, ?_, rfl⟩
      dsimp only [fullSuccSpec]
      pcc_run [prod_bra, prod_int, hp', hA0, hB0, hF,
        Function.update_of_ne h1.symm, Function.update_of_ne h2.symm, Function.update_of_ne h3.symm,
        truncBits_64, himmA, himmB, add_b64_ofNat, hsumB, hpc6])
    hmem ⟨hpc, hp⟩
  have hrs := (fullRowOf_spec s).1
  rw [hrs] at h
  exact h

/-! ### MMA site & transition UnrollSpecs (16× sites, 10× next-MMA, 3× to-commit) -/

private structure MmaRow where
  s : Fin 4
  j : Fin 4
  pc : Nat
  aReg : Nat
  bReg : Nat
  enReg : Nat

private def mmaRows : List MmaRow :=
  (List.finRange 4).flatMap fun s => (List.finRange 4).map fun j =>
    ⟨s, j, Ref.refPcs.mmaPc (.mma s j), mmaA s j, mmaB s j, mmaEn s j⟩

private def mmaRowOf (s j : Fin 4) : MmaRow :=
  ⟨s, j, Ref.refPcs.mmaPc (.mma s j), mmaA s j, mmaB s j, mmaEn s j⟩

private theorem mmaRowOf_mem (s j : Fin 4) : mmaRowOf s j ∈ mmaRows := by
  simp [mmaRows, mmaRowOf, List.mem_finRange]

private def mmaSiteSpec : UnrollSpec MmaRow where
  rows := mmaRows
  tmpl r :=
    [(r.pc, ⟨none, .tcMma (.dense .two false .f16 rTmemD (.smem (.reg r.aReg)) (.reg r.bReg)
      (.reg rIdesc) (List.replicate 8 (.reg rMask0)) (.reg r.enReg))⟩)]

private theorem mmaSiteSpec_ok : checkUnrollCode kernel mmaSiteSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard3.shardCode_ok
    (pcs := mmaRows.map (·.pc)) (by kernel_rfl)

private theorem mmaSite_code (s j : Fin 4) :
    kernel.code[Ref.refPcs.mmaPc (.mma s j)]? =
      some ⟨none, .tcMma (.dense .two false .f16 rTmemD (.smem (.reg (mmaA s j)))
        (.reg (mmaB s j)) (.reg rIdesc) (List.replicate 8 (.reg rMask0)) (.reg (mmaEn s j)))⟩ :=
  codeTable_getElem? (checkUnrollCode_row mmaSiteSpec_ok (mmaRowOf_mem s j))
    (List.mem_singleton.mpr rfl)

/-- Parametric instruction lookup for all 16 `mma` sites (zero `fin_cases`). -/
theorem code_mma_site (s j : Fin 4) :
    kernel.code[Ref.refPcs.mmaPc (.mma s j)]? =
      some ⟨none, .tcMma (.dense .two false .f16 rTmemD (.smem (.reg (mmaA s j)))
        (.reg (mmaB s j)) (.reg rIdesc) (List.replicate 8 (.reg rMask0)) (.reg (mmaEn s j)))⟩ :=
  mmaSite_code s j

private structure MmaNextRow where
  s : Fin 4
  j : Fin 4
  pc : Nat
  nextPc : Nat
  aNext : Nat
  bNext : Nat
  enNext : Nat
  deriving DecidableEq

private def mmaNextRowOf (s : Fin 4) (j : Fin 4) (hj : j.val + 1 < 4) : MmaNextRow :=
  let j' : Fin 4 := ⟨j.val + 1, hj⟩
  ⟨s, j, Ref.refPcs.mmaPc (.mma s j), Ref.refPcs.mmaPc (.mma s j'),
    mmaA s j', mmaB s j', mmaEn s j'⟩

private def mmaNextRows : List MmaNextRow :=
  [mmaNextRowOf 0 2 (by decide),
   mmaNextRowOf 1 0 (by decide), mmaNextRowOf 1 1 (by decide), mmaNextRowOf 1 2 (by decide),
   mmaNextRowOf 2 0 (by decide), mmaNextRowOf 2 1 (by decide), mmaNextRowOf 2 2 (by decide),
   mmaNextRowOf 3 0 (by decide), mmaNextRowOf 3 1 (by decide), mmaNextRowOf 3 2 (by decide)]

private theorem mmaNextRowOf_mem : ∀ (s j : Fin 4) (hj : j.val + 1 < 4),
    ¬(s.val = 0 ∧ j.val = 0) → ¬(s.val = 0 ∧ j.val = 1) →
    mmaNextRowOf s j hj ∈ mmaNextRows := by
  decide

private def mmaNextSpec : UnrollSpec MmaNextRow where
  rows := mmaNextRows
  tmpl r :=
    [(r.pc + 1, ⟨none, .int ⟨.add, .int .s 64, false, [some r.aNext],
       [.reg (mmaA 0 0), .imm ((2048 * r.s.val + 2 * (r.j.val + 1) : Nat) : Int)]⟩⟩),
     (r.pc + 2, ⟨none, .int ⟨.add, .int .s 64, false, [some r.bNext],
       [.reg pBBase, .imm ((descC + 1024 * r.s.val + 2 * (r.j.val + 1) : Nat) : Int)]⟩⟩),
     (r.pc + 3, ⟨none, .int ⟨.setp .ne none, .int .b 32, false, [some r.enNext],
       [.reg pAccFlag, .imm 0]⟩⟩)]

private theorem mmaNextSpec_ok : checkUnrollCode kernel mmaNextSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard3.shardCode_ok
    (pcs := mmaNextRows.flatMap fun r => [r.pc + 1, r.pc + 2, r.pc + 3]) (by kernel_rfl)

private theorem mmaNext_disj :
    checkList mmaNextRows (fun r =>
      r.aNext != pBBase && r.aNext != pAccFlag && r.bNext != pAccFlag &&
      r.pc + 4 == r.nextPc &&
      !(loopPreserved.contains r.aNext) &&
      !(loopPreserved.contains r.bNext) &&
      !(loopPreserved.contains r.enNext) &&
      r.aNext != r.bNext && r.aNext != r.enNext && r.bNext != r.enNext) = true := by
  decide

private theorem mmaNext_run {L : Launch} {g : Nat}
    {r : MmaNextRow} (hr : r ∈ mmaNextRows) {w : Nat} {t : TState}
    (hpc : t.pc = r.pc + 1) (hsub : t.sub = 0) (hacc : t.acc = []) (hflt : t.fault = none)
    (hA0 : t.regs (mmaA 0 0) = some (b64 (aDesc L w)))
    (hB0 : t.regs pBBase = some (b64 (bBase L)))
    (hF : t.regs pAccFlag = some (b32 1)) :
    ∃ t', run kernel Prod L g 3 t = some t' ∧
      t' = { setReg (setReg (setReg t r.aNext
               (b64 (aDesc L w + 2048 * r.s.val + 2 * (r.j.val + 1))))
             r.bNext (b64 (descC + bBase L + 1024 * r.s.val + 2 * (r.j.val + 1))))
           r.enNext (.pred true) with pc := r.nextPc } := by
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hsub hacc hflt hA0 hB0 hF; subst hsub hacc hflt
  exact unroll_runPath_sound (K := kernel) (A := Prod) (L := L) (g := g)
    (spec := mmaNextSpec)
    (P := fun row => pc = row.pc + 1)
    (init := fun _ => ⟨pc, regs, cf, 0, [], none⟩)
    (Q := fun row t' => t' = { setReg (setReg (setReg ⟨pc, regs, cf, 0, [], none⟩ row.aNext
        (b64 (aDesc L w + 2048 * row.s.val + 2 * (row.j.val + 1))))
      row.bNext (b64 (descC + bBase L + 1024 * row.s.val + 2 * (row.j.val + 1))))
      row.enNext (.pred true) with pc := row.nextPc })
    mmaNextSpec_ok
    (fun row hrow hpc' => by
      subst hpc'
      have hd := checkList_sound mmaNext_disj hrow
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hd
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hpc4⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hd
      have himmA : BitVec.ofInt 64 ((2048 * row.s.val + 2 * (row.j.val + 1) : Nat) : Int) =
          BitVec.ofNat 64 (2048 * row.s.val + 2 * (row.j.val + 1)) := BitVec.ofInt_natCast 64 _
      have himmB : BitVec.ofInt 64 ((descC + 1024 * row.s.val + 2 * (row.j.val + 1) : Nat) : Int) =
          BitVec.ofNat 64 (descC + 1024 * row.s.val + 2 * (row.j.val + 1)) :=
        BitVec.ofInt_natCast 64 _
      have hsumA : aDesc L w + (2048 * row.s.val + 2 * (row.j.val + 1)) =
          aDesc L w + 2048 * row.s.val + 2 * (row.j.val + 1) := by omega
      have hsumB : bBase L + (descC + 1024 * row.s.val + 2 * (row.j.val + 1)) =
          descC + bBase L + 1024 * row.s.val + 2 * (row.j.val + 1) := by omega
      refine ⟨_, ?_, rfl⟩
      dsimp only [mmaNextSpec]
      pcc_run [prod_int, hA0, hB0, hF,
        Function.update_of_ne h1.symm, Function.update_of_ne h2.symm, Function.update_of_ne h3.symm,
        truncBits_64, himmA, himmB, add_b64_ofNat, hsumA, hsumB, hpc4])
    hr hpc

/-! ### Commit site & transition UnrollSpecs (4× sites, 3× mma→commit, 3× commit→full) -/

private structure CommitRow where
  s : Fin 4
  mma3Pc : Nat
  pc : Nat
  addr : Nat
  nextFullPc : Nat
  nextFullAddr : Nat
  deriving DecidableEq

private def commitRows : List CommitRow :=
  [⟨0, Cert.Shard3.pc_mma_3, Cert.Shard3.pc_tc_1, Cert.Regs.reg_tc_1_addr,
      Cert.Shard3.pc_mbarWait_18, Cert.Regs.reg_mbarWait_18_addr⟩,
   ⟨1, Cert.Shard3.pc_mma_7, Cert.Shard3.pc_tc_2, Cert.Regs.reg_tc_2_addr,
      Cert.Shard3.pc_mbarWait_19, Cert.Regs.reg_mbarWait_19_addr⟩,
   ⟨2, Cert.Shard3.pc_mma_11, Cert.Shard3.pc_tc_3, Cert.Regs.reg_tc_3_addr,
      Cert.Shard3.pc_mbarWait_20, Cert.Regs.reg_mbarWait_20_addr⟩,
   ⟨3, Cert.Shard3.pc_mma_15, Cert.Shard3.pc_tc_4, Cert.Regs.reg_tc_4_addr,
      0, 0⟩]

private def commitRowOf (s : Fin 4) : CommitRow :=
  commitRows.getD s.val (commitRows.head (by decide))

private theorem commitRowOf_mem (s : Fin 4) : commitRowOf s ∈ commitRows := by
  match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [commitRowOf, commitRows]

private theorem commitRowOf_spec (s : Fin 4) :
    (commitRowOf s).s = s ∧ (commitRowOf s).pc = Ref.refPcs.mmaPc (.commit s) ∧
    (commitRowOf s).addr = commitAddr s ∧
    (commitRowOf s).mma3Pc = Ref.refPcs.mmaPc (.mma s 3) := by
  match s with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => exact ⟨rfl, rfl, rfl, rfl⟩

private def commitSiteSpec : UnrollSpec CommitRow where
  rows := commitRows
  tmpl r := [(r.pc, ⟨none, .tcCommit .two r.addr 0 (some (.reg rCommitMask))⟩)]

private theorem commitSiteSpec_ok : checkUnrollCode kernel commitSiteSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard3.shardCode_ok
    (pcs := commitRows.map (·.pc)) (by kernel_rfl)

private theorem commitSite_code (s : Fin 4) :
    kernel.code[Ref.refPcs.mmaPc (.commit s)]? =
      some ⟨none, .tcCommit .two (commitAddr s) 0 (some (.reg rCommitMask))⟩ := by
  have h := codeTable_getElem? (checkUnrollCode_row commitSiteSpec_ok (commitRowOf_mem s))
    (List.mem_singleton.mpr rfl)
  obtain ⟨-, hpc, haddr, -⟩ := commitRowOf_spec s
  rwa [hpc, haddr] at h

/-- Parametric instruction lookup for all 4 `commit` sites (zero `fin_cases`). -/
theorem code_commit_site (s : Fin 4) :
    kernel.code[Ref.refPcs.mmaPc (.commit s)]? =
      some ⟨none, .tcCommit .two (commitAddr s) 0 (some (.reg rCommitMask))⟩ :=
  commitSite_code s

private def mmaCommitRows : List CommitRow := commitRows.tail

private def mmaCommitSpec : UnrollSpec CommitRow where
  rows := mmaCommitRows
  tmpl r :=
    [(r.mma3Pc + 1, ⟨none, .int ⟨.add, .int .s 32, false, [some r.addr],
       [.reg pLoopSmem, .imm ((40 + 8 * r.s.val : Nat) : Int)]⟩⟩)]

private theorem mmaCommitSpec_ok : checkUnrollCode kernel mmaCommitSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard3.shardCode_ok
    (pcs := mmaCommitRows.map fun r => r.mma3Pc + 1) (by kernel_rfl)

private theorem mmaCommit_disj :
    checkList mmaCommitRows (fun r =>
      r.mma3Pc + 2 == r.pc && !(loopPreserved.contains r.addr)) = true := by
  decide

private theorem mmaCommit_run {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) {s : Fin 4} (hs : 0 < s.val) {t : TState}
    (hpc : t.pc = (commitRowOf s).mma3Pc + 1) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none) (hS : t.regs pLoopSmem = some (b32 L.sharedBase)) :
    ∃ t', run kernel Prod L g 1 t = some t' ∧
      t' = { setReg t (commitRowOf s).addr (b32 (L.sharedBase + 40 + 8 * s.val)) with
             pc := (commitRowOf s).pc } := by
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hsub hacc hflt hS; subst hsub hacc hflt
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hmem : commitRowOf s ∈ mmaCommitRows := by
    match s with
    | ⟨0, _⟩ => simp at hs
    | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [commitRowOf, mmaCommitRows, commitRows]
  have hlt : L.sharedBase + (40 + 8 * s.val) < 2 ^ 32 := by have := s.isLt; omega
  have h := unroll_runPath_sound (K := kernel) (A := Prod) (L := L) (g := g)
    (spec := mmaCommitSpec)
    (P := fun r => pc = r.mma3Pc + 1 ∧ L.sharedBase + (40 + 8 * r.s.val) < 2 ^ 32)
    (init := fun _ => ⟨pc, regs, cf, 0, [], none⟩)
    (Q := fun r t' => t' = { setReg ⟨pc, regs, cf, 0, [], none⟩ r.addr
      (b32 (L.sharedBase + 40 + 8 * r.s.val)) with pc := r.pc })
    mmaCommitSpec_ok
    (fun r hr ⟨hpc', hlt'⟩ => by
      subst hpc'
      have hd := checkList_sound mmaCommit_disj hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      have himm : BitVec.ofInt 64 ((40 + 8 * r.s.val : Nat) : Int) =
          BitVec.ofNat 64 (40 + 8 * r.s.val) := BitVec.ofInt_natCast 64 _
      have hsum : L.sharedBase + (40 + 8 * r.s.val) = L.sharedBase + 40 + 8 * r.s.val := by omega
      refine ⟨_, ?_, rfl⟩
      dsimp only [mmaCommitSpec]
      pcc_run [prod_int, hS, himm, add_b32_trunc hlt', hsum, hd.1])
    hmem ⟨hpc, by rw [(commitRowOf_spec s).1]; exact hlt⟩
  have hrs := (commitRowOf_spec s).1
  rw [hrs] at h
  exact h

private def commitNextRows : List CommitRow := commitRows.take 3

private theorem commitRowOf_mem_next : ∀ (s : Fin 4),
    s.val + 1 < 4 → commitRowOf s ∈ commitNextRows := by decide

private theorem commitRowOf_nextFullAddr : ∀ (s : Fin 4) (hs' : s.val + 1 < 4),
    (commitRowOf s).nextFullAddr = fullAddr ⟨s.val + 1, hs'⟩ := by decide

private def commitNextSpec : UnrollSpec CommitRow where
  rows := commitNextRows
  tmpl r :=
    [(r.pc + 1, ⟨none, .int ⟨.add, .int .s 32, false, [some r.nextFullAddr],
       [.reg pLoopSmem, .imm ((16 + 8 * r.s.val : Nat) : Int)]⟩⟩)]

private theorem commitNextSpec_ok : checkUnrollCode kernel commitNextSpec :=
  checkCodeTable_of_slice_extractAt Cert.Shard3.shardCode_ok
    (pcs := commitNextRows.map fun r => r.pc + 1) (by kernel_rfl)

private theorem commitNext_disj :
    checkList commitNextRows (fun r =>
      r.pc + 2 == r.nextFullPc && !(loopPreserved.contains r.nextFullAddr)) = true := by
  decide

private theorem commitNext_run {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) {s : Fin 4} (hs : s.val + 1 < 4) {t : TState}
    (hpc : t.pc = (commitRowOf s).pc + 1) (hsub : t.sub = 0) (hacc : t.acc = [])
    (hflt : t.fault = none) (hS : t.regs pLoopSmem = some (b32 L.sharedBase)) :
    ∃ t', run kernel Prod L g 1 t = some t' ∧
      t' = { setReg t (fullAddr ⟨s.val + 1, hs⟩)
               (b32 (L.sharedBase + 8 + 8 * (s.val + 1))) with
             pc := Ref.refPcs.mmaPc (.full ⟨s.val + 1, hs⟩) } := by
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hsub hacc hflt hS; subst hsub hacc hflt
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hmem : commitRowOf s ∈ commitNextRows := by
    match s with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [commitRowOf, commitNextRows, commitRows]
    | ⟨3, _⟩ => simp at hs
  have hnf : (commitRowOf s).nextFullPc = Ref.refPcs.mmaPc (.full ⟨s.val + 1, hs⟩) ∧
      (commitRowOf s).nextFullAddr = fullAddr ⟨s.val + 1, hs⟩ := by
    match s with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact ⟨rfl, rfl⟩
    | ⟨3, _⟩ => simp at hs
  have hlt : L.sharedBase + (16 + 8 * s.val) < 2 ^ 32 := by omega
  have h := unroll_runPath_sound (K := kernel) (A := Prod) (L := L) (g := g)
    (spec := commitNextSpec)
    (P := fun r => pc = r.pc + 1 ∧ L.sharedBase + (16 + 8 * r.s.val) < 2 ^ 32)
    (init := fun _ => ⟨pc, regs, cf, 0, [], none⟩)
    (Q := fun r t' => t' = { setReg ⟨pc, regs, cf, 0, [], none⟩ r.nextFullAddr
        (b32 (L.sharedBase + 8 + 8 * (r.s.val + 1))) with pc := r.nextFullPc })
    commitNextSpec_ok
    (fun r hr ⟨hpc', hlt'⟩ => by
      subst hpc'
      have hd := checkList_sound commitNext_disj hr
      simp only [Bool.and_eq_true, beq_iff_eq] at hd
      have himm : BitVec.ofInt 64 ((16 + 8 * r.s.val : Nat) : Int) =
          BitVec.ofNat 64 (16 + 8 * r.s.val) := BitVec.ofInt_natCast 64 _
      have hsum : L.sharedBase + (16 + 8 * r.s.val) = L.sharedBase + 8 + 8 * (r.s.val + 1) := by
        omega
      refine ⟨_, ?_, rfl⟩
      dsimp only [commitNextSpec]
      pcc_run [prod_int, hS, himm, add_b32_trunc hlt', hsum, hd.1])
    hmem ⟨hpc, by rw [(commitRowOf_spec s).1]; exact hlt⟩
  have hrs := (commitRowOf_spec s).1
  rw [hrs, hnf.1, hnf.2] at h
  exact h

/-! ## 3. Event specifications & no-UB (`tmpl_ok`) for all 15 MMA sites -/

/-- The commit specification of input slot `s` (both CTAs of the cluster, mask 3). -/
@[expose] def commitSpec (L : Launch) (g : Nat) (s : Fin 4) : TcCommit.Spec :=
  ⟨.two, ⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩, 3, (g / L.block) / 2 * 2, 2⟩

/-- The commit specification of the accumulator-full barrier of warp parity `w % 2`. -/
@[expose] def accSpec (L : Launch) (g w : Nat) : TcCommit.Spec :=
  ⟨.two, ⟨.shared, g / L.block, L.sharedBase + 8 * (w % 2) + 72⟩, 3, (g / L.block) / 2 * 2, 2⟩

/-- The response invariant at CLC query sites. -/
@[expose] def QueryResp (d : D) : Prop :=
  (d.site = .clcStatus → ∃ r, d.resp = .clc r) ∧
  (d.site = .clcFirst → ∃ r, d.resp = .clc r ∧ r.firstCta.isSome)

private theorem elect_full_member (L : Launch) (g : Nat) :
    electMember (BitVec.ofNat 64 4294967295).toNat (laneOf L g) := by
  have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have hall : ∀ k < 32, ((BitVec.ofNat 64 4294967295).toNat).testBit k = true := by decide
  exact ⟨hlt, hall _ hlt⟩

private theorem elect_fire {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .elect) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ inst leader, e = ⟨Ref.refPcs.mmaPc d.site, .elect (2 ^ 32 - 1) inst leader⟩ ∧
      o = some (PTX.next (setReg t Cert.Regs.reg_elect_3_dst (.pred (laneOf L g == leader)))) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hm : readBits L g t 32 (.reg Cert.Regs.reg_elect_3_val) =
      .ok (BitVec.ofNat 64 4294967295) := readBits_b32 hat.2.2.2.2.2.2 (by decide)
  exact site_elect hc Cert.Shard3.code_elect_3 hm (elect_full_member L g) hf

theorem elect_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .elect) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ inst leader, e = ⟨Ref.refPcs.mmaPc d.site, .elect (2 ^ 32 - 1) inst leader⟩ := by
  obtain ⟨inst, leader, he, -⟩ := elect_fire hs hat hc hf
  exact ⟨inst, leader, he⟩

private theorem clcWait_fire {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .clcWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ d.cp ok true sc⟩ ∧
      o = some (PTX.next (setReg t Cert.Regs.reg_mbarWait_15_dst (.pred ok))) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  simp only [AtD, SiteRegs, LoopInv] at hat
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have hcp : cp < 2 := hi.cp
  have hm := mbarLoc_b32 (L := L) (g := g) hat.2.2.2.2.2.2 (by omega) (by omega)
  have hq := readBits_b32 (L := L) (g := g) hat.2.2.2.2.1.2.2.2.2.2.1 (by omega)
  obtain ⟨ok, sc, he, ho⟩ := site_mbar_wait_at hc Cert.Shard3.code_mbarWait_15 hm hq hf
  have hp : (BitVec.ofNat 64 cp).toNat % 2 = cp := by
    rcases (by omega : cp = 0 ∨ cp = 1) with rfl | rfl <;> decide
  exact ⟨ok, sc, by rw [he, hp], ho⟩

theorem clcWait_event_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .clcWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ d.cp ok true sc⟩ := by
  obtain ⟨ok, sc, he, -⟩ := clcWait_fire hpre hs hi hat hc hf
  exact ⟨ok, sc, he⟩

theorem clcWait_event_v5_raw {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .clcWait) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ p ok sc, p % 2 = d.cp % 2 ∧ e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ p ok true sc⟩ := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have hm := mbarLoc_b32 (L := L) (g := g) hat.2.2.2.2.2.2 (by omega) (by omega)
  have hq : readBits L g t 32 (.reg rClcPar) = .ok (truncBits 32 (BitVec.ofNat 64 cp)) := by
    simp [readBits, readReg, hat.2.2.2.2.1.2.2.2.2.2.1, b32, bind, Except.bind, pure, Except.pure]
  obtain ⟨ok, sc, he, -⟩ := site_mbar_wait_at hc Cert.Shard3.code_mbarWait_15 hm hq hf
  refine ⟨_, ok, sc, ?_, he⟩
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

theorem clcLoad_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .clcLoad) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ a bs, e.kind = .rd a bs ∧ a.loc = ⟨.shared, g / L.block, L.sharedBase + 144⟩ ∧
      a.size = 16 := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_load_2)
  have heff : effAddr L g t .shared Cert.Regs.reg_load_2_addr 0 =
      .ok ⟨.shared, g / L.block, L.sharedBase + 144⟩ :=
    effAddr_b32 hat.2.2.2.2.2.2 (by omega)
  have hsub := hat.2.1
  have hal16 : (L.sharedBase + 144) % 16 = 0 := by omega
  have htmpl : eventTmpl Prod L g t Cert.Shard3.instr_load_2.op =
      .read { loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩, size := 16,
              acquire := true, scope := .cta } (afterLoad t [Cert.Regs.reg_load_2_dst]) := by
    have hload : loadTmpl Prod L g t .shared false 128 [Cert.Regs.reg_load_2_dst]
        Cert.Regs.reg_load_2_addr 0 =
        .read { loc := ⟨.shared, g / L.block, L.sharedBase + 144⟩, size := 16 }
          (afterLoad t [Cert.Regs.reg_load_2_dst]) := by
      simp only [loadTmpl, heff, hsub, elemAcc, Loc.at, Nat.add_zero, hal16, ↓reduceIte, bind,
        Except.bind, pure, Except.pure, List.length_singleton,
        Nat.reduceDiv, Nat.reduceMul, Bool.false_eq_true, ne_eq, not_true_eq_false]
      rfl
    change acquireLoadTmpl Prod L g t .cta .shared 128 Cert.Regs.reg_load_2_dst
      Cert.Regs.reg_load_2_addr 0 = _
    simp only [acquireLoadTmpl, hload]
  rw [htmpl] at hf
  obtain ⟨bs, -, rfl, -⟩ := hf
  exact ⟨_, bs, rfl, rfl, rfl⟩

theorem clcStatus_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} {rr : ClcResponse} (hs : d.site = .clcStatus)
    (hr : d.resp = .clc rr) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .clcQuery .isCanceled rr⟩ := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs hr; subst hs hr
  have hrr : t.regs Cert.Regs.reg_clc_5_val = some (.clc rr) := hat.2.2.2.2.2.2
  exact (site_clc_query hc Cert.Shard3.code_clc_5
    (by simp [readValue, readReg, hrr, pure, Except.pure]) rfl hf).1

theorem clcFirst_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} {rr : ClcResponse} {c : BitVec 32 × BitVec 32 × BitVec 32}
    (hs : d.site = .clcFirst) (hr : d.resp = .clc rr) (hc' : rr.firstCta = some c)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .clcQuery (.first .x) rr⟩ := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs hr; subst hs hr
  have hrr : t.regs Cert.Regs.reg_clc_6_val = some (.clc rr) := hat.2.2.2.2.2.2.1
  exact (site_clc_query (v := .bits 32 (BitVec.setWidth 64 c.1)) hc Cert.Shard3.code_clc_6
    (by simp [readValue, readReg, hrr, pure, Except.pure])
    (by simp [clcQueryValue, hc', pure, Except.pure]) hf).1

theorem clcFence_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .clcFence)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  exact site_fence_proxy hc Cert.Shard3.code_fence_4 hf

theorem ack_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .arrive ⟨.shared, 2 * (g / L.block / 2), L.sharedBase + 128⟩ 0 1 true sc⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment; have hcta := cta_lt hpre hg
  have hreg : t.regs Cert.Regs.reg_mbarArrive_11_addr = some (ackPtr L g) := hat.2.2.2.2.2.2.2.1
  have hm := mbarClusterLoc_ptr hreg hg (by rw [hpre.grid] at hcta ⊢; omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  obtain ⟨sc, he, ho⟩ := site_mbar_arrive_at hc Cert.Shard3.code_mbarArrive_11
    (by simpa using hm)
    (readBits_imm (L := L) (g := g) (t := t) (n := 0) (by decide))
    (readBits_imm (L := L) (g := g) (t := t) (n := 1) (by decide)) hf
  exact ⟨sc, he, ho⟩

private theorem accWait_fire {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .accWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 8 * (d.w % 2) + 88⟩ d.ap ok true sc⟩ ∧
      o = some (PTX.next (setReg t Cert.Regs.reg_mbarWait_16_dst (.pred ok))) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  simp only [AtD, SiteRegs, LoopInv] at hat
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have hap : ap < 2 := hi.ap; have hw2 : w % 2 < 2 := Nat.mod_lt _ (by decide)
  have hm := mbarLoc_b32 (L := L) (g := g) hat.2.2.2.2.1.2.1 (by omega) (by omega)
  have hq := readBits_b32 (L := L) (g := g) hat.2.2.2.2.1.2.2.2.2.1 (by omega)
  obtain ⟨ok, sc, he, ho⟩ := site_mbar_wait_at hc Cert.Shard3.code_mbarWait_16 hm hq hf
  have hp : (BitVec.ofNat 64 ap).toNat % 2 = ap := by
    rcases (by omega : ap = 0 ∨ ap = 1) with rfl | rfl <;> decide
  exact ⟨ok, sc, by rw [he, hp], ho⟩

theorem accWait_event_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .accWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 8 * (d.w % 2) + 88⟩ d.ap ok true sc⟩ := by
  obtain ⟨ok, sc, he, -⟩ := accWait_fire hpre hs hi hat hc hf
  exact ⟨ok, sc, he⟩

private theorem full_fire {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (s : Fin 4)
    (hs : d.site = .full s) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ d.fp ok true sc⟩ ∧
      o = some (PTX.next (setReg t (fullRowOf s).pred (.pred ok))) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  simp only [AtD, SiteRegs, LoopInv] at hat
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have hfp : fp < 2 := hi.fp; have hs4 := s.isLt
  have hm := mbarLoc_b32 (L := L) (g := g) hat.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  have hq := readBits_b32 (L := L) (g := g) hat.2.2.2.2.1.2.2.2.2.2.2.1 (by omega)
  obtain ⟨ok, sc, he, ho⟩ := site_mbar_wait_at hc (fullSite_code s) hm hq hf
  have hp : (BitVec.ofNat 64 fp).toNat % 2 = fp := by
    rcases (by omega : fp = 0 ∨ fp = 1) with rfl | rfl <;> decide
  exact ⟨ok, sc, by rw [he, hp], ho⟩

theorem full_event_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (s : Fin 4)
    (hs : d.site = .full s) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ d.fp ok true sc⟩ := by
  obtain ⟨ok, sc, he, -⟩ := full_fire hpre s hs hi hat hc hf
  exact ⟨ok, sc, he⟩

theorem full_wait_event_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (s : Fin 4)
    (hs : d.site = .full s) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ (d.fp % 2) ok true sc⟩ := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  simp only [AtD, SiteRegs, LoopInv] at hat
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have hs4 := s.isLt
  have hm := mbarLoc_b32 (L := L) (g := g) hat.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
  have hq : readBits L g t 32 (.reg rFullPar) = .ok (truncBits 32 (BitVec.ofNat 64 fp)) := by
    simp [readBits, readReg, hat.2.2.2.2.1.2.2.2.2.2.2.1, b32, bind, Except.bind, pure,
      Except.pure]
  obtain ⟨ok, sc, he, -⟩ := site_mbar_wait_at hc (fullSite_code s) hm hq hf
  have hp : (truncBits 32 (BitVec.ofNat 64 fp)).toNat % 2 = fp % 2 := by
    simp only [truncBits, BitVec.toNat_ofNat]; omega
  exact ⟨ok, sc, by rw [he, hp]⟩

private theorem aDesc_units (L : Launch) (hsb : L.sharedBase % 1024 = 0) (w s j : Nat) :
    aDesc L w + 2048 * s + 2 * j =
      descC + (L.sharedBase + InputRing.stageOff s (w % 2)) / 16 + 2 * j := by
  unfold aDesc InputRing.stageOff
  have := Nat.mod_lt w (show 0 < 2 by decide)
  split_ifs <;> omega

private theorem bDesc_units (L : Launch) (hsb : L.sharedBase % 1024 = 0) (s j : Nat) :
    descC + bBase L + 1024 * s + 2 * j =
      descC + (L.sharedBase + InputRing.stageOff s 2) / 16 + 2 * j := by
  unfold bBase InputRing.stageOff
  simp only [↓reduceIte]
  omega

private theorem make_operands_mma {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) (hg : g < L.threads) (da db : TcShared.Descriptor) :
    TcMma.makeOperands L (g / L.block) InputRing.mmaDescriptor da db =
      some ⟨InputRing.mmaDescriptor, da, db,
        g / L.block / 2 * 2, g / L.block / 2 * 2 + 1, none, {}⟩ := by
  have hc : g / L.block < L.grid := cta_lt hpre hg
  simp [TcMma.makeOperands, Launch.ctaGroup, Launch.ctaGroupRanks, InputRing.mmaDescriptor,
    CtaGroup.size, rankOfCta_eq hpre, List.range_succ, peerCta_eq hpre hc]

private theorem mma_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (s j : Fin 4) (hs : d.site = .mma s j) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .tc (.mma (256 * (d.w % 2))
      (InputRing.mmaSpec L (g / L.block) d.w s.val j.val) (accumulates d.q s.val j.val)
      (List.replicate 8 0))⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  obtain ⟨-, -, -, -, hli, _, _, _, hI, hZ, hA, hB, hP, _, _⟩ := hat
  have hd := hli.2.2.2.1
  have hw2 : w % 2 < 2 := Nat.mod_lt _ (by decide)
  have hA' : t.regs (mmaA s j) = some (b64 (descC +
      (L.sharedBase + InputRing.stageOff s.val (w % 2)) / 16 + 2 * j.val)) := by
    rw [hA, aDesc_units L hal]
  have hB' : t.regs (mmaB s j) = some (b64 (descC +
      (L.sharedBase + InputRing.stageOff s.val 2) / 16 + 2 * j.val)) := by
    rw [hB, bDesc_units L hal]
  have hsa : (L.sharedBase + InputRing.stageOff s.val (w % 2)) / 16 + 2 * j.val < 32768 := by
    unfold InputRing.stageOff; have := s.isLt; have := j.isLt; split_ifs <;> omega
  have hsb : (L.sharedBase + InputRing.stageOff s.val 2) / 16 + 2 * j.val < 32768 := by
    unfold InputRing.stageOff; have := s.isLt; have := j.isLt; split_ifs <;> omega
  have hda : 16 * ((L.sharedBase + InputRing.stageOff s.val (w % 2)) / 16) =
      L.sharedBase + InputRing.stageOff s.val (w % 2) := by
    unfold InputRing.stageOff; split_ifs <;> omega
  have hdb : 16 * ((L.sharedBase + InputRing.stageOff s.val 2) / 16) =
      L.sharedBase + InputRing.stageOff s.val 2 := by
    unfold InputRing.stageOff; split_ifs <;> omega
  have hz : readBits L g t 32 (.reg rMask0) = .ok (BitVec.ofNat 64 0) :=
    readBits_b32 hZ (by decide)
  have hmask : (List.replicate 8 (.reg rMask0)).mapM (readBits L g t 32) =
      .ok (List.replicate 8 (BitVec.ofNat 64 0)) := by
    simp [List.replicate, List.mapM_cons, hz]; rfl
  obtain ⟨he, ho⟩ := site_tc_mma hc (mmaSite_code s j) hg hd (by omega)
    hA' (by unfold descC; omega) hB' (by unfold descC; omega) hI (by decide)
    hmask rfl hP (production_descriptor hsa rfl) (production_descriptor hsb rfl) rfl
    (make_operands_mma hpre hg _ _) hf
  refine ⟨?_, ho⟩
  simpa [InputRing.mmaSpec, hda, hdb] using he

theorem commit_event_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (s : Fin 4) (hs : d.site = .commit s) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .tc (.commit (commitSpec L g s))⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment; have hcta := cta_lt hpre hg; have hs4 := s.isLt
  obtain ⟨-, -, -, -, _, _, _, _, _, _, _, hmask, haddr⟩ := hat
  have hm := mbarClusterLoc_b32 (L := L) (g := g) haddr (by omega) (by omega)
  have hk : readBits L g t 16 (.reg rCommitMask) = .ok (truncBits 16 (BitVec.ofNat 64 3)) := by
    simp [readBits, readReg, hmask, bind, Except.bind, pure, Except.pure]
  have hres : TcCommit.resolve L .two (g / L.block)
      ⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩
      (BitVec.ofNat 16 (truncBits 16 (BitVec.ofNat 64 3)).toNat) = some (commitSpec L g s) := by
    simp [TcCommit.resolve, commitSpec, clusterOfCta_eq hpre, clusterStart_eq hpre,
      clusterSizeOf_eq hpre, Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, hcta,
      truncBits]
  exact site_tc_commit_mask hc (commitSite_code s) hg hm hk hres hf

theorem accCommit_event_v5 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .accCommit) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .tc (.commit (accSpec L g d.w))⟩ ∧
      o = some (PTX.next t) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hal := hpre.sharedAlignment; have hcta := cta_lt hpre hg
  have hw2 : w % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨-, -, -, -, hli, _, hmask⟩ := hat
  have hm := mbarClusterLoc_b32 (L := L) (g := g) hli.2.2.1 (by omega) (by omega)
  have hk : readBits L g t 16 (.reg rAccCommitMask) = .ok (truncBits 16 (BitVec.ofNat 64 3)) := by
    simp [readBits, readReg, hmask, bind, Except.bind, pure, Except.pure]
  have hres : TcCommit.resolve L .two (g / L.block)
      ⟨.shared, g / L.block, L.sharedBase + 8 * (w % 2) + 72⟩
      (BitVec.ofNat 16 (truncBits 16 (BitVec.ofNat 64 3)).toNat) = some (accSpec L g w) := by
    simp [TcCommit.resolve, accSpec, clusterOfCta_eq hpre, clusterStart_eq hpre,
      clusterSizeOf_eq hpre, Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, hcta,
      truncBits]
  exact site_tc_commit_mask hc Cert.Shard3.code_tc_5 hg hm hk hres hf

theorem exitArrive_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .exitArrive)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .cluster (.arrive true true)⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  exact site_cluster hc Cert.Shard4.code_bar_20 hf

theorem exitWait_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .exitWait)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .cluster (.wait true)⟩ ∧ o = some (PTX.next t) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  exact site_cluster hc Cert.Shard4.code_bar_21 hf

theorem exit_event {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState}
    {e : Event} {ins : Instr} (hs : d.site = .exit)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .exit⟩ ∧ o = none := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  exact site_ret hc Cert.Shard4.code_exit_0 hf

/-- No MMA site has an undefined-behaviour template under `Pre` and `QueryResp`. -/
theorem tmpl_ok {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins) (hq : QueryResp d) (f : Fault) :
    eventTmpl Prod L g t ins.op ≠ .ub f := by
  intro hub
  have hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op)
      ⟨Ref.refPcs.mmaPc d.site, .ub f⟩ none := by rw [hub]; exact ⟨rfl, rfl⟩
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  cases site with
  | elect => obtain ⟨_, _, he⟩ := elect_event rfl hat hc hf; cases he
  | clcWait => obtain ⟨_, _, he⟩ := clcWait_event_v5 hpre rfl hi hat hc hf; cases he
  | clcLoad => obtain ⟨_, _, he, -⟩ := clcLoad_event hpre rfl hat hc hf; cases he
  | clcStatus =>
    obtain ⟨rr, hr⟩ := hq.1 rfl
    exact absurd (clcStatus_event rfl hr hat hc hf) (by simp)
  | clcFirst =>
    obtain ⟨rr, hr, hsome⟩ := hq.2 rfl
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hsome
    exact absurd (clcFirst_event rfl hr hc' hat hc hf) (by simp)
  | clcFence => exact absurd (clcFence_event rfl hc hf).1 (by simp)
  | ack => obtain ⟨_, he, -⟩ := ack_event hpre hg rfl hat hc hf; cases he
  | accWait => obtain ⟨_, _, he⟩ := accWait_event_v5 hpre rfl hi hat hc hf; cases he
  | full s => obtain ⟨_, _, he⟩ := full_event_v5 hpre s rfl hi hat hc hf; cases he
  | mma s j => exact absurd (mma_event hpre hg s j rfl hat hc hf).1 (by simp)
  | commit s => exact absurd (commit_event_v5 hpre hg s rfl hat hc hf).1 (by simp)
  | accCommit => exact absurd (accCommit_event_v5 hpre hg rfl hat hc hf).1 (by simp)
  | exitArrive => exact absurd (exitArrive_event rfl hc hf).1 (by simp)
  | exitWait => exact absurd (exitWait_event rfl hc hf).1 (by simp)
  | exit => exact absurd (exit_event rfl hc hf).1 (by simp)

/-! ## 4. Per-site step lemmas & unified `step_mma` -/

private theorem next_lead_inv {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hl : Lead L g d) (hn : next L g d e = some (some d')) : Lead L g d' := by
  rcases hl with hs | hs | hs | h0
  · obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
    simp only [next, Option.some.injEq] at hn; subst hn; exact .inr (.inl rfl)
  · obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
    simp only [next, Option.some.injEq] at hn; subst hn; exact .inr (.inr (.inl rfl))
  · obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
    simp [next] at hn
  · exact .inr (.inr (.inr h0))

private theorem next_qReset_inv {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hq : (d.site = .ack ∨ d.site = .accWait) → d.q = 0)
    (hn : next L g d e = some (some d')) :
    (d'.site = .ack ∨ d'.site = .accWait) → d'.q = 0 := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  cases site <;> simp only [next, endOfTrip] at hn
  all_goals (repeat' (split at hn))
  all_goals (try simp only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try (obtain ⟨_, -, rfl⟩ := hn))
  all_goals simp_all

private theorem desc_shift_and_t {base off : Nat}
    (hb : base % 1024 = 0) (ho : off % 1024 = 0) (hlt : base + off < 2 ^ 18) :
    truncBits 32 (truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofNat 64 4)).toNat then 0
      else BitVec.ofNat 64 (base + off) >>> (truncBits 32 (BitVec.ofNat 64 4)).toNat) &&&
      BitVec.ofNat 64 16320) = BitVec.ofNat 64 ((base + off) / 16) := by
  rw [show (truncBits 32 (BitVec.ofNat 64 4)).toNat = 4 by decide,
    ite_eq_right (fun h => absurd h (by decide : ¬ 32 ≤ 4))]
  have hsh : truncBits 32 (BitVec.ofNat 64 (base + off) >>> 4) =
      BitVec.ofNat 64 (base + off) >>> 4 := by
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega : base + off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (base + off) / 2 ^ 4 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (base + off) / 2 ^ 4 < 2 ^ 64)]
  rw [hsh]
  exact desc_shift_and hb ho hlt

private theorem elect_init_run_8 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {resp : Value} {x : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    (hpre : Pre P L mem0) (hW : regs pW = some (b32 8)) :
    ∃ m2, Relation.ReflTransGen (Tau kernel Prod L g)
      ⟨463, toRegsOver [(pElectBra, .pred false), (pElectFlag, b32 1),
        (Cert.Regs.reg_elect_3_dst, .pred true)] regs, cf, 0, [], none⟩
      ⟨491, toRegsOver m2 regs, cf, 0, [], none⟩ ∧
      LoopInv L ⟨.clcWait, 8, 0, 0, 1, 0, resp, x⟩ ⟨491, toRegsOver m2 regs, cf, 0, [], none⟩ := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have h1024 : L.sharedBase + 1024 < 2 ^ 32 := by omega
  have h132 : L.sharedBase + 132096 < 2 ^ 32 := by omega
  have ha_sh := desc_shift_and_t hal (by decide : 1024 % 1024 = 0) (by omega)
  have hb_sh := desc_shift_and_t hal (by decide : 132096 % 1024 = 0) (by omega)
  have ha_or := desc_or_add (u := (L.sharedBase + 1024) / 16) (by omega)
  have hb_or := desc_or_add (u := (L.sharedBase + 132096) / 16) (by omega)
  have hshl8_3 : (if 32 ≤ (truncBits 32 (BitVec.ofNat 64 3)).toNat then 0
      else truncBits 32 (truncBits 32 (BitVec.ofNat 64 8) <<<
        (truncBits 32 (BitVec.ofNat 64 3)).toNat)) = BitVec.ofNat 64 64 := by decide
  have hand8_3 : truncBits 32 (truncBits 32 (BitVec.ofNat 64 64) &&&
      truncBits 32 (BitVec.ofNat 64 8)) = BitVec.ofNat 64 0 := by decide
  have hshl8_8 : (if 32 ≤ (truncBits 32 (BitVec.ofNat 64 8)).toNat then 0
      else truncBits 32 (truncBits 32 (BitVec.ofNat 64 8) <<<
        (truncBits 32 (BitVec.ofNat 64 8)).toNat)) = BitVec.ofNat 64 2048 := by decide
  have hand8_8 : truncBits 32 (BitVec.ofNat 64 2048) &&& truncBits 32 (BitVec.ofNat 64 256) =
      BitVec.ofNat 64 0 := by decide
  have hshl8_10 : (if 32 ≤ (truncBits 32 (BitVec.ofNat 64 10)).toNat then 0
      else truncBits 32 (truncBits 32 (BitVec.ofNat 64 8) <<<
        (truncBits 32 (BitVec.ofNat 64 10)).toNat)) = BitVec.ofNat 64 8192 := by decide
  have hand8_10 : truncBits 32 (truncBits 32 (BitVec.ofNat 64 8192) &&&
      truncBits 32 (BitVec.ofNat 64 1024)) = BitVec.ofNat 64 0 := by decide
  refine ⟨_, runPath_rtg Cert.Paths3.path_entry_143_ok (by
    dsimp only [Cert.Paths3.path_entry_143]
    pcc_run [prod_move, prod_int, prod_cvt_u64_u32, hW]), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [rW_eq, rBBase_eq, PTX.V5.Tactics.reduceToRegsOver, hW,
    aDesc, bBase, b32, b64, truncBits_64, Nat.add_zero, BitVec.ofInt_ofNat,
    trunc32_lt (by omega : L.sharedBase < 2 ^ 32),
    hshl8_3, hand8_3, hshl8_8, hand8_8, hshl8_10, hand8_10,
    add_b32_trunc_r (by omega : L.sharedBase + 72 < 2 ^ 32),
    add_b32_trunc_r (by omega : L.sharedBase + 88 < 2 ^ 32),
    add_b32_trunc_r h1024, add_b32_trunc_r h132,
    (show truncBits 32 (BitVec.ofNat 64 0) = BitVec.ofNat 64 0 by decide),
    (show truncBits 32 (BitVec.ofNat 64 1) = BitVec.ofNat 64 1 by decide),
    (show truncBits 32 (BitVec.ofNat 64 16320) = BitVec.ofNat 64 16320 by decide),
    ha_sh, hb_sh, ha_or, hb_or, add_b64_ofNat]
  all_goals try
    (apply congrArg some; apply congrArg (Value.bits 64)
     exact congrArg (BitVec.ofNat 64) (by dsimp only [descC]; omega))

private theorem elect_init_run_9 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {resp : Value} {x : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    (hpre : Pre P L mem0) (hW : regs pW = some (b32 9)) :
    ∃ m2, Relation.ReflTransGen (Tau kernel Prod L g)
      ⟨463, toRegsOver [(pElectBra, .pred false), (pElectFlag, b32 1),
        (Cert.Regs.reg_elect_3_dst, .pred true)] regs, cf, 0, [], none⟩
      ⟨491, toRegsOver m2 regs, cf, 0, [], none⟩ ∧
      LoopInv L ⟨.clcWait, 9, 0, 0, 1, 0, resp, x⟩ ⟨491, toRegsOver m2 regs, cf, 0, [], none⟩ := by
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase; have hal := hpre.sharedAlignment
  have h1024 : L.sharedBase + 1024 < 2 ^ 32 := by omega
  have h132 : L.sharedBase + 132096 < 2 ^ 32 := by omega
  have ha_sh := desc_shift_and_t hal (by decide : 1024 % 1024 = 0) (by omega)
  have hb_sh := desc_shift_and_t hal (by decide : 132096 % 1024 = 0) (by omega)
  have ha_or := desc_or_add (u := (L.sharedBase + 1024) / 16) (by omega)
  have hb_or := desc_or_add (u := (L.sharedBase + 132096) / 16) (by omega)
  have hshl9_3 : (if 32 ≤ (truncBits 32 (BitVec.ofNat 64 3)).toNat then 0
      else truncBits 32 (truncBits 32 (BitVec.ofNat 64 9) <<<
        (truncBits 32 (BitVec.ofNat 64 3)).toNat)) = BitVec.ofNat 64 72 := by decide
  have hand9_3 : truncBits 32 (truncBits 32 (BitVec.ofNat 64 72) &&&
      truncBits 32 (BitVec.ofNat 64 8)) = BitVec.ofNat 64 8 := by decide
  have hshl9_8 : (if 32 ≤ (truncBits 32 (BitVec.ofNat 64 8)).toNat then 0
      else truncBits 32 (truncBits 32 (BitVec.ofNat 64 9) <<<
        (truncBits 32 (BitVec.ofNat 64 8)).toNat)) = BitVec.ofNat 64 2304 := by decide
  have hand9_8 : truncBits 32 (BitVec.ofNat 64 2304) &&& truncBits 32 (BitVec.ofNat 64 256) =
      BitVec.ofNat 64 256 := by decide
  have hshl9_10 : (if 32 ≤ (truncBits 32 (BitVec.ofNat 64 10)).toNat then 0
      else truncBits 32 (truncBits 32 (BitVec.ofNat 64 9) <<<
        (truncBits 32 (BitVec.ofNat 64 10)).toNat)) = BitVec.ofNat 64 9216 := by decide
  have hand9_10 : truncBits 32 (truncBits 32 (BitVec.ofNat 64 9216) &&&
      truncBits 32 (BitVec.ofNat 64 1024)) = BitVec.ofNat 64 1024 := by decide
  refine ⟨_, runPath_rtg Cert.Paths3.path_entry_143_ok (by
    dsimp only [Cert.Paths3.path_entry_143]
    pcc_run [prod_move, prod_int, prod_cvt_u64_u32, hW]), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [rW_eq, rBBase_eq, PTX.V5.Tactics.reduceToRegsOver, hW,
    aDesc, bBase, b32, b64, truncBits_64, Nat.add_zero, BitVec.ofInt_ofNat,
    trunc32_lt (by omega : L.sharedBase < 2 ^ 32),
    trunc32_lt (by omega : L.sharedBase + 8 < 2 ^ 32),
    hshl9_3, hand9_3, hshl9_8, hand9_8, hshl9_10, hand9_10,
    add_b32_trunc_r (by omega : L.sharedBase + 8 + 72 < 2 ^ 32),
    add_b32_trunc_r (by omega : L.sharedBase + 8 + 88 < 2 ^ 32),
    add_b32_trunc_r h1024, add_b32_trunc_r h132,
    (show truncBits 32 (BitVec.ofNat 64 0) = BitVec.ofNat 64 0 by decide),
    (show truncBits 32 (BitVec.ofNat 64 1) = BitVec.ofNat 64 1 by decide),
    (show truncBits 32 (BitVec.ofNat 64 16320) = BitVec.ofNat 64 16320 by decide),
    ha_sh, hb_sh, ha_or, hb_or, add_b64_ofNat]
  all_goals try
    (apply congrArg some; apply congrArg (Value.bits 64)
     exact congrArg (BitVec.ofNat 64) (by dsimp only [descC]; omega))

private theorem elect_init_run_w {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    {w : Nat} (hw : w = 8 ∨ w = 9) {resp : Value} {x : Nat}
    {regs : Nat → Option Value} {cf : Option Bool}
    (hpre : Pre P L mem0) (hW : regs pW = some (b32 w)) :
    ∃ m2, Relation.ReflTransGen (Tau kernel Prod L g)
      ⟨463, toRegsOver [(pElectBra, .pred false), (pElectFlag, b32 1),
        (Cert.Regs.reg_elect_3_dst, .pred true)] regs, cf, 0, [], none⟩
      ⟨491, toRegsOver m2 regs, cf, 0, [], none⟩ ∧
      LoopInv L ⟨.clcWait, w, 0, 0, 1, 0, resp, x⟩ ⟨491, toRegsOver m2 regs, cf, 0, [], none⟩ := by
  rcases hw with rfl | rfl
  · exact elect_init_run_8 hpre hW
  · exact elect_init_run_9 hpre hW

/-- Step from `.elect`: elected lane computes MMA descriptors and reaches `.clcWait`;
unelected lanes jump to `.exitArrive`. -/
private theorem step_elect {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .elect) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain ⟨inst, leader, rfl, ho⟩ := elect_fire rfl hat hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hW, hFlag, _⟩ := hat
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hW hFlag; subst hpc hsub hacc hflt
  rw [rW_eq] at hW; rw [rElectFlag_eq] at hFlag
  have hFlag' := hFlag
  simp only [pElectFlag, opDst0, Cert.Paths3.path_elect_3_branch, Cert.Paths3.path_entry_142,
    List.getD_cons_zero, List.head?_cons, Option.join_some, Option.getD] at hFlag'
  have hw : w = 8 ∨ w = 9 := hi.w
  rw [setReg_toRegsOver]
  cases hb : (laneOf L g == leader)
  · have hne : ¬ laneOf L g = leader := by simpa using hb
    have hrun1 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨460, toRegsOver [(Cert.Regs.reg_elect_3_dst, .pred false)] regs, cf, 0, [], none⟩
        ⟨1087, toRegsOver [(pElectBra, .pred true), (Cert.Regs.reg_elect_3_dst, .pred false)] regs,
          cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_elect_3_branch_ok (by
        dsimp only [Cert.Paths3.path_elect_3_branch, Cert.Paths3.path_entry_142]
        pcc_run [prod_move, prod_int, prod_bra, hFlag'])
    have hrun2 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨1087, toRegsOver [(pElectBra, .pred true), (Cert.Regs.reg_elect_3_dst, .pred false)] regs,
          cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc .exitArrive,
          toRegsOver [(pElectBra, .pred true), (pExitPred, .pred true),
            (Cert.Regs.reg_elect_3_dst, .pred false)] regs, cf, 0, [], none⟩ := by
      rcases hw with rfl | rfl
      all_goals exact runPath_rtg Cert.Paths4.path_entry_247_ok (by
        dsimp only [Cert.Paths4.path_entry_247]
        pcc_run [prod_int, hW])
    refine ⟨⟨.exitArrive, w, q, fp, ap, cp, resp, x⟩, _, by simp [next, hne],
      hrun1.trans hrun2,
      ⟨rfl, rfl, rfl, rfl, by simp only [SiteRegs, rExitPred_eq, PTX.V5.Tactics.reduceToRegsOver]⟩,
      inv_site hi⟩
  · have heq : laneOf L g = leader := by simpa using hb
    have hbase := hpre.sharedRange; unfold sharedBytes at hbase
    have h104 : L.sharedBase + 104 < 2 ^ 32 := by omega
    have hrun1 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨460, toRegsOver [(Cert.Regs.reg_elect_3_dst, .pred true)] regs, cf, 0, [], none⟩
        ⟨463, toRegsOver [(pElectBra, .pred false), (pElectFlag, b32 1),
          (Cert.Regs.reg_elect_3_dst, .pred true)] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_elect_3_branch_ok (by
        dsimp only [Cert.Paths3.path_elect_3_branch, Cert.Paths3.path_entry_142]
        pcc_run [prod_move, prod_int, prod_bra])
    obtain ⟨m2, hr2, hli2⟩ :=
      elect_init_run_w (g := g) (resp := resp) (x := x) (cf := cf) hw hpre hW
    have hrun3 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨491, toRegsOver m2 regs, cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc .clcWait,
          toRegsOver [(rClcBar, b32 (L.sharedBase + 104)),
            (Cert.Regs.reg_mbarWait_15_src1, b32 10000000),
            (pClcSmem, b32 L.sharedBase)] (toRegsOver m2 regs),
          cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_entry_144_ok (by
        dsimp only [Cert.Paths3.path_entry_144]
        conv_lhs => rw [← toRegsOver_nil_eq (toRegsOver m2 regs)]
        pcc_run [prod_move, prod_int, Nat.add_zero, BitVec.ofInt_ofNat,
          trunc32_lt (by omega : L.sharedBase < 2 ^ 32),
          trunc32_lt (by decide : 10000000 < 2 ^ 32),
          add_b32_trunc_r h104])
    refine ⟨⟨.clcWait, w, 0, 0, 1, 0, resp, x⟩, _, by simp [next, heq],
      hrun1.trans (hr2.trans hrun3),
      ⟨rfl, rfl, rfl, rfl, loopInv_over hli2,
        by simp only [rClcSmem_eq, PTX.V5.Tactics.reduceToRegsOver],
        by simp only [PTX.V5.Tactics.reduceToRegsOver]⟩,
      ⟨hi.w, show (0 : Nat) < 128 by decide, show (0 : Nat) % 4 = 0 by decide,
        show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide,
        show (0 : Nat) < 2 by decide, hi.x⟩⟩

private theorem step_clcWait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .clcWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain ⟨ok, sc, rfl, ho⟩ := clcWait_fire hpre rfl hi hat hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hBar⟩ := hat
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hS hBar; subst hpc hsub hacc hflt
  rw [rClcSmem_eq] at hS
  have hS' := hS
  simp only [pClcSmem, opDst0, Cert.Paths3.path_entry_144, List.getD_cons_zero, List.head?_cons,
    Option.join_some, Option.getD] at hS'
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  rw [setReg_toRegsOver]
  cases ok with
  | false =>
    have hr1 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨495, toRegsOver [(Cert.Regs.reg_mbarWait_15_dst, .pred false)] regs, cf, 0, [], none⟩
        ⟨496, toRegsOver [(Cert.Regs.reg_mbarWait_15_dst, .pred false)] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_mbarWait_15_branch_ok (by
        dsimp only [Cert.Paths3.path_mbarWait_15_branch, Cert.Paths3.path_entry_145]
        pcc_run [prod_bra])
    have hr2 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨496, toRegsOver [(Cert.Regs.reg_mbarWait_15_dst, .pred false)] regs, cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc .clcWait,
          toRegsOver [(Cert.Regs.reg_mbarWait_15_dst, .pred false)] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_entry_146_ok (by
        dsimp only [Cert.Paths3.path_entry_146]
        pcc_run [prod_bra])
    refine ⟨⟨.clcWait, w, q, fp, ap, cp, resp, x⟩, _, by simp [next],
      hr1.trans hr2,
      ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by rw [rClcSmem_eq]; exact regs_over_old hS,
        regs_over_old hBar⟩, hi⟩
  | true =>
    have hr1 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨495, toRegsOver [(Cert.Regs.reg_mbarWait_15_dst, .pred true)] regs, cf, 0, [], none⟩
        ⟨497, toRegsOver [(Cert.Regs.reg_mbarWait_15_dst, .pred true)] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_mbarWait_15_branch_ok (by
        dsimp only [Cert.Paths3.path_mbarWait_15_branch, Cert.Paths3.path_entry_145]
        pcc_run [prod_bra])
    have hr2 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨497, toRegsOver [(Cert.Regs.reg_mbarWait_15_dst, .pred true)] regs, cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc .clcLoad,
          toRegsOver [(rClcLoad, b32 (L.sharedBase + 144)),
            (Cert.Regs.reg_mbarWait_15_dst, .pred true)] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_entry_147_ok (by
        dsimp only [Cert.Paths3.path_entry_147]
        pcc_run [prod_int, hS', BitVec.ofInt_ofNat,
          add_b32_trunc (by omega : L.sharedBase + 144 < 2 ^ 32)])
    refine ⟨⟨.clcLoad, w, q, fp, ap, cp, resp, x⟩, _, by simp [next],
      hr1.trans hr2,
      ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by rw [rClcSmem_eq]; exact regs_over_old hS,
        by simp only [PTX.V5.Tactics.reduceToRegsOver]⟩, inv_site hi⟩

private theorem step_clcLoad {L : Launch} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr}
    (hs : d.site = .clcLoad) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    (next L g d e = some none ∨
      ∃ d' t', next L g d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d') ∨
    (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_load_2)
  obtain ⟨a, bs, rfl, rfl⟩ := fires_load rfl rfl hf
  obtain ⟨hpc, hsub, hacc, hflt, hli, hS, _⟩ := hat
  have hc499 := codeTable_getElem? Cert.Paths3.path_load_2_to_clc_5_ok
    (List.mem_cons_self)
  have hc500 := codeTable_getElem? Cert.Paths3.path_load_2_to_clc_5_ok
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have hr := Flow.response_step (K := kernel) (A := Prod) (L := L) (g := g) (bs := bs)
    (pc := Ref.refPcs.mmaPc .clcLoad) (by decide) hc499 hc500 Cert.Shard3.code_clc_5
    hpc hsub hacc hflt prod_noUnpack128 prod_noPack128
  cases hq : Flow.responseOf bs with
  | none => exact .inr ⟨by simp [next, hq], hr.2 (Flow.responseOf_none.mp hq)⟩
  | some rr =>
    obtain ⟨t', hl, hpc', hsub', hacc', hf', hd, hframe⟩ := hr.1 rr (Flow.responseOf_some.mp hq)
    refine .inl (.inr ⟨⟨.clcStatus, w, q, fp, ap, cp, .clc rr, x⟩, t', by simp [next, hq], hl,
      ⟨by rw [hpc']; rfl, hsub', hacc', hf',
        loopInv_mono hli rfl rfl rfl rfl (fun r hm => hframe r (by
          rw [rBBase_eq] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl <;> decide)),
        (hframe rClcSmem (by rw [rClcSmem_eq]; decide)).trans hS, hd⟩, inv_site hi⟩)

private theorem step_clcStatus {L : Launch} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr}
    (hs : d.site = .clcStatus) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_clc_5)
  obtain ⟨rr, v, hrr, hq, rfl, rfl⟩ := fires_clcQuery hf
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hResp⟩ := hat
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hS hResp; subst hpc hsub hacc hflt
  rw [rClcSmem_eq] at hS
  have hresp : resp = .clc rr := by
    have h' : regs Cert.Regs.reg_clc_5_val = some resp := hResp
    simp [readValue, readReg, h', pure, Except.pure] at hrr; exact hrr
  subst hresp
  simp only [clcQueryValue, Except.ok.injEq] at hq
  subst hq
  rw [setReg_toRegsOver]
  cases hfc : rr.firstCta with
  | some c =>
    simp only [Option.isSome_some]
    have hrun : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨502, toRegsOver [(Cert.Regs.reg_clc_5_dst, .pred true)] regs, cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc .clcFirst,
          toRegsOver [(rClcX, b32 Loader.none32), (pClcFlag, b32 1),
            (Cert.Regs.reg_clc_5_dst, .pred true), (rClcFirstGuard, .pred true)] regs,
          cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_clc_5_to_clc_6_ok (by
        dsimp only [Cert.Paths3.path_clc_5_to_clc_6, Cert.Paths3.path_entry_149]
        pcc_run [prod_int, prod_move, Loader.none32])
    refine ⟨⟨.clcFirst, w, q, fp, ap, cp, .clc rr, Loader.none32⟩, _,
      by simp [next, hfc], hrun,
      ⟨rfl, rfl, rfl, rfl, loopInv_over hli,
        by rw [rClcSmem_eq]; exact regs_over_old hS,
        regs_over_old hResp,
        by simp only [PTX.V5.Tactics.reduceToRegsOver]⟩,
      ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, by dsimp; decide⟩⟩
  | none =>
    simp only [Option.isSome_none]
    have hr1 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨502, toRegsOver [(Cert.Regs.reg_clc_5_dst, .pred false)] regs, cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc .clcFirst,
          toRegsOver [(rClcX, b32 Loader.none32), (pClcFlag, b32 0),
            (Cert.Regs.reg_clc_5_dst, .pred false), (rClcFirstGuard, .pred false)] regs,
          cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_clc_5_to_clc_6_ok (by
        dsimp only [Cert.Paths3.path_clc_5_to_clc_6, Cert.Paths3.path_entry_149]
        pcc_run [prod_int, prod_move, Loader.none32])
    have hr2 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨Ref.refPcs.mmaPc .clcFirst,
          toRegsOver [(rClcX, b32 Loader.none32), (pClcFlag, b32 0),
            (Cert.Regs.reg_clc_5_dst, .pred false), (rClcFirstGuard, .pred false)] regs,
          cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc .clcFence,
          toRegsOver [(rClcX, b32 Loader.none32), (pClcFlag, b32 0),
            (Cert.Regs.reg_clc_5_dst, .pred false), (rClcFirstGuard, .pred false)] regs,
          cf, 0, [], none⟩ := by
      apply Relation.ReflTransGen.single
      change out kernel Prod L g _ = .tau _
      unfold out
      rw [show Ref.refPcs.mmaPc .clcFirst = Cert.Shard3.pc_clc_6 from rfl]
      dsimp only [kernel]
      rw [Cert.Shard3.code_clc_6]
      simp only [Cert.Shard3.instr_clc_6, guardHolds, readReg, PTX.V5.Tactics.reduceToRegsOver,
        bind, Except.bind, pure, Except.pure]
      rfl
    refine ⟨⟨.clcFence, w, q, fp, ap, cp, .clc rr, Loader.none32⟩, _,
      by simp [next, hfc], hr1.trans hr2,
      ⟨rfl, rfl, rfl, rfl, loopInv_over hli,
        by rw [rClcSmem_eq]; exact regs_over_old hS,
        by simp only [PTX.V5.Tactics.reduceToRegsOver]⟩,
      ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, by dsimp; decide⟩⟩

private theorem step_clcFirst {L : Launch} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr}
    (hs : d.site = .clcFirst) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_clc_6)
  obtain ⟨rr, v, hrr, hq, rfl, rfl⟩ := fires_clcQuery hf
  obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hResp, _⟩ := hat
  dsimp only [Ref.refPcs] at hpc
  have hresp : resp = .clc rr := by
    have h' : t.regs Cert.Regs.reg_clc_6_val = some resp := hResp
    simp [readValue, readReg, h', pure, Except.pure] at hrr; exact hrr
  subst hresp
  obtain ⟨⟨cx, cy, cz⟩, hfc⟩ : ∃ c, rr.firstCta = some c := by
    cases hfc : rr.firstCta with
    | none => simp [clcQueryValue, hfc] at hq
    | some c => exact ⟨c, rfl⟩
  simp only [clcQueryValue, hfc, pure, Except.pure, Except.ok.injEq] at hq
  subst hq
  refine ⟨⟨.clcFence, w, q, fp, ap, cp, .clc rr, cx.toNat⟩,
    PTX.next (setReg t rClcX (b32 cx.toNat)),
    by simp [next, hfc], .refl,
    ⟨by simp [PTX.next, setReg, hpc]; rfl, hsub, hacc, hflt,
      loopInv_repc (loopInv_setReg hli (by rw [rBBase_eq]; decide)),
      by rw [rClcSmem_eq] at hS ⊢; simp [PTX.next, setReg, show pClcSmem ≠ rClcX by decide, hS],
      by simp [PTX.next, setReg]⟩,
    ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, cx.isLt⟩⟩

private theorem step_clcFence {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .clcFence) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain ⟨-, ho⟩ := clcFence_event rfl hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hX⟩ := hat
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hS hX; subst hpc hsub hacc hflt
  rw [rClcSmem_eq] at hS
  have hS' := hS
  simp only [pClcSmem, opDst0, Cert.Paths3.path_entry_144, List.getD_cons_zero, List.head?_cons,
    Option.join_some, Option.getD] at hS'
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hcta := cta_lt hpre hg
  have hmap := map_zero hpre hg (L.sharedBase + 128)
  have hrun : Relation.ReflTransGen (Tau kernel Prod L g)
      (PTX.next ⟨Cert.Shard3.pc_fence_4, regs, cf, 0, [], none⟩)
      ⟨Ref.refPcs.mmaPc .ack,
        toRegsOver [(Cert.Regs.reg_mbarArrive_11_addr_lhs, b32 (L.sharedBase + 128)),
          (rAckAddr, ackPtr L g), (pAckOne, b32 1),
          (pQ, b32 0), (rAckGuard, .pred true)] regs, cf, 0, [], none⟩ :=
    runPath_rtg Cert.Paths3.path_fence_4_to_mbarArrive_11_ok (by
      dsimp only [Cert.Paths3.path_fence_4_to_mbarArrive_11, Cert.Paths3.path_entry_150, PTX.next]
      conv_lhs => rw [← toRegsOver_nil_eq regs]
      pcc_run [prod_int, prod_move, prod_addr, hS', BitVec.ofInt_ofNat,
        add_b32_trunc (by omega : L.sharedBase + 128 < 2 ^ 32),
        trunc32_lt (by decide : 0 < 2 ^ 32),
        trunc32_lt (by decide : 1 < 2 ^ 32),
        trunc32_lt (by omega : L.sharedBase + 128 < 2 ^ 32),
        readSharedAddress, hg, hcta, true_or, true_and, and_self,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : L.sharedBase + 128 < 2 ^ 64),
        show L.sharedBase + 128 < 2 ^ 32 by omega, hmap, ackPtr])
  refine ⟨⟨.ack, w, 0, fp, ap, cp, resp, x⟩, _, by simp [next], hrun,
    ⟨rfl, rfl, rfl, rfl, loopInv_over hli, regs_over_old hX,
      by simp only [rQ_eq, PTX.V5.Tactics.reduceToRegsOver],
      by simp only [PTX.V5.Tactics.reduceToRegsOver],
      by simp only [PTX.V5.Tactics.reduceToRegsOver]⟩,
    ⟨hi.w, show (0 : Nat) < 128 by decide, show (0 : Nat) % 4 = 0 by decide,
      hi.fp, hi.ap, hi.cp, hi.x⟩⟩

private theorem step_ack {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain ⟨-, -, ho⟩ := ack_event hpre hg rfl hat hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨hpc, hsub, hacc, hflt, hli, hX, hQ, _, _⟩ := hat
  dsimp only [Ref.refPcs] at hpc
  exact ⟨⟨.accWait, w, q, fp, ap, cp, resp, x⟩, PTX.next t, by simp [next], .refl,
    ⟨by simp [PTX.next, hpc]; rfl, hsub, hacc, hflt, loopInv_repc hli, hX, hQ⟩, inv_site hi⟩

private theorem step_accWait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .accWait) (hi : Inv d) (hq0 : d.q = 0) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs hq0; subst hs hq0
  obtain ⟨ok, sc, rfl, ho⟩ := accWait_fire hpre rfl hi hat hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hX, hQ⟩ := hat
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hX hQ; subst hpc hsub hacc hflt
  rw [rQ_eq] at hQ
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  rw [setReg_toRegsOver]
  cases ok with
  | false =>
    have hr1 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨514, toRegsOver [(Cert.Regs.reg_mbarWait_16_dst, .pred false)] regs, cf, 0, [], none⟩
        ⟨515, toRegsOver [(Cert.Regs.reg_mbarWait_16_dst, .pred false)] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_mbarWait_16_branch_ok (by
        dsimp only [Cert.Paths3.path_mbarWait_16_branch, Cert.Paths3.path_entry_151]
        pcc_run [prod_bra])
    have hr2 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨515, toRegsOver [(Cert.Regs.reg_mbarWait_16_dst, .pred false)] regs, cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc .accWait,
          toRegsOver [(Cert.Regs.reg_mbarWait_16_dst, .pred false)] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_entry_152_ok (by
        dsimp only [Cert.Paths3.path_entry_152]
        pcc_run [prod_bra])
    refine ⟨⟨.accWait, w, 0, fp, ap, cp, resp, x⟩, _, by simp [next],
      hr1.trans hr2,
      ⟨rfl, rfl, rfl, rfl, loopInv_over hli, regs_over_old hX,
        by rw [rQ_eq]; exact regs_over_old hQ⟩, hi⟩
  | true =>
    have hr1 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨514, toRegsOver [(Cert.Regs.reg_mbarWait_16_dst, .pred true)] regs, cf, 0, [], none⟩
        ⟨516, toRegsOver [(Cert.Regs.reg_mbarWait_16_dst, .pred true)] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_mbarWait_16_branch_ok (by
        dsimp only [Cert.Paths3.path_mbarWait_16_branch, Cert.Paths3.path_entry_151]
        pcc_run [prod_bra])
    have hr2 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨516, toRegsOver [(Cert.Regs.reg_mbarWait_16_dst, .pred true)] regs, cf, 0, [], none⟩
        ⟨517, toRegsOver [(pAccFlag, b32 0),
          (Cert.Regs.reg_mbarWait_16_dst, .pred true)] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_entry_153_ok (by
        dsimp only [Cert.Paths3.path_entry_153]
        pcc_run [prod_move, hQ])
    have hr3 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨517, toRegsOver [(pAccFlag, b32 0),
          (Cert.Regs.reg_mbarWait_16_dst, .pred true)] regs, cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc (.full 0),
          toRegsOver [(fullAddr 0, b32 (L.sharedBase + 8)),
            (Cert.Regs.reg_mbarWait_17_src1, b32 10000000),
            (pLoopSmem, b32 L.sharedBase), (pAccFlag, b32 0),
            (Cert.Regs.reg_mbarWait_16_dst, .pred true)] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_entry_154_ok (by
        dsimp only [Cert.Paths3.path_entry_154]
        pcc_run [prod_move, prod_int, Nat.add_zero, BitVec.ofInt_ofNat,
          trunc32_lt (by omega : L.sharedBase < 2 ^ 32),
          trunc32_lt (by decide : 10000000 < 2 ^ 32),
          add_b32_trunc_r (by omega : L.sharedBase + 8 < 2 ^ 32)])
    refine ⟨⟨.full 0, w, 0, fp, ap, cp, resp, x⟩, _, by simp [next],
      hr1.trans (hr2.trans hr3),
      ⟨rfl, rfl, rfl, rfl, loopInv_over hli, regs_over_old hX,
        by rw [rQ_eq]; exact regs_over_old hQ,
        by simp only [rLoopSmem_eq, PTX.V5.Tactics.reduceToRegsOver],
        by simp only [PTX.V5.Tactics.reduceToRegsOver]; simp,
        by simp only [rAccFlag_eq, PTX.V5.Tactics.reduceToRegsOver]; simp, fun h => by omega⟩,
      inv_site hi⟩

private theorem fullPred_not_mem : ∀ s : Fin 4,
    (fullRowOf s).pred ∉ [rW, rAccBar, rAccCommitBar, rTmemD, rAccPar, rClcPar,
      rFullPar, pBBase, mmaA 0 0, mmaB 0 0, mmaA 0 1, mmaB 0 1, mmaA 0 2,
      rClcX, pQ, pLoopSmem, fullAddr s, pAccFlag, rIdesc, rMask0, rCommitMask] := by
  decide

private theorem step_full {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (s : Fin 4)
    (hs : d.site = .full s) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain ⟨ok, sc, rfl, ho⟩ := full_fire hpre s rfl hi hat hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨hpc, hsub, hacc, hflt, hli, hX, hQ, hLS, hFA, hAF, hPos⟩ := hat
  have hpc' : (PTX.next (setReg t (fullRowOf s).pred (.pred ok))).pc = (fullRowOf s).pc + 1 := by
    simp only [PTX.next, setReg, hpc, ← (fullRowOf_spec s).2.1]
  have hpne := fullPred_not_mem s
  have hli' : LoopInv L ⟨.full s, w, q, fp, ap, cp, resp, x⟩
      (setReg t (fullRowOf s).pred (.pred ok)) :=
    loopInv_setReg hli (fun hm => hpne (by rw [rBBase_eq] at hm; simp_all))
  cases ok with
  | false =>
    obtain ⟨t', hr, rfl⟩ := fullFail_run s hpc' hsub hacc hflt (by simp [PTX.next, setReg])
    refine ⟨⟨.full s, w, q, fp, ap, cp, resp, x⟩, _, by simp [next], run_rtg hr,
      ⟨(fullRowOf_spec s).2.1, hsub, hacc, hflt, loopInv_repc hli',
        by simp [PTX.next, setReg,
          show rClcX ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hX],
        by rw [rQ_eq] at hQ ⊢; simp [PTX.next, setReg,
          show pQ ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hQ],
        by rw [rLoopSmem_eq] at hLS ⊢; simp [PTX.next, setReg,
          show pLoopSmem ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hLS],
        by simp [PTX.next, setReg,
          show fullAddr s ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hFA],
        by rw [rAccFlag_eq] at hAF ⊢; simp [PTX.next, setReg,
          show pAccFlag ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hAF],
        fun h0 => by
          obtain ⟨hI, hM, hC⟩ := hPos h0
          exact ⟨by simp [PTX.next, setReg,
              show rIdesc ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hI],
            by simp [PTX.next, setReg,
              show rMask0 ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hM],
            by simp [PTX.next, setReg,
              show rCommitMask ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hC]⟩⟩,
      hi⟩
  | true =>
    by_cases hs0 : s.val = 0
    · have hs' : s = 0 := Fin.ext hs0
      subst hs'
      obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
      simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hX hQ hLS hFA hAF
      subst hpc hsub hacc hflt
      rw [rAccFlag_eq] at hAF
      have hAF' := hAF
      simp only [pAccFlag, opDst0, Cert.Paths3.path_entry_153, List.getD_cons_zero, List.head?_cons,
        Option.join_some, Option.getD, Fin.val_zero, true_and] at hAF'
      rw [show (fullRowOf 0).pred = Cert.Regs.reg_mbarWait_17_dst from rfl, setReg_toRegsOver]
      have hr1 : Relation.ReflTransGen (Tau kernel Prod L g)
          ⟨521, toRegsOver [(Cert.Regs.reg_mbarWait_17_dst, .pred true)] regs, cf, 0, [], none⟩
          ⟨523, toRegsOver [(Cert.Regs.reg_mbarWait_17_dst, .pred true)] regs, cf, 0, [], none⟩ :=
        runPath_rtg Cert.Paths3.path_mbarWait_17_branch_ok (by
          dsimp only [Cert.Paths3.path_mbarWait_17_branch, Cert.Paths3.path_entry_155]
          pcc_run [prod_bra])
      have hr2 : Relation.ReflTransGen (Tau kernel Prod L g)
          ⟨523, toRegsOver [(Cert.Regs.reg_mbarWait_17_dst, .pred true)] regs, cf, 0, [], none⟩
          ⟨Ref.refPcs.mmaPc (.mma 0 0),
            toRegsOver [(rIdesc, b32 272629776), (rMask0, b32 0),
              (Cert.Regs.reg_mbarWait_17_dst, .pred true),
              (mmaEn 0 0, .pred (accumulates q 0 0))] regs, cf, 0, [], none⟩ :=
        runPath_rtg Cert.Paths3.path_entry_157_ok (by
          dsimp only [Cert.Paths3.path_entry_157]
          pcc_run [prod_move, prod_int, hAF', BitVec.ofInt_ofNat,
            trunc32_lt (by decide : 0 < 2 ^ 32),
            trunc32_lt (by decide : 272629776 < 2 ^ 32),
            trunc32_lt (by split_ifs <;> decide : (if q = 0 then 0 else 1) < 2 ^ 32)]
          dsimp only [execPath]
          by_cases hq0 : q = 0 <;> (simp [hq0, accumulates]; exact ⟨rfl, rfl⟩))
      have hA0_0 : toRegsOver [(rIdesc, b32 272629776), (rMask0, b32 0),
          (Cert.Regs.reg_mbarWait_17_dst, .pred true),
          (mmaEn 0 0, .pred (accumulates q 0 0))] regs (mmaA 0 0) = some (b64 (aDesc L w)) :=
        regs_over_old hli.2.2.2.2.2.2.2.2.1
      have hB0_0 : toRegsOver [(rIdesc, b32 272629776), (rMask0, b32 0),
          (Cert.Regs.reg_mbarWait_17_dst, .pred true),
          (mmaEn 0 0, .pred (accumulates q 0 0))] regs (mmaB 0 0) = some (b64 (descC + bBase L)) :=
        regs_over_old hli.2.2.2.2.2.2.2.2.2.1
      refine ⟨⟨.mma 0 0, w, q, fp, ap, cp, resp, x⟩, _, by simp [next],
        hr1.trans hr2,
        ⟨rfl, rfl, rfl, rfl, loopInv_over hli,
          regs_over_old hX,
          by rw [rQ_eq] at hQ ⊢; exact regs_over_old hQ,
          by rw [rLoopSmem_eq] at hLS ⊢; exact regs_over_old hLS,
          by simp only [PTX.V5.Tactics.reduceToRegsOver],
          by simp only [PTX.V5.Tactics.reduceToRegsOver],
          by simpa using hA0_0, by simpa using hB0_0,
          by simp only [PTX.V5.Tactics.reduceToRegsOver]; simp,
          fun h => by omega, fun h => by omega⟩, inv_site hi⟩
    · have hspos : 0 < s.val := by omega
      obtain ⟨hI, hM, hC⟩ := hPos hspos
      have hAF1 : (PTX.next (setReg t (fullRowOf s).pred (.pred true))).regs pAccFlag =
          some (b32 1) := by
        rw [rAccFlag_eq] at hAF
        simp [PTX.next, setReg, show pAccFlag ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]),
          hAF, hs0]
      have hB0 : (PTX.next (setReg t (fullRowOf s).pred (.pred true))).regs pBBase =
          some (b64 (bBase L)) := by
        rw [← rBBase_eq]; exact hli'.2.2.2.2.2.2.2.1
      obtain ⟨t', hr, rfl⟩ := fullSucc_run hspos hpc' hsub hacc hflt (by simp [PTX.next, setReg])
        hli'.2.2.2.2.2.2.2.2.1 hB0 hAF1
      have hd := checkList_sound fullSucc_disj (fullSucc_row_mem hspos)
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hd
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hda⟩, hdb⟩, hde⟩, hab⟩, hae⟩, hbe⟩ := hd
      have hda' := contains_eq_false_not_mem hda
      have hdb' := contains_eq_false_not_mem hdb
      have hde' := contains_eq_false_not_mem hde
      simp only [loopPreserved] at hda' hdb' hde'
      obtain ⟨-, -, -, hmmaPc, haR, hbR, heR⟩ := fullRowOf_spec s
      have hacc1 : accumulates q s.val 0 = true := by simp [accumulates, hs0]
      refine ⟨⟨.mma s 0, w, q, fp, ap, cp, resp, x⟩, _, by simp [next], run_rtg hr,
        ⟨hmmaPc, hsub, hacc, hflt,
          loopInv_repc (loopInv_setReg (loopInv_setReg (loopInv_setReg hli'
            (fun hm => hda' (by rw [rBBase_eq] at hm; simp_all)))
            (fun hm => hdb' (by rw [rBBase_eq] at hm; simp_all)))
            (fun hm => hde' (by rw [rBBase_eq] at hm; simp_all))),
          by simp [PTX.next, setReg,
            show rClcX ≠ (fullRowOf s).enReg from fun h => hde' (by simp [h]),
            show rClcX ≠ (fullRowOf s).bReg from fun h => hdb' (by simp [h]),
            show rClcX ≠ (fullRowOf s).aReg from fun h => hda' (by simp [h]),
            show rClcX ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hX],
          by rw [rQ_eq] at hQ ⊢; simp [PTX.next, setReg,
            show pQ ≠ (fullRowOf s).enReg from fun h => hde' (by simp [h]),
            show pQ ≠ (fullRowOf s).bReg from fun h => hdb' (by simp [h]),
            show pQ ≠ (fullRowOf s).aReg from fun h => hda' (by simp [h]),
            show pQ ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hQ],
          by rw [rLoopSmem_eq] at hLS ⊢; simp [PTX.next, setReg,
            show pLoopSmem ≠ (fullRowOf s).enReg from fun h => hde' (by simp [h]),
            show pLoopSmem ≠ (fullRowOf s).bReg from fun h => hdb' (by simp [h]),
            show pLoopSmem ≠ (fullRowOf s).aReg from fun h => hda' (by simp [h]),
            show pLoopSmem ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hLS],
          by simp [PTX.next, setReg,
            show rIdesc ≠ (fullRowOf s).enReg from fun h => hde' (by simp [h]),
            show rIdesc ≠ (fullRowOf s).bReg from fun h => hdb' (by simp [h]),
            show rIdesc ≠ (fullRowOf s).aReg from fun h => hda' (by simp [h]),
            show rIdesc ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hI],
          by simp [PTX.next, setReg,
            show rMask0 ≠ (fullRowOf s).enReg from fun h => hde' (by simp [h]),
            show rMask0 ≠ (fullRowOf s).bReg from fun h => hdb' (by simp [h]),
            show rMask0 ≠ (fullRowOf s).aReg from fun h => hda' (by simp [h]),
            show rMask0 ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hM],
          by simp [setReg, ← haR, hae, hab],
          by simp [setReg, ← hbR, hbe],
          by simp [setReg, ← heR, hacc1],
          fun _ => by rw [rAccFlag_eq] at hAF ⊢; simp [PTX.next, setReg,
            show pAccFlag ≠ (fullRowOf s).enReg from fun h => hde' (by simp [h]),
            show pAccFlag ≠ (fullRowOf s).bReg from fun h => hdb' (by simp [h]),
            show pAccFlag ≠ (fullRowOf s).aReg from fun h => hda' (by simp [h]),
            show pAccFlag ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]), hAF, hs0],
          fun _ => by simp [PTX.next, setReg,
            show rCommitMask ≠ (fullRowOf s).enReg from fun h => hde' (by simp [h]),
            show rCommitMask ≠ (fullRowOf s).bReg from fun h => hdb' (by simp [h]),
            show rCommitMask ≠ (fullRowOf s).aReg from fun h => hda' (by simp [h]),
            show rCommitMask ≠ (fullRowOf s).pred from fun h => hpne (by simp [h]),
            hC]⟩, inv_site hi⟩

private theorem step_mma_site {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (s j : Fin 4) (hs : d.site = .mma s j) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain ⟨-, ho⟩ := mma_event hpre hg s j rfl hat hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨hpc, hsub, hacc, hflt, hli, hX, hQ, hLS, hI, hM, _, _, _, hAF, hC⟩ := hat
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  by_cases hj : j.val + 1 < 4
  · let j' : Fin 4 := ⟨j.val + 1, hj⟩
    have hacc1 : accumulates q s.val j'.val = true := by simp [accumulates, j']
    by_cases hs0 : s.val = 0 ∧ j.val = 0
    · have hs' : s = 0 := Fin.ext hs0.1; have hj' : j = 0 := Fin.ext hs0.2; subst hs' hj'
      obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
      simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hX hQ hLS hI hM
      subst hpc hsub hacc hflt
      have hrun : Relation.ReflTransGen (Tau kernel Prod L g)
          (PTX.next ⟨Cert.Shard3.pc_mma_0, regs, cf, 0, [], none⟩)
          ⟨Ref.refPcs.mmaPc (.mma 0 1),
            toRegsOver [(pAccFlag, b32 1), (mmaEn 0 1, .pred true)] regs, cf, 0, [], none⟩ :=
        runPath_rtg Cert.Paths3.path_mma_0_to_mma_1_ok (by
          dsimp only [Cert.Paths3.path_mma_0_to_mma_1, Cert.Paths3.path_entry_158, PTX.next]
          conv_lhs => rw [← toRegsOver_nil_eq regs]
          pcc_run [prod_move, prod_int, BitVec.ofInt_ofNat,
            trunc32_lt (by decide : 1 < 2 ^ 32)])
      have hA01 : toRegsOver [(pAccFlag, b32 1), (mmaEn 0 1, .pred true)] regs (mmaA 0 1) =
          some (b64 (aDesc L w + 2)) := regs_over_old hli.2.2.2.2.2.2.2.2.2.2.1
      have hB01 : toRegsOver [(pAccFlag, b32 1), (mmaEn 0 1, .pred true)] regs (mmaB 0 1) =
          some (b64 (descC + bBase L + 2)) := regs_over_old hli.2.2.2.2.2.2.2.2.2.2.2.1
      refine ⟨⟨.mma 0 1, w, q, fp, ap, cp, resp, x⟩, _, by simp [next], hrun,
        ⟨rfl, rfl, rfl, rfl, loopInv_over hli,
          regs_over_old hX,
          by rw [rQ_eq] at hQ ⊢; exact regs_over_old hQ,
          by rw [rLoopSmem_eq] at hLS ⊢; exact regs_over_old hLS,
          regs_over_old hI, regs_over_old hM,
          by simpa using hA01, by simpa using hB01,
          by simp only [PTX.V5.Tactics.reduceToRegsOver]; simp [accumulates],
          fun _ => by simp only [rAccFlag_eq, PTX.V5.Tactics.reduceToRegsOver],
          fun h => by omega⟩, inv_site hi⟩
    · by_cases hs01 : s.val = 0 ∧ j.val = 1
      · have hs' : s = 0 := Fin.ext hs01.1; have hj' : j = 1 := Fin.ext hs01.2; subst hs' hj'
        obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
        simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hX hQ hLS hI hM
        subst hpc hsub hacc hflt
        have hB0 : regs pBBase = some (b64 (bBase L)) := by
          rw [← rBBase_eq]; exact hli.2.2.2.2.2.2.2.1
        have hB0' := hB0
        simp only [pBBase, opSrc, opndReg, Cert.Paths3.path_mma_1_to_mma_2,
          Cert.Paths3.path_entry_159, List.getD_cons_zero] at hB0'
        have hAF1 : regs pAccFlag = some (b32 1) := by
          rw [← rAccFlag_eq]; exact hAF (.inr (by decide))
        have hAF1' := hAF1
        simp only [pAccFlag, opDst0, Cert.Paths3.path_entry_153, List.getD_cons_zero,
          List.head?_cons, Option.join_some, Option.getD] at hAF1'
        have hsumB4 : bBase L + (descC + 4) = descC + bBase L + 4 := by omega
        have hrun : Relation.ReflTransGen (Tau kernel Prod L g)
            (PTX.next ⟨Cert.Shard3.pc_mma_1, regs, cf, 0, [], none⟩)
            ⟨Ref.refPcs.mmaPc (.mma 0 2),
              toRegsOver [(mmaB 0 2, b64 (descC + bBase L + 4)), (mmaEn 0 2, .pred true)] regs,
              cf, 0, [], none⟩ :=
          runPath_rtg Cert.Paths3.path_mma_1_to_mma_2_ok (by
            dsimp only [Cert.Paths3.path_mma_1_to_mma_2, Cert.Paths3.path_entry_159, PTX.next]
            conv_lhs => rw [← toRegsOver_nil_eq regs]
            pcc_run [prod_int, hB0', hAF1', BitVec.ofInt_ofNat, truncBits_64, add_b64_ofNat,
              hsumB4])
        have hA02 : toRegsOver [(mmaB 0 2, b64 (descC + bBase L + 4)), (mmaEn 0 2, .pred true)]
            regs (mmaA 0 2) = some (b64 (aDesc L w + 4)) :=
          regs_over_old hli.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨⟨.mma 0 2, w, q, fp, ap, cp, resp, x⟩, _, by simp [next], hrun,
          ⟨rfl, rfl, rfl, rfl, loopInv_over hli,
            regs_over_old hX,
            by rw [rQ_eq] at hQ ⊢; exact regs_over_old hQ,
            by rw [rLoopSmem_eq] at hLS ⊢; exact regs_over_old hLS,
            regs_over_old hI, regs_over_old hM,
            by simpa using hA02,
            by simp only [PTX.V5.Tactics.reduceToRegsOver]; simp,
            by simp only [PTX.V5.Tactics.reduceToRegsOver]; simp [accumulates],
            fun _ => by rw [rAccFlag_eq]; exact regs_over_old hAF1,
            fun h => by omega⟩, inv_site hi⟩
      · have hmem : mmaNextRowOf s j hj ∈ mmaNextRows := mmaNextRowOf_mem s j hj hs0 hs01
        have hAF1 : (PTX.next t).regs pAccFlag = some (b32 1) := by
          rw [← rAccFlag_eq]; exact hAF (by omega)
        have hB0 : (PTX.next t).regs pBBase = some (b64 (bBase L)) := by
          rw [← rBBase_eq]; exact hli.2.2.2.2.2.2.2.1
        obtain ⟨t', hr, rfl⟩ := mmaNext_run (g := g) (t := PTX.next t) hmem
          (by simp only [PTX.next, hpc, mmaNextRowOf]) hsub hacc hflt
          hli.2.2.2.2.2.2.2.2.1 hB0 hAF1
        have hd := checkList_sound mmaNext_disj hmem
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hd
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hda⟩, hdb⟩, hde⟩, hab⟩, hae⟩, hbe⟩ := hd
        have hda' := contains_eq_false_not_mem hda
        have hdb' := contains_eq_false_not_mem hdb
        have hde' := contains_eq_false_not_mem hde
        simp only [loopPreserved] at hda' hdb' hde'
        refine ⟨⟨.mma s j', w, q, fp, ap, cp, resp, x⟩, _, by simp [next, hj, j'], run_rtg hr,
          ⟨rfl, hsub, hacc, hflt,
            loopInv_repc (loopInv_setReg (loopInv_setReg (loopInv_setReg hli
              (fun hm => hda' (by rw [rBBase_eq] at hm; simp_all)))
              (fun hm => hdb' (by rw [rBBase_eq] at hm; simp_all)))
              (fun hm => hde' (by rw [rBBase_eq] at hm; simp_all))),
            by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rClcX) (by simp) hde',
              ne_of_mem_of_not_mem (a := rClcX) (by simp) hdb',
              ne_of_mem_of_not_mem (a := rClcX) (by simp) hda', hX],
            by rw [rQ_eq] at hQ ⊢; simp [PTX.next, setReg,
              ne_of_mem_of_not_mem (a := pQ) (by simp) hde',
              ne_of_mem_of_not_mem (a := pQ) (by simp) hdb',
              ne_of_mem_of_not_mem (a := pQ) (by simp) hda', hQ],
            by rw [rLoopSmem_eq] at hLS ⊢; simp [PTX.next, setReg,
              ne_of_mem_of_not_mem (a := pLoopSmem) (by simp) hde',
              ne_of_mem_of_not_mem (a := pLoopSmem) (by simp) hdb',
              ne_of_mem_of_not_mem (a := pLoopSmem) (by simp) hda', hLS],
            by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rIdesc) (by simp) hde',
              ne_of_mem_of_not_mem (a := rIdesc) (by simp) hdb',
              ne_of_mem_of_not_mem (a := rIdesc) (by simp) hda', hI],
            by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rMask0) (by simp) hde',
              ne_of_mem_of_not_mem (a := rMask0) (by simp) hdb',
              ne_of_mem_of_not_mem (a := rMask0) (by simp) hda', hM],
            by dsimp only [setReg, mmaNextRowOf, j'] at hae hab ⊢; simp [hae, hab],
            by dsimp only [setReg, mmaNextRowOf, j'] at hbe ⊢; simp [hbe],
            by dsimp only [setReg, mmaNextRowOf, j'] at hacc1 ⊢; simp [hacc1],
            fun _ => by rw [rAccFlag_eq]; simp [setReg,
              ne_of_mem_of_not_mem (a := pAccFlag) (by simp) hde',
              ne_of_mem_of_not_mem (a := pAccFlag) (by simp) hdb',
              ne_of_mem_of_not_mem (a := pAccFlag) (by simp) hda', hAF1],
            fun hpos => by simp [PTX.next, setReg,
              ne_of_mem_of_not_mem (a := rCommitMask) (by simp) hde',
              ne_of_mem_of_not_mem (a := rCommitMask) (by simp) hdb',
              ne_of_mem_of_not_mem (a := rCommitMask) (by simp) hda', hC hpos]⟩, inv_site hi⟩
  · have hj3 : j = 3 := Fin.ext (by omega)
    subst hj3
    by_cases hs0 : s.val = 0
    · have hs' : s = 0 := Fin.ext hs0; subst hs'
      obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
      simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hX hQ hLS hI hM
      subst hpc hsub hacc hflt
      rw [rLoopSmem_eq] at hLS
      have hLS' := hLS
      simp only [pLoopSmem, opDst0, Cert.Paths3.path_entry_154, List.getD_cons_zero,
        List.head?_cons, Option.join_some, Option.getD] at hLS'
      have hrun : Relation.ReflTransGen (Tau kernel Prod L g)
          (PTX.next ⟨Cert.Shard3.pc_mma_3, regs, cf, 0, [], none⟩)
          ⟨Ref.refPcs.mmaPc (.commit 0),
            toRegsOver [(rCommitMask, .bits 16 (BitVec.ofNat 64 3)),
              (commitAddr 0, b32 (L.sharedBase + 40))] regs, cf, 0, [], none⟩ :=
        runPath_rtg Cert.Paths3.path_mma_3_to_tc_1_ok (by
          dsimp only [Cert.Paths3.path_mma_3_to_tc_1, Cert.Paths3.path_entry_161, PTX.next]
          conv_lhs => rw [← toRegsOver_nil_eq regs]
          pcc_run [prod_int, prod_move, hLS', BitVec.ofInt_ofNat,
            add_b32_trunc (by omega : L.sharedBase + 40 < 2 ^ 32),
            show truncBits 16 (BitVec.ofNat 64 3) = BitVec.ofNat 64 3 by decide])
      have hAF1 : regs pAccFlag = some (b32 1) := by
        rw [← rAccFlag_eq]; exact hAF (.inr (by decide))
      refine ⟨⟨.commit 0, w, q, fp, ap, cp, resp, x⟩, _, by simp [next], hrun,
        ⟨rfl, rfl, rfl, rfl, loopInv_over hli,
          regs_over_old hX,
          by rw [rQ_eq] at hQ ⊢; exact regs_over_old hQ,
          by rw [rLoopSmem_eq]; exact regs_over_old hLS,
          regs_over_old hI, regs_over_old hM,
          by rw [rAccFlag_eq]; exact regs_over_old hAF1,
          by simp only [PTX.V5.Tactics.reduceToRegsOver],
          by simp only [PTX.V5.Tactics.reduceToRegsOver]; simp⟩, inv_site hi⟩
    · have hspos : 0 < s.val := by omega
      have hpc' : (PTX.next t).pc = (commitRowOf s).mma3Pc + 1 := by
        simp [PTX.next, hpc, (commitRowOf_spec s).2.2.2]
      have hLS' : (PTX.next t).regs pLoopSmem = some (b32 L.sharedBase) := by
        rw [← rLoopSmem_eq]; exact hLS
      obtain ⟨t', hr, rfl⟩ := mmaCommit_run (g := g) hpre hspos hpc' hsub hacc hflt hLS'
      have hmem : commitRowOf s ∈ mmaCommitRows := by
        match s with
        | ⟨0, _⟩ => simp at hspos
        | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [commitRowOf, mmaCommitRows, commitRows]
      have hd := checkList_sound mmaCommit_disj hmem
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hd
      have hda' := contains_eq_false_not_mem hd.2
      simp only [loopPreserved] at hda'
      obtain ⟨-, hcpc, hcaddr, -⟩ := commitRowOf_spec s
      refine ⟨⟨.commit s, w, q, fp, ap, cp, resp, x⟩, _, by simp [next], run_rtg hr,
        ⟨hcpc, hsub, hacc, hflt,
          loopInv_repc (loopInv_setReg hli (fun hm => hda' (by rw [rBBase_eq] at hm; simp_all))),
          by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rClcX) (by simp) hda', hX],
          by rw [rQ_eq] at hQ ⊢; simp [PTX.next, setReg,
            ne_of_mem_of_not_mem (a := pQ) (by simp) hda', hQ],
          by rw [rLoopSmem_eq] at hLS ⊢; simp [PTX.next, setReg,
            ne_of_mem_of_not_mem (a := pLoopSmem) (by simp) hda', hLS],
          by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rIdesc) (by simp) hda', hI],
          by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rMask0) (by simp) hda', hM],
          by have hAF1 := hAF (.inl hspos); rw [rAccFlag_eq] at hAF1 ⊢; simp [PTX.next, setReg,
            ne_of_mem_of_not_mem (a := pAccFlag) (by simp) hda', hAF1],
          by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rCommitMask) (by simp) hda',
            hC hspos],
          by simp [setReg, ← hcaddr]⟩, inv_site hi⟩

private theorem step_commit {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (s : Fin 4) (hs : d.site = .commit s) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain ⟨-, ho⟩ := commit_event_v5 hpre hg s rfl hat hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨hpc, hsub, hacc, hflt, hli, hX, hQ, hLS, hI, hM, hAF, hC, _⟩ := hat
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  by_cases hs' : s.val + 1 < 4
  · have hpc' : (PTX.next t).pc = (commitRowOf s).pc + 1 := by
      simp [PTX.next, hpc, (commitRowOf_spec s).2.1]
    have hLS' : (PTX.next t).regs pLoopSmem = some (b32 L.sharedBase) := by
      rw [← rLoopSmem_eq]; exact hLS
    obtain ⟨t', hr, rfl⟩ := commitNext_run hpre hs' hpc' hsub hacc hflt hLS'
    have hmem : commitRowOf s ∈ commitNextRows := commitRowOf_mem_next s hs'
    have hd := checkList_sound commitNext_disj hmem
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hd
    have hnf : (commitRowOf s).nextFullAddr = fullAddr ⟨s.val + 1, hs'⟩ :=
      commitRowOf_nextFullAddr s hs'
    have hda' := contains_eq_false_not_mem hd.2
    simp only [loopPreserved] at hda'
    rw [hnf] at hda'
    refine ⟨⟨.full ⟨s.val + 1, hs'⟩, w, q, fp, ap, cp, resp, x⟩, _, by simp [next, hs'],
      run_rtg hr,
      ⟨rfl, hsub, hacc, hflt,
        loopInv_repc (loopInv_setReg hli (fun hm => hda' (by rw [rBBase_eq] at hm; simp_all))),
        by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rClcX) (by simp) hda', hX],
        by rw [rQ_eq] at hQ ⊢; simp [PTX.next, setReg,
          ne_of_mem_of_not_mem (a := pQ) (by simp) hda', hQ],
        by rw [rLoopSmem_eq] at hLS ⊢; simp [PTX.next, setReg,
          ne_of_mem_of_not_mem (a := pLoopSmem) (by simp) hda', hLS],
        by simp [setReg],
        by rw [rAccFlag_eq] at hAF ⊢; simp [PTX.next, setReg,
          ne_of_mem_of_not_mem (a := pAccFlag) (by simp) hda', hAF],
        fun _ => ⟨by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rIdesc) (by simp) hda', hI],
          by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rMask0) (by simp) hda', hM],
          by simp [PTX.next, setReg, ne_of_mem_of_not_mem (a := rCommitMask) (by simp) hda', hC]⟩⟩,
      inv_site hi⟩
  · have hs3 : s = 3 := Fin.ext (by omega)
    subst hs3
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hX hQ hLS hI hM hAF hC
    subst hpc hsub hacc hflt
    rw [rQ_eq] at hQ
    have hFP : regs Cert.Regs.reg_mbarWait_17_src0 = some (b32 fp) := hli.2.2.2.2.2.2.1
    have h32_ne_1 : (32 = 1) = False := by decide
    have hq4 : q % 4 = 0 := hi.q4; have hq : q < 128 := hi.q; have hfp : fp < 2 := hi.fp
    have hq4_lt : q + 4 < 2 ^ 32 := by omega
    by_cases hlt : q + 4 < 128
    · have hr1 : Relation.ReflTransGen (Tau kernel Prod L g)
          (PTX.next ⟨Cert.Shard3.pc_tc_4, regs, cf, 0, [], none⟩)
          ⟨517, toRegsOver [(pTripPred, .pred true), (pQ, b32 (q + 4)),
            (rFullPar, b32 (1 - fp))] regs, cf, 0, [], none⟩ :=
        runPath_rtg Cert.Paths3.path_tc_4_branch_ok (by
          dsimp only [Cert.Paths3.path_tc_4_branch, Cert.Paths3.path_entry_186, PTX.next]
          conv_lhs => rw [← toRegsOver_nil_eq regs]
          pcc_run [prod_int, prod_bra, hFP, hQ, h32_ne_1, BitVec.ofInt_ofNat,
            trunc32_lt (by omega : fp < 2 ^ 32), trunc32_lt (by decide : 1 < 2 ^ 32),
            flip_bit hfp, add_b32_trunc hq4_lt, trunc32_lt hq4_lt,
            trunc32_lt (by decide : 128 < 2 ^ 32)]
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q + 4 < 2 ^ 64),
            show 128 % 2 ^ 64 = 128 by decide, ne_eq, Int.ofNat_inj,
            decide_eq_true (show ¬ q + 4 = 128 by omega)]
          pcc_run [prod_bra])
      have hr2 : Relation.ReflTransGen (Tau kernel Prod L g)
          ⟨517, toRegsOver [(pTripPred, .pred true), (pQ, b32 (q + 4)),
            (rFullPar, b32 (1 - fp))] regs, cf, 0, [], none⟩
          ⟨Ref.refPcs.mmaPc (.full 0),
            toRegsOver [(pTripPred, .pred true), (fullAddr 0, b32 (L.sharedBase + 8)),
              (Cert.Regs.reg_mbarWait_17_src1, b32 10000000), (pLoopSmem, b32 L.sharedBase),
              (pQ, b32 (q + 4)), (rFullPar, b32 (1 - fp))] regs, cf, 0, [], none⟩ :=
        runPath_rtg Cert.Paths3.path_entry_154_ok (by
          dsimp only [Cert.Paths3.path_entry_154]
          pcc_run [prod_move, prod_int, Nat.add_zero, BitVec.ofInt_ofNat,
            trunc32_lt (by omega : L.sharedBase < 2 ^ 32),
            trunc32_lt (by decide : 10000000 < 2 ^ 32),
            add_b32_trunc_r (by omega : L.sharedBase + 8 < 2 ^ 32)])
      have hli' : LoopInv L ⟨.full 0, w, q + 4, 1 - fp, ap, cp, resp, x⟩
          ⟨Ref.refPcs.mmaPc (.full 0),
            toRegsOver [(pTripPred, .pred true), (fullAddr 0, b32 (L.sharedBase + 8)),
              (Cert.Regs.reg_mbarWait_17_src1, b32 10000000), (pLoopSmem, b32 L.sharedBase),
              (pQ, b32 (q + 4)), (rFullPar, b32 (1 - fp))] regs, cf, 0, [], none⟩ :=
        ⟨regs_over_old hli.1, regs_over_old hli.2.1,
          regs_over_old hli.2.2.1, regs_over_old hli.2.2.2.1,
          regs_over_old hli.2.2.2.2.1, regs_over_old hli.2.2.2.2.2.1,
          by simp only [PTX.V5.Tactics.reduceToRegsOver],
          by have hB := hli.2.2.2.2.2.2.2.1; rw [rBBase_eq] at hB ⊢; exact regs_over_old hB,
          regs_over_old hli.2.2.2.2.2.2.2.2.1,
          regs_over_old hli.2.2.2.2.2.2.2.2.2.1,
          regs_over_old hli.2.2.2.2.2.2.2.2.2.2.1,
          regs_over_old hli.2.2.2.2.2.2.2.2.2.2.2.1,
          regs_over_old hli.2.2.2.2.2.2.2.2.2.2.2.2⟩
      refine ⟨⟨.full 0, w, q + 4, 1 - fp, ap, cp, resp, x⟩, _,
        by simp [next, endOfTrip, hlt], hr1.trans hr2,
        ⟨rfl, rfl, rfl, rfl, hli', regs_over_old hX,
          by simp only [rQ_eq, PTX.V5.Tactics.reduceToRegsOver],
          by simp only [rLoopSmem_eq, PTX.V5.Tactics.reduceToRegsOver],
          by simp only [PTX.V5.Tactics.reduceToRegsOver]; simp,
          by rw [rAccFlag_eq] at hAF ⊢
             simp only [show ¬ q + 4 = 0 by omega]; exact regs_over_old hAF,
          fun h => by omega⟩,
        ⟨hi.w, hlt, by dsimp; omega, by dsimp; omega, hi.ap, hi.cp, hi.x⟩⟩
    · have h128 : q + 4 = 128 := by omega
      have hr1 : Relation.ReflTransGen (Tau kernel Prod L g)
          (PTX.next ⟨Cert.Shard3.pc_tc_4, regs, cf, 0, [], none⟩)
          ⟨610, toRegsOver [(pTripPred, .pred false), (pQ, b32 (q + 4)),
            (rFullPar, b32 (1 - fp))] regs, cf, 0, [], none⟩ :=
        runPath_rtg Cert.Paths3.path_tc_4_branch_ok (by
          dsimp only [Cert.Paths3.path_tc_4_branch, Cert.Paths3.path_entry_186, PTX.next]
          conv_lhs => rw [← toRegsOver_nil_eq regs]
          pcc_run [prod_int, prod_bra, hFP, hQ, h32_ne_1, BitVec.ofInt_ofNat,
            trunc32_lt (by omega : fp < 2 ^ 32), trunc32_lt (by decide : 1 < 2 ^ 32),
            flip_bit hfp, add_b32_trunc hq4_lt, trunc32_lt hq4_lt,
            trunc32_lt (by decide : 128 < 2 ^ 32)]
          simp only [BitVec.toNat_ofNat, show 128 % 2 ^ 64 = 128 by decide, h128,
            ne_eq, not_true_eq_false, decide_false]
          pcc_run [prod_bra])
      have hr2 : Relation.ReflTransGen (Tau kernel Prod L g)
          ⟨610, toRegsOver [(pTripPred, .pred false), (pQ, b32 (q + 4)),
            (rFullPar, b32 (1 - fp))] regs, cf, 0, [], none⟩
          ⟨Ref.refPcs.mmaPc .accCommit,
            toRegsOver [(pTripPred, .pred false), (rAccCommitMask, .bits 16 (BitVec.ofNat 64 3)),
              (pQ, b32 (q + 4)), (rFullPar, b32 (1 - fp))] regs, cf, 0, [], none⟩ :=
        runPath_rtg Cert.Paths3.path_tc_4_fall_to_tc_5_ok (by
          dsimp only [Cert.Paths3.path_tc_4_fall_to_tc_5, Cert.Paths3.path_entry_187]
          pcc_run [prod_move, BitVec.ofInt_ofNat,
            show truncBits 16 (BitVec.ofNat 64 3) = BitVec.ofNat 64 3 by decide])
      have hli' : LoopInv L ⟨.accCommit, w, q, 1 - fp, ap, cp, resp, x⟩
          ⟨Ref.refPcs.mmaPc .accCommit,
            toRegsOver [(pTripPred, .pred false), (rAccCommitMask, .bits 16 (BitVec.ofNat 64 3)),
              (pQ, b32 (q + 4)), (rFullPar, b32 (1 - fp))] regs, cf, 0, [], none⟩ :=
        ⟨regs_over_old hli.1, regs_over_old hli.2.1,
          regs_over_old hli.2.2.1, regs_over_old hli.2.2.2.1,
          regs_over_old hli.2.2.2.2.1, regs_over_old hli.2.2.2.2.2.1,
          by simp only [PTX.V5.Tactics.reduceToRegsOver],
          by have hB := hli.2.2.2.2.2.2.2.1; rw [rBBase_eq] at hB ⊢; exact regs_over_old hB,
          regs_over_old hli.2.2.2.2.2.2.2.2.1,
          regs_over_old hli.2.2.2.2.2.2.2.2.2.1,
          regs_over_old hli.2.2.2.2.2.2.2.2.2.2.1,
          regs_over_old hli.2.2.2.2.2.2.2.2.2.2.2.1,
          regs_over_old hli.2.2.2.2.2.2.2.2.2.2.2.2⟩
      refine ⟨⟨.accCommit, w, q, 1 - fp, ap, cp, resp, x⟩, _,
        by simp [next, endOfTrip, hlt], hr1.trans hr2,
        ⟨rfl, rfl, rfl, rfl, hli', regs_over_old hX,
          by simp only [PTX.V5.Tactics.reduceToRegsOver]⟩,
        ⟨hi.w, hi.q, hi.q4, by dsimp; omega, hi.ap, hi.cp, hi.x⟩⟩

private theorem step_accCommit {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .accCommit) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain ⟨-, ho⟩ := accCommit_event_v5 hpre hg rfl hat hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hX, _⟩ := hat
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hX; subst hpc hsub hacc hflt
  have hbase := hpre.sharedRange; unfold sharedBytes at hbase
  have hAP : regs Cert.Regs.reg_mbarWait_16_src0 = some (b32 ap) := hli.2.2.2.2.1
  have hCP : regs Cert.Regs.reg_mbarWait_15_src0 = some (b32 cp) := hli.2.2.2.2.2.1
  have hX' : regs Cert.Regs.reg_clc_6_dst = some (b32 x) := hX
  have h32_ne_1 : (32 = 1) = False := by decide
  have hap : ap < 2 := hi.ap; have hcp : cp < 2 := hi.cp; have hx32 : x < 2 ^ 32 := hi.x
  by_cases hx : x = Loader.none32
  · subst hx
    have hW := hli.1; simp only at hW; rw [rW_eq] at hW
    have hr1 : Relation.ReflTransGen (Tau kernel Prod L g)
        (PTX.next ⟨Cert.Shard3.pc_tc_5, regs, cf, 0, [], none⟩)
        ⟨1087, toRegsOver [(pExitCmp, .pred true), (rAccPar, b32 (1 - ap)),
          (rClcPar, b32 (1 - cp))] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_tc_5_branch_ok (by
        dsimp only [Cert.Paths3.path_tc_5_branch, Cert.Paths3.path_entry_188, PTX.next]
        conv_lhs => rw [← toRegsOver_nil_eq regs]
        pcc_run [prod_int, prod_bra, hAP, hCP, hX', h32_ne_1, BitVec.ofInt_ofNat,
          trunc32_lt (by omega : ap < 2 ^ 32), trunc32_lt (by omega : cp < 2 ^ 32),
          trunc32_lt (by decide : 1 < 2 ^ 32),
          flip_bit hap, flip_bit hcp, Loader.none32,
          show truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 4294967295 by decide,
          show truncBits 32 (BitVec.ofNat 64 4294967295) = BitVec.ofNat 64 4294967295 by decide])
    have hr2 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨1087, toRegsOver [(pExitCmp, .pred true), (rAccPar, b32 (1 - ap)),
          (rClcPar, b32 (1 - cp))] regs, cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc .exitArrive,
          toRegsOver [(pExitCmp, .pred true), (pExitPred, .pred true), (rAccPar, b32 (1 - ap)),
            (rClcPar, b32 (1 - cp))] regs, cf, 0, [], none⟩ := by
      rcases hi.w with rfl | rfl
      all_goals exact runPath_rtg Cert.Paths4.path_entry_247_ok (by
        dsimp only [Cert.Paths4.path_entry_247]
        pcc_run [prod_int, hW])
    refine ⟨⟨.exitArrive, w, q, fp, ap, cp, resp, Loader.none32⟩, _, by simp [next],
      hr1.trans hr2,
      ⟨rfl, rfl, rfl, rfl, by simp only [SiteRegs, rExitPred_eq, PTX.V5.Tactics.reduceToRegsOver]⟩,
      inv_site hi⟩
  · have hr1 : Relation.ReflTransGen (Tau kernel Prod L g)
        (PTX.next ⟨Cert.Shard3.pc_tc_5, regs, cf, 0, [], none⟩)
        ⟨616, toRegsOver [(pExitCmp, .pred false), (rAccPar, b32 (1 - ap)),
          (rClcPar, b32 (1 - cp))] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_tc_5_branch_ok (by
        dsimp only [Cert.Paths3.path_tc_5_branch, Cert.Paths3.path_entry_188, PTX.next]
        conv_lhs => rw [← toRegsOver_nil_eq regs]
        pcc_run [prod_int, prod_bra, hAP, hCP, hX', h32_ne_1, BitVec.ofInt_ofNat,
          trunc32_lt (by omega : ap < 2 ^ 32), trunc32_lt (by omega : cp < 2 ^ 32),
          trunc32_lt (by decide : 1 < 2 ^ 32),
          flip_bit hap, flip_bit hcp, trunc32_lt hx32,
          show truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 4294967295 by decide]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
          show 4294967295 % 2 ^ 64 = Loader.none32 by decide, Int.ofNat_inj,
          decide_eq_false hx]
        pcc_run [prod_bra])
    have hr2 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨616, toRegsOver [(pExitCmp, .pred false), (rAccPar, b32 (1 - ap)),
          (rClcPar, b32 (1 - cp))] regs, cf, 0, [], none⟩
        ⟨491, toRegsOver [(pExitCmp, .pred false), (rAccPar, b32 (1 - ap)),
          (rClcPar, b32 (1 - cp))] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths4.path_entry_189_ok (by
        dsimp only [Cert.Paths4.path_entry_189]
        pcc_run [prod_bra])
    have hr3 : Relation.ReflTransGen (Tau kernel Prod L g)
        ⟨491, toRegsOver [(pExitCmp, .pred false), (rAccPar, b32 (1 - ap)),
          (rClcPar, b32 (1 - cp))] regs, cf, 0, [], none⟩
        ⟨Ref.refPcs.mmaPc .clcWait,
          toRegsOver [(pExitCmp, .pred false), (rClcBar, b32 (L.sharedBase + 104)),
            (Cert.Regs.reg_mbarWait_15_src1, b32 10000000), (pClcSmem, b32 L.sharedBase),
            (rAccPar, b32 (1 - ap)), (rClcPar, b32 (1 - cp))] regs, cf, 0, [], none⟩ :=
      runPath_rtg Cert.Paths3.path_entry_144_ok (by
        dsimp only [Cert.Paths3.path_entry_144]
        pcc_run [prod_move, prod_int, Nat.add_zero, BitVec.ofInt_ofNat,
          trunc32_lt (by omega : L.sharedBase < 2 ^ 32),
          trunc32_lt (by decide : 10000000 < 2 ^ 32),
          add_b32_trunc_r (by omega : L.sharedBase + 104 < 2 ^ 32)])
    have hli' : LoopInv L ⟨.clcWait, w, q, fp, 1 - ap, 1 - cp, resp, x⟩
        ⟨Ref.refPcs.mmaPc .clcWait,
          toRegsOver [(pExitCmp, .pred false), (rClcBar, b32 (L.sharedBase + 104)),
            (Cert.Regs.reg_mbarWait_15_src1, b32 10000000), (pClcSmem, b32 L.sharedBase),
            (rAccPar, b32 (1 - ap)), (rClcPar, b32 (1 - cp))] regs, cf, 0, [], none⟩ :=
      ⟨regs_over_old hli.1, regs_over_old hli.2.1,
        regs_over_old hli.2.2.1, regs_over_old hli.2.2.2.1,
        by simp only [PTX.V5.Tactics.reduceToRegsOver],
        by simp only [PTX.V5.Tactics.reduceToRegsOver],
        regs_over_old hli.2.2.2.2.2.2.1,
        by have hB := hli.2.2.2.2.2.2.2.1; rw [rBBase_eq] at hB ⊢; exact regs_over_old hB,
        regs_over_old hli.2.2.2.2.2.2.2.2.1,
        regs_over_old hli.2.2.2.2.2.2.2.2.2.1,
        regs_over_old hli.2.2.2.2.2.2.2.2.2.2.1,
        regs_over_old hli.2.2.2.2.2.2.2.2.2.2.2.1,
        regs_over_old hli.2.2.2.2.2.2.2.2.2.2.2.2⟩
    refine ⟨⟨.clcWait, w, q, fp, 1 - ap, 1 - cp, resp, x⟩, _, by simp [next, hx],
      hr1.trans (hr2.trans hr3),
      ⟨rfl, rfl, rfl, rfl, hli',
        by simp only [rClcSmem_eq, PTX.V5.Tactics.reduceToRegsOver],
        by simp only [PTX.V5.Tactics.reduceToRegsOver]⟩,
      ⟨hi.w, hi.q, hi.q4, hi.fp, by dsimp; omega, by dsimp; omega, hi.x⟩⟩

private theorem step_exitArrive {L : Launch} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr}
    (hs : d.site = .exitArrive) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain ⟨-, ho⟩ := exitArrive_event rfl hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨hpc, hsub, hacc, hflt, hEP⟩ := hat
  dsimp only [Ref.refPcs] at hpc
  exact ⟨⟨.exitWait, w, q, fp, ap, cp, resp, x⟩, PTX.next t, by simp [next], .refl,
    ⟨by simp [PTX.next, hpc]; rfl, hsub, hacc, hflt, hEP⟩, inv_site hi⟩

private theorem step_exitWait {L : Launch} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr}
    (hs : d.site = .exitWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; simp only at hs; subst hs
  obtain ⟨-, ho⟩ := exitWait_event rfl hc hf
  obtain rfl := Option.some.inj ho
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hEP⟩ := hat
  simp only [Ref.refPcs] at hpc; simp only [SiteRegs] at hEP; simp only at hsub hacc hflt hEP
  subst hpc hsub hacc hflt
  rw [rExitPred_eq] at hEP
  have hEP' := hEP
  simp only [pExitPred, insGuard, Cert.Paths4.path_bar_21_branch, Cert.Paths4.path_entry_248,
    List.getD_cons_zero, Option.map_some, Option.getD] at hEP'
  have hrun : Relation.ReflTransGen (Tau kernel Prod L g)
      (PTX.next ⟨Cert.Shard4.pc_bar_21, regs, cf, 0, [], none⟩)
      ⟨Ref.refPcs.mmaPc .exit, regs, cf, 0, [], none⟩ :=
    runPath_rtg Cert.Paths4.path_bar_21_branch_ok (by
      dsimp only [Cert.Paths4.path_bar_21_branch, Cert.Paths4.path_entry_248, PTX.next]
      pcc_run [prod_bra, hEP'])
  exact ⟨⟨.exit, w, q, fp, ap, cp, resp, x⟩, _, by simp [next], hrun,
    ⟨rfl, rfl, rfl, rfl, trivial⟩, inv_site hi⟩

/-- Unified `SiteMachine.StepAt` step theorem for all 15 MMA sites. -/
theorem step_mma {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t u : TState} {e : Event} {ins : Instr}
    (hi : Inv d) (hq : (d.site = .ack ∨ d.site = .accWait) → d.q = 0) (hl : Lead L g d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    (next L g d e = some none ∨
      ∃ d' t', next L g d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
        AtD L g d' t' ∧ Inv d' ∧
        ((d'.site = .ack ∨ d'.site = .accWait) → d'.q = 0) ∧ Lead L g d') ∨
    (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) := by
  have wrap : (∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d') →
      (next L g d e = some none ∨
        ∃ d' t', next L g d e = some (some d') ∧
          Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
          AtD L g d' t' ∧ Inv d' ∧
          ((d'.site = .ack ∨ d'.site = .accWait) → d'.q = 0) ∧ Lead L g d') ∨
      (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) := by
    rintro ⟨d', t', hn, hr, hat', hi'⟩
    exact .inl (.inr ⟨d', t', hn, hr, hat', hi', next_qReset_inv hq hn, next_lead_inv hl hn⟩)
  cases hs : d.site with
  | elect => exact wrap (step_elect hpre hs hi hat hc hf)
  | clcWait => exact wrap (step_clcWait hpre hs hi hat hc hf)
  | clcLoad =>
    rcases step_clcLoad hs hi hat hc hf with (hnone | hcont) | hdead
    · exact .inl (.inl hnone)
    · exact wrap hcont
    · exact .inr hdead
  | clcStatus => exact wrap (step_clcStatus hs hi hat hc hf)
  | clcFirst => exact wrap (step_clcFirst hs hi hat hc hf)
  | clcFence => exact wrap (step_clcFence hpre hg hs hi hat hc hf)
  | ack => exact wrap (step_ack hpre hg hs hi hat hc hf)
  | accWait => exact wrap (step_accWait hpre hs hi (hq (.inr hs)) hat hc hf)
  | full s => exact wrap (step_full hpre s hs hi hat hc hf)
  | mma s j => exact wrap (step_mma_site hpre hg s j hs hi hat hc hf)
  | commit s => exact wrap (step_commit hpre hg s hs hi hat hc hf)
  | accCommit => exact wrap (step_accCommit hpre hg hs hi hat hc hf)
  | exitArrive => exact wrap (step_exitArrive hs hi hat hc hf)
  | exitWait => exact wrap (step_exitWait hs hi hat hc hf)
  | exit => exact (site_ret_succ (by rw [hs] at hc; exact hc) Cert.Shard4.code_exit_0
      (by rw [hs] at hf; exact hf)).elim

end
end PTX.Kernels.Fp16Gemm8192.Proof.Mma
