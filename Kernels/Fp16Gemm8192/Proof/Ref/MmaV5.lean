-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.Mma
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Objects
import Kernels.Fp16Gemm8192.Proof.Ref.ClcExitV5
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
import Kernels.Fp16Gemm8192.Proof.Support.TmaMma
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Paths3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Paths4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Lemmas.V5.Arith
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Cert.UnrollCheck
import Lemmas.V5.SiteStep.Mem
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tma
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.Step.Combinators
import Tactics.PccClose

public section

/-! # Pure-PCC v5.3 MMA thread refinement: 15 site events, `tmpl_ok`, and `step_mma` over
`Cert.Shard3/Paths3/Shard4/Paths4/Regs` via `ClcExitV5`, `UnrollSpec`, and `pcc_unroll_run`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Mma
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open Cert.Paths3 Cert.Shard3

noncomputable section
set_option maxRecDepth 2048

/-! ## 1. Arithmetic & frame helpers -/
local macro "pcc_prod" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| pcc_unroll_run [Assumptions.idealArith, Assumptions.clusterMbar, Assumptions.pollAgree,
    Assumption.clusterScopeMbarAt, Assumption.pollAgreeAt, $ts,*])
local macro "pf" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| pcc_frame [$ts,*])
local macro "pp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| pcc_post [$ts,*])
local macro "run_path" "[" ds:Lean.Parser.Tactic.simpLemma,* "]"
    "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (apply Exists.intro; constructor
             dsimp only [List.cons_append, List.nil_append, $ds,*]; pcc_prod [$ts,*]))
private abbrev appT := @Step.checkCodeTable_append
private abbrev t32 := @trunc32_ofNat_lt
private theorem shb {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    L.sharedBase + 230400 ≤ 2 ^ 18 ∧ L.sharedBase % 1024 = 0 :=
  ⟨by have h := hpre.sharedRange; unfold sharedBytes at h; exact h, hpre.sharedAlignment⟩
private theorem flip_bit {x : Nat} (hx : x < 2) :
    BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 (1 - x) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> decide
private theorem desc_and_nat {sb off : Nat} (hsb : sb % 1024 = 0) (hoff : off % 1024 = 0)
    (hsum : sb + off < 2 ^ 18) : ((sb + off) / 16) &&& 16320 = (sb + off) / 16 := by
  obtain ⟨m, hm⟩ : ∃ m, (sb + off) / 16 = 64 * m := ⟨(sb + off) / 1024, by omega⟩
  rw [hm, show 64 * m = m <<< 6 by rw [Nat.shiftLeft_eq]; omega,
    show (16320 : Nat) = 255 <<< 6 by decide, ← Nat.shiftLeft_and_distrib, Nat.shiftLeft_eq,
    Nat.and_two_pow_sub_one_eq_mod m 8, Nat.mod_eq_of_lt (by omega : m < 2 ^ 8)]; omega
private theorem desc_or_nat {u : Nat} (hu : u < 2 ^ 16) : u ||| descC = descC + u := by
  have hdiv : descC = (descC / 2 ^ 16) * 2 ^ 16 := (by decide); apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, hdiv, Nat.mul_comm (descC / 2 ^ 16), Nat.testBit_two_pow_mul_add _ hu,
    Nat.testBit_two_pow_mul]
  by_cases hi : i < 16
  · simp [hi, show ¬ 16 ≤ i by omega]
  · have hlt : u < 2 ^ i := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hi, show 16 ≤ i by omega, Nat.testBit_lt_two_pow hlt]
private theorem inv_site {d d' : D} (h : Inv d) (hw : d'.w = d.w := by rfl)
    (hq : d'.q = d.q := by rfl) (hfp : d'.fp = d.fp := by rfl) (hap : d'.ap = d.ap := by rfl)
    (hcp : d'.cp = d.cp := by rfl) (hx : d'.x = d.x := by rfl) : Inv d' :=
  ⟨hw ▸ h.w, hq ▸ h.q, hq ▸ h.q4, hfp ▸ h.fp, hap ▸ h.ap, hcp ▸ h.cp, hx ▸ h.x⟩
private theorem fin123 {s : Fin 4} (h : 0 < s.val) : s ∈ ([1, 2, 3] : List (Fin 4)) := by
  match s with | ⟨0, _⟩ => simp at h | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp
private def loopUpdRegs : List Nat :=
  [rW, rAccBar, rAccCommitBar, rTmemD, rBBase, mmaA 0 0, mmaB 0 0, mmaA 0 1, mmaB 0 1, mmaA 0 2]
private def loopInvRegs : List Nat := rAccPar :: rClcPar :: rFullPar :: loopUpdRegs
private def loopPreserved : List Nat :=
  loopInvRegs ++ [rClcX, rQ, rLoopSmem, rIdesc, rMask0, rAccFlag, rCommitMask]
local macro "gu" : tactic => `(tactic| simp [loopUpdRegs])
local macro "lp" : tactic => `(tactic| simp [loopPreserved])
local macro "lpI" : tactic => `(tactic| simp [loopPreserved, loopInvRegs, loopUpdRegs])
private theorem loopInv_upd {L : Launch} {d d' : D} {t t' : TState} (h : LoopInv L d t)
    (hw : d'.w = d.w := by rfl) (h5 : t'.regs rAccPar = some (b32 d'.ap))
    (h6 : t'.regs rClcPar = some (b32 d'.cp)) (h7 : t'.regs rFullPar = some (b32 d'.fp))
    (hr : ∀ r ∈ loopUpdRegs, t'.regs r = t.regs r) : LoopInv L d' t' := by
  have g := fun r (hm : r ∈ loopUpdRegs) => hr r hm
  exact ⟨hw ▸ (g _ (by gu)).trans h.1, hw ▸ (g _ (by gu)).trans h.2.1,
    hw ▸ (g _ (by gu)).trans h.2.2.1, hw ▸ (g _ (by gu)).trans h.2.2.2.1, h5, h6, h7,
    (g _ (by gu)).trans h.2.2.2.2.2.2.2.1, hw ▸ (g _ (by gu)).trans h.2.2.2.2.2.2.2.2.1,
    (g _ (by gu)).trans h.2.2.2.2.2.2.2.2.2.1, hw ▸ (g _ (by gu)).trans h.2.2.2.2.2.2.2.2.2.2.1,
    (g _ (by gu)).trans h.2.2.2.2.2.2.2.2.2.2.2.1,
    hw ▸ (g _ (by gu)).trans h.2.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem loopInv_mono {L : Launch} {d d' : D} {t t' : TState} (h : LoopInv L d t)
    (hw : d'.w = d.w := by rfl) (hap : d'.ap = d.ap := by rfl) (hcp : d'.cp = d.cp := by rfl)
    (hfp : d'.fp = d.fp := by rfl) (hr : ∀ r ∈ loopInvRegs, t'.regs r = t.regs r) :
    LoopInv L d' t' :=
  loopInv_upd h hw (hap ▸ (hr _ (by simp [loopInvRegs])).trans h.2.2.2.2.1)
    (hcp ▸ (hr _ (by simp [loopInvRegs])).trans h.2.2.2.2.2.1)
    (hfp ▸ (hr _ (by simp [loopInvRegs])).trans h.2.2.2.2.2.2.1)
    fun r hm => hr r (by simp [loopInvRegs, hm])
private theorem loopInv_over {L : Launch} {d d' : D} {pc pc' sub : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : LoopInv L d ⟨pc, regs, cf, sub, acc, none⟩) (hw : d'.w = d.w := by rfl)
    (hap : d'.ap = d.ap := by rfl) (hcp : d'.cp = d.cp := by rfl) (hfp : d'.fp = d.fp := by rfl)
    (hf : loopInvRegs.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide) :
    LoopInv L d' ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ :=
  loopInv_mono h hw hap hcp hfp fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)
private theorem loopInv_over_upd {L : Launch} {d d' : D} {pc pc' sub : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {acc : List Value} {m : List (Nat × Value)}
    (h : LoopInv L d ⟨pc, regs, cf, sub, acc, none⟩) (hw : d'.w = d.w := by rfl)
    (h5 : toRegsOver m regs rAccPar = some (b32 d'.ap))
    (h6 : toRegsOver m regs rClcPar = some (b32 d'.cp))
    (h7 : toRegsOver m regs rFullPar = some (b32 d'.fp))
    (hf : loopUpdRegs.all (freshFrom (m.map Prod.fst)) = true := by
      simp only [List.map_cons, List.map_nil]; decide) :
    LoopInv L d' ⟨pc', toRegsOver m regs, cf, sub, acc, none⟩ :=
  loopInv_upd h hw h5 h6 h7 fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)
private theorem nxo {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    (hf : t.fault = none) : execPath Prod L g path (PTX.next t) =
      execPath Prod L g path ⟨t.pc + 1, toRegsOver [] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf; rfl
private theorem nxs {L : Launch} {g r : Nat} {v : Value}
    {path : List (Nat × Instr)} {t : TState} (hf : t.fault = none) :
    execPath Prod L g path (PTX.next (setReg t r v)) = execPath Prod L g path
      ⟨t.pc + 1, toRegsOver [(r, v)] t.regs, t.cf, t.sub, t.acc, none⟩ := by
  congr 1; cases t; cases hf; simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver_cons, Function.update]
  · simp [toRegsOver_cons, toRegsOver_nil, Function.update, hk, beq_false_of_ne hk]

/-! ## 2. `Fin`-indexed `UnrollSpec` tables & O(1) certificates (zero `fin_cases`) -/
private abbrev iAdd64 (d : Nat) (s1 s2 : Opnd) : Instr :=
  ⟨none, .int ⟨.add, .int .s 64, false, [some d], [s1, s2]⟩⟩
private abbrev iAdd32 (d : Nat) (s1 s2 : Opnd) : Instr :=
  ⟨none, .int ⟨.add, .int .s 32, false, [some d], [s1, s2]⟩⟩
private abbrev iSetpNe (d : Nat) (s1 : Opnd) : Instr :=
  ⟨none, .int ⟨.setp .ne none, .int .b 32, false, [some d], [s1, .imm 0]⟩⟩
private theorem chkS3 {α : Type} {sp : UnrollSpec α}
    (h : extractAt Cert.Shard3.basePc shardCode (sp.allEntries.map Prod.fst) = sp.allEntries) :
    checkUnrollCode kernel sp :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := sp.allEntries.map Prod.fst) h
private def fullPred : Fin 4 → Nat
  | ⟨0, _⟩ => Cert.Regs.reg_mbarWait_17_dst | ⟨1, _⟩ => Cert.Regs.reg_mbarWait_18_dst
  | ⟨2, _⟩ => Cert.Regs.reg_mbarWait_19_dst | ⟨3, _⟩ => Cert.Regs.reg_mbarWait_20_dst
private def fullSiteSpec : UnrollSpec (Fin 4) := ⟨fun s => [(Ref.refPcs.mmaPc (.full s),
    ⟨none, .mbarWait (fullPred s) (fullAddr s) 0 (.reg rFullPar) true .cta⟩)], List.finRange 4⟩
private theorem fullSiteSpec_ok : checkUnrollCode kernel fullSiteSpec := chkS3 (by kernel_rfl)
theorem code_full_site (s : Fin 4) : ∃ pred, kernel.code[Ref.refPcs.mmaPc (.full s)]? =
      some ⟨none, .mbarWait pred (fullAddr s) 0 (.reg rFullPar) true .cta⟩ :=
  ⟨fullPred s, unroll_code fullSiteSpec_ok (List.mem_finRange s) (List.mem_singleton.mpr rfl)⟩
private def fullFailSpec : UnrollSpec (Fin 4) := ⟨fun s => let pc := Ref.refPcs.mmaPc (.full s)
    [(pc + 1, ⟨some (fullPred s, false), .bra (pc + 3) true⟩), (pc + 2, ⟨none, .bra pc true⟩)],
   List.finRange 4⟩
private theorem fullFailSpec_ok : checkUnrollCode kernel fullFailSpec := chkS3 (by kernel_rfl)
private def fullSuccSpec : UnrollSpec (Fin 4) := ⟨fun s => let pc := Ref.refPcs.mmaPc (.full s)
    [(pc + 1, ⟨some (fullPred s, false), .bra (pc + 3) true⟩),
     (pc + 3, iAdd64 (mmaA s 0) (.reg (mmaA 0 0)) (.imm (2048 * s.val : Int))),
     (pc + 4, iAdd64 (mmaB s 0) (.reg rBBase) (.imm ((descC + 1024 * s.val : Nat) : Int))),
     (pc + 5, iSetpNe (mmaEn s 0) (.reg rAccFlag))], [1, 2, 3]⟩
private theorem fullSuccSpec_ok : checkUnrollCode kernel fullSuccSpec := chkS3 (by kernel_rfl)
private theorem fullPred_disj : DisjointTable (fun s : Fin 4 => [fullPred s])
    (fun s => fullAddr s :: loopPreserved) := by decide +kernel
private theorem fullSucc_chk : checkList ([1, 2, 3] : List (Fin 4)) (fun s =>
    loopPreserved.all (freshFrom [mmaEn s 0, mmaB s 0, mmaA s 0, fullPred s]) &&
    mmaA s 0 != mmaB s 0 && mmaA s 0 != mmaEn s 0 && mmaB s 0 != mmaEn s 0 &&
    Ref.refPcs.mmaPc (.full s) + 6 == Ref.refPcs.mmaPc (.mma s 0)) = true := by decide +kernel
private def mmaPairs : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap fun s => (List.finRange 4).map fun j => (s, j)
private def mmaSiteSpec : UnrollSpec (Fin 4 × Fin 4) :=
  ⟨fun p => [(Ref.refPcs.mmaPc (.mma p.1 p.2), ⟨none, .tcMma (.dense .two false .f16 rTmemD
    (.smem (.reg (mmaA p.1 p.2))) (.reg (mmaB p.1 p.2)) (.reg rIdesc)
    (List.replicate 8 (.reg rMask0)) (.reg (mmaEn p.1 p.2)))⟩)], mmaPairs⟩
private theorem mmaSiteSpec_ok : checkUnrollCode kernel mmaSiteSpec := chkS3 (by kernel_rfl)
theorem code_mma_site (s j : Fin 4) : kernel.code[Ref.refPcs.mmaPc (.mma s j)]? =
      some ⟨none, .tcMma (.dense .two false .f16 rTmemD (.smem (.reg (mmaA s j)))
        (.reg (mmaB s j)) (.reg rIdesc) (List.replicate 8 (.reg rMask0)) (.reg (mmaEn s j)))⟩ :=
  unroll_code mmaSiteSpec_ok (r := (s, j)) (List.mem_flatMap.mpr
    ⟨s, List.mem_finRange s, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩)
    (List.mem_singleton.mpr rfl)
private def mmaNextPairs : List (Fin 4 × Fin 3) :=
  [(0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
private def mmaNextSpec : UnrollSpec (Fin 4 × Fin 3) :=
  ⟨fun p => let j1 : Fin 4 := ⟨p.2.val + 1, by omega⟩
    let pc := Ref.refPcs.mmaPc (.mma p.1 ⟨p.2.val, by omega⟩)
    [(pc + 1, iAdd64 (mmaA p.1 j1) (.reg (mmaA 0 0))
       (.imm ((2048 * p.1.val + 2 * (p.2.val + 1) : Nat) : Int))),
     (pc + 2, iAdd64 (mmaB p.1 j1) (.reg rBBase)
       (.imm ((descC + 1024 * p.1.val + 2 * (p.2.val + 1) : Nat) : Int))),
     (pc + 3, iSetpNe (mmaEn p.1 j1) (.reg rAccFlag))], mmaNextPairs⟩
private theorem mmaNextSpec_ok : checkUnrollCode kernel mmaNextSpec := chkS3 (by kernel_rfl)
private theorem mmaNext_chk : checkList mmaNextPairs (fun p =>
    let j1 : Fin 4 := ⟨p.2.val + 1, by omega⟩
    loopPreserved.all (freshFrom [mmaEn p.1 j1, mmaB p.1 j1, mmaA p.1 j1]) &&
    mmaA p.1 j1 != mmaB p.1 j1 && mmaA p.1 j1 != mmaEn p.1 j1 && mmaB p.1 j1 != mmaEn p.1 j1 &&
    Ref.refPcs.mmaPc (.mma p.1 ⟨p.2.val, by omega⟩) + 4 == Ref.refPcs.mmaPc (.mma p.1 j1))
    = true := by decide +kernel
private def commitSiteSpec : UnrollSpec (Fin 4) := ⟨fun s => [(Ref.refPcs.mmaPc (.commit s),
    ⟨none, .tcCommit .two (commitAddr s) 0 (some (.reg rCommitMask))⟩)], List.finRange 4⟩
private theorem commitSiteSpec_ok : checkUnrollCode kernel commitSiteSpec := chkS3 (by kernel_rfl)
theorem code_commit_site (s : Fin 4) : kernel.code[Ref.refPcs.mmaPc (.commit s)]? =
      some ⟨none, .tcCommit .two (commitAddr s) 0 (some (.reg rCommitMask))⟩ :=
  unroll_code commitSiteSpec_ok (List.mem_finRange s) (List.mem_singleton.mpr rfl)
private def mmaCommitSpec : UnrollSpec (Fin 4) := ⟨fun s => [(Ref.refPcs.mmaPc (.mma s 3) + 1,
    iAdd32 (commitAddr s) (.reg rLoopSmem) (.imm ((40 + 8 * s.val : Nat) : Int)))], [1, 2, 3]⟩
private theorem mmaCommitSpec_ok : checkUnrollCode kernel mmaCommitSpec := chkS3 (by kernel_rfl)
private theorem mmaCommit_chk : checkList ([1, 2, 3] : List (Fin 4)) (fun s =>
    Ref.refPcs.mmaPc (.mma s 3) + 2 == Ref.refPcs.mmaPc (.commit s) &&
    loopPreserved.all (freshFrom [commitAddr s])) = true := by decide +kernel
private def commitNextSpec : UnrollSpec (Fin 3) :=
  ⟨fun s => [(Ref.refPcs.mmaPc (.commit ⟨s.val, by omega⟩) + 1,
    iAdd32 (fullAddr ⟨s.val + 1, by omega⟩) (.reg rLoopSmem)
      (.imm ((16 + 8 * s.val : Nat) : Int)))], List.finRange 3⟩
private theorem commitNextSpec_ok : checkUnrollCode kernel commitNextSpec := chkS3 (by kernel_rfl)
private theorem commitNext_chk : checkList (List.finRange 3) (fun s =>
    Ref.refPcs.mmaPc (.commit ⟨s.val, by omega⟩) + 2 ==
      Ref.refPcs.mmaPc (.full ⟨s.val + 1, by omega⟩) &&
    loopPreserved.all (freshFrom [fullAddr ⟨s.val + 1, by omega⟩])) = true := by decide +kernel

/-! ## 3. Event specifications & no-UB (`tmpl_ok`) for all 15 MMA sites -/
@[expose] def commitSpec (L : Launch) (g : Nat) (s : Fin 4) : TcCommit.Spec :=
  ⟨.two, ⟨.shared, g / L.block, L.sharedBase + 40 + 8 * s.val⟩, 3, (g / L.block) / 2 * 2, 2⟩
@[expose] def accSpec (L : Launch) (g w : Nat) : TcCommit.Spec :=
  ⟨.two, ⟨.shared, g / L.block, L.sharedBase + 8 * (w % 2) + 72⟩, 3, (g / L.block) / 2 * 2, 2⟩
@[expose] def QueryResp (d : D) : Prop := (d.site = .clcStatus → ∃ r, d.resp = .clc r) ∧
  (d.site = .clcFirst → ∃ r, d.resp = .clc r ∧ r.firstCta.isSome)

section Events
variable {L : Launch} {g : Nat} {d : D} {t : TState} {o : Option TState} {e : Event} {ins : Instr}

theorem elect_event (hs : d.site = .elect) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ inst leader, e = ⟨Ref.refPcs.mmaPc d.site, .elect (2 ^ 32 - 1) inst leader⟩ := by
  cases d; simp only at hs; subst hs
  obtain ⟨i, l, he, -⟩ := ClcExitV5.elect_full hat.2.2.2.2.2.2 hc code_elect_3 hf; exact ⟨i, l, he⟩
theorem clcWait_event_v5 {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hs : d.site = .clcWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ d.cp ok true sc⟩ := by
  cases d; simp only at hs; subst hs
  obtain ⟨ok, sc, he, -⟩ := ClcExitV5.poll hpre hi.cp hat.2.2.2.2.2.2
    hat.2.2.2.2.1.2.2.2.2.2.1 hc code_mbarWait_15 hf; exact ⟨ok, sc, he⟩
theorem clcWait_event_v5_raw {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hs : d.site = .clcWait) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ p ok sc, p % 2 = d.cp % 2 ∧ e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 104⟩ p ok true sc⟩ := by
  cases d with | mk _ _ _ _ _ cp _ _ =>
  simp only at hs; subst hs; obtain ⟨hbase, hal⟩ := shb hpre
  obtain ⟨ok, sc, he, -⟩ := site_mbar_wait_at hc code_mbarWait_15
    (mbarLoc_b32 hat.2.2.2.2.2.2 (by omega) (by omega))
    (by simp [readBits, readReg, hat.2.2.2.2.1.2.2.2.2.2.1, b32, bind, Except.bind, pure,
      Except.pure] : readBits L g t 32 (.reg rClcPar) = .ok (truncBits 32 (BitVec.ofNat 64 cp))) hf
  exact ⟨_, ok, sc, by simp only [truncBits_toNat, BitVec.toNat_ofNat]; omega, he⟩
theorem clcLoad_event {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (hs : d.site = .clcLoad)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ a bs, e.kind = .rd a bs ∧ a.loc = ⟨.shared, g / L.block, L.sharedBase + 144⟩ ∧
      a.size = 16 := by
  cases d; simp only at hs; subst hs
  rw [ClcExitV5.load_template (g := g) hpre hat.2.2.2.2.2.2 hat.2.1 hc
    code_load_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl] at hf
  obtain ⟨bs, -, rfl, -⟩ := hf; exact ⟨_, bs, rfl, rfl, rfl⟩
theorem clcStatus_event {rr : ClcResponse} (hs : d.site = .clcStatus) (hr : d.resp = .clc rr)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .clcQuery .isCanceled rr⟩ := by
  cases d; simp only at hs hr; subst hs hr
  exact (ClcExitV5.status hat.2.2.2.2.2.2 hc code_clc_5 hf).1
theorem clcFirst_event {rr : ClcResponse} {c : BitVec 32 × BitVec 32 × BitVec 32}
    (hs : d.site = .clcFirst) (hr : d.resp = .clc rr) (hc' : rr.firstCta = some c)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .clcQuery (.first .x) rr⟩ := by
  cases d; simp only at hs hr; subst hs hr
  exact (ClcExitV5.firstX hat.2.2.2.2.2.2.1 hc' hc code_clc_6 hf).1
theorem clcFence_event (hs : d.site = .clcFence)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .fenceProxy (.async (some (.shared .cta))) none⟩ ∧
      o = some (PTX.next t) := by
  cases d; simp only at hs; subst hs; exact ClcExitV5.fence hc code_fence_4 hf
theorem ack_event {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .arrive ⟨.shared, 2 * (g / L.block / 2), L.sharedBase + 128⟩ 0 1 true sc⟩ ∧
      o = some (PTX.next t) := by
  cases d; simp only at hs; subst hs; obtain ⟨hbase, hal⟩ := shb hpre; have hcta := cta_lt hpre hg
  have hm := mbarClusterLoc_ptr (base := Cert.Regs.reg_mbarArrive_11_addr)
    hat.2.2.2.2.2.2.2.1 hg (by rw [hpre.grid] at hcta ⊢; omega)
    (by simp only [clusterOfCta_eq hpre]; omega) (by omega) (by omega)
  exact site_mbar_arrive_at hc code_mbarArrive_11 (by simpa using hm)
    (readBits_imm (n := 0) (by decide)) (readBits_imm (n := 1) (by decide)) hf
private theorem accWait_fire {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hs : d.site = .accWait) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 8 * (d.w % 2) + 88⟩ d.ap ok true sc⟩ ∧
      o = some (PTX.next (setReg t Cert.Regs.reg_mbarWait_16_dst (.pred ok))) := by
  cases d with | mk _ w _ _ ap _ _ _ =>
  simp only at hs; subst hs; obtain ⟨hbase, hal⟩ := shb hpre; have hap := hi.ap
  have hw2 : w % 2 < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨ok, sc, he, ho⟩ := site_mbar_wait_at hc code_mbarWait_16
    (mbarLoc_b32 hat.2.2.2.2.1.2.1 (by omega) (by omega))
    (readBits_b32 hat.2.2.2.2.1.2.2.2.2.1 (by omega)) hf
  exact ⟨ok, sc, by rw [he, toNat_ofNat_of_lt (by omega), Nat.mod_eq_of_lt hap], ho⟩
theorem accWait_event_v5 {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (hs : d.site = .accWait)
    (hi : Inv d) (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 8 * (d.w % 2) + 88⟩ d.ap ok true sc⟩ :=
  let ⟨ok, sc, he, _⟩ := accWait_fire hpre hs hi hat hc hf; ⟨ok, sc, he⟩
private theorem full_fire {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (s : Fin 4)
    (hs : d.site = .full s) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ d.fp ok true sc⟩ ∧
      o = some (PTX.next (setReg t (fullPred s) (.pred ok))) := by
  cases d with | mk _ _ _ fp _ _ _ _ =>
  simp only at hs; subst hs; obtain ⟨hbase, hal⟩ := shb hpre; have hfp := hi.fp; have hs4 := s.isLt
  obtain ⟨ok, sc, he, ho⟩ := site_mbar_wait_at hc
    (unroll_code fullSiteSpec_ok (List.mem_finRange s) (List.mem_singleton.mpr rfl))
    (mbarLoc_b32 hat.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
    (readBits_b32 hat.2.2.2.2.1.2.2.2.2.2.2.1 (by omega)) hf
  exact ⟨ok, sc, by rw [he, toNat_ofNat_of_lt (by omega), Nat.mod_eq_of_lt hfp], ho⟩
theorem full_event_v5 {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (s : Fin 4)
    (hs : d.site = .full s) (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
        .wait ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ d.fp ok true sc⟩ :=
  let ⟨ok, sc, he, _⟩ := full_fire hpre s hs hi hat hc hf; ⟨ok, sc, he⟩
theorem full_wait_event_v5 {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (s : Fin 4)
    (hs : d.site = .full s) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok sc, e = ⟨Ref.refPcs.mmaPc d.site,
      .wait ⟨.shared, g / L.block, L.sharedBase + 8 + 8 * s.val⟩ (d.fp % 2) ok true sc⟩ := by
  cases d with | mk _ _ _ fp _ _ _ _ =>
  simp only at hs; subst hs; obtain ⟨hbase, hal⟩ := shb hpre; have hs4 := s.isLt
  obtain ⟨ok, sc, he, -⟩ := site_mbar_wait_at hc
    (unroll_code fullSiteSpec_ok (List.mem_finRange s) (List.mem_singleton.mpr rfl))
    (mbarLoc_b32 hat.2.2.2.2.2.2.2.2.1 (by omega) (by omega))
    (by simp [readBits, readReg, hat.2.2.2.2.1.2.2.2.2.2.2.1, b32, bind, Except.bind, pure,
      Except.pure] : readBits L g t 32 (.reg rFullPar) = .ok (truncBits 32 (BitVec.ofNat 64 fp))) hf
  exact ⟨ok, sc, by rw [he]; congr 2; simp only [truncBits_toNat, BitVec.toNat_ofNat]; omega⟩
private theorem mma_event {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (hg : g < L.threads)
    (s j : Fin 4) (hs : d.site = .mma s j) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .tc (.mma (256 * (d.w % 2))
      (InputRing.mmaSpec L (g / L.block) d.w s.val j.val) (accumulates d.q s.val j.val)
      (List.replicate 8 0))⟩ ∧ o = some (PTX.next t) := by
  cases d with | mk _ w _ _ _ _ _ _ =>
  simp only at hs; subst hs; obtain ⟨hbase, hal⟩ := shb hpre
  obtain ⟨-, -, -, -, hli, _, _, _, hI, hZ, hA, hB, hP, _, _⟩ := hat
  have hw2 : w % 2 < 2 := Nat.mod_lt _ (by decide); have := s.isLt; have := j.isLt
  have hA' : t.regs (mmaA s j) = some (b64 (descC +
      (L.sharedBase + InputRing.stageOff s.val (w % 2)) / 16 + 2 * j.val)) := by
    simp only at hA; rw [hA]; congr 3; unfold aDesc InputRing.stageOff; split_ifs <;> omega
  have hB' : t.regs (mmaB s j) = some (b64 (descC +
      (L.sharedBase + InputRing.stageOff s.val 2) / 16 + 2 * j.val)) := by
    rw [hB]; congr 3; unfold bBase InputRing.stageOff; simp only [↓reduceIte]; omega
  have hst : ∀ k < 3, (L.sharedBase + InputRing.stageOff s.val k) / 16 + 2 * j.val < 32768 ∧
      16 * ((L.sharedBase + InputRing.stageOff s.val k) / 16) =
        L.sharedBase + InputRing.stageOff s.val k := fun k hk => by
    unfold InputRing.stageOff; split_ifs <;> omega
  have hmask : (List.replicate 8 (.reg rMask0)).mapM (readBits L g t 32) =
      .ok (List.replicate 8 (BitVec.ofNat 64 0)) := by
    simp [List.replicate, List.mapM_cons, readBits_b32 hZ (by decide)]; rfl
  have hmo : ∀ da db, TcMma.makeOperands L (g / L.block) InputRing.mmaDescriptor da db =
      some ⟨InputRing.mmaDescriptor, da, db,
        g / L.block / 2 * 2, g / L.block / 2 * 2 + 1, none, {}⟩ := fun da db => by
    simp [TcMma.makeOperands, Launch.ctaGroup, Launch.ctaGroupRanks, InputRing.mmaDescriptor,
      CtaGroup.size, rankOfCta_eq hpre, List.range_succ, peerCta_eq hpre (cta_lt hpre hg)]
  obtain ⟨h1, h1'⟩ := hst (w % 2) (by omega); obtain ⟨h2, h2'⟩ := hst 2 (by decide)
  obtain ⟨he, ho⟩ := site_tc_mma hc (code_mma_site s j) hg hli.2.2.2.1 (by omega)
    hA' (by unfold descC; omega) hB' (by unfold descC; omega) hI (by decide) hmask rfl hP
    (production_descriptor h1 rfl) (production_descriptor h2 rfl) rfl (hmo _ _) hf
  exact ⟨by simpa [InputRing.mmaSpec, h1', h2'] using he, ho⟩
private theorem commit_resolve_ok {P : Params} {mem0 : Mem0} {a : Nat}
    (hpre : Pre P L mem0) (hg : g < L.threads) :
    TcCommit.resolve L .two (g / L.block) ⟨.shared, g / L.block, a⟩
      (BitVec.ofNat 16 (truncBits 16 (BitVec.ofNat 64 3)).toNat) =
      some ⟨.two, ⟨.shared, g / L.block, a⟩, 3, (g / L.block) / 2 * 2, 2⟩ := by
  simp [TcCommit.resolve, clusterOfCta_eq hpre, clusterStart_eq hpre, clusterSizeOf_eq hpre,
    Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, cta_lt hpre hg, truncBits]
theorem commit_event_v5 {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (hg : g < L.threads)
    (s : Fin 4) (hs : d.site = .commit s) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .tc (.commit (commitSpec L g s))⟩ ∧ o = some (PTX.next t) := by
  cases d; simp only at hs; subst hs; obtain ⟨hbase, hal⟩ := shb hpre; have hs4 := s.isLt
  obtain ⟨-, -, -, -, _, _, _, _, _, _, _, hmask, haddr⟩ := hat
  exact site_tc_commit_mask hc (code_commit_site s) hg
    (mbarClusterLoc_b32 haddr (by omega) (by omega))
    (by simp [readBits, readReg, hmask, bind, Except.bind, pure, Except.pure])
    (commit_resolve_ok hpre hg) hf
theorem accCommit_event_v5 {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .accCommit) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .tc (.commit (accSpec L g d.w))⟩ ∧ o = some (PTX.next t) := by
  cases d with | mk _ w _ _ _ _ _ _ =>
  simp only at hs; subst hs; obtain ⟨hbase, hal⟩ := shb hpre
  have hw2 : w % 2 < 2 := Nat.mod_lt _ (by decide); obtain ⟨-, -, -, -, hli, _, hmask⟩ := hat
  exact site_tc_commit_mask hc code_tc_5 hg (mbarClusterLoc_b32 hli.2.2.1 (by omega) (by omega))
    (by simp [readBits, readReg, show t.regs 45 = some _ from hmask,
      bind, Except.bind, pure, Except.pure]) (commit_resolve_ok hpre hg) hf
theorem exitArrive_event (hs : d.site = .exitArrive)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .cluster (.arrive true true)⟩ ∧ o = some (PTX.next t) := by
  cases d; simp only at hs; subst hs; exact ClcExitV5.exit_arrive hc hf
theorem exitWait_event (hs : d.site = .exitWait)
    (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .cluster (.wait true)⟩ ∧ o = some (PTX.next t) := by
  cases d; simp only at hs; subst hs; exact ClcExitV5.exit_wait hc hf
theorem exit_event (hs : d.site = .exit) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    e = ⟨Ref.refPcs.mmaPc d.site, .exit⟩ ∧ o = none := by
  cases d; simp only at hs; subst hs; exact ClcExitV5.exit_event hc hf
theorem tmpl_ok {P : Params} {mem0 : Mem0} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hi : Inv d) (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hq : QueryResp d) (f : Fault) : eventTmpl Prod L g t ins.op ≠ .ub f := by
  intro hub; have hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op)
      ⟨Ref.refPcs.mmaPc d.site, .ub f⟩ none := by rw [hub]; exact ⟨rfl, rfl⟩
  cases d with | mk site _ _ _ _ _ _ _ => cases site with
  | elect => obtain ⟨_, _, he⟩ := elect_event rfl hat hc hf; cases he
  | clcWait => obtain ⟨_, _, he⟩ := clcWait_event_v5 hpre rfl hi hat hc hf; cases he
  | clcLoad => obtain ⟨_, _, he, -⟩ := clcLoad_event hpre rfl hat hc hf; cases he
  | clcStatus =>
    obtain ⟨_, hr⟩ := hq.1 rfl; exact absurd (clcStatus_event rfl hr hat hc hf) (by simp)
  | clcFirst =>
    obtain ⟨_, hr, hs⟩ := hq.2 rfl; obtain ⟨_, hc'⟩ := Option.isSome_iff_exists.mp hs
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
end Events

/-! ## 4. Per-site step lemmas & unified `step_mma` -/
private abbrev MmaStep (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) : Prop :=
  ∃ d' t', next L g d e = some (some d') ∧
    Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d'
private theorem b64_eq {a b : Nat} (h : a = b) :
    some (Value.bits 64 (BitVec.ofNat 64 a)) = some (Value.bits 64 (BitVec.ofNat 64 b)) :=
  congrArg (fun n => some (Value.bits 64 (BitVec.ofNat 64 n))) h
private theorem mkStep {L : Launch} {g : Nat} {d d' : D} {e : Event} {u : TState}
    {path : List (Nat × Instr)} (hn : next L g d e = some (some d'))
    (ht : checkCodeTable kernel path) (hi' : Inv d')
    (h : ∃ t', execPath Prod L g path u = some t' ∧ AtD L g d' t') : MmaStep L g d e u :=
  let ⟨t', hx, ha⟩ := h; ⟨d', t', hn, run_rtg (runPath_generic ht hx), ha, hi'⟩
private theorem next_lead_inv {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hl : Lead L g d) (hn : next L g d e = some (some d')) : Lead L g d' := by
  cases d; rcases hl with hs | hs | hs | h0
  · simp only at hs; subst hs; simp only [next, Option.some.injEq] at hn; subst hn
    exact .inr (.inl rfl)
  · simp only at hs; subst hs; simp only [next, Option.some.injEq] at hn; subst hn
    exact .inr (.inr (.inl rfl))
  · simp only at hs; subst hs; simp [next] at hn
  · exact .inr (.inr (.inr h0))
private theorem next_qReset_inv {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (hq : (d.site = .ack ∨ d.site = .accWait) → d.q = 0) (hn : next L g d e = some (some d')) :
    (d'.site = .ack ∨ d'.site = .accWait) → d'.q = 0 := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d; cases site <;> simp only [next, endOfTrip] at hn
  all_goals (repeat' (split at hn))
  all_goals (try simp only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try (obtain ⟨_, -, rfl⟩ := hn))
  all_goals simp_all

section StepHelpers
variable {P : Params} {L : Launch} {mem0 : Mem0} {g w q fp ap cp x : Nat}
  {resp : Value} {t u : TState} {e : Event} {ins : Instr}

private theorem exec_elect_split {v mid : TState}
    (h₁ : execPath Prod L g (path_elect_3_branch ++ path_entry_143.take 11) t = some mid)
    (h₂ : execPath Prod L g (path_entry_143.drop 11 ++ path_entry_144) mid = some v) :
    execPath Prod L g (path_elect_3_branch ++ (path_entry_143 ++ path_entry_144)) t = some v := by
  have hp : (path_elect_3_branch ++ path_entry_143.take 11) ++
      (path_entry_143.drop 11 ++ path_entry_144) =
      path_elect_3_branch ++ (path_entry_143 ++ path_entry_144) := by
    rw [List.append_assoc, ← List.append_assoc _ _ path_entry_144, List.take_append_drop]
  rw [← hp, execPath_append, h₁]
  exact h₂

-- The first eleven instructions of entry 143 initialize the shared-memory descriptors.
private theorem elect_descriptors (hpre : Pre P L mem0) :
    ∃ regs cf, execPath Prod L g (path_elect_3_branch ++ path_entry_143.take 11)
        ⟨460, toRegsOver [(Cert.Regs.reg_elect_3_dst, .pred true)] t.regs, t.cf, 0, [], none⟩ =
      some ⟨474, regs, cf, 0, [], none⟩ ∧
      regs 48 = t.regs 48 ∧ regs 837 = some (b32 L.sharedBase) ∧
      regs 897 = some (b64 (descC + (L.sharedBase + 1024) / 16)) ∧
      regs 898 = some (b64 (bBase L)) ∧ regs 935 = some (b64 (descC + bBase L)) := by
  obtain ⟨hbase, hal⟩ := shb hpre
  have ha_sh := desc_and_nat hal (by decide : 1024 % 1024 = 0) (by omega)
  have hb_sh := desc_and_nat hal (by decide : 132096 % 1024 = 0) (by omega)
  have ha_or := desc_or_nat (u := (L.sharedBase + 1024) / 16) (by omega)
  have hb_or := desc_or_nat (u := (L.sharedBase + 132096) / 16) (by omega)
  apply Exists.intro; apply Exists.intro; constructor
  · dsimp only [List.cons_append, List.nil_append, path_elect_3_branch, path_entry_142,
      path_entry_143, List.take_succ_cons, List.take_zero]
    pcc_prod []
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    all_goals
      pcc_norm [PTX.V5.Tactics.reduceToRegsOver, b32, b64, bBase, Nat.add_zero,
        ite_false, ↓reduceIte, ha_sh, hb_sh]
      try rw [show (4611756662049472512 : Nat) = descC from rfl, ha_or]
      try rw [show (4611756662049472512 : Nat) = descC from rfl, hb_or]

private theorem step_elected (hpre : Pre P L mem0) (i l : Nat) (heq : laneOf L g = l)
    (hi : Inv ⟨.elect, w, q, fp, ap, cp, resp, x⟩)
    (hat : AtD L g ⟨.elect, w, q, fp, ap, cp, resp, x⟩ t) :
    MmaStep L g ⟨.elect, w, q, fp, ap, cp, resp, x⟩
      ⟨Ref.refPcs.mmaPc .elect, .elect (2 ^ 32 - 1) i l⟩
      (PTX.next (setReg t Cert.Regs.reg_elect_3_dst (.pred true))) := by
  obtain ⟨hpc, hsub, hacc, hflt, hW, _, _⟩ := hat
  have hbase := (shb hpre).1
  obtain ⟨regs, cf, hx, hW', hSh, hA, hB, hB0⟩ := elect_descriptors (g := g) (t := t) hpre
  have hWarp : regs 48 = some (b32 w) := hW'.trans hW
  refine mkStep (d' := ⟨.clcWait, w, 0, 0, 1, 0, resp, x⟩) (by simp [next, heq])
    (appT path_elect_3_branch_ok (appT path_entry_143_ok path_entry_144_ok))
    ⟨hi.w, by simp, by simp, by simp, by simp, by simp, hi.x⟩ ?_
  rw [nxs hflt, hpc, hsub, hacc]
  apply Exists.intro; constructor
  · apply exec_elect_split hx
    change execPath Prod L g _ ⟨474, toRegsOver [] regs, cf, 0, [], none⟩ = _
    dsimp only [List.cons_append, List.nil_append, path_entry_143, path_entry_144,
      List.drop_succ_cons, List.drop_zero]
    pcc_prod [hWarp, hSh, hA, hB]
  · rcases hi.w with rfl | rfl <;>
      refine ⟨rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals
      simp only [rW, rAccBar, rAccCommitBar, rTmemD, rAccPar, rClcPar, rFullPar, rBBase,
        rClcSmem, rClcBar, mmaA, mmaB, PTX.V5.Tactics.reduceToRegsOver, hWarp, hB, hB0,
        aDesc, bBase, b32, b64, Nat.add_zero]
      try pcc_norm [ite_false, ↓reduceIte, Nat.reduceAnd, Nat.reduceShiftLeft]
      try exact b64_eq (by unfold descC; omega)

private theorem step_elect (hpre : Pre P L mem0) (hi : Inv ⟨.elect, w, q, fp, ap, cp, resp, x⟩)
    (hat : AtD L g ⟨.elect, w, q, fp, ap, cp, resp, x⟩ t)
    (hc : kernel.code[Ref.refPcs.mmaPc .elect]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc .elect) (eventTmpl Prod L g t ins.op) e (some u)) :
    MmaStep L g ⟨.elect, w, q, fp, ap, cp, resp, x⟩ e u := by
  obtain ⟨_, l, rfl, ho⟩ := ClcExitV5.elect_full hat.2.2.2.2.2.2 hc code_elect_3 hf
  obtain rfl := Option.some.inj ho
  cases hb : (laneOf L g == l)
  · have hne : ¬ laneOf L g = l := by simpa using hb
    obtain ⟨hpc, hsub, hacc, hflt, hW, hFlag, _⟩ := hat
    have hW' : t.regs 48 = some (b32 w) := hW
    have hFlag' : t.regs 835 = some (b32 0) := hFlag
    refine mkStep (d' := ⟨.exitArrive, w, q, fp, ap, cp, resp, x⟩) (by simp [next, hne])
      (appT path_elect_3_branch_ok Cert.Paths4.path_entry_247_ok) (inv_site hi) ?_
    rw [nxs hflt, hpc, hsub, hacc]; rcases hi.w with rfl | rfl
    all_goals
      run_path [path_elect_3_branch, path_entry_142, Cert.Paths4.path_entry_247, Ref.refPcs]
        [hW', hFlag']
      exact ⟨rfl, rfl, rfl, rfl, by simp [SiteRegs, rExitPred]; decide⟩
  · exact step_elected hpre _ l (by simpa using hb) hi hat

private theorem step_full (hpre : Pre P L mem0) (s : Fin 4)
    (hi : Inv ⟨.full s, w, q, fp, ap, cp, resp, x⟩)
    (hat : AtD L g ⟨.full s, w, q, fp, ap, cp, resp, x⟩ t)
    (hc : kernel.code[Ref.refPcs.mmaPc (.full s)]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc (.full s)) (eventTmpl Prod L g t ins.op) e (some u)) :
    MmaStep L g ⟨.full s, w, q, fp, ap, cp, resp, x⟩ e u := by
  obtain ⟨ok, sc, rfl, ho⟩ := full_fire hpre s rfl hi hat hc hf
  obtain rfl := Option.some.inj ho; obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hX, hQ, hLS, hFA, hAF, hPos⟩ := hat
  simp only at hsub hacc hflt hX hQ hLS hFA hAF; subst hsub hacc hflt; cases ok with
  | false =>
    have hfr := fun {r : Nat} (hr : r ∈ fullAddr s :: loopPreserved) =>
      fullPred_disj.frame s (m := [(fullPred s, .pred false)]) rfl hr (base := regs)
    refine mkStep (d' := ⟨.full s, w, q, fp, ap, cp, resp, x⟩) (by simp [next])
      (unroll_table fullFailSpec_ok (List.mem_finRange s)) hi ?_
    rw [nxs rfl, hpc]; run_path [fullFailSpec] []; exact ⟨rfl, rfl, rfl, rfl,
      loopInv_mono hli (hr := fun r hm => hfr (by simp [loopPreserved, hm])),
      (hfr (by lp)).trans hX, (hfr (by lp)).trans hQ, (hfr (by lp)).trans hLS,
      (hfr (by simp)).trans hFA, (hfr (by lp)).trans hAF,
      fun h0 => let ⟨hI, hM, hC⟩ := hPos h0
        ⟨(hfr (by lp)).trans hI, (hfr (by lp)).trans hM, (hfr (by lp)).trans hC⟩⟩
  | true =>
    by_cases hs0 : s.val = 0
    · obtain rfl : s = 0 := Fin.ext hs0; simp only [Ref.refPcs] at hpc; subst hpc
      have hAF' : regs 886 = some (b32 (if q = 0 then 0 else 1)) := by simpa [rAccFlag] using hAF
      refine mkStep (d' := ⟨.mma 0 0, w, q, fp, ap, cp, resp, x⟩) (by simp [next])
        (appT path_mbarWait_17_branch_ok path_entry_157_ok) (inv_site hi) ?_
      rw [show fullPred 0 = Cert.Regs.reg_mbarWait_17_dst from rfl, nxs rfl]
      run_path [path_mbarWait_17_branch, path_entry_155, path_entry_157] [hAF']
      refine ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hX], by pf [hQ], by pf [hLS],
        by pp [rIdesc, b32], by pp [rMask0, b32],
        by simpa [mmaA, PTX.V5.Tactics.reduceToRegsOver] using hli.2.2.2.2.2.2.2.2.1,
        by simpa [mmaB, PTX.V5.Tactics.reduceToRegsOver] using hli.2.2.2.2.2.2.2.2.2.1,
        ?_, fun h => by omega, fun h => by omega⟩
      by_cases hq0 : q = 0 <;> pp [hq0, accumulates, mmaEn, Fin.val_zero]
    · have hmem := fin123 (by omega : 0 < s.val)
      obtain ⟨hI, hM, hC⟩ := hPos (by omega); have hd := checkList_sound fullSucc_chk hmem
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hd
      obtain ⟨⟨⟨⟨hfrAll, hab⟩, hae⟩, hbe⟩, hpc6⟩ := hd
      have hA0 : regs 934 = some (b64 (aDesc L w)) := hli.2.2.2.2.2.2.2.2.1
      have hB0 : regs 898 = some (b64 (bBase L)) := hli.2.2.2.2.2.2.2.1
      have hAF1 : regs 886 = some (b32 1) := by simpa [rAccFlag, hs0] using hAF
      have hne := fun r (hr : r ∈ loopPreserved) k
          (hk : k ∈ [mmaEn s 0, mmaB s 0, mmaA s 0, fullPred s]) =>
        nat_beq_false_of_ne (fresh_ne (List.all_eq_true.mp hfrAll r hr) hk)
      refine mkStep (d' := ⟨.mma s 0, w, q, fp, ap, cp, resp, x⟩) (by simp [next])
        (unroll_table fullSuccSpec_ok hmem) (inv_site hi) ?_
      simp only at hpc; rw [nxs rfl, hpc]; run_path [fullSuccSpec] [hA0, hB0, hAF1,
        hne rBBase (by lpI) (mmaA s 0) (by simp), hne rBBase (by lpI) (fullPred s) (by simp),
        hne rAccFlag (by lp) (mmaB s 0) (by simp), hne rAccFlag (by lp) (mmaA s 0) (by simp),
        hne rAccFlag (by lp) (fullPred s) (by simp), hne (mmaA 0 0) (by lpI) (fullPred s) (by simp)]
      have hfr : ∀ {v1 v2 v3 v4 : Value} (r : Nat), r ∈ loopPreserved →
          toRegsOver [(mmaEn s 0, v1), (mmaB s 0, v2), (mmaA s 0, v3), (fullPred s, v4)] regs r =
            regs r := fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hfrAll r hr)
      have hbase := (shb hpre).1; have hw : w = 8 ∨ w = 9 := hi.w; have hs3 := s.isLt
      refine ⟨by omega, rfl, rfl, rfl,
        loopInv_mono hli (hr := fun r hm => hfr r (by simp [loopPreserved, hm])),
        (hfr _ (by lp)).trans hX, (hfr _ (by lp)).trans hQ, (hfr _ (by lp)).trans hLS,
        (hfr _ (by lp)).trans hI, (hfr _ (by lp)).trans hM, ?_, ?_, ?_,
        fun _ => (hfr rAccFlag (by lp)).trans hAF1, fun _ => (hfr _ (by lp)).trans hC⟩
      · dsimp only; rw [toRegsOver_cons_of_ne (nat_beq_false_of_ne hae),
          toRegsOver_cons_of_ne (nat_beq_false_of_ne hab), toRegsOver_cons_self,
          show (2048 * (s.val : Int)) = ((2048 * s.val : Nat) : Int) by omega,
          BitVec.ofInt_natCast]; pcc_norm [b64]; exact b64_eq (by unfold aDesc descC; omega)
      · dsimp only; rw [toRegsOver_cons_of_ne (nat_beq_false_of_ne hbe), toRegsOver_cons_self]
        pcc_norm [b64]; exact b64_eq (by unfold bBase descC; omega)
      · dsimp only; rw [toRegsOver_cons_self, Fin.val_zero,
          show accumulates q s.val 0 = true by simp [accumulates, hs0]]
        exact congrArg (fun b => some (Value.pred b)) (by simp [truncBits])

private theorem step_mma_site (hpre : Pre P L mem0) (hg : g < L.threads) (s j : Fin 4)
    (hi : Inv ⟨.mma s j, w, q, fp, ap, cp, resp, x⟩)
    (hat : AtD L g ⟨.mma s j, w, q, fp, ap, cp, resp, x⟩ t)
    (hc : kernel.code[Ref.refPcs.mmaPc (.mma s j)]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc (.mma s j)) (eventTmpl Prod L g t ins.op) e (some u)) :
    MmaStep L g ⟨.mma s j, w, q, fp, ap, cp, resp, x⟩ e u := by
  obtain ⟨-, ho⟩ := mma_event hpre hg s j rfl hat hc hf; obtain rfl := Option.some.inj ho
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hX, hQ, hLS, hI, hM, _, _, _, hAF, hC⟩ := hat
  simp only at hsub hacc hflt hX hQ hLS hI hM hAF hC; subst hsub hacc hflt
  have hbase := (shb hpre).1; by_cases hj : j.val + 1 < 4
  · let j' : Fin 4 := ⟨j.val + 1, hj⟩; by_cases hs0 : s.val = 0 ∧ j.val = 0
    · obtain rfl : s = 0 := Fin.ext hs0.1; obtain rfl : j = 0 := Fin.ext hs0.2
      simp only [Ref.refPcs] at hpc; subst hpc
      refine mkStep (d' := ⟨.mma 0 1, w, q, fp, ap, cp, resp, x⟩) (by simp [next])
        path_mma_0_to_mma_1_ok (inv_site hi) ?_
      rw [nxo rfl]; run_path [path_mma_0_to_mma_1, path_entry_158] []
      exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hX], by pf [hQ], by pf [hLS],
        by pf [hI], by pf [hM],
        by simpa [mmaA, PTX.V5.Tactics.reduceToRegsOver] using hli.2.2.2.2.2.2.2.2.2.2.1,
        by simpa [mmaB, PTX.V5.Tactics.reduceToRegsOver] using hli.2.2.2.2.2.2.2.2.2.2.2.1,
        by simp [accumulates, mmaEn]; decide, fun _ => by pp [rAccFlag, b32], fun h => by omega⟩
    · by_cases hs01 : s.val = 0 ∧ j.val = 1
      · obtain rfl : s = 0 := Fin.ext hs01.1; obtain rfl : j = 1 := Fin.ext hs01.2
        simp only [Ref.refPcs] at hpc; subst hpc
        have hB0 : regs 898 = some (b64 (bBase L)) := hli.2.2.2.2.2.2.2.1
        have hAF1 : regs 886 = some (b32 1) := hAF (.inr (by decide))
        refine mkStep (d' := ⟨.mma 0 2, w, q, fp, ap, cp, resp, x⟩) (by simp [next])
          path_mma_1_to_mma_2_ok (inv_site hi) ?_
        rw [nxo rfl]; run_path [path_mma_1_to_mma_2, path_entry_159] [hB0, hAF1]
        refine ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hX], by pf [hQ], by pf [hLS],
          by pf [hI], by pf [hM],
          by simpa [mmaA, PTX.V5.Tactics.reduceToRegsOver] using hli.2.2.2.2.2.2.2.2.2.2.2.2,
          ?_, by simp [accumulates, mmaEn]; decide, fun _ => by pf [hAF1], fun h => by omega⟩
        simp only [mmaB, PTX.V5.Tactics.reduceToRegsOver, b64]; pcc_norm
        exact b64_eq (by unfold bBase descC; omega)
      · let p : Fin 4 × Fin 3 := (s, ⟨j.val, by omega⟩); have hmem : p ∈ mmaNextPairs :=
          (by decide : ∀ (a : Fin 4) (b : Fin 3), ¬(a.val = 0 ∧ b.val = 0) →
            ¬(a.val = 0 ∧ b.val = 1) → (a, b) ∈ mmaNextPairs) _ _ hs0 hs01
        have hd := checkList_sound mmaNext_chk hmem
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hd
        obtain ⟨⟨⟨⟨hfrAll, hab⟩, hae⟩, hbe⟩, hpc4⟩ := hd
        have hA0 : regs 934 = some (b64 (aDesc L w)) := hli.2.2.2.2.2.2.2.2.1
        have hB0 : regs 898 = some (b64 (bBase L)) := hli.2.2.2.2.2.2.2.1
        have hAF1 : regs 886 = some (b32 1) := hAF (by omega)
        have hfr : ∀ {v1 v2 v3 : Value} (r : Nat), r ∈ loopPreserved →
            toRegsOver [(mmaEn s j', v1), (mmaB s j', v2), (mmaA s j', v3)] regs r = regs r :=
          fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hfrAll r hr)
        have hne := fun r (hr : r ∈ loopPreserved) k (hk : k ∈ [mmaEn s j', mmaB s j',
            mmaA s j']) => nat_beq_false_of_ne (fresh_ne (List.all_eq_true.mp hfrAll r hr) hk)
        have h1 := hne rBBase (by lpI) (mmaA s j') (by simp)
        have h2 := hne rAccFlag (by lp) (mmaB s j') (by simp)
        have h3 := hne rAccFlag (by lp) (mmaA s j') (by simp)
        refine mkStep (d' := ⟨.mma s j', w, q, fp, ap, cp, resp, x⟩) (by simp [next, hj, j'])
          (unroll_table mmaNextSpec_ok hmem) (inv_site hi) ?_
        simp only at hpc; rw [nxo rfl, hpc]; run_path [mmaNextSpec, p] [hA0, hB0, hAF1, h1, h2, h3]
        have hw : w = 8 ∨ w = 9 := hi.w; have hs3 := s.isLt; refine ⟨by omega, rfl, rfl, rfl,
          loopInv_mono hli (hr := fun r hm => hfr r (by simp [loopPreserved, hm])),
          (hfr _ (by lp)).trans hX, (hfr _ (by lp)).trans hQ, (hfr _ (by lp)).trans hLS,
          (hfr _ (by lp)).trans hI, (hfr _ (by lp)).trans hM, ?_, ?_, ?_,
          fun _ => (hfr rAccFlag (by lp)).trans hAF1, fun hp => (hfr _ (by lp)).trans (hC hp)⟩
        · dsimp only; rw [toRegsOver_cons_of_ne (nat_beq_false_of_ne hae),
            toRegsOver_cons_of_ne (nat_beq_false_of_ne hab), toRegsOver_cons_self]
          pcc_norm [b64, p, j']; exact b64_eq (by unfold aDesc descC; omega)
        · dsimp only; rw [toRegsOver_cons_of_ne (nat_beq_false_of_ne hbe), toRegsOver_cons_self]
          pcc_norm [b64, p, j']; exact b64_eq (by unfold bBase descC; omega)
        · dsimp only; rw [toRegsOver_cons_self,
            show accumulates q s.val j'.val = true by simp [accumulates, j']]
          exact congrArg (fun b => some (Value.pred b)) (by simp [truncBits])
  · obtain rfl : j = 3 := Fin.ext (by omega); have hLS' : regs 871 = some (b32 L.sharedBase) := hLS
    by_cases hs0 : s.val = 0
    · obtain rfl : s = 0 := Fin.ext hs0; simp only [Ref.refPcs] at hpc; subst hpc
      have hAF1 := hAF (.inr (by decide))
      refine mkStep (d' := ⟨.commit 0, w, q, fp, ap, cp, resp, x⟩) (by simp [next])
        path_mma_3_to_tc_1_ok (inv_site hi) ?_
      rw [nxo rfl]; run_path [path_mma_3_to_tc_1, path_entry_161] [hLS']
      exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hX], by pf [hQ], by pf [hLS],
        by pf [hI], by pf [hM], by pf [hAF1], by pp [rCommitMask],
        by pp [commitAddr, b32, Fin.val_zero, Nat.mul_zero, Nat.add_zero]⟩
    · have hspos : 0 < s.val := (by omega); have hmem := fin123 hspos
      have hd := checkList_sound mmaCommit_chk hmem; simp only [Bool.and_eq_true, beq_iff_eq] at hd
      have hfr : ∀ r ∈ loopPreserved, ∀ {v}, toRegsOver [(commitAddr s, v)] regs r = regs r :=
        fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hd.2 r hr)
      refine mkStep (d' := ⟨.commit s, w, q, fp, ap, cp, resp, x⟩) (by simp [next])
        (unroll_table mmaCommitSpec_ok hmem) (inv_site hi) ?_
      simp only at hpc; rw [nxo rfl, hpc]; run_path [mmaCommitSpec] [hLS']
      refine ⟨hd.1, rfl, rfl, rfl,
        loopInv_mono hli (hr := fun r hm => hfr r (by simp [loopPreserved, hm])),
        (hfr _ (by lp)).trans hX, (hfr _ (by lp)).trans hQ, (hfr _ (by lp)).trans hLS,
        (hfr _ (by lp)).trans hI, (hfr _ (by lp)).trans hM,
        (hfr _ (by lp)).trans (hAF (.inl hspos)), (hfr _ (by lp)).trans (hC hspos), ?_⟩
      dsimp only; rw [toRegsOver_cons_self]
      have := s.isLt; pcc_norm [b32]; congr 2; exact congrArg (BitVec.ofNat 64) (by omega)

private theorem step_commit (hpre : Pre P L mem0) (hg : g < L.threads) (s : Fin 4)
    (hi : Inv ⟨.commit s, w, q, fp, ap, cp, resp, x⟩)
    (hat : AtD L g ⟨.commit s, w, q, fp, ap, cp, resp, x⟩ t)
    (hc : kernel.code[Ref.refPcs.mmaPc (.commit s)]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc (.commit s)) (eventTmpl Prod L g t ins.op) e (some u)) :
    MmaStep L g ⟨.commit s, w, q, fp, ap, cp, resp, x⟩ e u := by
  obtain ⟨-, ho⟩ := commit_event_v5 hpre hg s rfl hat hc hf; obtain rfl := Option.some.inj ho
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain ⟨hpc, hsub, hacc, hflt, hli, hX, hQ, hLS, hI, hM, hAF, hC, _⟩ := hat
  simp only at hsub hacc hflt hX hQ hLS hI hM hAF hC; subst hsub hacc hflt
  have hbase := (shb hpre).1; by_cases hs' : s.val + 1 < 4
  · let s3 : Fin 3 := ⟨s.val, by omega⟩
    have hd := checkList_sound commitNext_chk (List.mem_finRange s3)
    simp only [Bool.and_eq_true, beq_iff_eq] at hd; have hfr : ∀ r ∈ loopPreserved, ∀ {v},
        toRegsOver [(fullAddr ⟨s.val + 1, hs'⟩, v)] regs r = regs r :=
      fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hd.2 r hr)
    refine mkStep (d' := ⟨.full ⟨s.val + 1, hs'⟩, w, q, fp, ap, cp, resp, x⟩) (by simp [next, hs'])
      (unroll_table commitNextSpec_ok (List.mem_finRange s3)) (inv_site hi) ?_
    have hLS' : regs 871 = some (b32 L.sharedBase) := hLS
    rw [nxo rfl, show pc = Ref.refPcs.mmaPc (.commit ⟨s3.val, by omega⟩) from hpc]
    run_path [commitNextSpec, s3] [hLS']; refine ⟨hd.1, rfl, rfl, rfl,
      loopInv_mono hli (hr := fun r hm => hfr r (by simp [loopPreserved, hm])),
      (hfr _ (by lp)).trans hX, (hfr _ (by lp)).trans hQ, (hfr _ (by lp)).trans hLS, ?_,
      by simpa using (hfr rAccFlag (by lp)).trans hAF,
      fun _ => ⟨(hfr _ (by lp)).trans hI, (hfr _ (by lp)).trans hM, (hfr _ (by lp)).trans hC⟩⟩
    dsimp only; rw [toRegsOver_cons_self]
    pcc_norm [b32, s3]; congr 2; exact congrArg (BitVec.ofNat 64) (by omega)
  · obtain rfl : s = 3 := Fin.ext (by omega); have hpc3 : pc = 605 := hpc; subst hpc3
    have hAP : regs 882 = some (b32 ap) := hli.2.2.2.2.1
    have hCP : regs 883 = some (b32 cp) := hli.2.2.2.2.2.1
    have hFP : regs 885 = some (b32 fp) := hli.2.2.2.2.2.2.1
    have hQ' : regs 884 = some (b32 q) := hQ
    have hq4 := hi.q4; have hq := hi.q; have hfp := hi.fp; simp only at hq4 hq hfp
    have hfpM : fp % 4294967296 = fp := Nat.mod_eq_of_lt (by omega); by_cases hlt : q + 4 < 128
    · have hne : decide (¬ q + 4 = 128) = true := decide_eq_true (by omega)
      refine mkStep (d' := ⟨.full 0, w, q + 4, 1 - fp, ap, cp, resp, x⟩)
        (by simp [next, endOfTrip, hlt]) (appT path_tc_4_branch_ok path_entry_154_ok)
        ⟨hi.w, hlt, by dsimp; omega, by dsimp; omega, hi.ap, hi.cp, hi.x⟩ ?_
      rw [nxo rfl]; run_path [path_tc_4_branch, path_entry_186, path_entry_154]
        [hFP, hQ', t32 (by omega : q < 2 ^ 32), t32 (by decide : 4 < 2 ^ 32),
          add_b32_lt (by omega : q + 4 < 2 ^ 32), t32 (by omega : q + 4 < 2 ^ 32),
          t32 (by decide : 128 < 2 ^ 32), BitVec.ofInt_ofNat,
          toNat_ofNat_of_lt (by omega : q + 4 < 2 ^ 64),
          show (128#64 : BitVec 64).toNat = 128 by decide, ne_eq, Nat.cast_inj, hne]
      exact ⟨rfl, rfl, rfl, rfl, loopInv_over_upd hli rfl (by pf [rAccPar, hAP])
        (by pf [rClcPar, hCP]) (by pp [rFullPar, b32, hfpM, flip_bit hfp]),
        by pf [hX], by pp [rQ, b32], by pp [rLoopSmem, b32, Nat.add_zero],
        by pp [fullAddr, b32, Fin.val_zero, Nat.mul_zero, Nat.add_zero],
        by simp only [show ¬ q + 4 = 0 by omega, and_false, ↓reduceIte]; pf [hAF],
        fun h => by omega⟩
    · have h128 : q + 4 = 128 := by omega
      refine mkStep (d' := ⟨.accCommit, w, q, 1 - fp, ap, cp, resp, x⟩)
        (by simp [next, endOfTrip, hlt]) (appT path_tc_4_branch_ok path_tc_4_fall_to_tc_5_ok)
        ⟨hi.w, hi.q, hi.q4, by dsimp; omega, hi.ap, hi.cp, hi.x⟩ ?_
      rw [nxo rfl]
      run_path [path_tc_4_branch, path_entry_186, path_tc_4_fall_to_tc_5, path_entry_187]
        [hFP, hQ', t32 (by omega : q < 2 ^ 32), t32 (by decide : 4 < 2 ^ 32),
          add_b32_lt (by omega : q + 4 < 2 ^ 32), t32 (by omega : q + 4 < 2 ^ 32),
          t32 (by decide : 128 < 2 ^ 32), BitVec.ofInt_ofNat, h128]
      exact ⟨rfl, rfl, rfl, rfl, loopInv_over_upd hli rfl (by pf [rAccPar, hAP])
        (by pf [rClcPar, hCP]) (by pp [rFullPar, b32, hfpM, flip_bit hfp]),
        by pf [hX], by pp [rAccCommitMask]⟩
private theorem step_accCommit (hpre : Pre P L mem0) (hg : g < L.threads)
    (hi : Inv ⟨.accCommit, w, q, fp, ap, cp, resp, x⟩)
    (hat : AtD L g ⟨.accCommit, w, q, fp, ap, cp, resp, x⟩ t)
    (hc : kernel.code[Ref.refPcs.mmaPc .accCommit]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc .accCommit) (eventTmpl Prod L g t ins.op) e (some u)) :
    MmaStep L g ⟨.accCommit, w, q, fp, ap, cp, resp, x⟩ e u := by
  obtain ⟨-, ho⟩ := accCommit_event_v5 hpre hg rfl hat hc hf; obtain rfl := Option.some.inj ho
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t; obtain ⟨hpc, hsub, hacc, hflt, hli, hX, _⟩ := hat
  simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hX; subst hpc hsub hacc hflt
  have hbase := (shb hpre).1; have hAP : regs 882 = some (b32 ap) := hli.2.2.2.2.1
  have hCP : regs 883 = some (b32 cp) := hli.2.2.2.2.2.1
  have hFP : regs 885 = some (b32 fp) := hli.2.2.2.2.2.2.1
  have hX' : regs 852 = some (b32 x) := hX
  have hap := hi.ap; have hcp := hi.cp; have hx32 := hi.x; simp only at hap hcp hx32
  have hapM : ap % 4294967296 = ap := Nat.mod_eq_of_lt (by omega)
  have hcpM : cp % 4294967296 = cp := Nat.mod_eq_of_lt (by omega); by_cases hx : x = Loader.none32
  · subst hx; have hW : regs 48 = some (b32 w) := hli.1
    refine mkStep (d' := ⟨.exitArrive, w, q, fp, ap, cp, resp, Loader.none32⟩)
      (by simp [next]) (appT path_tc_5_branch_ok Cert.Paths4.path_entry_247_ok) (inv_site hi) ?_
    rw [nxo rfl]; rcases hi.w with rfl | rfl
    all_goals
      run_path [path_tc_5_branch, path_entry_188, Cert.Paths4.path_entry_247]
        [hAP, hCP, hX', hW, Loader.none32]
      exact ⟨rfl, rfl, rfl, rfl, by simp [SiteRegs, rExitPred]; decide⟩
  · have hne : decide (x = Loader.none32) = false := decide_eq_false hx
    refine mkStep (d' := ⟨.clcWait, w, q, fp, 1 - ap, 1 - cp, resp, x⟩) (by simp [next, hx])
      (appT path_tc_5_branch_ok (appT Cert.Paths4.path_entry_189_ok path_entry_144_ok))
      ⟨hi.w, hi.q, hi.q4, hi.fp, by dsimp; omega, by dsimp; omega, hi.x⟩ ?_
    rw [nxo rfl]
    run_path [path_tc_5_branch, path_entry_188, Cert.Paths4.path_entry_189, path_entry_144]
      [hAP, hCP, hX', t32 hx32, toNat_ofNat_of_lt (by omega : x < 2 ^ 64),
        show truncBits 32 (BitVec.ofInt 64 (-1)) = BitVec.ofNat 64 Loader.none32 by decide,
        show (BitVec.ofNat 64 Loader.none32).toNat = Loader.none32 by decide, Nat.cast_inj, hne]
    exact ⟨rfl, rfl, rfl, rfl, loopInv_over_upd hli rfl
      (by pp [rAccPar, b32, hapM, flip_bit hap]) (by pp [rClcPar, b32, hcpM, flip_bit hcp])
      (by pf [rFullPar, hFP]), by pp [rClcSmem, b32, Nat.add_zero],
      by pp [rClcBar, b32, Nat.add_zero]⟩

end StepHelpers

private abbrev MmaRes (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) : Prop :=
  (next L g d e = some none ∨ ∃ d' t', next L g d e = some (some d') ∧
    Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ AtD L g d' t' ∧ Inv d' ∧
    ((d'.site = .ack ∨ d'.site = .accWait) → d'.q = 0) ∧ Lead L g d') ∨
  (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u)
theorem step_mma {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
    (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {t u : TState} {e : Event} {ins : Instr}
    (hi : Inv d) (hq : (d.site = .ack ∨ d.site = .accWait) → d.q = 0) (hl : Lead L g d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    (next L g d e = some none ∨ ∃ d' t', next L g d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧
        AtD L g d' t' ∧ Inv d' ∧
        ((d'.site = .ack ∨ d'.site = .accWait) → d'.q = 0) ∧ Lead L g d') ∨
    (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) := by
  have wrap : MmaStep L g d e u → MmaRes L g d e u := fun ⟨d', t', hn, hr, hat', hi'⟩ =>
    .inl (.inr ⟨d', t', hn, hr, hat', hi', next_qReset_inv hq hn, next_lead_inv hl hn⟩)
  cases d with | mk site w q fp ap cp resp x => cases site with
  | elect => exact wrap (step_elect hpre hi hat hc hf)
  | clcWait =>
    obtain ⟨ok, sc, rfl, ho⟩ := ClcExitV5.poll hpre hi.cp hat.2.2.2.2.2.2
      hat.2.2.2.2.1.2.2.2.2.2.1 hc code_mbarWait_15 hf
    obtain rfl := Option.some.inj ho; obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hBar⟩ := hat
    simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hS hBar; subst hpc hsub hacc hflt
    have hbase := (shb hpre).1; have hS' : regs 858 = some (b32 L.sharedBase) := hS; cases ok with
    | false =>
      refine wrap (mkStep (d' := ⟨.clcWait, w, q, fp, ap, cp, resp, x⟩) (by simp [next])
        (appT path_mbarWait_15_branch_ok path_entry_146_ok) hi ?_)
      rw [nxs rfl]; run_path [path_mbarWait_15_branch, path_entry_145, path_entry_146] []
      exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hS], by pf [hBar]⟩
    | true =>
      refine wrap (mkStep (d' := ⟨.clcLoad, w, q, fp, ap, cp, resp, x⟩) (by simp [next])
        (appT path_mbarWait_15_branch_ok path_entry_147_ok) (inv_site hi) ?_)
      rw [nxs rfl]; run_path [path_mbarWait_15_branch, path_entry_145, path_entry_147] [hS']
      exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hS], by pp [b32]⟩
  | clcLoad =>
    rw [ClcExitV5.load_template (g := g) hpre hat.2.2.2.2.2.2 hat.2.1 hc
      code_load_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl] at hf
    obtain ⟨bs, -, rfl, ho⟩ := hf; obtain rfl := Option.some.inj ho
    obtain ⟨hpc, hsub, hacc, hflt, hli, hS, _⟩ := hat
    have hr := ClcExitV5.decode_response (L := L) (g := g) (bs := bs) (by decide)
      (codeTable_getElem? path_load_2_to_clc_5_ok List.mem_cons_self)
      (codeTable_getElem? path_load_2_to_clc_5_ok (List.mem_cons_of_mem _ List.mem_cons_self))
      code_clc_5 hpc hsub hacc hflt
    cases hq' : responseOf bs with
    | none => exact .inr ⟨by simp [next, hq'], hr.2 hq'⟩
    | some rr =>
      obtain ⟨t', hl', hpc', hsub', hacc', hf', hd, hframe⟩ := hr.1 rr hq'
      exact wrap ⟨⟨.clcStatus, w, q, fp, ap, cp, .clc rr, x⟩, t', by simp [next, hq'], hl',
        ⟨by rw [hpc']; rfl, hsub', hacc', hf',
          loopInv_mono hli (hr := fun r hm => hframe r (freshFrom_iff.mp (List.all_eq_true.mp
            (by decide : loopInvRegs.all (freshFrom [974, 932, 933, 975]) = true) r hm))),
          (hframe rClcSmem (by decide)).trans hS, hd⟩, inv_site hi⟩
  | clcStatus =>
    refine wrap ?_; obtain rfl := Option.some.inj (hc.symm.trans code_clc_5)
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hResp⟩ := hat
    simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hS hResp; subst hpc hsub hacc hflt
    obtain ⟨rr, _, rfl, hq', rfl, rfl⟩ := ClcExitV5.query_value hResp hf
    simp only [clcQueryValue, Except.ok.injEq] at hq'; subst hq'; cases hfc : rr.firstCta with
    | some c =>
      refine mkStep (d' := ⟨.clcFirst, w, q, fp, ap, cp, .clc rr, Loader.none32⟩)
        (by simp [next, hfc]) path_clc_5_to_clc_6_ok
        ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, (by dsimp; decide)⟩ ?_
      rw [nxs rfl]; run_path [path_clc_5_to_clc_6, path_entry_149] []
      exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hS], by pf [hResp], by pp []⟩
    | none =>
      refine mkStep (d' := ⟨.clcFence, w, q, fp, ap, cp, .clc rr, Loader.none32⟩)
        (by simp [next, hfc])
        (appT path_clc_5_to_clc_6_ok (Step.checkCodeTable_cons code_clc_6 Step.checkCodeTable_nil))
        ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, (by dsimp; decide)⟩ ?_
      rw [nxs rfl]; run_path [path_clc_5_to_clc_6, path_entry_149, instr_clc_6, pc_clc_6] []
      exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hS], by pp [b32, Loader.none32]⟩
  | clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans code_clc_6)
    obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hResp, _⟩ := hat
    obtain ⟨rr, _, rfl, hq', rfl, rfl⟩ := ClcExitV5.query_value hResp hf
    obtain ⟨⟨cx, cy, cz⟩, hfc⟩ : ∃ c, rr.firstCta = some c := by
      cases hfc : rr.firstCta with
      | none => simp [clcQueryValue, hfc] at hq' | some c => exact ⟨c, rfl⟩
    simp only [clcQueryValue, hfc, pure, Except.pure, Except.ok.injEq] at hq'; subst hq'
    exact wrap ⟨⟨.clcFence, w, q, fp, ap, cp, .clc rr, cx.toNat⟩,
      PTX.next (setReg t rClcX (b32 cx.toNat)), by simp [next, hfc], .refl,
      ⟨by simp [PTX.next, setReg, hpc]; rfl, hsub, hacc, hflt,
        loopInv_mono hli (hr := fun r hm => setReg_ne (fresh_ne (List.all_eq_true.mp
          (by decide : loopInvRegs.all (freshFrom [rClcX]) = true) r hm) (by simp))),
        by rw [next_regs, setReg_ne (by decide)]; exact hS, by simp [PTX.next, setReg]⟩,
      ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, cx.isLt⟩⟩
  | clcFence =>
    obtain ⟨-, ho⟩ := clcFence_event rfl hc hf; obtain rfl := Option.some.inj ho
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t; obtain ⟨hpc, hsub, hacc, hflt, hli, hS, hX⟩ := hat
    simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hS hX; subst hpc hsub hacc hflt
    have hbase := (shb hpre).1; have hS' : regs 858 = some (b32 L.sharedBase) := hS
    have hcta := cta_lt hpre hg; have hmap := map_zero hpre hg (L.sharedBase + 128)
    have h128 : L.sharedBase + 128 < 2 ^ 32 := by omega
    refine wrap (mkStep (d' := ⟨.ack, w, 0, fp, ap, cp, resp, x⟩) (by simp [next])
      path_fence_4_to_mbarArrive_11_ok ⟨hi.w, by simp, by simp, hi.fp, hi.ap, hi.cp, hi.x⟩ ?_)
    rw [nxo rfl]; run_path [path_fence_4_to_mbarArrive_11, path_entry_150]
      [hS', readSharedAddress, hg, hcta, true_or, true_and, and_self, hmap, ackPtr, h128,
        t32 (by omega : L.sharedBase < 2 ^ 32), t32 (by decide : 128 < 2 ^ 32), BitVec.ofInt_ofNat,
        t32 (by decide : 0 < 2 ^ 32), add_b32_lt h128, t32 h128,
        toNat_ofNat_of_lt (by decide : 0 < 2 ^ 64), toNat_ofNat_of_lt (h128.trans (by decide))]
    exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hX], by pp [rQ, b32],
      by pp [rAckAddr, ackPtr], by pp [rAckGuard]⟩
  | ack =>
    obtain ⟨-, -, ho⟩ := ack_event hpre hg rfl hat hc hf; obtain rfl := Option.some.inj ho
    obtain ⟨hpc, hsub, hacc, hflt, hli, hX, hQ, _, _⟩ := hat
    exact wrap ⟨⟨.accWait, w, q, fp, ap, cp, resp, x⟩, PTX.next t, by simp [next], .refl,
      ⟨by simp [PTX.next, hpc]; rfl, hsub, hacc, hflt, loopInv_mono hli (hr := fun _ _ => rfl),
        hX, hQ⟩, inv_site hi⟩
  | accWait =>
    have hq0 : q = 0 := hq (.inr rfl); subst q
    obtain ⟨ok, sc, rfl, ho⟩ := accWait_fire hpre rfl hi hat hc hf
    obtain rfl := Option.some.inj ho; obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    obtain ⟨hpc, hsub, hacc, hflt, hli, hX, hQ⟩ := hat
    simp only [Ref.refPcs] at hpc; simp only at hsub hacc hflt hX hQ; subst hpc hsub hacc hflt
    have hbase := (shb hpre).1; have hQ' : regs 884 = some (b32 0) := hQ; cases ok with
    | false =>
      refine wrap (mkStep (d' := ⟨.accWait, w, 0, fp, ap, cp, resp, x⟩) (by simp [next])
        (appT path_mbarWait_16_branch_ok path_entry_152_ok) hi ?_)
      rw [nxs rfl]; run_path [path_mbarWait_16_branch, path_entry_151, path_entry_152] []
      exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hX], by pf [hQ]⟩
    | true =>
      refine wrap (mkStep (d' := ⟨.full 0, w, 0, fp, ap, cp, resp, x⟩) (by simp [next])
        (appT path_mbarWait_16_branch_ok (appT path_entry_153_ok path_entry_154_ok))
        (inv_site hi) ?_)
      rw [nxs rfl]
      run_path [path_mbarWait_16_branch, path_entry_151, path_entry_153, path_entry_154] [hQ']
      exact ⟨rfl, rfl, rfl, rfl, loopInv_over hli, by pf [hX], by pf [hQ],
        by pp [rLoopSmem, b32, Nat.add_zero],
        by pp [fullAddr, b32, Fin.val_zero, Nat.mul_zero, Nat.add_zero],
        by pp [rAccFlag, b32], fun h => by omega⟩
  | full s => exact wrap (step_full hpre s hi hat hc hf)
  | mma s j => exact wrap (step_mma_site hpre hg s j hi hat hc hf)
  | commit s => exact wrap (step_commit hpre hg s hi hat hc hf)
  | accCommit => exact wrap (step_accCommit hpre hg hi hat hc hf)
  | exitArrive =>
    obtain ⟨-, ho⟩ := exitArrive_event rfl hc hf; obtain rfl := Option.some.inj ho
    obtain ⟨hpc, hsub, hacc, hflt, hEP⟩ := hat
    exact wrap ⟨⟨.exitWait, w, q, fp, ap, cp, resp, x⟩, PTX.next t, by simp [next], .refl,
      ⟨by simp [PTX.next, hpc]; rfl, hsub, hacc, hflt, hEP⟩, inv_site hi⟩
  | exitWait =>
    obtain ⟨-, ho⟩ := exitWait_event rfl hc hf; obtain rfl := Option.some.inj ho
    obtain ⟨hpc, hsub, hacc, hflt, hEP⟩ := hat; obtain ⟨t', hrt, hpc', hsub', hacc', hflt', -⟩ :=
      ClcExitV5.exit_wait_run ⟨hpc, hsub, hacc, hflt, fun _ => hEP⟩
    exact wrap ⟨⟨.exit, w, q, fp, ap, cp, resp, x⟩, t', by simp [next], hrt,
      ⟨hpc', hsub', hacc', hflt', trivial⟩, inv_site hi⟩
  | exit => exact (site_ret_succ hc Cert.Shard4.code_exit_0 hf).elim

end
end PTX.Kernels.Fp16Gemm8192.Proof.Mma
