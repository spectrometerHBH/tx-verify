-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Domain.Trace
public import Lemmas.Exec.Execution.EventFrameSource
public import Tactics.PccClose
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaDef
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5Common
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public meta import Lean
import Mathlib.Tactic.FinCases
public import Lemmas.V5.ThreadKit

public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5Control
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5Events
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5StepsCommit
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5StepsQK
public import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5StepsPV

public section

/-! # Step obligations and entry of the MMA warp -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Mma
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step Mma.V5

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section Main
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **Every state of the MMA warp discharges its step obligation.** -/
theorem steps (hpre : Pre P L mem0) (hg : g < L.threads) : ∀ d, (machine L g).StepAt d := by
  rintro ⟨s, i, tr, base⟩
  cases s with
  | setMaxReg => exact step_setMaxReg i tr base
  | alloc => exact step_alloc i tr base
  | allocWrite => exact step_allocWrite i tr base
  | bar0 => exact step_bar0 hpre i tr base
  | ldBase => exact step_ldBase hpre i tr base
  | shflQ => exact step_shflQ hpre hg i tr base
  | relinquish => exact step_relinquish hpre i tr base
  | bar1 => exact step_bar1 hpre hg i tr base
  | arrivePeer => exact step_arrivePeer hpre i tr base
  | waitDealloc => exact step_waitDealloc hpre i tr base
  | dealloc => exact step_dealloc i tr base
  | exit => exact step_exit i tr base
  | qWait k =>
    fin_cases k
    · exact step_qWait0 hpre i tr base
    · exact step_qWait1 hpre i tr base
  | kvWait k =>
    fin_cases k
    · exact step_kvWait0 hpre i tr base
    · exact step_kvWait1 hpre i tr base
    · exact step_kvWait2 hpre i tr base
    · exact step_kvWait3 hpre i tr base
  | pWait k =>
    fin_cases k
    · exact step_pWait0 hpre i tr base
    · exact step_pWait1 hpre i tr base
    · exact step_pWait2 hpre i tr base
    · exact step_pWait3 hpre i tr base
  | p2Wait k lead =>
    fin_cases k <;> cases lead
    · exact step_p2Wait0_skip hpre i tr base
    · exact step_p2Wait0_lead hpre i tr base
    · exact step_p2Wait1_skip hpre i tr base
    · exact step_p2Wait1_lead hpre i tr base
    · exact step_p2Wait2_skip hpre i tr base
    · exact step_p2Wait2_lead hpre i tr base
    · exact step_p2Wait3_skip hpre i tr base
    · exact step_p2Wait3_lead hpre i tr base
  | shfl k =>
    fin_cases k
    · exact step_shfl0 hpre i tr base
    · exact step_shfl1 hpre i tr base
    · exact step_shfl2 hpre i tr base
    · exact step_shfl3 hpre i tr base
    · exact step_shfl4 hpre i tr base
    · exact step_shfl5 hpre i tr base
    · exact step_shfl6 hpre i tr base
    · exact step_shfl7 hpre i tr base
    · exact step_shfl8 hpre i tr base
    · exact step_shfl9 hpre i tr base
    · exact step_shfl10 hpre i tr base
    · exact step_shfl11 hpre i tr base
    · exact step_shfl12 hpre i tr base
    · exact step_shfl13 hpre i tr base
  | elM b =>
    fin_cases b
    · exact step_elM0 hpre i tr base
    · exact step_elM1 hpre i tr base
    · exact step_elM2 hpre i tr base
    · exact step_elM3 hpre i tr base
    · exact step_elM4 hpre i tr base
    · exact step_elM5 hpre i tr base
    · exact step_elM6 hpre i tr base
    · exact step_elM7 hpre i tr base
  | mma b j =>
    fin_cases b <;> fin_cases j
    · exact step_mma0_0 hpre i tr base
    · exact step_mma0_1 hpre i tr base
    · exact step_mma0_2 hpre i tr base
    · exact step_mma0_3 hpre i tr base
    · exact step_mma0_4 hpre i tr base
    · exact step_mma0_5 hpre i tr base
    · exact step_mma0_6 hpre i tr base
    · exact step_mma0_7 hpre i tr base
    · exact step_mma1_0 hpre i tr base
    · exact step_mma1_1 hpre i tr base
    · exact step_mma1_2 hpre i tr base
    · exact step_mma1_3 hpre i tr base
    · exact step_mma1_4 hpre i tr base
    · exact step_mma1_5 hpre i tr base
    · exact step_mma1_6 hpre i tr base
    · exact step_mma1_7 hpre i tr base
    · exact step_mma2_0 hpre i tr base
    · exact step_mma2_1 hpre i tr base
    · exact step_mma2_2 hpre i tr base
    · exact step_mma2_3 hpre i tr base
    · exact step_mma2_4 hpre i tr base
    · exact step_mma2_5 hpre i tr base
    · exact step_mma2_6 hpre i tr base
    · exact step_mma2_7 hpre i tr base
    · exact step_mma3_0 hpre i tr base
    · exact step_mma3_1 hpre i tr base
    · exact step_mma3_2 hpre i tr base
    · exact step_mma3_3 hpre i tr base
    · exact step_mma3_4 hpre i tr base
    · exact step_mma3_5 hpre i tr base
    · exact step_mma3_6 hpre i tr base
    · exact step_mma3_7 hpre i tr base
    · exact step_mma4_0 hpre i tr base
    · exact step_mma4_1 hpre i tr base
    · exact step_mma4_2 hpre i tr base
    · exact step_mma4_3 hpre i tr base
    · exact step_mma4_4 hpre i tr base
    · exact step_mma4_5 hpre i tr base
    · exact step_mma4_6 hpre i tr base
    · exact step_mma4_7 hpre i tr base
    · exact step_mma5_0 hpre i tr base
    · exact step_mma5_1 hpre i tr base
    · exact step_mma5_2 hpre i tr base
    · exact step_mma5_3 hpre i tr base
    · exact step_mma5_4 hpre i tr base
    · exact step_mma5_5 hpre i tr base
    · exact step_mma5_6 hpre i tr base
    · exact step_mma5_7 hpre i tr base
    · exact step_mma6_0 hpre i tr base
    · exact step_mma6_1 hpre i tr base
    · exact step_mma6_2 hpre i tr base
    · exact step_mma6_3 hpre i tr base
    · exact step_mma6_4 hpre i tr base
    · exact step_mma6_5 hpre i tr base
    · exact step_mma6_6 hpre i tr base
    · exact step_mma6_7 hpre i tr base
    · exact step_mma7_0 hpre i tr base
    · exact step_mma7_1 hpre i tr base
    · exact step_mma7_2 hpre i tr base
    · exact step_mma7_3 hpre i tr base
    · exact step_mma7_4 hpre i tr base
    · exact step_mma7_5 hpre i tr base
    · exact step_mma7_6 hpre i tr base
    · exact step_mma7_7 hpre i tr base
  | elC c =>
    fin_cases c
    · exact step_elC0 hpre i tr base
    · exact step_elC1 hpre i tr base
    · exact step_elC2 hpre i tr base
    · exact step_elC3 hpre i tr base
    · exact step_elC4 hpre i tr base
    · exact step_elC5 hpre i tr base
    · exact step_elC6 hpre i tr base
    · exact step_elC7 hpre i tr base
    · exact step_elC8 hpre i tr base
    · exact step_elC9 hpre i tr base
    · exact step_elC10 hpre i tr base
    · exact step_elC11 hpre i tr base
  | commit c =>
    fin_cases c
    · exact step_commit0 hpre i tr base
    · exact step_commit1 hpre i tr base
    · exact step_commit2 hpre i tr base
    · exact step_commit3 hpre i tr base
    · exact step_commit4 hpre i tr base
    · exact step_commit5 hpre i tr base
    · exact step_commit6 hpre i tr base
    · exact step_commit7 hpre i tr base
    · exact step_commit8 hpre i tr base
    · exact step_commit9 hpre i tr base
    · exact step_commit10 hpre i tr base
    · exact step_commit11 hpre i tr base

private theorem warp_mma {w : Nat} (h : RoleKind.ofWarp w = .mma) : w = 12 := by
  unfold RoleKind.ofWarp at h
  split_ifs at h
  simp_all

/-- **The MMA warp's entry**: the prologue's hand-off is a state of `start`. -/
theorem entry (_hpre : Pre P L mem0) (_hg : g < L.threads)
    (hw : RoleKind.ofWarp (warpOf L g) = .mma) {t : TState} (he : Entry L g .mma t) :
    (machine L g).AtD start t ∧ (machine L g).inv start := by
  have hb := he.base
  rw [warp_mma hw] at hb
  exact ⟨⟨he.pc, he.sub, he.acc, he.fault, hb, he.tot 3904 rfl, trivial⟩,
    ⟨⟨.inl rfl, nofun, trivial⟩, nofun⟩⟩

/-! ### Defined templates -/

private theorem code_eqB {pc : Nat} {ins : Instr} (hs : (mlook pc).isSome = true)
    (hc : kernel.code[pc]? = some ins) : ins = lkCode mlook pc :=
  Option.some.inj (hc.symm.trans (code_at hs))

private theorem readBits_base {t : TState} {r : Nat} {v : Value} (h : t.regs r = some v)
    (hb : (bitsOf v).isSome = true) : ∃ x, readBits L g t 32 (.reg r) = .ok x := by
  cases v <;> simp_all [bitsOf, readBits, readReg, pure, Except.pure, bind, Except.bind]
  all_goals first
    | (obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hb; rw [hn]; exact ⟨_, rfl⟩)
    | simp [Value.bitPattern] at hb

/-- The registers of a state's table. -/
local macro "reg_tblB" h:ident : term => `(RegsHold.mem $h (by
  simp [regTbl, itemTbl, siteTbl, qTbl, s0Tbl, col0Tbl, col128Tbl, vTbl, tripTbl, kTbl,
    lastTbl, qkTbl, pvTbl, blk, rQDesc, shflDst, shflSrc, rCMask, qLow]))

private theorem shfl_ok {A : List Assumption} {t : TState} {mode : ShflMode}
    {ty : Option DType} {d a : Nat} {b c : Int} {f : Fault}
    (hsrc : (t.regs a).map Value.bytes = some 4) (hbl : L.block % 32 = 0)
    (htm : eventTmpl A L g t (.warp ⟨.shfl mode, ty, [some d], [.reg a, .imm b, .imm c],
      some (.imm (-1))⟩) = .ub f) : False := by
  have hrule : WarpInstr.rule ⟨.shfl mode, ty, [some d], [.reg a, .imm b, .imm c],
      some (.imm (-1))⟩ = some .threadShfl := by cases mode <;> rfl
  simp only [eventTmpl, warpTmpl, hrule, shflTmpl] at htm
  cases hv : t.regs a with
  | none => simp [hv] at hsrc
  | some v =>
    simp only [hv, Option.map_some, Option.some.injEq] at hsrc
    simp [readBits, readValue, readReg, hv, hsrc, hbl, truncBits, pure, Except.pure, bind,
      Except.bind] at htm

private theorem elect_ok {A : List Assumption} {t : TState} {ty : Option DType}
    {dst : Option Nat} {p : Nat} {f : Fault} (hlane : laneOf L g < 32)
    (htm : eventTmpl A L g t (.warp ⟨.elect, ty, [dst, some p], [], some (.imm (-1))⟩) =
      .ub f) : False := by
  simp only [eventTmpl, warpTmpl_elect, electTmpl] at htm
  simp [readBits, truncBits, electMember, hlane, pure, Except.pure] at htm
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one] at htm
  simp [hlane] at htm

private theorem tm_shfl {k : Fin 14} {i tt : Nat} {base : Value} {t : TState} {ins : Instr}
    {f : Fault} (h : AtD L g ⟨.shfl k, i, tt, base⟩ t)
    (hc : kernel.code[(Site.shfl k).pc]? = some ins)
    (htm : eventTmpl asms L g t ins.op = .ub f) (hbl : L.block % 32 = 0) : False := by
  have hR := atD_regs h
  fin_cases k <;> (have hx := code_eqB (by decide) hc; subst hx) <;>
    simp only [reduceMCode, Int.ofNat_eq_natCast] at htm
  · have hr : t.regs (shflSrc 0) = some (b32 (kLo L (kvSlot L i 0))) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 1) = some (b32 0) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 2) = some (b32 128) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 3) = some (b32 64) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 4) = some (b32 (vLo L (kvSlot L i (1 + 2 * tt)))) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 5) = some (b32 256) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 6) = some (b32 (kLo L (kvSlot L i (2 + 2 * tt)))) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 7) = some (b32 192) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 8) = some (b32 384) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 9) = some (b32 64) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 10) = some (b32 (vLo L (kvSlot L i (1 + 2 * tt)))) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 11) = some (b32 256) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 12) = some (b32 192) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  · have hr : t.regs (shflSrc 13) = some (b32 384) := reg_tblB hR
    simp only [shflSrc] at hr
    exact shfl_ok (by rw [hr]; rfl) hbl htm

private theorem tm_elM {b : Fin 8} {t : TState} {ins : Instr} {f : Fault}
    (hc : kernel.code[(Site.elM b).pc]? = some ins)
    (htm : eventTmpl asms L g t ins.op = .ub f) (hlane : laneOf L g < 32) : False := by
  fin_cases b <;> (have hx := code_eqB (by decide) hc; subst hx) <;>
    simp only [reduceMCode] at htm <;> exact elect_ok hlane htm

private theorem tm_elC {c : Fin 12} {t : TState} {ins : Instr} {f : Fault}
    (hc : kernel.code[(Site.elC c).pc]? = some ins)
    (htm : eventTmpl asms L g t ins.op = .ub f) (hlane : laneOf L g < 32) : False := by
  fin_cases c <;> (have hx := code_eqB (by decide) hc; subst hx) <;>
    simp only [reduceMCode] at htm <;> exact elect_ok hlane htm

/-- **No MMA site's template is undefined behaviour.** -/
theorem tmplOk (hpre : Pre P L mem0) (hg : g < L.threads) : (machine L g).TmplOk := by
  rintro ⟨site, i, tt, base⟩ t ins hat hi hc f htm
  change AtD L g ⟨site, i, tt, base⟩ t at hat
  change kernel.code[site.pc]? = some ins at hc
  have hev : Ev L g ⟨site, i, tt, base⟩ ⟨site.pc, .ub f⟩ :=
    site_event hpre hg (d := ⟨site, i, tt, base⟩) (o := none) hat hi hc
      (by rw [htm]; exact ⟨rfl, rfl⟩)
  have hbl : L.block % 32 = 0 := by rw [hpre.block]
  have hlane : laneOf L g < 32 := by unfold laneOf; omega
  obtain ⟨hsb, hal⟩ := shb hpre
  have hv512 : Tmem.validColumns 512 = true := by decide
  obtain ⟨hpc, hs, ha, hflt, hB, hR⟩ := hat
  cases site with
  | shfl k => exact tm_shfl ⟨hpc, hs, ha, hflt, hB, hR⟩ hc htm hbl
  | elM b => exact tm_elM hc htm hlane
  | elC c => exact tm_elC hc htm hlane
  | setMaxReg =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCode, Int.ofNat_eq_natCast]
        at htm
    simp [eventTmpl, SetMaxNReg.tmpl, SetMaxNReg.validCount] at htm
  | alloc =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCode, Int.ofNat_eq_natCast]
        at htm
    have h337 : t.regs 337 = some (b32 (L.sharedBase + 0)) := by rw [hB.smem, Prologue.sb]
    have he := effAddr_shared_off (L := L) (g := g) (k := 328) h337
      (show L.sharedBase + 0 + 328 < 2 ^ 32 by omega)
    have h861 : t.regs rCols = some (b32 512) := reg_tblB hR
    simp only [eventTmpl, tcTmpl, he] at htm
    simp [
      readBits_b32 h861 (by decide), hbl, ofExec, bind, Except.bind, pure, Except.pure, hv512,
      show (L.sharedBase + 0 + 328) % 4 = 0 by omega] at htm
    split_ifs at htm <;> cases htm
  | allocWrite =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCode, Int.ofNat_eq_natCast]
        at htm
    have h337 : t.regs 337 = some (b32 (L.sharedBase + 0)) := by rw [hB.smem, Prologue.sb]
    have he := effAddr_shared_off (L := L) (g := g) (k := 328) h337
      (show L.sharedBase + 0 + 328 < 2 ^ 32 by omega)
    have h861 : t.regs rCols = some (b32 512) := reg_tblB hR
    simp only [eventTmpl, tcTmpl, he] at htm
    simp [
      readBits_b32 h861 (by decide), hbl, ofExec, bind, Except.bind, pure, Except.pure, hv512,
      show (L.sharedBase + 0 + 328) % 4 = 0 by omega] at htm
    split_ifs at htm <;> cases htm
  | bar0 =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCode, Int.ofNat_eq_natCast]
        at htm
    rw [barSyncN_imm_tmpl (id := 2) (cnt := 416) (by decide) (by decide)] at htm
    cases htm
  | bar1 =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCode, Int.ofNat_eq_natCast]
        at htm
    rw [barSyncN_imm_tmpl (id := 2) (cnt := 416) (by decide) (by decide)] at htm
    cases htm
  | relinquish =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCode, Int.ofNat_eq_natCast]
        at htm
    simp [eventTmpl, tcTmpl, hbl, ofExec, pure, Except.pure] at htm
  | exit =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCode, Int.ofNat_eq_natCast]
        at htm
    cases htm
  | ldBase =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCode, Int.ofNat_eq_natCast]
        at htm
    have h337 : t.regs 337 = some (b32 (L.sharedBase + 0)) := by rw [hB.smem, Prologue.sb]
    have he := effAddr_shared_off (L := L) (g := g) (k := 328) h337
      (show L.sharedBase + 0 + 328 < 2 ^ 32 by omega)
    simp only [eventTmpl] at htm
    rw [memTmpl_direct_weakLoad rfl rfl rfl rfl rfl] at htm
    simp only [loadTmpl, he, bind, Except.bind] at htm
    rw [elemAcc_ok (by decide) (by show (L.sharedBase + 0 + 328) % 4 = 0; omega)] at htm
    simp at htm
  | dealloc =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCode, Int.ofNat_eq_natCast]
        at htm
    have h960 : t.regs rDeCols = some (b32 512) := reg_tblB hR
    have h379 : t.regs rBase = some base := reg_tblB hR
    obtain ⟨x, hx⟩ := readBits_base (L := L) (g := g) h379 (hi.2 rfl)
    unfold eventTmpl at htm
    simp [tcTmpl, hx, readBits_b32 h960 (by decide), hbl, ofExec, bind, Except.bind, pure,
      Except.pure, hv512] at htm
  | shflQ =>
    have hx := code_eqB (by decide) hc; subst hx; simp only [reduceMCode, Int.ofNat_eq_natCast]
        at htm
    have hr : t.regs rQSrc = some (b32 (qLo L false)) := reg_tblB hR
    exact shfl_ok (by rw [hr]; rfl) hbl htm
  | _ => simp [Ev, isMma] at hev

end Main
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Mma
