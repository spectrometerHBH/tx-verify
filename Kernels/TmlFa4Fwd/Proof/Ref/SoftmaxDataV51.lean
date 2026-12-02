-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
public import Kernels.TmlFa4Fwd.Data.Shard3Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard4
public import Kernels.TmlFa4Fwd.Data.Shard4Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard5
public import Kernels.TmlFa4Fwd.Data.Shard5Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.Hw.Register.RegisterFrame
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tc
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.Step.Combinators
public import Lemmas.V5.Step.OutRun
import Tactics.PccClose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

import Tactics.KernelRfl
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxDataV5Base

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert
noncomputable section
set_option maxRecDepth 8192

/-! ### dB: `kNeg` preservation through the P-part sites, and `rNegScale` at `narr .first` -/

private theorem dB_neg : dstS 4398 = 1230 := by decide +kernel

private theorem dB_ev {R : List (Nat × Nat)} {pc : Nat} {t u : TState}
    (hpc : t.pc = pc) (hR : okNext R pc = true ∧ okNext R (pc + 1) = true)
    (hu : u.pc = t.pc ∨ u.pc = t.pc + 1) (hreg : u.regs 1230 = t.regs 1230) :
    okNext R u.pc = true ∧ ∀ r ∈ kNeg, u.regs r = t.regs r := by
  refine ⟨?_, fun r hr => ?_⟩
  · rcases hu with h | h <;> rw [h, hpc]
    exacts [hR.1, hR.2]
  · simp only [kNeg, List.mem_singleton] at hr; subst hr; rw [dB_neg]; exact hreg

private theorem dB_hD {p : Params} {L : Launch} {g : Nat} {d : D}
    (hneg : ∀ t, DataAt0' p L g d t → t.regs rNegScale = some (negS p))
    (hsucc : ∀ e d', succ p L g d e = some (some d') → ∀ t,
      t.regs rNegScale = some (negS p) → DataAt0' p L g d' t) :
    ∀ {t e d'}, AtD p L g d t → succ p L g d e = some (some d') →
      ∀ t', (∀ r ∈ kNeg, t'.regs r = t.regs r) → DataAt0' p L g d' t' :=
  fun hat hn t' he => hsucc _ _ hn t' (neg_frame (hneg _ hat.2.1) (fun _ h => h) he)

local macro "dB_cn" : tactic => `(tactic|
  exact dB_canon rfl (fun _ _ h => by cases h) (fun _ _ h => by simp only [Control.midOk] at h))

local macro "dB_succ" : tactic => `(tactic| (
  intro e d' hn t h
  simp only [succ, dataTag, Control.succ, erase, pstNext] at hn
  (repeat' split at hn) <;>
    (try simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at *) <;>
    subst_vars <;> (first | exact h | (split <;> exact h))))

/-- The union of the closed regions after the P-part sites (`kNeg` is never written there). -/
private def dB_R : List (Nat × Nat) :=
  [(4827, 4835), (4836, 4844), (4846, 4847), (4848, 4856), (4860, 4867), (4868, 4874),
    (5684, 6508), (6509, 6517), (6518, 6526), (6528, 6532), (6533, 6541), (6545, 6552),
    (6553, 6558), (6892, 7416), (7417, 7425), (7426, 7434), (7436, 7437), (7438, 7446),
    (7450, 7457), (7458, 7463)]

private theorem dB_Rok : regionOk dB_R kNeg = true := by decide +kernel

local macro "dB_go " pc:term:max h:term : tactic => `(tactic|
  exact dB_ev (pc := $pc) ($h).1.1 (by decide +kernel) (by simp [PTX.next, setReg, mbarStateDest])
    (by simp [PTX.next, setReg, mbarStateDest, Function.update]))

theorem dataStep_pws {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.pws r, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  have hm : ∀ t, readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) :=
    fun _ => by pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_6)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard4.code_bar_6 Shard4.code_bar_6 (hm _) hmem hf
    obtain rfl := Option.some.inj ho.symm
    dB_go 4858 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_9)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_9 Shard5.code_bar_9 (hm _) hmem hf
    obtain rfl := Option.some.inj ho.symm
    dB_go 6543 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_11)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_11 Shard5.code_bar_11 (hm _) hmem hf
    obtain rfl := Option.some.inj ho.symm
    dB_go 7448 hat

theorem dataStep_pwst {p : Params} {L : Launch} {g : Nat} (r : Rd) (j : Fin 2) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.pwst r j, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  cases r <;> fin_cases j
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_22)
    obtain ⟨_, rfl⟩ := DataProof.fires_tcWaitSt_cont hf; dB_go 4845 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_24)
    obtain ⟨_, rfl⟩ := DataProof.fires_tcWaitSt_cont hf; dB_go 4857 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_32)
    obtain ⟨_, rfl⟩ := DataProof.fires_tcWaitSt_cont hf; dB_go 6527 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_34)
    obtain ⟨_, rfl⟩ := DataProof.fires_tcWaitSt_cont hf; dB_go 6542 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_42)
    obtain ⟨_, rfl⟩ := DataProof.fires_tcWaitSt_cont hf; dB_go 7435 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_44)
    obtain ⟨_, rfl⟩ := DataProof.fires_tcWaitSt_cont hf; dB_go 7447 hat

theorem dataStep_parr {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.parr r, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_11)
    obtain rfl := DataProof.fires_mbarArrive_cont hf; dB_go 4847 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_14)
    obtain rfl := DataProof.fires_mbarArrive_cont hf; dB_go 6532 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_16)
    obtain rfl := DataProof.fires_mbarArrive_cont hf; dB_go 7437 hat

theorem dataStep_parr2 {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.parr2 r, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarArrive_12)
    obtain rfl := DataProof.fires_mbarArrive_cont hf; dB_go 4867 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_15)
    obtain rfl := DataProof.fires_mbarArrive_cont hf; dB_go 6552 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_mbarArrive_17)
    obtain rfl := DataProof.fires_mbarArrive_cont hf; dB_go 7457 hat

theorem dataStep_pel {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) :
    Step0 p L g ⟨.pel r, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_elect_58)
    obtain ⟨_, _, _, -, rfl⟩ := DataProof.fires_elect_cont hf; dB_go 4859 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_elect_59)
    obtain ⟨_, _, _, -, rfl⟩ := DataProof.fires_elect_cont hf; dB_go 6544 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_elect_60)
    obtain ⟨_, _, _, -, rfl⟩ := DataProof.fires_elect_cont hf; dB_go 7449 hat

theorem dataStep_stat {p : Params} {L : Launch} {g : Nat} (pl : Bool) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.stat pl, v, k, acc⟩ := by
  refine dstep_canon (by dB_cn) ?_
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · dB_succ
  cases pl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_12)
    obtain ⟨-, rfl⟩ := DataProof.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    dB_go 5682 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_13)
    obtain ⟨-, rfl⟩ := DataProof.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    dB_go 6890 hat

private theorem dB_pst0 {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) : ∀ e d', succ p L g ⟨.pst r 0, v, k, acc⟩ e = some (some d') →
      ∀ t, t.regs rNegScale = some (negS p) → DataAt0' p L g d' t := by
  intro e d' hn t h
  cases r
  all_goals
    simp only [succ, dataTag, Control.succ, erase, pstNext] at hn
    by_cases hk : k = 0 <;> simp [hk] at hn <;> subst hn <;> exact h

private theorem dB_pst_first {p : Params} {L : Launch} {g : Nat} (q : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.pst .first q, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with
      rfl | rfl | rfl | rfl
    · exact dB_pst0 _ v k acc
    all_goals dB_succ
  fin_cases q
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_19)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 4826 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_20)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 4835 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_21)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 4844 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_23)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 4856 hat

private theorem dB_pst_bias {p : Params} {L : Launch} {g : Nat} (q : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.pst .bias q, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with
      rfl | rfl | rfl | rfl
    · exact dB_pst0 _ v k acc
    all_goals dB_succ
  fin_cases q
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_29)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 6508 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_30)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 6517 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_31)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 6526 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_33)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 6541 hat

private theorem dB_pst_plain {p : Params} {L : Launch} {g : Nat} (q : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.pst .plain q, v, k, acc⟩ := by
  refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
    (dB_hD ?_ ?_)
  rotate_left
  · exact fun _ h => h
  · rcases (by fin_cases q <;> simp : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with
      rfl | rfl | rfl | rfl
    · exact dB_pst0 _ v k acc
    all_goals dB_succ
  fin_cases q
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_39)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 7416 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_40)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 7425 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_41)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 7434 hat
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_43)
    have hcont := DataProof.fires_tcSt_cont hf
    split_ifs at hcont <;> obtain ⟨-, rfl⟩ := hcont <;> dB_go 7446 hat

theorem dataStep_pst {p : Params} {L : Launch} {g : Nat} (r : Rd) (q : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.pst r q, v, k, acc⟩ := by
  cases r
  · exact dB_pst_first q v k acc
  · exact dB_pst_bias q v k acc
  · exact dB_pst_plain q v k acc

private def dB_negOp : Op :=
  .float { op := .neg, ty := ⟨.f32, 1⟩, dsts := [some 1230], srcs := [.reg 7132] }

/-- `neg.f32` at pc 4398 of the scale word writes `negS p` (`Pre.scales`: a positive finite
binary32 number). -/
private theorem dB_negTau {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {u : TState} (hpc : u.pc = 4398) (hf : u.fault = none)
    (hr : u.regs 7132 = some (w32 (paramW p.scaleLog2Bits))) :
    Tau kernel Assumptions.all L g u (PTX.next (setReg u 1230 (negS p))) := by
  obtain ⟨s, -, hs, -, hs0, -⟩ := hp.scales
  have h32 := (hp.values (12, p.scaleLog2Bits) (by simp [Params.scalarWords])).1
  have hcl : classify .f32 (.bits 32 (truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits))) =
      .ok (FVal.fin s) := by
    have hx : (truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits)).toNat = p.scaleLog2Bits := by
      simp only [truncBits, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : p.scaleLog2Bits < 2 ^ 64), Nat.mod_eq_of_lt h32,
        Nat.mod_eq_of_lt (by omega : p.scaleLog2Bits < 2 ^ 64)]
    have hs' := hs
    rw [← hx] at hs'
    simp only [f32Value, FloatFmt.decode, Option.bind_eq_some_iff] at hs'
    obtain ⟨w, hw, hn⟩ := hs'
    have hb : (Value.bits 32 (truncBits 32 (BitVec.ofNat 64 p.scaleLog2Bits))).bytes =
      FloatFmt.f32.bytes := rfl
    cases w with
    | zero _ =>
      simp only [FVal.num, Option.some.injEq] at hn; subst hn; exact absurd hs0 (lt_irrefl 0)
    | fin q =>
      simp only [FVal.num, Option.some.injEq] at hn
      subst hn
      simp [classify, Value.bitPattern, hb, hw, pure, Except.pure]
    | inf _ => simp [FVal.num] at hn
    | nan _ => simp [FVal.num] at hn
  have hneg : negS p = .float .f32 ((-s : ℚ) : ℝ) := by simp [negS, scl, hs]
  have hcode : kernel.code[4398]? = some ⟨none, dB_negOp⟩ := sAt_kernel (by rfl)
  have hseg : SegFreeAt Assumptions.numeric L g u := fun a ha =>
    Assumptions.numeric_segSites a ha L g u (by rw [hpc]; decide)
  unfold Tau out
  rw [hf, hpc, hcode]
  simp only [guardHolds, pure, Except.pure]
  rw [Assumptions.execLocalA_all_eq_numeric, hseg.exec, hneg]
  have hrule : (Assumptions.numeric.findSome? fun a => a.localRule L g u dB_negOp) = none := by
    rfl
  simp only [execLocalRule, hrule]
  simp [execLocal, Op.rule, FloatInstr.rule, execFloat, boolCombine,
    readValue, readReg, hr, floatLane, hcl, FloatInstr.lane, FloatInstr.ieee, FloatInstr.flushIn,
    FVal.negate, FVal.toValue, bind, Except.bind, pure, Except.pure, dB_negOp, Op.isLocal]

private theorem dB_R1ok : regionOk [(4399, 4826)] kNeg = true := by decide +kernel

private theorem dB_narr_first {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (v : V) (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.narr .first, v, k, acc⟩ := by
  intro t e u d' ins hat _ hc hf hn
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_5)
  obtain rfl := DataProof.fires_barArrive_cont hf
  simp only [code, succ, dataTag, Control.succ, erase, Option.map_some, Option.some.injEq] at hn
  subst hn
  have hti := hat.1.2.2.2.2.2.2.2.2.1
  have h7132 : t.regs 7132 = some (w32 (paramW p.scaleLog2Bits)) := by
    have h := hti.2.2.2.2.2.2.2.2.2.2.2.2.2 (by show 3592 < 4397; decide)
    rwa [dstAt_eq (by decide +kernel), show dstS 3592 = 7132 by decide +kernel] at h
  have hpc : t.pc = 4397 := hat.1.1
  have htau := dB_negTau (g := g) hp (u := PTX.next t) (by simp [PTX.next, hpc]) hat.1.2.1
    (by simpa [PTX.next] using h7132)
  refine .inl fun t' hrt hst => ?_
  cases hrt using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd htau (not_tau_of_stops hst)
  | head h1 hrest =>
    obtain rfl := tau_det h1 htau
    have hk := (rtg_keep dB_R1ok (by simp [PTX.next, setReg, hpc]; decide +kernel) hrest).2
      1230 (by simp [kNeg, dB_neg])
    show t'.regs rNegScale = some (negS p)
    rw [rNegScale_eq, dB_neg, hk]
    simp [PTX.next, setReg]

theorem dataStep_narr {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (r : Rd) (v : V) (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.narr r, v, k, acc⟩ := by
  cases r
  · exact dB_narr_first hp v k acc
  · refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
      (dB_hD ?_ ?_)
    rotate_left
    · exact fun _ h => h
    · dB_succ
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_8)
    obtain rfl := DataProof.fires_barArrive_cont hf; dB_go 5683 hat
  · refine dstep_keep (p := p) (L := L) (g := g) dB_R kNeg dB_Rok (fun ins hat hc hf => ?_)
      (dB_hD ?_ ?_)
    rotate_left
    · exact fun _ h => h
    · dB_succ
    obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_10)
    obtain rfl := DataProof.fires_barArrive_cont hf; dB_go 6891 hat

/-! ### Score loads (`sld r c`, `sldw c`): data steps -/

private theorem dS_tau_pack {L : Launch} {g d a b : Nat} {x y : ℝ} {t : TState}
    (hcode : kernel.code[t.pc]? = some ⟨none, .move ⟨.pack, .int .b 64, [some d],
      [.reg a, .reg b]⟩⟩)
    (hsw : t.pc ∉ Assumptions.swExp2Sites) (hflt : t.fault = none)
    (ha : t.regs a = some (.float .f32 x)) (hb : t.regs b = some (.float .f32 y)) :
    Tau kernel Assumptions.all L g t
      (PTX.next (setReg t d (.pair (.float .f32 x) (.float .f32 y)))) := by
  have hex : execLocalA Assumptions.all L g t
      (.move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩) =
      .ok (PTX.next (setReg t d (.pair (.float .f32 x) (.float .f32 y)))) := by
    have hx : (Value.float .f32 x).bytes = 4 := rfl
    have hy : (Value.float .f32 y).bytes = 4 := rfl
    rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hsw rfl]
    simp [hx, hy, execLocalA_nil, execLocal, Op.rule, MoveInstr.rule, execMove, DType.width,
      readValue, readReg, ha, hb, bind, Except.bind, pure, Except.pure, setReg, joinValue]
  unfold Tau out
  simp only [hflt, hcode, guardHolds]
  rw [hex]; rfl

private def dS_isPack (ins : Instr) (d a b : Nat) : Bool :=
  match ins.guard, ins.op with
  | none, .move m => decide (m = ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩)
  | _, _ => false

private theorem dS_isPack_eq {ins : Instr} {d a b : Nat} (h : dS_isPack ins d a b = true) :
    ins = ⟨none, .move ⟨.pack, .int .b 64, [some d], [.reg a, .reg b]⟩⟩ := by
  rcases ins with ⟨gd, op⟩
  cases gd with
  | some _ => simp [dS_isPack] at h
  | none => cases op <;> simp [dS_isPack] at h; rw [h]

/-- The 16 packs after a score load at `pc0`: shape, no `swExp2` site, sources disjoint from
destinations, destinations pairwise distinct. -/
private def dS_packOk (pc0 : Nat) : Bool :=
  (List.range 16).all fun j =>
    (match sAt (pc0 + 16 - j) with
     | some ins =>
       dS_isPack ins (dstS (pc0 + 16 - j)) (tcDstS pc0 (2 * j)) (tcDstS pc0 (2 * j + 1))
     | none => false) &&
    !Assumptions.swExp2Sites.contains (pc0 + 16 - j) &&
    (List.range 32).all (fun i => tcDstS pc0 i != dstS (pc0 + 16 - j)) &&
    (List.range 16).all (fun j' => j' == j || dstS (pc0 + 16 - j') != dstS (pc0 + 16 - j))

private abbrev dS_pv (xs : Nat → ℝ) (j : Nat) : Value :=
  .pair (.float .f32 (xs (2 * j))) (.float .f32 (xs (2 * j + 1)))

private theorem dS_packs_aux {L : Launch} {g pc0 : Nat} (hok : dS_packOk pc0 = true)
    {xs : Nat → ℝ} {t0 : TState} (hpc : t0.pc = pc0 + 1) (hf : t0.fault = none)
    (hv : ∀ i < 32, t0.regs (tcDstS pc0 i) = some (.float .f32 (xs i))) :
    ∀ n ≤ 16, ∃ tn, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 tn ∧
      tn.pc = pc0 + 1 + n ∧ tn.fault = none ∧
      (∀ j < 16, 16 ≤ j + n → tn.regs (dstS (pc0 + 16 - j)) = some (dS_pv xs j)) ∧
      (∀ r, (∀ j < 16, 16 ≤ j + n → r ≠ dstS (pc0 + 16 - j)) →
        tn.regs r = t0.regs r) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨t0, .refl, hpc, hf, fun j hj h => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨tn, hrt, hpcn, hfn, hpv, hfr⟩ := ih (by omega)
    have hrow := List.all_eq_true.mp hok (15 - n) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrow
    obtain ⟨⟨⟨hpk, hsw⟩, hsrc⟩, hdist⟩ := hrow
    have hpcj : pc0 + 16 - (15 - n) = tn.pc := by omega
    rw [hpcj] at hpk hsw
    cases hs : sAt tn.pc with
    | none => rw [hs] at hpk; cases hpk
    | some ins =>
      rw [hs] at hpk
      have hcode := sAt_kernel hs
      rw [dS_isPack_eq hpk] at hcode
      have hsrc' : ∀ i < 32, ∀ j < 16, tcDstS pc0 i ≠ dstS (pc0 + 16 - j) := by
        intro i hi j hj
        have hr := List.all_eq_true.mp hok j (List.mem_range.mpr hj)
        simp only [Bool.and_eq_true] at hr
        have := List.all_eq_true.mp hr.1.2 i (List.mem_range.mpr hi)
        simpa using this
      have hval : ∀ i < 32, tn.regs (tcDstS pc0 i) = some (.float .f32 (xs i)) := fun i hi =>
        (hfr _ fun j hj _ => hsrc' i hi j hj).trans (hv i hi)
      have htau := dS_tau_pack (L := L) (g := g) hcode
        (by simpa [List.contains_iff_mem] using hsw) hfn
        (hval (2 * (15 - n)) (by omega)) (hval (2 * (15 - n) + 1) (by omega))
      refine ⟨_, hrt.tail htau, by simp [PTX.next, setReg, hpcn]; omega, by
        simp [PTX.next, setReg, hfn], ?_, ?_⟩
      · intro j hj hjn
        by_cases hjj : j = 15 - n
        · subst hjj; rw [hpcj]; simp [PTX.next, setReg]
        · have hne : dstS (pc0 + 16 - j) ≠ dstS (tn.pc) := by
            rw [← hpcj]
            have := List.all_eq_true.mp hdist j (List.mem_range.mpr hj)
            simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
            rcases this with h | h
            · exact absurd h hjj
            · exact h
          simp only [PTX.next, setReg]
          rw [Function.update_of_ne hne]
          exact hpv j hj (by omega)
      · intro r hr
        simp only [PTX.next, setReg]
        rw [Function.update_of_ne (by rw [← hpcj]; exact hr _ (by omega) (by omega))]
        exact hfr r fun j hj hjn => hr j hj (by omega)

private theorem dS_after {L : Launch} {g : Nat} {u t1 t' : TState}
    (h1 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1)
    (h2 : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t')
    (hs : Stops kernel Assumptions.all L g t') :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) t1 t' := by
  rcases rtg_tau_total h1 h2 with h | h
  · exact h
  · rcases Relation.ReflTransGen.cases_head h with rfl | ⟨d, hd, -⟩
    · exact .refl
    · exact (not_tau_of_stops hs hd).elim


private theorem dS_setRegs_get {t : TState} : ∀ {ds : List Nat} {vals : List Value},
    ds.Nodup → vals.length = ds.length → ∀ i < ds.length,
      (setRegs t ds vals).regs (ds.getD i 0) = some (vals.getD i (.pred false)) := by
  intro ds
  induction ds generalizing t with
  | nil => intro _ _ _ i hi; simp at hi
  | cons d ds ih =>
    intro vals hnd hl i hi
    cases vals with
    | nil => simp at hl
    | cons v vs =>
      simp only [setRegs]
      rcases List.nodup_cons.mp hnd with ⟨hd, hnd'⟩
      cases i with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [DataProof.setRegs_get_not_mem _ _ _ _ hd]
        simp [setReg]
      | succ i =>
        simp only [List.getD_cons_succ]
        exact ih hnd' (by simpa using hl) i (by simpa using hi)

private theorem dS_flAll_get {vals : List Value} {xs : Nat → ℝ} (h : flAll vals = some xs)
    {i : Nat} (hi : i < vals.length) : vals.getD i (.pred false) = .float .f32 (xs i) := by
  unfold flAll at h
  split at h
  · rename_i hall
    obtain rfl := Option.some.inj h
    have hs := List.all_eq_true.mp hall _ (List.getElem_mem hi)
    dsimp only
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    revert hs
    cases vals[i] with
    | float fmt x => cases fmt <;> simp [fl32]
    | _ => simp [fl32]
  · cases h

private theorem dS_tcDstS {pc0 : Nat} {ds : List Nat} {ta : Nat} {sh : TcShape}
    (hs : sAt pc0 = some ⟨none, .tcLd ds ta sh none⟩) (i : Nat) :
    tcDstS pc0 i = ds.getD i 0 := by
  simp [tcDstS, hs, tcDstOf]

/-- The local region after the packs of score load `(r, c)`, up to the next site. -/
private def dS_R : Rd → Fin 4 → List (Nat × Nat)
  | .first, 0 => [(3445, 3446)]
  | .first, 2 => [(3480, 3481)]
  | .bias, 3 => [(5180, 5181)]
  | .plain, 3 => [(6747, 6890)]
  | _, _ => []

private def dS_chk (r : Rd) (c : Fin 4) : Bool :=
  (match sAt (Site.sld r c).pc with
   | some ins => dS_ldOk (kPairs r ++ kNeg) ins
   | none => false) &&
  dS_packOk (Site.sld r c).pc &&
  regionOk (dS_R r c) (kPairs r ++ kNeg) && okNext (dS_R r c) ((Site.sld r c).pc + 17) &&
  stopAt (Site.sld r c).pc && !(kPairs r).contains (dstS 4398)

private theorem dS_chk_all (r : Rd) (c : Fin 4) : dS_chk r c = true := by
  revert c; cases r <;> decide +kernel

private theorem dS_nodup (r : Rd) : (kPairs r).Nodup := by
  cases r <;> decide +kernel

private theorem dS_pairs_ne {r : Rd} {c c' : Fin 4} (h : c' ≠ c) (j j' : Fin 16) :
    rScorePair r c' j ≠ rScorePair r c j' := by
  have hnd := dS_nodup r
  unfold kPairs at hnd
  rw [List.nodup_flatMap] at hnd
  have hdis := @List.Pairwise.forall _ _ _ ⟨fun _ _ hab => List.Disjoint.symm hab⟩ hnd.2 c'
    (List.mem_finRange c') c (List.mem_finRange c) h
  rw [rScorePair_eq, rScorePair_eq]
  intro heq
  exact hdis (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)
    (List.mem_map.mpr ⟨j', List.mem_finRange _, heq.symm⟩)

private theorem dS_prefix {r : Rd} {c : Fin 4} {v v' : V} {xs : Nat → ℝ} {t t1 t' : TState}
    (hold : ScorePairsPrefix r v c.val t)
    (hsv : ∀ c', c' ≠ c → v'.sv c' = v.sv c') (hsc : v'.sv c = xs)
    (hnew : ∀ j : Fin 16, t1.regs (rScorePair r c j) = some (dS_pv xs j.val))
    (hold1 : ∀ c', c' ≠ c → ∀ j, t1.regs (rScorePair r c' j) = t.regs (rScorePair r c' j))
    (hk : ∀ x ∈ kPairs r, t'.regs x = t1.regs x) :
    ScorePairsPrefix r v' (c.val + 1) t' := by
  intro c' hc' j
  rw [hk _ (pairs_mem r c' j)]
  by_cases h : c' = c
  · subst h; rw [hnew j, hsc]
  · have hlt : c'.val < c.val := by
      have := Fin.val_ne_of_ne h; omega
    rw [hold1 c' h j, hold c' hlt j, hsv c' h]

private theorem dS_hnew {r : Rd} {c : Fin 4} {xs : Nat → ℝ} {t1 : TState}
    (hpv : ∀ j < 16, 16 ≤ j + 16 →
      t1.regs (dstS ((Site.sld r c).pc + 16 - j)) = some (dS_pv xs j)) :
    ∀ j : Fin 16, t1.regs (rScorePair r c j) = some (dS_pv xs j.val) := fun j => by
  rw [rScorePair_eq]; exact hpv j.val j.isLt (by omega)

private theorem dS_hold1 {r : Rd} {c : Fin 4} {t0 t1 : TState}
    (hfr : ∀ x, (∀ j < 16, 16 ≤ j + 16 → x ≠ dstS ((Site.sld r c).pc + 16 - j)) →
      t1.regs x = t0.regs x) (c' : Fin 4) (h : c' ≠ c) (j : Fin 16) :
    t1.regs (rScorePair r c' j) = t0.regs (rScorePair r c' j) :=
  hfr _ fun j' hj' _ => by
    have := dS_pairs_ne (r := r) h j ⟨j', hj'⟩
    rwa [rScorePair_eq (c := c)] at this

private theorem dS_neg16 {r : Rd} {c : Fin 4} {t0 t1 : TState}
    (hnk : (kPairs r).contains (dstS 4398) = false)
    (hfr : ∀ x, (∀ j < 16, 16 ≤ j + 16 → x ≠ dstS ((Site.sld r c).pc + 16 - j)) →
      t1.regs x = t0.regs x) : t1.regs rNegScale = t0.regs rNegScale :=
  hfr _ fun j hj _ heq => by
    have hm := pairs_mem r c ⟨j, hj⟩
    rw [rScorePair_eq] at hm
    have hm' : dstS ((Site.sld r c).pc + 16 - j) ∈ kPairs r := hm
    rw [rNegScale_eq] at heq
    rw [heq, List.contains_iff_mem.mpr hm'] at hnk
    cases hnk

private theorem dS_sld_fb {p : Params} {L : Launch} {g : Nat} (r : Rd) (hr : r ≠ .plain)
    (c : Fin 4) (v : V) :
    Step0 p L g (D.mk' (.sld r c) v) := by
  intro t e u d' ins hat _ hc hf hn
  have hchk := dS_chk_all r c
  simp only [dS_chk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨hld, hpk⟩, hreg⟩, hnx⟩, -⟩, hnk⟩ := hchk
  have hpc : t.pc = (Site.sld r c).pc := hat.1.1
  cases hs : sAt (Site.sld r c).pc with
  | none => rw [hs] at hld; cases hld
  | some ins0 =>
  rw [hs] at hld
  obtain ⟨ds, ta, sh, rfl, hsh, hlen, hnd, hdisj⟩ := dS_ldOk_spec hld
  obtain rfl := Option.some.inj (hc.symm.trans (sAt_kernel hs))
  have hcont := DataProof.fires_tcLd_cont hsh hf
  rw [hpc, DataProof.tcLdWait_first_bias r c hr] at hcont
  simp only [Bool.false_eq_true, ↓reduceIte] at hcont
  obtain ⟨a, vals, hvl, rfl, rfl⟩ := hcont
  simp only [code, succ, dataTag] at hn
  cases hfl : flAll vals with
  | none => simp [hfl] at hn
  | some xs =>
  simp only [hfl] at hn
  have hd' : d' = D.mk' (if c.val = 3 then afterLoads r else .sld r (c + 1))
      { v with sv := Function.update v.sv c xs } := by
    cases r with
    | plain => exact absurd rfl hr
    | first => simp only [Option.some.injEq] at hn; exact hn.symm
    | bias => simp only [Option.some.injEq] at hn; exact hn.symm
  subst hd'
  have hskel := DataProof.setRegs_skel (PTX.next t) ds vals
  have hv : ∀ i < 32, (setRegs (PTX.next t) ds vals).regs (tcDstS (Site.sld r c).pc i) =
      some (.float .f32 (xs i)) := by
    intro i hi
    rw [dS_tcDstS hs, dS_setRegs_get hnd (by omega) i (by omega), dS_flAll_get hfl (by omega)]
  have hds : ∀ x ∈ kPairs r ++ kNeg, (setRegs (PTX.next t) ds vals).regs x = t.regs x :=
    fun x hx => DataProof.setRegs_get_not_mem _ _ _ _ (hdisj x hx)
  obtain ⟨t1, hrt1, hpc1, -, hpv, hfr⟩ := dS_packs_aux (L := L) (g := g) hpk
    (t0 := setRegs (PTX.next t) ds vals) (by rw [hskel.1]; simp [PTX.next, hpc])
    (by rw [hskel.2.1]; exact hat.1.2.1) hv 16 le_rfl
  refine .inl fun t' hrt hst => ?_
  have hk := (rtg_keep hreg (by rw [hpc1]; exact hnx) (dS_after hrt1 hrt hst)).2
  have hpre : ScorePairsPrefix r { v with sv := Function.update v.sv c xs } (c.val + 1) t' :=
    dS_prefix hat.2.1.1 (fun c' h => Function.update_of_ne h _ _) (Function.update_self ..)
      (dS_hnew hpv)
      (fun c' h j => (dS_hold1 hfr c' h j).trans (hds _ (by simp [pairs_mem])))
      (fun x hx => hk x (by simp [hx]))
  have hneg : r ≠ .first → t'.regs rNegScale = some (negS p) := fun h1 =>
    (hk _ (by simp [neg_mem])).trans ((dS_neg16 hnk hfr).trans
      ((hds _ (by simp [neg_mem])).trans (hat.2.1.2 h1)))
  split
  · rename_i h3
    have hc3 : c.val + 1 = 4 := by omega
    rw [hc3] at hpre
    cases r with
    | plain => exact absurd rfl hr
    | first => exact ⟨hpre, fun h => by cases h⟩
    | bias => exact ⟨hpre, fun _ => hneg (by decide)⟩
  · rename_i h3
    have hc1 : (c + 1).val = c.val + 1 := by
      have h3' : c.val < 3 := by omega
      exact Fin.val_add_one_of_lt (Fin.lt_def.mpr h3')
    refine ⟨by rw [hc1]; exact hpre, hneg⟩

private theorem dS_sld_plain {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    Step0 p L g (D.mk' (.sld .plain c) v) := by
  intro t e u d' ins hat _ hc hf hn
  have hchk := dS_chk_all .plain c
  simp only [dS_chk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨hld, -⟩, -⟩, -⟩, hstop⟩, -⟩ := hchk
  have hpc : t.pc = (Site.sld .plain c).pc := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  cases hs : sAt (Site.sld .plain c).pc with
  | none => rw [hs] at hld; cases hld
  | some ins0 =>
  rw [hs] at hld
  obtain ⟨ds, ta, sh, rfl, hsh, hlen, hnd, hdisj⟩ := dS_ldOk_spec hld
  obtain rfl := Option.some.inj (hc.symm.trans (sAt_kernel hs))
  have hcont := DataProof.fires_tcLd_cont hsh hf
  rw [hpc, DataProof.tcLdWait_plain c] at hcont
  simp only [↓reduceIte, ← hpc, hsub] at hcont
  obtain ⟨a, vals, hvl, rfl, rfl⟩ := hcont
  simp only [code, succ, dataTag] at hn
  cases hfl : flAll vals with
  | none => simp [hfl] at hn
  | some xs =>
  simp only [hfl, Option.some.injEq] at hn
  subst hn
  refine .inl fun t' hrt _ => ?_
  have ht' : t' = { setRegs (PTX.next t) ds vals with pc := t.pc, sub := 1 } := by
    rcases Relation.ReflTransGen.cases_head hrt with h | ⟨d, hd, -⟩
    · exact h.symm
    · exact (not_tau_of_stopAt (by rw [hpc]; exact hstop) hd).elim
  subst ht'
  have hds : ∀ x ∈ kPairs .plain ++ kNeg, (setRegs (PTX.next t) ds vals).regs x = t.regs x :=
    fun x hx => DataProof.setRegs_get_not_mem _ _ _ _ (hdisj x hx)
  refine ⟨fun i => ?_, fun c' hc' j => ?_, ?_⟩
  · show (setRegs (PTX.next t) ds vals).regs _ = _
    rw [rLoaded, tcDstAt_eq (by rw [hs]; rfl), dS_tcDstS hs,
      dS_setRegs_get hnd (by omega) i.val (by omega), dS_flAll_get hfl (by omega)]
    simp
  · show (setRegs (PTX.next t) ds vals).regs _ = _
    have hne : c' ≠ c := fun h => by subst h; omega
    rw [hds _ (by simp [pairs_mem]), hat.2.1.1 c' hc' j]
    simp [Function.update_of_ne hne]
  · show (setRegs (PTX.next t) ds vals).regs _ = _
    rw [hds _ (by simp [neg_mem])]
    exact hat.2.1.2 (by decide)

private theorem dS_sldw_pc (c : Fin 4) : (Site.sldw c).pc = (Site.sld .plain c).pc := by
  fin_cases c <;> rfl

private theorem dS_sldw {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    Step0 p L g ⟨.sldw c, v, 1, []⟩ := by
  intro t e u d' ins hat _ hc hf hn
  have hchk := dS_chk_all .plain c
  simp only [dS_chk, Bool.and_eq_true, Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨⟨⟨hld, hpk⟩, hreg⟩, hnx⟩, -⟩, hnk⟩ := hchk
  have hpc : t.pc = (Site.sld .plain c).pc := hat.1.1.trans (dS_sldw_pc c)
  have hsub : t.sub = 1 := hat.1.2.2.1
  cases hs : sAt (Site.sld .plain c).pc with
  | none => rw [hs] at hld; cases hld
  | some ins0 =>
  rw [hs] at hld
  obtain ⟨ds, ta, sh, rfl, hsh, -, -, -⟩ := dS_ldOk_spec hld
  have hc' : kernel.code[(Site.sldw c).pc]? = some ins := hc
  rw [dS_sldw_pc] at hc'
  obtain rfl := Option.some.inj (hc'.symm.trans (sAt_kernel hs))
  have hcont := DataProof.fires_tcLd_cont hsh hf
  rw [hpc, DataProof.tcLdWait_plain c] at hcont
  simp only [↓reduceIte, hsub, one_ne_zero] at hcont
  obtain ⟨rfl, rfl⟩ := hcont
  have hd' : d' = ⟨if c.val = 3 then .stat true else .sld .plain (c + 1), v, 0, []⟩ := by
    simp only [code, succ, dataTag, Control.succ, erase, ↓reduceIte, Option.map_some,
      Option.some.injEq] at hn
    rw [← hn]; rfl
  subst hd'
  have hv : ∀ i < 32, ({ PTX.next t with sub := 0 } : TState).regs
      (tcDstS (Site.sld .plain c).pc i) = some (.float .f32 (v.sv c i)) := by
    intro i hi
    have := hat.2.1.1 ⟨i, hi⟩
    rwa [rLoaded, tcDstAt_eq (by rw [hs]; rfl)] at this
  obtain ⟨t1, hrt1, hpc1, -, hpv, hfr⟩ := dS_packs_aux (L := L) (g := g) hpk
    (t0 := { PTX.next t with sub := 0 }) (by simp [PTX.next, hpc]) hat.1.2.1 hv 16 le_rfl
  refine .inl fun t' hrt hst => ?_
  have hk := (rtg_keep hreg (by rw [hpc1]; exact hnx) (dS_after hrt1 hrt hst)).2
  have hneg : t'.regs rNegScale = some (negS p) :=
    (hk _ (by simp [neg_mem])).trans ((dS_neg16 hnk hfr).trans hat.2.1.2.2)
  split
  · exact hneg
  · rename_i h3
    have hc1 : (c + 1).val = c.val + 1 := by
      have h3' : c.val < 3 := by omega
      exact Fin.val_add_one_of_lt (Fin.lt_def.mpr h3')
    refine ⟨?_, fun _ => hneg⟩
    rw [hc1]
    exact dS_prefix (v' := v) hat.2.1.2.1 (fun _ _ => rfl) rfl (dS_hnew hpv)
      (fun c' h j => dS_hold1 hfr c' h j) (fun x hx => hk x (by simp [hx]))

/-- Data step of a score load `sld r c` (all states). -/
theorem dataStep_sld {p : Params} {L : Launch} {g : Nat} (r : Rd) (c : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.sld r c, v, k, acc⟩ := by
  refine dstep_canon (fun hi => ?_) ?_
  · simp only [Control.Inv, erase, Site.first, Control.midOk, and_true, or_false] at hi
    obtain ⟨rfl, rfl⟩ := hi; rfl
  · cases r with
    | plain => exact dS_sld_plain c v
    | first => exact dS_sld_fb .first (by decide) c v
    | bias => exact dS_sld_fb .bias (by decide) c v

/-- Data step of the implicit wait `sldw c` of a plain score load (all states). -/
theorem dataStep_sldw {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.sldw c, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  have h1 : k = 1 ∧ acc = [] := by
    simp only [Control.Inv, erase, Site.first, Control.midOk] at hi
    rcases hi with ⟨-, -, h⟩ | h
    · cases h
    · exact h
  obtain ⟨rfl, rfl⟩ := h1
  exact dS_sldw c v ins hat hi hc hf hn


/-! ### Bias loads (`bld b c`): the data step -/

private theorem dK_masked_bytes {a : Value} (h : bfMaskedElem a = true) : a.bytes = 2 := by
  cases a <;> simp [bfMaskedElem] at h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · subst h; rfl

private theorem dK_masked_hv {a : Value} (h : bfMaskedElem a = true) :
    hv16 (maskedReal a).isSome ((maskedReal a).getD 0) = a := by
  cases a <;> simp [bfMaskedElem] at h
  · obtain ⟨rfl, rfl⟩ := h; simp [maskedReal]
  · subst h; simp [maskedReal]

private theorem dK_split_ok {w : Value} (h : biasOk w = true) :
    w.bytes = 4 ∧ bfMaskedElem (splitValue 32 w).1 = true ∧
      bfMaskedElem (splitValue 32 w).2 = true := by
  cases w <;> simp only [biasOk, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  · rename_i wd x
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    refine ⟨rfl, h1, ?_⟩
    have hs : x >>> 16 = BitVec.ofNat 64 (x.toNat / 2 ^ 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
    simpa [splitValue, hs] using h2
  · rename_i a b
    obtain ⟨h1, h2⟩ := h
    exact ⟨by simp [Value.bytes, dK_masked_bytes h1, dK_masked_bytes h2], h1, h2⟩


/-- The state after the unpack `lo, hi ← w`. -/
private def dK_st (t : TState) (lo hi : Nat) (w : Value) : TState :=
  PTX.next (setReg (setReg t lo (splitValue 32 w).1) hi (splitValue 32 w).2)

private theorem dK_st_pc (t : TState) (lo hi : Nat) (w : Value) :
    (dK_st t lo hi w).pc = t.pc + 1 := rfl

private theorem dK_st_fault (t : TState) (lo hi : Nat) (w : Value) :
    (dK_st t lo hi w).fault = t.fault := rfl

private theorem dK_st_regs (t : TState) (lo hi : Nat) (w : Value) (r : Nat) :
    (dK_st t lo hi w).regs r = if r = hi then some (splitValue 32 w).2
      else if r = lo then some (splitValue 32 w).1 else t.regs r := by
  simp only [dK_st, PTX.next, setReg, Function.update_apply]

private theorem dK_st_ne {t : TState} {lo hi : Nat} {w : Value} {r : Nat} (h1 : ¬r = lo)
    (h2 : ¬r = hi) : (dK_st t lo hi w).regs r = t.regs r := by
  simp only [dK_st_regs, h1, h2, ↓reduceIte]

private theorem dK_st_lo {t : TState} {lo hi : Nat} {w : Value} (h : ¬lo = hi) :
    (dK_st t lo hi w).regs lo = some (splitValue 32 w).1 := by
  simp only [dK_st_regs, h, ↓reduceIte]

private theorem dK_st_hi {t : TState} {lo hi : Nat} {w : Value} :
    (dK_st t lo hi w).regs hi = some (splitValue 32 w).2 := by
  simp only [dK_st_regs, ↓reduceIte]

private theorem dK_tau_unpack {L : Launch} {g lo hi s : Nat} {w : Value} {t : TState}
    (hcode : kernel.code[t.pc]? = some (dK_unpack lo hi s))
    (hsw : t.pc ∉ Assumptions.swExp2Sites) (hflt : t.fault = none) (hs : t.regs s = some w)
    (hw : biasOk w = true) :
    Tau kernel Assumptions.all L g t (dK_st t lo hi w) := by
  obtain ⟨hb, h1, h2⟩ := dK_split_ok hw
  have hstep := localStep_or_dead (A := Assumptions.all) (L := L) (g := g) hcode rfl hflt rfl
  have he : execLocalA Assumptions.all L g t (dK_unpack lo hi s).op = .ok (dK_st t lo hi w) := by
    rw [Assumptions.execLocalA_all_eq_numeric, Assumptions.execLocalA_eq_nil hsw rfl]
    simp [dK_unpack, dK_st, execLocalA_nil, execLocal, Op.rule, MoveInstr.rule, execMove,
      DType.width, readValue, readReg, hs, hb, dK_masked_bytes h1, dK_masked_bytes h2, bind,
      Except.bind, pure, Except.pure]
  change (match execLocalA Assumptions.all L g t (dK_unpack lo hi s).op with
    | .ok u => Tau kernel Assumptions.all L g t u
    | .error _ => Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t) at hstep
  rwa [he] at hstep

private theorem dK_noSw {pc : Nat} (h : pc < 6059) : pc ∉ Assumptions.swExp2Sites := by
  intro hm
  have hge : ∀ q ∈ Assumptions.swExp2Sites, 6059 ≤ q := by decide
  exact absurd (hge pc hm) (by omega)

/-- The four unpacks after a bias load, run from the post-load state. -/
private theorem dK_core {L : Launch} {g P r0 r1 r2 r3 l0 l1 l2 l3 h0 h1 h2 h3 : Nat}
    {t : TState} {w0 w1 w2 w3 : Value}
    (hc1 : kernel.code[P + 1]? = some (dK_unpack l3 h3 r3))
    (hc2 : kernel.code[P + 2]? = some (dK_unpack l2 h2 r2))
    (hc3 : kernel.code[P + 3]? = some (dK_unpack l1 h1 r1))
    (hc4 : kernel.code[P + 4]? = some (dK_unpack l0 h0 r0))
    (hP : P + 4 < 6059) (hnd : [r0, r1, r2, r3, l0, h0, l1, h1, l2, h2, l3, h3].Nodup)
    (hflt : t.fault = none) (hb : [w0, w1, w2, w3].all biasOk = true) :
    ∃ t4, Relation.ReflTransGen (Tau kernel Assumptions.all L g)
        { setRegs t [r0, r1, r2, r3] [w0, w1, w2, w3] with pc := P + 1, sub := 0, acc := [] } t4 ∧
      t4.pc = P + 5 ∧ t4.fault = none ∧
      (∀ r, r ∉ [r0, r1, r2, r3, l0, h0, l1, h1, l2, h2, l3, h3] → t4.regs r = t.regs r) ∧
      t4.regs l0 = some (splitValue 32 w0).1 ∧ t4.regs h0 = some (splitValue 32 w0).2 ∧
      t4.regs l1 = some (splitValue 32 w1).1 ∧ t4.regs h1 = some (splitValue 32 w1).2 ∧
      t4.regs l2 = some (splitValue 32 w2).1 ∧ t4.regs h2 = some (splitValue 32 w2).2 ∧
      t4.regs l3 = some (splitValue 32 w3).1 ∧ t4.regs h3 = some (splitValue 32 w3).2 := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n01, n02, n03, n04, n05, n06, n07, n08, n09, n0a, n0b⟩,
    ⟨n12, n13, n14, n15, n16, n17, n18, n19, n1a, n1b⟩,
    ⟨n23, n24, n25, n26, n27, n28, n29, n2a, n2b⟩,
    ⟨n34, n35, n36, n37, n38, n39, n3a, n3b⟩,
    ⟨n45, n46, n47, n48, n49, n4a, n4b⟩, ⟨n56, n57, n58, n59, n5a, n5b⟩,
    ⟨n67, n68, n69, n6a, n6b⟩, ⟨n78, n79, n7a, n7b⟩, ⟨n89, n8a, n8b⟩, ⟨n9a, n9b⟩,
    nab, -⟩ := hnd
  have hP1 := dK_noSw (pc := P + 1) (by omega)
  have hP2 := dK_noSw (pc := P + 2) (by omega)
  have hP3 := dK_noSw (pc := P + 3) (by omega)
  have hP4 := dK_noSw (pc := P + 4) (by omega)
  have hr0 : ∀ r, (setRegs t [r0, r1, r2, r3] [w0, w1, w2, w3]).regs r =
      if r = r3 then some w3 else if r = r2 then some w2 else if r = r1 then some w1
      else if r = r0 then some w0 else t.regs r := by
    intro r; simp only [setRegs, setReg, Function.update_apply]
  let t0 : TState :=
    { setRegs t [r0, r1, r2, r3] [w0, w1, w2, w3] with pc := P + 1, sub := 0, acc := [] }
  have hf0 : t0.fault = none := by
    show (setRegs t [r0, r1, r2, r3] [w0, w1, w2, w3]).fault = none
    simp only [setRegs, setReg]; exact hflt
  have ht0 : ∀ r, t0.regs r = _ := hr0
  have e1 := dK_tau_unpack (L := L) (g := g) (t := t0) (w := w3) hc1 hP1 hf0
    (by rw [ht0]; simp) hb3
  have e2 := dK_tau_unpack (L := L) (g := g) (t := dK_st t0 l3 h3 w3) (w := w2) hc2 hP2 hf0
    (by simp only [dK_st_regs, ht0]; split_ifs; rfl) hb2
  have e3 := dK_tau_unpack (L := L) (g := g) (t := dK_st (dK_st t0 l3 h3 w3) l2 h2 w2)
    (w := w1) hc3 hP3 hf0
    (by simp only [dK_st_regs, ht0]; split_ifs; rfl) hb1
  have e4 := dK_tau_unpack (L := L) (g := g)
    (t := dK_st (dK_st (dK_st t0 l3 h3 w3) l2 h2 w2) l1 h1 w1) (w := w0) hc4 hP4 hf0
    (by simp only [dK_st_regs, ht0]; split_ifs; rfl) hb0
  refine ⟨_, .tail (.tail (.tail (.single e1) e2) e3) e4, rfl, hf0, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a0, a1, a2, a3, b0, c0, b1, c1, b2, c2, b3, c3⟩ := hr
    rw [dK_st_ne b0 c0, dK_st_ne b1 c1, dK_st_ne b2 c2, dK_st_ne b3 c3, ht0]
    simp only [a0, a1, a2, a3, ↓reduceIte]
  · refine ⟨dK_st_lo n45, dK_st_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dK_st_ne (Ne.symm n46) (Ne.symm n56), dK_st_lo n67]
    · rw [dK_st_ne (Ne.symm n47) (Ne.symm n57), dK_st_hi]
    · rw [dK_st_ne (Ne.symm n48) (Ne.symm n58), dK_st_ne (Ne.symm n68) (Ne.symm n78),
        dK_st_lo n89]
    · rw [dK_st_ne (Ne.symm n49) (Ne.symm n59), dK_st_ne (Ne.symm n69) (Ne.symm n79),
        dK_st_hi]
    · rw [dK_st_ne (Ne.symm n4a) (Ne.symm n5a), dK_st_ne (Ne.symm n6a) (Ne.symm n7a),
        dK_st_ne (Ne.symm n8a) (Ne.symm n9a), dK_st_lo nab]
    · rw [dK_st_ne (Ne.symm n4b) (Ne.symm n5b), dK_st_ne (Ne.symm n6b) (Ne.symm n7b),
        dK_st_ne (Ne.symm n8b) (Ne.symm n9b), dK_st_hi]


private theorem dK_stops {L : Launch} {g : Nat} {t : TState} (hs : stopAt t.pc = true)
    (hf : t.fault = none) : Stops kernel Assumptions.all L g t := by
  unfold stopAt at hs
  cases hsa : sAt t.pc with
  | none => rw [hsa] at hs; cases hs
  | some ins =>
    rcases ins with ⟨gd, op⟩
    cases gd with
    | some _ => rw [hsa] at hs; cases hs
    | none =>
      rw [hsa] at hs
      simp only [Bool.not_eq_true'] at hs
      exact ⟨eventTmpl Assumptions.all L g t op,
        by simp [out, hf, sAt_kernel hsa, guardHolds, hs, pure, Except.pure]⟩


private theorem dK_new_half {w : Value} (hw : biasOk w = true) :
    hv16 (maskedReal (splitValue 32 w).1).isSome ((maskedReal (splitValue 32 w).1).getD 0) =
      (splitValue 32 w).1 ∧
    hv16 (maskedReal (splitValue 32 w).2).isSome ((maskedReal (splitValue 32 w).2).getD 0) =
      (splitValue 32 w).2 :=
  ⟨dK_masked_hv (dK_split_ok hw).2.1, dK_masked_hv (dK_split_ok hw).2.2⟩

/-- The halves after the bias load `(b, c)`: chunk `c` fresh, the earlier chunks kept. -/
private theorem dK_halves {b : Bool} {c : Fin 16} {v : V} {t t4 : TState}
    {w0 w1 w2 w3 : Value} (hb : [w0, w1, w2, w3].all biasOk = true)
    (hprev : BiasHalvesPrefix b v c.val t)
    (hfr : ∀ c' : Fin 16, c' ≠ c → ∀ h, t4.regs (halfS b c' h) = t.regs (halfS b c' h))
    (e0 : t4.regs (halfS b c 0) = some (splitValue 32 w0).1)
    (e1 : t4.regs (halfS b c 1) = some (splitValue 32 w0).2)
    (e2 : t4.regs (halfS b c 2) = some (splitValue 32 w1).1)
    (e3 : t4.regs (halfS b c 3) = some (splitValue 32 w1).2)
    (e4 : t4.regs (halfS b c 4) = some (splitValue 32 w2).1)
    (e5 : t4.regs (halfS b c 5) = some (splitValue 32 w2).2)
    (e6 : t4.regs (halfS b c 6) = some (splitValue 32 w3).1)
    (e7 : t4.regs (halfS b c 7) = some (splitValue 32 w3).2) :
    BiasHalvesPrefix b (recordBias v c [w0, w1, w2, w3]) (c.val + 1) t4 := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
  intro c' hc' h
  rw [rBiasHalf_eq]
  by_cases hcc : c' = c
  · subst hcc
    simp only [recordBias, Function.update_self]
    fin_cases h
    · exact e0.trans <| congrArg some (dK_new_half hb0).1.symm
    · exact e1.trans <| congrArg some (dK_new_half hb0).2.symm
    · exact e2.trans <| congrArg some (dK_new_half hb1).1.symm
    · exact e3.trans <| congrArg some (dK_new_half hb1).2.symm
    · exact e4.trans <| congrArg some (dK_new_half hb2).1.symm
    · exact e5.trans <| congrArg some (dK_new_half hb2).2.symm
    · exact e6.trans <| congrArg some (dK_new_half hb3).1.symm
    · exact e7.trans <| congrArg some (dK_new_half hb3).2.symm
  · have hlt : c'.val < c.val := by
      have : c'.val ≠ c.val := fun h' => hcc (Fin.ext h'); omega
    simp only [recordBias, Function.update_of_ne hcc]
    rw [hfr c' hcc h, ← rBiasHalf_eq]
    exact hprev c' hlt h

private theorem dK_keep_pairs {b : Bool} {c : Fin 16} : ∀ x ∈ kPairs (rdOf b), x ∈ dK_keepO b c :=
  fun x hx => by simp [dK_keepO, hx]

private theorem dK_keep_neg {b : Bool} {c : Fin 16} : ∀ x ∈ kNeg, x ∈ dK_keepO b c :=
  fun x hx => by simp [dK_keepO, hx]

private theorem dK_keep_half {b : Bool} {c c' : Fin 16} (h : c' ≠ c) (j : Fin 8) :
    halfS b c' j ∈ dK_keepO b c := by
  simp only [dK_keepO, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_finRange,
    List.mem_map, true_and]
  exact .inr ⟨c', by simpa using h, j, rfl⟩

/-- The data step of a bias load `(b, c)`: a partial element keeps everything; the last element
fills the four registers, whose unpacks give the halves of chunk `c`. -/
theorem dataStep_bld {p : Params} {L : Launch} {g : Nat} (b : Bool) (c : Fin 16)
    (v : V) (k : Fin 4) (acc : List Value) :
    Step0 p L g ⟨.bld b c, v, k, acc⟩ := by
  intro t e u d' ins hat hi hc hf hn
  obtain ⟨hds, hc1, hc2, hc3, hc4, hP, hnd, hko, hs0, hs5⟩ := dK_facts b c
  change kernel.code[(Site.bld b c).pc]? = some ins at hc
  obtain rfl := Option.some.inj (hc.symm.trans (DataProof.bldInstr_code b c))
  have hload := DataProof.bldInstr_isLoad b c
  obtain ⟨a, ha⟩ : ∃ a, DataProof.bldInstr b c = ⟨none, .mem a⟩ := by
    cases b <;> fin_cases c <;> exact ⟨_, rfl⟩
  rw [ha] at hload hf
  obtain ⟨hkind, hnc, hrule, hsp, hsem, br, bw, hbase⟩ := hload
  have hda : a.regs = dK_ds b c := by simp [dK_ds, ha]
  obtain ⟨acc', bs, he, rfl⟩ := DataProof.fires_mem_load_cont hrule hsp hbase hkind hsem hnc hf
  obtain ⟨⟨hpc, hflt, hsub, hacc, -, -⟩, ⟨hall, hpre, hhalf, hneg⟩, -⟩ := hat
  change t.pc = (Site.bld b c).pc at hpc
  change t.sub = k.val at hsub
  change t.acc = acc at hacc
  change succ p L g ⟨.bld b c, v, k, acc⟩ e = some (some d') at hn
  simp only [succ, dataTag, he] at hn
  cases hrb : rebuild 3 bs with
  | error f => rw [hrb] at hn; cases hn
  | ok x =>
    rw [hrb] at hn
    by_cases hbx : biasOk x = true
    swap
    · simp [hbx] at hn
    simp only [hbx, ↓reduceIte] at hn
    by_cases hk3 : k.val < 3
    · simp only [hk3, ↓reduceIte, Option.some.injEq] at hn
      subst hn
      have hu : afterLoad t a.regs bs = { t with sub := t.sub + 1, acc := t.acc ++ [x] } := by
        have hl : t.sub + 1 < a.regs.length := by rw [hda, hds, hsub]; simp; omega
        simp [afterLoad, hrb, hl]
      rw [hu]
      refine .inl fun t' hrt _ => ?_
      have hr := rtg_keep (R := []) (keep := kPairs (rdOf b) ++ kHalves b ++ kNeg) rfl
        (by simp [okNext, inR, hpc, hs0]) hrt
      have he' : ∀ x ∈ kPairs (rdOf b) ++ kHalves b ++ kNeg, t'.regs x = t.regs x :=
        fun x hx => hr.2 x hx
      exact ⟨by simp at hall ⊢; exact ⟨hall, hbx⟩,
        pairs_frame hpre (fun x hx => by simp [hx]) he',
        halves_frame hhalf (fun x hx => by simp [hx]) he',
        fun hb => neg_frame (hneg hb) (fun x hx => by simp [hx]) he'⟩
    · simp only [hk3, ↓reduceIte, Option.some.injEq] at hn
      subst hn
      have hk : k.val = 3 := by omega
      have hlen : acc.length = 3 := by
        have := hi; simp only [Control.Inv, erase] at this; omega
      obtain ⟨w0, w1, w2, rfl⟩ : ∃ w0 w1 w2, acc = [w0, w1, w2] := by
        match acc, hlen with
        | [w0, w1, w2], _ => exact ⟨w0, w1, w2, rfl⟩
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall
      obtain ⟨hb0, hb1, hb2⟩ := hall
      have hu : afterLoad t a.regs bs = { setRegs t (dK_ds b c) [w0, w1, w2, x] with
          pc := (Site.bld b c).pc + 1, sub := 0, acc := [] } := by
        have hlen4 : (dK_ds b c).length = 4 := by rw [hds]; rfl
        simp [afterLoad, hrb, hda, hlen4, hsub, hk, hacc, hpc]
      rw [hu, hds]
      obtain ⟨t4, hrt, hpc4, hf4, hfr, e0, e1, e2, e3, e4, e5, e6, e7⟩ :=
        dK_core (L := L) (g := g) (t := t) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := x)
          hc1 hc2 hc3 hc4 hP hnd hflt
          (by simp [hb0, hb1, hb2, hbx])
      have hfr' : ∀ y ∈ dK_keepO b c, t4.regs y = t.regs y := fun y hy => hfr y (hko y hy)
      refine .inl (SiteMachine.Over.DataStep.of_run hrt
        (dK_stops (by rw [hpc4]; exact hs5) hf4) ?_)
      have hH := dK_halves (v := v) (by simp [hb0, hb1, hb2, hbx]) hhalf
        (fun c' hne j => hfr' _ (dK_keep_half hne j)) e0 e1 e2 e3 e4 e5 e6 e7
      have hp' := pairs_frame hpre dK_keep_pairs hfr'
      have hn' := fun hb => neg_frame (hneg hb) dK_keep_neg hfr'
      by_cases hc15 : c.val = 15
      · have h16 : c.val + 1 = 16 := by omega
        rw [h16] at hH
        simp only [hc15, ↓reduceIte, DataAt0', DataAt0, List.cons_append, List.nil_append]
        exact ⟨hp', hH, hn'⟩
      · simp only [hc15, ↓reduceIte, DataAt0', DataAt0, List.cons_append, List.nil_append]
        have hcv : (c + 1).val = c.val + 1 := by
          rw [Fin.val_add]; simp only [Fin.val_one]; omega
        exact ⟨rfl, hp', by rw [hcv]; exact hH, hn'⟩


end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
