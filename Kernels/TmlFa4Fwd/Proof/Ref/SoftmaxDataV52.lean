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

local macro "dB_cn" : tactic => `(tactic|
  exact dB_canon rfl (fun _ _ h => by cases h) (fun _ _ h => by simp only [Control.midOk] at h))

/-! ## T. The tracked registers: steps that keep them -/

/-- **A tracked step through a closed region**: the event and the region keep the source's
tracked registers, and every successor tracks the same registers with the same values. -/
private theorem tstep_keep {p : Params} {L : Launch} {g : Nat} {d : D}
    (R : List (Nat × Nat)) (keep : List Nat) (hk : trk d.site = keep)
    (hok : regionOk R keep = true)
    (hev : ∀ {t e u} ins, AtD p L g d t → kernel.code[d.site.pc]? = some ins →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r)
    (hD : ∀ {e d'}, succ p L g d e = some (some d') →
      trk d'.site = trk d.site ∧ ∀ r, tbl p L g d'.site d'.v r = tbl p L g d.site d.v r) :
    TrkStep p L g d := by
  intro t e u d' ins hat _ hc hf hn
  obtain ⟨hu, hku⟩ := hev ins hat hc hf
  obtain ⟨htr, htb⟩ := hD hn
  refine .inl fun t' hrt _ _ r hr => ?_
  rw [htr] at hr
  have hr' : r ∈ keep := hk ▸ hr
  rw [(rtg_keep hok hu hrt).2 r hr', hku r hr', htb]
  exact hat.2.2 r hr

/-- Sites that track nothing. -/
private def tN (s : Site) : Bool := (trk s).isEmpty

private theorem tN_ite {c : Bool} {a b : Control.D} (ha : tN a.site = true)
    (hb : tN b.site = true) : tN (Control.D.ite c a b).site = true := by
  unfold Control.D.ite; split <;> assumption

private theorem tN_scanExit {p : Params} {late : Bool} {d : Control.D} {gx cur : BitVec 64} :
    tN (Control.scanExit p late d gx cur).site = true :=
  tN_ite rfl rfl

private theorem tN_loopHead {p : Params} {L : Launch} {g : Nat} {late : Bool} {d : Control.D}
    {grp acc : BitVec 64} : tN (Control.loopHead p L g late d grp acc).site = true :=
  tN_ite tN_scanExit (tN_ite rfl rfl)

private theorem tN_afterTotal {p : Params} {L : Launch} {g : Nat} {k : Epilogue.Scan}
    {d : Control.D} {x : BitVec 64} : tN (Control.afterTotal p L g k d x).site = true := by
  unfold Control.afterTotal
  cases k <;> exact tN_ite (by first | exact tN_scanExit | exact tN_loopHead)
    (by first | exact tN_scanExit | exact tN_loopHead)

private theorem tN_passStart {p : Params} {L : Launch} {g : Nat} {late : Bool} {d : Control.D} :
    tN (Control.passStart p L g late d).site = true := by
  unfold Control.passStart; cases late <;> exact tN_ite rfl rfl

private theorem tN_word32 {v : Value} {f : BitVec 64 → Control.D} {c : Control.D}
    (hf : ∀ x, tN (f x).site = true) (h : Control.word32 v f = some (some c)) :
    tN c.site = true := by
  unfold Control.word32 at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact hf _
  · simp at h

private theorem tN_afterTiles {p : Params} {L : Launch} {g : Nat} {d c : Control.D}
    {x : BitVec 64} (h : Control.afterTiles p L g d x = some c) : tN c.site = true := by
  unfold Control.afterTiles at h
  dsimp only at h
  split_ifs at h
  simp only [Option.some.injEq] at h; subst h; exact tN_ite rfl rfl

/-- Sources all of whose successors track nothing. -/
@[expose] def tN_src : Site → Bool
  | .setmax | .bar1 | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _
  | .q0 | .q1 | .uk | .wq | .finarr | .wend _ | .barEnd _ | .exit _ | .ws .first
  | .sld .first _ | .wb false | .bld false _ | .fence false => true
  | _ => false

private theorem tN_ctl {p : Params} {L : Launch} {g : Nat} {s : Site} {v : Control.V}
    {k : Fin 4} {acc : List Value} {e : Event} {c : Control.D} (hs : tN_src s = true)
    (h : Control.succ p L g ⟨s, v, k, acc⟩ e = some (some c)) : tN c.site = true := by
  cases s
  all_goals (try cases ‹Rd›)
  all_goals (try cases ‹Bool›)
  all_goals (try exact absurd hs Bool.false_ne_true)
  all_goals simp only [Control.succ] at h
  all_goals (repeat' split at h)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (try subst h)
  all_goals first
    | contradiction
    | rfl
    | exact tN_passStart
    | exact tN_word32 (fun _ => rfl) h
    | exact tN_word32 (fun _ => tN_afterTotal) h
    | exact tN_ite rfl rfl
    | (obtain ⟨a, ha, hac⟩ := Option.map_eq_some_iff.mp h
       cases hac; exact tN_afterTiles ha)

theorem tN_step {p : Params} {L : Launch} {g : Nat} {d : D} (hs : tN_src d.site = true) :
    TrkStep p L g d :=
  trkStep_nil fun e d' hn => by
    have h := tN_ctl (s := d.site) (v := d.v.ctl) (k := d.k) (acc := d.acc) hs
      ((over p L g).next (show (code p L g).next d e = some (some d') from hn))
    simp only [tN, List.isEmpty_iff] at h
    exact h

private theorem tstep_canon {p : Params} {L : Launch} {g : Nat} {d : D}
    (hc : Control.Inv (erase d) → d = D.mk' d.site d.v)
    (h : TrkStep p L g (D.mk' d.site d.v)) : TrkStep p L g d := by
  intro t e u d' ins hat hi hcode hf hn
  have heq := hc hi
  rw [heq] at hat hi hcode hf hn
  exact h ins hat hi hcode hf hn

local macro "tk_hD" : tactic => `(tactic| (
  intro e d' hn
  simp only [succ, dataTag, Control.succ, erase] at hn
  (repeat' split at hn) <;>
    (try simp only [Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq,
      not_true_eq_false] at *) <;>
    subst_vars <;> (try split) <;> exact ⟨rfl, fun _ => rfl⟩))

/-- Each round's region between its P-part sites (no tracked register is written there). -/
private def tk_RP : Rd → List (Nat × Nat)
  | .first => [(4846, 4847), (4860, 4867), (4868, 4874)]
  | .bias => [(6528, 6532), (6545, 6552), (6553, 6558)]
  | .plain => [(7436, 7437), (7450, 7457), (7458, 7463)]

/-- The tracked registers of a round's P part. -/
private def tk_K : Rd → List Nat
  | .first => trkPF
  | .bias => trkPB
  | .plain => trkPP

private theorem tk_RP_okF : regionOk (tk_RP .first) trkPF = true := by decide +kernel
private theorem tk_RP_okB : regionOk (tk_RP .bias) trkPB = true := by decide +kernel
private theorem tk_RP_okP : regionOk (tk_RP .plain) trkPP = true := by decide +kernel

private theorem tk_RP_ok (r : Rd) : regionOk (tk_RP r) (tk_K r) = true := by
  cases r
  exacts [tk_RP_okF, tk_RP_okB, tk_RP_okP]

/-- An event that leaves the thread at `pc + 1` and writes no tracked register. -/
private theorem tk_ev_next {R : List (Nat × Nat)} {keep : List Nat} {pc : Nat} {t u : TState}
    (hpc : t.pc = pc) (hu : u = PTX.next t) (hn : okNext R (pc + 1) = true) :
    okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
  subst hu
  exact ⟨by simpa [PTX.next, hpc] using hn, fun _ _ => rfl⟩

theorem trk_ws {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.ws r, v, k, acc⟩ := by
  cases r
  · exact tN_step rfl
  · refine tstep_keep [(5110, 5112)] [7251, 7256, 7257] rfl (by decide +kernel)
        (fun ins hat hc hf => ?_) (by tk_hD)
    exact dA_ev_wait (pc := 5109) hc Shard4.code_mbarWait_37 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)
  · refine tstep_keep [(6677, 6679)] [7255, 7256, 7257] rfl (by decide +kernel)
        (fun ins hat hc hf => ?_) (by tk_hD)
    exact dA_ev_wait (pc := 6676) hc Shard5.code_mbarWait_40 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)

theorem trk_wb {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.wb b, v, k, acc⟩ := by
  cases b
  · exact tN_step rfl
  · refine tstep_keep [(5182, 5189)] [7251, 7256, 7257] rfl (by decide +kernel)
        (fun ins hat hc hf => ?_) (by tk_hD)
    exact dA_ev_wait (pc := 5181) hc Shard4.code_mbarWait_38 hf hat.1.1 (by decide +kernel)
      (by decide +kernel)

theorem trk_fence {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.fence b, v, k, acc⟩ := by
  cases b
  · exact tN_step rfl
  · refine tstep_keep [(5270, 5271)] [7251, 7256, 7257] rfl (by decide +kernel)
        (fun ins hat hc hf => ?_) (by tk_hD)
    obtain ⟨-, hu⟩ := site_fence_proxy hc Shard4.code_fence_2 hf
    exact tk_ev_next (pc := 5269) hat.1.1 (Option.some.inj hu) (by decide +kernel)

theorem trk_stat {p : Params} {L : Launch} {g : Nat} (pl : Bool) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.stat pl, v, k, acc⟩ := by
  refine tstep_canon (by dB_cn) ?_
  refine tstep_keep (p := p) (L := L) (g := g) (d := D.mk' (.stat pl) v) [] (if pl then trkSP else
      trkSB)
    (by cases pl <;> rfl) rfl (fun ins hat hc hf => ?_) (by cases pl <;> tk_hD)
  cases pl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_12)
    obtain ⟨-, hu⟩ := DataProof.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    exact tk_ev_next (pc := 5682) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_13)
    obtain ⟨-, hu⟩ := DataProof.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    exact tk_ev_next (pc := 6890) hat.1.1 hu (by decide +kernel)

theorem trk_fin {p : Params} {L : Launch} {g : Nat} (j : Fin 2) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.fin j, v, k, acc⟩ := by
  refine tstep_canon (by dB_cn) ?_
  refine tstep_keep [] [7256, 7257] (by fin_cases j <;> rfl) rfl (fun ins hat hc hf => ?_)
    (by fin_cases j <;> tk_hD)
  fin_cases j
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_14)
    obtain ⟨-, hu⟩ := DataProof.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    exact tk_ev_next (pc := 7614) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_store_15)
    obtain ⟨-, hu⟩ := DataProof.fires_mem_store_cont rfl rfl rfl rfl rfl rfl hat.1.2.2.1 hf
    exact tk_ev_next (pc := 7615) hat.1.1 hu (by decide +kernel)

theorem trk_pwst {p : Params} {L : Launch} {g : Nat} (r : Rd) (j : Fin 2) (v : V)
    (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.pwst r j, v, k, acc⟩ := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := ⟨.pwst r j, v, k, acc⟩) (tk_RP r) (tk_K r)
    (by cases r <;> fin_cases j <;> rfl) (tk_RP_ok r) (fun ins hat hc hf => ?_)
    (by cases r <;> rcases j with ⟨_ | _ | j, hj⟩ <;> first | (exfalso; omega) | tk_hD)
  cases r <;> fin_cases j
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_22)
    obtain ⟨_, hu⟩ := DataProof.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 4845) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_tc_24)
    obtain ⟨_, hu⟩ := DataProof.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 4857) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_32)
    obtain ⟨_, hu⟩ := DataProof.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 6527) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_34)
    obtain ⟨_, hu⟩ := DataProof.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 6542) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_42)
    obtain ⟨_, hu⟩ := DataProof.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 7435) hat.1.1 hu (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_tc_44)
    obtain ⟨_, hu⟩ := DataProof.fires_tcWaitSt_cont hf
    exact tk_ev_next (pc := 7447) hat.1.1 hu (by decide +kernel)

theorem trk_pws {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pws r, v, k, acc⟩ := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := ⟨.pws r, v, k, acc⟩) (tk_RP r) (tk_K r)
    (by cases r <;> rfl) (tk_RP_ok r) (fun ins hat hc hf => ?_) (by cases r <;> tk_hD)
  have hm : ∀ t, readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) :=
    fun _ => by pcc_close [readBits, truncBits, pure, Except.pure]
  have hmem : electMember (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat (laneOf L g) := by
    have hlt : laneOf L g < 32 := Nat.mod_lt _ (by decide)
    generalize laneOf L g = l at hlt ⊢
    interval_cases l <;> decide
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_bar_6)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard4.code_bar_6 Shard4.code_bar_6 (hm _) hmem hf
    exact tk_ev_next (pc := 4858) hat.1.1 (Option.some.inj ho) (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_9)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_9 Shard5.code_bar_9 (hm _) hmem hf
    exact tk_ev_next (pc := 6543) hat.1.1 (Option.some.inj ho) (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_bar_11)
    obtain ⟨_, _, ho⟩ := site_warp_bar Shard5.code_bar_11 Shard5.code_bar_11 (hm _) hmem hf
    exact tk_ev_next (pc := 7448) hat.1.1 (Option.some.inj ho) (by decide +kernel)

private theorem tk_ev_elect {R : List (Nat × Nat)} {keep : List Nat} {pc d q : Nat}
    {t u : TState} {v1 v2 : Value} (hpc : t.pc = pc)
    (hu : u = PTX.next (setReg (setReg t d v1) q v2)) (hn : okNext R (pc + 1) = true)
    (hd : keep.contains d = false) (hq : keep.contains q = false) :
    okNext R u.pc = true ∧ ∀ r ∈ keep, u.regs r = t.regs r := by
  subst hu
  refine ⟨by simpa [PTX.next, setReg, hpc] using hn, fun r hr => ?_⟩
  have h1 : r ≠ d := by rintro rfl; rw [List.contains_iff_mem.mpr hr] at hd; cases hd
  have h2 : r ≠ q := by rintro rfl; rw [List.contains_iff_mem.mpr hr] at hq; cases hq
  simp [PTX.next, setReg, Function.update_of_ne h1, Function.update_of_ne h2]

theorem trk_pel {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.pel r, v, k, acc⟩ := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := ⟨.pel r, v, k, acc⟩) (tk_RP r) (tk_K r)
      (by cases r <;> rfl)
    (tk_RP_ok r) (fun ins hat hc hf => ?_) (by cases r <;> tk_hD)
  cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_elect_58)
    obtain ⟨_, _, _, -, hu⟩ := DataProof.fires_elect_cont hf
    exact tk_ev_elect (pc := 4859) hat.1.1 hu (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_elect_59)
    obtain ⟨_, _, _, -, hu⟩ := DataProof.fires_elect_cont hf
    exact tk_ev_elect (pc := 6544) hat.1.1 hu (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
  · obtain rfl := Option.some.inj (hc.symm.trans Shard5.code_elect_60)
    obtain ⟨_, _, _, -, hu⟩ := DataProof.fires_elect_cont hf
    exact tk_ev_elect (pc := 7449) hat.1.1 hu (by decide +kernel) (by decide +kernel)
        (by decide +kernel)

theorem trk_parr2 {p : Params} {L : Launch} {g : Nat} (r : Rd) (v : V) (k : Fin 4)
    (acc : List Value) : TrkStep p L g ⟨.parr2 r, v, k, acc⟩ := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := ⟨.parr2 r, v, k, acc⟩) (tk_RP r) (tk_K r)
      (by cases r <;> rfl)
    (tk_RP_ok r) (fun ins hat hc hf => ?_) (by cases r <;> tk_hD)
  cases r
  · exact dA_ev_arrive (pc := 4867) hc Shard4.code_mbarArrive_12 hf hat.1.1
      (by decide +kernel) (by decide +kernel)
  · exact dA_ev_arrive (pc := 6552) hc Shard5.code_mbarArrive_15 hf hat.1.1
      (by decide +kernel) (by decide +kernel)
  · exact dA_ev_arrive (pc := 7457) hc Shard5.code_mbarArrive_17 hf hat.1.1
      (by decide +kernel) (by decide +kernel)

/-- The score loads of a Bias or plain round write no tracked register. -/
private def tS_chk (r : Rd) (c : Fin 4) : Bool :=
  match sAt (Site.sld r c).pc with
  | some ins => dS_ldOk (trk (.sld r c)) ins
  | none => false

private theorem tS_chk_bias (c : Fin 4) : tS_chk .bias c = true := by
  revert c; decide +kernel
private theorem tS_chk_plain (c : Fin 4) : tS_chk .plain c = true := by
  revert c; decide +kernel

private theorem trk_sld_bias {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    TrkStep p L g (D.mk' (.sld .bias c) v) := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := D.mk' (.sld .bias c) v) [(5113, 5181)] [7251,
      7256, 7257] rfl
    (by decide +kernel) (fun {t _ _} ins hat hc hf => ?_) (by tk_hD)
  have hpc : t.pc = (Site.sld .bias c).pc := hat.1.1
  have hchk := tS_chk_bias c
  unfold tS_chk at hchk
  cases hs : sAt (Site.sld .bias c).pc with
  | none => rw [hs] at hchk; cases hchk
  | some ins0 =>
  rw [hs] at hchk
  obtain ⟨ds, ta, sh, rfl, hsh, -, -, hdisj⟩ := dS_ldOk_spec hchk
  obtain rfl := Option.some.inj (hc.symm.trans (sAt_kernel hs))
  have hcont := DataProof.fires_tcLd_cont hsh hf
  rw [hpc, DataProof.tcLdWait_first_bias .bias c (by decide)] at hcont
  simp only [Bool.false_eq_true, ↓reduceIte] at hcont
  obtain ⟨a, vals, -, -, rfl⟩ := hcont
  refine ⟨?_, fun x hx => DataProof.setRegs_get_not_mem _ _ _ _ (hdisj x hx)⟩
  rw [(DataProof.setRegs_skel _ _ _).1]
  simp only [PTX.next, hpc]
  fin_cases c <;> decide +kernel

private theorem trk_sld_plain {p : Params} {L : Launch} {g : Nat} (c : Fin 4) (v : V) :
    TrkStep p L g (D.mk' (.sld .plain c) v) := by
  refine tstep_keep (p := p) (L := L) (g := g) (d := D.mk' (.sld .plain c) v) [] [7255, 7256,
      7257] rfl rfl
    (fun {t _ _} ins hat hc hf => ?_) (by tk_hD)
  have hpc : t.pc = (Site.sld .plain c).pc := hat.1.1
  have hsub : t.sub = 0 := hat.1.2.2.1
  have hchk := tS_chk_plain c
  unfold tS_chk at hchk
  cases hs : sAt (Site.sld .plain c).pc with
  | none => rw [hs] at hchk; cases hchk
  | some ins0 =>
  rw [hs] at hchk
  obtain ⟨ds, ta, sh, rfl, hsh, -, -, hdisj⟩ := dS_ldOk_spec hchk
  obtain rfl := Option.some.inj (hc.symm.trans (sAt_kernel hs))
  have hcont := DataProof.fires_tcLd_cont hsh hf
  rw [hpc, DataProof.tcLdWait_plain c] at hcont
  simp only [↓reduceIte, ← hpc, hsub] at hcont
  obtain ⟨a, vals, -, -, rfl⟩ := hcont
  refine ⟨?_, fun x hx => DataProof.setRegs_get_not_mem _ _ _ _ (hdisj x hx)⟩
  show okNext [] t.pc = true
  rw [hpc]
  fin_cases c <;> decide +kernel

theorem trk_sld {p : Params} {L : Launch} {g : Nat} (r : Rd) (c : Fin 4) (v : V)
    (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.sld r c, v, k, acc⟩ := by
  cases r
  · exact tN_step rfl
  · exact tstep_canon (by dB_cn) (trk_sld_bias c v)
  · exact tstep_canon (by dB_cn) (trk_sld_plain c v)

private theorem bld_keep_disj :
    ∀ c : Fin 16, ∀ x ∈ [7251, 7256, 7257], x ∉ dK_ds true c := by
  decide +kernel

theorem trk_bld {p : Params} {L : Launch} {g : Nat} (b : Bool) (c : Fin 16) (v : V)
    (k : Fin 4) (acc : List Value) : TrkStep p L g ⟨.bld b c, v, k, acc⟩ := by
  cases b
  · exact tN_step rfl
  refine tstep_keep (p := p) (L := L) (g := g) (d := ⟨.bld true c, v, k, acc⟩) [(5190, 5269)]
      [7251, 7256, 7257] rfl
    (by decide +kernel) (fun {t _ _} ins hat hc hf => ?_) (by tk_hD)
  obtain ⟨-, -, -, -, -, -, -, -, hs0, -⟩ := dK_facts true c
  change kernel.code[(Site.bld true c).pc]? = some ins at hc
  obtain rfl := Option.some.inj (hc.symm.trans (DataProof.bldInstr_code true c))
  have hload := DataProof.bldInstr_isLoad true c
  obtain ⟨a, ha⟩ : ∃ a, DataProof.bldInstr true c = ⟨none, .mem a⟩ := by
    fin_cases c <;> exact ⟨_, rfl⟩
  rw [ha] at hload hf
  obtain ⟨hkind, hnc, hrule, hsp, hsem, br, bw, hbase⟩ := hload
  have hda : a.regs = dK_ds true c := by simp [dK_ds, ha]
  obtain ⟨acc', bs, -, rfl⟩ := DataProof.fires_mem_load_cont hrule hsp hbase hkind hsem hnc hf
  have hpc : t.pc = (Site.bld true c).pc := hat.1.1
  have hkd : ∀ x ∈ [7251, 7256, 7257], x ∉ dK_ds true c := bld_keep_disj c
  have h0 : okNext [(5190, 5269)] t.pc = true := by
    simp only [okNext, hpc, hs0, Bool.or_true]
  unfold afterLoad
  split
  · exact ⟨h0, fun _ _ => rfl⟩
  · split
    · exact ⟨h0, fun _ _ => rfl⟩
    · refine ⟨?_, fun x hx => DataProof.setRegs_get_not_mem _ _ _ _ (hda ▸ hkd x hx)⟩
      show okNext [(5190, 5269)] (t.pc + 1) = true
      rw [hpc]
      fin_cases c <;> decide +kernel


end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
