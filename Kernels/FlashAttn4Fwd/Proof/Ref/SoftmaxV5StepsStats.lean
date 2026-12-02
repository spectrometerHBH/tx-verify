-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxDef
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
import Lemmas.V5.SiteStep.Sync
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Lemmas.V5.Cert.ShardLookup
import Tactics.PccClose
import Tactics.KernelRfl

import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5ArithSums
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5StepRegs

public section

/-! # Softmax statistics poll steps -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Step Arith

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

private theorem runCheck_spec {pc : Nat} {dom : List Nat} {items : List OItem}
    (h : runCheck pc dom items = true) :
    oReadsB dom items = true ∧ oLocalB items = true ∧ items.all noReq = true ∧
      (List.range items.length).all (fun k => !Correction.segPcs.contains (pc + k)) = true := by
  simp only [runCheck, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem regsHold_of {t t' : TState} {l l0 G : List (Nat × Value)} {W dom : List Nat}
    {V : Nat → Value} (h0 : RegsHold t l0) (hG : Holds t'.regs G)
    (hfr : ∀ r, r ∉ W → t'.regs r = t.regs r) (hD : ∀ r ∈ dom, t'.regs r = some (V r))
    (hl : ∀ x ∈ l, x ∈ G ∨ (x.1 ∈ dom ∧ V x.1 = x.2) ∨ (x.1 ∉ W ∧ x ∈ l0)) :
    RegsHold t' l := by
  refine regsHold_iff'.mpr fun x hx => ?_
  rcases hl x hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact holds_mem hG h
  · rw [hD _ h1, h2]
  · rw [hfr _ h1]; exact regsHold_iff'.mp h0 x h2

private theorem trips_pos (hpre : Pre P L mem0) : 1 ≤ trips L := by
  have := hpre.skDiv128
  have := hpre.skPos
  have := skOf_eq hpre
  rw [trips_eq hpre]
  omega

private theorem regTbl_sw1 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.statsW 1, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.statsW 1, i, tt, w, m, l⟩ ++
        [(rNoLoop, .pred (decide (trips L ≤ 1))),
          (rStats1Bar, Prologue.sb L (240 + 8 * stOf L g)),
          (rStats1Par, b32 ((statsIdx L ⟨.statsW 1, i, tt, w, m, l⟩ + 1) % 2)),
          (rMax, m)] := rfl

private theorem regTbl_lSt (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.lSt, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.lSt, i, tt, w, m, l⟩ ++
        [(rLAddr, Prologue.sb L (4 * tidOf L g)), (rSum, l)] := rfl

private theorem regTbl_sWt (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.sW true, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.sW true, i, tt, w, m, l⟩ ++
        ([(rScore1Bar, Prologue.sb L (128 + 8 * stOf L g))] ++
          tripLdTbl L g ⟨.sW true, i, tt, w, m, l⟩ ++ ldAddrTbl L g true 0 ++
          stAddrTbl L g true 0) := rfl

/-- Close the entries of a successor's table: from the last piece's registers, the stretch's
values, or the state's table by the frame. -/
local macro "reg_cases" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [$ts,*, baseTbl, totTbl, loopTbl, tripLdTbl, ldAddrTbl_0, stAddrTbl_0,
    List.cons_append, List.nil_append, List.append_assoc, List.forall_mem_cons,
    List.forall_mem_nil, and_true, regs_base, regs_loop, regs_site, regs_addr]
  repeat' apply And.intro
  all_goals first
    | exact fun _ h => absurd h List.not_mem_nil
    | (refine Or.inl ?_; simp; done)
    | (right; left; constructor! <;> simp <;> done)
    | (refine Or.inr (Or.inr ⟨?_, ?_⟩)
       · decide +kernel
       · simp [$ts,*, baseTbl, totTbl, loopTbl, tripLdTbl, regs_base, regs_loop, regs_site,
          regs_addr, statsIdx, tileIdx, Site.tile0])))

/-- The table of the row sum's store after the first tile, from the frame. -/
private theorem sw1_lst_regs {t t3 : TState} {i : Nat} {w : Nat → Value} {m l lv : Value}
    (h0 : RegsHold t (regTbl L g ⟨.statsW 1, i, 0, w, m, l⟩))
    (hG : Holds t3.regs ([(2699, Prologue.sb L (4 * tidOf L g)), (nWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] ++ [(nTilePar, b32 (tileIdx L ⟨.lSt, i, 0, w, m, lv⟩ % 2))]))
    (hfr : ∀ r, r ∉ [5568] ++ oWrites sum0Items ++
      [3935, 287, 2694, 2695, 2696, 2697, 2698, 2699] ++ [3935, 278, 336, 337] →
      t3.regs r = t.regs r) (h3933 : t3.regs 3933 = some lv) :
    RegsHold t3 (regTbl L g ⟨.lSt, i, 0, w, m, lv⟩) :=
  regsHold_of (dom := [3933]) (V := fun _ => lv) h0 hG hfr
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact h3933)
    (by reg_cases [regTbl_lSt, regTbl_sw1])

/-- The table of the first loop trip's score poll, from the frame. -/
private theorem sw1_loop_regs {t t3 : TState} {i : Nat} {w : Nat → Value} {m l lv : Value}
    (h0 : RegsHold t (regTbl L g ⟨.statsW 1, i, 0, w, m, l⟩))
    (hG : Holds t3.regs ([(1980, Prologue.sb L (128 + 8 * stOf L g)),
        (nRow0, b32 (128 * stOf L g)),
        (nTid, b32 (tidOf L g)), (nLd0, b32 (tmem L g 0)), (nLd3, b32 (tmem L g 96)),
        (nLd1, b32 (tmem L g 32)), (nLd2, b32 (tmem L g 64)), (nSt3, b32 (tmem L g 112)),
        (nSt1, b32 (tmem L g 80)), (nWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] ++
        [(nTilePar, b32 (tileIdx L ⟨.sW true, i, 0, w, m, lv⟩ % 2)), (nTrip, b32 0),
          (3902, scaleV L)]))
    (hfr : ∀ r, r ∉ [5568] ++ oWrites sum0Items ++
      [3935, 3931, 3902, 280, 2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062,
        332, 2063, 2064, 1980] ++ [3935, 278, 336, 337] → t3.regs r = t.regs r)
    (h3933 : t3.regs 3933 = some lv) :
    RegsHold t3 (regTbl L g ⟨.sW true, i, 0, w, m, lv⟩) :=
  regsHold_of (dom := [3933]) (V := fun _ => lv) h0 hG hfr
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact h3933)
    (by reg_cases [regTbl_sWt, regTbl_sw1])

/-- After the first tile's row sum: the parity, the branch on `n ≤ 1`, the store of the row sum
or the first loop trip's score poll. -/
private theorem sw1_tail (hpre : Pre P L mem0) {i : Nat} {w : Nat → Value} {m l lv : Value}
    {t t2 : TState} (hat : AtD L g ⟨.statsW 1, i, 0, w, m, l⟩ t)
    (hi : Inv L g ⟨.statsW 1, i, 0, w, m, l⟩)
    (h2pc : t2.pc = 2706) (h2sub : t2.sub = 0) (h2acc : t2.acc = []) (h2f : t2.fault = none)
    (ht2 : ∀ r, r ∉ oWrites sum0Items → r ≠ 5568 → t2.regs r = t.regs r)
    (hl : t2.regs 3933 = some lv) :
    ∃ n t3, run kernel asms L g n t2 = some t3 ∧
      AtD L g (if trips L ≤ 1 then ⟨.lSt, i, 0, w, m, lv⟩ else ⟨.sW true, i, 0, w, m, lv⟩)
        t3 := by
  have hw8 := hi.warp
  obtain ⟨-, -, -, -, hpL, hpLp, -, -, -, -, -, -, -⟩ := paths_ok
  obtain ⟨hwL, hwLp, -, -, -⟩ := apathW_vals
  have hF2 : Holds t2.regs ([(nTilePar, b32 (tileIdx L ⟨.statsW 1, i, 0, w, m, l⟩ % 2)),
      (nNoLoop, .pred (decide (trips L ≤ 1)))] ++
      [(nWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)]) := by
    simp only [Holds, List.cons_append, List.nil_append]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · rw [ht2 _ (by decide +kernel) (by decide)]
      exact regv hat 3935 (b32 (tileIdx L ⟨.statsW 1, i, 0, w, m, l⟩ % 2))
    · rw [ht2 _ (by decide +kernel) (by decide)]
      exact regv hat 278 (.pred (decide (trips L ≤ 1)))
    · rw [ht2 _ (by decide +kernel) (by decide)]; exact regv hat 336 (b32 (warpOf L g))
    · rw [ht2 _ (by decide +kernel) (by decide)]; exact regv hat 337 (Prologue.sb L 0)
  by_cases hT : trips L ≤ 1
  · obtain ⟨t3, hr3, h3pc, h3sub, h3acc, h3f, hG3, hfr3⟩ :=
      aseg_steps (sw1_lst hpre hw8 hT _) hpL h2pc h2sub h2acc h2f hF2
    have htile : tileIdx L ⟨.statsW 1, i, 0, w, m, l⟩ + 1 =
        tileIdx L ⟨.lSt, i, 0, w, m, lv⟩ := by
      simp [tileIdx, Site.tile0]
    rw [htile] at hG3
    refine ⟨_, t3, hr3, ?_⟩
    simp only [hT, ↓reduceIte]
    refine ⟨h3pc, h3sub, h3acc, h3f, sw1_lst_regs (atD_regs hat) hG3 ?_ ?_, trivial⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hfr3 r (by rw [hwL]; simp; omega) (by simp; omega), ht2 r (by tauto) (by tauto)]
    · rw [hfr3 3933 (by rw [hwL]; decide) (by simp)]; exact hl
  · obtain ⟨t3, hr3, h3pc, h3sub, h3acc, h3f, hG3, hfr3⟩ :=
      aseg_steps (sw1_loop hpre hw8 hT _) hpLp h2pc h2sub h2acc h2f hF2
    have htile : tileIdx L ⟨.statsW 1, i, 0, w, m, l⟩ + 1 =
        tileIdx L ⟨.sW true, i, 0, w, m, lv⟩ := by
      simp [tileIdx, Site.tile0]
    rw [htile] at hG3
    refine ⟨_, t3, hr3, ?_⟩
    simp only [hT, ↓reduceIte]
    refine ⟨h3pc, h3sub, h3acc, h3f, sw1_loop_regs (atD_regs hat) hG3 ?_ ?_, trivial⟩
    · intro r hr
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hfr3 r (by rw [hwLp]; simp; omega) (by simp; omega), ht2 r (by tauto) (by tauto)]
    · rw [hfr3 3933 (by rw [hwLp]; decide) (by simp)]; exact hl

/-- **The second statistics poll of an item**: a failed poll polls again; a successful one runs
the first tile's row sum (`SumOk0`), then the store of the row sum (`n ≤ 1`) or the first loop
trip's score poll; otherwise the thread is dead. -/
theorem step_statsW1 (hpre : Pre P L mem0) (d : D)
    (hs : d.site = .statsW 1) : (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_postR (ins := Cert.Shard5.instr_mbarWait_32) Cert.Shard5.code_mbarWait_32 rfl rfl ?_
  intro t e u hat hi hf
  simp only [Cert.Shard5.instr_mbarWait_32] at hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  obtain rfl : tt = 0 := hi.tile0 rfl
  obtain ⟨hpA, hpF, -, -, -, -, -, -, -, hwA, hwF, -, -⟩ := paths_ok
  obtain ⟨hck0, -, -, hlen0, -, hdisj, -, -⟩ := sum_checks
  have hu : ∀ r, r ≠ 5568 → (PTX.next (setReg t 5568 (.pred ok))).regs r = t.regs r := by
    intro r hr; simp [PTX.next, setReg, hr]
  have hu5 : (PTX.next (setReg t 5568 (.pred ok))).regs 5568 = some (.pred ok) := by
    simp [PTX.next, setReg]
  have hupc : (PTX.next (setReg t 5568 (.pred ok))).pc = 2575 := by
    simp [PTX.next, setReg, atD_pc hat]; rfl
  have husub : (PTX.next (setReg t 5568 (.pred ok))).sub = 0 := by
    simp [PTX.next, setReg, atD_sub hat]; rfl
  have huacc : (PTX.next (setReg t 5568 (.pred ok))).acc = [] := by
    simp [PTX.next, setReg, atD_acc hat]
  have huf : (PTX.next (setReg t 5568 (.pred ok))).fault = none := by
    simp [PTX.next, setReg, atD_fault hat]
  have hprob : ∀ j : Fin 128,
      t.regs (rProb false j.val) = some (p0V L ⟨.statsW 1, i, 0, w, m, l⟩ j.val) := atD_fam hat
  have hpn : ∀ j : Fin 128, rProb false j.val ∈ probRegs false := fun j => by
    rw [← regs_fam.2.1]; exact List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
  have hp5 : ∀ r ∈ probRegs false, r ≠ 5568 := by
    intro r hr h; subst h
    have := List.all_eq_true.mp hdisj 5568 (by simp)
    simp [hr] at this
  cases ok with
  | false =>
    obtain ⟨t1, hr1, h1pc, h1sub, h1acc, h1f, -, hfr1⟩ :=
      aseg_steps (L := L) (g := g) sw1_f hpF hupc husub huacc huf (by simp [Holds, hu5])
    have hfr : ∀ r, r ∉ [5568] → t1.regs r = t.regs r := fun r hr => by
      rw [hfr1 r (by rw [hwF]; simp) (by simpa using hr), hu r (by simpa using hr)]
    refine .inl ⟨⟨.statsW 1, i, 0, w, m, l⟩, t1, by simp [next], run_rtg hr1,
      ⟨by rw [h1pc]; rfl, h1sub, h1acc, h1f, ?_, ?_⟩, hi⟩
    · exact regsHold_frame (atD_regs hat) (fun _ h => h)
        (keys_frame (by ar_keys [regTbl_sw1, loopTbl]) hfr)
    · intro j
      rw [hfr _ (by simpa using hp5 _ (hpn j))]
      exact hprob j
  | true =>
    obtain ⟨t1, hr1, h1pc, h1sub, h1acc, h1f, -, hfr1⟩ :=
      aseg_steps (L := L) (g := g) sw1_a hpA hupc husub huacc huf (by simp [Holds, hu5])
    have ht1 : ∀ r, r ≠ 5568 → t1.regs r = t.regs r := fun r hr => by
      rw [hfr1 r (by rw [hwA]; simp) (by simpa using hr), hu r hr]
    obtain ⟨hc1, hc2, hc3, hc4⟩ := runCheck_spec hck0
    have hS := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 2577)
      (dom := probRegs false) (V := valueOf L g ⟨.statsW 1, i, 0, w, m, l⟩)
      (oCodeB_of sum0_code) hc1 (oReq_of_noReq _ hc3) hc2 (orules_asms _ _ hc4)
    have hdom1 : ∀ r ∈ probRegs false,
        t1.regs r = some (valueOf L g ⟨.statsW 1, i, 0, w, m, l⟩ r) :=
      fam_dom regs_fam.2.1 (sum0_vals _).1 fun j hj =>
        (ht1 _ (hp5 _ (hpn ⟨j, hj⟩))).trans (hprob ⟨j, hj⟩)
    obtain ⟨hS1, hS2⟩ := hS t1 (by rw [h1pc]) h1sub h1acc h1f hdom1
    by_cases hC : StatsOk L g 1 ⟨.statsW 1, i, 0, w, m, l⟩
    · obtain ⟨t2, hr2, h2pc, h2sub, h2acc, h2f, hfr2, hd2⟩ := hS1 (statsOk_1.mp hC)
      obtain ⟨n, t3, hr3, hat3⟩ := sw1_tail (lv := lsum0V L ⟨.statsW 1, i, 0, w, m, l⟩) hpre
        hat hi (by rw [h2pc, hlen0]) h2sub h2acc h2f
        (fun r h1 h2 => (hfr2 r h1).trans (ht1 r h2))
        (by rw [hd2 3933 (List.mem_append_left _ (by decide +kernel)), (sum0_vals _).2])
      have hn : next L g ⟨.statsW 1, i, 0, w, m, l⟩
          ⟨(Site.statsW 1).pc, .wait m' q true acq sc⟩ =
          some (some (if trips L ≤ 1
            then ⟨.lSt, i, 0, w, m, lsum0V L ⟨.statsW 1, i, 0, w, m, l⟩⟩
            else ⟨.sW true, i, 0, w, m, lsum0V L ⟨.statsW 1, i, 0, w, m, l⟩⟩)) := by
        simp only [next, hC, ↓reduceIte, afterStats]
      refine .inl ⟨_, t3, hn, run_rtg (run_comp hr1 (run_comp hr2 hr3)), hat3, ?_⟩
      have := trips_pos hpre
      split
      · exact ⟨hi.warp, fun _ => hi.item rfl, fun h => by simp at h, fun h => by simp at h,
          fun h => by simp [Site.tile0] at h, fun h => by simp [Site.inTrip] at h,
          fun _ => by simp only; omega, lsum0V_bytes L _⟩
      · exact ⟨hi.warp, fun _ => hi.item rfl, fun h => by simp at h, fun h => by simp at h,
          fun h => by simp [Site.tile0] at h, fun _ => by simp only; omega,
          fun h => by simp at h, lsum0V_bytes L _⟩
    · exact .inr ⟨by simp [next, hC], dead_of_run hr1 (hS2 (mt statsOk_1.mpr hC))⟩


private theorem regTbl_sw2 (i tt : Nat) (w : Nat → Value) (m l : Value) :
    regTbl L g ⟨.statsW 2, i, tt, w, m, l⟩ = baseTbl L g ++ totTbl L ++
      loopTbl L g ⟨.statsW 2, i, tt, w, m, l⟩ ++
        ([(rStats2Bar, Prologue.sb L (240 + 8 * stOf L g))] ++
          tripTbl L ⟨.statsW 2, i, tt, w, m, l⟩) := rfl

/-- The value a two-register table holds. -/
private def lmV (lv mv : Value) (r : Nat) : Value := if r = 3933 then lv else mv

/-- The table of the next trip's score poll after a loop tile, from the frame. -/
private theorem sw2_loop_regs {t t5 : TState} {i tt : Nat} {w : Nat → Value} {m l lv mv : Value}
    (h0 : RegsHold t (regTbl L g ⟨.statsW 2, i, tt, w, m, l⟩))
    (hG : Holds t5.regs ([(1980, Prologue.sb L (128 + 8 * stOf L g)),
        (nRow0, b32 (128 * stOf L g)),
        (nTid, b32 (tidOf L g)), (nLd0, b32 (tmem L g 0)), (nLd3, b32 (tmem L g 96)),
        (nLd1, b32 (tmem L g 32)), (nLd2, b32 (tmem L g 64)), (nSt3, b32 (tmem L g 112)),
        (nSt1, b32 (tmem L g 80)), (nWarp, b32 (warpOf L g)), (337, Prologue.sb L 0)] ++
        [(nStatsPar, b32 (statsIdx L ⟨.sW true, i, tt + 1, w, mv, lv⟩ % 2)), (nTrip, b32 (tt + 1)),
          (nTilePar, b32 (tileIdx L ⟨.sW true, i, tt + 1, w, mv, lv⟩ % 2)), (3902, scaleV L)] ++
        [(nTripsM1, b32 (trips L - 1))]))
    (hfr : ∀ r, r ∉ [5666] ++ oWrites sum1Items ++ [3934, 3931, 3935, 286] ++ [3932] ++
      [336, 337, 404, 512] ++ [3902, 280, 2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061,
        2062, 332, 2063, 2064, 1980] → t5.regs r = t.regs r)
    (hD : ∀ r ∈ [3933, 3932], t5.regs r = some (lmV lv mv r)) :
    RegsHold t5 (regTbl L g ⟨.sW true, i, tt + 1, w, mv, lv⟩) :=
  regsHold_of (dom := [3933, 3932]) (V := lmV lv mv) h0 hG hfr hD
    (by reg_cases [regTbl_sWt, regTbl_sw2, lmV, tripTbl])

/-- The table of the row sum's store after the last loop tile, from the frame. -/
private theorem sw2_lst_regs {t t5 : TState} {i tt : Nat} {w : Nat → Value} {m l lv mv : Value}
    (h0 : RegsHold t (regTbl L g ⟨.statsW 2, i, tt, w, m, l⟩))
    (hG : Holds t5.regs ([(2699, Prologue.sb L (4 * tidOf L g)), (nWarp, b32 (warpOf L g)),
        (337, Prologue.sb L 0)] ++
        [(nStatsPar, b32 (statsIdx L ⟨.lSt, i, tt + 1, w, mv, lv⟩ % 2)), (nTrip, b32 (tt + 1)),
          (nTilePar, b32 (tileIdx L ⟨.lSt, i, tt + 1, w, mv, lv⟩ % 2))] ++
        [(nTripsM1, b32 (trips L - 1))]))
    (hfr : ∀ r, r ∉ [5666] ++ oWrites sum1Items ++ [3934, 3931, 3935, 286] ++ [3932] ++
      [336, 337, 404, 512] ++ [287, 2694, 2695, 2696, 2697, 2698, 2699] → t5.regs r = t.regs r)
    (hD : ∀ r ∈ [3933, 3932], t5.regs r = some (lmV lv mv r)) :
    RegsHold t5 (regTbl L g ⟨.lSt, i, tt + 1, w, mv, lv⟩) :=
  regsHold_of (dom := [3933, 3932]) (V := lmV lv mv) h0 hG hfr hD
    (by reg_cases [regTbl_lSt, regTbl_sw2, lmV, tripTbl])

private theorem idx_next {i t : Nat} {w : Nat → Value} {m l m' l' : Value} (s : Site)
    (hs : s = .sW true ∨ s = .lSt) :
    statsIdx L ⟨s, i, t + 1, w, m', l'⟩ = statsIdx L ⟨.statsW 2, i, t, w, m, l⟩ + 1 ∧
      tileIdx L ⟨s, i, t + 1, w, m', l'⟩ = tileIdx L ⟨.statsW 2, i, t, w, m, l⟩ + 1 := by
  rcases hs with rfl | rfl <;> simp [statsIdx, tileIdx, Site.tile0] <;> omega

/-- After a loop tile's row sum: the parities, the trip and the loop test. -/
private theorem sw2_pre (hpre : Pre P L mem0) {i tt : Nat} {w : Nat → Value} {m l : Value}
    {t t2 : TState} (hat : AtD L g ⟨.statsW 2, i, tt, w, m, l⟩ t)
    (hi : Inv L g ⟨.statsW 2, i, tt, w, m, l⟩)
    (h2pc : t2.pc = 3723) (h2sub : t2.sub = 0) (h2acc : t2.acc = []) (h2f : t2.fault = none)
    (ht2 : ∀ r, r ∉ oWrites sum1Items → r ≠ 5666 → t2.regs r = t.regs r) :
    ∃ n t3, run kernel asms L g n t2 = some t3 ∧ t3.pc = 3727 ∧ t3.sub = 0 ∧ t3.acc = [] ∧
      t3.fault = none ∧
      Holds t3.regs [(nStatsPar, b32 ((statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)),
        (nTrip, b32 (tt + 1)), (nTilePar, b32 ((tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)),
        (nLoopT, .pred (decide (tt + 2 < trips L))), (nTripsM1, b32 (trips L - 1))] ∧
      ∀ r, r ∉ [3934, 3931, 3935, 286, 404] → t3.regs r = t2.regs r := by
  have htr : tt + 1 < trips L := hi.trip rfl
  obtain ⟨-, -, -, -, -, -, hpB, -, -, -, -, -, -⟩ := paths_ok
  obtain ⟨-, -, hwB, -, -⟩ := apathW_vals
  have hnw : ∀ r ∈ [3934, 3931, 3935, 404], r ∉ oWrites sum1Items ∧ r ≠ 5666 := by
    decide +kernel
  have hF2 : Holds t2.regs [(nStatsPar, b32 (statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ % 2)),
      (nTrip, b32 tt), (nTilePar, b32 (tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ % 2)),
      (nTripsM1, b32 (trips L - 1))] := by
    simp only [Holds]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · rw [ht2 _ (hnw 3934 (by simp)).1 (hnw 3934 (by simp)).2]
      exact regv hat 3934 (b32 (statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ % 2))
    · rw [ht2 _ (hnw 3931 (by simp)).1 (hnw 3931 (by simp)).2]; exact regv hat 3931 (b32 tt)
    · rw [ht2 _ (hnw 3935 (by simp)).1 (hnw 3935 (by simp)).2]
      exact regv hat 3935 (b32 (tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ % 2))
    · rw [ht2 _ (hnw 404 (by simp)).1 (hnw 404 (by simp)).2]
      exact regv hat 404 (b32 (trips L - 1))
  obtain ⟨t3, hr3, h3pc, h3sub, h3acc, h3f, hG3, hfr3⟩ :=
    aseg_steps (sw2_b4 _ _ tt (trips L) htr (trips_lt hpre)) hpB h2pc h2sub h2acc h2f hF2
  refine ⟨_, t3, hr3, h3pc, h3sub, h3acc, h3f, hG3, fun r hr => hfr3 r ?_ ?_⟩
  · rw [hwB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil] at hr ⊢
    omega

/-- The move of the new maximum faults where it has not four bytes. -/
private theorem sw2_dead {i tt : Nat} {w : Nat → Value} {m l : Value} {t t3 : TState}
    (hat : AtD L g ⟨.statsW 2, i, tt, w, m, l⟩ t)
    (hM : ¬ (mNV L ⟨.statsW 2, i, tt, w, m, l⟩).bytes = 4)
    (h3pc : t3.pc = 3727) (h3sub : t3.sub = 0) (h3acc : t3.acc = []) (h3f : t3.fault = none)
    (hfr3 : ∀ r, r ∉ [5666] ++ oWrites sum1Items ++ [3934, 3931, 3935, 286, 404] →
      t3.regs r = t.regs r) :
    Core.Machine.Dead (K := kernel) (A := asms) (L := L) (g := g) t3 := by
  obtain ⟨-, -, hckM, -, -, -, -, -⟩ := sum_checks
  obtain ⟨hcM1, hcM2, hcM3, hcM4⟩ := runCheck_spec hckM
  have hS := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 3727)
    (dom := [512]) (V := valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩) (oCodeB_of movM_code) hcM1
    (oReq_of_noReq _ hcM3) hcM2 (orules_asms _ _ hcM4)
  have h3512 : t3.regs 512 = some (valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩ 512) := by
    rw [(movM_vals _).2, hfr3 512 (by decide +kernel)]
    exact regv hat 512 (mNV L ⟨.statsW 2, i, tt, w, m, l⟩)
  exact (hS t3 h3pc h3sub h3acc h3f (fun r hr => by simp at hr; subst hr; exact h3512)).2
    (by simpa [movM, oCond, OItem.cond, (movM_vals _).2] using hM)

/-- After a loop tile's row sum and its loop test: the move of the new maximum, then the next
trip's score poll or the store of the row sum. -/
private theorem sw2_tail (hpre : Pre P L mem0) {i tt : Nat} {w : Nat → Value} {m l lv : Value}
    {t t3 : TState} (hat : AtD L g ⟨.statsW 2, i, tt, w, m, l⟩ t)
    (hi : Inv L g ⟨.statsW 2, i, tt, w, m, l⟩)
    (hM : (mNV L ⟨.statsW 2, i, tt, w, m, l⟩).bytes = 4)
    (h3pc : t3.pc = 3727) (h3sub : t3.sub = 0) (h3acc : t3.acc = []) (h3f : t3.fault = none)
    (hG3 : Holds t3.regs [(nStatsPar, b32 ((statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)),
        (nTrip, b32 (tt + 1)), (nTilePar, b32 ((tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)),
        (nLoopT, .pred (decide (tt + 2 < trips L))), (nTripsM1, b32 (trips L - 1))])
    (hfr3 : ∀ r, r ∉ [5666] ++ oWrites sum1Items ++ [3934, 3931, 3935, 286, 404] →
      t3.regs r = t.regs r)
    (hl : t3.regs 3933 = some lv) :
    ∃ n t5, run kernel asms L g n t3 = some t5 ∧
      AtD L g (if tt + 2 < trips L
        then ⟨.sW true, i, tt + 1, w, mNV L ⟨.statsW 2, i, tt, w, m, l⟩, lv⟩
        else ⟨.lSt, i, tt + 1, w, mNV L ⟨.statsW 2, i, tt, w, m, l⟩, lv⟩) t5 := by
  have hw8 := hi.warp
  obtain ⟨-, -, -, -, -, -, -, hpLp2, hpL2, -, -, -, -⟩ := paths_ok
  obtain ⟨-, -, -, hwL2, hwS2⟩ := apathW_vals
  obtain ⟨-, -, hckM, -, -, -, -, -⟩ := sum_checks
  obtain ⟨-, hwM, -⟩ := movM_checks
  obtain ⟨hcM1, hcM2, hcM3, hcM4⟩ := runCheck_spec hckM
  have hS := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 3727)
    (dom := [512]) (V := valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩) (oCodeB_of movM_code) hcM1
    (oReq_of_noReq _ hcM3) hcM2 (orules_asms _ _ hcM4)
  have hfrt : ∀ r ∈ [336, 337, 512], t3.regs r = t.regs r := by
    intro r hr
    refine hfr3 r ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel
  have h3512 : t3.regs 512 = some (valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩ 512) := by
    rw [(movM_vals _).2, hfrt 512 (by simp)]
    exact regv hat 512 (mNV L ⟨.statsW 2, i, tt, w, m, l⟩)
  obtain ⟨t4, hr4, h4pc, h4sub, h4acc, h4f, hfr4, hd4⟩ :=
    (hS t3 h3pc h3sub h3acc h3f (fun r hr => by simp at hr; subst hr; exact h3512)).1
      (by simpa [movM, oCond, OItem.cond, (movM_vals _).2] using hM)
  rw [hwM] at hfr4
  have h4m : t4.regs 3932 = some (mNV L ⟨.statsW 2, i, tt, w, m, l⟩) := by
    rw [hd4 3932 (by rw [hwM]; simp), (movM_vals _).1]
  have hfr43 : ∀ r, r ≠ 3932 → t4.regs r = t3.regs r := fun r hr => hfr4 r (by simpa using hr)
  have h4pc' : t4.pc = 3728 := by rw [h4pc]; rfl
  have hH4 : Holds t4.regs [(nWarp, b32 (warpOf L g)), (337, Prologue.sb L 0),
      (nStatsPar, b32 ((statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)), (nTrip, b32 (tt + 1)),
      (nTilePar, b32 ((tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)),
      (nLoopT, .pred (decide (tt + 2 < trips L))), (nTripsM1, b32 (trips L - 1))] := by
    simp only [Holds]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rw [hfr43 _ (by decide), hfrt 336 (by simp)]; exact regv hat 336 (b32 (warpOf L g))
    · rw [hfr43 _ (by decide), hfrt 337 (by simp)]; exact regv hat 337 (Prologue.sb L 0)
    all_goals (rw [hfr43 _ (by decide)]; exact holds_mem hG3 (by simp))
  have hF4 : Holds t4.regs ([(nLoopT, .pred (decide (tt + 2 < trips L)))] ++
      [(nWarp, b32 (warpOf L g)), (337, Prologue.sb L 0),
        (nStatsPar, b32 ((statsIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2)), (nTrip, b32 (tt + 1)),
        (nTilePar, b32 ((tileIdx L ⟨.statsW 2, i, tt, w, m, l⟩ + 1) % 2))]) :=
    holds_sub hH4 fun x hx => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx ⊢
      tauto
  have h404 : t4.regs 404 = some (b32 (trips L - 1)) := holds_mem hH4 (by simp)
  have hl4 : t4.regs 3933 = some lv := by rw [hfr43 3933 (by decide)]; exact hl
  by_cases hT : tt + 2 < trips L
  · obtain ⟨t5, hr5, h5pc, h5sub, h5acc, h5f, hG5, hfr5⟩ :=
      aseg_steps (sw2_loop hpre hw8 hT _ _) hpLp2 h4pc' h4sub h4acc h4f hF4
    obtain ⟨hs1, hs2⟩ := idx_next (L := L) (i := i) (w := w) (m := m) (l := l)
      (m' := mNV L ⟨.statsW 2, i, tt, w, m, l⟩) (l' := lv) (t := tt) (.sW true) (.inl rfl)
    rw [← hs1, ← hs2] at hG5
    have h5404 : t5.regs 404 = some (b32 (trips L - 1)) := by
      rw [hfr5 404 (by rw [hwL2]; decide) (by simp)]; exact h404
    refine ⟨_, t5, run_comp hr4 hr5, ?_⟩
    simp only [hT, ↓reduceIte]
    refine ⟨by rw [h5pc]; rfl, h5sub, h5acc, h5f, sw2_loop_regs (atD_regs hat)
      (holds_append.mpr ⟨hG5, by simp [Holds, h5404]⟩) ?_ ?_, trivial⟩
    · intro r hr
      simp only [List.mem_append, not_or] at hr
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h3 h4 h5
      rw [hfr5 r (by rw [hwL2]; exact h6) (by simp; omega), hfr43 r (by omega)]
      refine hfr3 r ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨by omega, h2⟩, by omega⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hfr5 3933 (by rw [hwL2]; decide) (by simp)]; simpa [lmV] using hl4
      · rw [hfr5 3932 (by rw [hwL2]; decide) (by simp)]; simpa [lmV] using h4m
  · obtain ⟨t5, hr5, h5pc, h5sub, h5acc, h5f, hG5, hfr5⟩ :=
      aseg_steps (sw2_lst hpre hw8 hT _ _) hpL2 h4pc' h4sub h4acc h4f hF4
    obtain ⟨hs1, hs2⟩ := idx_next (L := L) (i := i) (w := w) (m := m) (l := l)
      (m' := mNV L ⟨.statsW 2, i, tt, w, m, l⟩) (l' := lv) (t := tt) .lSt (.inr rfl)
    rw [← hs1, ← hs2] at hG5
    have h5404 : t5.regs 404 = some (b32 (trips L - 1)) := by
      rw [hfr5 404 (by rw [hwS2]; decide) (by simp)]; exact h404
    refine ⟨_, t5, run_comp hr4 hr5, ?_⟩
    simp only [hT, ↓reduceIte]
    refine ⟨by rw [h5pc]; rfl, h5sub, h5acc, h5f, sw2_lst_regs (atD_regs hat)
      (holds_append.mpr ⟨hG5, by simp [Holds, h5404]⟩) ?_ ?_, trivial⟩
    · intro r hr
      simp only [List.mem_append, not_or] at hr
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1 h3 h4 h5
      rw [hfr5 r (by rw [hwS2]; exact h6) (by simp; omega), hfr43 r (by omega)]
      refine hfr3 r ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨by omega, h2⟩, by omega⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hfr5 3933 (by rw [hwS2]; decide) (by simp)]; simpa [lmV] using hl4
      · rw [hfr5 3932 (by rw [hwS2]; decide) (by simp)]; simpa [lmV] using h4m

/-- **A loop trip's statistics poll**: a failed poll polls again; a successful one runs the
loop tile's row sum and the move of the new maximum (`SumOk1`), then the next trip's score poll
or the store of the row sum; otherwise the thread is dead. -/
theorem step_statsW2 (hpre : Pre P L mem0) (d : D) (hs : d.site = .statsW 2) :
    (machine L g).StepAt d := by
  obtain ⟨s, i, tt, w, m, l⟩ := d
  simp only at hs; subst hs
  refine stepAt_postR (ins := Cert.Shard7.instr_mbarWait_34) Cert.Shard7.code_mbarWait_34 rfl rfl
    ?_
  intro t e u hat hi hf
  simp only [Cert.Shard7.instr_mbarWait_34] at hf
  obtain ⟨m', q, ok, acq, sc, rfl, rfl⟩ := Correction.fires_wait_cont hf
  have htr : tt + 1 < trips L := hi.trip rfl
  obtain ⟨-, -, hpA, hpF, -, -, -, -, -, -, -, hwA, hwF⟩ := paths_ok
  obtain ⟨-, hck1, -, -, hlen1, hdisj, -, -⟩ := sum_checks
  have hu : ∀ r, r ≠ 5666 → (PTX.next (setReg t 5666 (.pred ok))).regs r = t.regs r := by
    intro r hr; simp [PTX.next, setReg, hr]
  have hu5 : (PTX.next (setReg t 5666 (.pred ok))).regs 5666 = some (.pred ok) := by
    simp [PTX.next, setReg]
  have hupc : (PTX.next (setReg t 5666 (.pred ok))).pc = 3588 := by
    simp [PTX.next, setReg, atD_pc hat]; rfl
  have husub : (PTX.next (setReg t 5666 (.pred ok))).sub = 0 := by
    simp [PTX.next, setReg, atD_sub hat]; rfl
  have huacc : (PTX.next (setReg t 5666 (.pred ok))).acc = [] := by
    simp [PTX.next, setReg, atD_acc hat]
  have huf : (PTX.next (setReg t 5666 (.pred ok))).fault = none := by
    simp [PTX.next, setReg, atD_fault hat]
  have hprob : ∀ j : Fin 128,
      t.regs (rProb true j.val) = some (p1V L ⟨.statsW 2, i, tt, w, m, l⟩ j.val) := atD_fam hat
  have hpn : ∀ j : Fin 128, rProb true j.val ∈ probRegs true := fun j => by
    rw [← regs_fam.2.2.1]; exact List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩
  have hp5 : ∀ r ∈ probRegs true, r ≠ 5666 := by
    intro r hr h; subst h
    have := List.all_eq_true.mp hdisj 5666 (by simp)
    simp [hr] at this
  cases ok with
  | false =>
    obtain ⟨t1, hr1, h1pc, h1sub, h1acc, h1f, -, hfr1⟩ :=
      aseg_steps (L := L) (g := g) sw2_f hpF hupc husub huacc huf (by simp [Holds, hu5])
    have hfr : ∀ r, r ∉ [5666] → t1.regs r = t.regs r := fun r hr => by
      rw [hfr1 r (by rw [hwF]; simp) (by simpa using hr), hu r (by simpa using hr)]
    refine .inl ⟨⟨.statsW 2, i, tt, w, m, l⟩, t1, by simp [next], run_rtg hr1,
      ⟨by rw [h1pc]; rfl, h1sub, h1acc, h1f, ?_, ?_⟩, hi⟩
    · exact regsHold_frame (atD_regs hat) (fun _ h => h)
        (keys_frame (by ar_keys [regTbl_sw2, loopTbl, tripTbl]) hfr)
    · intro j
      rw [hfr _ (by simpa using hp5 _ (hpn j))]
      exact hprob j
  | true =>
    obtain ⟨t1, hr1, h1pc, h1sub, h1acc, h1f, -, hfr1⟩ :=
      aseg_steps (L := L) (g := g) sw2_a hpA hupc husub huacc huf (by simp [Holds, hu5])
    have ht1 : ∀ r, r ≠ 5666 → t1.regs r = t.regs r := fun r hr => by
      rw [hfr1 r (by rw [hwA]; simp) (by simpa using hr), hu r hr]
    obtain ⟨hc1, hc2, hc3, hc4⟩ := runCheck_spec hck1
    have hS := stepsTo_orun (K := kernel) (A := asms) (L := L) (g := g) (pc := 3590)
      (dom := [3933, 513] ++ probRegs true) (V := valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩)
      (oCodeB_of sum1_code) hc1 (oReq_of_noReq _ hc3) hc2 (orules_asms _ _ hc4)
    obtain ⟨hv0, -, hv1, hv2, -⟩ := sum1_vals (L := L) (g := g) ⟨.statsW 2, i, tt, w, m, l⟩
    have hdom1 : ∀ r ∈ [3933, 513] ++ probRegs true,
        t1.regs r = some (valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩ r) := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [ht1 _ (by decide), hv1]; exact regv hat 3933 l
        · rw [ht1 _ (by decide), hv2]
          exact regv hat 513 (alphaV L ⟨.statsW 2, i, tt, w, m, l⟩)
      · exact fam_dom regs_fam.2.2.1 hv0 (fun j hj =>
          (ht1 _ (hp5 _ (hpn ⟨j, hj⟩))).trans (hprob ⟨j, hj⟩)) r hr
    obtain ⟨hS1, hS2⟩ := hS t1 (by rw [h1pc]) h1sub h1acc h1f hdom1
    by_cases hC1 : oCond (valueOf L g ⟨.statsW 2, i, tt, w, m, l⟩) sum1Items
    · obtain ⟨t2, hr2, h2pc, h2sub, h2acc, h2f, hfr2, hd2⟩ := hS1 hC1
      obtain ⟨n3, t3, hr3, h3pc, h3sub, h3acc, h3f, hG3, hfr3'⟩ := sw2_pre hpre hat hi
        (by rw [h2pc, hlen1]) h2sub h2acc h2f (fun r h1 h2 => (hfr2 r h1).trans (ht1 r h2))
      have hfr3 : ∀ r, r ∉ [5666] ++ oWrites sum1Items ++ [3934, 3931, 3935, 286, 404] →
          t3.regs r = t.regs r := by
        intro r hr
        simp only [List.mem_append, not_or] at hr
        obtain ⟨⟨h1, h2⟩, h3⟩ := hr
        rw [hfr3' r h3, hfr2 r h2, ht1 r (by simpa using h1)]
      have hl3 : t3.regs 3933 = some (lsum1V L ⟨.statsW 2, i, tt, w, m, l⟩) := by
        rw [hfr3' 3933 (by decide), hd2 3933 (List.mem_append_left _ (by decide +kernel)),
          (sum1_vals (L := L) (g := g) _).2.1]
      by_cases hM : (mNV L ⟨.statsW 2, i, tt, w, m, l⟩).bytes = 4
      · have hC : StatsOk L g 2 ⟨.statsW 2, i, tt, w, m, l⟩ := statsOk_2.mpr ⟨hC1, hM⟩
        obtain ⟨n, t5, hr5, hat5⟩ := sw2_tail hpre hat hi hM h3pc h3sub h3acc h3f hG3 hfr3 hl3
        refine .inl ⟨_, t5, by simp only [next, hC, ↓reduceIte, afterStats]; rfl,
          run_rtg (run_comp hr1 (run_comp hr2 (run_comp hr3 hr5))), ?_, ?_⟩
        · simpa only [apply_ite] using hat5
        · split
          · exact ⟨hi.warp, fun _ => hi.item rfl, fun h => by simp at h, fun h => by simp at h,
              fun h => by simp [Site.tile0] at h, fun _ => by simp only; omega,
              fun h => by simp at h, lsum1V_bytes L _⟩
          · exact ⟨hi.warp, fun _ => hi.item rfl, fun h => by simp at h, fun h => by simp at h,
              fun h => by simp [Site.tile0] at h, fun h => by simp [Site.inTrip] at h,
              fun _ => by simp only; omega, lsum1V_bytes L _⟩
      · have hC : ¬ StatsOk L g 2 ⟨.statsW 2, i, tt, w, m, l⟩ :=
          fun h => hM (statsOk_2.mp h).2
        exact .inr ⟨by simp [next, hC], dead_of_run hr1 (dead_of_run hr2 (dead_of_run hr3
          (sw2_dead hat hM h3pc h3sub h3acc h3f hfr3)))⟩
    · have hC : ¬ StatsOk L g 2 ⟨.statsW 2, i, tt, w, m, l⟩ := fun h => hC1 (statsOk_2.mp h).1
      exact .inr ⟨by simp [next, hC], dead_of_run hr1 (hS2 hC1)⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Softmax
