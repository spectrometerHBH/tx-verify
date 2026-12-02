-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Softmax
public import Kernels.TmlFa4Fwd.Proof.Ref.Correction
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
import Kernels.TmlFa4Fwd.Proof.Cert.Paths4
import Kernels.TmlFa4Fwd.Proof.Cert.Paths5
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
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5Base

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open Cert
noncomputable section
set_option maxRecDepth 8192
set_option maxRecDepth 8192
local macro "pcc_sm_step" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    first
    | pcc_unroll_step [$ts,*]
    | (apply PTX.V5.Cert.execPath_step
       (on_goal 1 => first
         | rfl
         | (simp only [PTX.next, PTX.skip, PTX.setReg, $ts,*]; try rfl)
         | omega)
       (on_goal 1 =>
         apply execInstr_selp_bits rfl
         · pcc_read_eval [$ts,*]
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · simp only [PTX.readValue, PTX.readBits, PTX.readReg, PTX.V5.Core.b32, PTX.V5.Core.b64,
             PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
             PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
             bind, Except.bind, pure, Except.pure, Function.update, $ts,*]; rfl
         · rfl
         · rfl))))
local macro "pcc_sm" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try dsimp only at *
    try rw [execPath_core_eq (by decide +kernel)]
    try (conv_lhs => arg 4; simp only [List.drop, List.take, List.append, $ts,*])
    try (conv_lhs => arg 5; simp only [PTX.next, setReg, mbarStateDest, Site.pc, Rd.pc,
      Fin.val_zero, Fin.val_one, Fin.val_two, Bool.false_eq_true, ↓reduceIte, Nat.reduceAdd])
    try rw [PTX.V5.Cert.init_tstate_toRegs]
    try pcc_over_init
    (repeat pcc_sm_step [PTX.next, setReg, w32, Function.update, $ts,*])
    try rfl))
/-! ## SC1: first-pass scheduler scan sites -/

private theorem sc1_fresh {m : List (Nat × Value)} {base : Nat → Option Value} {ks : List Nat}
    (h : ks.all (fun r => freshFrom (m.map Prod.fst) r) = true) :
    ∀ r ∈ ks, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private theorem sc1_fresh2 {m1 m2 : List (Nat × Value)} {base : Nat → Option Value}
    {ks : List Nat} (h1 : ks.all (fun r => freshFrom (m1.map Prod.fst) r) = true)
    (h2 : ks.all (fun r => freshFrom (m2.map Prod.fst) r) = true) :
    ∀ r ∈ ks, toRegsOver m1 (toRegsOver m2 base) r = base r :=
  fun r hr => (toRegsOver_of_fresh (List.all_eq_true.mp h1 r hr)).trans
    (toRegsOver_of_fresh (List.all_eq_true.mp h2 r hr))

private theorem sc1_upd {f g : Nat → Option Value} {a : Nat} {b : Option Value} {ks : List Nat}
    (ha : ks.contains a = false) (hg : ∀ r ∈ ks, f r = g r) :
    ∀ r ∈ ks, Function.update f a b r = g r := by
  intro r hr
  rw [Function.update_of_ne (by rintro rfl; simp [hr] at ha)]
  exact hg r hr

local macro "sc1_keep" : tactic => `(tactic| (
  try dsimp only
  first
  | exact sc1_fresh (by simp only [List.map_cons, List.map_nil]; decide)
  | exact sc1_fresh2 (by simp only [List.map_cons, List.map_nil]; decide)
      (by simp only [List.map_cons, List.map_nil]; decide)
  | repeat (first | exact fun _ _ => rfl | refine sc1_upd (by decide) ?_)))

private theorem sc1_next_setReg {pc r : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {v : Value} : PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ r v) =
      ⟨pc + 1, toRegsOver [(r, v)] regs, cf, 0, [], none⟩ := by
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver, Function.update]
  · simp [toRegsOver, Function.update, hk]

theorem stepAt_bar1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .bar1 v) := by
  refine stepAtL_of_post Shard3.code_bar_3 rfl rfl ?_
  intro t e u hat _ hf
  have hu := fires_barSyncN_cont hf
  subst hu
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hb⟩ := hat
  dsimp only [D.mk', Site.pc, Fin.val_zero] at hpc hflt hsub hacc
  subst hpc hflt hsub hacc
  simp only [SiteRegs, rBatch0_eq] at hb
  have hq : regs 7506 = some (b64 p.cuQBase) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2; simpa only [rStart_eq] using this
  by_cases hgt : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = true
  · refine .lands (path := Paths4.path_entry_674) (by simp [succ, passStart, D.ite, hgt]; rfl)
      Paths4.path_entry_674_ok ?_
    simp only [scmp, PTX.compare, laneW, r32, truncBits_idem, gt_iff_lt] at hgt
    refine ⟨_, by pcc_sm [hb, hgt, Paths4.path_entry_674], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
    · sc1_keep
    · simp only [SiteRegs, rS4_eq, rBatch0_eq]
      refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update, hb, i32, truncBits]
  · have hgt' : scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) = false := by simpa using hgt
    refine .lands (path := Paths4.path_entry_674 ++ Paths4.path_entry_675)
      (by simp [succ, passStart, D.ite, hgt']; rfl)
      (Step.checkCodeTable_append Paths4.path_entry_674_ok Paths4.path_entry_675_ok) ?_
    simp only [scmp, PTX.compare, laneW, r32, truncBits_idem, gt_iff_lt] at hgt'
    refine ⟨_, by pcc_sm [hb, hq, hgt', Paths4.path_entry_674, Paths4.path_entry_675], ?_,
      .inl ⟨rfl, rfl, rfl⟩⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
    · sc1_keep
    · simp only [SiteRegs, rS4_eq, rBatch0_eq]
      refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update, hb, i32, truncBits]

private theorem sc1_afterLoad1 {pc r : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {ds : List Nat} {bs : List (Option Byte)} {v : Value} (hds : ds = [r])
    (h : rebuild 3 bs = .ok v) :
    afterLoad ⟨pc, regs, cf, 0, [], none⟩ ds bs =
      ⟨pc + 1, Function.update regs r (some v), cf, 0, [], none⟩ := by
  subst hds; simp [afterLoad, h, setRegs, setReg]

theorem stepAt_word_first {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.word .first) v) := by
  refine stepAtL_of_post Shard4.code_load_48 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, bs, he, rfl⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  dsimp only [D.mk', Site.pc, Fin.val_zero] at hpc hflt hsub hacc
  subst hpc hflt hsub hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, -⟩ := hsr
  cases hrb : rebuild 3 bs with
  | error f => exact .fault (f := f) (by simp [succ, he, hrb]) (by simp [afterLoad, hrb])
  | ok x =>
    cases x with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here (by simp [succ, he, hrb, word32]; rfl) ?_ ?_
        rotate_left; · exact .inl ⟨rfl, rfl, rfl⟩
        simp only [MemAccess.regs, List.filterMap_cons, List.filterMap_nil, id]
        rw [sc1_afterLoad1 rfl hrb]
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc1_keep
        · simp only [SiteRegs, rS4_eq, rBatch0_eq]
          refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update, hl, hb]
      · exact .stop (by simp [succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [succ, he, hrb, word32])

theorem stepAt_word_loop {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.word .loop) v) := by
  refine stepAtL_of_post Shard4.code_load_49 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, bs, he, rfl⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  dsimp only [D.mk', Site.pc, Fin.val_zero] at hpc hflt hsub hacc
  subst hpc hflt hsub hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, hc1, hrq, hac, hgr, -⟩ := hsr
  cases hrb : rebuild 3 bs with
  | error f => exact .fault (f := f) (by simp [succ, he, hrb]) (by simp [afterLoad, hrb])
  | ok x =>
    cases x with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths4.path_entry_689) (by simp [succ, he, hrb, word32]; rfl)
          Paths4.path_entry_689_ok ?_
        simp only [MemAccess.regs, List.filterMap_cons, List.filterMap_nil, id]
        rw [sc1_afterLoad1 rfl hrb]
        refine ⟨_, by pcc_sm [hl, Paths4.path_entry_689], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc1_keep
        · simp only [SiteRegs, rS4_eq, rBatch0_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [Function.update, hl, hb, hsk, hh, hc1, hrq, hac, hgr, scmpi, PTX.compare, i32]
      · exact .stop (by simp [succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [succ, he, hrb, word32])

private theorem sc1_notin {ks ws : List Nat} {r : Nat}
    (h : ks.all (fun k => !ws.contains k) = true) (hr : r ∈ ks) : r ∉ ws := by
  have := List.all_eq_true.mp h r hr
  simpa using this

private theorem sc1_seg676F {p : Params} {L : Launch} {g : Nat}
    {t : TState} {x w : BitVec 64} (hpc : t.pc = 3112) (hf : t.fault = none) (hs : t.sub = 0)
    (ha : t.acc = []) (hx : t.regs 2683 = some (.bits 32 x)) (hw : t.regs 7237 = some (w32 w))
    (hl : t.regs 1215 = some (w32 (laneW L g))) (hb : t.regs 7247 = some (b32 p.batch))
    (hsk1 : skipFirst p L g = false) :
    ∃ t', execPath Assumptions.all L g Paths4.path_entry_676 t = some t' ∧ t'.pc = 3119 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [1216, 439, 440, 16, 7240, 441] → t'.regs k = t.regs k) ∧
      t'.regs 1216 = some (w32 (sub32 x w)) ∧ t'.regs 441 = some (.pred (skipFirst p L g)) := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha hx hw hl hb; subst hpc hf hs ha
  have hsk := hsk1
  simp only [skipFirst, scmpi, scmp, PTX.compare, laneW, r32, i32, truncBits_idem] at hsk
  refine ⟨_, by
    pcc_sm [hx, hw, hl, hb, Paths4.path_entry_676]
    , by erw [hsk]; rfl, by erw [hsk]; rfl, by erw [hsk]; rfl, by erw [hsk]; rfl,
    fun k hk => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    erw [hsk]; simp [skip, hk]
  · erw [hsk]; simp [skip, sub32]
  · erw [hsk]; simp [skip, hsk1]

private theorem sc1_seg677 {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    {t : TState} {x w : BitVec 64} (hpc : t.pc = 3119) (hf : t.fault = none) (hs : t.sub = 0)
    (ha : t.acc = []) (h1216 : t.regs 1216 = some (w32 (sub32 x w))) :
    ∃ t', execPath Assumptions.all L g (Paths4.path_entry_677 ++ Paths4.path_entry_678) t =
      some t' ∧ t'.pc = 3130 ∧ t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [2684, 2685, 2686, 2687, 2688, 442, 443, 444, 2689, 7240, 7140] →
        t'.regs k = t.regs k) ∧
      t'.regs 7240 = some (w32 (tilesOf x w)) ∧ t'.regs 7140 = some (w32 (headsW p)) := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha h1216; subst hpc hf hs ha
  have h17 := param17_eq hp
  refine ⟨_, by pcc_sm [h1216, h17, Paths4.path_entry_677, Paths4.path_entry_678], rfl, rfl,
    rfl, rfl, fun k hk => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [hk]
  · simp [tilesOf, sel, sub32, add32, shru, shrs, andi, scmpi, scmp, PTX.compare,
      i32, r32, truncBits_idem]
  · simp [headsW, paramW]

set_option maxRecDepth 32768 in
theorem stepAt_down_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.down .first) v) := by
  refine stepAtL_of_post Shard4.code_shfl_306 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  dsimp only [D.mk', Site.pc, Fin.val_zero] at hpc hflt hsub hacc
  subst hpc hflt hsub hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hw⟩ := hsr
  have h17 := param17_eq hp
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      by_cases hsk0 : skipFirst p L g = true
      · refine .lands (path := Paths4.path_entry_676 ++ Paths4.path_entry_678)
          (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths4.path_entry_676_ok Paths4.path_entry_678_ok) ?_
        have hsk := hsk0
        simp only [skipFirst, scmpi, scmp, PTX.compare, laneW, r32, i32, truncBits_idem] at hsk
        refine ⟨_, by
          pcc_sm [hl, hb, hw, h17, Paths4.path_entry_676, Paths4.path_entry_678]
          split
          · pcc_sm [h17]
          · rename_i hc; erw [hsk] at hc; exact absurd rfl hc, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc1_keep
        · simp only [SiteRegs, rS4_eq, rBatch0_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            first
            | (rw [hsk0]; simp only [PTX.V5.Tactics.reduceToRegsOver]; erw [hsk])
            | simp [toRegsOver, hl, hb, hsk0, tlOf, headsW, paramW, sel, i32, truncBits]
      · have hsk1 : skipFirst p L g = false := by simpa using hsk0
        refine .lands (path := Paths4.path_entry_676 ++ (Paths4.path_entry_677 ++
            Paths4.path_entry_678))
          (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths4.path_entry_676_ok (Step.checkCodeTable_append
            Paths4.path_entry_677_ok Paths4.path_entry_678_ok)) ?_
        obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hfr1, h1216, h441⟩ :=
          sc1_seg676F (x := x) (w := v.sc.w)
            (t := ⟨3111 + 1, toRegsOver [(2683, .bits 32 x)] regs, cf, 0, [], none⟩)
            rfl rfl rfl rfl (by simp) (by simp [hw]) (by simp [hl]) (by simp [hb]) hsk1
        obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hfr2, h7240, h7140⟩ :=
          sc1_seg677 hp hpc1 hf1 hs1 ha1 h1216
        have hfr : ∀ r, r ∉ [1216, 439, 440, 16, 7240, 441] →
            r ∉ [2684, 2685, 2686, 2687, 2688, 442, 443, 444, 2689, 7240, 7140] → r ≠ 2683 →
            t2.regs r = regs r := fun r h1 h2 h3 => by
          rw [hfr2 r h2, hfr1 r h1]; simp [h3]
        refine ⟨t2, execPath_append hx1 hx2, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨hpc2, hf2, hs2, ha2, startRegs_frame hst fun r hr =>
          hfr r (sc1_notin (by decide) hr) (sc1_notin (by decide) hr)
            (by rintro rfl; exact absurd hr (by decide)), ?_⟩
        simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨(hfr 1215 (by decide) (by decide) (by decide)).trans hl,
          (hfr 7247 (by decide) (by decide) (by decide)).trans hb,
          (hfr2 441 (by decide)).trans h441, h7140, ?_, fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩
        rw [h7240]; simp [tlOf, hsk1, sel]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])
private theorem sc1_seg690T {p : Params} {L : Launch} {g : Nat}
    {t : TState} {x w grp : BitVec 64} (hpc : t.pc = 3172) (hf : t.fault = none)
    (hs : t.sub = 0) (ha : t.acc = []) (hx : t.regs 2704 = some (.bits 32 x))
    (hw : t.regs 7239 = some (w32 w)) (hq : t.regs 1219 = some (w32 (reqOf L g grp)))
    (hb : t.regs 7247 = some (b32 p.batch))
    (h453 : t.regs 453 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false grp = true) :
    ∃ t', execPath Assumptions.all L g Paths4.path_entry_690 t = some t' ∧ t'.pc = 3187 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [1220, 454, 7240, 455] → t'.regs k = t.regs k) ∧
      t'.regs 7240 = some (w32 (i32 0)) := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha hx hw hq hb h453; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [hx, hw, hq, hb, h453, Paths4.path_entry_690], ?_⟩
  split
  · refine ⟨rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [hk]
    · simp [i32]
  · rename_i hc
    simp only [skipLoop, reqOf, batchOf, scmpi, scmp, PTX.compare, laneW, add32, addi, r32,
      i32, truncBits_idem, Bool.false_eq_true, ↓reduceIte] at hsk hc
    simp at hsk hc
    omega

private theorem sc1_seg690F {p : Params} {L : Launch} {g : Nat}
    {t : TState} {x w grp : BitVec 64} (hpc : t.pc = 3172) (hf : t.fault = none)
    (hs : t.sub = 0) (ha : t.acc = []) (hx : t.regs 2704 = some (.bits 32 x))
    (hw : t.regs 7239 = some (w32 w)) (hq : t.regs 1219 = some (w32 (reqOf L g grp)))
    (hb : t.regs 7247 = some (b32 p.batch))
    (h453 : t.regs 453 = some (.pred (scmpi .eq .b (laneW L g) 31)))
    (hsk : skipLoop p L g false grp = false) :
    ∃ t', execPath Assumptions.all L g Paths4.path_entry_690 t = some t' ∧ t'.pc = 3177 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [1220, 454, 7240, 455] → t'.regs k = t.regs k) ∧
      t'.regs 1220 = some (w32 (sub32 x w)) := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha hx hw hq hb h453; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [hx, hw, hq, hb, h453, Paths4.path_entry_690], ?_⟩
  split
  · rename_i hc
    simp only [skipLoop, reqOf, batchOf, scmpi, scmp, PTX.compare, laneW, add32, addi, r32,
      i32, truncBits_idem, Bool.false_eq_true, ↓reduceIte] at hsk hc
    simp at hsk hc
    omega
  · refine ⟨rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [skip, hk]
    · simp [skip, sub32]

private theorem sc1_seg691 {L : Launch} {g : Nat}
    {t : TState} {x w : BitVec 64} (hpc : t.pc = 3177) (hf : t.fault = none) (hs : t.sub = 0)
    (ha : t.acc = []) (h1220 : t.regs 1220 = some (w32 (sub32 x w))) :
    ∃ t', execPath Assumptions.all L g Paths4.path_entry_691 t = some t' ∧ t'.pc = 3187 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [2705, 2706, 2707, 2708, 2709, 456, 457, 458, 2710, 7240] →
        t'.regs k = t.regs k) ∧
      t'.regs 7240 = some (w32 (tilesOf x w)) := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha h1220; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [h1220, Paths4.path_entry_691], rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [hk]
  · simp [tilesOf, sel, sub32, add32, shru, shrs, andi, scmpi, scmp, PTX.compare, i32, r32,
      truncBits_idem]

private theorem sc1_seg692 {L : Launch} {g : Nat}
    {t : TState} (hpc : t.pc = 3187) (hf : t.fault = none) (hs : t.sub = 0)
    (ha : t.acc = []) (hl : t.regs 1215 = some (w32 (laneW L g))) :
    ∃ t', execPath Assumptions.all L g Paths4.path_entry_692 t = some t' ∧ t'.pc = 3192 ∧
      t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
      (∀ k, k ∉ [459, 460, 461, 462, 463] → t'.regs k = t.regs k) ∧
      LanePredRegs L g 3187 t' := by
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  dsimp only at hpc hf hs ha hl; subst hpc hf hs ha
  refine ⟨_, by pcc_sm [hl, Paths4.path_entry_692], rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [hk]
  · simp only [LanePredRegs, Nat.reduceAdd, rS4_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [scmpi, PTX.compare, laneW, r32, i32, truncBits_idem]

theorem stepAt_down_loop {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.down .loop) v) := by
  refine stepAtL_of_post Shard4.code_shfl_313 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  dsimp only [D.mk', Site.pc, Fin.val_zero] at hpc hflt hsub hacc
  subst hpc hflt hsub hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, hw, h453⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      have hx0 : toRegsOver [(2704, .bits 32 x)] regs 2704 = some (.bits 32 x) := by simp
      have hfr0 : ∀ r, r ≠ 2704 → toRegsOver [(2704, .bits 32 x)] regs r = regs r :=
        fun r h => by simp [h]
      cases hsl : skipLoop p L g false v.sc.grp
      · refine .lands (path := Paths4.path_entry_690 ++ (Paths4.path_entry_691 ++
            Paths4.path_entry_692)) (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths4.path_entry_690_ok (Step.checkCodeTable_append
            Paths4.path_entry_691_ok Paths4.path_entry_692_ok)) ?_
        obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hfr1, h1220⟩ :=
          sc1_seg690F (x := x) (w := v.sc.w) (grp := v.sc.grp)
            (t := ⟨3171 + 1, toRegsOver [(2704, .bits 32 x)] regs, cf, 0, [], none⟩)
            rfl rfl rfl rfl hx0 ((hfr0 _ (by decide)).trans hw)
            ((hfr0 _ (by decide)).trans hq) ((hfr0 _ (by decide)).trans hb)
            ((hfr0 _ (by decide)).trans h453) hsl
        obtain ⟨t2, hx2, hpc2, hf2, hs2, ha2, hfr2, h7240⟩ := sc1_seg691 (L := L) (g := g)
          hpc1 hf1 hs1 ha1 h1220
        obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hfr3, hlp⟩ := sc1_seg692 hpc2 hf2 hs2 ha2
          ((hfr2 _ (by decide)).trans ((hfr1 _ (by decide)).trans
            ((hfr0 _ (by decide)).trans hl)))
        have hfr : ∀ r, r ∉ [1220, 454, 7240, 455] →
            r ∉ [2705, 2706, 2707, 2708, 2709, 456, 457, 458, 2710, 7240] →
            r ∉ [459, 460, 461, 462, 463] → r ≠ 2704 → t3.regs r = regs r :=
          fun r h1 h2 h3 h0 => by rw [hfr3 r h3, hfr2 r h2, hfr1 r h1]; exact hfr0 r h0
        refine ⟨t3, execPath_append hx1 (execPath_append hx2 hx3), ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨hpc3, hf3, hs3, ha3, startRegs_frame hst fun r hr =>
          hfr r (sc1_notin (by decide) hr) (sc1_notin (by decide) hr) (sc1_notin (by decide) hr)
            (by rintro rfl; exact absurd hr (by decide)), ?_⟩
        simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨(hfr 1215 (by decide) (by decide) (by decide) (by decide)).trans hl,
          (hfr 7247 (by decide) (by decide) (by decide) (by decide)).trans hb,
          (hfr 441 (by decide) (by decide) (by decide) (by decide)).trans hsk,
          (hfr 7140 (by decide) (by decide) (by decide) (by decide)).trans hh,
          (hfr 1217 (by decide) (by decide) (by decide) (by decide)).trans h3155,
          (hfr 1219 (by decide) (by decide) (by decide) (by decide)).trans hq,
          (hfr 7238 (by decide) (by decide) (by decide) (by decide)).trans hac,
          (hfr 7243 (by decide) (by decide) (by decide) (by decide)).trans hgr, ?_, hlp,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        rw [hfr3 _ (by decide), h7240]; simp [tlOf, hsl, sel]
      · refine .lands (path := Paths4.path_entry_690 ++ Paths4.path_entry_692)
          (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths4.path_entry_690_ok Paths4.path_entry_692_ok) ?_
        obtain ⟨t1, hx1, hpc1, hf1, hs1, ha1, hfr1, h7240⟩ :=
          sc1_seg690T (x := x) (w := v.sc.w) (grp := v.sc.grp)
            (t := ⟨3171 + 1, toRegsOver [(2704, .bits 32 x)] regs, cf, 0, [], none⟩)
            rfl rfl rfl rfl hx0 ((hfr0 _ (by decide)).trans hw)
            ((hfr0 _ (by decide)).trans hq) ((hfr0 _ (by decide)).trans hb)
            ((hfr0 _ (by decide)).trans h453) hsl
        obtain ⟨t3, hx3, hpc3, hf3, hs3, ha3, hfr3, hlp⟩ := sc1_seg692 hpc1 hf1 hs1 ha1
          ((hfr1 _ (by decide)).trans ((hfr0 _ (by decide)).trans hl))
        have hfr : ∀ r, r ∉ [1220, 454, 7240, 455] →
            r ∉ [459, 460, 461, 462, 463] → r ≠ 2704 → t3.regs r = regs r :=
          fun r h1 h3 h0 => by rw [hfr3 r h3, hfr1 r h1]; exact hfr0 r h0
        refine ⟨t3, execPath_append hx1 hx3, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨hpc3, hf3, hs3, ha3, startRegs_frame hst fun r hr =>
          hfr r (sc1_notin (by decide) hr) (sc1_notin (by decide) hr)
            (by rintro rfl; exact absurd hr (by decide)), ?_⟩
        simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨(hfr 1215 (by decide) (by decide) (by decide)).trans hl,
          (hfr 7247 (by decide) (by decide) (by decide)).trans hb,
          (hfr 441 (by decide) (by decide) (by decide)).trans hsk,
          (hfr 7140 (by decide) (by decide) (by decide)).trans hh,
          (hfr 1217 (by decide) (by decide) (by decide)).trans h3155,
          (hfr 1219 (by decide) (by decide) (by decide)).trans hq,
          (hfr 7238 (by decide) (by decide) (by decide)).trans hac,
          (hfr 7243 (by decide) (by decide) (by decide)).trans hgr, ?_, hlp,
          fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        rw [hfr3 _ (by decide), h7240]; simp [tlOf, hsl, sel]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_first_0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first 0) v) := by
  refine stepAtL_of_post Shard4.code_shfl_307 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3130 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, htl, h1, h2, h3, h4⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_679) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_679_ok ?_
      refine ⟨_, by pcc_sm [hl, htl, Paths4.path_entry_679], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, htl, ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_first_1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first 1) v) := by
  refine stepAtL_of_post Shard4.code_shfl_308 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3134 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, htl, h1, h2, h3, h4⟩ := hsr
  have hp1 := h1 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_680) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_680_ok ?_
      refine ⟨_, by pcc_sm [hl, hp1, Paths4.path_entry_680], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, htl, hp1, ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_first_2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first 2) v) := by
  refine stepAtL_of_post Shard4.code_shfl_309 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3138 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, htl, h1, h2, h3, h4⟩ := hsr
  have hp1 := h1 (by decide)
  have hp2 := h2 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_681) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_681_ok ?_
      refine ⟨_, by pcc_sm [hl, hp2, Paths4.path_entry_681], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, htl, hp1, hp2, ps1, psk, add32, sel, scmpi,
            PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_first_3 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first 3) v) := by
  refine stepAtL_of_post Shard4.code_shfl_310 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3142 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, htl, h1, h2, h3, h4⟩ := hsr
  have hp1 := h1 (by decide)
  have hp2 := h2 (by decide)
  have hp3 := h3 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_682) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_682_ok ?_
      refine ⟨_, by pcc_sm [hl, hp3, Paths4.path_entry_682], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, htl, hp1, hp2, hp3, ps1, psk, add32, sel, scmpi,
            PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_first_4 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first 4) v) := by
  refine stepAtL_of_post Shard4.code_shfl_311 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3146 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, htl, -, -, -, h4⟩ := hsr
  have hp4 := h4 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_683) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_683_ok ?_
      refine ⟨_, by pcc_sm [hl, hp4, Paths4.path_entry_683], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, htl, prefixD, prefixOf, ps1, psk, add32, sel, scmpi,
            PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

theorem stepAt_up_first {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    StepAtL (code p L g) (D.mk' (.up .first j) v) := by
  fin_cases j
  · exact sc1_up_first_0 v
  · exact sc1_up_first_1 v
  · exact sc1_up_first_2 v
  · exact sc1_up_first_3 v
  · exact sc1_up_first_4 v

private theorem sc1_up_loop_0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop 0) v) := by
  refine stepAtL_of_post Shard4.code_shfl_314 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3192 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    -, -, -, -⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_693) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_693_ok ?_
      refine ⟨_, by pcc_sm [hq4, htl, Paths4.path_entry_693], ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_loop_1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop 1) v) := by
  refine stepAtL_of_post Shard4.code_shfl_315 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3195 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    h1, -, -, -⟩ := hsr
  have hp1 := h1 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_694) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_694_ok ?_
      refine ⟨_, by pcc_sm [hq3, hp1, Paths4.path_entry_694], ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hp1, ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_loop_2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop 2) v) := by
  refine stepAtL_of_post Shard4.code_shfl_316 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3198 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    h1, h2, -, -⟩ := hsr
  have hp1 := h1 (by decide)
  have hp2 := h2 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_695) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_695_ok ?_
      refine ⟨_, by pcc_sm [hq2, hp2, Paths4.path_entry_695], ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hp1, hp2, ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_loop_3 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop 3) v) := by
  refine stepAtL_of_post Shard4.code_shfl_317 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3201 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, h1, h2, h3,
    -⟩ := hsr
  have hp1 := h1 (by decide)
  have hp2 := h2 (by decide)
  have hp3 := h3 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_696) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_696_ok ?_
      refine ⟨_, by pcc_sm [hq1, hp3, Paths4.path_entry_696], ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hp1, hp2, hp3, ps1, psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc1_up_loop_4 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop 4) v) := by
  refine stepAtL_of_post Shard4.code_shfl_318 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 3204 := hpc
  obtain rfl : flt = none := hflt
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    -, -, -, h4⟩ := hsr
  have hp4 := h4 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc1_next_setReg]
      refine .lands (path := Paths4.path_entry_697) (by simp [succ, he, word32]; rfl)
        Paths4.path_entry_697_ok ?_
      refine ⟨_, by pcc_sm [hq0, hp4, Paths4.path_entry_697], ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc1_keep
      · simp only [SiteRegs, rS4_eq, rBatch0_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hb, hsk, hh, h3155, hq, hac, hgr, htl, prefixD, prefixOf, ps1,
            psk, add32, sel, scmpi, PTX.compare,
            laneW, r32, i32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

theorem stepAt_up_loop {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop j) v) := by
  fin_cases j
  · exact sc1_up_loop_0 v
  · exact sc1_up_loop_1 v
  · exact sc1_up_loop_2 v
  · exact sc1_up_loop_3 v
  · exact sc1_up_loop_4 v


private theorem sc2_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sc2_rtg {L : Launch} {g : Nat} {path : List (Nat × Instr)} {u t1 : TState}
    (hc : checkCodeTable kernel path) (hx : execPath Assumptions.all L g path u = some t1) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1 :=
  run_rtg (runPath_generic hc hx)

/-- The outcome of a local run from `u`: a reached state at `pc` with clean control fields,
registers outside `W` unchanged, and the facts `P`. -/
private def sc2_Run (L : Launch) (g : Nat) (u : TState) (pc : Nat) (W : List Nat)
    (P : TState → Prop) : Prop :=
  ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧ t'.pc = pc ∧
    t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧ (∀ r, r ∉ W → t'.regs r = u.regs r) ∧
    P t'

set_option hygiene false in
local macro "sc2_frame" : tactic => `(tactic| (
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Function.update, hr]))

local macro "sc2_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  try simp only [sel, w32, sub32, add32, shrs, shru, andi, scmpi, scmp, r32, i32,
    sc2_trunc32_idem, PTX.compare, gt_iff_lt, ge_iff_le, Bool.false_eq_true, ↓reduceIte,
    Int.ofNat_lt, Nat.cast_inj, BitVec.natCast_eq_ofNat, $ts,*]))

set_option hygiene false in
local macro "sc2_br" : tactic => `(tactic| first
  | exact (sc2_contra1 hb hc).elim
  | exact (sc2_contra2 hb hc).elim
  | rfl
  | sc2_frame
  | (rw [Function.update_self]; rfl)
  | sc2_val []
  | (intro r hr
     simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
     try dsimp only [PTX.skip]
     rw [Function.update_of_ne hr.2, Function.update_of_ne hr.1]))

private theorem sc2_min_beq_max : (IntOp.min false == IntOp.max false) = false := rfl
private theorem sc2_contra1 {x : Bool} (hb : (x != false) = true) (hc : x = false) : False := by
  subst hc; cases hb
private theorem sc2_contra2 {x : Bool} (hb : ¬(x != false) = true) (hc : x = true) : False :=
  hb (by subst hc; rfl)
private theorem sc2_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem sc2_tr16_8 : (truncBits 16 (BitVec.ofInt 64 8)).toNat = 8 := by decide

/-- Path 829, first half: `cur = x * heads` and `%ctaid.x`. -/
private theorem sc2_seg829a {L : Launch} {g : Nat} {u : TState} {x h : BitVec 64}
    (hpc : u.pc = 7658) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7264 : u.regs 7264 = some (w32 x)) (h7141 : u.regs 7141 = some (w32 h)) :
    sc2_Run L g u 7660 [7266, 1606] fun t =>
      t.regs 7266 = some (w32 (mul32 x h)) ∧ t.regs 1606 = some (w32 (ctaOf L g true)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7264 h7141; subst hpc hf hs ha
  refine ⟨_, sc2_rtg (checkCodeTable_drop_take 0 2 Paths5.path_entry_829_ok)
    (by pcc_sm [Paths5.path_entry_829, execLocalA_core, h7264, h7141]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  refine ⟨?_, ?_⟩ <;> sc2_val [mul32]

/-- Path 829, second half: compare `cur` against the CTA index. -/
private theorem sc2_seg829b {L : Launch} {g : Nat} {u : TState} {a c : BitVec 64}
    (hpc : u.pc = 7660) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7266 : u.regs 7266 = some (w32 a)) (h1606 : u.regs 1606 = some (w32 c)) :
    sc2_Run L g u (if scmp .gt .s a c then 7720 else 7663) [662, 7265] fun t =>
      t.regs 7265 = some (w32 (i32 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7266 h1606; subst hpc hf hs ha
  cases hc : scmp .gt .s a c
  · simp only [scmp, r32, PTX.compare, gt_iff_lt] at hc
    refine ⟨_, sc2_rtg (checkCodeTable_drop_take 2 3 Paths5.path_entry_829_ok)
      (by pcc_sm [Paths5.path_entry_829, execLocalA_core, h7266, h1606, hc]),
      rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
    sc2_val []
  · simp only [scmp, r32, PTX.compare, gt_iff_lt] at hc
    refine ⟨_, sc2_rtg (checkCodeTable_drop_take 2 3 Paths5.path_entry_829_ok)
      (by pcc_sm [Paths5.path_entry_829, execLocalA_core, h7266, h1606, hc]),
      rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
    sc2_val []

/-- Path 830: enter the loop with `grp = 0`, `acc = cur`, and `cta + 1`. -/
private theorem sc2_seg830 {L : Launch} {g : Nat} {u : TState} {a c : BitVec 64}
    (hpc : u.pc = 7663) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7266 : u.regs 7266 = some (w32 a)) (h1606 : u.regs 1606 = some (w32 c)) :
    sc2_Run L g u 7666 [1607, 7265, 7260] fun t =>
      t.regs 1607 = some (w32 (addi c 1)) ∧ t.regs 7265 = some (w32 (i32 0)) ∧
      t.regs 7260 = some (w32 a) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7266 h1606; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_830_ok
    (by pcc_sm [Paths5.path_entry_830, execLocalA_core, h7266, h1606]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> sc2_val [addi]

/-- Path 831: loop head; `grp + 31 ≥ batch` exits through 7717. -/
private theorem sc2_seg831 {L : Launch} {g : Nat} {u : TState} {grp b c1 : BitVec 64}
    (hpc : u.pc = 7666) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7265 : u.regs 7265 = some (w32 grp)) (h7151 : u.regs 7151 = some (w32 b))
    (h1607 : u.regs 1607 = some (w32 c1)) :
    sc2_Run L g u (if scmp .ge .s (addi grp 31) b then 7717 else 7671) [1608, 663, 7265, 7266]
      fun t => t.regs 1608 = some (w32 (addi grp 31)) ∧
        t.regs 7265 = some (w32 (min32 (addi grp 31) b)) ∧ t.regs 7266 = some (w32 c1) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7265 h7151 h1607; subst hpc hf hs ha
  cases hc : scmp .ge .s (addi grp 31) b
  · simp only [scmp, addi, r32, i32, PTX.compare, ge_iff_le, sc2_trunc32_idem] at hc
    refine ⟨_, sc2_rtg Paths5.path_entry_831_ok (by pcc_sm [Paths5.path_entry_831,
      execLocalA_core, h7265, h7151, h1607, hc]), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte])
    · sc2_frame
    · refine ⟨?_, ?_, ?_⟩ <;> sc2_val [addi, min32, sc2_min_beq_max]
  · simp only [scmp, addi, r32, i32, PTX.compare, ge_iff_le, sc2_trunc32_idem] at hc
    refine ⟨_, sc2_rtg Paths5.path_entry_831_ok (by pcc_sm [Paths5.path_entry_831,
      execLocalA_core, h7265, h7151, h1607, hc]), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [↓reduceIte])
    · sc2_frame
    · refine ⟨?_, ?_, ?_⟩ <;> sc2_val [addi, min32, sc2_min_beq_max]

/-- Path 832: `req = grp + 31 + lane`; a request past the batch skips the load (to 7678). -/
private theorem sc2_seg832 {L : Launch} {g : Nat} {u : TState} {y l b : BitVec 64}
    (hpc : u.pc = 7671) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1608 : u.regs 1608 = some (w32 y)) (h1215 : u.regs 1215 = some (w32 l))
    (h7151 : u.regs 7151 = some (w32 b)) :
    sc2_Run L g u (if scmp .gt .s (add32 y l) b then 7678 else 7675) [1609, 664, 7261]
      fun t => t.regs 1609 = some (w32 (add32 y l)) ∧ t.regs 7261 = some (w32 (i32 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1608 h1215 h7151; subst hpc hf hs ha
  cases hc : scmp .gt .s (add32 y l) b
  all_goals
    simp only [scmp, add32, r32, PTX.compare, gt_iff_lt, sc2_trunc32_idem] at hc
    refine ⟨_, sc2_rtg Paths5.path_entry_832_ok (by pcc_sm [Paths5.path_entry_832,
      execLocalA_core, h1608, h1215, h7151, hc]), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte])
    · sc2_frame
    · refine ⟨?_, ?_⟩ <;> sc2_val [add32]

/-- Path 833: the request's `cu_seqlens_q` address. -/
private theorem sc2_seg833 {L : Launch} {g : Nat} {u : TState} {q : Nat} {y : BitVec 64}
    (hpc : u.pc = 7675) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1609 : u.regs 1609 = some (w32 y)) (h7506 : u.regs 7506 = some (b64 q)) :
    sc2_Run L g u 7677 [8983, 8984] fun t => t.regs 8984 = some (addrS q y) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1609 h7506; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_833_ok
    (by pcc_sm [Paths5.path_entry_833, execLocalA_core, h1609, h7506]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  sc2_val [b64]

/-- Path 834: the lane-31 predicate of the skipped-load `down` step. -/
private theorem sc2_seg834 {L : Launch} {g : Nat} {u : TState} {l : BitVec 64}
    (hpc : u.pc = 7678) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1215 : u.regs 1215 = some (w32 l)) :
    sc2_Run L g u 7679 [665] fun t => t.regs 665 = some (.pred (scmpi .eq .b l 31)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1215; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_834_ok
    (by pcc_sm [Paths5.path_entry_834, execLocalA_core, h1215]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  sc2_val []

/-- Path 843: `cur = tot * heads + acc` of the loop scan. -/
private theorem sc2_seg843 {L : Launch} {g : Nat} {u : TState} {x h a : BitVec 64}
    (hpc : u.pc = 7716) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7264 : u.regs 7264 = some (w32 x)) (h7141 : u.regs 7141 = some (w32 h))
    (h7260 : u.regs 7260 = some (w32 a)) :
    sc2_Run L g u 7717 [7266] fun t => t.regs 7266 = some (w32 (mad32 x h a)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7264 h7141 h7260; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_843_ok
    (by pcc_sm [Paths5.path_entry_843, execLocalA_core, h7264, h7141, h7260]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  sc2_val [mad32]

/-- Path 844: `cur ≤ cta` loops back to the head (7666), else exits to 7720. -/
private theorem sc2_seg844 {L : Launch} {g : Nat} {u : TState} {a c : BitVec 64}
    (hpc : u.pc = 7717) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7266 : u.regs 7266 = some (w32 a)) (h1606 : u.regs 1606 = some (w32 c)) :
    sc2_Run L g u (if scmp .le .s a c then 7666 else 7720) [676, 7260]
      fun t => t.regs 7260 = some (w32 a) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7266 h1606; subst hpc hf hs ha
  cases hc : scmp .le .s a c
  all_goals
    simp only [scmp, r32, PTX.compare] at hc
    refine ⟨_, sc2_rtg Paths5.path_entry_844_ok (by pcc_sm [Paths5.path_entry_844,
      execLocalA_core, h7266, h1606]), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte]) <;> split <;> rename_i hb <;>
      sc2_br

/-- Path 845: `gx ≥ batch` ends the scan (to 7733), else the vote (7722). -/
private theorem sc2_seg845 {L : Launch} {g : Nat} {u : TState} {x b : BitVec 64}
    (hpc : u.pc = 7720) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7265 : u.regs 7265 = some (w32 x)) (h7151 : u.regs 7151 = some (w32 b)) :
    sc2_Run L g u (if scmp .ge .s x b then 7733 else 7722) [677] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7265 h7151; subst hpc hf hs ha
  cases hc : scmp .ge .s x b
  all_goals
    simp only [scmp, r32, PTX.compare, ge_iff_le] at hc
    refine ⟨_, sc2_rtg Paths5.path_entry_845_ok (by pcc_sm [Paths5.path_entry_845,
      execLocalA_core, h7265, h7151, hc]), ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      (try simp only [Bool.false_eq_true, ↓reduceIte])
    sc2_frame

/-- Path 846: the vote predicate `prefix * heads + (cur - tot * heads) ≤ cta`. -/
private theorem sc2_seg846 {L : Launch} {g : Nat} {u : TState} {x h cur pf c : BitVec 64}
    (hpc : u.pc = 7722) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7264 : u.regs 7264 = some (w32 x)) (h7141 : u.regs 7141 = some (w32 h))
    (h7266 : u.regs 7266 = some (w32 cur)) (h7263 : u.regs 7263 = some (w32 pf))
    (h1606 : u.regs 1606 = some (w32 c)) :
    sc2_Run L g u 7726 [5857, 5858, 5859, 678] fun t =>
      t.regs 678 = some (.pred (scmp .le .s (mad32 pf h (sub32 cur (mul32 x h))) c)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7264 h7141 h7266 h7263 h1606; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_846_ok
    (by pcc_sm [Paths5.path_entry_846, execLocalA_core, h7264, h7141, h7266, h7263, h1606]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  sc2_val [mad32, mul32]

/-- Path 849: the end-poll address `sb + stage * 8 + 192`. -/
private theorem sc2_seg849 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 7733) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) :
    sc2_Run L g u 7738 [680, 1058, 5865, 5866, 5864] fun t =>
      t.regs 5864 = some (sbSi L g 192) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1062 h2535; subst hpc hf hs ha
  refine ⟨_, sc2_rtg Paths5.path_entry_849_ok
    (by pcc_sm [Paths5.path_entry_849, execLocalA_core, h1062, h2535, b32]),
    rfl, rfl, rfl, rfl, by sc2_frame, ?_⟩
  sc2_val [sbSi, sbS, sel16, stg, warpW, sbW, addi, b32, sc2_u_beq_s, sc2_tr16_8]

/-! ### Frame and CTA helpers -/

private theorem sc2_get {t u : TState} {W : List Nat} {r : Nat} {x : Option Value}
    (hfr : ∀ r, r ∉ W → t.regs r = u.regs r) (hr : r ∉ W) (h : u.regs r = x) :
    t.regs r = x :=
  (hfr r hr).trans h

private theorem sc2_frT {t1 t0 u : TState} {W1 W0 : List Nat}
    (h1 : ∀ r, r ∉ W1 → t1.regs r = t0.regs r)
    (h0 : ∀ r, r ∉ W0 → t0.regs r = u.regs r) :
    ∀ r, r ∉ W1 ++ W0 → t1.regs r = u.regs r := by
  intro r hr
  rw [List.mem_append, not_or] at hr
  exact (h1 r hr.1).trans (h0 r hr.2)

private theorem sc2_keep {t u : TState} {W : List Nat}
    (hfr : ∀ r, r ∉ W → t.regs r = u.regs r)
    (hd : kStart.all (fun r => !W.contains r) = true) :
    ∀ r ∈ kStart, t.regs r = u.regs r := by
  intro r hr
  apply hfr
  have := List.all_eq_true.mp hd r hr
  simpa using this

private theorem sc2_set {t : TState} {d : Nat} {v : Value} :
    ∀ r, r ∉ [d] → (PTX.next (setReg t d v)).regs r = t.regs r := by
  intro r hr
  simp only [List.mem_singleton] at hr
  simp [PTX.next, setReg, Function.update_of_ne hr]

private theorem sc2_cta {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) : ctaOf L g true = ctaW L g := by
  have := hp.cluster.2.2
  simp only [ctaOf, ctaW, Launch.oneDim_ctaidOf this, Dim3.get]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have hdiv : g / L.block < 2 ^ 32 := by
    have hgr := hp.grid
    have hbl := hp.block
    have hth : g < L.grid * L.block := hg
    have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    omega
  simp only [Nat.mod_eq_of_lt (by omega : g / L.block < 2 ^ 64), Nat.mod_eq_of_lt hdiv]

private theorem sc2_cta_succ {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) :
    scmp .le .s (addi (ctaOf L g true) 1) (ctaOf L g true) = false := by
  rw [sc2_cta hp hg]
  have hb := hp.block
  have hgr := hp.grid
  have hc : g / L.block < 2 ^ 31 - 1 := by
    simp only [Launch.threads] at hg
    rw [hb] at hg ⊢
    have : g / 512 < L.grid := by omega
    omega
  simp only [scmp, addi, r32, i32, ctaW, truncBits, PTX.compare, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt]
  generalize g / L.block = c at hc ⊢
  have h1 : (1 % ((2 ^ 64 : ℕ) : ℤ)).toNat = 1 := by norm_num
  rw [h1]
  have hc' : c < 2 ^ 31 := by omega
  simp only [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c + 1 < 2 ^ 32 by omega),
    show (1 : Nat) % 2 ^ 32 = 1 from rfl, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
    show 2 ^ (32 - 1) = 2 ^ 31 from rfl, show c < 2 ^ 31 from hc', show c + 1 < 2 ^ 31 by omega,
    ite_true]
  simp

/-! ### The end of the second-pass scan (pc 7720) -/

private theorem sc2_exit {p : Params} {L : Launch} {g : Nat} {t : TState} {d : D}
    {gx cur : BitVec 64}
    (hpc : t.pc = 7720) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (hst : StartRegs p L g t)
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h7141 : t.regs 7141 = some (w32 (headsW p)))
    (h7151 : t.regs 7151 = some (w32 (paramW p.batch)))
    (h7258 : t.regs 7258 = some (w32 d.v.ppar))
    (h7262 : t.regs 7262 = some (w32 d.v.sc.tl))
    (h7263 : t.regs 7263 = some (w32 (prefixD L g d.v.sc)))
    (h7264 : t.regs 7264 = some (w32 d.v.sc.tot))
    (h1606 : t.regs 1606 = some (w32 (ctaOf L g true)))
    (h7265 : t.regs 7265 = some (w32 gx)) (h7266 : t.regs 7266 = some (w32 cur)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      GoodF (code p L g) (scanExit p true d gx cur) t' := by
  obtain ⟨t1, hr1, hpc1, hf1, hs1, ha1, hfr1, -⟩ :=
    sc2_seg845 (L := L) (g := g) hpc hf hs ha h7265 h7151
  have hst1 := startRegs_frame hst (sc2_keep hfr1 (by decide))
  cases hge : scmp .ge .s gx (paramW p.batch)
  · simp only [hge, Bool.false_eq_true, ↓reduceIte] at hpc1
    obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, h678⟩ := sc2_seg846 hpc1 hf1 hs1 ha1
      (sc2_get hfr1 (by decide) h7264) (sc2_get hfr1 (by decide) h7141)
      (sc2_get hfr1 (by decide) h7266) (sc2_get hfr1 (by decide) h7263)
      (sc2_get hfr1 (by decide) h1606)
    have hfr := sc2_frT hfr2 hfr1
    have e : scanExit p true d gx cur =
        D.mk' (.vote true) { d.v with sc := { d.v.sc with gx := gx, cur := cur } } := by
      simp only [scanExit, D.ite, batchOf, hge, Bool.false_eq_true, ↓reduceIte, scAt]
    rw [e]
    refine ⟨t2, hr1.trans hr2, .inl ⟨⟨hpc2, hf2, hs2, ha2,
      startRegs_frame hst1 (sc2_keep hfr2 (by decide)), ?_⟩, inv_mk (s := .vote true) _ rfl⟩⟩
    simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq]
    exact ⟨sc2_get hfr (by decide) h1215, sc2_get hfr (by decide) h7141,
      sc2_get hfr (by decide) h7258, sc2_get hfr (by decide) h7262,
      sc2_get hfr (by decide) h7263, h678⟩
  · simp only [hge, ↓reduceIte] at hpc1
    have h1062 : t1.regs 1062 = some (b32 (g % L.block / 32)) := by
      simpa only [rStart_eq] using hst1.1
    have h2535 : t1.regs 2535 = some (b32 L.sharedBase) := by
      simpa only [rStart_eq] using hst1.2.2.2.2.1
    obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, h5864⟩ :=
      sc2_seg849 hpc1 hf1 hs1 ha1 h1062 h2535
    have hfr := sc2_frT hfr2 hfr1
    have e : scanExit p true d gx cur = D.mk' (.wend true) d.v := by
      simp only [scanExit, D.ite, batchOf, hge, ↓reduceIte]
    rw [e]
    refine ⟨t2, hr1.trans hr2, .inl ⟨⟨hpc2, hf2, hs2, ha2,
      startRegs_frame hst1 (sc2_keep hfr2 (by decide)), ?_⟩, inv_mk (s := .wend true) _ rfl⟩⟩
    simp only [SiteRegs, rS4c_eq, rS5_eq]
    exact ⟨sc2_get hfr (by decide) h7258, h5864⟩

/-! ### The head of the second-pass loop scan (pc 7666) -/

private theorem sc2_head {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {t : TState} {d : D} {grp acc : BitVec 64}
    (hpc : t.pc = 7666) (hf : t.fault = none) (hs : t.sub = 0) (ha : t.acc = [])
    (hst : StartRegs p L g t)
    (h1215 : t.regs 1215 = some (w32 (laneW L g)))
    (h7141 : t.regs 7141 = some (w32 (headsW p)))
    (h7151 : t.regs 7151 = some (w32 (paramW p.batch)))
    (h7258 : t.regs 7258 = some (w32 d.v.ppar))
    (h7262 : t.regs 7262 = some (w32 d.v.sc.tl))
    (h7263 : t.regs 7263 = some (w32 (prefixD L g d.v.sc)))
    (h7264 : t.regs 7264 = some (w32 d.v.sc.tot))
    (h1606 : t.regs 1606 = some (w32 (ctaOf L g true)))
    (h1607 : t.regs 1607 = some (w32 (addi (ctaOf L g true) 1)))
    (h7265 : t.regs 7265 = some (w32 grp)) (h7260 : t.regs 7260 = some (w32 acc)) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t t' ∧
      GoodF (code p L g) (loopHead p L g true d grp acc) t' := by
  obtain ⟨t1, hr1, hpc1, hf1, hs1, ha1, hfr1, h1608, h7265', h7266⟩ :=
    sc2_seg831 (L := L) (g := g) hpc hf hs ha h7265 h7151 h1607
  have hst1 := startRegs_frame hst (sc2_keep hfr1 (by decide))
  cases hge : scmp .ge .s (addi grp 31) (paramW p.batch)
  · simp only [hge, Bool.false_eq_true, ↓reduceIte] at hpc1
    obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, h1609, h7261⟩ := sc2_seg832 hpc1 hf1 hs1 ha1
      h1608 (sc2_get hfr1 (by decide) h1215) (sc2_get hfr1 (by decide) h7151)
    have hfr := sc2_frT hfr2 hfr1
    have hst2 := startRegs_frame hst1 (sc2_keep hfr2 (by decide))
    have hmin : t2.regs 7265 = some (w32 (min32 (addi grp 31) (batchOf p true))) :=
      sc2_get hfr2 (by decide) h7265'
    have hlp : loopOf true = .loop2 := rfl
    cases hgt : scmp .gt .s (add32 (addi grp 31) (laneW L g)) (paramW p.batch)
    · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hpc2
      have h7506 : t2.regs 7506 = some (b64 p.cuQBase) := by
        simpa only [rStart_eq] using hst2.2.2.2.2.2.2.2.2.2.2.2
      obtain ⟨t3, hr3, hpc3, hf3, hs3, ha3, hfr3, h8984⟩ :=
        sc2_seg833 hpc2 hf2 hs2 ha2 h1609 h7506
      have hfr' := sc2_frT hfr3 hfr
      have e : loopHead p L g true d grp acc =
          D.mk' (.word .loop2) { d.v with sc := { d.v.sc with grp := grp, acc := acc } } := by
        simp only [loopHead, D.ite, batchOf, hge, hgt, reqOf, hlp, Bool.false_eq_true,
          ↓reduceIte, scAt]
      rw [e]
      refine ⟨t3, (hr1.trans hr2).trans hr3, .inl ⟨⟨hpc3, hf3, hs3, ha3,
        startRegs_frame hst2 (sc2_keep hfr3 (by decide)), ?_⟩,
        inv_mk (s := .word .loop2) _ rfl⟩⟩
      simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq]
      exact ⟨sc2_get hfr' (by decide) h1215, sc2_get hfr' (by decide) h7141,
        sc2_get hfr' (by decide) h7151, sc2_get hfr' (by decide) h7258,
        sc2_get hfr' (by decide) h1606, sc2_get hfr' (by decide) h1607,
        sc2_get hfr3 (by decide) h1609, sc2_get hfr' (by decide) h7260,
        sc2_get hfr3 (by decide) hmin, h8984⟩
    · simp only [hgt, ↓reduceIte] at hpc2
      obtain ⟨t3, hr3, hpc3, hf3, hs3, ha3, hfr3, h665⟩ := sc2_seg834 hpc2 hf2 hs2 ha2
        (sc2_get hfr (by decide) h1215)
      have hfr' := sc2_frT hfr3 hfr
      have e : loopHead p L g true d grp acc =
          D.mk' (.down .loop2)
            { d.v with sc := { d.v.sc with grp := grp, acc := acc, w := i32 0 } } := by
        simp only [loopHead, D.ite, batchOf, hge, hgt, reqOf, hlp, Bool.false_eq_true,
          ↓reduceIte, scAt]
      rw [e]
      refine ⟨t3, (hr1.trans hr2).trans hr3, .inl ⟨⟨hpc3, hf3, hs3, ha3,
        startRegs_frame hst2 (sc2_keep hfr3 (by decide)), ?_⟩,
        inv_mk (s := .down .loop2) _ rfl⟩⟩
      simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq]
      exact ⟨sc2_get hfr' (by decide) h1215, sc2_get hfr' (by decide) h7141,
        sc2_get hfr' (by decide) h7151, sc2_get hfr' (by decide) h7258,
        sc2_get hfr' (by decide) h1606, sc2_get hfr' (by decide) h1607,
        sc2_get hfr3 (by decide) h1609, sc2_get hfr' (by decide) h7260,
        sc2_get hfr3 (by decide) hmin, sc2_get hfr3 (by decide) h7261, h665⟩
  · simp only [hge, ↓reduceIte] at hpc1
    obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, -⟩ := sc2_seg844 hpc1 hf1 hs1 ha1 h7266
      (sc2_get hfr1 (by decide) h1606)
    rw [sc2_cta_succ hp hg] at hpc2
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc2
    have hfr := sc2_frT hfr2 hfr1
    have e : loopHead p L g true d grp acc =
        scanExit p true d (min32 (addi grp 31) (paramW p.batch)) (addi (ctaOf L g true) 1) := by
      simp only [loopHead, D.ite, batchOf, hge, ↓reduceIte]
    rw [e]
    obtain ⟨t3, hr3, hg3⟩ := sc2_exit (d := d) hpc2 hf2 hs2 ha2
      (startRegs_frame hst1 (sc2_keep hfr2 (by decide)))
      (sc2_get hfr (by decide) h1215) (sc2_get hfr (by decide) h7141)
      (sc2_get hfr (by decide) h7151) (sc2_get hfr (by decide) h7258)
      (sc2_get hfr (by decide) h7262) (sc2_get hfr (by decide) h7263)
      (sc2_get hfr (by decide) h7264) (sc2_get hfr (by decide) h1606)
      (sc2_get hfr2 (by decide) h7265') (sc2_get hfr2 (by decide) h7266)
    exact ⟨t3, (hr1.trans hr2).trans hr3, hg3⟩

private theorem sc2_pfx {L : Launch} {g : Nat} (c : ScanD) (x : BitVec 64) :
    prefixD L g { c with tot := x } = prefixD L g c := rfl

/-! ### `total .second` (pc 7657) and `total .loop2` (pc 7715) -/

theorem stepAt_total_second {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    StepAtL (code p L g) (D.mk' (.total .second) v) := by
  refine stepAt_of_tau Shard5.code_shfl_328 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq] at hsr
  obtain ⟨h1215, -, h7151, h7258, h7141, h7262, h7263⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine stepTo (d' := afterTotal p L g .second (D.mk' (.total .second) v) x)
        (by simp [succ, he, word32]) ?_
      have hfr0 := sc2_set (t := t) (d := 7264) (v := .bits 32 x)
      generalize hu : PTX.next (setReg t 7264 (.bits 32 x)) = u at hfr0
      have hpcu : u.pc = 7658 := by rw [← hu]; simp [PTX.next, setReg, hpc, Site.pc]
      have hfu : u.fault = none := by rw [← hu]; exact hflt
      have hsu : u.sub = 0 := by rw [← hu]; exact hsub
      have hau : u.acc = [] := by rw [← hu]; exact hacc
      have h7264 : u.regs 7264 = some (w32 x) := by rw [← hu]; simp [PTX.next, setReg, w32]
      have hstu := startRegs_frame hst (sc2_keep hfr0 (by decide))
      obtain ⟨t1, hr1, hpc1, hf1, hs1, ha1, hfr1, h7266, h1606⟩ :=
        sc2_seg829a (L := L) (g := g) hpcu hfu hsu hau h7264 (sc2_get hfr0 (by decide) h7141)
      obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, h7265⟩ :=
        sc2_seg829b hpc1 hf1 hs1 ha1 h7266 h1606
      have hfr := sc2_frT hfr2 (sc2_frT hfr1 hfr0)
      have hst2 := startRegs_frame hstu (sc2_keep (sc2_frT hfr2 hfr1) (by decide))
      cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaOf L g true)
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte] at hpc2
        obtain ⟨t3, hr3, hpc3, hf3, hs3, ha3, hfr3, h1607, h7265', h7260⟩ :=
          sc2_seg830 hpc2 hf2 hs2 ha2 (sc2_get hfr2 (by decide) h7266)
            (sc2_get hfr2 (by decide) h1606)
        have hfr' := sc2_frT hfr3 hfr
        have e : afterTotal p L g .second (D.mk' (.total .second) v) x =
            loopHead p L g true (scAt (D.mk' (.total .second) v) (.total .second)
              fun c => { c with tot := x }) (i32 0) (mul32 x (headsW p)) := by
          simp only [afterTotal, D.ite, hgt, Bool.false_eq_true, ↓reduceIte, D.mk']
        rw [e]
        obtain ⟨t4, hr4, hg4⟩ := sc2_head (d := scAt (D.mk' (.total .second) v)
            (.total .second) fun c => { c with tot := x }) hp hg hpc3 hf3 hs3 ha3
          (startRegs_frame hst2 (sc2_keep hfr3 (by decide)))
          (sc2_get hfr' (by decide) h1215) (sc2_get hfr' (by decide) h7141)
          (sc2_get hfr' (by decide) h7151) (sc2_get hfr' (by decide) h7258)
          (sc2_get hfr' (by decide) h7262)
          (by rw [sc2_pfx]; exact sc2_get hfr' (by decide) h7263)
          (sc2_get (sc2_frT hfr3 (sc2_frT hfr2 hfr1)) (by decide) h7264)
          (sc2_get (sc2_frT hfr3 hfr2) (by decide) h1606) h1607 h7265' h7260
        exact ⟨t4, ((hr1.trans hr2).trans hr3).trans hr4, hg4⟩
      · simp only [hgt, ↓reduceIte] at hpc2
        have e : afterTotal p L g .second (D.mk' (.total .second) v) x =
            scanExit p true (scAt (D.mk' (.total .second) v) (.total .second)
              fun c => { c with tot := x }) (i32 0) (mul32 x (headsW p)) := by
          simp only [afterTotal, D.ite, hgt, ↓reduceIte, D.mk']
        rw [e]
        obtain ⟨t3, hr3, hg3⟩ := sc2_exit (d := scAt (D.mk' (.total .second) v)
            (.total .second) fun c => { c with tot := x }) hpc2 hf2 hs2 ha2 hst2
          (sc2_get hfr (by decide) h1215) (sc2_get hfr (by decide) h7141)
          (sc2_get hfr (by decide) h7151) (sc2_get hfr (by decide) h7258)
          (sc2_get hfr (by decide) h7262)
          (by rw [sc2_pfx]; exact sc2_get hfr (by decide) h7263)
          (sc2_get (sc2_frT hfr2 hfr1) (by decide) h7264)
          (sc2_get hfr2 (by decide) h1606) h7265 (sc2_get hfr2 (by decide) h7266)
        exact ⟨t3, (hr1.trans hr2).trans hr3, hg3⟩
    · exact .inl (.inl (by simp [succ, he, word32, hbw]))
  | _ => exact .inl (.inl (by simp [succ, he, word32]))

theorem stepAt_total_loop2 {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    StepAtL (code p L g) (D.mk' (.total .loop2) v) := by
  refine stepAt_of_tau Shard5.code_shfl_335 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq, rS5b_eq] at hsr
  obtain ⟨h1215, h7141, h7151, h7258, h1606, h1607, -, h7260, h7265, h7262, h7263⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      refine stepTo (d' := afterTotal p L g .loop2 (D.mk' (.total .loop2) v) x)
        (by simp [succ, he, word32]) ?_
      have hfr0 := sc2_set (t := t) (d := 7264) (v := .bits 32 x)
      generalize hu : PTX.next (setReg t 7264 (.bits 32 x)) = u at hfr0
      have hpcu : u.pc = 7716 := by rw [← hu]; simp [PTX.next, setReg, hpc, Site.pc]
      have hfu : u.fault = none := by rw [← hu]; exact hflt
      have hsu : u.sub = 0 := by rw [← hu]; exact hsub
      have hau : u.acc = [] := by rw [← hu]; exact hacc
      have h7264 : u.regs 7264 = some (w32 x) := by rw [← hu]; simp [PTX.next, setReg, w32]
      have hstu := startRegs_frame hst (sc2_keep hfr0 (by decide))
      obtain ⟨t1, hr1, hpc1, hf1, hs1, ha1, hfr1, h7266⟩ :=
        sc2_seg843 (L := L) (g := g) hpcu hfu hsu hau h7264 (sc2_get hfr0 (by decide) h7141)
          (sc2_get hfr0 (by decide) h7260)
      obtain ⟨t2, hr2, hpc2, hf2, hs2, ha2, hfr2, h7260'⟩ :=
        sc2_seg844 hpc1 hf1 hs1 ha1 h7266 (sc2_get (sc2_frT hfr1 hfr0) (by decide) h1606)
      have hfr := sc2_frT hfr2 (sc2_frT hfr1 hfr0)
      have hst2 := startRegs_frame hstu (sc2_keep (sc2_frT hfr2 hfr1) (by decide))
      cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaOf L g true)
      · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hpc2
        have e : afterTotal p L g .loop2 (D.mk' (.total .loop2) v) x =
            scanExit p true (scAt (D.mk' (.total .loop2) v) (.total .loop2)
              fun c => { c with tot := x }) (min32 (addi v.sc.grp 31) (batchOf p true))
              (mad32 x (headsW p) v.sc.acc) := by
          simp only [afterTotal, D.ite, hle, Bool.false_eq_true, ↓reduceIte, D.mk']
        rw [e]
        obtain ⟨t3, hr3, hg3⟩ := sc2_exit (d := scAt (D.mk' (.total .loop2) v)
            (.total .loop2) fun c => { c with tot := x }) hpc2 hf2 hs2 ha2 hst2
          (sc2_get hfr (by decide) h1215) (sc2_get hfr (by decide) h7141)
          (sc2_get hfr (by decide) h7151) (sc2_get hfr (by decide) h7258)
          (sc2_get hfr (by decide) h7262)
          (by rw [sc2_pfx]; exact sc2_get hfr (by decide) h7263)
          (sc2_get (sc2_frT hfr2 hfr1) (by decide) h7264)
          (sc2_get hfr (by decide) h1606) (sc2_get hfr (by decide) h7265)
          (sc2_get hfr2 (by decide) h7266)
        exact ⟨t3, (hr1.trans hr2).trans hr3, hg3⟩
      · simp only [hle, ↓reduceIte] at hpc2
        have e : afterTotal p L g .loop2 (D.mk' (.total .loop2) v) x =
            loopHead p L g true (scAt (D.mk' (.total .loop2) v) (.total .loop2)
              fun c => { c with tot := x }) (min32 (addi v.sc.grp 31) (batchOf p true))
              (mad32 x (headsW p) v.sc.acc) := by
          simp only [afterTotal, D.ite, hle, ↓reduceIte, D.mk']
        rw [e]
        obtain ⟨t3, hr3, hg3⟩ := sc2_head (d := scAt (D.mk' (.total .loop2) v)
            (.total .loop2) fun c => { c with tot := x }) hp hg hpc2 hf2 hs2 ha2 hst2
          (sc2_get hfr (by decide) h1215) (sc2_get hfr (by decide) h7141)
          (sc2_get hfr (by decide) h7151) (sc2_get hfr (by decide) h7258)
          (sc2_get hfr (by decide) h7262)
          (by rw [sc2_pfx]; exact sc2_get hfr (by decide) h7263)
          (sc2_get (sc2_frT hfr2 hfr1) (by decide) h7264)
          (sc2_get hfr (by decide) h1606) (sc2_get hfr (by decide) h1607)
          (sc2_get hfr (by decide) h7265) h7260'
        exact ⟨t3, (hr1.trans hr2).trans hr3, hg3⟩
    · exact .inl (.inl (by simp [succ, he, word32, hbw]))
  | _ => exact .inl (.inl (by simp [succ, he, word32]))

/-! ## SCT: `total .first` / `total .loop` -/

private theorem sct_trunc32_idem (x : BitVec 64) :
    truncBits 32 (truncBits 32 x) = truncBits 32 x := by
  simp [truncBits]

private theorem sct_rtg {L : Launch} {g : Nat} {path : List (Nat × Instr)} {u t1 : TState}
    (hc : checkCodeTable kernel path) (hx : execPath Assumptions.all L g path u = some t1) :
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t1 :=
  run_rtg (runPath_generic hc hx)

/-- A local run from `u` along a certified path to `pc`, writing only registers in `W`. -/
private def sct_Run (L : Launch) (g : Nat) (u : TState) (pc : Nat) (W : List Nat)
    (P : TState → Prop) : Prop :=
  ∃ path t', checkCodeTable kernel path ∧ execPath Assumptions.all L g path u = some t' ∧
    t'.pc = pc ∧ t'.fault = none ∧ t'.sub = 0 ∧ t'.acc = [] ∧
    (∀ r, r ∉ W → t'.regs r = u.regs r) ∧ P t'

set_option hygiene false in
local macro "sct_frame" : tactic => `(tactic| (
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [Function.update, hr]))

private theorem sct_min_ne : (IntOp.min false == IntOp.max false) = false := rfl

local macro "sct_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
  try simp only [sel, w32, sub32, add32, mul32, mad32, min32, addi, scmpi, scmp, r32, i32,
    sct_trunc32_idem, PTX.compare, gt_iff_lt, ge_iff_le, Bool.false_eq_true, ↓reduceIte,
    sct_min_ne, ne_eq, not_true_eq_false, decide_false, $ts,*]))

/-- Path 684, `x * heads > cta`: branch to 3212. -/
private theorem sct_seg684T {L : Launch} {g : Nat} {u : TState} {x hd ct : BitVec 64}
    (hpc : u.pc = 3151) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7242 : u.regs 7242 = some (w32 x)) (h7140 : u.regs 7140 = some (w32 hd))
    (h1072 : u.regs 1072 = some (w32 ct)) (hc : scmp .gt .s (mul32 x hd) ct = true) :
    sct_Run L g u 3212 [7244, 450, 7243] fun t =>
      t.regs 7244 = some (w32 (mul32 x hd)) ∧ t.regs 7243 = some (w32 (i32 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7242 h7140 h1072; subst hpc hf hs ha
  simp only [scmp, mul32, r32, PTX.compare, sct_trunc32_idem, gt_iff_lt, decide_eq_true_eq] at hc
  refine ⟨_, _, Paths4.path_entry_684_ok, by pcc_sm [Paths4.path_entry_684,
    execLocalA_core, h7242, h7140, h1072, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  constructor <;> sct_val []

/-- Path 684, `x * heads ≤ cta`: fall through to 3155. -/
private theorem sct_seg684F {L : Launch} {g : Nat} {u : TState} {x hd ct : BitVec 64}
    (hpc : u.pc = 3151) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7242 : u.regs 7242 = some (w32 x)) (h7140 : u.regs 7140 = some (w32 hd))
    (h1072 : u.regs 1072 = some (w32 ct)) (hc : scmp .gt .s (mul32 x hd) ct = false) :
    sct_Run L g u 3155 [7244, 450, 7243] fun t =>
      t.regs 7244 = some (w32 (mul32 x hd)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7242 h7140 h1072; subst hpc hf hs ha
  simp only [scmp, mul32, r32, PTX.compare, sct_trunc32_idem, gt_iff_lt,
    decide_eq_false_iff_not] at hc
  refine ⟨_, _, Paths4.path_entry_684_ok, by pcc_sm [Paths4.path_entry_684,
    execLocalA_core, h7242, h7140, h1072, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 685: `cta + 1`, `grp = 0`, `acc = x * heads`. -/
private theorem sct_seg685 {L : Launch} {g : Nat} {u : TState} {s ct : BitVec 64}
    (hpc : u.pc = 3155) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7244 : u.regs 7244 = some (w32 s)) (h1072 : u.regs 1072 = some (w32 ct)) :
    sct_Run L g u 3158 [1217, 7243, 7238] fun t =>
      t.regs 1217 = some (w32 (addi ct 1)) ∧ t.regs 7243 = some (w32 (i32 0)) ∧
      t.regs 7238 = some (w32 s) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7244 h1072; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_685_ok, by pcc_sm [Paths4.path_entry_685,
    execLocalA_core, h7244, h1072], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> sct_val []

/-- Path 686, `grp + 31 ≥ batch`: branch to 3209. -/
private theorem sct_seg686T {L : Launch} {g : Nat} {u : TState} {grp bt c1 : BitVec 64}
    (hpc : u.pc = 3158) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7243 : u.regs 7243 = some (w32 grp)) (h7247 : u.regs 7247 = some (w32 bt))
    (h1217 : u.regs 1217 = some (w32 c1)) (hc : scmp .ge .s (addi grp 31) bt = true) :
    sct_Run L g u 3209 [1218, 451, 7243, 7244] fun t =>
      t.regs 7243 = some (w32 (min32 (addi grp 31) bt)) ∧ t.regs 7244 = some (w32 c1) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7243 h7247 h1217; subst hpc hf hs ha
  simp only [scmp, addi, r32, i32, PTX.compare, sct_trunc32_idem, ge_iff_le,
    decide_eq_true_eq] at hc
  refine ⟨_, _, Paths4.path_entry_686_ok, by pcc_sm [Paths4.path_entry_686,
    execLocalA_core, h7243, h7247, h1217, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  refine ⟨?_, ?_⟩ <;> sct_val []

/-- Path 686, `grp + 31 < batch`: fall through to 3163. -/
private theorem sct_seg686F {L : Launch} {g : Nat} {u : TState} {grp bt c1 : BitVec 64}
    (hpc : u.pc = 3158) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7243 : u.regs 7243 = some (w32 grp)) (h7247 : u.regs 7247 = some (w32 bt))
    (h1217 : u.regs 1217 = some (w32 c1)) (hc : scmp .ge .s (addi grp 31) bt = false) :
    sct_Run L g u 3163 [1218, 451, 7243, 7244] fun t =>
      t.regs 1218 = some (w32 (addi grp 31)) ∧
      t.regs 7243 = some (w32 (min32 (addi grp 31) bt)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7243 h7247 h1217; subst hpc hf hs ha
  simp only [scmp, addi, r32, i32, PTX.compare, sct_trunc32_idem, ge_iff_le,
    decide_eq_false_iff_not] at hc
  refine ⟨_, _, Paths4.path_entry_686_ok, by pcc_sm [Paths4.path_entry_686,
    execLocalA_core, h7243, h7247, h1217, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  refine ⟨?_, ?_⟩ <;> sct_val []

/-- Path 687, request beyond the batch: branch to 3170. -/
private theorem sct_seg687T {L : Launch} {g : Nat} {u : TState} {a ln bt : BitVec 64}
    (hpc : u.pc = 3163) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1218 : u.regs 1218 = some (w32 a)) (h1215 : u.regs 1215 = some (w32 ln))
    (h7247 : u.regs 7247 = some (w32 bt)) (hc : scmp .gt .s (add32 a ln) bt = true) :
    sct_Run L g u 3170 [1219, 452, 7239] fun t =>
      t.regs 1219 = some (w32 (add32 a ln)) ∧ t.regs 7239 = some (w32 (i32 0)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1218 h1215 h7247; subst hpc hf hs ha
  simp only [scmp, add32, r32, PTX.compare, sct_trunc32_idem, gt_iff_lt,
    decide_eq_true_eq] at hc
  refine ⟨_, _, Paths4.path_entry_687_ok, by pcc_sm [Paths4.path_entry_687,
    execLocalA_core, h1218, h1215, h7247, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  refine ⟨?_, ?_⟩ <;> sct_val []

/-- Path 687, request inside the batch: fall through to 3167. -/
private theorem sct_seg687F {L : Launch} {g : Nat} {u : TState} {a ln bt : BitVec 64}
    (hpc : u.pc = 3163) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1218 : u.regs 1218 = some (w32 a)) (h1215 : u.regs 1215 = some (w32 ln))
    (h7247 : u.regs 7247 = some (w32 bt)) (hc : scmp .gt .s (add32 a ln) bt = false) :
    sct_Run L g u 3167 [1219, 452, 7239] fun t =>
      t.regs 1219 = some (w32 (add32 a ln)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1218 h1215 h7247; subst hpc hf hs ha
  simp only [scmp, add32, r32, PTX.compare, sct_trunc32_idem, gt_iff_lt,
    decide_eq_false_iff_not] at hc
  refine ⟨_, _, Paths4.path_entry_687_ok, by pcc_sm [Paths4.path_entry_687,
    execLocalA_core, h1218, h1215, h7247, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 688: the request's `cu_seqlens_q` address. -/
private theorem sct_seg688 {L : Launch} {g : Nat} {u : TState} {rq : BitVec 64} {cq : Nat}
    (hpc : u.pc = 3167) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1219 : u.regs 1219 = some (w32 rq)) (h7506 : u.regs 7506 = some (b64 cq)) :
    sct_Run L g u 3169 [7889, 7890] fun t => t.regs 7890 = some (addrS cq rq) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1219 h7506; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_688_ok, by pcc_sm [Paths4.path_entry_688,
    execLocalA_core, h1219, h7506], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val [b64]

/-- Path 689: the last-lane predicate. -/
private theorem sct_seg689 {L : Launch} {g : Nat} {u : TState} {ln : BitVec 64}
    (hpc : u.pc = 3170) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1215 : u.regs 1215 = some (w32 ln)) :
    sct_Run L g u 3171 [453] fun t => t.regs 453 = some (.pred (scmpi .eq .b ln 31)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1215; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_689_ok, by pcc_sm [Paths4.path_entry_689,
    execLocalA_core, h1215], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  simp only [Function.update_apply, ↓reduceIte]; rfl

/-- Path 698: `acc + x * heads`. -/
private theorem sct_seg698 {L : Launch} {g : Nat} {u : TState} {x hd a : BitVec 64}
    (hpc : u.pc = 3208) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7242 : u.regs 7242 = some (w32 x)) (h7140 : u.regs 7140 = some (w32 hd))
    (h7238 : u.regs 7238 = some (w32 a)) :
    sct_Run L g u 3209 [7244] fun t => t.regs 7244 = some (w32 (mad32 x hd a)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7242 h7140 h7238; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_698_ok, by pcc_sm [Paths4.path_entry_698,
    execLocalA_core, h7242, h7140, h7238], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 699, `s ≤ cta`: back to the loop head 3158. -/
private theorem sct_seg699T {L : Launch} {g : Nat} {u : TState} {s ct : BitVec 64}
    (hpc : u.pc = 3209) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7244 : u.regs 7244 = some (w32 s)) (h1072 : u.regs 1072 = some (w32 ct))
    (hc : scmp .le .s s ct = true) :
    sct_Run L g u 3158 [464, 7238] fun t => t.regs 7238 = some (w32 s) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7244 h1072; subst hpc hf hs ha
  simp only [scmp, r32, PTX.compare, decide_eq_true_eq] at hc
  refine ⟨_, _, Paths4.path_entry_699_ok, by pcc_sm [Paths4.path_entry_699,
    execLocalA_core, h7244, h1072, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 699, `s > cta`: fall through to 3212. -/
private theorem sct_seg699F {L : Launch} {g : Nat} {u : TState} {s ct : BitVec 64}
    (hpc : u.pc = 3209) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7244 : u.regs 7244 = some (w32 s)) (h1072 : u.regs 1072 = some (w32 ct))
    (hc : scmp .le .s s ct = false) :
    sct_Run L g u 3212 [464, 7238] fun t => t.regs 7238 = some (w32 s) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7244 h1072; subst hpc hf hs ha
  simp only [scmp, r32, PTX.compare, decide_eq_false_iff_not] at hc
  refine ⟨_, _, Paths4.path_entry_699_ok, by pcc_sm [Paths4.path_entry_699,
    execLocalA_core, h7244, h1072, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 700, `gx ≥ batch`: branch to 3274. -/
private theorem sct_seg700T {L : Launch} {g : Nat} {u : TState} {gx bt : BitVec 64}
    (hpc : u.pc = 3212) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7243 : u.regs 7243 = some (w32 gx)) (h7247 : u.regs 7247 = some (w32 bt))
    (hc : scmp .ge .s gx bt = true) :
    sct_Run L g u 3274 [465, 783, 7246] fun t => t.regs 783 = some (.pred false) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7243 h7247; subst hpc hf hs ha
  simp only [scmp, r32, PTX.compare, ge_iff_le, decide_eq_true_eq] at hc
  refine ⟨_, _, Paths4.path_entry_700_ok, by pcc_sm [Paths4.path_entry_700,
    execLocalA_core, h7243, h7247, hc], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

/-- Path 700, `gx < batch`: fall through to 3216. -/
private theorem sct_seg700F {L : Launch} {g : Nat} {u : TState} {gx bt : BitVec 64}
    (hpc : u.pc = 3212) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7243 : u.regs 7243 = some (w32 gx)) (h7247 : u.regs 7247 = some (w32 bt))
    (hc : scmp .ge .s gx bt = false) :
    sct_Run L g u 3216 [465, 783, 7246] fun _ => True := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7243 h7247; subst hpc hf hs ha
  simp only [scmp, r32, PTX.compare, ge_iff_le, decide_eq_false_iff_not] at hc
  exact ⟨_, _, Paths4.path_entry_700_ok, by pcc_sm [Paths4.path_entry_700,
    execLocalA_core, h7243, h7247, hc], rfl, rfl, rfl, rfl, by sct_frame, trivial⟩

/-- Path 701: the vote predicate. -/
private theorem sct_seg701 {L : Launch} {g : Nat} {u : TState} {x hd cur pre ct : BitVec 64}
    (hpc : u.pc = 3216) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h7242 : u.regs 7242 = some (w32 x)) (h7140 : u.regs 7140 = some (w32 hd))
    (h7244 : u.regs 7244 = some (w32 cur)) (h7241 : u.regs 7241 = some (w32 pre))
    (h1072 : u.regs 1072 = some (w32 ct)) :
    sct_Run L g u 3220 [2725, 1221, 2726, 466] fun t =>
      t.regs 1221 = some (w32 (sub32 cur (mul32 x hd))) ∧
      t.regs 466 = some (.pred (scmp .le .s (mad32 pre hd (sub32 cur (mul32 x hd))) ct)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h7242 h7140 h7244 h7241 h1072; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_701_ok, by pcc_sm [Paths4.path_entry_701,
    execLocalA_core, h7242, h7140, h7244, h7241, h1072], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  refine ⟨?_, ?_⟩ <;> sct_val []

/-- Path 707: the first pass's exit to the end poll (7733). -/
private theorem sct_seg707 {L : Launch} {g : Nat} {u : TState} {w : Nat}
    (hpc : u.pc = 3274) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h783 : u.regs 783 = some (.pred false)) (h1062 : u.regs 1062 = some (b32 w)) :
    sct_Run L g u 7733 [479, 2760, 2761, 2762, 2763, 2764, 2765, 2766, 5127, 7258, 480]
      fun t => t.regs 7258 = some (w32 (i32 1)) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h783 h1062; subst hpc hf hs ha
  refine ⟨_, _, Paths4.path_entry_707_ok, by pcc_sm [Paths4.path_entry_707,
    execLocalA_core, h783, h1062, b32], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  sct_val []

private theorem sct_u_beq_s : (some IType.u == some IType.s) = false := rfl
private theorem sct_tr16_8 : (truncBits 16 (BitVec.ofInt 64 8)).toNat = 8 := by decide

/-- Path 849: the end poll's barrier address. -/
private theorem sct_seg849 {L : Launch} {g : Nat} {u : TState}
    (hpc : u.pc = 7733) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (h1062 : u.regs 1062 = some (b32 (g % L.block / 32)))
    (h2535 : u.regs 2535 = some (b32 L.sharedBase)) :
    sct_Run L g u 7738 [680, 1058, 5865, 5866, 5864] fun t =>
      t.regs 5864 = some (sbSi L g 192) := by
  cases u with | mk pc regs cf sub acc fault =>
  simp only at hpc hf hs ha h1062 h2535; subst hpc hf hs ha
  refine ⟨_, _, Paths5.path_entry_849_ok, by pcc_sm [Paths5.path_entry_849,
    execLocalA_core, h1062, h2535, b32], rfl, rfl, rfl, rfl, by sct_frame, ?_⟩
  simp only [Function.update_apply, ↓reduceIte]
  simp only [sbSi, sbS, addi, add32, sel16, stg, scmpi, PTX.compare, warpW, sbW, r32,
    i32, sct_u_beq_s, sct_tr16_8, sct_trunc32_idem, gt_iff_lt, Bool.false_eq_true, ↓reduceIte]

private theorem sct_trans {L : Launch} {g : Nat} {u : TState} {pc1 pc2 : Nat}
    {W1 W2 : List Nat} {P1 P2 : TState → Prop} (h1 : sct_Run L g u pc1 W1 P1)
    (h2 : ∀ t1 : TState, t1.pc = pc1 → t1.fault = none → t1.sub = 0 → t1.acc = [] →
      (∀ r, r ∉ W1 → t1.regs r = u.regs r) → P1 t1 → sct_Run L g t1 pc2 W2 P2) :
    sct_Run L g u pc2 (W2 ++ W1)
      (fun t => P2 t ∧ ∃ t1, P1 t1 ∧ ∀ r, r ∉ W2 → t.regs r = t1.regs r) := by
  obtain ⟨p1, t1, hc1, hx1, hpc1, hf1, hs1, ha1, hfr1, hP1⟩ := h1
  obtain ⟨p2, t2, hc2, hx2, hpc2, hf2, hs2, ha2, hfr2, hP2⟩ := h2 t1 hpc1 hf1 hs1 ha1 hfr1 hP1
  refine ⟨p1 ++ p2, t2, Step.checkCodeTable_append hc1 hc2, execPath_append hx1 hx2, hpc2, hf2,
    hs2, ha2, fun r hr => ?_, hP2, t1, hP1, hfr2⟩
  simp only [List.mem_append, not_or] at hr
  exact (hfr2 r hr.1).trans (hfr1 r hr.2)

private theorem sct_post_append {p : Params} {L : Launch} {g : Nat} {d : D} {e : Event}
    {u : TState} {pc : Nat} {W : List Nat} {P : TState → Prop} (h : sct_Run L g u pc W P)
    (hpost : ∀ t1 : TState, t1.pc = pc → t1.fault = none → t1.sub = 0 → t1.acc = [] →
      (∀ r, r ∉ W → t1.regs r = u.regs r) → P t1 → PostL (code p L g) d e t1) :
    PostL (code p L g) d e u := by
  obtain ⟨p1, t1, hc1, hx1, hpc1, hf1, hs1, ha1, hfr1, hP1⟩ := h
  rcases hpost t1 hpc1 hf1 hs1 ha1 hfr1 hP1 with hstop | ⟨d', p2, t2, hn, ht2, hx2, hg⟩ |
    ⟨hn, ⟨tf, f, hrt, hout⟩⟩
  · exact PostL.stop hstop
  · exact PostL.good (path := p1 ++ p2) hn (Step.checkCodeTable_append hc1 ht2)
      (execPath_append hx1 hx2) hg
  · exact PostL.dead hn ⟨tf, f, (sct_rtg hc1 hx1).trans hrt, hout⟩

private theorem sct_post {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event} {u : TState}
    {pc : Nat} {W : List Nat} {P : TState → Prop}
    (hn : succ p L g d e = some (some d')) (h : sct_Run L g u pc W P) (hpc : d'.site.pc = pc)
    (hk : d'.k = 0) (hacc : d'.acc = []) (hst : StartRegs p L g u)
    (hW : (kStart.all fun r => !W.contains r) = true)
    (hsr : ∀ t' : TState, (∀ r, r ∉ W → t'.regs r = u.regs r) → P t' →
      SiteRegs p L g d' t')
    (hi : Inv d') : PostL (code p L g) d e u := by
  obtain ⟨path, t', hc, hx, hpc', hf, hs, ha, hfr, hP⟩ := h
  refine .lands hn hc ⟨t', hx, ⟨by rw [hpc', hpc], hf, by rw [hs, hk]; rfl, by rw [ha, hacc],
    startRegs_frame hst fun r hr => hfr r ?_, hsr t' hfr hP⟩, hi⟩
  have := List.all_eq_true.mp hW r hr
  simpa using this

private theorem sct_ctaOf {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) (l : Bool) : ctaOf L g l = ctaW L g := by
  have := hp.cluster.2.2
  simp only [ctaOf, ctaW, Launch.oneDim_ctaidOf this, Dim3.get]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  have hdiv : g / L.block < 2 ^ 32 := by
    have hgr := hp.grid
    have hbl := hp.block
    have hth : g < L.grid * L.block := hg
    have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hth)
    omega
  simp only [Nat.mod_eq_of_lt (by omega : g / L.block < 2 ^ 64), Nat.mod_eq_of_lt hdiv]

private theorem sct_cta_succ_le {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) :
    scmp .le .s (addi (ctaW L g) 1) (ctaW L g) = false := by
  have hb := hp.block
  have hgr := hp.grid
  have hc : g / L.block < 2 ^ 31 - 1 := by
    simp only [Launch.threads] at hg
    rw [hb] at hg ⊢
    have : g / 512 < L.grid := by omega
    omega
  simp only [scmp, addi, r32, i32, ctaW, truncBits, PTX.compare, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt]
  generalize g / L.block = c at hc ⊢
  have h1 : (1 % ((2 ^ 64 : ℕ) : ℤ)).toNat = 1 := by norm_num
  rw [h1]
  have hc' : c < 2 ^ 31 := by omega
  simp only [Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show c + 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show c + 1 < 2 ^ 32 by omega),
    show (1 : Nat) % 2 ^ 32 = 1 from rfl, show (1 : Nat) % 2 ^ 64 = 1 from rfl,
    show 2 ^ (32 - 1) = 2 ^ 31 from rfl, show c < 2 ^ 31 from hc', show c + 1 < 2 ^ 31 by omega,
    ite_true]
  simp

/-- The scan exit at 3212: the end poll (`gx ≥ batch`) or the vote. -/
private theorem sct_exitTail {p : Params} {L : Launch} {g : Nat} {d d' : D} {e : Event}
    {u : TState} {gx cur : BitVec 64}
    (hn : succ p L g d e = some (some (scanExit p false d' gx cur)))
    (hpc : u.pc = 3212) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u)
    (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h7140 : u.regs 7140 = some (w32 (headsW p)))
    (h7240 : u.regs 7240 = some (w32 d'.v.sc.tl))
    (h7241 : u.regs 7241 = some (w32 (prefixD L g d'.v.sc)))
    (h7242 : u.regs 7242 = some (w32 d'.v.sc.tot))
    (h7243 : u.regs 7243 = some (w32 gx)) (h7244 : u.regs 7244 = some (w32 cur))
    (h7247 : u.regs 7247 = some (w32 (batchOf p false))) :
    PostL (code p L g) d e u := by
  have h1062 : u.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have h1072 : u.regs 1072 = some (w32 (ctaW L g)) := by
    simpa only [rStart_eq] using hst.2.2.1
  have h2535 : u.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  by_cases hge : scmp .ge .s gx (batchOf p false) = true
  · refine sct_post (d' := D.mk' (.wend false) { d'.v with ppar := i32 1 })
      (by simpa [scanExit, D.ite, hge] using hn)
      (sct_trans (sct_trans (sct_seg700T hpc hf hs ha h7243 h7247 hge)
        fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
          sct_seg707 hpc1 hf1 hs1 ha1 hP1 ((hfr1 1062 (by decide)).trans h1062))
        fun t2 hpc2 hf2 hs2 ha2 hfr2 _ =>
          sct_seg849 hpc2 hf2 hs2 ha2 ((hfr2 1062 (by decide)).trans h1062)
            ((hfr2 2535 (by decide)).trans h2535))
      rfl rfl rfl hst (by decide) ?_ (inv_mk _ rfl)
    rintro t' - ⟨h5864, t2, ⟨h7258, -⟩, hfr⟩
    simp only [SiteRegs, rS4c_eq, rS5_eq]
    exact ⟨(hfr 7258 (by decide)).trans h7258, h5864⟩
  · have hge' : scmp .ge .s gx (batchOf p false) = false := by simpa using hge
    refine sct_post (d' := scAt d' (.vote false) fun c => { c with gx := gx, cur := cur })
      (by simpa [scanExit, D.ite, hge'] using hn)
      (sct_trans (sct_seg700F hpc hf hs ha h7243 h7247 hge')
        fun t1 hpc1 hf1 hs1 ha1 hfr1 _ =>
          sct_seg701 hpc1 hf1 hs1 ha1 ((hfr1 7242 (by decide)).trans h7242)
            ((hfr1 7140 (by decide)).trans h7140) ((hfr1 7244 (by decide)).trans h7244)
            ((hfr1 7241 (by decide)).trans h7241) ((hfr1 1072 (by decide)).trans h1072))
      rfl rfl rfl hst (by decide) ?_ (inv_mk _ rfl)
    rintro t' hfr ⟨⟨h1221, h466⟩, -⟩
    simp only [SiteRegs, rS4_eq]
    exact ⟨(hfr 1215 (by decide)).trans h1215, (hfr 441 (by decide)).trans h441,
      (hfr 7140 (by decide)).trans h7140, (hfr 7243 (by decide)).trans h7243,
      (hfr 7240 (by decide)).trans h7240, (hfr 7241 (by decide)).trans h7241, h1221, h466⟩

/-- The loop head at 3158: the scan exit (`grp + 31 ≥ batch`), or the next round's `down`
(request beyond the batch) or `word`. -/
private theorem sct_loopTail {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (hg : g < L.threads) {d d' : D} {e : Event} {u : TState} {grp acc : BitVec 64}
    (hn : succ p L g d e = some (some (loopHead p L g false d' grp acc)))
    (hpc : u.pc = 3158) (hf : u.fault = none) (hs : u.sub = 0) (ha : u.acc = [])
    (hst : StartRegs p L g u)
    (h1215 : u.regs 1215 = some (w32 (laneW L g)))
    (h441 : u.regs 441 = some (.pred (skipFirst p L g)))
    (h7140 : u.regs 7140 = some (w32 (headsW p)))
    (h7240 : u.regs 7240 = some (w32 d'.v.sc.tl))
    (h7241 : u.regs 7241 = some (w32 (prefixD L g d'.v.sc)))
    (h7242 : u.regs 7242 = some (w32 d'.v.sc.tot))
    (h7243 : u.regs 7243 = some (w32 grp)) (h7238 : u.regs 7238 = some (w32 acc))
    (h1217 : u.regs 1217 = some (w32 (addi (ctaW L g) 1)))
    (h7247 : u.regs 7247 = some (w32 (batchOf p false))) :
    PostL (code p L g) d e u := by
  have h1072 : u.regs 1072 = some (w32 (ctaW L g)) := by
    simpa only [rStart_eq] using hst.2.2.1
  have h7506 : u.regs 7506 = some (b64 p.cuQBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.2.2.2.2.2.2.2
  have hcta := sct_ctaOf hp hg false
  by_cases hge : scmp .ge .s (addi grp 31) (batchOf p false) = true
  · refine sct_post_append (sct_trans (sct_seg686T hpc hf hs ha h7243 h7247 h1217 hge)
      fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
        sct_seg699F hpc1 hf1 hs1 ha1 hP1.2 ((hfr1 1072 (by decide)).trans h1072)
          (sct_cta_succ_le hp hg)) ?_
    rintro t2 hpc2 hf2 hs2 ha2 hfr ⟨-, t1, ⟨h7243', h7244'⟩, hfr12⟩
    refine sct_exitTail (d' := d') (by simpa [loopHead, D.ite, hge, hcta] using hn)
      hpc2 hf2 hs2 ha2 (startRegs_frame hst fun r hr => hfr r ?_) ?_ ?_ ?_ ?_ ?_ ?_
      ((hfr12 7243 (by decide)).trans h7243') ((hfr12 7244 (by decide)).trans h7244') ?_
    · revert hr; revert r; decide
    all_goals exact (hfr _ (by decide)).trans ‹_›
  · have hge' : scmp .ge .s (addi grp 31) (batchOf p false) = false := by simpa using hge
    have h686 := sct_seg686F (L := L) (g := g) hpc hf hs ha h7243 h7247 h1217 hge'
    by_cases hgt : scmp .gt .s (reqOf L g grp) (batchOf p false) = true
    · refine sct_post
        (d' := scAt d' (.down .loop) fun c => { c with grp := grp, acc := acc, w := i32 0 })
        (by simpa [loopHead, loopOf, D.ite, hge', hgt] using hn)
        (sct_trans (sct_trans h686
          fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
            sct_seg687T hpc1 hf1 hs1 ha1 hP1.1 ((hfr1 1215 (by decide)).trans h1215)
              ((hfr1 7247 (by decide)).trans h7247) hgt)
          fun t2 hpc2 hf2 hs2 ha2 hfr2 _ =>
            sct_seg689 hpc2 hf2 hs2 ha2 ((hfr2 1215 (by decide)).trans h1215))
        rfl rfl rfl hst (by decide) ?_ (inv_mk _ rfl)
      rintro t' hfr ⟨h453, t2, ⟨⟨h1219, h7239⟩, t1, ⟨-, h7243m⟩, hfr12⟩, hfr23⟩
      simp only [SiteRegs, rS4_eq, rBatch0_eq]
      exact ⟨(hfr 1215 (by decide)).trans h1215, (hfr 7247 (by decide)).trans h7247,
        (hfr 441 (by decide)).trans h441, (hfr 7140 (by decide)).trans h7140,
        (hfr 1217 (by decide)).trans h1217, (hfr23 1219 (by decide)).trans h1219,
        (hfr 7238 (by decide)).trans h7238,
        (hfr23 7243 (by decide)).trans ((hfr12 7243 (by decide)).trans h7243m),
        (hfr23 7239 (by decide)).trans h7239, h453⟩
    · have hgt' : scmp .gt .s (reqOf L g grp) (batchOf p false) = false := by simpa using hgt
      refine sct_post
        (d' := scAt d' (.word .loop) fun c => { c with grp := grp, acc := acc })
        (by simpa [loopHead, loopOf, D.ite, hge', hgt'] using hn)
        (sct_trans (sct_trans h686
          fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
            sct_seg687F hpc1 hf1 hs1 ha1 hP1.1 ((hfr1 1215 (by decide)).trans h1215)
              ((hfr1 7247 (by decide)).trans h7247) hgt')
          fun t2 hpc2 hf2 hs2 ha2 hfr2 hP2 =>
            sct_seg688 hpc2 hf2 hs2 ha2 hP2.1 ((hfr2 7506 (by decide)).trans h7506))
        rfl rfl rfl hst (by decide) ?_ (inv_mk _ rfl)
      rintro t' hfr ⟨h7890, t2, ⟨h1219, t1, ⟨-, h7243m⟩, hfr12⟩, hfr23⟩
      simp only [SiteRegs, rS4_eq, rBatch0_eq]
      exact ⟨(hfr 1215 (by decide)).trans h1215, (hfr 7247 (by decide)).trans h7247,
        (hfr 441 (by decide)).trans h441, (hfr 7140 (by decide)).trans h7140,
        (hfr 1217 (by decide)).trans h1217, (hfr23 1219 (by decide)).trans h1219,
        (hfr 7238 (by decide)).trans h7238,
        (hfr23 7243 (by decide)).trans ((hfr12 7243 (by decide)).trans h7243m), h7890⟩

private theorem sct_setReg_ne {t : TState} {d r : Nat} {v : Value} (h : r ≠ d) :
    (PTX.next (setReg t d v)).regs r = t.regs r := by
  simp [PTX.next, setReg, Function.update_of_ne h]

/-- `total .first` (pc 3150): the total of the first scan round, then the scan exit or the
loop head. -/
theorem stepAt_total_first {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    StepAtL (code p L g) (D.mk' (.total .first) v) := by
  refine stepAtL_of_post Shard4.code_shfl_312 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, rv, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨h1215, h7247, h441, h7140, h7240, h7241⟩ := hsr
  have h1072 : t.regs 1072 = some (w32 (ctaW L g)) := by
    simpa only [rStart_eq] using hst.2.2.1
  have hcta := sct_ctaOf hp hg false
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hn : succ p L g (D.mk' (.total .first) v) e =
          some (some (afterTotal p L g .first (D.mk' (.total .first) v) x)) := by
        simp [succ, he, word32]
      have hfr : ∀ r, r ≠ 7242 → (PTX.next (setReg t 7242 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sct_setReg_ne hr
      have hpc' : (PTX.next (setReg t 7242 (.bits 32 x))).pc = 3151 := by
        simp [PTX.next, setReg, hpc, Site.pc]
      have hf' : (PTX.next (setReg t 7242 (.bits 32 x))).fault = none := hflt
      have hs' : (PTX.next (setReg t 7242 (.bits 32 x))).sub = 0 := hsub
      have ha' : (PTX.next (setReg t 7242 (.bits 32 x))).acc = [] := hacc
      have h7242 : (PTX.next (setReg t 7242 (.bits 32 x))).regs 7242 = some (w32 x) := by
        simp [PTX.next, setReg]
      have hst' := startRegs_frame hst fun r hr => hfr r (by
        rintro rfl; exact absurd hr (by decide))
      have h1215' := (hfr 1215 (by decide)).trans h1215
      have h7247' := (hfr 7247 (by decide)).trans h7247
      have h441' := (hfr 441 (by decide)).trans h441
      have h7140' := (hfr 7140 (by decide)).trans h7140
      have h7240' := (hfr 7240 (by decide)).trans h7240
      have h7241' := (hfr 7241 (by decide)).trans h7241
      have h1072' := (hfr 1072 (by decide)).trans h1072
      generalize PTX.next (setReg t 7242 (.bits 32 x)) = u at *
      by_cases hgt : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
      · refine sct_post_append (sct_seg684T hpc' hf' hs' ha' h7242 h7140' h1072' hgt) ?_
        rintro t1 hpc1 hf1 hs1 ha1 hfr1 ⟨h7244, h7243⟩
        exact sct_exitTail
          (d' := scAt (D.mk' (.total .first) v) (.total .first) fun c => { c with tot := x })
          (by simpa [afterTotal, D.ite, hcta, hgt] using hn) hpc1 hf1 hs1 ha1
          (startRegs_frame hst' fun r hr => hfr1 r (by revert hr; revert r; decide))
          ((hfr1 1215 (by decide)).trans h1215') ((hfr1 441 (by decide)).trans h441')
          ((hfr1 7140 (by decide)).trans h7140') ((hfr1 7240 (by decide)).trans h7240')
          ((hfr1 7241 (by decide)).trans h7241') ((hfr1 7242 (by decide)).trans h7242)
          h7243 h7244 ((hfr1 7247 (by decide)).trans h7247')
      · have hgt' : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = false := by simpa using hgt
        refine sct_post_append (sct_trans (sct_seg684F hpc' hf' hs' ha' h7242 h7140' h1072' hgt')
          fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
            sct_seg685 hpc1 hf1 hs1 ha1 hP1 ((hfr1 1072 (by decide)).trans h1072')) ?_
        rintro t2 hpc2 hf2 hs2 ha2 hfr2 ⟨⟨h1217, h7243, h7238⟩, -⟩
        exact sct_loopTail hp hg
          (d' := scAt (D.mk' (.total .first) v) (.total .first) fun c => { c with tot := x })
          (by simpa [afterTotal, D.ite, hcta, hgt'] using hn) hpc2 hf2 hs2 ha2
          (startRegs_frame hst' fun r hr => hfr2 r (by revert hr; revert r; decide))
          ((hfr2 1215 (by decide)).trans h1215') ((hfr2 441 (by decide)).trans h441')
          ((hfr2 7140 (by decide)).trans h7140') ((hfr2 7240 (by decide)).trans h7240')
          ((hfr2 7241 (by decide)).trans h7241') ((hfr2 7242 (by decide)).trans h7242)
          h7243 h7238 h1217 ((hfr2 7247 (by decide)).trans h7247')
    · exact PostL.stop (by simp [code, succ, he, word32, hbw])
  | _ => exact PostL.stop (by simp [code, succ, he, word32])

/-- `total .loop` (pc 3207): the total of a later scan round, then the loop head or the scan
exit. -/
theorem stepAt_total_loop {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (hg : g < L.threads) (v : V) :
    StepAtL (code p L g) (D.mk' (.total .loop) v) := by
  refine stepAtL_of_post Shard4.code_shfl_319 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, rv, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  simp only [SiteRegs, rBatch0_eq, rS4_eq] at hsr
  obtain ⟨h1215, h7247, h441, h7140, h1217, -, h7238, h7243, h7240, h7241⟩ := hsr
  have h1072 : t.regs 1072 = some (w32 (ctaW L g)) := by
    simpa only [rStart_eq] using hst.2.2.1
  have hcta := sct_ctaOf hp hg false
  cases rv with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      have hn : succ p L g (D.mk' (.total .loop) v) e =
          some (some (afterTotal p L g .loop (D.mk' (.total .loop) v) x)) := by
        simp [succ, he, word32]
      have hfr : ∀ r, r ≠ 7242 → (PTX.next (setReg t 7242 (.bits 32 x))).regs r = t.regs r :=
        fun r hr => sct_setReg_ne hr
      have hpc' : (PTX.next (setReg t 7242 (.bits 32 x))).pc = 3208 := by
        simp [PTX.next, setReg, hpc, Site.pc]
      have hf' : (PTX.next (setReg t 7242 (.bits 32 x))).fault = none := hflt
      have hs' : (PTX.next (setReg t 7242 (.bits 32 x))).sub = 0 := hsub
      have ha' : (PTX.next (setReg t 7242 (.bits 32 x))).acc = [] := hacc
      have h7242 : (PTX.next (setReg t 7242 (.bits 32 x))).regs 7242 = some (w32 x) := by
        simp [PTX.next, setReg]
      have hst' := startRegs_frame hst fun r hr => hfr r (by
        rintro rfl; exact absurd hr (by decide))
      have h1215' := (hfr 1215 (by decide)).trans h1215
      have h7247' := (hfr 7247 (by decide)).trans h7247
      have h441' := (hfr 441 (by decide)).trans h441
      have h7140' := (hfr 7140 (by decide)).trans h7140
      have h1217' := (hfr 1217 (by decide)).trans h1217
      have h7238' := (hfr 7238 (by decide)).trans h7238
      have h7243' := (hfr 7243 (by decide)).trans h7243
      have h7240' := (hfr 7240 (by decide)).trans h7240
      have h7241' := (hfr 7241 (by decide)).trans h7241
      have h1072' := (hfr 1072 (by decide)).trans h1072
      generalize PTX.next (setReg t 7242 (.bits 32 x)) = u at *
      have h698 := sct_seg698 (L := L) (g := g) hpc' hf' hs' ha' h7242 h7140' h7238'
      by_cases hle : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = true
      · refine sct_post_append (sct_trans h698
          fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
            sct_seg699T hpc1 hf1 hs1 ha1 hP1 ((hfr1 1072 (by decide)).trans h1072') hle) ?_
        rintro t2 hpc2 hf2 hs2 ha2 hfr2 ⟨h7238n, -⟩
        exact sct_loopTail hp hg
          (d' := scAt (D.mk' (.total .loop) v) (.total .loop) fun c => { c with tot := x })
          (by simpa [afterTotal, D.ite, hcta, hle] using hn) hpc2 hf2 hs2 ha2
          (startRegs_frame hst' fun r hr => hfr2 r (by revert hr; revert r; decide))
          ((hfr2 1215 (by decide)).trans h1215') ((hfr2 441 (by decide)).trans h441')
          ((hfr2 7140 (by decide)).trans h7140') ((hfr2 7240 (by decide)).trans h7240')
          ((hfr2 7241 (by decide)).trans h7241') ((hfr2 7242 (by decide)).trans h7242)
          ((hfr2 7243 (by decide)).trans h7243') h7238n
          ((hfr2 1217 (by decide)).trans h1217') ((hfr2 7247 (by decide)).trans h7247')
      · have hle' : scmp .le .s (mad32 x (headsW p) v.sc.acc) (ctaW L g) = false := by
          simpa using hle
        refine sct_post_append (sct_trans h698
          fun t1 hpc1 hf1 hs1 ha1 hfr1 hP1 =>
            sct_seg699F hpc1 hf1 hs1 ha1 hP1 ((hfr1 1072 (by decide)).trans h1072') hle') ?_
        rintro t2 hpc2 hf2 hs2 ha2 hfr2 ⟨-, t1, h7244, hfr12⟩
        exact sct_exitTail
          (d' := scAt (D.mk' (.total .loop) v) (.total .loop) fun c => { c with tot := x })
          (by simpa [afterTotal, D.ite, hcta, hle'] using hn) hpc2 hf2 hs2 ha2
          (startRegs_frame hst' fun r hr => hfr2 r (by revert hr; revert r; decide))
          ((hfr2 1215 (by decide)).trans h1215') ((hfr2 441 (by decide)).trans h441')
          ((hfr2 7140 (by decide)).trans h7140') ((hfr2 7240 (by decide)).trans h7240')
          ((hfr2 7241 (by decide)).trans h7241') ((hfr2 7242 (by decide)).trans h7242)
          ((hfr2 7243 (by decide)).trans h7243') ((hfr12 7244 (by decide)).trans h7244)
          ((hfr2 7247 (by decide)).trans h7247')
    · exact PostL.stop (by simp [code, succ, he, word32, hbw])
  | _ => exact PostL.stop (by simp [code, succ, he, word32])

/-! ### Second-pass scan sites (`finarr`, `word/down/up` of `.second` and `.loop2`) -/

private theorem sc2a_fresh {m : List (Nat × Value)} {base : Nat → Option Value} {ks : List Nat}
    (h : ks.all (fun r => freshFrom (m.map Prod.fst) r) = true) :
    ∀ r ∈ ks, toRegsOver m base r = base r :=
  fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp h r hr)

private theorem sc2a_upd {f g : Nat → Option Value} {a : Nat} {b : Option Value} {ks : List Nat}
    (ha : ks.contains a = false) (hg : ∀ r ∈ ks, f r = g r) :
    ∀ r ∈ ks, Function.update f a b r = g r := by
  intro r hr
  rw [Function.update_of_ne (by rintro rfl; simp [hr] at ha)]
  exact hg r hr

local macro "sc2a_keep" : tactic => `(tactic| (
  try dsimp only
  first
  | exact sc2a_fresh (by simp only [List.map_cons, List.map_nil]; decide)
  | repeat (first | exact fun _ _ => rfl | refine sc2a_upd (by decide) ?_)))

private theorem sc2a_next_setReg {pc r : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {v : Value} : PTX.next (setReg ⟨pc, regs, cf, 0, [], none⟩ r v) =
      ⟨pc + 1, toRegsOver [(r, v)] regs, cf, 0, [], none⟩ := by
  simp only [PTX.next, setReg, TState.mk.injEq, true_and, and_true]
  funext k; by_cases hk : k = r
  · subst hk; simp [toRegsOver, Function.update]
  · simp [toRegsOver, Function.update, hk]

private theorem sc2a_afterLoad1 {pc r : Nat} {regs : Nat → Option Value} {cf : Option Bool}
    {ds : List Nat} {bs : List (Option Byte)} {v : Value} (hds : ds = [r])
    (h : rebuild 3 bs = .ok v) :
    afterLoad ⟨pc, regs, cf, 0, [], none⟩ ds bs =
      ⟨pc + 1, Function.update regs r (some v), cf, 0, [], none⟩ := by
  subst hds; simp [afterLoad, h, setRegs, setReg]

theorem stepAt_finarr {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' .finarr v) := by
  refine stepAtL_of_post Shard5.code_bar_12 rfl rfl ?_
  intro t e u hat _ hf
  have hu := fires_barArrive_cont hf
  subst hu
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7616 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, rS4_eq, rS5_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, -, hgt, -, hb, hpp⟩ := hsr
  have hq : regs 7506 = some (b64 p.cuQBase) := by
    have := hst.2.2.2.2.2.2.2.2.2.2.2; simpa only [rStart_eq] using this
  cases hc : scmp .gt .s (laneW L g) (paramW p.batch)
  · rw [hc] at hgt
    refine .lands (path := Paths5.path_entry_819 ++ Paths5.path_entry_820)
      (d' := D.mk' (.word .second) v) (by simp [succ, passStart, D.ite, hc])
      (Step.checkCodeTable_append Paths5.path_entry_819_ok Paths5.path_entry_820_ok) ?_
    refine ⟨_, by pcc_sm [hgt, hl, hq, Paths5.path_entry_819, Paths5.path_entry_820], ?_,
      show Inv (D.mk' (.word .second) _) from inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
    · sc2a_keep
    · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Function.update, hl, hsk, hb, hpp, r32, i32, laneW,
        truncBits_idem]
  · rw [hc] at hgt
    refine .lands (path := Paths5.path_entry_819)
      (d' := scAt (D.mk' .finarr v) (.down .second) fun c => { c with w := i32 0 })
      (by simp [succ, passStart, D.ite, hc]) Paths5.path_entry_819_ok ?_
    refine ⟨_, by pcc_sm [hgt, Paths5.path_entry_819], ?_,
      show Inv (D.mk' (.down .second) _) from inv_mk _ rfl⟩
    refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
    · sc2a_keep
    · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Function.update, hl, hsk, hb, hpp, i32]

theorem stepAt_word_second {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.word .second) v) := by
  refine stepAtL_of_post Shard5.code_load_85 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, bs, he, rfl⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7621 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, -⟩ := hsr
  cases hrb : rebuild 3 bs with
  | error f => exact .fault (f := f) (by simp [succ, he, hrb]) (by simp [afterLoad, hrb])
  | ok x =>
    cases x with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .here
          (d' := scAt (D.mk' (.word .second) v) (.down .second) fun c => { c with w := x })
          (by simp [succ, he, hrb, word32]) ?_
          (show Inv (D.mk' (.down .second) _) from inv_mk _ rfl)
        simp only [MemAccess.regs, List.filterMap_cons, List.filterMap_nil, id]
        rw [sc2a_afterLoad1 rfl hrb]
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc2a_keep
        · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Function.update, hl, hsk, hb, hpp]
      · exact .stop (by simp [succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [succ, he, hrb, word32])

theorem stepAt_word_loop2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.word .loop2) v) := by
  refine stepAtL_of_post Shard5.code_load_86 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, bs, he, rfl⟩ := fires_mem_load_cont rfl rfl rfl rfl rfl rfl hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7677 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, -⟩ := hsr
  cases hrb : rebuild 3 bs with
  | error f => exact .fault (f := f) (by simp [succ, he, hrb]) (by simp [afterLoad, hrb])
  | ok x =>
    cases x with
    | bits bw x =>
      by_cases hbw : bw = 32
      · subst hbw
        refine .lands (path := Paths5.path_entry_834) (by simp [succ, he, hrb, word32]; rfl)
          Paths5.path_entry_834_ok ?_
        simp only [MemAccess.regs, List.filterMap_cons, List.filterMap_nil, id]
        rw [sc2a_afterLoad1 rfl hrb]
        refine ⟨_, by pcc_sm [hl, Paths5.path_entry_834], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc2a_keep
        · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [Function.update, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, scmpi, PTX.compare,
              i32]
      · exact .stop (by simp [succ, he, hrb, word32, hbw])
    | _ => exact .stop (by simp [succ, he, hrb, word32])

private theorem sc2a_seg822 {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {dn w : BitVec 64} (h : regs 1605 = some (w32 (sub32 dn w))) :
    ∃ regs', execPath Assumptions.all L g Paths5.path_entry_822
      ⟨7626, regs, cf, 0, [], none⟩ = some ⟨7636, regs', cf, 0, [], none⟩ ∧
      regs' 7262 = some (w32 (tilesOf dn w)) ∧
      ∀ k, k ∉ [5816, 5817, 5818, 5819, 5820, 654, 655, 656, 5821, 7262] →
        regs' k = regs k := by
  refine ⟨_, by pcc_sm [h, Paths5.path_entry_822], ?_, ?_⟩
  · simp only [Function.update_self]
    simp [tilesOf, sel, add32, sub32, shrs, shru, andi, scmpi, scmp, r32, i32, truncBits_idem,
      PTX.compare]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [Function.update, hk]

/-- The first-pass-style tile count of `.down .second` off the skip path (paths 821, 822). -/
private theorem sc2a_seg_d2 {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {x w : BitVec 64} (hx : regs 5815 = some (.bits 32 x))
    (hw : regs 7259 = some (w32 w)) (hsk : regs 441 = some (.pred false)) :
    ∃ regs', execPath Assumptions.all L g (Paths5.path_entry_821 ++ Paths5.path_entry_822)
      ⟨7623, regs, cf, 0, [], none⟩ = some ⟨7636, regs', cf, 0, [], none⟩ ∧
      regs' 7262 = some (w32 (tilesOf x w)) ∧
      ∀ k, k ∉ [1605, 5816, 5817, 5818, 5819, 5820, 654, 655, 656, 5821, 7262] →
        regs' k = regs k := by
  have h1 : execPath Assumptions.all L g Paths5.path_entry_821 ⟨7623, regs, cf, 0, [], none⟩ =
      some ⟨7626, Function.update (Function.update regs 1605 (some (w32 (sub32 x w)))) 7262
        (some (w32 (i32 0))), cf, 0, [], none⟩ := by
    pcc_sm [hx, hw, hsk, Paths5.path_entry_821]
  obtain ⟨regs', h2, h7262, hk⟩ := sc2a_seg822 (L := L) (g := g) (cf := cf) (dn := x) (w := w)
    (regs := Function.update (Function.update regs 1605 (some (w32 (sub32 x w)))) 7262
        (some (w32 (i32 0)))) (by simp [Function.update])
  refine ⟨regs', execPath_append h1 h2, h7262, fun k hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
  rw [hk k (by simp [hm])]
  simp [Function.update, hm]

theorem stepAt_down_second {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.down .second) v) := by
  refine stepAtL_of_post Shard5.code_shfl_322 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7622 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hw⟩ := hsr
  have h17 := param17_eq hp
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      cases hs : skipFirst p L g
      · rw [hs] at hsk
        obtain ⟨regs', hx12, h7262, hk⟩ := sc2a_seg_d2 (L := L) (g := g) (cf := cf)
          (regs := toRegsOver [(5815, .bits 32 x)] regs) (x := x) (w := v.sc.w)
          (by simp [toRegsOver]) (by simp [toRegsOver, hw]) (by simp [toRegsOver, hsk])
        have hl' : regs' 1215 = some (w32 (laneW L g)) := by
          rw [hk 1215 (by decide)]; simpa [toRegsOver] using hl
        have hsk' : regs' 441 = some (.pred false) := by
          rw [hk 441 (by decide)]; simpa [toRegsOver] using hsk
        have hb' : regs' 7151 = some (w32 (paramW p.batch)) := by
          rw [hk 7151 (by decide)]; simpa [toRegsOver] using hb
        have hpp' : regs' 7258 = some (w32 v.ppar) := by
          rw [hk 7258 (by decide)]; simpa [toRegsOver] using hpp
        refine .lands (path := Paths5.path_entry_821 ++ Paths5.path_entry_822 ++
            Paths5.path_entry_823) (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append (Step.checkCodeTable_append Paths5.path_entry_821_ok
            Paths5.path_entry_822_ok) Paths5.path_entry_823_ok) ?_
        refine ⟨_, execPath_append hx12 (by pcc_sm [hl', h17, Paths5.path_entry_823]), ?_,
          .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst fun r hr => ?_, ?_⟩
        · simp only [kStart, List.mem_cons, List.not_mem_nil, or_false] at hr
          have hr' := hk r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Function.update, hr', toRegsOver]
        · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
            simp [hl', hsk', hb', hpp', h7262, hs, tlOf, headsW, paramW, sel,
              scmpi, PTX.compare, i32, r32, truncBits_idem]
      · rw [hs] at hsk
        refine .lands (path := Paths5.path_entry_821 ++ Paths5.path_entry_823)
          (by simp [succ, he, word32]; rfl)
          (Step.checkCodeTable_append Paths5.path_entry_821_ok Paths5.path_entry_823_ok) ?_
        refine ⟨_, by pcc_sm [hl, hsk, hw, h17, Paths5.path_entry_821, Paths5.path_entry_823],
          ?_, .inl ⟨rfl, rfl, rfl⟩⟩
        refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
        · sc2a_keep
        · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
            simp [toRegsOver, hl, hsk, hb, hpp, hs, tlOf, headsW, paramW, sel, scmpi,
              PTX.compare, i32, r32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_seg836 {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {dn w : BitVec 64} (h : regs 1610 = some (w32 (sub32 dn w))) :
    ∃ regs', execPath Assumptions.all L g Paths5.path_entry_836
      ⟨7685, regs, cf, 0, [], none⟩ = some ⟨7695, regs', cf, 0, [], none⟩ ∧
      regs' 7262 = some (w32 (tilesOf dn w)) ∧
      ∀ k, k ∉ [5837, 5838, 5839, 5840, 5841, 668, 669, 670, 5842, 7262] →
        regs' k = regs k := by
  refine ⟨_, by pcc_sm [h, Paths5.path_entry_836], ?_, ?_⟩
  · simp only [Function.update_self]
    simp [tilesOf, sel, add32, sub32, shrs, shru, andi, scmpi, scmp, r32, i32, truncBits_idem,
      PTX.compare]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [Function.update, hk]

/-- `.down .loop2` off the skip path (paths 835, 836): the tile count. -/
private theorem sc2a_seg_dl2 {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {x w q b : BitVec 64} {a : Bool} (hx : regs 5836 = some (.bits 32 x))
    (hw : regs 7261 = some (w32 w)) (ha : regs 665 = some (.pred a))
    (hq : regs 1609 = some (w32 q)) (hb : regs 7151 = some (w32 b))
    (hc : (a || scmp .ge .s q b) = false) :
    ∃ regs', execPath Assumptions.all L g (Paths5.path_entry_835 ++ Paths5.path_entry_836)
      ⟨7680, regs, cf, 0, [], none⟩ = some ⟨7695, regs', cf, 0, [], none⟩ ∧
      regs' 7262 = some (w32 (tilesOf x w)) ∧
      ∀ k, k ∉ [1610, 666, 667, 5837, 5838, 5839, 5840, 5841, 668, 669, 670, 5842, 7262] →
        regs' k = regs k := by
  have hc' : (a || decide (toSigned 32 (truncBits 32 b) ≤ toSigned 32 (truncBits 32 q))) =
      false := by simpa [scmp, PTX.compare, r32] using hc
  have h1 : ∃ r1, execPath Assumptions.all L g Paths5.path_entry_835
      ⟨7680, regs, cf, 0, [], none⟩ = some ⟨7685, r1, cf, 0, [], none⟩ ∧
      r1 1610 = some (w32 (sub32 x w)) ∧
      ∀ k, k ∉ [1610, 666, 667, 7262] → r1 k = regs k := by
    refine ⟨_, by pcc_sm [hx, hw, ha, hq, hb, hc', Paths5.path_entry_835], ?_, ?_⟩
    · simp [Function.update]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [Function.update, hk]
  obtain ⟨r1, hx1, h1610, hk1⟩ := h1
  obtain ⟨regs', h2, h7262, hk⟩ := sc2a_seg836 (L := L) (g := g) (cf := cf) h1610
  refine ⟨regs', execPath_append hx1 h2, h7262, fun k hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
  rw [hk k (by simp [hm]), hk1 k (by simp [hm])]

/-- `.down .loop2` on the skip path (path 835): no tiles. -/
private theorem sc2a_seg_dl2s {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {x w q b : BitVec 64} {a : Bool} (hx : regs 5836 = some (.bits 32 x))
    (hw : regs 7261 = some (w32 w)) (ha : regs 665 = some (.pred a))
    (hq : regs 1609 = some (w32 q)) (hb : regs 7151 = some (w32 b))
    (hc : (a || scmp .ge .s q b) = true) :
    ∃ regs', execPath Assumptions.all L g Paths5.path_entry_835
      ⟨7680, regs, cf, 0, [], none⟩ = some ⟨7695, regs', cf, 0, [], none⟩ ∧
      regs' 7262 = some (w32 (i32 0)) ∧
      ∀ k, k ∉ [1610, 666, 667, 7262] → regs' k = regs k := by
  have hc' : (a || decide (toSigned 32 (truncBits 32 b) ≤ toSigned 32 (truncBits 32 q))) =
      true := by simpa [scmp, PTX.compare, r32] using hc
  refine ⟨_, by pcc_sm [hx, hw, ha, hq, hb, hc', Paths5.path_entry_835], ?_, ?_⟩
  · simp [Function.update, i32]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [Function.update, hk]

theorem stepAt_down_loop2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.down .loop2) v) := by
  refine stepAtL_of_post Shard5.code_shfl_329 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7679 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, hw, h665⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      have hx0 : toRegsOver [(5836, .bits 32 x)] regs 5836 = some (.bits 32 x) := by
        simp [toRegsOver]
      have hw0 : toRegsOver [(5836, .bits 32 x)] regs 7261 = some (w32 v.sc.w) := by
        simpa [toRegsOver] using hw
      have ha0 : toRegsOver [(5836, .bits 32 x)] regs 665 =
          some (.pred (scmpi .eq .b (laneW L g) 31)) := by simpa [toRegsOver] using h665
      have hq0 : toRegsOver [(5836, .bits 32 x)] regs 1609 =
          some (w32 (reqOf L g v.sc.grp)) := by simpa [toRegsOver] using hrq
      have hb0 : toRegsOver [(5836, .bits 32 x)] regs 7151 = some (w32 (paramW p.batch)) := by
        simpa [toRegsOver] using hb
      obtain ⟨path, hck, regs', hx12, h7262, hk⟩ : ∃ path, checkCodeTable kernel path ∧
          ∃ regs', execPath Assumptions.all L g path
            ⟨7680, toRegsOver [(5836, .bits 32 x)] regs, cf, 0, [], none⟩ =
              some ⟨7695, regs', cf, 0, [], none⟩ ∧
            regs' 7262 = some (w32 (tlOf p L g .loop2 v.sc x)) ∧
            ∀ k, k ∉ [1610, 666, 667, 5837, 5838, 5839, 5840, 5841, 668, 669, 670, 5842,
              7262] → regs' k = toRegsOver [(5836, .bits 32 x)] regs k := by
        cases hs : skipLoop p L g true v.sc.grp
        · obtain ⟨regs', h1, h2, h3⟩ := sc2a_seg_dl2 (L := L) (g := g) (cf := cf) hx0 hw0 ha0
            hq0 hb0 hs
          exact ⟨_, Step.checkCodeTable_append Paths5.path_entry_835_ok
            Paths5.path_entry_836_ok, regs', h1, by simpa [tlOf, hs, sel] using h2, h3⟩
        · obtain ⟨regs', h1, h2, h3⟩ := sc2a_seg_dl2s (L := L) (g := g) (cf := cf) hx0 hw0 ha0
            hq0 hb0 hs
          refine ⟨_, Paths5.path_entry_835_ok, regs', h1, by simpa [tlOf, hs, sel] using h2,
            fun k hm => h3 k ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; omega
      have hkr : ∀ k, k ∉ [5836, 1610, 666, 667, 5837, 5838, 5839, 5840, 5841, 668, 669, 670,
          5842, 7262] → regs' k = regs k := by
        intro k hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
        rw [hk k (by simp [hm])]; simp [toRegsOver, hm]
      have hl' : regs' 1215 = some (w32 (laneW L g)) := by rw [hkr 1215 (by decide)]; exact hl
      refine .lands (path := path ++ Paths5.path_entry_837) (by simp [succ, he, word32]; rfl)
        (Step.checkCodeTable_append hck Paths5.path_entry_837_ok) ?_
      refine ⟨_, execPath_append hx12 (by pcc_sm [hl', Paths5.path_entry_837]), ?_,
        .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst fun r hr => ?_, ?_⟩
      · simp only [kStart, List.mem_cons, List.not_mem_nil, or_false] at hr
        have hr' := hkr r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Function.update, hr']
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          ?_⟩ <;>
          simp [Function.update, hkr, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, h7262,
            scmpi, PTX.compare, i32, r32, truncBits_idem]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_second0 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second 0) v) := by
  refine stepAtL_of_post Shard5.code_shfl_323 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7642 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hh, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, -, -, -, -⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_824) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_824_ok ?_
      refine ⟨_, by pcc_sm [hq4, htl, Paths5.path_entry_824], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hsk, hb, hpp, hh, htl, hq0, hq1, hq2, hq3, hq4, PTX.compare,
            truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_second1 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second 1) v) := by
  refine stepAtL_of_post Shard5.code_shfl_324 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7645 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hh, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, hg1, -, -, -⟩ := hsr
  have hg1 := hg1 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_825) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_825_ok ?_
      refine ⟨_, by pcc_sm [hq3, hg1, Paths5.path_entry_825], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hsk, hb, hpp, hh, htl, hq0, hq1, hq2, hq3, hq4, hg1, PTX.compare,
            truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_second2 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second 2) v) := by
  refine stepAtL_of_post Shard5.code_shfl_325 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7648 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hh, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, hg1, hg2, -, -⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_826) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_826_ok ?_
      refine ⟨_, by pcc_sm [hq2, hg2, Paths5.path_entry_826], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hsk, hb, hpp, hh, htl, hq0, hq1, hq2, hq3, hq4, hg1, hg2,
            PTX.compare, truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_second3 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second 3) v) := by
  refine stepAtL_of_post Shard5.code_shfl_326 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7651 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hh, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, hg1, hg2, hg3, -⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  have hg3 := hg3 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_827) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_827_ok ?_
      refine ⟨_, by pcc_sm [hq1, hg3, Paths5.path_entry_827], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hsk, hb, hpp, hh, htl, hq0, hq1, hq2, hq3, hq4, hg1, hg2, hg3,
            PTX.compare, truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_second4 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second 4) v) := by
  refine stepAtL_of_post Shard5.code_shfl_327 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7654 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hsk, hb, hpp, hh, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩, hg1, hg2, hg3, hg4⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  have hg3 := hg3 (by decide)
  have hg4 := hg4 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_828) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_828_ok ?_
      refine ⟨_, by pcc_sm [hq0, hg4, Paths5.path_entry_828], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hsk, hb, hpp, hh, htl, PTX.compare, truncBits_idem,
            prefixD, prefixOf, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_loop20 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 0) v) := by
  refine stepAtL_of_post Shard5.code_shfl_330 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7700 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    -, -, -, -⟩ := hsr
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_838) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_838_ok ?_
      refine ⟨_, by pcc_sm [hq4, htl, Paths5.path_entry_838], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          ?_⟩ <;>
          simp [toRegsOver, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            PTX.compare,
            truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_loop21 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 1) v) := by
  refine stepAtL_of_post Shard5.code_shfl_331 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7703 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    hg1, -, -, -⟩ := hsr
  have hg1 := hg1 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_839) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_839_ok ?_
      refine ⟨_, by pcc_sm [hq3, hg1, Paths5.path_entry_839], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          ?_⟩ <;>
          simp [toRegsOver, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hg1, PTX.compare,
            truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_loop22 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 2) v) := by
  refine stepAtL_of_post Shard5.code_shfl_332 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7706 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    hg1, hg2, -, -⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_840) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_840_ok ?_
      refine ⟨_, by pcc_sm [hq2, hg2, Paths5.path_entry_840], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          ?_⟩ <;>
          simp [toRegsOver, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hg1, hg2,
            PTX.compare, truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_loop23 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 3) v) := by
  refine stepAtL_of_post Shard5.code_shfl_333 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7709 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    hg1, hg2, hg3, -⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  have hg3 := hg3 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_841) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_841_ok ?_
      refine ⟨_, by pcc_sm [hq1, hg3, Paths5.path_entry_841], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
          ?_⟩ <;>
          simp [toRegsOver, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, hq0, hq1, hq2, hq3, hq4,
            hg1, hg2, hg3,
            PTX.compare, truncBits_idem, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

private theorem sc2a_up_loop24 {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 4) v) := by
  refine stepAtL_of_post Shard5.code_shfl_334 rfl rfl ?_
  intro t e u hat _ hf
  obtain ⟨_, _, _, _, x, _, he, rfl⟩ := fires_shfl_cont hf
  obtain ⟨pc, regs, cf, sub, acc, flt⟩ := t
  obtain ⟨hpc, hflt, hsub, hacc, hst, hsr⟩ := hat
  obtain rfl : pc = 7712 := hpc
  obtain rfl : sub = 0 := hsub
  dsimp only at hflt hacc; subst hflt hacc
  simp only [SiteRegs, LanePredRegs, Nat.reduceAdd, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq] at hsr
  obtain ⟨hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, ⟨hq0, hq1, hq2, hq3, hq4⟩,
    hg1, hg2, hg3, hg4⟩ := hsr
  have hg1 := hg1 (by decide)
  have hg2 := hg2 (by decide)
  have hg3 := hg3 (by decide)
  have hg4 := hg4 (by decide)
  cases x with
  | bits bw x =>
    by_cases hbw : bw = 32
    · subst hbw
      rw [sc2a_next_setReg]
      refine .lands (path := Paths5.path_entry_842) (by simp [succ, he, word32]; rfl)
        Paths5.path_entry_842_ok ?_
      refine ⟨_, by pcc_sm [hq0, hg4, Paths5.path_entry_842], ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst ?_, ?_⟩
      · sc2a_keep
      · simp only [SiteRegs, rS4_eq, rS5_eq, rS5b_eq, rS4c_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [toRegsOver, hl, hh, hb, hpp, hc, hc1, hrq, hac, hgr, htl, PTX.compare,
            truncBits_idem,
            prefixD, prefixOf, ps1, psk, sel, add32, scmpi, r32, i32, laneW]
    · exact .stop (by simp [succ, he, word32, hbw])
  | _ => exact .stop (by simp [succ, he, word32])

theorem stepAt_up_second {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    StepAtL (code p L g) (D.mk' (.up .second j) v) := by
  match j with
  | 0 => exact sc2a_up_second0 v
  | 1 => exact sc2a_up_second1 v
  | 2 => exact sc2a_up_second2 v
  | 3 => exact sc2a_up_second3 v
  | 4 => exact sc2a_up_second4 v

theorem stepAt_up_loop2 {p : Params} {L : Launch} {g : Nat} (j : Fin 5) (v : V) :
    StepAtL (code p L g) (D.mk' (.up .loop2 j) v) := by
  match j with
  | 0 => exact sc2a_up_loop20 v
  | 1 => exact sc2a_up_loop21 v
  | 2 => exact sc2a_up_loop22 v
  | 3 => exact sc2a_up_loop23 v
  | 4 => exact sc2a_up_loop24 v

/-! ### Family D (fd2): `fence`, `bsync`, `barr`, `narr` -/

/-- Frame a keep-list through a chain of register updates at literal registers. -/
local macro "fd2_keep_tac" : tactic =>
  `(tactic| ((repeat (apply fd2_keep (by decide))); exact fun _ _ => rfl))

/-- Evaluate a chain of register updates at a register (literal or `base + 4 * i`). -/
local macro "fd2_upd" : tactic =>
  `(tactic| simp (disch := omega) only [Function.update_of_ne, Function.update_self])

private theorem fd2_tile {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : TileRegs p L g v pc t)
    (heq : ∀ r ∈ [1223, 1224, 1225, 1226, 1228, 2868, 2767, 2768], t'.regs r = t.regs r)
    (h8 : 3424 < pc' →
      (3424 < pc →
        t.regs 1229 = some (w32 (r169 p L g v)) ∧ t.regs 2770 = some (w32 (i32 0))) →
      t'.regs 1229 = some (w32 (r169 p L g v)) ∧ t'.regs 2770 = some (w32 (i32 0)))
    (h9 : 3445 < pc' → (3445 < pc → t.regs 2913 = some (w32 (ori (tmS L g) 32))) →
      t'.regs 2913 = some (w32 (ori (tmS L g) 32)))
    (h10 : 3480 < pc' → (3480 < pc → t.regs 2978 = some (w32 (ori (tmS L g) 96))) →
      t'.regs 2978 = some (w32 (ori (tmS L g) 96)))
    (h11 : 3582 < pc' →
      (3582 < pc → t.regs 3075 = some (w32 (sel (stg L g) (i32 12) (i32 11)))) →
      t'.regs 3075 = some (w32 (sel (stg L g) (i32 12) (i32 11))))
    (h12 : pc' = 3590 →
      (pc = 3590 → t.regs 3077 = some (w32 (sbS L g)) ∧ t.regs 3078 = some (w32 (i32 1))) →
      t'.regs 3077 = some (w32 (sbS L g)) ∧ t'.regs 3078 = some (w32 (i32 1)))
    (h13 : 3592 < pc' → (3592 < pc → t.regs 7132 = some (w32 (paramW p.scaleLog2Bits))) →
      t'.regs 7132 = some (w32 (paramW p.scaleLog2Bits))) :
    TileRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, g8, g9, g10, g11, g12, g13⟩
  simp only [TileRegs, rS4b_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7, fun x => h8 x g8,
    fun x => h9 x g9, fun x => h10 x g10, fun x => h11 x g11, fun x => h12 x g12,
    fun x => h13 x g13⟩

private theorem fd2_p1 {p : Params} {L : Launch} {g pc pc' : Nat} {t t' : TState}
    (h : P1Regs p L g pc t)
    (heq : ∀ r ∈ [7896, 3217, 3223, 3224, 3225, 3226], t'.regs r = t.regs r)
    (h6 : 4846 < pc' → (4846 < pc → t.regs 3927 = some (w32 (i32 1))) →
      t'.regs 3927 = some (w32 (i32 1)))
    (h7 : pc' = 4867 →
      (pc = 4867 → t.regs 3946 = some (w32 (sbS L g)) ∧ t.regs 3947 = some (w32 (i32 1))) →
      t'.regs 3946 = some (w32 (sbS L g)) ∧ t'.regs 3947 = some (w32 (i32 1)))
    (h8 : 4873 < pc' →
      (4873 < pc → t.regs 3948 = some (sbSi L g 192) ∧ t.regs 3949 = some (w32 (i32 0))) →
      t'.regs 3948 = some (sbSi L g 192) ∧ t'.regs 3949 = some (w32 (i32 0))) :
    P1Regs p L g pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, g6, g7, g8⟩
  simp only [P1Regs, rS4b_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5, fun x => h6 x g6,
    fun x => h7 x g7, fun x => h8 x g8⟩

private theorem fd2_plain {p : Params} {L : Launch} {g pc pc' : Nat} {v : V} {t t' : TState}
    (h : PlainRegs p L g v pc t)
    (heq : ∀ r ∈ [5126, 5176, 5177, 5180, 5181, 5182, 5183, 5184, 5185, 5187, 7133, 8692,
      7253, 7254, 7258], t'.regs r = t.regs r)
    (h15 : 6889 < pc' → (6889 < pc → t.regs 5518 = some (w32 (statA L g))) →
      t'.regs 5518 = some (w32 (statA L g)))
    (h16 : 7436 < pc' → (7436 < pc → t.regs 5781 = some (w32 (i32 1))) →
      t'.regs 5781 = some (w32 (i32 1)))
    (h17 : pc' = 7457 →
      (pc = 7457 → t.regs 5800 = some (w32 (sbS L g)) ∧ t.regs 5801 = some (w32 (i32 1))) →
      t'.regs 5800 = some (w32 (sbS L g)) ∧ t'.regs 5801 = some (w32 (i32 1)))
    (h18 : 7462 < pc' → (7462 < pc → t.regs 5802 = some (sbSi L g 192)) →
      t'.regs 5802 = some (sbSi L g 192)) :
    PlainRegs p L g v pc' t' := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, g15, g16,
    g17, g18⟩
  simp only [PlainRegs, rS4c_eq, rS5_eq] at *
  exact ⟨(heq _ (by simp)).trans h0, (heq _ (by simp)).trans h1,
    (heq _ (by simp)).trans h2, (heq _ (by simp)).trans h3,
    (heq _ (by simp)).trans h4, (heq _ (by simp)).trans h5,
    (heq _ (by simp)).trans h6, (heq _ (by simp)).trans h7,
    (heq _ (by simp)).trans h8, (heq _ (by simp)).trans h9,
    (heq _ (by simp)).trans h10, (heq _ (by simp)).trans h11,
    (heq _ (by simp)).trans h12, (heq _ (by simp)).trans h13,
    (heq _ (by simp)).trans h14, fun x => h15 x g15, fun x => h16 x g16, fun x => h17 x g17,
    fun x => h18 x g18⟩

/-- Discharge a guarded register fact preserved from the source site. -/
local macro "fd2_old" : tactic =>
  `(tactic| exact fun _ ho => by fd2_upd; exact ho (by dsimp only [D.mk']; decide))

/-- Discharge a guarded register fact whose guard is false at the target site. -/
local macro "fd2_no" : tactic =>
  `(tactic| exact fun h _ => absurd h (by dsimp only [D.mk']; decide))

/-- Transport an unguarded anchor-register fact through a chain of updates. -/
local macro "fd2_r " h:ident : tactic =>
  `(tactic| (simp only [rS4_eq, rS4b_eq] at $h:ident ⊢; fd2_upd; exact $h:ident))

private theorem fd2_mono {keep keep' : List Nat} {t t' : TState}
    (h : ∀ r ∈ keep, t'.regs r = t.regs r)
    (hs : ∀ r ∈ keep', r ∈ keep := by decide +kernel) :
    ∀ r ∈ keep', t'.regs r = t.regs r := fun r hr => h r (hs r hr)

private theorem fd2_mbar_keep {keep : List Nat} {t : TState} {d : Nat} (hd : d ∉ keep) :
    ∀ r ∈ keep, (PTX.next (mbarStateDest t (some d))).regs r = t.regs r := fun _ hr =>
  Function.update_of_ne (by rintro rfl; exact hd hr) _ _

/-- Frame a keep-list through a chain of updates on top of an existing frame `h`. -/
local macro "fd2_keep_from " h:term : tactic =>
  `(tactic| ((repeat (apply fd2_keep (by decide))); exact $h))


private theorem fd2_fence_false {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.fence false) v) := by
  refine stepAt_of_tau Shard4.code_fence_1 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨-, hu⟩ := site_fence_proxy Shard4.code_fence_1 Shard4.code_fence_1 hf
  obtain rfl := Option.some.inj hu
  refine stepTo (d' := D.mk' (.bsync false) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti⟩ := hat
  have hstg' : t.regs 481 = some (.pred (stg L g)) := by simpa only [rS4_eq] using hstg.1
  cases t; dsimp only at hpc hf0 hs ha hstg'; subst hpc hf0 hs ha
  refine run_good Paths4.path_entry_738_ok
    ⟨_, by pcc_sm [Paths4.path_entry_738, hstg'], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by fd2_keep_tac), by fd2_r h1215,
    by fd2_r h441, stageRegs_frame hstg (by fd2_keep_tac),
    fd2_tile hti (by fd2_keep_tac) (by fd2_old) (by fd2_old) (by fd2_old)
      (fun _ _ => by fd2_upd) (by fd2_no) (by fd2_no)⟩

private theorem fd2_fence_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.fence true) v) := by
  refine stepAt_of_tau Shard4.code_fence_2 rfl rfl fun {t e u} hat _ hf => ?_
  obtain ⟨-, hu⟩ := site_fence_proxy Shard4.code_fence_2 Shard4.code_fence_2 hf
  obtain rfl := Option.some.inj hu
  refine stepTo (d' := D.mk' (.bsync true) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  have hstg' : t.regs 631 = some (.pred (stg L g)) := by simpa only [rS4c_eq] using hb.1
  cases t; dsimp only at hpc hf0 hs ha hstg'; subst hpc hf0 hs ha
  refine run_good Paths4.path_entry_780_ok
    ⟨_, by pcc_sm [Paths4.path_entry_780, hstg'], ?_, inv_mk _ rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by fd2_keep_tac), by fd2_r h1215,
    by fd2_r h441, by fd2_r h5127, by fd2_r h1226, by fd2_r h1229,
    fd2_bias hb (by fd2_keep_tac) (fun _ => by fd2_upd) (by fd2_old) (by fd2_old)
      (fun _ _ => by fd2_upd) (by fd2_no) (by fd2_no) (by fd2_no)
      (by fd2_no) (by fd2_no) (by fd2_no) (by fd2_no)⟩

theorem stepAt_fence {p : Params} {L : Launch} {g : Nat} (b : Bool) (v : V) :
    StepAtL (code p L g) (D.mk' (.fence b) v) := by
  cases b
  · exact fd2_fence_false v
  · exact fd2_fence_true v

/-- Registers of the first round preserved from `bsync false`/`barr false` to `narr .first`. -/
private def fd2_kF : List Nat :=
  [1215, 441] ++ kStart ++ [1223, 1224, 1225, 1226, 1228, 2868, 2767, 2768, 1229, 2770, 2913,
    2978, 3075, 3077, 3078] ++ kStage

private theorem fd2_skF1 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 3593 3596 (kFirstAll ++ [7135]) = true := by
  decide +kernel
private theorem fd2_skF2 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 3597 3850 kFirstAll = true := by decide +kernel
private theorem fd2_skF3 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 3863 4397 kFirstAll = true := by decide +kernel

private theorem fd2_barrF_tail {p : Params} {L : Launch} {m : Mem0} {g : Nat} {v : V}
    {t0 : TState} (hp : Pre p L m) (hpc : t0.pc = 3591) (hf : t0.fault = none)
    (hs : t0.sub = 0) (ha : t0.acc = []) (hst : StartRegs p L g t0)
    (h1215 : t0.regs (dstAt 3104) = some (w32 (laneW L g)))
    (h441 : t0.regs (dstAt 3117) = some (.pred (skipFirst p L g)))
    (hstg : StageRegs L g t0) (hti : TileRegs p L g v 3583 t0) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t' ∧
      GoodF (code p L g) (D.mk' (.narr .first) v) t' := by
  have hp14 := param14_eq hp
  have hp12 := param12_eq hp
  have hcta : t0.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t0.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t0 with | mk pc0 regs0 cf0 sub0 acc0 fault0 =>
  dsimp only at hpc hf hs ha hcta hsb; subst hpc hf hs ha
  refine run_then (checkCodeTable_drop_take 0 2 Paths4.path_entry_741_ok)
    (by pcc_sm [Paths4.path_entry_741, hp14, hp12]) ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 3593) (hi := 3596)
    (keep := kFirstAll ++ [7135]) (by decide) fd2_skF1 rfl rfl rfl rfl
    fun t2 hpc2 hf2 hs2 ha2 hreg2 => ?_
  have hK2 := fd2_trans (K := fd2_kF) (f := regs0) hreg2 (by fd2_keep_tac)
  have h7135 : t2.regs 7135 = some (w32 (paramW p.invScaleBits)) :=
    (hreg2 7135 (by decide)).trans (by fd2_upd; rfl)
  have h7132 : t2.regs 7132 = some (w32 (paramW p.scaleLog2Bits)) :=
    (hreg2 7132 (by decide)).trans (by fd2_upd; rfl)
  have hcta2 : t2.regs 1062 = some (b32 (g % L.block / 32)) :=
    (hreg2 1062 (by decide)).trans (by fd2_upd; exact hcta)
  have hsb2 : t2.regs 2535 = some (b32 L.sharedBase) :=
    (hreg2 2535 (by decide)).trans (by fd2_upd; exact hsb)
  cases t2 with | mk pc2 regs2 cf2 sub2 acc2 fault2 =>
  dsimp only at hpc2 hf2 hs2 ha2 h7135 h7132 hcta2 hsb2; subst hpc2 hf2 hs2 ha2
  refine run_then (checkCodeTable_drop_take 5 1 Paths4.path_entry_741_ok)
    (by pcc_sm [Paths4.path_entry_741, h7135]) ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 3597) (hi := 3850)
    (keep := kFirstAll) (by decide) fd2_skF2 rfl rfl rfl rfl
    fun t3 hpc3 hf3 hs3 ha3 hreg3 => ?_
  have hK3 := fd2_trans (K := fd2_kF) (f := regs0) hreg3 (by fd2_keep_from hK2)
  have h7132_3 : t3.regs 7132 = some (w32 (paramW p.scaleLog2Bits)) :=
    (hreg3 7132 (by decide)).trans (by fd2_upd; exact h7132)
  have h7896 : t3.regs 7896 =
      some (joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits))) :=
    (hreg3 7896 (by decide)).trans (by fd2_upd)
  have hcta3 : t3.regs 1062 = some (b32 (g % L.block / 32)) :=
    (hreg3 1062 (by decide)).trans (by fd2_upd; exact hcta2)
  have hsb3 : t3.regs 2535 = some (b32 L.sharedBase) :=
    (hreg3 2535 (by decide)).trans (by fd2_upd; exact hsb2)
  cases t3 with | mk pc3 regs3 cf3 sub3 acc3 fault3 =>
  dsimp only at hpc3 hf3 hs3 ha3 h7132_3 h7896 hcta3 hsb3; subst hpc3 hf3 hs3 ha3
  refine run_then (checkCodeTable_drop_take 259 13 Paths4.path_entry_741_ok)
    (by pcc_sm [Paths4.path_entry_741, hcta3, hsb3]) ?_
  refine ctlSkip_good Shard4.shardCode_ok (lo := 3863) (hi := 4397)
    (keep := kFirstAll) (by decide) fd2_skF3 rfl rfl rfl rfl
    fun t4 hpc4 hf4 hs4 ha4 hreg4 => ?_
  have hK4 := fd2_trans (K := fd2_kF) (f := regs0) hreg4 (by fd2_keep_from hK3)
  have h7132_4 : t4.regs 7132 = some (w32 (paramW p.scaleLog2Bits)) :=
    (hreg4 7132 (by decide)).trans (by fd2_upd; exact h7132_3)
  have h7896_4 : t4.regs 7896 =
      some (joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits))) :=
    (hreg4 7896 (by decide)).trans (by fd2_upd; exact h7896)
  have h3217 : t4.regs 3217 = some (w32 (sbS L g)) :=
    (hreg4 3217 (by decide)).trans (by
      fd2_upd; simp [sbS, stg, add32, sel16, scmpi, compare, sbW, w32, r32, i32, truncBits])
  have h3223 : t4.regs 3223 = some (w32 (ori (tmS L g) 64)) :=
    (hreg4 3223 (by decide)).trans (by
      fd2_upd
      simp [ori, tmS, stg, or32, andi, shl, sel, scmpi, compare, tidW, w32, r32, i32, truncBits])
  have h3224 : t4.regs 3224 = some (w32 (ori (tmS L g) 112)) :=
    (hreg4 3224 (by decide)).trans (by
      fd2_upd
      simp [ori, tmS, stg, or32, andi, shl, sel, scmpi, compare, tidW, w32, r32, i32, truncBits])
  have h3225 : t4.regs 3225 = some (w32 (ori (tmS L g) 96)) :=
    (hreg4 3225 (by decide)).trans (by
      fd2_upd
      simp [ori, tmS, stg, or32, andi, shl, sel, scmpi, compare, tidW, w32, r32, i32, truncBits])
  have h3226 : t4.regs 3226 = some (w32 (ori (tmS L g) 80)) :=
    (hreg4 3226 (by decide)).trans (by
      fd2_upd
      simp [ori, tmS, stg, or32, andi, shl, sel, scmpi, compare, tidW, w32, r32, i32, truncBits])
  refine ⟨t4, .refl, .inl ⟨⟨hpc4, hf4, hs4, ha4, startRegs_frame hst (fd2_mono hK4), ?_, ?_,
    stageRegs_frame hstg (fd2_mono hK4), ?_, ?_⟩, .inl ⟨rfl, rfl, rfl⟩⟩⟩
  · simp only [rS4_eq] at h1215 ⊢; exact (hK4 1215 (by decide)).trans h1215
  · simp only [rS4_eq] at h441 ⊢; exact (hK4 441 (by decide)).trans h441
  · exact fd2_tile hti (fd2_mono hK4)
      (fun _ ho => ⟨(hK4 1229 (by decide)).trans (ho (by decide)).1,
        (hK4 2770 (by decide)).trans (ho (by decide)).2⟩)
      (fun _ ho => (hK4 2913 (by decide)).trans (ho (by decide)))
      (fun _ ho => (hK4 2978 (by decide)).trans (ho (by decide)))
      (fun _ ho => (hK4 3075 (by decide)).trans (ho (by decide)))
      (fun h _ => absurd h (by dsimp only [D.mk']; decide)) (fun _ _ => h7132_4)
  · simp only [P1Regs, rS4b_eq]
    exact ⟨h7896_4, h3217, h3223, h3224, h3225, h3226,
      fun h => absurd h (by decide),
      fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩


/-- Bias-round registers kept from `bsync true`/`barr true` to `stat false`. -/
private theorem fd2_skB1 :
    checkCtlSkip Shard4.shardCode Shard4.basePc 5279 5440 kBiasAll = true := by decide +kernel
private theorem fd2_skB2 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 5440 5535 kBiasAll = true := by decide +kernel
private theorem fd2_skB3 :
    checkCtlSkip Shard5.shardCode Shard5.basePc 5536 5675 kBiasAll = true := by decide +kernel

private theorem fd2_step5535 {L : Launch} {g : Nat} {regs : Nat → Option Value}
    {cf : Option Bool} {B R : BitVec 64} (hb : regs 7249 = some (w32 B))
    (hr : regs 1361 = some (w32 R)) :
    execPath Assumptions.all L g ((Paths4.path_entry_783.drop 256).take 1)
        ⟨5535, regs, cf, 0, [], none⟩ =
      some ⟨5536, Function.update regs 634 (some (.pred (scmp .lt .u B R))), cf, 0, [],
        none⟩ := by
  pcc_sm [Paths4.path_entry_783, hb, hr]
  simp [execPath, scmp, compare]

private theorem fd2_barrT_tail {p : Params} {L : Launch} {g : Nat} {v : V}
    {t0 : TState} (hpc : t0.pc = 5279) (hf : t0.fault = none)
    (hs : t0.sub = 0) (ha : t0.acc = []) (hst : StartRegs p L g t0)
    (h1215 : t0.regs (dstAt 3104) = some (w32 (laneW L g)))
    (h441 : t0.regs (dstAt 3117) = some (.pred (skipFirst p L g)))
    (h5127 : t0.regs (dstAt 3282) = some (w32 (nbW L g)))
    (h1226 : t0.regs (dstAt 3398) = some (w32 (r166 p L g v)))
    (h1229 : t0.regs (dstAt 3423) = some (w32 (r169 p L g v)))
    (hbi : BiasRegs p L g v 5271 t0) :
    ∃ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) t0 t' ∧
      GoodF (code p L g) (D.mk' (.stat false) v) t' := by
  cases t0 with | mk pc0 regs0 cf0 sub0 acc0 fault0 =>
  dsimp only at hpc hf hs ha; subst hpc hf hs ha
  refine ctlSkip_good Shard4.shardCode_ok (lo := 5279) (hi := 5440) (keep := kBiasAll)
    (by decide) fd2_skB1 rfl rfl rfl rfl fun t1 hpc1 hf1 hs1 ha1 hreg1 => ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 5440) (hi := 5535) (keep := kBiasAll)
    (by decide) fd2_skB2 hpc1 hf1 hs1 ha1 fun t2 hpc2 hf2 hs2 ha2 hreg2 => ?_
  have hK2 : ∀ r ∈ fd2_kB, t2.regs r = regs0 r := fd2_trans hreg2 (fd2_mono hreg1)
  have hbt : t2.regs 7249 = some (w32 v.bt) :=
    (hK2 7249 (by decide)).trans (by simpa only [rS4c_eq] using hbi.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hr301 : t2.regs 1361 = some (w32 (r301 p L g v)) :=
    (hK2 1361 (by decide)).trans (by simpa only [rS4c_eq] using hbi.2.2.2.1)
  cases t2 with | mk pc2 regs2 cf2 sub2 acc2 fault2 =>
  dsimp only at hpc2 hf2 hs2 ha2 hbt hr301 hK2; subst hpc2 hf2 hs2 ha2
  refine run_then (checkCodeTable_drop_take 256 1 Paths4.path_entry_783_ok)
    (fd2_step5535 hbt hr301) ?_
  refine ctlSkip_good Shard5.shardCode_ok (lo := 5536) (hi := 5675) (keep := kBiasAll)
    (by decide) fd2_skB3 rfl rfl rfl rfl fun t3 hpc3 hf3 hs3 ha3 hreg3 => ?_
  have h634 : t3.regs 634 = some (.pred (scmp .lt .u v.bt (r301 p L g v))) :=
    (hreg3 634 (by decide)).trans (by fd2_upd)
  have hK3 : ∀ r ∈ fd2_kB, t3.regs r = regs0 r := fd2_trans hreg3 (by fd2_keep_from hK2)
  have hcta3 : t3.regs 1062 = some (b32 (g % L.block / 32)) :=
    (hK3 1062 (by decide)).trans (by simpa only [rStart_eq] using hst.1)
  have hsb3 : t3.regs 2535 = some (b32 L.sharedBase) :=
    (hK3 2535 (by decide)).trans (by simpa only [rStart_eq] using hst.2.2.2.2.1)
  cases t3 with | mk pc3 regs3 cf3 sub3 acc3 fault3 =>
  dsimp only at hpc3 hf3 hs3 ha3 h634 hK3 hcta3 hsb3; subst hpc3 hf3 hs3 ha3
  refine run_good (checkCodeTable_drop_take 396 7 Paths4.path_entry_783_ok)
    ⟨_, by pcc_sm [Paths4.path_entry_783, hcta3, hsb3], ?_, inv_mk _ rfl⟩
  have hK : ∀ r ∈ fd2_kB, regs3 r = regs0 r := hK3
  refine ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by fd2_keep_from (fd2_monoF hK)), ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp only [rS4_eq] at h1215 ⊢; fd2_upd; exact (hK 1215 (by decide)).trans h1215
  · simp only [rS4_eq] at h441 ⊢; fd2_upd; exact (hK 441 (by decide)).trans h441
  · simp only [rS4_eq] at h5127 ⊢; fd2_upd; exact (hK 5127 (by decide)).trans h5127
  · simp only [rS4b_eq] at h1226 ⊢; fd2_upd; exact (hK 1226 (by decide)).trans h1226
  · simp only [rS4b_eq] at h1229 ⊢; fd2_upd; exact (hK 1229 (by decide)).trans h1229
  · refine fd2_bias hbi (by fd2_keep_from (fd2_monoF hK)) (fun i => ?_)
      (fun _ ho => by fd2_upd; exact (hK 3965 (by decide)).trans (ho (by decide)))
      (fun _ ho => by fd2_upd; exact (hK 4170 (by decide)).trans (ho (by decide)))
      (fun _ ho => by fd2_upd; exact (hK 4235 (by decide)).trans (ho (by decide)))
      (fun h _ => absurd h (by simp [Site.pc])) (fun _ _ => by fd2_upd; exact h634)
      (fun _ _ => ⟨by fd2_upd; simp [stg, scmpi, compare, r32, i32, truncBits],
        by fd2_upd; simp [statA, stg, add32, shl, or32, andi, sel, scmpi, compare, sbW, w32,
          r32, i32, truncBits]⟩)
      (fun h _ => absurd h (by simp [Site.pc])) (fun h _ => absurd h (by simp [Site.pc]))
      (fun h _ => absurd h (by simp [Site.pc])) (fun h _ => absurd h (by simp [Site.pc]))
    fd2_upd
    exact hK _ (by
      simp only [fd2_kB, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr ⟨i.val, i.isLt, rfl⟩)


/-- Close a decidable side condition that may mention a canonical `D.mk'` site. -/
local macro "fd2_dec" : tactic =>
  `(tactic| first | decide | (dsimp only [D.mk']; decide) | simp [Site.pc])

private theorem fd2_bsync_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.bsync false) v) := by
  refine stepAt_of_tau Shard4.code_bar_4 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barSyncN_cont hf
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti⟩ := hat
  have h482 : t.regs 482 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) := by
    simpa only [rS4_eq] using hstg.2.1
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha h482 hcta hsb; subst hpc hf0 hs ha
  cases hc : scmpi .ne .b (andi (tidW L g) 31) 0
  · rw [hc] at h482
    refine stepTo (d' := D.mk' (.barr false) v) (by simp [succ, D.ite, hc]) ?_
    refine run_good (PTX.V5.Cert.checkCodeTable_append Paths4.path_entry_739_ok
      Paths4.path_entry_740_ok) ⟨_, by pcc_sm [Paths4.path_entry_739, Paths4.path_entry_740,
        h482, hcta, hsb], ?_, inv_mk _ rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by fd2_keep_tac), by fd2_r h1215,
      by fd2_r h441, stageRegs_frame hstg (by fd2_keep_tac),
      fd2_tile hti (by fd2_keep_tac) (by fd2_old) (by fd2_old) (by fd2_old) (by fd2_old)
        (fun _ _ => ⟨by fd2_upd; simp [sbS, stg, add32, sel16, scmpi, compare, sbW, w32, r32,
          i32, truncBits], by fd2_upd⟩) (by fd2_no)⟩
  · rw [hc] at h482
    refine stepTo (d' := D.mk' (.narr .first) v) (by simp [succ, D.ite, hc]) ?_
    refine run_then Paths4.path_entry_739_ok (by pcc_sm [Paths4.path_entry_739, h482]) ?_
    exact fd2_barrF_tail hp rfl rfl rfl rfl hst h1215 h441 hstg hti

private theorem fd2_bsync_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.bsync true) v) := by
  refine stepAt_of_tau Shard4.code_bar_7 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_barSyncN_cont hf
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  have h632 : t.regs 632 = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) := by
    simpa only [rS4c_eq] using hb.2.1
  have hcta : t.regs 1062 = some (b32 (g % L.block / 32)) := by
    simpa only [rStart_eq] using hst.1
  have hsb : t.regs 2535 = some (b32 L.sharedBase) := by
    simpa only [rStart_eq] using hst.2.2.2.2.1
  cases t; dsimp only at hpc hf0 hs ha h632 hcta hsb; subst hpc hf0 hs ha
  cases hc : scmpi .ne .b (andi (tidW L g) 31) 0
  · rw [hc] at h632
    refine stepTo (d' := D.mk' (.barr true) v) (by simp [succ, D.ite, hc]) ?_
    refine run_good (PTX.V5.Cert.checkCodeTable_append Paths4.path_entry_781_ok
      Paths4.path_entry_782_ok) ⟨_, by pcc_sm [Paths4.path_entry_781, Paths4.path_entry_782,
        h632, hcta, hsb], ?_, inv_mk _ rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, startRegs_frame hst (by fd2_keep_tac), by fd2_r h1215,
      by fd2_r h441, by fd2_r h5127, by fd2_r h1226, by fd2_r h1229,
      fd2_bias hb (by fd2_keep_tac) (fun _ => by fd2_upd) (by fd2_old) (by fd2_old)
        (by fd2_old) (fun _ _ => ⟨by fd2_upd; simp [sbS, stg, add32, sel16, scmpi, compare,
          sbW, w32, r32, i32, truncBits], by fd2_upd⟩) (by fd2_no) (by fd2_no) (by fd2_no)
        (by fd2_no) (by fd2_no) (by fd2_no)⟩
  · rw [hc] at h632
    refine stepTo (d' := D.mk' (.stat false) v) (by simp [succ, D.ite, hc]) ?_
    refine run_then Paths4.path_entry_781_ok (by pcc_sm [Paths4.path_entry_781, h632]) ?_
    exact fd2_barrT_tail rfl rfl rfl rfl hst h1215 h441 h5127 h1226 h1229 hb

theorem stepAt_bsync {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (b : Bool) (v : V) : StepAtL (code p L g) (D.mk' (.bsync b) v) := by
  cases b
  · exact fd2_bsync_false hp v
  · exact fd2_bsync_true v

private theorem fd2_barr_false {p : Params} {L : Launch} {m : Mem0} {g : Nat}
    (hp : Pre p L m) (v : V) : StepAtL (code p L g) (D.mk' (.barr false) v) := by
  refine stepAt_of_tau Shard4.code_mbarArrive_10 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.narr .first) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, hstg, hti⟩ := hat
  simp only [rS4_eq] at h1215 h441
  refine fd2_barrF_tail hp (by simp only [PTX.next, mbarStateDest]; rw [hpc]; rfl)
    (by simpa only [PTX.next, mbarStateDest] using hf0)
    (by simp only [PTX.next, mbarStateDest]; exact hs)
    (by simpa only [PTX.next, mbarStateDest] using ha)
    (startRegs_frame hst (fd2_mbar_keep (by decide))) ?_ ?_
    (stageRegs_frame hstg (fd2_mbar_keep (by decide)))
    (tileRegs_frame hti (pc' := 3583) (by fd2_dec) (fd2_mbar_keep (by decide)))
  · simp only [rS4_eq]
    exact (fd2_mbar_keep (keep := [1215]) (by decide) 1215 (by simp)).trans h1215
  · simp only [rS4_eq]
    exact (fd2_mbar_keep (keep := [441]) (by decide) 441 (by simp)).trans h441

private theorem fd2_barr_true {p : Params} {L : Launch} {g : Nat} (v : V) :
    StepAtL (code p L g) (D.mk' (.barr true) v) := by
  refine stepAt_of_tau Shard4.code_mbarArrive_13 rfl rfl fun {t e u} hat _ hf => ?_
  obtain rfl := fires_mbarArrive_cont hf
  refine stepTo (d' := D.mk' (.stat false) v) rfl ?_
  obtain ⟨hpc, hf0, hs, ha, hst, h1215, h441, h5127, h1226, h1229, hb⟩ := hat
  simp only [rS4_eq, rS4b_eq] at h1215 h441 h5127 h1226 h1229
  refine fd2_barrT_tail (by simp only [PTX.next, mbarStateDest]; rw [hpc]; rfl)
    (by simpa only [PTX.next, mbarStateDest] using hf0)
    (by simp only [PTX.next, mbarStateDest]; exact hs)
    (by simpa only [PTX.next, mbarStateDest] using ha)
    (startRegs_frame hst (fd2_mbar_keep (by decide))) ?_ ?_ ?_ ?_ ?_
    (biasRegs_frame hb (pc' := 5271) (by fd2_dec) (fd2_mbar_keep (by decide)))
  · simp only [rS4_eq]
    exact (fd2_mbar_keep (keep := [1215]) (by decide) 1215 (by simp)).trans h1215
  · simp only [rS4_eq]
    exact (fd2_mbar_keep (keep := [441]) (by decide) 441 (by simp)).trans h441
  · simp only [rS4_eq]
    exact (fd2_mbar_keep (keep := [5127]) (by decide) 5127 (by simp)).trans h5127
  · simp only [rS4b_eq]
    exact (fd2_mbar_keep (keep := [1226]) (by decide) 1226 (by simp)).trans h1226
  · simp only [rS4b_eq]
    exact (fd2_mbar_keep (keep := [1229]) (by decide) 1229 (by simp)).trans h1229

theorem stepAt_barr {p : Params} {L : Launch} {m : Mem0} {g : Nat} (hp : Pre p L m)
    (b : Bool) (v : V) : StepAtL (code p L g) (D.mk' (.barr b) v) := by
  cases b
  · exact fd2_barr_false hp v
  · exact fd2_barr_true v


end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
