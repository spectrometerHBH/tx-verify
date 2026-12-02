-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Loader
public import Kernels.TmlFa4Fwd.Assumptions.Transparency
import Kernels.TmlFa4Fwd.Proof.Cert.Shard0
public import Kernels.TmlFa4Fwd.Data.Shard0Code
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
public import Kernels.TmlFa4Fwd.Data.Shard1Code
import Kernels.TmlFa4Fwd.Proof.Cert.Paths1
import Kernels.TmlFa4Fwd.Proof.Cert.Paths3
import Kernels.TmlFa4Fwd.Proof.Cert.Paths5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard6
public import Kernels.TmlFa4Fwd.Data.Shard6Code
import Kernels.TmlFa4Fwd.Proof.Cert.Regs
public import Lemmas.V5.Cert.ShardLookup
public import Lemmas.V5.Domain.LocalMem
public import Lemmas.V5.SiteStep.Sync
public import Lemmas.V5.SiteStep.Tma
public import Lemmas.V5.SiteStep.Mem
public import Lemmas.V5.Step.Combinators
import Tactics.PccClose
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Cert.SymExec
public import Lemmas.V5.Cert.UnrollCheck
public import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5Base

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.V5.Cert PTX.V5.Arith PTX.V5.Step
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)
open Cert
noncomputable section
set_option maxRecDepth 4096
local macro "pcc_loader" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try rw [execPath_core_eq (by decide +kernel)]
    pcc_unroll_run [w32, w64, decide_true, decide_false, $ts,*]))
/-! ### 7.x TMA groups (`tw`, `te`, `ta`, `tc`) and drain (`dw`, `dq`, `de`, `da`) -/

/-- The group-independent registers read by `TmaRegsAt`. -/
private def sT_Uc : List Nat :=
  packetFixedRegs ++ [dstRegAt 1142] ++
  (List.finRange 16).map (fun j => cpAsyncSzAt (cpPc 0 j)) ++
  (List.finRange 16).map (fun j => cpAsyncSzAt (cpPc 2 j))

/-- The period-dependent middle part of `TmaRegsAt`. -/
private def sT_mid (L : Launch) (g w : Nat) (v : V) (tg : Fin 7) (t : TState) : Prop :=
  if tg.val < 4 then
    t.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
    t.regs (dstRegAt 675) = some (w32 v.bq0) ∧
    SzReady 0 (lenPrime L g v) 16 t
  else if tg.val < 6 then
    WarmRegs L g w v t ∧
    t.regs (dstRegAt 1140) = some (w32 (nslot v.slot)) ∧
    t.regs (dstRegAt 1142) = some (w32 (npar v.slot v.par)) ∧
    SzReady 2 v.len 16 t
  else
    RingRegs v t ∧
    t.regs (dstRegAt 675) = some (w32 v.bq0) ∧
    t.regs (dstRegAt 907) = some (w32 v.r56) ∧
    t.regs (dstRegAt 912) = some (w32 (shru v.su.r29 31)) ∧
    t.regs (dstRegAt 1354) = some (w32 (warmRounds v))

private theorem sT_mid_frame {p : Params} {L : Launch} {g w : Nat} {v : V} {tg : Fin 7}
    {t t' : TState}
    (h : TmaRegsAt p L g w v tg t) (heq : ∀ r ∈ sT_Uc, t'.regs r = t.regs r) :
    SetupRegs p L g v t' ∧ sT_mid L g w v tg t' := by
  have hpf : ∀ r ∈ packetFixedRegs, t'.regs r = t.regs r := fun r hr =>
    heq r (by simp [sT_Uc, hr])
  obtain ⟨hsu, hmid, -⟩ := h
  refine ⟨setupRegs_frame hsu (fun r hr => hpf r (by simp [packetFixedRegs, hr])), ?_⟩
  unfold sT_mid
  split_ifs at hmid ⊢ with h1 h2
  · exact ⟨(hpf _ (by simp [packetFixedRegs])).trans hmid.1,
      (hpf _ (by simp [packetFixedRegs])).trans hmid.2.1,
      szReady_frame hmid.2.2 (fun j _ => heq _ (by simp [sT_Uc]))⟩
  · exact ⟨warmRegs_frame hmid.1 hpf, (hpf _ (by simp [packetFixedRegs])).trans hmid.2.1,
      (heq _ (by simp [sT_Uc])).trans hmid.2.2.1,
      szReady_frame hmid.2.2.2 (fun j _ => heq _ (by simp [sT_Uc]))⟩
  · exact ⟨ringRegs_frame hmid.1 hpf, (hpf _ (by simp [packetFixedRegs])).trans hmid.2.1,
      (hpf _ (by simp [packetFixedRegs])).trans hmid.2.2.1,
      (hpf _ (by simp [packetFixedRegs])).trans hmid.2.2.2.1,
      (hpf _ (by simp [packetFixedRegs])).trans hmid.2.2.2.2⟩

private theorem sT_mid_over {p : Params} {L : Launch} {g w : Nat} {v : V} {tg : Fin 7} {t : TState}
    {pc' sub' : Nat}
    {cf' : Option Bool} {acc' : List Value} {m : List (Nat × Value)}
    (h : TmaRegsAt p L g w v tg t)
    (hf : sT_Uc.all (freshFrom (m.map Prod.fst)) = true) :
    SetupRegs p L g v ⟨pc', toRegsOver m t.regs, cf', sub', acc', none⟩ ∧
      sT_mid L g w v tg ⟨pc', toRegsOver m t.regs, cf', sub', acc', none⟩ :=
  sT_mid_frame h fun r hr => toRegsOver_of_fresh (List.all_eq_true.mp hf r hr)

private theorem sT_tw_chk : (List.finRange 7).all (fun tg =>
    let sp := twPc tg
    match s01Instr sp, s01Instr (sp + 1), s01Instr (sp + 2) with
    | some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩,
      some ⟨some (pB, false), .bra tgt1 true⟩, some ⟨none, .bra tgt2 true⟩ =>
      pB == pOk && tgt1 == sp + 3 && tgt2 == sp && tePc tg 0 == sp + 3 &&
      rAd == mbarAddrAt sp && rPr == mbarParAt sp && decide (sp + 3 < 1907) &&
      !sT_U.contains pOk && !startRegList.contains pOk
    | _, _, _ => false) = true := by decide +kernel

private theorem sT_tw_bar {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {v : V} {k : Fin 2} {t : TState}
    (hat : AtD p L g w ⟨.tw tg, v, k⟩ t) :
    ∃ a q, mbarLoc L g t (mbarAddrAt (twPc tg)) 0 = .ok (smLoc L g a 0) ∧
      readBits L g t 32 (.reg (mbarParAt (twPc tg))) = .ok (truncBits 32 q) := by
  have hsb := sbW_mod8 hp.shared.1
  have hg := hat.2.2.2.2.2.2.2
  have hm := hat.2.2.2.2.2.2.1
  fin_cases tg <;> dsimp only at hg hm ⊢
  · exact ⟨_, _, mbarLoc_mod8 hg.1 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg hg.2⟩
  · exact ⟨_, _, mbarLoc_mod8 hg.2.1 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg hg.2.2⟩
  · exact ⟨_, _, mbarLoc_mod8 hg.1 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg hg.2⟩
  · exact ⟨_, _, mbarLoc_mod8 hg.1 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg hg.2⟩
  · exact ⟨_, _, mbarLoc_mod8 hg.2 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg (by
        change t.regs (mbarParAt (twPc 4)) = _; rw [wait_par_reg_eq.2.2.1]
        exact hm.1.2.1)⟩
  · exact ⟨_, _, mbarLoc_mod8 hg (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg (by
        change t.regs (mbarParAt (twPc 5)) = _; rw [wait_par_reg_eq.2.2.2.1]
        exact hm.1.2.2.1)⟩
  · exact ⟨_, _, mbarLoc_mod8 hg.2 (wrapAddr32_mod8 (addi_mod8 hsb (by decide)) (by decide)),
      readBits_of_reg (by
        change t.regs (mbarParAt (twPc 6)) = _; rw [wait_par_reg_eq.2.2.2.2.1]
        exact hm.2.1)⟩

theorem stepAt_tw {p : Params} {L : Launch} {m : Mem0} {g w : Nat} (hp : Pre p L m)
    {tg : Fin 7} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tw tg, v, k⟩ := by
  have hok := List.all_eq_true.mp sT_tw_chk tg (List.mem_finRange _)
  dsimp only at hok
  split at hok
  · rename_i pOk rAd rPr pB tgt1 tgt2 hmb hb1 hb2
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpB, htgt1⟩, htgt2⟩, hte⟩, hrAd⟩, hrPr⟩, hlt⟩, hfU⟩, hfS⟩ := hok
    subst pB tgt1 tgt2
    have hck : kernel.code[(Site.tw tg).pc]? =
        some ⟨none, .mbarWait pOk rAd 0 (.reg rPr) true .cta⟩ := s01_code hmb
    refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
    have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
    have hsub : t.sub = 0 := by simpa [hk0] using hat.2.2.1
    have hacc : t.acc = [] := by simpa [hk0, accOf] using hat.2.2.2.1
    obtain ⟨a, q, hml, hqp⟩ := sT_tw_bar hp hat
    rw [← hrAd] at hml; rw [← hrPr] at hqp
    obtain ⟨ok, sc', he, ho⟩ := site_mbar_wait_at hck hck hml hqp hf
    obtain rfl := Option.some.inj ho.symm
    have hlt' : twPc tg + 3 < 1907 := of_decide_eq_true hlt
    have hnU : pOk ∉ sT_U := not_mem_of_contains_false hfU
    have hnS : pOk ∉ startRegList := not_mem_of_contains_false hfS
    let t0 := PTX.next (setReg t pOk (.pred ok))
    have hfr : ∀ r ∈ sT_U, ({ PTX.next t0 with pc := twPc tg }).regs r = t.regs r :=
      fun r hr => setReg_regs_ne (fun h => hnU (h ▸ hr))
    have hfr' : ∀ r ∈ sT_U, ({ t0 with pc := twPc tg + 3 }).regs r = t.regs r :=
      fun r hr => setReg_regs_ne (fun h => hnU (h ▸ hr))
    have hfs : ∀ r ∈ startRegList, t0.regs r = t.regs r :=
      fun r hr => setReg_regs_ne (fun h => hnS (h ▸ hr))
    cases ok
    · have htbl : checkCodeTable kernel
          [(twPc tg + 1, ⟨some (pOk, false), .bra (twPc tg + 3) true⟩),
           (twPc tg + 2, ⟨none, .bra (twPc tg) true⟩)] :=
        checkCodeTable_cons (s01_code hb1) (checkCodeTable_cons (s01_code hb2)
          checkCodeTable_nil)
      have hgd : guardHolds t0 (some (pOk, false)) = .ok false := by
        simp [guardHolds, readReg, t0, next_regs, setReg_regs_eq,
          bind, Except.bind, pure, Except.pure]
      have hexec : execPath Assumptions.all L g
          [(twPc tg + 1, ⟨some (pOk, false), .bra (twPc tg + 3) true⟩),
           (twPc tg + 2, ⟨none, .bra (twPc tg) true⟩)] t0 =
          some { PTX.next t0 with pc := twPc tg } :=
        execPath_cons_guard_false (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
          (by simp [t0, PTX.next, setReg, hsub]) (by simp [t0, PTX.next, setReg, hacc]) hgd (by
            have h := execPath_one_bra_taken (L := L) (g := g) (pc := twPc tg + 2) (tgt := twPc tg)
              (gd := none) (u := true) (t := PTX.next t0)
              (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1 (by omega)
              (by simp [guardHolds, pure, Except.pure])
            exact h)
      refine PostS.lands (d' := (⟨.tw tg, v, k⟩ : D)) (by simp [code, succ, he]) htbl
        ⟨_, hexec, ?_, hinv⟩
      exact ⟨by simp [Site.pc], by simp [t0, PTX.next, setReg, hat.2.1],
        by simp [t0, PTX.next, setReg, hsub, hk0], by simp [t0, PTX.next, setReg, hacc, hk0, accOf],
        startRegs_frame hat.2.2.2.2.1 (fun r hr => (hfs r hr)),
        sT_tma_frame hat.2.2.2.2.2 hfr⟩
    · have htbl : checkCodeTable kernel
          [(twPc tg + 1, ⟨some (pOk, false), .bra (twPc tg + 3) true⟩)] :=
        checkCodeTable_cons (s01_code hb1) checkCodeTable_nil
      have hgd : guardHolds t0 (some (pOk, false)) = .ok true := by
        simp [guardHolds, readReg, t0, next_regs, setReg_regs_eq,
          bind, Except.bind, pure, Except.pure]
      have hexec := execPath_one_bra_taken (L := L) (g := g) (pc := twPc tg + 1)
        (tgt := twPc tg + 3)
        (u := true) (t := t0) (by simp [t0, PTX.next, setReg, hat.1, Site.pc]) hat.2.1
        (by omega) hgd
      refine PostS.lands (d' := D.mk' (.te tg 0) v) (by simp [code, succ, he]) htbl
        ⟨_, hexec, ?_, .inl rfl⟩
      exact ⟨by simp [Site.pc, hte], by simp [t0, PTX.next, setReg, hat.2.1],
        by simp [t0, PTX.next, setReg, hsub], by simp [t0, PTX.next, setReg, hacc, accOf],
        startRegs_frame hat.2.2.2.2.1 (fun r hr => (hfs r hr)),
        sT_tma_frame hat.2.2.2.2.2 hfr', fun _ he => absurd rfl he,
        fun _ he => absurd rfl he⟩
  · contradiction

private theorem sT_ta_site {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {v : V} {k : Fin 2}
    {base st : Nat} {off : Int} {tx count : Opnd}
    (hck : kernel.code[(Site.ta tg).pc]? =
      some ⟨none, .mbarArrive base off tx count false true .cta (some st)⟩)
    (hpost : ∀ t e, AtD p L g w ⟨.ta tg, v, 0⟩ t →
      PostS (code p L g w) ⟨.ta tg, v, 0⟩ e (PTX.next (mbarStateDest t (some st)))) :
    SAt (code p L g w) ⟨.ta tg, v, k⟩ := by
  refine sAt_of_post (hcode := hck) rfl rfl fun {t e u} hat hinv hf => ?_
  have hk0 : k = 0 := inv_k0 hinv (by simp [Site.midOk])
  subst hk0
  obtain rfl := sT_arrive_cont hf
  exact hpost t e hat

/-- After `ta tg` the thread resumes at `te tg 1` one instruction later. -/
private theorem sT_ta_here {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {v : V} {st : Nat}
    {t : TState} {e : Event}
    (hat : AtD p L g w ⟨.ta tg, v, 0⟩ t) (hpc : taPc tg + 1 = tePc tg 1)
    (hst : st ∉ sT_U) (hss : st ∉ startRegList) (htg : tg.val ≠ 6) (htg3 : tg.val ≠ 3) :
    PostS (code p L g w) ⟨.ta tg, v, 0⟩ e (PTX.next (mbarStateDest t (some st))) := by
  refine PostS.here (d' := D.mk' (.te tg 1) v) (by simp [code, succ]) ?_ (.inl rfl)
  refine ⟨by simp [PTX.next, mbarStateDest, hat.1, Site.pc, hpc], hat.2.1, hat.2.2.1,
    hat.2.2.2.1, startRegs_frame hat.2.2.2.2.1 fun r hr => ?_,
    sT_tma_frame hat.2.2.2.2.2.1 (fun r hr => ?_), fun h => absurd h htg,
    fun h => absurd h htg3⟩
  · simp only [PTX.next, mbarStateDest]
    exact Function.update_of_ne (fun h => hss (by rw [← h]; exact hr)) _ _
  · simp only [PTX.next, mbarStateDest]
    exact Function.update_of_ne (fun h => hst (by rw [← h]; exact hr)) _ _

/-- After `tc tg 0` the thread resumes at `te tg 2` one instruction later. -/
private theorem sT_tc0_here {p : Params} {L : Launch} {g w : Nat} {tg : Fin 7} {v : V}
    {t : TState} {e : Event}
    (hat : AtD p L g w ⟨.tc tg 0, v, 0⟩ t) (hpc : tcPc tg 0 + 1 = tePc tg 2) :
    PostS (code p L g w) ⟨.tc tg 0, v, 0⟩ e (PTX.next t) := by
  refine PostS.here (d' := D.mk' (.te tg 2) v) (by simp [code, succ]) ?_ (.inl rfl)
  refine ⟨by simp [PTX.next, hat.1, Site.pc, hpc], hat.2.1, hat.2.2.1, hat.2.2.2.1,
    hat.2.2.2.2.1, hat.2.2.2.2.2.1, fun h _ => hat.2.2.2.2.2.2.1 h, fun h _ => ?_⟩
  obtain rfl : tg = 3 := Fin.ext h
  have h1 := (hat.2.2.2.2.2.2.2.2.1.2 (by decide) (by decide)).2.1
  simpa [PTX.next] using h1

private theorem sT_rW : dstRegAt 913 = 7174 ∧ dstRegAt 675 = 7177 ∧ dstRegAt 916 = 7178 ∧
    dstRegAt 371 = 7179 ∧ dstRegAt 374 = 7180 ∧ dstRegAt 907 = 1116 ∧ dstRegAt 912 = 1117 ∧
    dstRegAt 906 = 7 ∧ dstRegAt 538 = 123 ∧ dstRegAt 926 = 1119 ∧ dstRegAt 1140 = 1139 ∧
    dstRegAt 1142 = 2064 ∧ dstRegAt 1354 = 7181 ∧ dstRegAt 1204 = 1141 := by
  decide +kernel

set_option hygiene false in
local macro "sT_fr" : tactic =>
  `(tactic| (simp only [List.map_cons, List.map_nil]; decide +kernel))

set_option hygiene false in
local macro "sT_te_pre" tg:term "," ei:term "," pcv:num "," dl:num "," pe:num : tactic =>
  `(tactic| (
    refine sT_te_site fun t inst ld hat => ?_
    rw [show dstRegAt (tePc $tg $ei) = $dl by decide +kernel,
      show dst1RegAt (tePc $tg $ei) = $pe by decide +kernel]
    obtain ⟨hpc, hft, hsub, hacc, hst, htma, h6, h3⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = $pcv := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    have hT := htma.1
    simp only [SetupRegs, rSetup_eq] at hT
    have hM := htma.2.1
    simp (config := { decide := true }) only [sT_rW, WarmRegs, RingRegs, ↓reduceIte] at hM
    rw [sT_next_set2 rfl]))

set_option hygiene false in
local macro "sT_br" d:term "," ht:term "," "[" ps:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic =>
  `(tactic| (
    first
      | have hlb : (laneOf L g == ld) = true := by simpa using hl
      | have hlb : (laneOf L g == ld) = false := by simpa using hl
    refine PostS.lands (d' := $d)
      (by simp [code, succ, hl, teElected, teNext, groupEnd]) $ht ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [$ps,*, List.append]
      pcc_loader [hlb, hS, hT, hM]))

set_option hygiene false in
local macro "sT_h6" : tactic =>
  `(tactic| first
    | exact fun h => absurd h (by decide)
    | exact fun _ _ => (toRegsOver_of_fresh (by sT_fr)).trans (h6 rfl (by decide))
    | exact fun _ => (toRegsOver_of_fresh (by sT_fr)).trans (h6 rfl (by decide))
    | exact fun _ _ => by
        rw [show dstRegAt 1369 = 1143 by decide +kernel]
        simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, shl, r32, i32,
          ge_iff_le, warmRounds])

set_option hygiene false in
local macro "sT_h3" : tactic =>
  `(tactic| first
    | exact fun h => absurd h (by decide)
    | exact fun _ h => absurd rfl h
    | exact fun _ _ => (toRegsOver_of_fresh (by sT_fr)).trans (h3 rfl (by decide))
    | exact fun _ _ => by
        rw [show cpTensorCoordAt (tcPc 3 0) 1 = 1115 by decide +kernel]
        first
          | rfl
          | (simp only [toRegsOver_cons, toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true,
              ↓reduceIte, Option.some.injEq]
             rfl))

set_option hygiene false in
local macro "sT_fin" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_tma_over htma (by sT_fr), ?_, ?_⟩
    · sT_h6
    · sT_h3))

set_option hygiene false in
/-- The landing at a Bias group's copy: the map and the box coordinate registers. -/
local macro "sT_fin_c" pc:term "," r:num "," c0:num "," c1:num : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_tma_over htma (by sT_fr), ?_, ?_,
      ⟨fun h => absurd h (by decide), fun _ _ => ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · sT_h6
    · rw [show cpTensorMapAt $pc = $r by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt $pc 0 = $c0 by decide +kernel]
      first
        | rfl
        | (simp only [toRegsOver_cons, toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq]
           rfl)
    · rw [show cpTensorCoordAt $pc 1 = $c1 by decide +kernel]
      simp (config := { decide := true }) only [↓reduceIte]
      first
        | exact (toRegsOver_of_fresh (by sT_fr)).trans hT.1
        | exact (toRegsOver_of_fresh (by sT_fr)).trans (h3 rfl (by decide))
        | rfl
        | (simp only [toRegsOver_cons, toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq]
           rfl)
    · rw [show cpTensorCoordAt $pc 2 = 7169 by decide +kernel]
      exact (toRegsOver_of_fresh (by sT_fr)).trans hT.2.2.1
    · rw [show cpTensorPolAt $pc = $r + 1 by decide +kernel]
      rfl))

set_option hygiene false in
/-- `sT_fin_c` for the Q groups: the map and the box coordinate registers. -/
local macro "sT_fin_q" pc:term "," r:num "," c0:num "," c1:num : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_tma_over htma (by sT_fr), ?_, ?_,
      ⟨fun _ => ⟨?_, ?_, ?_⟩,
        fun h0 h2 => by first | exact absurd rfl h0 | exact absurd rfl h2⟩, ?_⟩
    · sT_h6
    · rw [show cpTensorMapAt $pc = $r by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt $pc 0 = $c0 by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt $pc 1 = $c1 by decide +kernel]
      first
        | rfl
        | exact (toRegsOver_of_fresh (by sT_fr)).trans hT.1
        | (simp only [toRegsOver_cons, toRegsOver_nil, Nat.reduceBEq, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq]
           rfl)
    · rw [show cpTensorCoordAt $pc 2 = 7169 by decide +kernel]
      exact (toRegsOver_of_fresh (by sT_fr)).trans hT.2.2.1
    · rw [show cpTensorPolAt $pc = $r + 1 by decide +kernel]
      rfl))

set_option hygiene false in
local macro "sT_fin_x" lhs:term "," r:num : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr), sT_tma_over htma (by sT_fr), ?_⟩
    rw [show $lhs = $r by decide +kernel]
    rfl))

set_option hygiene false in
local macro "sT_fin_sw" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
      (sT_mid_over htma (by sT_fr)).1, (sT_mid_over htma (by sT_fr)).2, ?_⟩
    simp only [$ts,*]
    try and_intros
    all_goals rfl))


set_option hygiene false in
local macro "sT_plain_pre" pcv:num : tactic =>
  `(tactic| (
    obtain ⟨hpc, hft, hsub, hacc, hst, htma, -⟩ := hat
    rcases t with ⟨pc, regs, cf, sub, acc, fault⟩
    replace hpc : pc = $pcv := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    have hT := htma.1
    simp only [SetupRegs, rSetup_eq] at hT
    have hM := htma.2.1
    simp (config := { decide := true }) only [sT_rW, WarmRegs, RingRegs, ↓reduceIte] at hM
    rw [show PTX.next (⟨$pcv, regs, cf, 0, [], none⟩ : TState) =
      ⟨$pcv + 1, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]))

set_option hygiene false in
local macro "sT_br0" d:term "," ht:term "," "[" ps:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic =>
  `(tactic| (
    refine PostS.lands (d' := $d) (by simp [code, succ, groupEnd]) $ht ?_
    apply Exists.intro; refine ⟨?_, ?_, .inl rfl⟩
    · dsimp only [$ps,*, List.append]
      pcc_loader [hS, hT, hM]))
theorem sT_te00 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 0 0, v, k⟩ := by
  sT_te_pre 0, 0, 682, 1891, 140
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_141_ok
        Paths1.path_entry_142_ok),
      [Paths1.path_entry_141, Paths1.path_entry_142]
    sT_fin_x mbarTxAt (taPc 0), 1892
  · sT_br D.mk' (.te 0 1) v,
      Paths1.path_entry_141_ok,
      [Paths1.path_entry_141]
    sT_fin

theorem sT_te01 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 0 1, v, k⟩ := by
  sT_te_pre 0, 1, 687, 1893, 142
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 0 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_143_ok
        Paths1.path_entry_144_ok),
      [Paths1.path_entry_143, Paths1.path_entry_144]
    sT_fin_q (tcPc 0 0), 7580, 1894, 1087
  · sT_br D.mk' (.te 0 2) v,
      Paths1.path_entry_143_ok,
      [Paths1.path_entry_143]
    sT_fin

theorem sT_te02 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 0 2, v, k⟩ := by
  sT_te_pre 0, 2, 694, 1895, 144
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 0 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_145_ok
        Paths1.path_entry_146_ok),
      [Paths1.path_entry_145, Paths1.path_entry_146]
    sT_fin_q (tcPc 0 1), 7582, 1896, 1087
  · sT_br D.mk' (.tw 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_145_ok
        Paths1.path_entry_147_ok),
      [Paths1.path_entry_145, Paths1.path_entry_147]
    sT_fin_sw [show cpTensorBarAt (tcPc 1 0) = 1114 by decide +kernel,
      show mbarAddrAt (twPc 1) = 1897 by decide +kernel,
      show mbarParAt (twPc 1) = 1898 by decide +kernel]

theorem sT_te10 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 1 0, v, k⟩ := by
  sT_te_pre 1, 0, 707, 1899, 146
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_150_ok
        Paths1.path_entry_151_ok),
      [Paths1.path_entry_150, Paths1.path_entry_151]
    sT_fin_x mbarTxAt (taPc 1), 1900
  · sT_br D.mk' (.te 1 1) v,
      Paths1.path_entry_150_ok,
      [Paths1.path_entry_150]
    sT_fin

theorem sT_te11 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 1 1, v, k⟩ := by
  sT_te_pre 1, 1, 712, 1901, 148
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 1 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_152_ok
        Paths1.path_entry_153_ok),
      [Paths1.path_entry_152, Paths1.path_entry_153]
    sT_fin_c (tcPc 1 0), 7585, 1903, 1087
  · sT_br D.mk' (.te 1 2) v,
      Paths1.path_entry_152_ok,
      [Paths1.path_entry_152]
    sT_fin

theorem sT_te12 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 1 2, v, k⟩ := by
  sT_te_pre 1, 2, 720, 1904, 150
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 1 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_154_ok
        Paths1.path_entry_155_ok),
      [Paths1.path_entry_154, Paths1.path_entry_155]
    sT_fin_c (tcPc 1 1), 7587, 1906, 1087
  · sT_br D.mk' (.tw 2) v,
      (Step.checkCodeTable_append Paths1.path_entry_154_ok
        Paths1.path_entry_156_ok),
      [Paths1.path_entry_154, Paths1.path_entry_156]
    sT_fin_sw [show mbarAddrAt (twPc 2) = 1907 by decide +kernel,
      show mbarParAt (twPc 2) = 1908 by decide +kernel]

theorem sT_te20 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 2 0, v, k⟩ := by
  sT_te_pre 2, 0, 733, 1909, 152
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 2) v,
      (Step.checkCodeTable_append Paths1.path_entry_159_ok
        Paths1.path_entry_160_ok),
      [Paths1.path_entry_159, Paths1.path_entry_160]
    sT_fin_x mbarTxAt (taPc 2), 1910
  · sT_br D.mk' (.te 2 1) v,
      Paths1.path_entry_159_ok,
      [Paths1.path_entry_159]
    sT_fin

theorem sT_te21 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 2 1, v, k⟩ := by
  sT_te_pre 2, 1, 738, 1911, 154
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 2 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_161_ok
        Paths1.path_entry_162_ok),
      [Paths1.path_entry_161, Paths1.path_entry_162]
    sT_fin_q (tcPc 2 0), 7590, 1913, 1912
  · sT_br D.mk' (.te 2 2) v,
      Paths1.path_entry_161_ok,
      [Paths1.path_entry_161]
    sT_fin

theorem sT_te22 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 2 2, v, k⟩ := by
  sT_te_pre 2, 2, 746, 1914, 156
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 2 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_163_ok
        Paths1.path_entry_164_ok),
      [Paths1.path_entry_163, Paths1.path_entry_164]
    sT_fin_q (tcPc 2 1), 7592, 1916, 1915
  · sT_br D.mk' (.tw 3) v,
      (Step.checkCodeTable_append Paths1.path_entry_163_ok
        Paths1.path_entry_165_ok),
      [Paths1.path_entry_163, Paths1.path_entry_165]
    sT_fin_sw [show mbarAddrAt (twPc 3) = 1917 by decide +kernel,
      show mbarParAt (twPc 3) = 1918 by decide +kernel]

theorem sT_te30 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 3 0, v, k⟩ := by
  sT_te_pre 3, 0, 759, 1919, 158
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 3) v,
      (Step.checkCodeTable_append Paths1.path_entry_168_ok
        Paths1.path_entry_169_ok),
      [Paths1.path_entry_168, Paths1.path_entry_169]
    sT_fin_x mbarTxAt (taPc 3), 1920
  · sT_br D.mk' (.te 3 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_168_ok
        Paths1.path_entry_170_ok),
      [Paths1.path_entry_168, Paths1.path_entry_170]
    sT_fin

theorem sT_te31 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 3 1, v, k⟩ := by
  sT_te_pre 3, 1, 765, 1921, 160
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 3 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_171_ok
        Paths1.path_entry_172_ok),
      [Paths1.path_entry_171, Paths1.path_entry_172]
    sT_fin_c (tcPc 3 0), 7595, 1922, 1115
  · sT_br D.mk' (.te 3 2) v,
      Paths1.path_entry_171_ok,
      [Paths1.path_entry_171]
    sT_fin

theorem sT_te40 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 4 0, v, k⟩ := by
  sT_te_pre 4, 0, 1149, 2040, 186
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 4) v,
      (Step.checkCodeTable_append Paths1.path_entry_252_ok
        Paths1.path_entry_253_ok),
      [Paths1.path_entry_252, Paths1.path_entry_253]
    sT_fin_x mbarTxAt (taPc 4), 2041
  · sT_br D.mk' (.te 4 1) v,
      Paths1.path_entry_252_ok,
      [Paths1.path_entry_252]
    sT_fin

theorem sT_te41 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 4 1, v, k⟩ := by
  sT_te_pre 4, 1, 1154, 2042, 188
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 4 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_254_ok
        Paths1.path_entry_255_ok),
      [Paths1.path_entry_254, Paths1.path_entry_255]
    sT_fin_c (tcPc 4 0), 7699, 2046, 1087
  · sT_br D.mk' (.te 4 2) v,
      Paths1.path_entry_254_ok,
      [Paths1.path_entry_254]
    sT_fin

theorem sT_te42 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 4 2, v, k⟩ := by
  sT_te_pre 4, 2, 1164, 2047, 190
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 4 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_256_ok
        Paths1.path_entry_257_ok),
      [Paths1.path_entry_256, Paths1.path_entry_257]
    sT_fin_c (tcPc 4 1), 7701, 2051, 1087
  · sT_br D.mk' (.tw 5) v,
      (Step.checkCodeTable_append Paths1.path_entry_256_ok
        Paths1.path_entry_258_ok),
      [Paths1.path_entry_256, Paths1.path_entry_258]
    sT_fin_sw [show mbarAddrAt (twPc 5) = 2052 by decide +kernel]

theorem sT_te50 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 5 0, v, k⟩ := by
  sT_te_pre 5, 0, 1178, 2053, 192
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 5) v,
      (Step.checkCodeTable_append Paths1.path_entry_261_ok
        Paths1.path_entry_262_ok),
      [Paths1.path_entry_261, Paths1.path_entry_262]
    sT_fin_x mbarTxAt (taPc 5), 2054
  · sT_br D.mk' (.te 5 1) v,
      Paths1.path_entry_261_ok,
      [Paths1.path_entry_261]
    sT_fin

theorem sT_te51 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 5 1, v, k⟩ := by
  sT_te_pre 5, 1, 1183, 2055, 194
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 5 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_263_ok
        Paths1.path_entry_264_ok),
      [Paths1.path_entry_263, Paths1.path_entry_264]
    sT_fin_c (tcPc 5 0), 7704, 2057, 2058
  · sT_br D.mk' (.te 5 2) v,
      Paths1.path_entry_263_ok,
      [Paths1.path_entry_263]
    sT_fin

theorem sT_te60 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 6 0, v, k⟩ := by
  sT_te_pre 6, 0, 1364, 2122, 203
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.ta 6) v,
      (Step.checkCodeTable_append Paths1.path_entry_298_ok
        Paths1.path_entry_299_ok),
      [Paths1.path_entry_298, Paths1.path_entry_299]
    sT_fin_x mbarTxAt (taPc 6), 2123
  · sT_br D.mk' (.te 6 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_298_ok
        Paths1.path_entry_300_ok),
      [Paths1.path_entry_298, Paths1.path_entry_300]
    sT_fin

theorem sT_ta0 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 0, v, k⟩ :=
  sT_ta_site Shard1.code_mbarArrive_0 fun _ _ hat =>
    sT_ta_here hat (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide)

theorem sT_tc00 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 0 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_34 fun _ _ hat => sT_tc0_here hat (by decide)

theorem sT_tc01 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 0 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_35 fun t e hat => ?_
  sT_plain_pre 700
  sT_br0 D.mk' (.tw 1) v,
      Paths1.path_entry_147_ok,
      [Paths1.path_entry_147]
  sT_fin_sw [show cpTensorBarAt (tcPc 1 0) = 1114 by decide +kernel,
      show mbarAddrAt (twPc 1) = 1897 by decide +kernel,
      show mbarParAt (twPc 1) = 1898 by decide +kernel]

theorem sT_ta1 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 1, v, k⟩ :=
  sT_ta_site Shard1.code_mbarArrive_1 fun _ _ hat =>
    sT_ta_here hat (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide)

theorem sT_tc10 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 1 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_36 fun _ _ hat => sT_tc0_here hat (by decide)

theorem sT_tc11 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 1 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_37 fun t e hat => ?_
  sT_plain_pre 727
  sT_br0 D.mk' (.tw 2) v,
      Paths1.path_entry_156_ok,
      [Paths1.path_entry_156]
  sT_fin_sw [show mbarAddrAt (twPc 2) = 1907 by decide +kernel,
      show mbarParAt (twPc 2) = 1908 by decide +kernel]

theorem sT_ta2 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 2, v, k⟩ :=
  sT_ta_site Shard1.code_mbarArrive_2 fun _ _ hat =>
    sT_ta_here hat (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide)

theorem sT_tc20 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 2 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_38 fun _ _ hat => sT_tc0_here hat (by decide)

theorem sT_tc21 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 2 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_39 fun t e hat => ?_
  sT_plain_pre 753
  sT_br0 D.mk' (.tw 3) v,
      Paths1.path_entry_165_ok,
      [Paths1.path_entry_165]
  sT_fin_sw [show mbarAddrAt (twPc 3) = 1917 by decide +kernel,
      show mbarParAt (twPc 3) = 1918 by decide +kernel]

theorem sT_tc30 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 3 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_40 fun _ _ hat => sT_tc0_here hat (by decide)

theorem sT_ta4 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 4, v, k⟩ :=
  sT_ta_site Shard1.code_mbarArrive_4 fun _ _ hat =>
    sT_ta_here hat (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide)

theorem sT_tc40 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 4 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_110 fun _ _ hat => sT_tc0_here hat (by decide)

theorem sT_tc41 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 4 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_111 fun t e hat => ?_
  sT_plain_pre 1173
  sT_br0 D.mk' (.tw 5) v,
      Paths1.path_entry_258_ok,
      [Paths1.path_entry_258]
  sT_fin_sw [show mbarAddrAt (twPc 5) = 2052 by decide +kernel]

theorem sT_ta5 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 5, v, k⟩ :=
  sT_ta_site Shard1.code_mbarArrive_5 fun _ _ hat =>
    sT_ta_here hat (by decide) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide)

theorem sT_tc50 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 5 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_112 fun _ _ hat => sT_tc0_here hat (by decide)

theorem sT_tc60 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 6 0, v, k⟩ :=
  sT_tc_site Shard1.code_bulkCopy_148 fun _ _ hat => sT_tc0_here hat (by decide)


theorem sT_te61 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 6 1, v, k⟩ := by
  sT_te_pre 6, 1, 1370, 2124, 205
  have h1143 := h6 rfl (by decide)
  rw [show dstRegAt 1369 = 1143 by decide +kernel] at h1143
  dsimp only at h1143
  replace hM := And.intro h1143 hM
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 6 0) v,
      (Step.checkCodeTable_append Paths1.path_entry_301_ok
        Paths1.path_entry_302_ok),
      [Paths1.path_entry_301, Paths1.path_entry_302]
    sT_fin_c (tcPc 6 0), 7754, 2125, 1087
  · sT_br D.mk' (.te 6 2) v,
      Paths1.path_entry_301_ok,
      [Paths1.path_entry_301]
    sT_fin

/-! #### Group-end and `ta`-with-path sites -/

/-- `TmaRegsAt` survives a `mbarStateDest` reset of a register outside `sT_U`. -/
private theorem sT_tma_upd {p : Params} {L : Launch} {g w : Nat} {v : V} {tg : Fin 7} {pc : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {st : Nat} (hst : st ∉ sT_U)
    (h : TmaRegsAt p L g w v tg ⟨pc, regs, cf, 0, [], none⟩) :
    TmaRegsAt p L g w v tg ⟨pc, Function.update regs st none, cf, 0, [], none⟩ :=
  sT_tma_frame h fun r hr => Function.update_of_ne (fun h => hst (by rw [← h]; exact hr)) _ _

set_option hygiene false in
local macro "sT_ta_pre" pcv:num "," st:num : tactic =>
  `(tactic| (
    obtain ⟨hpc, hft, hsub, hacc, hst0, htma0, -⟩ := hat
    rcases t with ⟨pc, regs0, cf, sub, acc, fault⟩
    replace hpc : pc = $pcv := hpc
    replace hsub : sub = 0 := hsub
    replace hacc : acc = [] := hacc
    simp only at hft; subst hpc hsub hacc hft
    have hst := sT_start_upd (st := $st) (by decide +kernel) hst0
    have htma := sT_tma_upd (st := $st) (by decide +kernel) htma0
    simp only [PTX.next, mbarStateDest]
    generalize Function.update regs0 $st none = regs at hst htma
    have hS := hst
    simp only [StartRegs, rStart_eq] at hS
    have hT := htma.1
    simp only [SetupRegs, rSetup_eq] at hT
    have hM := htma.2.1
    simp (config := { decide := true }) only [sT_rW, WarmRegs, RingRegs, ↓reduceIte] at hM
    rw [show (⟨$pcv + 1, regs, cf, 0, [], none⟩ : TState) =
      ⟨$pcv + 1, toRegsOver [] regs, cf, 0, [], none⟩ from rfl]))

theorem sT_ta3 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 3, v, k⟩ := by
  refine sT_ta_site Shard1.code_mbarArrive_3 fun t e hat => ?_
  sT_ta_pre 763, 7594
  sT_br0 D.mk' (.te 3 1) v, Paths1.path_entry_170_ok, [Paths1.path_entry_170]
  sT_fin

theorem sT_ta6 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.ta 6, v, k⟩ := by
  refine sT_ta_site Shard1.code_mbarArrive_6 fun t e hat => ?_
  sT_ta_pre 1368, 7753
  sT_br0 D.mk' (.te 6 1) v, Paths1.path_entry_300_ok, [Paths1.path_entry_300]
  sT_fin

/-- Registers of `sT_Uc` other than the TMA parity words `7177`/`7178` and the slot base `1141`. -/
private def sT_Ucx : List Nat := sT_Uc.filter (fun r => r != 7177 && r != 7178 && r != 1141)

private theorem sT_ucx_frame {m : List (Nat × Value)} {regs : Nat → Option Value} {r : Nat}
    (hf : sT_Ucx.all (freshFrom (m.map Prod.fst)) = true) (hr : r ∈ sT_Uc) (h1 : r ≠ 7177)
    (h2 : r ≠ 7178) (h3 : r ≠ 1141) : toRegsOver m regs r = regs r :=
  toRegsOver_of_fresh
    (List.all_eq_true.mp hf r (List.mem_filter.mpr ⟨hr, by simp [h1, h2, h3]⟩))

private theorem sT_setup_ucx {p : Params} {L : Launch} {g : Nat} {v : V} {pc pc' : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {m : List (Nat × Value)}
    (h : SetupRegs p L g v ⟨pc, regs, cf, 0, [], none⟩)
    (hf : sT_Ucx.all (freshFrom (m.map Prod.fst)) = true) :
    SetupRegs p L g v ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ :=
  setupRegs_frame h fun r hr => sT_ucx_frame hf (by simp [sT_Uc, packetFixedRegs, hr])
    (by rintro rfl; simp [setupRegList] at hr) (by rintro rfl; simp [setupRegList] at hr)
    (by rintro rfl; simp [setupRegList] at hr)

/-- Closing `slot .prime true` after TMA group 3. -/
private theorem sT_slotP1 {p : Params} {L : Launch} {g w : Nat} {v : V} {b : BitVec 64}
    {pc pc' : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {m : List (Nat × Value)}
    (h : TmaRegsAt p L g w v 3 ⟨pc, regs, cf, 0, [], none⟩)
    (hf : sT_Ucx.all (freshFrom (m.map Prod.fst)) = true)
    (hb : toRegsOver m regs 7177 = some (w32 b))
    (ha : toRegsOver m regs 1925 = some (w32 (addi (sbW L) 64)))
    (hq : toRegsOver m regs 1926 = some (w32 (i32 1))) :
    SiteRegs p L g w (D.mk' (.slot .prime true) { v with bq0 := b })
      ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ := by
  obtain ⟨hsu, hmid, -⟩ := h
  simp only [show (3 : Fin 7).val < 4 by decide, ↓reduceIte] at hmid
  refine ⟨sT_setup_ucx hsu hf, szReady_frame hmid.2.2 fun j _ =>
      sT_ucx_frame hf (by simp [sT_Uc]) ?_ ?_ ?_,
    (sT_ucx_frame hf (by simp [sT_Uc, packetFixedRegs]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)).trans hmid.1, ?_, ?_, ?_⟩
  · revert j; decide +kernel
  · revert j; decide +kernel
  · revert j; decide +kernel
  · rw [show dstRegAt 675 = 7177 by decide +kernel]; exact hb
  · rw [show mbarAddrAt (slotPc 1) = 1925 by decide +kernel]; exact ha
  · rw [show mbarParAt (slotPc 1) = 1926 by decide +kernel]; exact hq

/-- Closing `slot .warm true` after TMA group 5. -/
private theorem sT_slotW1 {p : Params} {L : Launch} {g w : Nat} {v : V} {b0 b1 : BitVec 64}
    {pc pc' : Nat} {regs : Nat → Option Value} {cf : Option Bool} {m : List (Nat × Value)}
    (h : TmaRegsAt p L g w v 5 ⟨pc, regs, cf, 0, [], none⟩)
    (hf : sT_Ucx.all (freshFrom (m.map Prod.fst)) = true)
    (hb0 : toRegsOver m regs 7177 = some (w32 b0))
    (hb1 : toRegsOver m regs 7178 = some (w32 b1))
    (hs : toRegsOver m regs 1141 = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))))
    (ha : toRegsOver m regs 2063 =
      some (w32 (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56))) :
    SiteRegs p L g w (D.mk' (.slot .warm true) { v with bq0 := b0, bq1 := b1 })
      ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ := by
  obtain ⟨hsu, hmid, -⟩ := h
  simp only [show ¬ (5 : Fin 7).val < 4 by decide, show (5 : Fin 7).val < 6 by decide,
    ↓reduceIte] at hmid
  obtain ⟨⟨h913, -, -, ⟨hsl, hpa⟩, h907, h912, h906, h538, h926⟩, h1140, h1142, hsz⟩ := hmid
  have hx : ∀ r, r ∈ packetFixedRegs → r ≠ 7177 → r ≠ 7178 → r ≠ 1141 →
      toRegsOver m regs r = regs r :=
    fun r hr h1 h2 h3 => sT_ucx_frame hf (by simp [sT_Uc, hr]) h1 h2 h3
  refine ⟨sT_setup_ucx hsu hf,
    ⟨(hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h913,
      by rw [show dstRegAt 675 = 7177 by decide +kernel]; exact hb0,
      by rw [show dstRegAt 916 = 7178 by decide +kernel]; exact hb1,
      ⟨(hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans hsl,
        (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans hpa⟩,
      (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h907,
      (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h912,
      (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h906,
      (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h538,
      (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h926⟩,
    szReady_frame hsz fun j _ => sT_ucx_frame hf (by simp [sT_Uc]) ?_ ?_ ?_,
    (hx _ (by simp [packetFixedRegs]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h1140,
    by rw [show dstRegAt 1204 = 1141 by decide +kernel]; exact hs,
    by rw [show mbarAddrAt (slotPc 3) = 2063 by decide +kernel]; exact ha,
    by rw [show mbarParAt (slotPc 3) = dstRegAt 1142 by decide +kernel]
       exact (sT_ucx_frame hf (by simp [sT_Uc]) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)).trans h1142⟩
  · revert j; decide +kernel
  · revert j; decide +kernel
  · revert j; decide +kernel

private def sT_Ux : List Nat := sT_U.filter (fun r => r != 7177 && r != 7178)

/-- `TmaRegsAt` for group 3 after the group-end reset of the TMA parity word `bq0`. -/
private theorem sT_tma3_bq {p : Params} {L : Launch} {g w : Nat} {v : V} {b : BitVec 64}
    {pc pc' : Nat}
    {regs : Nat → Option Value} {cf : Option Bool} {m : List (Nat × Value)}
    (h : TmaRegsAt p L g w v 3 ⟨pc, regs, cf, 0, [], none⟩)
    (hf : sT_Ux.all (freshFrom (m.map Prod.fst)) = true)
    (hb : toRegsOver m regs 7177 = some (w32 b)) :
    TmaRegsAt p L g w { v with bq0 := b } 3 ⟨pc', toRegsOver m regs, cf, 0, [], none⟩ := by
  have hx : ∀ r, r ∈ sT_U → r ≠ 7177 → r ≠ 7178 → toRegsOver m regs r = regs r :=
    fun r hr h1 h2 =>
      toRegsOver_of_fresh (List.all_eq_true.mp hf r (List.mem_filter.mpr ⟨hr, by simp [h1, h2]⟩))
  obtain ⟨hsu, hmid, hgrp⟩ := h
  simp only [show (3 : Fin 7).val < 4 by decide, ↓reduceIte] at hmid ⊢
  refine ⟨setupRegs_frame hsu fun r hr => hx r (by simp [sT_U, packetFixedRegs, hr])
      (by rintro rfl; simp [setupRegList] at hr) (by rintro rfl; simp [setupRegList] at hr),
    ⟨(hx _ (by simp [sT_U, packetFixedRegs]) (by decide +kernel) (by decide +kernel)).trans
      hmid.1, by rw [show dstRegAt 675 = 7177 by decide +kernel]; exact hb,
      szReady_frame hmid.2.2 fun j _ => hx _ (by simp [sT_U]) ?_ ?_⟩,
    (hx _ (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans hgrp.1,
    (hx _ (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans hgrp.2⟩
  · revert j; decide +kernel
  · revert j; decide +kernel

set_option hygiene false in
local macro "sT_fin_p1" : tactic =>
  `(tactic| exact ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
    sT_slotP1 htma (by sT_fr) (by first | rfl | exact hM.2.1) rfl rfl⟩)

theorem sT_te32 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 3 2, v, k⟩ := by
  sT_te_pre 3, 2, 772, 1923, 162
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 3 1) { v with bq0 := i32 0 },
      (Step.checkCodeTable_append Paths1.path_entry_173_ok
        Paths1.path_entry_174_ok),
      [Paths1.path_entry_173, Paths1.path_entry_174]
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
      sT_tma3_bq htma (by sT_fr) rfl, fun h => absurd h (by decide), ?_,
      ⟨fun h => absurd h (by decide), fun _ _ => ⟨?_, ?_, ?_⟩⟩, ?_⟩
    · rw [show cpTensorMapAt (tcPc 3 1) = 7597 by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt (tcPc 3 1) 0 = 1924 by decide +kernel]
      rfl
    · rw [show cpTensorCoordAt (tcPc 3 1) 1 = 1115 by decide +kernel]
      simp (config := { decide := true }) only [↓reduceIte]
      exact (toRegsOver_of_fresh (by sT_fr)).trans (h3 rfl (by decide))
    · rw [show cpTensorCoordAt (tcPc 3 1) 2 = 7169 by decide +kernel]
      exact (toRegsOver_of_fresh (by sT_fr)).trans hT.2.2.1
    · rw [show cpTensorPolAt (tcPc 3 1) = 7598 by decide +kernel]
      rfl
  · sT_br D.mk' (.slot .prime true) { v with bq0 := i32 0 },
      (Step.checkCodeTable_append Paths1.path_entry_173_ok
        Paths1.path_entry_175_ok),
      [Paths1.path_entry_173, Paths1.path_entry_175]
    sT_fin_p1

theorem sT_tc31 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 3 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_41 fun t e hat => ?_
  sT_plain_pre 779
  sT_br0 D.mk' (.slot .prime true) { v with bq0 := v.bq0 },
      Paths1.path_entry_175_ok,
      [Paths1.path_entry_175]
  sT_fin_p1

private theorem sT_e1 (sb : Nat) (s : BitVec 64) : truncBits 32 (truncBits 32 (BitVec.ofNat 64 sb) +
    truncBits 32 (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 3)).toNat then 0 else
      truncBits 32 (truncBits 32 s <<< (truncBits 32 (BitVec.ofInt 64 3)).toNat))) =
    add32 (BitVec.ofNat 64 sb) (shl s 3) := rfl

/-- The TMA parity flip at the end of group 5. -/
private abbrev sT_flip (v : V) : V :=
  { v with bq0 := groupEnd.xori v.bq0 1, bq1 := groupEnd.xori v.bq1 1 }

set_option hygiene false in
local macro "sT_fin_w1" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, sT_start_over hst (by sT_fr),
      sT_slotW1 (b0 := groupEnd.xori v.bq0 1) (b1 := groupEnd.xori v.bq1 1) htma (by sT_fr)
        ?_ ?_ ?_ ?_⟩
    · simp [toRegsOver, groupEnd.xori]; rfl
    · simp [toRegsOver, groupEnd.xori]; rfl
    · simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    · simp only [toRegsOver, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, sT_e1]
      simp only [addi, r32, truncBits_idem]))

theorem sT_te52 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.te 5 2, v, k⟩ := by
  sT_te_pre 5, 2, 1192, 2059, 196
  by_cases hl : laneOf L g = ld
  · sT_br D.mk' (.tc 5 1) v,
      (Step.checkCodeTable_append Paths1.path_entry_265_ok
        Paths1.path_entry_266_ok),
      [Paths1.path_entry_265, Paths1.path_entry_266]
    sT_fin_c (tcPc 5 1), 7706, 2061, 2062
  · sT_br D.mk' (.slot .warm true) (sT_flip v),
      (Step.checkCodeTable_append (Step.checkCodeTable_append Paths1.path_entry_265_ok
        Paths1.path_entry_267_ok) Paths1.path_entry_268_ok),
      [Paths1.path_entry_265, Paths1.path_entry_267, Paths1.path_entry_268]
    sT_fin_w1

theorem sT_tc51 {p : Params} {L : Launch} {g w : Nat} {v : V} {k : Fin 2} :
    SAt (code p L g w) ⟨.tc 5 1, v, k⟩ := by
  refine sT_tc_site Shard1.code_bulkCopy_113 fun t e hat => ?_
  sT_plain_pre 1200
  sT_br0 D.mk' (.slot .warm true) (sT_flip v),
      (Step.checkCodeTable_append Paths1.path_entry_267_ok Paths1.path_entry_268_ok),
      [Paths1.path_entry_267, Paths1.path_entry_268]
  sT_fin_w1

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
