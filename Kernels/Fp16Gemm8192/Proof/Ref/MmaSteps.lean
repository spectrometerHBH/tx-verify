-- SPDX-License-Identifier: Apache-2.0
module
public import Kernels.Fp16Gemm8192.Proof.Ref.MmaSteps_Base
public import Kernels.Fp16Gemm8192.Proof.Ref.MmaSteps_Simple
public import Kernels.Fp16Gemm8192.Proof.Ref.MmaSteps_step_commit

public import Kernels.Fp16Gemm8192.Proof.Ref.MmaSteps_ClcSteps
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Cert.Sites
import Kernels.Fp16Gemm8192.Proof.Cert.SiteAliases

public section

/-! # The MMA warps' events

The election, the CLC response (poll, read, queries, fence, acknowledgement), the
accumulator poll and commit, and the K loop of thirty-two trips over four slots (each slot
polls its full barrier, issues four MMAs and commits to its empty barrier). Each event
continues at the next instruction; the local code between events is evaluated by segments. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Mma
open PTX PTX.Proof PTX.Flow
noncomputable section
set_option maxRecDepth 100000

set_option maxRecDepth 100000
/-- A poll of slot `s`'s full barrier: a failed poll returns to it, a successful one reaches
the slot's first MMA. -/
theorem step_full {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {base par : Nat} (hpre : Pre P L mem0) (s : Fin 4) (hs : d.site = .full s)
    (hi : Inv d) (h : At t d.site.pc (facts L g d))
    (hf : Fires d.site.pc
      (eventTmpl Prod L g t (.mbarWait (slotPred s) base 0 (.reg par) true .cta)) e (some u)) :
    mma_cont L g d e u := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  simp only at hs h hf hi ⊢
  subst hs
  rw [← h.1] at hf
  obtain ⟨mb, parity, ok, sc, rfl, rfl⟩ := fires_wait hf
  have h1 := At.set (r := slotPred s) (v := .pred ok) h (facts_ne (slotPred_not_live s))
  right
  cases ok with
  | false =>
    obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g 2
        (PTX.next (setReg t (slotPred s) (.pred false))) = some t' ∧
        At t' (Site.full s).pc (facts L g ⟨.full s, w, q, fp, ap, cp, resp, x⟩) := by
      fin_cases s
      all_goals mseg h1 hpre
    exact ⟨⟨.full s, w, q, fp, ap, cp, resp, x⟩, t', by simp [next], run_rtg hr, ht',
      ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, hi.x⟩⟩
  | true =>
    obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g 4
        (PTX.next (setReg t (slotPred s) (.pred true))) = some t' ∧
        At t' (Site.mma s 0).pc (facts L g ⟨.mma s 0, w, q, fp, ap, cp, resp, x⟩) := by
      fin_cases s
      · rcases Nat.eq_zero_or_pos q with hq | hq
        · subst hq
          mseg h1 hpre [accumulates]
        · have hq' : q ≠ 0 := by omega
          mseg h1 hpre [accumulates, hq']
      · mseg h1 hpre
      · mseg h1 hpre
      · mseg h1 hpre
    exact ⟨⟨.mma s 0, w, q, fp, ap, cp, resp, x⟩, t', by simp [next], run_rtg hr, ht',
      ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, hi.x⟩⟩

set_option maxRecDepth 100000
/-- An MMA issue continues at the next instruction; the local code to the slot's next MMA
(or its commit) is evaluated. -/
theorem step_mma {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (s j : Fin 4) (hs : d.site = .mma s j)
    (hi : Inv d) (h : At t d.site.pc (facts L g d))
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    mma_cont L g d e u := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain ⟨ad, bd, en, hc'⟩ := code_mma s j
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have hu : u = PTX.next t := fires_tcMma (by decide) hf
  subst hu
  have h1 := At.next h
  right
  obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g (mmaGap s j) (PTX.next t) = some t' ∧
      At t' (mmaNext s j).pc (facts L g ⟨mmaNext s j, w, q, fp, ap, cp, resp, x⟩) := by
    fin_cases s <;> fin_cases j <;> mseg h1 hpre [mmaNext_ne_full]
  exact ⟨⟨mmaNext s j, w, q, fp, ap, cp, resp, x⟩, t', next_mma s j w q fp ap cp resp x L g e,
    run_rtg hr, ht',
    ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, hi.x⟩⟩

set_option maxRecDepth 100000
/-- The accumulator commit: with no claimed CTA the code leaves for the exit; otherwise it
flips the phases and returns to the CLC poll (through the claimed-CTA branch). -/
theorem step_accCommit {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} (hpre : Pre P L mem0) (hs : d.site = .accCommit) (hi : Inv d)
    (h : At t d.site.pc (facts L g d))
    (hf : Fires d.site.pc (eventTmpl Prod L g t
      (.tcCommit .two 872 0 (some (.reg 45)))) e (some u)) :
    mma_cont L g d e u := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  simp only at hs h hf hi ⊢
  subst hs
  have hu : u = PTX.next t := fires_tcCommit hf
  subst hu
  have h1 := At.next h
  have hw : w = 8 ∨ w = 9 := hi.w
  have hap : ap < 2 := hi.ap
  have hcp : cp < 2 := hi.cp
  have hx32 : x < 2 ^ 32 := hi.x
  right
  by_cases hx : x = Loader.none32
  · subst hx
    obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g 5 (PTX.next t) = some t' ∧
        At t' Site.exitArrive.pc
          (facts L g ⟨.exitArrive, w, q, fp, ap, cp, resp, Loader.none32⟩) := by
      rcases hw with rfl | rfl
      all_goals mseg h1 hpre [flip_mma ap hap, flip_mma cp hcp]
    exact ⟨⟨.exitArrive, w, q, fp, ap, cp, resp, Loader.none32⟩, t', by simp [next], run_rtg hr,
      ht', ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, hi.x⟩⟩
  · obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel Prod L g 3 (PTX.next t) = some t1 ∧
        At t1 Flow.bra_615 (factsX L g Flow.bra_615 ⟨.accCommit, w, q, fp, 1 - ap, 1 - cp, resp, x⟩
          [(41, .pred (decide (x = Loader.none32)))]) := by
      mseg h1 hpre [flip_mma ap hap, flip_mma cp hcp]
    obtain ⟨t2, hr2, ht2⟩ := run_bra (K := kernel) (A := Prod) (L := L) (g := g)
      Flow.code_615 (decide (x = Loader.none32)) ht1 (holds_mem ht1.2.2.2.2 List.mem_cons_self)
      (prod_localRule_bra L g _ _ _)
    rw [show decide (x = Loader.none32) = false by simp [hx]] at ht2
    simp only [Bool.false_eq_true, ↓reduceIte] at ht2
    obtain ⟨t3, hr3, ht3⟩ : ∃ t3, run kernel Prod L g 4 t2 = some t3 ∧
        At t3 Site.clcWait.pc (facts L g ⟨.clcWait, w, q, fp, 1 - ap, 1 - cp, resp, x⟩) := by
      mseg ht2 hpre
    refine ⟨⟨.clcWait, w, q, fp, 1 - ap, 1 - cp, resp, x⟩, t3, ?_,
      run_rtg (run_comp hr1 (run_comp hr2 hr3)), ht3,
      ⟨hi.w, hi.q, hi.q4, hi.fp, show 1 - ap < 2 by omega, show 1 - cp < 2 by omega, hi.x⟩⟩
    simp [next, hx]

set_option maxRecDepth 100000
/-- The election: the leader lane computes the descriptors and reaches the CLC poll; the other
lanes leave for the exit. -/
theorem step_elect {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .elect)
    (hi : Inv d) (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    mma_cont L g d e u := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_elect_3)
  obtain ⟨mk, inst, leader, rfl, rfl⟩ := fires_elect hf
  have hw : w = 8 ∨ w = 9 := hi.w
  have h1 := At.set (r := 1000) (v := .pred (laneOf L g == leader)) h
    (facts_ne (show 1000 ∉ Ref.refLive Site.elect.pc by table_decide))
  right
  cases hb : (laneOf L g == leader)
  · -- not the leader: the guarded move is skipped, the test branches to the exit
    rw [hb] at h1
    have hne : ¬ laneOf L g = leader := by simpa using hb
    obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g 4
        (PTX.next (setReg t 1000 (.pred false))) = some t' ∧
        At t' Site.exitArrive.pc (facts L g ⟨.exitArrive, w, q, fp, ap, cp, resp, x⟩) := by
      rcases hw with rfl | rfl
      all_goals mseg h1 hpre
    refine ⟨⟨.exitArrive, w, q, fp, ap, cp, resp, x⟩, t', ?_, run_rtg hr, ht',
      ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, hi.x⟩⟩
    simp [next, hne]
  · -- the leader: the descriptors of the MMA operands, then the CLC poll. The values depend on
    -- the warp (`w`) and on the shared base (`L.sharedBase = 1024 * k`, `k < 32`): both are
    -- split, and each fact is then closed by evaluation.
    rw [hb] at h1
    have heq : laneOf L g = leader := by simpa using hb
    have hal := hpre.sharedAlignment
    have hbase := hpre.sharedRange
    unfold sharedBytes at hbase
    obtain ⟨k, hk, hsb⟩ : ∃ k, k < 32 ∧ L.sharedBase = 1024 * k :=
      ⟨L.sharedBase / 1024, by omega, by omega⟩
    obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g 34
        (PTX.next (setReg t 1000 (.pred true))) = some t' ∧
        At t' Site.clcWait.pc (facts L g ⟨.clcWait, w, 0, 0, 1, 0, resp, x⟩) := by
      rcases hw with rfl | rfl
      all_goals
        seg_fp h1 using
          try mma_values
          try simp only [hsb, aDesc, bBase, descC]
          all_goals first
            | table_decide
            | (interval_cases k <;> table_decide)
    refine ⟨⟨.clcWait, w, 0, 0, 1, 0, resp, x⟩, t', ?_, run_rtg hr, ht',
      ⟨hi.w, show 0 < 128 by decide, show 0 % 4 = 0 by decide, show 0 < 2 by decide,
        show 1 < 2 by decide, show 0 < 2 by decide, hi.x⟩⟩
    simp [next, heq]

end
end PTX.Kernels.Fp16Gemm8192.Proof.Mma
