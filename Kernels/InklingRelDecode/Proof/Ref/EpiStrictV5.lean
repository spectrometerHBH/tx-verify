-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.EpiStrictV5Run
public import Kernels.InklingRelDecode.Proof.Lib.Strict5
import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.SiteStep.Tc
import Lemmas.V5.Step.Combinators

public section

/-! # The strict steps of the native epilogue (`Ref/EpiStrictV5.lean`)

Every state of the epilogue machine `machine e L g` (`Ref/Epilogue.lean`) steps strictly
(`Strict5.StepForQP`) under the data facts `TQ L g` of its sites, the fact `LaneR R` of the lane's
states (the floating rules of `EpiFloat L g R`) and the well-formedness `EWf L g` of the events:
the shuffle at 2603 delivers the warp index and the TMEM load at 2607 delivers `.f32` data. The
paths between the sites are the strict runs of `Ref/EpiStrictV5Run.lean`; the entry needs the
zero TMEM base and a data lane (`tidOf L g < 128`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Proof Proof.Epilogue

noncomputable section
set_option linter.constructorNameAsVariable false

/-- The events of the epilogue's window: the shuffle at 2603 delivers the warp index and the
words of the TMEM load at 2607 are `.f32` data. -/
@[expose] def EWf (L : Launch) (g : Nat) (ev : Event) : Prop :=
  (ev.pc = 2603 → ∀ m av bv cv recv ok, ev.kind = .shfl m av bv cv recv ok →
    recv = b32 (tidOf L g / 32)) ∧
  (ev.pc = 2607 → ∀ a vals sh, ev.kind = .tc (.ld a vals sh) → ∀ x ∈ vals, D32 x)

/-- What the strict steps assume of the entry and the lane. -/
structure StrictEnv (e : Entry) (L : Launch) (g : Nat) (R : TState → Prop) : Prop where
  float : EpiFloat L g R
  base : e.base = b32 0
  lane : tidOf L g < 128
  block : L.block % 32 = 0

variable {e : Entry} {L : Launch} {g : Nat} {R : TState → Prop}

/-- The strict step obligation of the epilogue. -/
abbrev SStep (e : Entry) (L : Launch) (g : Nat) (R : TState → Prop) (d : D) : Prop :=
  ∀ ev, Strict5.StepForQP (machine e L g) (TQ L g) (LaneR L g R) (EWf L g) d ev

/-- A strict run from the event's continuation to the successor closes the strict step. -/
private theorem spost {d d' : D} {ev : Event} {u : TState}
    (hn : Control.next e L g d ev = some (some d')) {P : TState → Prop} (hu : P u)
    (hr : SRun L g P (fun t => AtD e L g d' t ∧ Control.Inv e (tidOf L g) d' ∧ TQ L g t)) :
    ∃ d' t', (machine e L g).next d ev = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      (machine e L g).AtD d' t' ∧ (machine e L g).inv d' ∧ TQ L g t' := by
  obtain ⟨t', hl, ha, hi, hq⟩ := hr.tau hu
  exact ⟨d', t', hn, hl, ha, hi, hq⟩

/-- The successor's state is the continuation itself. -/
private theorem shere {d d' : D} {ev : Event} {u : TState}
    (hn : Control.next e L g d ev = some (some d')) (ha : AtD e L g d' u)
    (hi : Control.Inv e (tidOf L g) d') (hq : TQ L g u) :
    ∃ d' t', (machine e L g).next d ev = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' ∧
      (machine e L g).AtD d' t' ∧ (machine e L g).inv d' ∧ TQ L g t' :=
  ⟨d', u, hn, .refl, ha, hi, hq⟩

/-! ## The store gate -/

/-- **The store gate** (pcs 2674 to 2846), strictly, with the data facts of the first store. -/
theorem srun_gate (v : Value) :
    SRun L g (St 2674 (fun r => Keep e L g r ∧ G r)) (fun t =>
      AtD e L g ⟨Control.firstStore e.valid (Control.lead (tidOf L g)), v⟩ t ∧
      Control.Inv e (tidOf L g) ⟨Control.firstStore e.valid (Control.lead (tidOf L g)), v⟩ ∧
      TQ L g t) := by
  refine (run_g1F stable_G).trans ((run_g2F stable_G).trans ((run_g3F stable_G).trans ?_))
  refine srun_lse.trans ((run_g4F stable_GB).trans ?_)
  by_cases hl : (Control.lead (tidOf L g) && e.valid) = true
  · simp only [Bool.and_eq_true] at hl
    obtain ⟨hlead, hval⟩ := hl
    refine SRun.of_imp fun t ⟨hpc, hs, ha, hf, ⟨⟨hk, h1898, h2379, _⟩, h174⟩, ⟨h524, h178, hD⟩,
      hB⟩ => ?_
    simp only [Control.firstStore, hlead, hval, ↓reduceIte]
    obtain ⟨h3, h463, h175, -, -, -, -, -, -, -, -, -, h2023, h1956⟩ := hk
    rw [hlead, hval] at h174
    exact ⟨⟨hpc, hs, ha, hf, ⟨⟨h3, h463⟩, h175, by rw [hlead, hval]; exact h174, h1898, h2023,
      h1956, h2379⟩, hval, hlead⟩, ⟨hval, hlead⟩, TQ.lse hpc ⟨hB, hD⟩⟩
  · have hl' : (Control.lead (tidOf L g) && e.valid) = false := by simpa using hl
    obtain ⟨a, hc, -, -, -⟩ := store_fetch (show storeCheck (Site.pc .lse) rLead = true by
      decide +kernel)
    refine (sskip_one hc fun regs h => ⟨_, h.1.2, by rw [hl']; rfl⟩).trans ?_
    refine (SRun.of_imp fun t ⟨hpc, hs, ha, hf, ⟨⟨hk, h1898, _, _⟩, _⟩, ⟨_, _, hD⟩, _⟩ =>
      (⟨hpc, hs, ha, hf, ⟨⟨hk.1, hk.2.1⟩, hk.2.2.1, h1898, hk.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hk.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, hD⟩ :
        St 2683 (fun r => AddrIn e L g r ∧ D64all r) t)).trans (srun_addr.trans ?_)
    cases hv : e.valid
    · simp only [Control.firstStore, Bool.false_eq_true, ↓reduceIte]
      refine (SRun.of_imp fun t ⟨hpc, hs, ha, hf, ⟨ht, h175, _⟩, hq⟩ =>
        (⟨hpc, hs, ha, hf, ⟨ht, by rw [hv] at h175; exact h175⟩, hq⟩ :
          St (storePc 0) (fun r => SkipRegs e L g r ∧ SQ 0 r) t)).trans
        ((srun_skips 63 0 rfl).mono ?_)
      rintro t ⟨hpc, hs, ha, hf, ⟨ht, -⟩, -⟩
      exact ⟨⟨hpc, hs, ha, hf, ht⟩, trivial, TQ.other (by rw [hpc]; decide)
        (by rw [hpc]; decide) (by rw [hpc]; decide) (by rw [hpc]; decide)
        (by rw [hpc]; decide) (.inr (by rw [hpc]; decide))⟩
    · have hlead : Control.lead (tidOf L g) = false := by simpa [hv] using hl'
      simp only [Control.firstStore, hlead, Bool.false_eq_true, ↓reduceIte]
      exact SRun.of_imp fun t ⟨hpc, hs, ha, hf, hst, hq⟩ =>
        ⟨⟨hpc, hs, ha, hf, hst, hv⟩, hv, TQ.store (j := 0) hpc hq⟩

/-! ## Register writes of the load -/

private theorem setRegs_get : ∀ (t : TState) (ds : List Nat) (vals : List Value)
    (hl : vals.length = ds.length), ds.Nodup → ∀ i (h : i < ds.length),
      (setRegs t ds vals).regs ds[i] = some (vals[i]'(by omega))
  | _, [], _, _, _, _, h => absurd h (by simp)
  | _, _ :: _, [], hl, _, _, _ => by simp at hl
  | t, d :: ds, v :: vs, hl, hn, 0, _ => by
    simp only [List.nodup_cons] at hn
    simp only [setRegs, List.getElem_cons_zero]
    rw [setRegs_regs_of_not_mem _ ds vs d hn.1]
    simp [setReg]
  | t, d :: ds, v :: vs, hl, hn, i + 1, h => by
    simp only [List.nodup_cons] at hn
    simp only [setRegs, List.getElem_cons_succ]
    exact setRegs_get (setReg t d v) ds vs (by simpa using hl) hn.2 i (by simpa using h)

private theorem loaded {t : TState} {ds : List Nat} {vals : List Value}
    (hds : ds = List.range' 1763 64) (hlen : vals.length = ds.length) (hD : ∀ x ∈ vals, D32 x) :
    ∀ i < 64, D32r (setRegs t ds vals).regs (1763 + i) := by
  subst hds
  intro i hi
  have hl : i < (List.range' 1763 64).length := by simpa using hi
  have := setRegs_get t _ vals hlen List.nodup_range' i hl
  rw [List.getElem_range'] at this
  simp only [Nat.one_mul] at this
  exact ⟨_, this, hD _ (List.getElem_mem _)⟩

private theorem setRegs_keep {t : TState} {ds : List Nat} {vals : List Value}
    (hds : ds = List.range' 1763 64) {r : Nat} (hr : r < 1763 ∨ 1827 ≤ r) :
    (setRegs t ds vals).regs r = t.regs r := by
  subst hds
  refine setRegs_regs_of_not_mem _ _ _ _ fun h => ?_
  have := List.mem_range'_1.mp h
  omega

/-! ## The sites -/

private theorem tq_tail {t : TState} (h : 2846 ≤ t.pc) : TQ L g t :=
  TQ.other (by omega) (by omega) (by omega) (by omega) (by omega) (.inr h)

private theorem sstep_wait (E : StrictEnv e L g R) (v : Value) : SStep e L g R ⟨.wait, v⟩ := by
  intro ev t u ins hat _ hc hq _ hf hp
  obtain rfl := Option.some.inj (hc.symm.trans c_wait)
  obtain ⟨mb, q, ok, acq, sc, rfl, rfl⟩ := wait_fires hf
  obtain ⟨hpc, hsub, hacc, hfl, hR⟩ := hat
  obtain ⟨h1915, h524⟩ := hq.1 hpc
  have hst : St (Site.pc .wait + 1) (fun regs => R0 e L g regs ∧ regs rPoll = some (.pred ok))
      (PTX.next (setReg t 2612 (.pred ok))) :=
    ⟨by simp [PTX.next, setReg, hpc, Site.pc], hsub, hacc, hfl,
      ⟨entry_upd hR (by decide +kernel), h1915.upd (by omega), h524.upd (by omega)⟩,
      by rw [rPoll_eq]; simp [PTX.next, setReg]⟩
  cases ok
  · refine spost (d' := ⟨.wait, v⟩) rfl hst ?_
    refine (sbra_one c_poll (by decide) fun t ht => guard_pred ht.2.2.2.2.2 rfl).mono ?_
    rintro t ⟨hpc', hs', ha', hf', ⟨hE', h1', h2'⟩, -⟩
    exact ⟨⟨hpc', hs', ha', hf', hE'⟩, trivial, TQ.wait hpc' ⟨h1', h2'⟩⟩
  · have hrun : SRun L g (St (Site.pc .wait + 1)
        (fun regs => R0 e L g regs ∧ regs rPoll = some (.pred true)))
        (St 2600 (fun regs => R0 e L g regs ∧ Pr regs 178 ∧ D64all regs)) :=
      (sskip_one c_poll fun regs h => ⟨true, h.2, rfl⟩).trans
        ((SRun.of_imp fun t ⟨hpc, hs, ha, hf, h0, _⟩ =>
          (⟨hpc, hs, ha, hf, h0⟩ : St 2567 (R0 e L g) t)).trans (srun_entry E.float))
    cases hsk : e.skip
    · refine spost (d' := ⟨.shfl, v⟩) (by simp [Control.next, hsk]) (u := _)
        (P := fun t => St (Site.pc .wait + 1)
          (fun regs => R0 e L g regs ∧ regs rPoll = some (.pred true)) t ∧ LaneR L g R t)
        ⟨hst, hp⟩ ?_
      refine ((SRun.keepR (hrun.trans ((sskip_one c_skip fun regs h =>
        ⟨false, by rw [← hsk]; exact h.1.1.2.1, rfl⟩).mono fun t ⟨hpc, hs, ha, hf, ⟨hE, h1915,
          h524⟩, h178, _⟩ => (⟨hpc, hs, ha, hf, hE.1, h1915, h524, h178⟩ : St 2601 (fun regs =>
            Keep e L g regs ∧ D32r regs 1915 ∧ D32r regs 524 ∧ Pr regs 178) t)))).trans
        (srun_rcp E.float)).mono ?_
      rintro t ⟨hpc, hs, ha, hf, hk, hfs⟩
      exact ⟨⟨hpc, hs, ha, hf, hk⟩, trivial, TQ.shfl hpc hfs⟩
    · refine spost (d' := ⟨Control.firstStore e.valid (Control.lead (tidOf L g)), v⟩)
        (by simp [Control.next, hsk]) hst (hrun.trans ?_)
      refine (sbra_one c_skip (by decide) fun t ht => guard_pred (b := true) (by
        rw [← hsk]; exact ht.2.2.2.2.1.1.2.1) rfl).trans ?_
      exact (SRun.of_imp fun t ⟨hpc, hs, ha, hf, ⟨hE, _, h524⟩, h178, hD⟩ =>
        (⟨hpc, hs, ha, hf, hE.1, h524, h178, hD⟩ : St 2674 (fun r => Keep e L g r ∧ G r) t)).trans
        (srun_gate v)

private theorem sstep_shfl (E : StrictEnv e L g R) (v : Value) : SStep e L g R ⟨.shfl, v⟩ := by
  intro ev t u ins hat _ hc hq hw hf _
  obtain rfl := Option.some.inj (hc.symm.trans c_shfl)
  obtain ⟨hpc, hsub, hacc, hfl, hk⟩ := hat
  have h464 : t.regs 464 = some (b32 (tidOf L g / 32)) := by
    have := hk.2.2.2.2.1; rwa [rWarp_eq] at this
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) c_shfl c_shfl
    (mv := truncBits 32 (BitVec.ofInt 64 (-1))) (hm := rfl) (hfull := by decide) E.block
    (av := b32 (tidOf L g / 32))
    (ha := by simp [readValue, readReg, h464, pure, Except.pure]) (hbytes := rfl)
    (hb := rfl) (hcv := rfl) hf
  obtain rfl := Option.some.inj hu
  have hrecv : recv = b32 (tidOf L g / 32) := hw.1 rfl _ _ _ _ _ _ rfl
  obtain ⟨h1761, h524, h178⟩ := hq.2.1 hpc
  refine spost (d' := ⟨.load, recv⟩) rfl (P := St 2604 (RecvF e L g))
    ⟨by simp [PTX.next, setReg, hpc, Site.pc], hsub, hacc, hfl,
      keep_upd hk (by decide +kernel), by simp [PTX.next, setReg, hrecv],
      h1761.upd (by omega), h524.upd (by omega), h178.upd (by omega)⟩
    ((srun_tm E.base E.lane).mono ?_)
  rintro t ⟨hpc', hs', ha', hf', ⟨hk', h1828, hfs⟩, h1827⟩
  exact ⟨⟨hpc', hs', ha', hf', hk', by rw [rRecv_eq, hrecv]; exact h1828⟩, trivial,
    TQ.load hpc' ⟨hfs, h1827⟩⟩

private theorem sstep_load (v : Value) : SStep e L g R ⟨.load, v⟩ := by
  intro ev t u ins hat _ hc hq hw hf _
  obtain rfl := Option.some.inj (hc.symm.trans c_load)
  obtain ⟨hpc, hsub, hacc, hfl, hk, -⟩ := hat
  obtain ⟨a, vals, hlen, rfl, rfl⟩ := fires_tcLd (fun s h => by cases h) hf
    (by rw [hpc]; change Assumptions.all.any (·.tcLdWait 2607) = false; decide +kernel)
  have hD : ∀ x ∈ vals, D32 x := hw.2 rfl _ _ _ rfl
  obtain ⟨⟨h1761, h524, h178⟩, -⟩ := hq.2.2.1 hpc
  obtain ⟨hpc', hs', ha', hf'⟩ := setRegs_shape (PTX.next t) _ vals
  have hpc2 := hpc'.trans (show (PTX.next t).pc = 2608 by simp [PTX.next, hpc, Site.pc])
  refine shere rfl ⟨hpc2, hs'.trans hsub, ha'.trans hacc, hf'.trans hfl, ?_⟩ trivial
    (TQ.waitLd hpc2 ⟨⟨?_, ?_, ?_⟩, loaded (by decide +kernel) hlen hD⟩)
  · refine stable_keep _ _ hk fun r hr => setRegs_regs_of_not_mem _ _ _ _ ?_
    revert r
    decide +kernel
  · obtain ⟨x, hx, hd⟩ := h1761
    exact ⟨x, (setRegs_keep (by decide +kernel) (by omega)).trans hx, hd⟩
  · obtain ⟨x, hx, hd⟩ := h524
    exact ⟨x, (setRegs_keep (by decide +kernel) (by omega)).trans hx, hd⟩
  · obtain ⟨x, hx⟩ := h178
    exact ⟨x, (setRegs_keep (by decide +kernel) (by omega)).trans hx⟩

private theorem sstep_waitLd (E : StrictEnv e L g R) (v : Value) :
    SStep e L g R ⟨.waitLd, v⟩ := by
  intro ev t u ins hat _ hc hq _ hf hp
  obtain rfl := Option.some.inj (hc.symm.trans c_waitLd)
  obtain rfl := fires_async_next (op := .tcWaitLd) trivial hf
  obtain ⟨hpc, hsub, hacc, hfl, hk⟩ := hat
  obtain ⟨hfs, hW⟩ := hq.2.2.2.1 hpc
  exact spost (d' := ⟨Control.firstStore e.valid (Control.lead (tidOf L g)), v⟩) rfl
    (P := fun t => St 2609 (Rp e L g 0) t ∧ LaneR L g R t)
    ⟨⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, hk, hfs, hW,
      fun j hj => absurd hj (by omega)⟩, hp⟩ ((srun_norm E.float).trans (srun_gate v))

private theorem sstep_lse (v : Value) : SStep e L g R ⟨.lse, v⟩ := by
  intro ev t u ins hat _ hc hq _ hf _
  obtain ⟨a, hc', hk, hl, -⟩ := store_fetch (show storeCheck (Site.pc .lse) rLead = true by
    decide +kernel)
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨hpc, hsub, hacc, hfl, ⟨ht, h175, -, h1898, h2023, h1956, -⟩, hval, -⟩ := hat
  obtain ⟨-, hD⟩ := hq.2.2.2.2.1 hpc
  have hu : afterStore t a.srcs = { t with pc := t.pc + 1, sub := 0 } := by
    simp [afterStore, hsub, hl]
  rw [hu]
  refine spost (d' := ⟨.store 0, v⟩) rfl (P := St 2683 (fun r => AddrIn e L g r ∧ D64all r))
    ⟨by simp [hpc, Site.pc], rfl, hacc, hfl, ⟨ht, h175, h1898, h2023, h1956⟩, hD⟩
    (srun_addr.mono ?_)
  rintro t ⟨hpc, hs, ha, hf, hst, hsq⟩
  exact ⟨⟨hpc, hs, ha, hf, hst, hval⟩, hval, TQ.store (j := 0) hpc hsq⟩

private theorem sstep_store (j : Fin 64) (v : Value) : SStep e L g R ⟨.store j, v⟩ := by
  intro ev t u ins hat _ hc hq _ hf _
  obtain ⟨a, hc', hk, hl, -⟩ := store_fetch (store_checks j)
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨hpc, hsub, hacc, hfl, ⟨ht, h175, haddr⟩, hval⟩ := hat
  have hsq := hq.2.2.2.2.2 j hpc
  have hu : afterStore t a.srcs = { t with pc := t.pc + 1, sub := 0 } := by
    simp [afterStore, hsub, hl]
  rw [hu]
  by_cases hj : j.val < 63
  · have hs : Control.storeAt (j.val + 1) = .store ⟨j.val + 1, by omega⟩ := by
      simp [Control.storeAt, show j.val + 1 < 64 by omega]
    refine spost (d' := ⟨Control.storeAt (j.val + 1), v⟩) rfl
      (P := St (storePc j + 1) (fun r => StoreRegs e L g (j.val + 1) r ∧ SQ j r))
      ⟨by simp [hpc, Site.pc], rfl, hacc, hfl, ⟨ht, h175, fun k hk => haddr k (by omega)⟩, hsq⟩
      ((srun_gap stable_store j hj).mono ?_)
    rw [hs]
    rintro t ⟨hpc', hs', ha', hf', hst, hsq'⟩
    exact ⟨⟨hpc', hs', ha', hf', hst, hval⟩, hval, TQ.store (j := ⟨j.val + 1, by omega⟩) hpc' hsq'⟩
  · have h63 : j.val = 63 := by omega
    have hs : Control.storeAt (j.val + 1) = .join := by simp [Control.storeAt, h63]
    have hpc' : t.pc + 1 = 2846 := by
      rw [hpc]
      show storePc j + 1 = 2846
      rw [show j = 63 from Fin.ext h63]
      rfl
    refine shere (d' := ⟨Control.storeAt (j.val + 1), v⟩) rfl ?_ ?_ (tq_tail (by
      show 2846 ≤ t.pc + 1; omega))
    · rw [hs]; exact ⟨hpc', rfl, hacc, hfl, ht⟩
    · rw [hs]; trivial

private theorem sstep_join (v : Value) : SStep e L g R ⟨.join, v⟩ := by
  intro ev t u ins hat _ hc _ _ hf _
  obtain rfl := Option.some.inj (hc.symm.trans c_join)
  obtain rfl := fires_async_next (op := .barSync (.imm 1) false) trivial hf
  obtain ⟨hpc, hsub, hacc, hfl, ht⟩ := hat
  have hpc' : (PTX.next t).pc = 2847 := by simp [PTX.next, hpc, Site.pc]
  exact shere (d' := ⟨.setMax, v⟩) rfl ⟨hpc', hsub, hacc, hfl, ht⟩ trivial (tq_tail (by omega))

private theorem sstep_setMax (v : Value) : SStep e L g R ⟨.setMax, v⟩ := by
  intro ev t u ins hat _ hc _ _ hf _
  obtain rfl := Option.some.inj (hc.symm.trans c_setMax)
  rw [tmpl_set_max_reg c_setMax c_setMax (by decide)] at hf
  obtain ⟨_, -, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hsub, hacc, hfl, ht⟩ := hat
  have hpc' : (PTX.next t).pc = 2848 := by simp [PTX.next, hpc, Site.pc]
  exact shere (d' := ⟨.roleWord, v⟩) rfl ⟨hpc', hsub, hacc, hfl, ht⟩ trivial (tq_tail (by omega))

private theorem sstep_roleWord (v : Value) : SStep e L g R ⟨.roleWord, v⟩ := by
  intro ev t u ins hat _ hc _ _ hf _
  obtain ⟨a, hc', hk, hl, -⟩ := ustore_fetch (show ustoreCheck (Site.pc .roleWord) = true by
    decide +kernel)
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨hpc, hsub, hacc, hfl, ht⟩ := hat
  have hu : afterStore t a.srcs = { t with pc := t.pc + 1, sub := 0 } := by
    simp [afterStore, hsub, hl]
  rw [hu]
  have hpc' : t.pc + 1 = 2849 := by simp [hpc, Site.pc]
  exact shere (d' := ⟨.sync1, v⟩) rfl ⟨hpc', rfl, hacc, hfl, ht⟩ trivial
    (tq_tail (by show 2846 ≤ t.pc + 1; omega))

private theorem sstep_sync1 (v : Value) : SStep e L g R ⟨.sync1, v⟩ := by
  intro ev t u ins hat _ hc _ _ hf _
  obtain rfl := Option.some.inj (hc.symm.trans c_sync1)
  obtain rfl := fires_async_next (op := .barSync (.imm 1) false) trivial hf
  obtain ⟨hpc, hsub, hacc, hfl, ht⟩ := hat
  have hpc' : (PTX.next t).pc = 2850 := by simp [PTX.next, hpc, Site.pc]
  exact shere (d' := ⟨.sync0, v⟩) rfl ⟨hpc', hsub, hacc, hfl, ht⟩ trivial (tq_tail (by omega))

/-- From the branch at pc 2852 to the exit. -/
private theorem srun_tail (v : Value) :
    SRun L g (St (Site.pc .dealloc + 1) (TailRegs e L g))
      (fun t => AtD e L g ⟨.exit, v⟩ t ∧ Control.Inv e (tidOf L g) ⟨.exit, v⟩ ∧ TQ L g t) :=
  (sbra_one c_tail (by decide) fun _ _ => rfl).mono fun t ⟨hpc, hs, ha, hf, _⟩ =>
    ⟨⟨hpc, hs, ha, hf, trivial⟩, trivial, tq_tail (by rw [hpc]; decide)⟩

private theorem sstep_sync0 (v : Value) : SStep e L g R ⟨.sync0, v⟩ := by
  intro ev t u ins hat _ hc _ _ hf _
  obtain rfl := Option.some.inj (hc.symm.trans c_sync0)
  obtain rfl := fires_async_next (op := .barSync (.imm 0) true) trivial hf
  obtain ⟨hpc, hsub, hacc, hfl, ht⟩ := hat
  have hpc' : (PTX.next t).pc = 2851 := by simp [PTX.next, hpc, Site.pc]
  by_cases hlow : tidOf L g < 32
  · exact shere (d' := ⟨.dealloc, v⟩) (by rw [next_sync0']; simp [hlow])
      ⟨hpc', hsub, hacc, hfl, ht, hlow⟩ hlow (tq_tail (by omega))
  · refine spost (d' := ⟨.exit, v⟩) (by rw [next_sync0']; simp [hlow])
      (P := St (Site.pc .dealloc) (TailRegs e L g)) ⟨hpc', hsub, hacc, hfl, ht⟩ ?_
    have hc : kernel.code[Site.pc .dealloc]? =
        some ⟨some (rLow, false), .tcDealloc .one (.reg 463) (.imm 512)⟩ := by
      rw [rLow_eq]; exact c_dealloc
    exact (sskip_one hc fun regs h => ⟨false, by rw [h.1, decide_eq_false hlow], rfl⟩).trans
      (srun_tail v)

private theorem sstep_dealloc (v : Value) : SStep e L g R ⟨.dealloc, v⟩ := by
  intro ev t u ins hat _ hc _ _ hf _
  obtain rfl := Option.some.inj (hc.symm.trans c_dealloc)
  obtain rfl := fires_async_next (op := .tcDealloc .one (.reg 463) (.imm 512)) trivial hf
  obtain ⟨hpc, hsub, hacc, hfl, ht, -⟩ := hat
  exact spost (d' := ⟨.exit, v⟩) rfl (P := St (Site.pc .dealloc + 1) (TailRegs e L g))
    ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, ht⟩ (srun_tail v)

private theorem sstep_exit (v : Value) : SStep e L g R ⟨.exit, v⟩ := by
  intro ev t u ins _ _ hc _ _ hf _
  obtain rfl := Option.some.inj (hc.symm.trans c_exit)
  exact absurd hf.2 (by simp)

/-- **Every state of the native epilogue steps strictly.** -/
theorem sstep (E : StrictEnv e L g R) (d : D) : SStep e L g R d := by
  obtain ⟨s, v⟩ := d
  cases s with
  | wait => exact sstep_wait E v
  | shfl => exact sstep_shfl E v
  | load => exact sstep_load v
  | waitLd => exact sstep_waitLd E v
  | lse => exact sstep_lse v
  | store j => exact sstep_store j v
  | join => exact sstep_join v
  | setMax => exact sstep_setMax v
  | roleWord => exact sstep_roleWord v
  | sync1 => exact sstep_sync1 v
  | sync0 => exact sstep_sync0 v
  | dealloc => exact sstep_dealloc v
  | exit => exact sstep_exit v

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
