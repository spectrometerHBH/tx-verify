-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.V5.Machine
import Kernels.InklingRelDecode.Proof.Cert.Shard5
import Kernels.InklingRelDecode.Proof.Cert.Paths5
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.Step.Combinators
import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.Epilogue
public import Kernels.InklingRelDecode.Proof.Ref.EpilogueV5Exec

public section

/-! # The epilogue as a pure-PCC V5 site machine (`Ref/EpilogueV5.lean`)

`machine e L g` is the epilogue of `Ref/Epilogue.lean` as a `.deferred` `SiteMachine` of the
kernel under `Assumptions.all`; `stepAt` proves its step obligation at every state, `atD_init`
is the hand-off from the softmax (pc 2565), `exit_atD` the end at the `ret` (pc 2855).

The local paths between the sites run through the runs of `Ref/EpilogueV5Run.lean` and
`Ref/EpilogueV5Exec.lean`: the floating payload instructions (the packing of the O values, their
normalization, the row-sum test and its reciprocal, the unpacks before the stores) are untracked
steps that fault or keep the tracked registers; the address arithmetic is evaluated. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert PTX.Proof Proof.Epilogue

noncomputable section
set_option linter.constructorNameAsVariable false

/-! ## The sites' instructions -/

theorem c_wait :
    kernel.code[Site.pc .wait]? = some (Decoded.code80[5]'(by decide)) :=
  Cert.Shard5.code_mbarWait_5
theorem c_shfl :
    kernel.code[Site.pc .shfl]? = some (Decoded.code81[11]'(by decide)) :=
  Cert.Shard5.code_shfl_15
theorem c_load :
    kernel.code[Site.pc .load]? = some (Decoded.code81[15]'(by decide)) :=
  Cert.Shard5.code_tc_14
theorem c_waitLd :
    kernel.code[Site.pc .waitLd]? = some (Decoded.code81[16]'(by decide)) :=
  Cert.Shard5.code_tc_15
theorem c_lse :
    kernel.code[Site.pc .lse]? = some (Decoded.code83[26]'(by decide)) :=
  Cert.Shard5.code_store_11
theorem c_join :
    kernel.code[Site.pc .join]? = some (Decoded.code88[30]'(by decide)) :=
  Cert.Shard5.code_bar_44
theorem c_setMax :
    kernel.code[Site.pc .setMax]? = some (Decoded.code88[31]'(by decide)) :=
  Cert.Shard5.code_setMaxReg_9
theorem c_roleWord :
    kernel.code[Site.pc .roleWord]? = some (Decoded.code89[0]'(by decide)) :=
  Cert.Shard5.code_store_76
theorem c_sync1 :
    kernel.code[Site.pc .sync1]? = some (Decoded.code89[1]'(by decide)) :=
  Cert.Shard5.code_bar_45
theorem c_sync0 :
    kernel.code[Site.pc .sync0]? = some (Decoded.code89[2]'(by decide)) :=
  Cert.Shard5.code_bar_46
theorem c_dealloc :
    kernel.code[Site.pc .dealloc]? = some (Decoded.code89[3]'(by decide)) :=
  Cert.Shard5.code_tc_16
theorem c_exit : kernel.code[Site.pc .exit]? = some ⟨none, .ret⟩ :=
  Cert.Shard5.code_exit_0

/-- The poll branch `@!%p bra waitLoop` (pc 2566). -/
theorem c_poll :
    kernel.code[Site.pc .wait + 1]? = some ⟨some (rPoll, true), .bra 2565 true⟩ := by
  rw [rPoll_eq]
  exact codeTable_at Cert.Paths5.path_entry_339_ok (i := 0) rfl

/-- The branch of a skipped row to the store gate (pc 2600). -/
theorem c_skip :
    kernel.code[Site.pc .shfl - 3]? = some ⟨some (rSkip, false), .bra 2674 false⟩ := by
  rw [rSkip_eq]
  exact codeTable_at Cert.Paths5.path_entry_340_ok (i := 33) rfl

/-- The branch over the second TMEM release to the exit (pc 2852). -/
theorem c_tail : kernel.code[Site.pc .dealloc + 1]? = some ⟨none, .bra 2855 true⟩ :=
  codeTable_at Cert.Paths5.path_entry_377_ok (i := 0) rfl

private theorem guardOk_of {d : D} {ins : Instr} (h : kernel.code[Site.pc d.site]? = some ins) :
    guardOk d ins.guard := by
  simp only [guardOk, instrAt, h, Option.getD_some]

/-- An unguarded store with one source. -/
@[expose] def ustoreCheck (pc : Nat) : Bool :=
  match kernel.code[pc]? with
  | some ⟨none, .mem a⟩ => a.kind == MemKind.store && a.srcs.length == 1 && !(Op.mem a).isLocal
  | _ => false

theorem ustore_fetch {p : Nat} (h : ustoreCheck p = true) :
    ∃ a : MemAccess, kernel.code[p]? = some ⟨none, .mem a⟩ ∧ a.kind = .store ∧
      a.srcs.length = 1 ∧ (Op.mem a).isLocal = false := by
  unfold ustoreCheck at h
  split at h
  · rename_i a hc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨kind, len⟩, nl⟩ := h
    exact ⟨a, hc, kind, len, nl⟩
  · cases h

/-! ## Event shapes -/

theorem widen_all (pc : Nat) (m : Tmpl) : widenMbarScope Assumptions.all pc m = m := by
  have h : Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl
  simp [widenMbarScope, h]

theorem wait_fires {L : Launch} {g : Nat} {t u : TState} {pc p base : Nat} {off : Int}
    {par : Opnd} {acq : Bool} {sc : MbarScope} {e : Event}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait p base off par acq sc)) e
      (some u)) :
    ∃ m q ok acq' sc', e = ⟨pc, .wait m q ok acq' sc'⟩ ∧
      u = PTX.next (setReg t p (.pred ok)) := by
  simp only [eventTmpl, widen_all, tmaTmpl] at hf
  rcases hm : mbarLoc L g t base off with f | m
  · simp only [hm, ofExec, bind, Except.bind] at hf; exact absurd hf.2 (by simp)
  rcases hq : readBits L g t 32 par with f | q
  · simp only [hm, hq, ofExec, bind, Except.bind] at hf; exact absurd hf.2 (by simp)
  simp only [hm, hq, ofExec, bind, Except.bind, pure, Except.pure] at hf
  obtain ⟨ok, rfl, hu⟩ := hf
  exact ⟨_, _, ok, _, _, rfl, Option.some.inj hu⟩

/-! ## State helpers -/

private theorem stable_update {S : List Nat} {R : (Nat → Option Value) → Prop} (hS : Stable S R)
    {regs : Nat → Option Value} {r : Nat} {v : Value} (hr : r ∉ S) (h : R regs) :
    R (Function.update regs r (some v)) :=
  hS _ _ h fun k hk => Function.update_of_ne (by rintro rfl; exact hr hk) _ _

theorem setRegs_shape (t : TState) :
    ∀ (rs : List Nat) (vs : List Value), (setRegs t rs vs).pc = t.pc ∧
      (setRegs t rs vs).sub = t.sub ∧ (setRegs t rs vs).acc = t.acc ∧
      (setRegs t rs vs).fault = t.fault
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl, rfl⟩
  | r :: rs, v :: vs => setRegs_shape (setReg t r v) rs vs

private theorem keep_tail {e : Entry} {L : Launch} {g : Nat} {regs : Nat → Option Value}
    (h : Keep e L g regs) : TailRegs e L g regs := ⟨h.1, h.2.1⟩

theorem guard_pred {t : TState} {p : Nat} {b neg : Bool} (h : t.regs p = some (.pred b))
    (hb : (b != neg) = true) : guardHolds t (some (p, neg)) = .ok true := by
  simp [guardHolds, readReg, h, hb, bind, Except.bind, pure, Except.pure]

section Steps
variable {Q : Params} {m : Mem0} {e : Entry} {L : Launch} {g : Nat}

private theorem run_from {P Q : TState → Prop} {u : TState} (hu : P u) (h : Run L g P Q) :
    Run L g (· = u) Q :=
  Run.pre (fun _ ht => by subst ht; exact hu) h

/-! ## The store gate -/

/-- **The store gate** (pcs 2674 to 2846): the LSE store, the first output store, or the end of
the skipped stores of an invalid row. -/
private theorem run_gate (v : Value) :
    Run L g (St 2674 (Keep e L g)) (fun t =>
      AtD e L g ⟨Control.firstStore e.valid (Control.lead (tidOf L g)), v⟩ t ∧
      Control.Inv e (tidOf L g) ⟨Control.firstStore e.valid (Control.lead (tidOf L g)), v⟩) := by
  refine run_g1.toRun.trans (run_g2.toRun.trans (run_g3.toRun.trans ?_))
  refine (havoc_one stable_gate3 (by decide +kernel)).trans (run_g4.toRun.trans ?_)
  by_cases hl : (Control.lead (tidOf L g) && e.valid) = true
  · simp only [Bool.and_eq_true] at hl
    obtain ⟨hlead, hval⟩ := hl
    refine Run.of_imp fun t ⟨hpc, hs, ha, hf, ⟨hk, h1898, h2379, _⟩, h174⟩ => ?_
    simp only [Control.firstStore, hlead, hval, ↓reduceIte]
    obtain ⟨h3, h463, h175, -, -, -, -, -, -, -, -, -, h2023, h1956⟩ := hk
    rw [hlead, hval] at h174
    exact ⟨⟨hpc, hs, ha, hf, ⟨⟨h3, h463⟩, h175, by rw [hlead, hval]; exact h174, h1898, h2023,
      h1956, h2379⟩, hval, hlead⟩, hval, hlead⟩
  · have hl' : (Control.lead (tidOf L g) && e.valid) = false := by simpa using hl
    obtain ⟨a, hc, -, -, -⟩ := store_fetch (show storeCheck (Site.pc .lse) rLead = true by
      decide +kernel)
    refine (skip_one hc fun regs h => ⟨_, h.2, by rw [hl']; rfl⟩).trans ?_
    refine (Run.of_imp fun t ⟨hpc, hs, ha, hf, ⟨hk, h1898, _, _⟩, _⟩ =>
      (⟨hpc, hs, ha, hf, keep_tail hk, hk.2.2.1, h1898, hk.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hk.2.2.2.2.2.2.2.2.2.2.2.2.2⟩ : St 2683 (AddrIn e L g) t)).trans (run_addr.trans ?_)
    cases hv : e.valid
    · simp only [Control.firstStore, Bool.false_eq_true, ↓reduceIte]
      refine (Run.of_imp fun t ⟨hpc, hs, ha, hf, ht, h175, _⟩ =>
        (⟨hpc, hs, ha, hf, ht, by rw [hv] at h175; exact h175⟩ : St (storePc 0) (SkipRegs e L g)
          t)).trans ((run_skips 63 0 rfl).mono ?_)
      rintro t ⟨hpc, hs, ha, hf, ht, -⟩
      exact ⟨⟨hpc, hs, ha, hf, ht⟩, trivial⟩
    · have hlead : Control.lead (tidOf L g) = false := by simpa [hv] using hl'
      simp only [Control.firstStore, hlead, Bool.false_eq_true, ↓reduceIte]
      refine Run.of_imp fun t ⟨hpc, hs, ha, hf, hst⟩ => ⟨⟨hpc, hs, ha, hf, hst, hv⟩, hv⟩

/-! ## The sites -/

private theorem step_wait (v : Value) : (machine e L g).StepAt ⟨.wait, v⟩ := by
  refine Step.stepAt_of_post c_wait rfl (guardOk_of c_wait) ?_
  intro t ev u ha _ hf
  obtain ⟨mb, q, ok, acq, sc, rfl, rfl⟩ := wait_fires hf
  obtain ⟨hpc, hsub, hacc, hfl, hR⟩ := ha
  have hE : EntryRegs e L g (PTX.next (setReg t 2612 (.pred ok))).regs :=
    stable_update stable_entry (by decide +kernel) hR
  have hP : (PTX.next (setReg t 2612 (.pred ok))).regs rPoll = some (.pred ok) := by
    rw [rPoll_eq]; simp [PTX.next, setReg]
  have hst : St (Site.pc .wait + 1) (fun regs => EntryRegs e L g regs ∧
      regs rPoll = some (.pred ok)) (PTX.next (setReg t 2612 (.pred ok))) :=
    ⟨by simp [PTX.next, setReg, hpc, Site.pc], hsub, hacc, hfl, hE, hP⟩
  cases ok
  · refine post_run (d' := ⟨.wait, v⟩) rfl (run_from hst ?_)
    refine (bra_one c_poll (by decide) fun t ht => guard_pred ht.2.2.2.2.2 rfl).mono ?_
    rintro t ⟨hpc', hs', ha', hf', hE', -⟩
    exact ⟨⟨hpc', hs', ha', hf', hE'⟩, trivial⟩
  · have hrun : Run L g (· = PTX.next (setReg t 2612 (.pred true))) (St 2600 (EntryRegs e L g)) :=
      (run_from hst (skip_one c_poll fun regs h => ⟨true, h.2, rfl⟩)).trans
        ((Run.of_imp fun t ⟨hpc, hs, ha, hf, hE, _⟩ => ⟨hpc, hs, ha, hf, hE⟩).trans
          (havoc_span stable_entry 33 2567 (by decide +kernel)))
    cases hsk : e.skip
    · refine post_run (d' := ⟨.shfl, v⟩) (by simp [Control.next, hsk]) (hrun.trans ?_)
      refine (skip_one c_skip fun regs h => ⟨false, by rw [← hsk]; exact h.2.1, rfl⟩).trans ?_
      refine (Run.of_imp fun t ⟨hpc, hs, ha, hf, hE⟩ => ⟨hpc, hs, ha, hf, hE.1⟩).trans
        ((havoc_span stable_keep 2 2601 (by decide +kernel)).mono ?_)
      rintro t ⟨hpc, hs, ha, hf, hk⟩
      exact ⟨⟨hpc, hs, ha, hf, hk⟩, trivial⟩
    · refine post_run (d' := ⟨Control.firstStore e.valid (Control.lead (tidOf L g)), v⟩)
        (by simp [Control.next, hsk]) (hrun.trans ?_)
      refine (bra_one c_skip (by decide) fun t ht => guard_pred (b := true) (by
        rw [← hsk]; exact ht.2.2.2.2.2.1) rfl).trans ?_
      exact (Run.of_imp fun t ⟨hpc, hs, ha, hf, hE⟩ => ⟨hpc, hs, ha, hf, hE.1⟩).trans (run_gate v)

private theorem step_shfl (hp : Pre Q L m) (v : Value) : (machine e L g).StepAt ⟨.shfl, v⟩ := by
  refine Step.stepAt_of_post c_shfl rfl (guardOk_of c_shfl) ?_
  intro t ev u ha _ hf
  obtain ⟨hpc, hsub, hacc, hfl, hk⟩ := ha
  have h464 : t.regs 464 = some (b32 (tidOf L g / 32)) := by
    have := hk.2.2.2.2.1; rwa [rWarp_eq] at this
  have hb : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨recv, ok, rfl, hu⟩ := site_shfl_idx (p := none) c_shfl c_shfl
    (mv := truncBits 32 (BitVec.ofInt 64 (-1))) (hm := rfl) (hfull := by decide) hb
    (av := b32 (tidOf L g / 32))
    (ha := by simp [readValue, readReg, h464, pure, Except.pure]) (hbytes := rfl)
    (hb := rfl) (hcv := rfl) hf
  obtain rfl := Option.some.inj hu
  refine post_run (d' := ⟨.load, recv⟩) rfl ?_
  have hst : St 2604 (fun regs => Keep e L g regs ∧ regs rRecv = some recv)
      (PTX.next (setReg t 1828 recv)) := by
    refine ⟨by simp [PTX.next, setReg, hpc, Site.pc], hsub, hacc, hfl,
      stable_update stable_keep (by decide +kernel) hk, ?_⟩
    rw [rRecv_eq]; simp [PTX.next, setReg]
  refine run_from hst ((havoc_span stable_keepRecv 3 2604 (by decide +kernel)).mono ?_)
  rintro t ⟨hpc, hs, ha, hf, hk, hr⟩
  exact ⟨⟨hpc, hs, ha, hf, hk, hr⟩, trivial⟩

private theorem step_load (v : Value) : (machine e L g).StepAt ⟨.load, v⟩ := by
  refine Step.stepAt_of_post c_load rfl (guardOk_of c_load) ?_
  intro t ev u ha _ hf
  obtain ⟨hpc, hsub, hacc, hfl, hk, -⟩ := ha
  obtain ⟨a, vals, -, rfl, rfl⟩ := fires_tcLd (fun s h => by cases h) hf
    (by rw [hpc]; change Assumptions.all.any (·.tcLdWait 2607) = false; decide +kernel)
  obtain ⟨hpc', hs', ha', hf'⟩ := setRegs_shape (PTX.next t) _ vals
  refine Step.Post.here (C := machine e L g) (d' := ⟨.waitLd, v⟩) rfl
    ⟨by rw [hpc']; simp [PTX.next, hpc, Site.pc], hs'.trans hsub, ha'.trans hacc,
      hf'.trans hfl, ?_⟩ trivial
  refine stable_keep _ _ hk fun r hr => setRegs_regs_of_not_mem _ _ _ _ ?_
  revert r
  decide +kernel

private theorem step_waitLd (v : Value) : (machine e L g).StepAt ⟨.waitLd, v⟩ := by
  refine Step.stepAt_of_post c_waitLd rfl (guardOk_of c_waitLd) ?_
  intro t ev u ha _ hf
  obtain rfl := fires_async_next (op := .tcWaitLd) trivial hf
  obtain ⟨hpc, hsub, hacc, hfl, hk⟩ := ha
  refine post_run (d' := ⟨Control.firstStore e.valid (Control.lead (tidOf L g)), v⟩) rfl ?_
  refine run_from (P := St 2609 (Keep e L g))
    ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, hk⟩ ?_
  exact (havoc_span stable_keep 65 2609 (by decide +kernel)).trans (run_gate v)

private theorem step_lse (v : Value) : (machine e L g).StepAt ⟨.lse, v⟩ := by
  obtain ⟨a, hc, hk, hl, hloc⟩ := store_fetch (show storeCheck (Site.pc .lse) rLead = true by
    decide +kernel)
  refine Step.stepAt_of_post hc hloc (guardOk_of hc) ?_
  intro t ev u ha _ hf
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨hpc, hsub, hacc, hfl, ⟨ht, h175, -, h1898, h2023, h1956, -⟩, hval, -⟩ := ha
  have hu : afterStore t a.srcs = { t with pc := t.pc + 1, sub := 0 } := by
    simp [afterStore, hsub, hl]
  rw [hu]
  refine post_run (d' := ⟨.store 0, v⟩) rfl ?_
  refine run_from (⟨by simp [hpc, Site.pc], rfl, hacc, hfl, ht, h175, h1898, h2023,
    h1956⟩ : St 2683 (AddrIn e L g) { t with pc := t.pc + 1, sub := 0 }) (run_addr.mono ?_)
  rintro t ⟨hpc, hs, ha, hf, hst⟩
  exact ⟨⟨hpc, hs, ha, hf, hst, hval⟩, hval⟩

private theorem step_store (j : Fin 64) (v : Value) : (machine e L g).StepAt ⟨.store j, v⟩ := by
  obtain ⟨a, hc, hk, hl, hloc⟩ := store_fetch (store_checks j)
  refine Step.stepAt_of_post hc hloc (guardOk_of hc) ?_
  intro t ev u ha _ hf
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨hpc, hsub, hacc, hfl, ⟨ht, h175, haddr⟩, hval⟩ := ha
  have hu : afterStore t a.srcs = { t with pc := t.pc + 1, sub := 0 } := by
    simp [afterStore, hsub, hl]
  rw [hu]
  refine post_run (d' := ⟨Control.storeAt (j.val + 1), v⟩) rfl ?_
  by_cases hj : j.val < 63
  · have hs : Control.storeAt (j.val + 1) = .store ⟨j.val + 1, by omega⟩ := by
      simp [Control.storeAt, show j.val + 1 < 64 by omega]
    rw [hs]
    refine run_from (⟨by simp [hpc, Site.pc], rfl, hacc, hfl, ht, h175,
      fun k hk => haddr k (by omega)⟩ :
        St (storePc j + 1) (StoreRegs e L g (j.val + 1)) { t with pc := t.pc + 1, sub := 0 })
      ((run_gap stable_store j hj).mono ?_)
    rintro t ⟨hpc, hs, ha, hf, hst⟩
    exact ⟨⟨hpc, hs, ha, hf, hst, hval⟩, hval⟩
  · have h63 : j.val = 63 := by omega
    have hs : Control.storeAt (j.val + 1) = .join := by simp [Control.storeAt, h63]
    rw [hs]
    refine Run.of_imp fun t' h => ?_
    subst h
    refine ⟨⟨?_, rfl, hacc, hfl, ht⟩, trivial⟩
    simp only [hpc]
    show storePc j + 1 = 2846
    rw [show j = 63 from Fin.ext h63]
    rfl

private theorem step_join (v : Value) : (machine e L g).StepAt ⟨.join, v⟩ := by
  refine Step.stepAt_of_post c_join rfl (guardOk_of c_join) ?_
  intro t ev u ha _ hf
  obtain rfl := fires_async_next (op := .barSync (.imm 1) false) trivial hf
  obtain ⟨hpc, hsub, hacc, hfl, ht⟩ := ha
  exact Step.Post.here (C := machine e L g) (d' := ⟨.setMax, v⟩) rfl
    ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, ht⟩ trivial

private theorem step_setMax (v : Value) : (machine e L g).StepAt ⟨.setMax, v⟩ := by
  refine Step.stepAt_of_post c_setMax rfl (guardOk_of c_setMax) ?_
  intro t ev u ha _ hf
  rw [tmpl_set_max_reg c_setMax c_setMax (by decide)] at hf
  obtain ⟨_, -, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨hpc, hsub, hacc, hfl, ht⟩ := ha
  exact Step.Post.here (C := machine e L g) (d' := ⟨.roleWord, v⟩) rfl
    ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, ht⟩ trivial

private theorem step_roleWord (v : Value) : (machine e L g).StepAt ⟨.roleWord, v⟩ := by
  obtain ⟨a, hc, hk, hl, hloc⟩ := ustore_fetch (show ustoreCheck (Site.pc .roleWord) = true by
    decide +kernel)
  refine Step.stepAt_of_post hc hloc (guardOk_of hc) ?_
  intro t ev u ha _ hf
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨hpc, hsub, hacc, hfl, ht⟩ := ha
  have hu : afterStore t a.srcs = { t with pc := t.pc + 1, sub := 0 } := by
    simp [afterStore, hsub, hl]
  rw [hu]
  exact Step.Post.here (C := machine e L g) (d' := ⟨.sync1, v⟩) rfl
    ⟨by simp [hpc, Site.pc], rfl, hacc, hfl, ht⟩ trivial

private theorem step_sync1 (v : Value) : (machine e L g).StepAt ⟨.sync1, v⟩ := by
  refine Step.stepAt_of_post c_sync1 rfl (guardOk_of c_sync1) ?_
  intro t ev u ha _ hf
  obtain rfl := fires_async_next (op := .barSync (.imm 1) false) trivial hf
  obtain ⟨hpc, hsub, hacc, hfl, ht⟩ := ha
  exact Step.Post.here (C := machine e L g) (d' := ⟨.sync0, v⟩) rfl
    ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, ht⟩ trivial

/-- From the branch at pc 2852 to the exit. -/
private theorem run_tail (v : Value) :
    Run L g (St (Site.pc .dealloc + 1) (TailRegs e L g))
      (fun t => AtD e L g ⟨.exit, v⟩ t ∧ Control.Inv e (tidOf L g) ⟨.exit, v⟩) :=
  (bra_one c_tail (by decide) fun _ _ => rfl).mono fun t ⟨hpc, hs, ha, hf, _⟩ =>
    ⟨⟨hpc, hs, ha, hf, trivial⟩, trivial⟩

private theorem next_sync0 {v : Value} {ev : Event} : (machine e L g).next ⟨.sync0, v⟩ ev =
    some (some ⟨if tidOf L g < 32 then .dealloc else .exit, v⟩) := rfl

theorem next_sync0' {v : Value} {ev : Event} : Control.next e L g ⟨.sync0, v⟩ ev =
    some (some ⟨if tidOf L g < 32 then .dealloc else .exit, v⟩) := rfl

private theorem step_sync0 (v : Value) : (machine e L g).StepAt ⟨.sync0, v⟩ := by
  refine Step.stepAt_of_post c_sync0 rfl (guardOk_of c_sync0) ?_
  intro t ev u ha _ hf
  obtain rfl := fires_async_next (op := .barSync (.imm 0) true) trivial hf
  obtain ⟨hpc, hsub, hacc, hfl, ht⟩ := ha
  by_cases hlow : tidOf L g < 32
  · exact Step.Post.here (C := machine e L g) (d' := ⟨.dealloc, v⟩)
      (by rw [next_sync0]; simp [hlow])
      ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, ht, hlow⟩ hlow
  · refine post_run (d' := ⟨.exit, v⟩) (by rw [next_sync0']; simp [hlow]) ?_
    refine run_from (P := St (Site.pc .dealloc) (TailRegs e L g))
      ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, ht⟩ ?_
    have hc : kernel.code[Site.pc .dealloc]? =
        some ⟨some (rLow, false), .tcDealloc .one (.reg 463) (.imm 512)⟩ := by
      rw [rLow_eq]; exact c_dealloc
    refine (skip_one hc fun regs h => ⟨false, by rw [h.1, decide_eq_false hlow], rfl⟩).trans ?_
    exact run_tail v

private theorem step_dealloc (v : Value) : (machine e L g).StepAt ⟨.dealloc, v⟩ := by
  refine Step.stepAt_of_post c_dealloc rfl (guardOk_of c_dealloc) ?_
  intro t ev u ha _ hf
  obtain rfl := fires_async_next (op := .tcDealloc .one (.reg 463) (.imm 512)) trivial hf
  obtain ⟨hpc, hsub, hacc, hfl, ht, -⟩ := ha
  refine post_run (d' := ⟨.exit, v⟩) rfl ?_
  exact run_from (P := St (Site.pc .dealloc + 1) (TailRegs e L g))
    ⟨by simp [PTX.next, hpc, Site.pc], hsub, hacc, hfl, ht⟩ (run_tail v)

private theorem step_exit (v : Value) : (machine e L g).StepAt ⟨.exit, v⟩ :=
  Step.stepAt_exit c_exit (.inl rfl) (guardOk_of c_exit)

end Steps

/-! ## The step obligation -/

/-- **Every epilogue state meets the site-machine step obligation.** -/
theorem stepAt {Q : Params} {L : Launch} {m : Mem0} {e : Entry} {g : Nat} (hp : Pre Q L m)
    (d : D) : (machine e L g).StepAt d := by
  obtain ⟨s, v⟩ := d
  cases s with
  | wait => exact step_wait v
  | shfl => exact step_shfl hp v
  | load => exact step_load v
  | waitLd => exact step_waitLd v
  | lse => exact step_lse v
  | store j => exact step_store j v
  | join => exact step_join v
  | setMax => exact step_setMax v
  | roleWord => exact step_roleWord v
  | sync1 => exact step_sync1 v
  | sync0 => exact step_sync0 v
  | dealloc => exact step_dealloc v
  | exit => exact step_exit v

/-! ## The hand-off from the softmax and the exit -/

/-- **Entry hand-off**: a thread at the epilogue entry (pc 2565) with no pending access or fault
whose registers hold the hand-off values is at the machine's initial state. -/
theorem atD_init {e : Entry} {L : Launch} {g : Nat} {t : TState} (hpc : t.pc = 2565)
    (hsub : t.sub = 0) (hacc : t.acc = []) (hf : t.fault = none)
    (hR : EntryRegs e L g t.regs) : (machine e L g).AtD (machine e L g).init t :=
  ⟨hpc, hsub, hacc, hf, hR⟩

/-- The initial state satisfies the invariant. -/
theorem inv_init {e : Entry} {L : Launch} {g : Nat} : (machine e L g).inv (machine e L g).init :=
  trivial

/-- The epilogue never hands the thread back: its transition has no `some none`. -/
theorem next_ne_stop {e : Entry} {L : Launch} {g : Nat} {d : D} {ev : Event} :
    (machine e L g).next d ev ≠ some none := by
  obtain ⟨s, v⟩ := d
  change Control.next e L g ⟨s, v⟩ ev ≠ some none
  cases s <;> simp only [Control.next] <;> (try split) <;> (try split) <;> simp

/-- **Exit**: at `.exit` the thread is at the `ret` (pc 2855) with no sub-step, accumulator or
fault; no event of it continues (`stepAt`) and the machine has no successor there. -/
theorem exit_atD {e : Entry} {L : Launch} {g : Nat} {d : D} {t : TState} (hd : d.site = .exit)
    (h : (machine e L g).AtD d t) :
    t.pc = 2855 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧
      kernel.code[t.pc]? = some ⟨none, .ret⟩ := by
  obtain ⟨hpc, hs, ha, hf, -⟩ := (h : AtD e L g d t)
  rw [hd] at hpc
  exact ⟨hpc, hs, ha, hf, by rw [hpc]; exact c_exit⟩

theorem exit_next {e : Entry} {L : Launch} {g : Nat} {d : D} {ev : Event} (hd : d.site = .exit) :
    (machine e L g).next d ev = none := by
  obtain ⟨s, v⟩ := d
  subst hd
  rfl

end
end PTX.Kernels.InklingRelDecode.Proof.Ref.Epilogue
