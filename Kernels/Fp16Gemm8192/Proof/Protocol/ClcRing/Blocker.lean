-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Ring
public import Lemmas.Hw.MBarrier.MBarrierTransactions
public import Lemmas.Exec.Order.CausalThreadCount
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Observes
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Values
import Kernels.Fp16Gemm8192.Proof.Protocol.Core
import Kernels.Fp16Gemm8192.Proof.Support
import Lemmas.Protocol.MbarUnitTx

public section

/-! # The response phase of a blocked reader -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.ClcRing
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A selector's successful polls of its own full object are the selector thread's, when the reader
`g` has a role event on the object (`sel_eq`). -/
theorem sel_only (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {b : Fin 10} {g j pc p : Nat} {acq : Bool} {sc : MbarScope}
    {m : Loc} (hg : g < L.threads) (hsel : consumerSel L c b g = true)
    (he : X.get (g, j) = some ⟨pc, .wait m p false acq sc⟩) :
    ∀ h j' pc' p' acq' sc', consumerSel L c b h = true →
      X.get (h, j') = some ⟨pc', .wait ((slot L c).full ((slot L c).owner b)) p' true acq' sc'⟩ →
      h = g := by
  intro h j' pc' p' acq' sc' hh hf
  obtain ⟨r1, hσ1, hw1⟩ := wait_role hX ht hg he rfl
  obtain ⟨r2, hσ2, hw2⟩ := poll_state ht hX (cta := 2 * c + ctaOf b) hf
  exact sel_eq hpre hX ht hsel hh he hf ⟨r1, hσ1, hw1⟩ (by simp [ObjectKind])
    (by simp [ObjectKind]) ⟨r2, hσ2, hw2⟩

/-- **A selector's response barrier has at most one more completion than the reader's successful
polls.** A completion of a request numbered above `N` needs the selector's poll numbered `N`
(`reach_op`), which is the reader's (`sel_only`). -/
theorem sel_completions_le (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {b : Fin 10} {g j pc p : Nat} {acq : Bool} {sc : MbarScope}
    {m : Loc} (hg : g < L.threads) (hsel : consumerSel L c b g = true)
    (he : X.get (g, j) = some ⟨pc, .wait m p false acq sc⟩) :
    completedTxCount (X.objects ((slot L c).full ((slot L c).owner b))) ≤
      okPolls ((slot L c).full ((slot L c).owner b)) (X.tr g) + 1 := by
  classical
  have hacyc := hX.depAcyclic
  set R := ring hpre hX ht c with hR
  set N := okPolls ((slot L c).full ((slot L c).owner b)) (X.tr g) with hN
  have hch := (hX.tma.2.2.1 ((slot L c).full ((slot L c).owner b))).1
  have h := countP_take_le_card hch.1 isDone
    (i := (X.objects ((slot L c).full ((slot L c).owner b))).length)
    ((Finset.range (N + 1)).image (item L X c ((slot L c).owner b))) (fun k _ r hr hd => by
      obtain ⟨hf, n, ha⟩ := isDone_iff.mp hd
      obtain ⟨s, hid⟩ := item_of_completion hpre hX ht (List.mem_of_getElem? hr) ha
      have hx : ((0 : Fin 1), s) ∈ SF L X c ((slot L c).owner b) :=
        (mem_SF hX).mpr ⟨r, List.mem_of_getElem? hr, hid, hf⟩
      refine Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr ?_, hid.symm⟩
      by_contra hgt
      obtain ⟨hpres, -⟩ := R.reach_op hacyc (fun n h1 hn => R.guardP _ _ hx n h1 hn) b
        (j := N) (by simp; omega)
      have hlt := MbarRing.Poll.nth_present.mp hpres
      obtain ⟨pcw, pw, acqw, scw, hew, -⟩ := MbarRing.Poll.nth_spec hlt
      have hgg := sel_only hpre hX ht hg hsel he _ _ _ _ _ _ (thr_sel hpre c b) hew
      rw [hgg] at hlt
      omega)
  rw [List.take_length] at h
  exact h.trans (Finset.card_image_le.trans (by simp))

/-- A failed response poll has the parity of its reader's successful polls. -/
theorem fail_parity (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g pc p : Nat}
    {acq : Bool} {sc : MbarScope}
    (hg : g < L.threads)
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false
      acq sc⟩) :
    p % 2 = okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) % 2 := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : (X.tr g).length - 1 = ys.length := by
    rw [hys]
    simp
  have htake : (X.tr g).take ((X.tr g).length - 1) = ys := by
    rw [hlen, hys, List.take_left' rfl]
  have hok : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ys := by
    rw [hys, okPolls_snoc]
    simp [okPoll, sourceWaitSuccess]
  have hget : X.get (g, (X.tr g).length - 1) = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false acq sc⟩ := by
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  obtain ⟨r, hσ, -⟩ := wait_role hX ht hg hget rfl
  have hvalid : (⟨.clc, 0, true⟩ : Bar).Valid := by
    simp only [Bar.Valid, Ring.slots]
    decide
  have hpoll := ht.poll_parity (b := ⟨.clc, 0, true⟩) (cta := g / L.block) hg hget hσ rfl hvalid
  have hpo : (⟨.clc, 0, true⟩ : Bar).pollOffset = 0 := rfl
  rw [hpo, htake, ← hok] at hpoll
  omega

/-- **A consumer's group barrier events are at most its successful response polls** (its clcHold is
the one response it holds, `cons_clc`). -/
theorem cons_bar_le (ht : ThreadFacts L X) {g k : Nat} {e : Event} {c : Consumer.D}
    (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) :
    ((X.tr g).take k).countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) ≤
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) := by
  have h := ht.cons_clc hg he hσ
  omega

/-- **The response phase of a selector reader is its successful polls.** The final phase is at
least the reader's polls, by its last successful poll, at most its completions, which are at most
its polls plus one (`sel_completions_le`), and the failed poll's parity picks the lower one. -/
theorem sel_phase (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {b : Fin 10} {g pc p : Nat} {acq : Bool} {sc : MbarScope}
    (hg : g < L.threads) (hsel : consumerSel L c b g = true)
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false
      acq sc⟩)
    {before : MBarrier.State}
    (hstate : stateBefore (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩))
      (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)).length = some before)
    (hpar : before.phase % 2 = p % 2) :
    before.phase = okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  have hloc : (slot L c).full ((slot L c).owner b) = Bar.loc L (g / L.block) ⟨.clc, 0, true⟩ := by
    rw [sel_cta hsel]
    rfl
  have hget : X.get (g, (X.tr g).length - 1) = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false acq sc⟩ := by
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  have hpar' := fail_parity hX ht hg hlast
  have hcomp := sel_completions_le hpre hX ht hg hsel hget
  rw [hloc] at hcomp
  set N := okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) with hN
  have hch := (hX.tma.2.2.1 (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)).1
  have hni := objects_noInval hX ht (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)
  have hup := (resp_unitTx hpre hX ht (g / L.block)).phase_le_completed (by norm_num) hch hni le_rfl
    hstate
  rw [List.take_length] at hup
  have hlow : N ≤ before.phase := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · omega
    obtain ⟨w, pcw, pw, acqw, scw, -, hwev, hwo⟩ := nth_poll (g := g) (j := (X.tr g).length)
      (o := N - 1) (m := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (by rw [List.take_length]; omega)
    obtain ⟨i, w', st, hi, -, -, hst, hph, -⟩ := sel_poll_phase hpre hX ht hsel
      (by rw [hloc]; exact hwev)
    rw [hloc, hwo] at hph
    rw [hloc] at hi hst
    obtain ⟨t, ht', hle⟩ := hch.phase_mono hni (List.getElem?_eq_some_iff.mp hi).1.le le_rfl hst
    rw [hstate] at ht'
    cases ht'
    omega
  omega

/-- **A consumer's barrier has at most one more completion than its polls.** A completion with
ordinal `N + 1` is the completion of the request with `N + 1` earlier ones (`ordinal_eq`); that
request targets the reader's CTA, and its group's barrier event with `N` earlier ones precedes the
reader's failed poll (`grp_request`), which the reader's barrier events may not exceed
(`cons_bar_le`). -/
theorem cons_completions_le (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {g : Nat} (hg : g < L.threads)
    (hw : g % L.block / 32 < 8)
    {pc p : Nat} {acq : Bool} {sc : MbarScope}
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false
      acq sc⟩) :
    (X.objects ((slot L (g / L.block / 2)).full
        (⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2))).countP isCompletion ≤
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) + 1 := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : (X.tr g).length - 1 = ys.length := by
    rw [hys]
    simp
  have htake : (X.tr g).take ys.length = ys := by
    rw [hys, List.take_left' rfl]
  have hok : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ys := by
    rw [hys, okPolls_snoc]
    simp [okPoll, sourceWaitSuccess]
  have hget : X.get (g, ys.length) = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false acq sc⟩ := by
    have h1 : (X.tr g).length - 1 = ys.length := hlen
    change (X.tr g)[ys.length]? = _
    rw [← h1, ← List.getLast?_eq_getElem?]
    exact hlast
  obtain ⟨r, hσ, hwr⟩ := wait_role hX ht hg hget rfl
  have hcons : ∃ cs, r = .cons cs := by
    rcases r with l | mm | sd | cs
    · exfalso
      simp only [roleWarp] at hwr
      omega
    · exfalso
      simp only [roleWarp] at hwr
      omega
    · exfalso
      simp only [roleWarp] at hwr
      omega
    · exact ⟨cs, rfl⟩
  obtain ⟨cs, rfl⟩ := hcons
  have hq : Consumer.tidOf L g / 32 / 4 < 2 := by
    simp only [Consumer.tidOf]
    omega
  by_contra hlt
  have hcnt : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) + 1 + 1 ≤
      (X.objects ((slot L (g / L.block / 2)).full
        (⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2))).countP isCompletion := by
    omega
  obtain ⟨jd, d, hjd, hdc, hord⟩ := nth_completion hX ht hcnt
  obtain ⟨h, ki, hid⟩ := completion_request hX ht (List.mem_of_getElem? hjd) hdc
  have hiss := ordinal_eq hpre hX ht _ hjd hid hord
  obtain ⟨sI, tg, hClc, hct, -, -⟩ := Consistent.clc_notified hX (List.mem_of_getElem? hjd) hid
  obtain ⟨pcI, hgetI⟩ := hClc
  let k0 : Fin 2 := ⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩
  let q0 : Fin 2 := ⟨Consumer.tidOf L g / 32 / 4, hq⟩
  have hfirst := firstB_facts k0 q0
  have hgc : g / L.block = 2 * (g / L.block / 2) + ctaOf (firstB k0 q0) := by
    rw [hfirst.1]
    show g / L.block = 2 * (g / L.block / 2) + g / L.block % 2
    omega
  have hgw : (g % L.block) / 32 ∈ OutputRing.group (Consumer.tidOf L g / 32 / 4) := by
    simp only [OutputRing.group, Finset.mem_insert, Finset.mem_singleton, Consumer.tidOf]
    omega
  obtain ⟨ibar, pcb, hbar, hcntb, -⟩ := grp_request hpre hX ht (b := firstB k0 q0)
    (q := Consumer.tidOf L g / 32 / 4) hq hfirst.2.1 hg hgc hgw hgetI hct
    (by omega) (m := okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g))
    (by rw [hiss]; omega) (OutputRing.ResponsesAgreeBelow.of_all hag _)
  have hevt : (X.tr g)[ibar]? = some ⟨pcb, .bar (Consumer.tidOf L g / 32 / 4 + 1) (some 128)⟩ := by
    change X.get (g, ibar) = _
    exact hbar
  have hibar_lt : ibar < (X.tr g).length := (List.getElem?_eq_some_iff.mp hevt).1
  have hne : ibar ≠ ys.length := by
    intro hEq
    have hg' : X.get (g, ys.length) = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p
        false acq sc⟩ := hget
    rw [hEq] at hevt
    change (X.tr g)[ys.length]? = _ at hevt
    have hget' : (X.tr g)[ys.length]? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p
        false acq sc⟩ := hget
    rw [hevt] at hget'
    cases hget'
  have hlt : ibar < ys.length := by omega
  have hcount_bar : ((X.tr g).take (ibar + 1)).countP
      (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) =
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) + 1 := by
    rw [List.take_add_one, List.countP_append, hevt]
    simp [Execution.isBarId, hcntb]
  have hle : ((X.tr g).take (ibar + 1)).countP
      (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) ≤
      ((X.tr g).take ys.length).countP (Execution.isBarId (Consumer.tidOf L g / 32 / 4 + 1)) := by
    exact (List.take_sublist_take_left (by omega)).countP_le
  have hbar' := cons_bar_le ht hg hget hσ
  rw [htake, ← hok] at hbar'
  rw [htake] at hle
  omega

/-- **A consumer's final phase is at least its successful polls.** Its last successful response poll
found the phase `N` (`cons_poll_phase`), and the barrier's phase only grows along its log
(`CheckedLog.phase_mono`). -/
theorem cons_phase_lower (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {g : Nat} (hg : g < L.threads)
    (hw : g % L.block / 32 < 8)
    {before : MBarrier.State}
    (hstate : stateBefore (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩))
      (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)).length = some before) :
    okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) ≤ before.phase := by
  rcases Nat.eq_zero_or_pos (okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) with
    h0 | hpos
  · omega
  obtain ⟨w, pc, p, acq, sc, -, hwev, hwo⟩ := nth_poll (g := g) (j := (X.tr g).length)
    (o := okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) - 1)
    (m := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (by rw [List.take_length]; omega)
  obtain ⟨i, w', s, hi, -, -, hs, hsph, -⟩ :=
    cons_poll_phase hpre hX ht hg hw hwev (OutputRing.ResponsesAgreeBelow.of_all hag _)
  rw [← respFull_eq] at hi hs
  obtain ⟨t, ht1, ht2⟩ := CheckedLog.phase_mono
    (hX.tma.2.2.1 (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)).1 (objects_noInval hX ht _)
    (List.getElem?_eq_some_iff.mp hi).1.le le_rfl hs
  rw [hstate] at ht1
  cases ht1
  omega

/-- **A consumer's response phase is its successful polls.** Its phase is at least its polls
(`cons_phase_lower`), and at most its completions (`UnitTx.phase_le_completed`), which are at
most its polls plus one (`cons_completions_le`); the failed poll's parity picks the lower one. -/
theorem cons_phase_eq (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {g pc p : Nat} {acq : Bool}
    {sc : MbarScope} (hg : g < L.threads)
    (hw : g % L.block / 32 < 8)
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false
      acq sc⟩)
    {before : MBarrier.State}
    (hstate : stateBefore (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩))
      (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)).length = some before)
    (hpar : before.phase % 2 = p % 2) :
    before.phase = okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  have hlow := cons_phase_lower hpre hX ht hag hg hw hstate
  have hup := cons_completions_le hpre hX ht hag hg hw hlast
  have hpar' := fail_parity hX ht hg hlast
  have hloc : (slot L (g / L.block / 2)).full (⟨g / L.block % 2,
    Nat.mod_lt _ (by norm_num)⟩ : Fin 2)
      = Bar.loc L (g / L.block) ⟨.clc, 0, true⟩ := by
    show Bar.loc L (2 * (g / L.block / 2) + g / L.block % 2) _ = _
    congr 1
    omega
  rw [hloc, countP_completion_eq (L := L) (c := g / L.block / 2)
    (k := ⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩) hX ht (fun q hq => by rw [hloc]; exact hq)]
    at hup
  have hch := (hX.tma.2.2.1 (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)).1
  have hni := objects_noInval hX ht (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)
  have hfl := (resp_unitTx hpre hX ht (g / L.block)).phase_le_completed (by norm_num) hch hni le_rfl
    hstate
  rw [List.take_length] at hfl
  omega

/-- **The response phase of a reader is its successful polls.** The reader is a loader, an MMA warp,
a scheduler or a consumer by its warp (`wait_role`); the first three are ring selectors
(`consumerSel_of`), and a consumer is handled by its group barrier. The MMA warps of an odd CTA
poll no response (`mma_odd_quiet`). -/
theorem reader_phase (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {g : Nat} {pc p : Nat} {acq : Bool}
    {sc : MbarScope} (hg : g < L.threads)
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false
      acq sc⟩)
    {before : MBarrier.State}
    (hstate : stateBefore (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩))
      (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)).length = some before)
    (hpar : before.phase % 2 = p % 2) :
    before.phase = okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : (X.tr g).length - 1 = ys.length := by
    rw [hys]
    simp
  have hget : X.get (g, ys.length) = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false acq sc⟩ := by
    change (X.tr g)[ys.length]? = _
    rw [← hlen, ← List.getLast?_eq_getElem?]
    exact hlast
  obtain ⟨r, hσ, hwr⟩ := wait_role hX ht hg hget rfl
  rcases r with l | mm | sd | cs
  · have hw11 : g % L.block / 32 = 11 := hwr
    have hsel : consumerSel L (g / L.block / 2)
        (loadB ⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩) g = true :=
      consumerSel_of L _ (by
          rw [(loadB_facts _).1]
          show g / L.block = 2 * (g / L.block / 2) + g / L.block % 2
          omega)
        (by rw [(loadB_facts _).2.1]; exact hw11)
        (by rw [(loadB_facts _).2.2]; simp)
    exact sel_phase hpre hX ht hg hsel hlast hstate hpar
  · have hwm : mm.w = g % L.block / 32 ∧ (g % L.block / 32 = 8 ∨ g % L.block / 32 = 9) := hwr
    rcases Nat.mod_two_eq_zero_or_one (g / L.block) with h0 | h1
    · have hsel : consumerSel L (g / L.block / 2)
          (mmaB ⟨g % L.block / 32 - 8, by have := hwm.2; omega⟩) g = true :=
        consumerSel_of L _ (by
            rw [(mmaB_facts _).1]
            omega)
          (by
            rw [(mmaB_facts _).2.1]
            show g % L.block / 32 = 8 + (g % L.block / 32 - 8)
            have := hwm.2
            omega)
          (by rw [(mmaB_facts _).2.2]; simp)
      exact sel_phase hpre hX ht hg hsel hlast hstate hpar
    · exact absurd rfl (ht.mma_odd_quiet hg hget hσ ⟨mm, rfl⟩ h1 p false acq sc)
  · have hws : g % L.block / 32 = 10 := hwr
    have hsel : consumerSel L (g / L.block / 2)
        (schedB ⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩) g = true :=
      consumerSel_of L _ (by
          rw [(schedB_facts _).1]
          show g / L.block = 2 * (g / L.block / 2) + g / L.block % 2
          omega)
        (by rw [(schedB_facts _).2.1]; exact hws)
        (by rw [(schedB_facts _).2.2]; simp)
    exact sel_phase hpre hX ht hg hsel hlast hstate hpar
  · have hw8 : g % L.block / 32 < 8 := hwr
    exact cons_phase_eq hpre hX ht hag hg hw8 hlast hstate hpar
end
end PTX.Kernels.Fp16Gemm8192.Proof.ClcRing

/-! # The ledger of a blocked response barrier -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.ClcRing
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The arrivals of a response barrier's history are its arrival units: all are fault-free unit
arrivals expecting the response's bytes. -/
theorem units_eq_arrivals (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (c : Nat) (i : Fin 2) :
    unitsBefore (X.objects ((slot L c).full i)) (X.objects ((slot L c).full i)).length =
      (X.objects ((slot L c).full i)).countP isArrival := by
  have hclean := fault_free hpre hX ht ((slot L c).full_mem i)
  have hu : UnitTx (X.objects ((slot L c).full i)) 16 := resp_unitTx hpre hX ht (2 * c + i.val)
  unfold unitsBefore
  rw [List.take_length,
    arrivalUnits_eq_length (fun r hr c' tx hf ha => (hu.arrive r hr hf c' tx ha).1),
    ← List.countP_eq_length_filter]
  refine List.countP_congr fun q hq => ?_
  rw [countedArrive_iff, isArrival_iff]
  constructor
  · rintro ⟨hf, c', tx, ha⟩
    obtain ⟨rfl, rfl⟩ := hu.arrive q hq hf c' tx ha
    exact ⟨ha, hf⟩
  · rintro ⟨ha, hf⟩
    exact ⟨hf, 1, 16, ha⟩

/-- **The completions of a response barrier are at most one more than its phase.** -/
theorem completions_le (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (c : Nat) {i : Fin 2} {before : MBarrier.State}
    (hstate : stateBefore (X.objects ((slot L c).full i)) (X.objects ((slot L c).full i)).length =
      some before) :
    (X.objects ((slot L c).full i)).countP isCompletion ≤ before.phase + 1 := by
  have h := completions_le_phase hpre hX ht hstate
  rw [List.take_length, ← countP_completion_eq hX ht (fun _ hq => hq)] at h
  exact h

/-- **The response barrier's ledger split.** At the whole execution, the final state `before` of a
response barrier of cluster `c` has its arrivals and completions fixed by its phase. -/
theorem ledger_split (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (c : Nat) {i : Fin 2} {before : MBarrier.State}
    (hstate : stateBefore (X.objects ((slot L c).full i)) (X.objects ((slot L c).full i)).length =
      some before) :
    (before.pending = 1 ∧ (X.objects ((slot L c).full i)).countP isArrival = before.phase) ∨
    (before.pending = 0 ∧ (X.objects ((slot L c).full i)).countP isArrival = before.phase + 1 ∧
      (X.objects ((slot L c).full i)).countP isCompletion = before.phase) := by
  have hch := (hX.tma.2.2.1 ((slot L c).full i)).1
  have hni := objects_noInval hX ht ((slot L c).full i)
  have hu : UnitTx (X.objects ((slot L c).full i)) 16 := resp_unitTx hpre hX ht (2 * c + i.val)
  obtain ⟨hpend, hunits⟩ := hu.units hch hni le_rfl hstate
  rw [incrementsBefore_zero hX ht _] at hpend hunits
  have htx := hu.tx hch hni le_rfl hstate
  have hfl := hu.phase_le_completed (by norm_num) hch hni le_rfl hstate
  have hC := completions_le hpre hX ht c hstate
  rw [units_eq_arrivals hpre hX ht c i] at hunits htx
  rw [List.take_length, ← countP_completion_eq hX ht (fun _ hq => hq)] at htx hfl
  rcases (show before.pending = 0 ∨ before.pending = 1 by omega) with h0 | h1
  · right
    refine ⟨h0, by omega, ?_⟩
    by_contra hne
    have htx0 : before.tx = 0 := by
      rw [htx]
      have : (X.objects ((slot L c).full i)).countP isCompletion = before.phase + 1 := by omega
      rw [this]
      omega
    have := stateBefore_pending_pos hch hstate htx0
    omega
  · left
    exact ⟨h1, by omega⟩

/-- **A notified target has its completion record.** A notify of cluster CTA `c` by the request `i`
is a completion of the barrier `{s.mbar with cta := c}`, which covers every such action of the log
(`CoversObject`), so the record is in the barrier's log, with the completion's action. -/
theorem notified_record (hX : Consistent L kernel Prod mem0 X) {i : EvId} {s : Clc.Spec}
    {tg : List Nat} (hi : X.ClcIssue i s tg) {c : Nat} (hc : c ∈ tg) (hn : c ∈ (X.clc i).notified) :
    ∃ r ∈ X.objects { s.mbar with cta := c }, r.id = .async i (.notify (.cta c)) ∧
      r.action = .completeTx 16 := by
  obtain ⟨pc, hget⟩ := hi
  have hact : objectAction X X.async { s.mbar with cta := c } (.async i (.notify (.cta c))) =
      some (.completeTx 16) := by
    simp [objectAction, hget, hc, hn]
  obtain ⟨r, hr, hid⟩ := (hX.tma.2.2.1 { s.mbar with cta := c }).2.2 _ _ hact
  have hact' := ((hX.tma.2.2.1 { s.mbar with cta := c }).2.1 r hr).1
  rw [hid, hact] at hact'
  exact ⟨r, hr, hid, (Option.some.inj hact').symm⟩

/-- **The response barrier's three branches.** At the whole execution, cluster `c`'s response
barrier `i` in its final phase `n` has one of: its CTA's scheduler's arrivals at most `n` (the
arrival for the phase is pending); an issued cancellation request, one of whose targets is not
notified; or the leader scheduler's issued requests at most `n`. The request's multicast to every
CTA of its cluster (`hmulti`, a thread fact of the scheduler's instruction) and the CTA's presence
(`hcta`) are explicit premises. -/
theorem ledger_branches (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (c : Nat)
    (hmulti : ∀ (h ki pc : Nat) (sp : Clc.Spec) (tg : List Nat),
      X.get (h, ki) = some ⟨pc, .clcIssue sp tg⟩ → ∀ c', c' < L.grid → c' / 2 = h / L.block / 2 →
        c' ∈ tg)
    {i : Fin 2} (hcta : 2 * c + i.val < L.grid)
    {before : MBarrier.State}
    (hstate : stateBefore (X.objects ((slot L c).full i)) (X.objects ((slot L c).full i)).length =
      some before) :
    (X.objects ((slot L c).full i)).countP isArrival ≤ before.phase ∨
    (∃ i' s tg, X.ClcIssue i' s tg ∧ ¬ ∀ c' ∈ tg, c' ∈ (X.clc i').notified) ∨
    (X.tr (producer L X c)).countP (clcIssuesTo (Bar.loc L (2 * c) ⟨.clc, 0, true⟩)) ≤
      before.phase := by
  have hsplit := ledger_split hpre hX ht c hstate
  rcases hsplit with ⟨-, hA⟩ | ⟨-, -, hC⟩
  · left
    omega
  · right
    by_cases hprod : before.phase + 1 ≤
        (X.tr (producer L X c)).countP (clcIssuesTo (Bar.loc L (2 * c) ⟨.clc, 0, true⟩))
    · left
      obtain ⟨j, x, hjx, hcl, hcnt⟩ := MbarRing.Slot.exists_nth_countP
        (clcIssuesTo (Bar.loc L (2 * c) ⟨.clc, 0, true⟩)) hprod
      obtain ⟨pcI, sp, tg, hxe⟩ : ∃ pcI sp tg, x = ⟨pcI, .clcIssue sp tg⟩ := by
        cases x with
        | mk pcx kind =>
          cases kind <;> simp [clcIssuesTo] at hcl
          case clcIssue sp' tg' =>
            exact ⟨pcx, sp', tg', rfl⟩
      subst hxe
      have hget : X.get (producer L X c, j) = some ⟨pcI, .clcIssue sp tg⟩ := hjx
      have hsp : sp.mbar = Bar.loc L (2 * c) ⟨.clc, 0, true⟩ := by
        simpa [clcIssuesTo] using hcl
      have hprod_cta : producer L X c / L.block / 2 = c := by
        rw [producer_cta hpre c]
        omega
      refine ⟨(producer L X c, j), sp, tg, ⟨pcI, hget⟩, ?_⟩
      intro hall
      have hin : 2 * c + i.val ∈ tg :=
        hmulti (producer L X c) j pcI sp tg hget (2 * c + i.val) hcta (by
          rw [hprod_cta]
          omega)
      obtain ⟨r, hr, hid, hact⟩ := notified_record hX ⟨pcI, hget⟩ hin (hall _ hin)
      have hobj : ({ sp.mbar with cta := 2 * c + i.val } : Loc) = (slot L c).full i := by
        rw [hsp]
        rfl
      rw [hobj] at hr
      obtain ⟨jd, hjd⟩ := List.mem_iff_getElem?.mp hr
      have hfault : r.fault = none := fault_free hpre hX ht ((slot L c).full_mem i) r hr
      obtain ⟨s, hids, -, hord⟩ := completion_ordinal hpre hX ht hjd hfault hact
      have hj : reqIdx L X c s = j := by
        rw [hid] at hids
        simp only [item, Ref.async.injEq, Prod.mk.injEq] at hids
        exact hids.1.2.symm
      rw [← hj] at hget
      have hs : s = before.phase := by
        rw [← issuesBefore_reqIdx hget]
        have : issuesBefore L X c (producer L X c) (reqIdx L X c s) = before.phase := by
          rw [hj]; exact hcnt
        exact this
      have hcount1 : completedTxCount ((X.objects ((slot L c).full i)).take (jd + 1)) =
          completedTxCount ((X.objects ((slot L c).full i)).take jd) + 1 := by
        rw [List.take_add_one, hjd]
        simp [completedTxCount, hact, hfault]
      have hmono : completedTxCount ((X.objects ((slot L c).full i)).take (jd + 1)) ≤
          completedTxCount (X.objects ((slot L c).full i)) := by
        simp only [completedTxCount]
        exact (List.take_sublist _ _).countP_le
      rw [← countP_completion_eq hX ht (fun _ hq => hq)] at hmono
      omega
    · right
      omega
end
end PTX.Kernels.Fp16Gemm8192.Proof.ClcRing

/-! # The blocker of a failed response poll -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.ClcRing
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An event of a thread is below its trace's length. -/
theorem get_lt {g j : Nat} {e : Event} (he : X.get (g, j) = some e) : j < (X.tr g).length := by
  have h : (X.tr g)[j]? = some e := he
  exact (List.getElem?_eq_some_iff.mp h).1

/-- A state at its CLC poll has made its first cluster arrival only. -/
theorem clPhase_of_clcWait {d : ThreadD} (h : d.AtClcWait) : d.clPhase = 1 := by
  rcases d with pd | (l | m | s | c)
  · exact h.elim
  · simp only [ThreadD.AtClcWait] at h
    simp [ThreadD.clPhase, h]
  · simp only [ThreadD.AtClcWait] at h
    simp [ThreadD.clPhase, h]
  · simp only [ThreadD.AtClcWait] at h
    simp [ThreadD.clPhase, h]
  · simp only [ThreadD.AtClcWait] at h
    simp [ThreadD.clPhase, h]

/-- An exit-stage scheduler is at one of its three exit sites. -/
theorem exit_site {sd : Scheduler.D} (h : Scheduler.exitOff sd ≠ none) :
    sd.site = .exitArrive ∨ sd.site = .exitWait ∨ sd.site = .exit := by
  obtain ⟨site, ap, cp, r, x⟩ := sd
  cases site <;> simp_all [Scheduler.exitOff]

/-- **A reader at its CLC poll read every response it polled claiming a CTA.** The poll is not the
reader's last event (a failed poll), so its read follows (`poll_read`); the read's bytes are a
response (`ReaderValues`), which claims a CTA by the reader's role fact. -/
theorem reader_claims (ht : ThreadFacts L X) (hv : ReaderValues L X)
    {g pc p : Nat} {acq : Bool} {sc : MbarScope} {dg : ThreadD} (hg : g < L.threads)
    (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some dg)) (hdg : dg.AtClcWait)
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false
      acq sc⟩)
    {j pcj pj : Nat} {acqj : Bool} {scj : MbarScope}
    (hj : X.get (g, j) = some ⟨pcj, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) pj true acqj
      scj⟩) :
    ∃ pcr src bs rr, X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩ ∧
      src.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some rr ∧ Loader.claims rr := by
  have hjl : j + 1 < (X.tr g).length := by
    have hlt := get_lt hj
    have hne : j ≠ (X.tr g).length - 1 := by
      intro hjeq
      have h2 : (X.tr g)[(X.tr g).length - 1]? = some
          ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false acq sc⟩ := by
        rw [← List.getLast?_eq_getElem?]
        exact hlast
      have h3 : (X.tr g)[j]? = some
          ⟨pcj, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) pj true acqj scj⟩ := hj
      rw [hjeq, h2] at h3
      simp at h3
    omega
  obtain ⟨pcr, src, bs, hrd, hfp⟩ := ht.poll_read hg hj hjl
  obtain ⟨-, -, -, r, -, -, -, -, -, -, hbytes⟩ := hv (g / L.block / 2) g j pcj pj acqj scj rfl hj
  have hrr : responseOf bs = some r := by
    rw [hbytes pcr src bs hrd hfp]
    exact responseOf_clc r
  refine ⟨pcr, src, bs, r, hrd, hfp, hrr, ?_⟩
  rcases dg with pd | (l | m | s | c)
  · exact hdg.elim
  · exact ht.loader_fail_wait hg hσg hdg j pcj pj acqj scj pcr src bs r hj hrd hfp hrr
  · exact ht.mma_fail_wait hg hσg hdg j pcj pj acqj scj pcr src bs r hj hrd hfp hrr
  · exact ht.sched_fail_wait hg hσg hdg j pcj pj acqj scj pcr src bs r hj hrd hfp hrr
  · exact ht.cons_fail_wait hg hσg hdg j pcj pj acqj scj pcr src bs r hj hrd hfp hrr

/-- **A thread's arrivals on a response barrier are arrival records of it.** Each arrival of the
thread is a record of the barrier (`object_thread_arrival_count_window`), a fault-free arrival
expecting the response's bytes (`full_src`, the ring's fault freedom). -/
theorem arrivals_le_records (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {i : Fin 2} (h : Nat) :
    arrivals ((slot L c).full i) (X.tr h) ≤ (X.objects ((slot L c).full i)).countP isArrival := by
  have hm := (slot L c).full_mem i
  have hwin := hX.object_thread_arrival_count_window (m := (slot L c).full i) (g := h)
    (k := (X.tr h).length) (X.objects ((slot L c).full i)) (fun _ hq => hq)
    (hX.tma.2.2.1 ((slot L c).full i)).1.1 (fun q j hq hid => ⟨fun _ => ?_, fun _ => hq⟩)
  · rw [List.take_length] at hwin
    change (X.tr h).countP (sourceArrive _) ≤ _
    rw [← hwin]
    refine List.countP_mono_left fun q hq hthr => ?_
    obtain ⟨-, c', t', hact⟩ := threadArrival_iff.mp hthr
    rw [isArrival_iff]
    refine ⟨?_, fault_free hpre hX ht hm q hq⟩
    cases full_src hX ht hq with
    | arrive _ _ ha => rw [ha]; rfl
    | init ha => rw [ha] at hact; cases hact
    | poll _ _ ha => rw [ha] at hact; cases hact
    | copy _ _ _ _ _ hby => simp [Bar.copyBy] at hby
    | notify _ _ _ _ _ hby => simp [Bar.commitBy] at hby
    | clc _ _ _ ha => rw [ha] at hact; cases hact
  · cases record_source hX.tma.2.2.1 hq with
    | inval _ he _ => exact (no_inval hX ht ⟨_, he⟩).elim
    | init hid' he => rw [hid] at hid'; cases hid'; exact get_lt he
    | arrive hid' he => rw [hid] at hid'; cases hid'; exact get_lt he
    | wait hid' he => rw [hid] at hid'; cases hid'; exact get_lt he
    | increment hid' he => rw [hid] at hid'; cases hid'; exact get_lt he
    | arriveOn hid' => rw [hid] at hid'; cases hid'
    | tensor hid' => rw [hid] at hid'; cases hid'
    | bulk hid' => rw [hid] at hid'; cases hid'
    | commit hid' => rw [hid] at hid'; cases hid'
    | clc hid' => rw [hid] at hid'; cases hid'

/-- **A leader scheduler arrives on its response barrier no more often than it requests.** Its last
arrival follows one more request than its earlier arrivals (`lead_arrive_after_issue`). -/
theorem arrivals_le_issues (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {h : Nat}
    (hh : h < L.threads)
    (hlead : h / L.block % 2 = 0) :
    arrivals (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) ≤
      (X.tr h).countP (clcIssuesTo (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩)) := by
  rcases Nat.eq_zero_or_pos (arrivals (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h)) with
    h0 | hpos
  · omega
  obtain ⟨k, e, hk, hpe, hcnt⟩ := MbarRing.Slot.exists_nth_countP
    (arrivesOn (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩)) (xs := X.tr h)
    (c := arrivals (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) - 1)
    (by unfold arrivals at hpos ⊢; omega)
  obtain ⟨pce, kind⟩ := e
  cases kind <;> simp [arrivesOn, sourceArrive] at hpe
  case arrive target tx n rel sc =>
    subst hpe
    have hget : X.get (h, k) = some ⟨pce, .arrive (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) tx n
        rel sc⟩ := hk
    obtain ⟨r, hσ, hrw⟩ := arrive_role hX ht hh hget (b := ⟨.clc, 0, true⟩) rfl Nat.one_pos
    rcases r with l | mm | sd | cs
    · simp only [roleWarp] at hrw
      exact absurd (ht.ring_event hh hget hσ |>.arrive ⟨.clc, 0, true⟩ _ _ _ _ _ rfl Nat.one_pos).1
        (by simp [Bar.arriveBy])
    · exact absurd (ht.ring_event hh hget hσ |>.arrive ⟨.clc, 0, true⟩ _ _ _ _ _ rfl Nat.one_pos).1
        (by simp [Bar.arriveBy])
    · have hl := ht.lead_arrive_after_issue hh hget hσ (by simp [Loader.leader, hlead]) rfl
      have hmono : ((X.tr h).take k).countP
            (clcIssuesTo (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩)) ≤
          (X.tr h).countP (clcIssuesTo (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩)) :=
        (List.take_sublist _ _).countP_le
      unfold arrivals at hl hcnt ⊢
      omega
    · exact absurd (ht.ring_event hh hget hσ |>.arrive ⟨.clc, 0, true⟩ _ _ _ _ _ rfl Nat.one_pos).1
        (by simp [Bar.arriveBy])

/-- **A warp-10 thread of the leader CTA requests no more than the leader.** A thread with a request
is the leader (`issue_facts`, the request names the leader CTA by `clc_multicast`); one without has
none. -/
theorem issues_le_producer (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c h : Nat} (hcta : h / L.block = 2 * c) (hg2 : 2 * c < L.grid) :
    (X.tr h).countP (clcIssuesTo (Bar.loc L (2 * c) ⟨.clc, 0, true⟩)) ≤
      (X.tr (producer L X c)).countP (clcIssuesTo (Bar.loc L (2 * c) ⟨.clc, 0, true⟩)) := by
  by_cases hex : ∃ ki pc sp tg, X.get (h, ki) = some ⟨pc, .clcIssue sp tg⟩
  · obtain ⟨ki, pc, sp, tg, he⟩ := hex
    have hin := ht.clc_multicast h ki pc sp tg he (2 * c) hg2 (by omega)
    obtain ⟨hp, -⟩ := issue_facts (c := c) hpre hX ht he hin (by omega)
    rw [hp]
  · have h0 : (X.tr h).countP (clcIssuesTo (Bar.loc L (2 * c) ⟨.clc, 0, true⟩)) = 0 := by
      rw [List.countP_eq_zero]
      intro e he hce
      obtain ⟨ki, hki⟩ := List.mem_iff_getElem?.mp he
      obtain ⟨pce, kind⟩ := e
      cases kind <;> simp [clcIssuesTo] at hce
      case clcIssue sp tg => exact hex ⟨ki, pce, sp, tg, hki⟩
    omega

/-- **An elected scheduler in its exit stage contradicts a reader's poll.** It polled `M > 0`
responses and read the last claiming no CTA (`sched_exit`); the reader, with at least `M` polls,
read the same response after its poll numbered `M - 1` (`AllResponsesAgree`), claiming a CTA. -/
theorem exit_contra (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {g h : Nat}
    (hh : h < L.threads) (hcl : h / L.block / 2 = g / L.block / 2)
    (hclaim : ∀ j pcj pj acqj scj,
      X.get (g, j) = some ⟨pcj, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) pj true acqj scj⟩ →
      ∃ pcr src bs rr, X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩ ∧
        src.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
            false⟩ ∧
        responseOf bs = some rr ∧ Loader.claims rr)
    {sd : Scheduler.D}
    (hσh : V5.Frame.stateAt (code L) X h (X.tr h).length = some (some (.inr (.sched sd))))
    (hex : Scheduler.exitOff sd ≠ none)
    (hpos : 0 < okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h))
    (hle : okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) ≤
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) : False := by
  obtain ⟨j, pcj, pj, acqj, scj, pcr, src, bs, rr, hcnt, hw, hr, hfp, hrr, hnc⟩ :=
    ht.sched_exit hh hσh (exit_site hex) hpos
  obtain ⟨w, pcw, pw, acqw, scw, -, hwev, hwo⟩ := nth_poll (X := X) (g := g)
    (j := (X.tr g).length) (m := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)
    (o := okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) - 1)
    (by rw [List.take_length]; omega)
  obtain ⟨pcr', src', bs', rr', hr', hfp', hrr', hcl'⟩ := hclaim w pcw pw acqw scw hwev
  have hbs := hag (g / L.block / 2) g h w j pcw pcj pw pj pcr' pcr acqw acqj scw scj src' src bs' bs
    rfl hcl hwev hw (by rw [hwo]; omega) hr' hfp' hr hfp
  subst hbs
  rw [hrr] at hrr'
  cases hrr'
  exact hnc hcl'

/-- **A CTA of the reader's cluster whose warp-10 threads have arrived at most `N` times blocks the
reader.** A warp-10 lane without an election is before it (time at most 58); otherwise the warp's
elected lane is a prologue state, a scheduler outside its exit stage (`sched_time`), or stopped
without its exit (`ClusterExitAll`, the reader's single cluster arrival); in its exit stage it would
contradict the reader (`exit_contra`). -/
theorem lane_blocker (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hag : AllResponsesAgree L X)
    (hce : ClusterExitAll L X) {g pc p : Nat} {acq : Bool} {sc : MbarScope} {dg : ThreadD}
    (hg : g < L.threads) (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some dg))
    (hdg : dg.AtClcWait)
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false
      acq sc⟩)
    (hclaim : ∀ j pcj pj acqj scj,
      X.get (g, j) = some ⟨pcj, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) pj true acqj scj⟩ →
      ∃ pcr src bs rr, X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩ ∧
        src.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
            false⟩ ∧
        responseOf bs = some rr ∧ Loader.claims rr)
    {cta : Nat} (hcta : cta < L.grid) (hcc : cta / 2 = g / L.block / 2)
    (hB : ∀ h, h < L.threads → h / L.block = cta → h % L.block / 32 = 10 →
      arrivals (Bar.loc L cta ⟨.clc, 0, true⟩) (X.tr h) ≤
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) :
    ∃ h, h < L.threads ∧ h / L.block / 2 = g / L.block / 2 ∧ h % L.block / 32 = 10 ∧
      X.tr h ≠ [] ∧
      ((∃ d, V5.Frame.stateAt (code L) X h (X.tr h).length = some (some d) ∧ d.exitOff = none ∧
          d.vtime L h (X.tr h) ≤
            blockAt (okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) + 4) ∨
        (V5.Frame.stateAt (code L) X h (X.tr h).length = none ∧ ∀ pc', (X.tr h).getLast? ≠
          some ⟨pc', .exit⟩)) := by
  have hblock := hpre.block
  have hgrid := hpre.grid
  -- the reader's last event fires from a role state: its cluster has started
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hget : X.get (g, ys.length) = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false acq sc⟩ := by
    have h1 : (X.tr g).length - 1 = ys.length := by
      rw [hys]
      simp
    change (X.tr g)[ys.length]? = _
    rw [← h1, ← List.getLast?_eq_getElem?]
    exact hlast
  obtain ⟨r, hσr, -⟩ := wait_role hX ht hg hget rfl
  have hclu : ∀ h, h / L.block / 2 = g / L.block / 2 →
      L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block) := by
    intro h hh'
    simp only [clusterOfCta_eq hpre]
    exact hh'
  have hstart : ∀ h, h < L.threads → h / L.block / 2 = g / L.block / 2 → X.tr h ≠ [] :=
    fun h hh hc => ht.cluster_started hg hget hσr hh (hclu h hc)
  have hcl1 : clArrives (X.tr g) = 1 := by
    rw [ht.cl_phase hg hσg]
    exact clPhase_of_clcWait hdg
  have hnoexit : ∀ h pc', h < L.threads → h / L.block / 2 = g / L.block / 2 →
      (X.tr h).getLast? ≠ some ⟨pc', .exit⟩ := by
    intro h pc' hh hc hl
    have h2 := hce h pc' hh hl g hg (hclu h hc).symm
    omega
  have hblk : 58 ≤ blockAt (okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) + 4 := by
    unfold blockAt
    omega
  by_cases hno : ∃ h, h < L.threads ∧ h / L.block = cta ∧ h % L.block / 32 = 10 ∧
      ∀ j pc mask inst leader, ¬ X.Elect (h, j) pc mask inst leader
  · obtain ⟨h, hh, hhc, hhw, hnoel⟩ := hno
    obtain ⟨d, hσ, -, hex, hvt⟩ := ht.sched_unelected hh hhw hnoel
    have hcl : h / L.block / 2 = g / L.block / 2 := by rw [hhc]; exact hcc
    exact ⟨h, hh, hcl, hhw, hstart h hh hcl, .inl ⟨d, hσ, hex, by omega⟩⟩
  · -- the warp's first lane has an election, which names the warp's elected lane
    have hbt : cta * L.block + 320 < L.threads := by
      unfold Launch.threads
      rw [hblock]
      rw [hblock] at hno
      omega
    have hbc : (cta * L.block + 320) / L.block = cta := by
      rw [hblock]
      omega
    have hbw : (cta * L.block + 320) % L.block / 32 = 10 := by
      rw [hblock]
      omega
    obtain ⟨j0, pc0, mask, inst, leader, hev⟩ : ∃ j pc mask inst leader,
        X.Elect (cta * L.block + 320, j) pc mask inst leader := by
      by_contra hne
      push Not at hne
      exact hno ⟨_, hbt, hbc, hbw, hne⟩
    obtain ⟨h, j', hh, ⟨⟨-, -, hcta'⟩, hwarp⟩, hel'⟩ := elected_of_elect hpre hX hev
    have hhc : h / L.block = cta := by
      rw [← hcta', hbc]
    have hhw : h % L.block / 32 = 10 := by
      rw [← hwarp, hbw]
    have hcl : h / L.block / 2 = g / L.block / 2 := by rw [hhc]; exact hcc
    have helected : ∃ j pc mask inst, X.Elect (h, j) pc mask inst (laneOf L h) :=
      ⟨j', pc0, mask, inst, hel'⟩
    refine ⟨h, hh, hcl, hhw, hstart h hh hcl, ?_⟩
    match hs : V5.Frame.stateAt (code L) X h (X.tr h).length with
    | none => exact .inr ⟨rfl, fun pc' hl => hnoexit h pc' hh hcl hl⟩
    | some none => exact absurd hs (ht.tracked h _ hh)
    | some (some (.inl pd)) =>
      refine .inl ⟨.inl pd, rfl, rfl, ?_⟩
      have := Prologue.site_vtime_le pd.site
      simp only [ThreadD.vtime]
      omega
    | some (some (.inr rr)) =>
      have hrw := ht.role_warp hh le_rfl hs
      rcases rr with l | mm | sd | cs
      · simp only [roleWarp] at hrw
        omega
      · simp only [roleWarp] at hrw
        omega
      · have harr := hB h hh hhc hhw
        rw [← hhc] at harr
        by_cases hx : Scheduler.exitOff sd = none
        · refine .inl ⟨_, rfl, hx, ?_⟩
          have hvt := ht.sched_time hh hs hx harr
          simp only [ThreadD.vtime, schedCount]
          exact hvt
        · exfalso
          have hpos := ht.sched_elected_exit hh helected hs hx
          have hsa := ht.sched_arrivals hh hs
          have hns : sd.site ≠ .clcWait := by
            rcases exit_site hx with h1 | h1 | h1 <;> rw [h1] <;> simp
          simp only [hns, ite_false, Nat.add_zero] at hsa
          exact exit_contra ht hag hh hcl hclaim hs hx hpos (by omega)
      · simp only [roleWarp] at hrw
        omega

/-- **The blocker of a failed response poll.** A reader `g` at its CLC poll, stopped at a failed
poll of its CTA's response barrier whose phase has the poll's parity, is blocked by an undelivered
request of the cluster, or by a warp-10 thread of the cluster that is outside its exit stage with
time at most `blockAt N + 4` (`N` the reader's successful polls), or stopped without its exit. The
barrier's phase is `N` (`reader_phase`); its ledger (`ledger_branches`) bounds the arrivals of the
reader's CTA's scheduler or the leader's requests by `N`, and `lane_blocker` gives the thread. -/
theorem clc_blocked_of (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hv : ReaderValues L X)
    (hag : AllResponsesAgree L X) (hce : ClusterExitAll L X)
    {g pc p : Nat} {acq : Bool} {sc : MbarScope} {before : MBarrier.State} {dg : ThreadD}
    (hg : g < L.threads) (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some dg))
    (hdg : dg.AtClcWait)
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p false
      acq sc⟩)
    (hstate : stateBefore (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩))
      (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)).length = some before)
    (hpar : before.phase % 2 = p % 2) :
    (∃ i s tg, X.ClcIssue i s tg ∧ ¬ ∀ c ∈ tg, c ∈ (X.clc i).notified) ∨
      ∃ h, h < L.threads ∧ h / L.block / 2 = g / L.block / 2 ∧ h % L.block / 32 = 10 ∧
        X.tr h ≠ [] ∧
        ((∃ d, V5.Frame.stateAt (code L) X h (X.tr h).length = some (some d) ∧ d.exitOff = none ∧
            d.vtime L h (X.tr h) ≤
              blockAt (okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) + 4) ∨
          (V5.Frame.stateAt (code L) X h (X.tr h).length = none ∧ ∀ pc', (X.tr h).getLast? ≠
            some ⟨pc', .exit⟩)) := by
  have hblock := hpre.block
  have hph := reader_phase hpre hX ht hag hg hlast hstate hpar
  have hclaim := fun j pcj pj acqj scj
      (hj : X.get (g, j) = some ⟨pcj, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) pj true acqj
        scj⟩) => reader_claims ht hv hg hσg hdg hlast hj
  have hgcta : g / L.block < L.grid := by
    unfold Launch.threads at hg
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  let i : Fin 2 := ⟨g / L.block % 2, Nat.mod_lt _ (by norm_num)⟩
  have hi : 2 * (g / L.block / 2) + i.val < L.grid := by
    show 2 * (g / L.block / 2) + g / L.block % 2 < L.grid
    omega
  have hloc : (slot L (g / L.block / 2)).full i = Bar.loc L (g / L.block) ⟨.clc, 0, true⟩ := by
    show Bar.loc L (2 * (g / L.block / 2) + g / L.block % 2) _ = _
    congr 1
    omega
  have hstate' : stateBefore (X.objects ((slot L (g / L.block / 2)).full i))
      (X.objects ((slot L (g / L.block / 2)).full i)).length = some before := by
    rw [hloc]
    exact hstate
  rcases ledger_branches hpre hX ht (g / L.block / 2) ht.clc_multicast hi hstate' with
    hA | hU | hC
  · right
    refine lane_blocker hpre hX ht hag hce hg hσg hdg hlast hclaim hgcta rfl
      fun h _ _ _ => ?_
    have h1 := arrivals_le_records hpre hX ht (c := g / L.block / 2) (i := i) h
    rw [hloc] at h1 hA
    omega
  · exact .inl hU
  · right
    refine lane_blocker hpre hX ht hag hce hg hσg hdg hlast hclaim (cta := 2 * (g / L.block / 2))
      (by omega) (by omega) fun h hh hhc _ => ?_
    have h1 := arrivals_le_issues hX ht hh (by rw [hhc]; omega)
    have h2 := issues_le_producer hpre hX ht (c := g / L.block / 2) hhc (by omega)
    rw [hhc] at h1
    omega
end
end PTX.Kernels.Fp16Gemm8192.Proof.ClcRing
