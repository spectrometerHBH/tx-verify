-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Ring
public import Lemmas.Protocol.MbarRingBlocker
public import Lemmas.Protocol.RecordCount
public import Mathlib.Algebra.BigOperators.Fin
import Kernels.Fp16Gemm8192.Proof.Protocol.Core
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Order
import Kernels.Fp16Gemm8192.Proof.Support

public section

/-! # The accumulator ring's barriers at the end of the history -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A counted notification of use `s` follows the producer's `s + 1`-th successful empty
poll. -/
theorem fullItems_poll (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j k : Fin 2} {x : Fin 1 × Nat}
    (hx : x ∈ fullItems L X c j k) :
    x.2 < okPolls ((slot L c j).empty 0) (X.tr (producer L X c j)) := by
  obtain ⟨pc, sp, he, htg, -, hc⟩ := fullItems_commit hpre hX ht hx
  have hg := commit_guard hpre hX ht he htg (n := x.2) (by rw [hc])
  exact (MbarRing.Poll.nth_present (X := X)).mp (MbarRing.Round.Slot.present_of_guard hg)

/-- A counted arrival of use `t` follows the producer's `t + 1`-th successful empty poll. -/
theorem emptyItems_poll (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {y : Fin 256 × Nat}
    (hy : y ∈ emptyItems L X c j) :
    y.2 < okPolls ((slot L c j).empty 0) (X.tr (producer L X c j)) := by
  have hgM := (ring hpre hX ht c j).guardM 0 y hy y.2 le_rfl
  obtain ⟨hx, -⟩ := (ring hpre hX ht c j).observes_full hX.depAcyclic
    (MbarRing.Round.Slot.present_of_guard hgM) 0
  exact fullItems_poll hpre hX ht hx

/-- A counted notification of use `s ≥ 1` on consumer `b`'s full barrier follows `b`'s `s`-th
successful full poll. -/
theorem fullItems_cons (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {b : Fin 256} {x : Fin 1 × Nat}
    (hx : x ∈ fullItems L X c j ((slot L c j).owner b)) :
    x.2 ≤ okPolls ((slot L c j).full ((slot L c j).owner b)) (X.tr (consumerOf L c j b)) := by
  rcases Nat.eq_zero_or_pos x.2 with h0 | hpos
  · omega
  have hg := (ring hpre hX ht c j).guardP _ x hx x.2 hpos le_rfl
  obtain ⟨hy, -⟩ := (ring hpre hX ht c j).observes_empty hX.depAcyclic (n := x.2 - 1)
    (by rw [Nat.sub_add_cancel hpos]; exact MbarRing.Round.Slot.present_of_guard hg) b
  have hgM := (ring hpre hX ht c j).guardM 0 (b, x.2 - 1) hy (x.2 - 1) le_rfl
  have : x.2 - 1 < okPolls ((slot L c j).full ((slot L c j).owner b)) (X.tr (consumerOf L c j b)) :=
    (MbarRing.Poll.nth_present (X := X)).mp (MbarRing.Round.Slot.present_of_guard hgM)
  omega

/-- The arrival units of a buffer's barrier, by its fault-free arrivals' positions. -/
theorem units_card {j : Fin 2} {m : Loc} (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {f : Bool} {cta : Nat} (hm : m = Bar.loc L cta ⟨.acc, j.val, f⟩) :
    unitsBefore (X.objects m) (X.objects m).length =
      ((Finset.range (X.objects m).length).filter
        (fun i => ((X.objects m)[i]?).any isArrival = true)).card := by
  subst hm
  rw [unitsBefore, units_eq_isArrival hX ht _ (fun r hr => List.mem_of_mem_take hr),
    MbarRing.Slot.countP_take_card]

/-- **The empty barrier's phase.** After all its records, buffer `j`'s empty barrier has
completed at most as many phases as the producer's successful polls of it. -/
theorem empty_phase_le (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {st : State}
    (hst : stateBefore (X.objects ((slot L c j).empty 0))
      (X.objects ((slot L c j).empty 0)).length = some st) :
    st.phase ≤ okPolls ((slot L c j).empty 0) (X.tr (producer L X c j)) := by
  have hch := X.objects_checked hX ((slot L c j).empty 0)
  have hni := objects_noInval hX ht ((slot L c j).empty 0)
  obtain ⟨hp, hu⟩ := (hch.accounted hni le_rfl).2 st hst
  have hexp := expected_eq (cta := 2 * c) (f := false) hpre hX ht _ st hst
  change st.expected = 256 at hexp
  have hle := MbarRing.Round.units_le_of_uses hch
    (fun y : Fin 256 × Nat => arriveRef L X c j y.1 y.2) (emptyItems L X c j)
    (i := (X.objects ((slot L c j).empty 0)).length)
    (fun k' r' n tx' hr' hf' ha' => (empty_count hpre hX ht k' r' n tx' hr' hf' ha').1)
    (fun k' _ r' n tx' hr' hf' ha' => (empty_count hpre hX ht k' r' n tx' hr' hf' ha').2)
  have hc := MbarRing.Round.card_le_of_uses (emptyItems L X c j)
    (Q := okPolls ((slot L c j).empty 0) (X.tr (producer L X c j)))
    (fun y hy => emptyItems_poll hpre hX ht hy)
  simp only [Fintype.card_fin] at hc
  rw [hexp] at hp hu
  have : 256 * st.phase ≤ 256 * okPolls ((slot L c j).empty 0) (X.tr (producer L X c j)) := by
    rw [Nat.mul_succ] at hu
    omega
  exact Nat.le_of_mul_le_mul_left this (by norm_num)

/-- **A full barrier's phase.** After all its records, consumer `b`'s full barrier has
completed at most one more phase than `b`'s successful polls of it. -/
theorem full_phase_le (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {b : Fin 256} {st : State}
    (hst : stateBefore (X.objects ((slot L c j).full ((slot L c j).owner b)))
      (X.objects ((slot L c j).full ((slot L c j).owner b))).length = some st) :
    st.phase ≤ okPolls ((slot L c j).full ((slot L c j).owner b))
      (X.tr (consumerOf L c j b)) + 1 := by
  have hch := X.objects_checked hX ((slot L c j).full ((slot L c j).owner b))
  have hni := objects_noInval hX ht ((slot L c j).full ((slot L c j).owner b))
  obtain ⟨hp, hu⟩ := (hch.accounted hni le_rfl).2 st hst
  have hexp := expected_eq (cta := 2 * c + b.val / 128) (f := true) hpre hX ht _ st hst
  change st.expected = 1 at hexp
  have hle := MbarRing.Round.units_le_of_uses hch
    (fun x : Fin 1 × Nat => notifyRef L X c j ((slot L c j).owner b) x.2)
    (fullItems L X c j ((slot L c j).owner b))
    (i := (X.objects ((slot L c j).full ((slot L c j).owner b))).length)
    (fun k' r' n tx' hr' hf' ha' => (full_count hpre hX ht k' r' n tx' hr' hf' ha').1)
    (fun k' _ r' n tx' hr' hf' ha' => by
      obtain ⟨-, x, hx, hid⟩ := full_count hpre hX ht k' r' n tx' hr' hf' ha'
      exact ⟨x, (Finset.mem_filter.mp hx).1, hid⟩)
  have hc := MbarRing.Round.card_le_of_uses (fullItems L X c j ((slot L c j).owner b))
    (Q := okPolls ((slot L c j).full ((slot L c j).owner b)) (X.tr (consumerOf L c j b)) + 1)
    (fun x hx => Nat.lt_succ_of_le (fullItems_cons hpre hX ht hx))
  simp only [Fintype.card_fin] at hc
  rw [hexp] at hp hu
  omega

/-- An arrival of consumer `b`'s trace on the empty barrier is a counted arrival. -/
theorem emptyItems_of_arrival (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {b : Fin 256} {t : Nat}
    (h : t < arrivals ((slot L c j).empty 0) (X.tr (consumerOf L c j b))) :
    (b, t) ∈ emptyItems L X c j := by
  classical
  have h' : t + 1 ≤ ((X.tr (consumerOf L c j b)).take (X.tr (consumerOf L c j b)).length).countP
      (arrivesOn ((slot L c j).empty 0)) := by
    rw [List.take_length]; exact h
  obtain ⟨hlt, e, he, hp⟩ := nthEv_lt h'
  obtain ⟨pc, kind⟩ := e
  cases kind with
  | arrive m tx cnt rel sc =>
    have hm : m = (slot L c j).empty 0 := by simpa [sourceArrive] using hp
    subst hm
    have hact : objectAction X X.async ((slot L c j).empty 0) (arriveRef L X c j b t) =
        some (.arrive cnt tx) := by simp [arriveRef, arriveAt, objectAction, he]
    obtain ⟨r, hr, hid⟩ := (hX.tma.2.2.1 _).2.2 _ _ hact
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_allCons b,
      Finset.mem_range.mpr ?_⟩, r, hr, hid, fault_free hpre hX ht c j
        ((slot L c j).empty_mem 0) r hr⟩
    have h1 : t ≤ arrivals ((slot L c j).empty 0) (X.tr (consumerOf L c j b)) := h.le
    have h2 : arrivals ((slot L c j).empty 0) (X.tr (consumerOf L c j b)) ≤
        (X.tr (consumerOf L c j b)).length := List.countP_le_length
    have h3 := len_le_consBound L X c j b
    simp only
    omega
  | _ => simp [sourceArrive] at hp

/-- Distinct counted arrivals have distinct records. -/
theorem arriveRef_inj (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} :
    Set.InjOn (fun y : Fin 256 × Nat => arriveRef L X c j y.1 y.2) (emptyItems L X c j) := by
  intro y hy y' hy' he
  simp only [arriveRef, Ref.thread.injEq, Prod.mk.injEq] at he
  have hb := consumerOf_inj (L := L) (by rw [hpre.block]; omega) he.1
  obtain ⟨-, -, -, h1, hc1⟩ := emptyItems_arrive hX ht hy
  obtain ⟨-, -, -, h2, hc2⟩ := emptyItems_arrive hX ht hy'
  have h2' : arriveAt L X c j y'.1 y.2 = arriveAt L X c j y'.1 y'.2 := hb ▸ he.2
  rw [hb, h2'] at hc1
  exact Prod.ext hb (hc1.symm.trans hc2)

/-- A counted arrival's record is a fault-free arrival without bytes. -/
theorem emptyItems_record (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {c : Nat} {j : Fin 2} {y : Fin 256 × Nat} (hy : y ∈ emptyItems L X c j) :
    ∃ (i : Nat) (r : Record Ref), (X.objects ((slot L c j).empty 0))[i]? = some r ∧
      r.id = arriveRef L X c j y.1 y.2 ∧
      isArrival r = true := by
  obtain ⟨r, hr, hid, hf⟩ := emptyItems_mem hy
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨pc, rel, sc, he, -⟩ := emptyItems_arrive hX ht hy
  have h := ((hX.tma.2.2.1 _).2.1 r hr).1
  rw [hid, arriveRef] at h
  simp [objectAction, he] at h
  exact ⟨i, r, hi, hid, (isArrival_iff r).mpr ⟨h.symm, hf⟩⟩
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # Who blocks an MMA warp at its accumulator-empty wait -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The accumulator-empty blocker.** An MMA thread `g` of warp `8 + j` of the leader CTA,
stopped at a failed poll of its buffer's empty barrier whose phase is not ready for its parity,
has polled successfully once more than the barrier's phase; and some consumer of the buffer has
arrived on the barrier exactly the barrier's phase many times. -/
theorem acc_blocker (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g : Nat} (hg : g < L.threads) {c : Nat} {j : Fin 2}
    (hc : g / L.block = 2 * c) (hw : g % L.block / 32 = 8 + j.val) {d : ThreadD}
    (hσp : V5.Frame.stateAt (code L) X g ((X.tr g).length - 1) = some (some d))
    {pc p : Nat} {acq : Bool} {sc : MbarScope}
    (hlast : (X.tr g).getLast? = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.acc, j.val, false⟩) p false acq sc⟩)
    {before : State}
    (hstate : stateBefore (X.objects (Bar.loc L (g / L.block) ⟨.acc, j.val, false⟩))
      (X.objects (Bar.loc L (g / L.block) ⟨.acc, j.val, false⟩)).length = some before)
    (hpar : before.phase % 2 = p % 2) :
    before.phase + 1 = okPolls (Bar.loc L (g / L.block) ⟨.acc, j.val, false⟩) (X.tr g) ∧
    ∃ b : Fin 256, arrivals (Bar.loc L (g / L.block) ⟨.acc, j.val, false⟩)
      (X.tr (consumerOf L c j b)) = before.phase := by
  classical
  have hblock := hpre.block
  have hE : Bar.loc L (g / L.block) ⟨.acc, j.val, false⟩ = (slot L c j).empty 0 := by
    rw [hc]
    rfl
  rw [hE] at hlast hstate ⊢
  have hch := X.objects_checked hX ((slot L c j).empty 0)
  have hni := objects_noInval hX ht ((slot L c j).empty 0)
  -- the failed poll is the last event, after the successful polls `ys`
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : (X.tr g).length - 1 = ys.length := by
    rw [hys]
    simp
  have htake : (X.tr g).take ((X.tr g).length - 1) = ys := by
    rw [hlen, hys, List.take_left' rfl]
  have hok : okPolls ((slot L c j).empty 0) (X.tr g) = okPolls ((slot L c j).empty 0) ys := by
    rw [hys, okPolls_snoc]
    simp [okPoll, sourceWaitSuccess]
  have hget : X.get (g, (X.tr g).length - 1) = some
      ⟨pc, .wait ((slot L c j).empty 0) p false acq sc⟩ := by
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  have hj := j.isLt
  have hpoll := ht.poll_parity (b := ⟨.acc, j.val, false⟩) (cta := 2 * c) hg hget hσp rfl hj
  have hpoll' : p % 2 = (okPolls ((slot L c j).empty 0) (X.tr g) + 1) % 2 := by
    rw [hok, ← htake]
    exact hpoll
  have hgsel : producerThread L c j g = true := by
    simp only [producerThread, decide_eq_true_eq]
    exact ⟨hc, hw⟩
  have hle := empty_phase_le hpre hX ht hstate
  -- the polling thread is the producer
  have hgp : g = producer L X c j := by
    by_cases hN : 0 < okPolls ((slot L c j).empty 0) (X.tr g)
    · obtain ⟨jj, pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X) (g := g)
        (k := (X.tr g).length) (m := (slot L c j).empty 0) (by rw [List.take_length]; exact hN)
      exact producer_eq hX ht hgsel he'
    · by_cases hM : 0 < okPolls ((slot L c j).empty 0) (X.tr (producer L X c j))
      · obtain ⟨jj, pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X)
          (g := producer L X c j) (k := (X.tr (producer L X c j)).length)
          (m := (slot L c j).empty 0) (by rw [List.take_length]; exact hM)
        have hps := producer_thread (X := X) hpre c j
        simp only [producerThread, decide_eq_true_eq] at hps
        exact mma_unique hX ht (hc.trans hps.1.symm) (hw.trans hps.2.symm) (by omega) hget he'
          rfl rfl
      · omega
  rw [← hgp] at hle
  set N := okPolls ((slot L c j).empty 0) (X.tr g) with hNdef
  -- the latest successful poll found phase `N - 1`
  have hge : N - 1 ≤ before.phase := by
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · omega
    have hlt : N - 1 < okPolls ((slot L c j).empty 0) (X.tr (producer L X c j)) := by
      rw [← hgp]; omega
    obtain ⟨k, w, hk, -, -, -, st, hst, hph⟩ := prod_poll_phase hpre hX ht (n := N - 1) (by omega)
      hlt
    obtain ⟨s2, hs2, hmono⟩ := hch.phase_mono hni (List.getElem?_eq_some_iff.mp hk).1.le le_rfl hst
    rw [hstate] at hs2
    cases hs2
    omega
  have hT : before.phase + 1 = N := by omega
  refine ⟨hT, ?_⟩
  -- every consumer arrived at least `before.phase` times
  have hlo : ∀ b : Fin 256, before.phase ≤
      arrivals ((slot L c j).empty 0) (X.tr (consumerOf L c j b)) := by
    intro b
    rcases Nat.eq_zero_or_pos before.phase with h0 | hpos
    · omega
    have hpres : X.RefPresent (.thread ((ring hpre hX ht c j).wE 0 (before.phase - 1 + 1))) := by
      refine (MbarRing.Poll.nth_present (X := X)).mpr ?_
      rw [← hgp]
      omega
    obtain ⟨hy, -⟩ := ((ring hpre hX ht c j).content_empty hX.depAcyclic hpres).2 b
    obtain ⟨pca, rel, sca, he, hcnt⟩ := emptyItems_arrive hX ht hy
    have h1 := countP_take_succ (p := arrivesOn ((slot L c j).empty 0)) he (by simp [sourceArrive])
    have h2 := countP_take_mono (p := arrivesOn ((slot L c j).empty 0)) (X.tr (consumerOf L c j b))
      (show arriveAt L X c j b (before.phase - 1) + 1 ≤ (X.tr (consumerOf L c j b)).length from
        len_of_get he)
    rw [List.take_length] at h2
    change arrivals _ _ = _ at hcnt
    unfold arrivals at hcnt ⊢
    simp only at hcnt h1
    omega
  by_contra hne
  push Not at hne
  have hge' : ∀ b : Fin 256, before.phase + 1 ≤
      arrivals ((slot L c j).empty 0) (X.tr (consumerOf L c j b)) := fun b => by
    have := hlo b
    have := hne b
    omega
  -- then the barrier has `256 · (phase + 1)` counted arrivals, completing its phase
  let T : Finset (Fin 256 × Nat) := allCons ×ˢ Finset.range (before.phase + 1)
  have hTS : ∀ y ∈ T, y ∈ emptyItems L X c j := fun y hy => by
    obtain ⟨-, hy2⟩ := Finset.mem_product.mp hy
    have := hge' y.1
    exact emptyItems_of_arrival hpre hX ht (by rw [Finset.mem_range] at hy2; omega)
  have hcard := card_le_positions (log := X.objects ((slot L c j).empty 0)) T
    (fun y => arriveRef L X c j y.1 y.2)
    ((arriveRef_inj hpre hX ht).mono (fun y hy => hTS y hy))
    ((Finset.range (X.objects ((slot L c j).empty 0)).length).filter
      (fun i => ((X.objects ((slot L c j).empty 0))[i]?).any isArrival = true))
    (fun y hy => by
      obtain ⟨i, r, hi, hid, harr⟩ := emptyItems_record hX ht (hTS y hy)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1,
        by simp [hi, harr]⟩, r, hi, hid⟩)
  rw [← units_card hX ht (m := (slot L c j).empty 0) (j := j) (cta := 2 * c) (f := false)
    rfl] at hcard
  have hTc : T.card = 256 * (before.phase + 1) := by
    rw [Finset.card_product, card_allCons, Finset.card_range]
  have hlt := MbarRing.Blocker.units_lt hch hni hstate (tx_zero_acc (cta := 2 * c) (f := false)
    hX ht hstate)
  have hexp := expected_eq (cta := 2 * c) (f := false) hpre hX ht _ before hstate
  change before.expected = 256 at hexp
  rw [hexp] at hlt
  rw [unitsBefore, List.take_length] at hcard
  have hinc := incrementsBefore_zero hX ht ((slot L c j).empty 0)
  omega
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The accumulator-empty witness of an MMA leader's failed poll -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
/-- A successful poll's ordinal: the `r`-th successful poll of `m` (counting from zero) is an event
of the trace, and the successful polls before it are `r`. -/
theorem okPolls_ordinal {m : Loc} (es : List Event) {r : Nat} (hr : r < okPolls m es) :
    ∃ j e, es[j]? = some e ∧ okPoll m e = true ∧ okPolls m (es.take j) = r := by
  induction es generalizing r with
  | nil => simp [okPolls] at hr
  | cons a t ih =>
    by_cases ha : okPoll m a = true
    · have e2 : okPolls m (a :: t) = okPolls m t + 1 := by simp [okPolls, ha]
      cases r with
      | zero =>
        refine ⟨0, a, by simp, ha, ?_⟩
        simp [okPolls]
      | succ r =>
        have hr' : r < okPolls m t := by
          rw [e2] at hr
          omega
        obtain ⟨j, e, hj, he, hjr⟩ := ih hr'
        have e1 : okPolls m (a :: t.take j) = okPolls m (t.take j) + 1 := by
          simp [okPolls, ha]
        refine ⟨j + 1, e, by simpa using hj, he, ?_⟩
        rw [List.take_succ_cons, e1, hjr]
    · have ha' : okPoll m a = false := by simpa using ha
      have e2 : okPolls m (a :: t) = okPolls m t := by simp [okPolls, ha']
      have hr' : r < okPolls m t := by
        rw [e2] at hr
        exact hr
      obtain ⟨j, e, hj, he, hjr⟩ := ih hr'
      have e1 : okPolls m (a :: t.take j) = okPolls m (t.take j) := by simp [okPolls, ha']
      refine ⟨j + 1, e, by simpa using hj, he, ?_⟩
      rw [List.take_succ_cons, e1]
      exact hjr

/-- The successful polls of a prefix one event longer: one more when the event is a successful
poll. -/
theorem okPolls_take_succ {m : Loc} (es : List Event) {j : Nat} {e : Event}
    (hj : es[j]? = some e) :
    okPolls m (es.take (j + 1)) = okPolls m (es.take j) + (if okPoll m e then 1 else 0) := by
  rw [List.take_add_one, hj]
  exact okPolls_snoc m _ e

/-- The successful polls of a prefix are at most those of the whole trace. -/
theorem okPolls_take_le {m : Loc} (es : List Event) (k : Nat) :
    okPolls m (es.take k) ≤ okPolls m es := by
  have h := congrArg (okPolls m) (List.take_append_drop k es)
  unfold okPolls at h ⊢
  rw [List.countP_append] at h
  omega

/-- A consumer in an exit-stage site has no tile open, and holds no accumulator. -/
theorem exit_counts {c : Consumer.D} (hx : Consumer.exitOff c ≠ none) :
    Consumer.tileOpen c = 0 ∧ Consumer.holds c = 0 := by
  unfold Consumer.exitOff at hx
  unfold Consumer.tileOpen Consumer.holds
  cases hs : c.site <;> simp_all

/-- **A consumer in its exit stage is not the blocker.** Its response polls are its arrivals,
which are the barrier's phase, while the MMA leader, which is at its accumulator-empty wait with
one more response poll than its phase, reads the response the consumer reads claimless, and claims
every response it reads. -/
theorem exit_excluded {L : Launch} {X : Execution}
    (ht : ThreadFacts L X) (hub : ¬ HasUb X) (hagree : AllResponsesAgree L X)
    (hcl : MmaWorkingClaims L X) {g : Nat} {mm : Mma.D} (hg : g < L.threads)
    (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma mm))))
    (hs : mm.site = .accWait) (hlead : g / L.block % 2 = 0)
    {h : Nat} {c : Consumer.D} (hh : h < L.threads) (hsame : h / L.block / 2 = g / L.block / 2)
    (hwg : h % L.block / 32 / 4 = mm.w % 2) {before : Nat}
    (hP : arrivals (Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩) (X.tr h) = before)
    (hPg : before + 1 = okPolls (Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩) (X.tr g))
    (hσh : V5.Frame.stateAt (code L) X h (X.tr h).length = some (some (.inr (.cons c))))
    (hx : Consumer.exitOff c ≠ none) : False := by
  have hub' : ∀ k pc f, X.get (h, k) ≠ some ⟨pc, .ub f⟩ :=
    fun k pc f hk => hub ⟨(h, k), pc, f, hk⟩
  have hgg : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩ :=
    fun k pc f hk => hub ⟨(g, k), pc, f, hk⟩
  -- the consumer's counts at its exit stage: its response polls are its arrivals
  have hcons := ht.cons_tiles hh hub' hσh
  have hcount := ht.cons_acc_count hh hσh
  have hloc : Bar.loc L (2 * (h / L.block / 2)) ⟨.acc, Consumer.tidOf L h / 32 / 4, false⟩ =
      Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩ := by
    have h1 : 2 * (h / L.block / 2) = g / L.block := by omega
    have h2 : Consumer.tidOf L h / 32 / 4 = mm.w % 2 := hwg
    rw [h1, h2]
  obtain ⟨hx1, hx2⟩ := exit_counts hx
  rw [hcount, hloc, hP] at hcons
  have hokh : okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) = before := by
    omega
  -- the consumer's claimless read, after its `j`-th successful response poll
  obtain ⟨j, pc, p, acq, sc, pcr, src, bs, rr, hwj, hrj, hsf, hresp, hcl2⟩ :=
    ht.cons_exit_read hh hσh hx
  have hpoll_j : okPoll (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩)
      ⟨pc, .wait (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ = true := by
    simp [okPoll, sourceWaitSuccess]
  have hjk := okPolls_take_succ (m := Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) hwj
  have hjk' : okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take (j + 1)) =
      okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take j) + 1 := by
    rw [hjk, hpoll_j]
    simp
  have hle := okPolls_take_le (m := Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) (X.tr h) (j + 1)
  -- the MMA leader's response polls: one more than its phase, and one more after its claims
  have hmc := ht.mma_acc_count hg hgg hσg
  have hmc2 := hmc.2
  simp [hs] at hmc2
  have hcl' := hcl g mm hg hσg hs
  have hgo : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) = before + 2 := by
    rw [hcl'.2]
    omega
  have hr_lt : okPolls (Bar.loc L (h / L.block) ⟨.clc, 0, true⟩) ((X.tr h).take j) <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
    omega
  -- the MMA leader's successful response poll with the same ordinal
  obtain ⟨jm, e, hjm, hokm, hordm⟩ :=
    okPolls_ordinal (m := Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) hr_lt
  obtain ⟨pcm, km⟩ := e
  obtain ⟨pm, acqm, scm, hkm⟩ := okPoll_wait_form hokm
  dsimp only at hkm
  subst hkm
  -- this poll is not the MMA leader's latest: the consumer's poll before its read is below the
  -- phase
  have hcnt : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take jm) + 1 <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
    omega
  obtain ⟨pcr2, src2, bs2, rr2, hrd2, hsf2, hresp2, hclaim2⟩ :=
    hcl'.1 jm pcm pm acqm scm hjm hcnt
  have hbs := hagree (g / L.block / 2) h g j jm pc pcm p pm pcr pcr2 acq acqm sc scm src src2 bs bs2
    hsame rfl hwj hjm hordm.symm hrj hsf hrd2 hsf2
  have hrr : rr = rr2 := by
    have h3 : responseOf bs2 = some rr := by
      rw [← hbs]
      exact hresp
    exact Option.some.inj (h3.symm.trans hresp2)
  exact hcl2 (by rw [hrr]; exact hclaim2)

/-- **The accumulator-empty witness.** At a failed poll of an MMA leader's accumulator-empty
barrier whose phase is not ready for its parity, the MMA thread has polled successfully once more
than the barrier's phase; and a consumer of its cluster in the buffer's warp group has arrived on
the barrier as many times as the phase, and has not exited nor entered its exit stage. -/
theorem accEmptyWitness {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hub : ¬ HasUb X) (hagree : AllResponsesAgree L X) (hcl : MmaWorkingClaims L X) :
    AccEmptyWitness L X := by
  intro g mm pc sc before hg hlead hσg hs hlast hstate hpar
  have hexit := clusterExitAll hpre hX ht
  -- the MMA thread's warp is warp 8 or 9 of its CTA
  have hwarp := ht.role_warp hg (le_refl _) hσg
  simp only [roleWarp] at hwarp
  obtain ⟨hwmm, hwr⟩ := hwarp
  have hne : X.tr g ≠ [] := by
    intro he
    rw [he] at hlast
    simp at hlast
  have hget : X.get (g, (X.tr g).length - 1) =
      some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩) mm.ap false true sc⟩ := by
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  -- the state before the failed poll is a state of the thread (not undefined behaviour)
  obtain ⟨d, hd⟩ : ∃ d, V5.Frame.stateAt (code L) X g ((X.tr g).length - 1) = some (some d) := by
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget nofun
    exact ⟨d, hσ⟩
  have hj : mm.w % 2 < 2 := Nat.mod_lt _ (by decide)
  have hc : g / L.block = 2 * (g / L.block / 2) := by omega
  have hw : g % L.block / 32 = 8 + mm.w % 2 := by omega
  obtain ⟨hT, b, hbarr⟩ :=
    TmemRing.acc_blocker hpre hX ht hg (j := ⟨mm.w % 2, hj⟩) hc hw hd hlast hstate hpar
  have hT' : before.phase + 1 = okPolls (Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩)
    (X.tr g) :=
    hT
  -- the consumer `k` of the buffer, in the leader's cluster and the buffer's warp group
  have hb256 : 256 ≤ L.block := by
    rw [hpre.block]
    norm_num
  have hblock : 0 < L.block := by omega
  have hdiv := TmemRing.consumerOf_div hb256 (g / L.block / 2) ⟨mm.w % 2, hj⟩ b
  have hmod := TmemRing.consumerOf_mod hb256 (g / L.block / 2) ⟨mm.w % 2, hj⟩ b
  generalize TmemRing.consumerOf L (g / L.block / 2) ⟨mm.w % 2, hj⟩ b = k at hdiv hmod hbarr
  have hdiv' : k / L.block = 2 * (g / L.block / 2) + b.val / 128 := hdiv
  have hmod' : k % L.block = 128 * (mm.w % 2) + b.val % 128 := hmod
  have hbarr' : arrivals (Bar.loc L (g / L.block) ⟨.acc, mm.w % 2, false⟩) (X.tr k) =
      before.phase := hbarr
  have hb1 := b.isLt
  have hgrid : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    rw [Nat.div_lt_iff_lt_mul hblock]
    exact this
  rw [hpre.grid] at hgrid
  have hkd : k / L.block < L.grid := by
    rw [hdiv', hpre.grid]
    omega
  have hk : k < L.threads := (Nat.div_lt_iff_lt_mul hblock).mp hkd
  have hsame : k / L.block / 2 = g / L.block / 2 := by
    rw [hdiv']
    omega
  have hwg : k % L.block / 32 / 4 = mm.w % 2 := by
    rw [hmod']
    omega
  have hk32 : k % L.block / 32 < 8 := by
    rw [hmod']
    omega
  -- the consumer has not exited: its exit would make its cluster's arrivals two, while the
  -- MMA thread's are its phase one
  have hnx : ∀ pc', (X.tr k).getLast? ≠ some ⟨pc', .exit⟩ := by
    intro pc' hx
    have h2 := hexit k pc' hk hx g hg (by
      rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre]
      omega)
    have h1 := ht.cl_phase hg hσg
    simp [ThreadD.clPhase, hs] at h1
    omega
  -- the consumer is outside its exit stage: a consumer in its exit stage is excluded
  have hexo : ∀ d', V5.Frame.stateAt (code L) X k (X.tr k).length = some (some d') → d'.exitOff =
    none := by
    intro d' hd'
    cases d' with
    | inl p => rfl
    | inr r =>
      have hrw := ht.role_warp hk (le_refl _) hd'
      cases r with
      | loader l =>
        simp only [roleWarp] at hrw
        exact absurd hrw (by omega)
      | mma m' =>
        simp only [roleWarp] at hrw
        exact absurd hrw.2 (by omega)
      | sched s =>
        simp only [roleWarp] at hrw
        exact absurd hrw (by omega)
      | cons c =>
        by_contra hne'
        exact exit_excluded ht hub hagree hcl hg hσg hs hlead hk hsame hwg hbarr' hT' hd' hne'
  exact ⟨hT', k, hk, hsame, hwg, hbarr', hnx, hexo⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # Who blocks a consumer at its accumulator-full wait -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **The phase of a consumer's failed accumulator-full poll.** A consumer thread `g` of buffer `j`
in cluster `c`, whose CTA is the `k`-th of the cluster, stopped at a failed poll of its CTA's full
barrier of the buffer, whose phase has the poll's parity: the barrier's phase is its successful
polls on it. -/
theorem cons_phase (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X)
    {g : Nat} (hg : g < L.threads) {c : Nat} {j k : Fin 2}
    (hc : g / L.block / 2 = c) (hw : g % L.block / 32 / 4 = j.val)
    (hk : g / L.block = 2 * c + k.val)
    {d : ThreadD} {pc p : Nat} {acq : Bool} {sc : MbarScope}
    (hσp : V5.Frame.stateAt (code L) X g ((X.tr g).length - 1) = some (some d))
    (hlast : (X.tr g).getLast? = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.acc, j.val, true⟩) p false acq sc⟩)
    {before : State}
    (hstate : stateBefore (X.objects (Bar.loc L (g / L.block) ⟨.acc, j.val, true⟩))
      (X.objects (Bar.loc L (g / L.block) ⟨.acc, j.val, true⟩)).length = some before)
    (hpar : before.phase % 2 = p % 2) :
    before.phase = okPolls (Bar.loc L (g / L.block) ⟨.acc, j.val, true⟩) (X.tr g) := by
  have hblock := hpre.block
  -- the consumer of buffer `j` in thread `g`'s position
  set b : Fin 256 := ⟨(g / L.block - 2 * c) * 128 + g % L.block % 128, by omega⟩ with hbdef
  have hgb : consumerOf L c j b = g := consumerOf_of hc hw
  have hown : (slot L c j).owner b = k := Fin.ext (by simp only [slot, hbdef]; omega)
  have hF : (slot L c j).full ((slot L c j).owner b) =
      Bar.loc L (g / L.block) ⟨.acc, j.val, true⟩ := by
    rw [hown]
    show Bar.loc L (2 * c + k.val) ⟨.acc, j.val, true⟩ = _
    rw [← hk]
  rw [← hF] at hlast hstate ⊢
  rw [← hgb] at hlast hσp ⊢
  have hch := X.objects_checked hX ((slot L c j).full ((slot L c j).owner b))
  have hni := objects_noInval hX ht ((slot L c j).full ((slot L c j).owner b))
  -- the failed poll is the last event, after the successful polls `ys`
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : (X.tr (consumerOf L c j b)).length - 1 = ys.length := by
    rw [hys]
    simp
  have htake : (X.tr (consumerOf L c j b)).take ((X.tr (consumerOf L c j b)).length - 1) = ys := by
    rw [hlen, hys, List.take_left' rfl]
  have hok : okPolls ((slot L c j).full ((slot L c j).owner b)) (X.tr (consumerOf L c j b)) =
      okPolls ((slot L c j).full ((slot L c j).owner b)) ys := by
    rw [hys, okPolls_snoc]
    simp [okPoll, sourceWaitSuccess]
  have hget : X.get (consumerOf L c j b, (X.tr (consumerOf L c j b)).length - 1) = some
      ⟨pc, .wait ((slot L c j).full ((slot L c j).owner b)) p false acq sc⟩ := by
    change (X.tr (consumerOf L c j b))[(X.tr (consumerOf L c j b)).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  have hpoll := ht.poll_parity (b := ⟨.acc, j.val, true⟩) (cta := 2 * c + b.val / 128)
    (hgb ▸ hg) hget hσp rfl j.isLt
  have hpoll' : p % 2 = okPolls ((slot L c j).full ((slot L c j).owner b))
      (X.tr (consumerOf L c j b)) % 2 := by
    rw [hok, ← htake]
    exact hpoll
  have hle := full_phase_le hpre hX ht hstate
  -- the latest successful poll found phase `T`
  have hge : okPolls ((slot L c j).full ((slot L c j).owner b)) (X.tr (consumerOf L c j b)) ≤
      before.phase := by
    rcases Nat.eq_zero_or_pos (okPolls ((slot L c j).full ((slot L c j).owner b))
      (X.tr (consumerOf L c j b))) with h0 | hpos
    · omega
    obtain ⟨k', w, hk', -, -, -, st, hst, hph⟩ := cons_poll_phase hpre hX ht (c := c) (j := j)
      (b := b)
      (t := okPolls ((slot L c j).full ((slot L c j).owner b)) (X.tr (consumerOf L c j b)) - 1)
      (by omega)
    obtain ⟨s2, hs2, hmono⟩ := hch.phase_mono hni (List.getElem?_eq_some_iff.mp hk').1.le le_rfl hst
    rw [hstate] at hs2
    cases hs2
    omega
  omega

/-- **The arrivals of a full barrier at its phase.** When the barrier is in phase `before.phase`, it
has received exactly that many notifications: each completes one phase, as the barrier's
transaction counter stays zero (`tx_zero_acc`), so one arrival is pending
(`MbarRing.Blocker.units_eq_phase`). -/
theorem full_arrivals (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X)
    {c : Nat} {j k : Fin 2} {before : State}
    (hstate : stateBefore (X.objects ((slot L c j).full k))
      (X.objects ((slot L c j).full k)).length = some before) :
    (X.objects ((slot L c j).full k)).countP isArrival = before.phase := by
  have hch := X.objects_checked hX ((slot L c j).full k)
  have hni := objects_noInval hX ht ((slot L c j).full k)
  have hexp := expected_eq (cta := 2 * c + k.val) (f := true) hpre hX ht _ before hstate
  change before.expected = 1 at hexp
  have hun : arrivalUnits (X.objects ((slot L c j).full k)) =
      (X.objects ((slot L c j).full k)).countP isArrival :=
    units_eq_isArrival (cta := 2 * c + k.val) (f := true) hX ht _ (fun r hr => hr)
  rw [← hun]
  exact MbarRing.Blocker.units_eq_phase hch hni hstate
    (tx_zero_acc (cta := 2 * c + k.val) (f := true) hX ht hstate) hexp
    (incrementsBefore_zero hX ht _)

/-- **An MMA thread's rank bound.** Outside the exit stage, an MMA thread's next event ranks at most
`blockAt N + 4160`, where `N` is its accumulator commits: its time is the block of its task
(`mmaCount / 128`, one task per 128 input commits), and the accumulator commit comes after the
task's 128 input commits, at the block of the task it commits (`Mma.vtime`). -/
theorem mma_vtime_le {m : Mma.D} {D N : Nat}
    (hN : N + (if m.site = .accCommit then 1 else 0) = D / 128) (hx : Mma.exitOff m = none) :
    Mma.vtime D m ≤ blockAt N + 4160 := by
  have hD : D % 128 < 128 := Nat.mod_lt _ (by norm_num)
  unfold Mma.vtime
  simp only [blockAt, ringAt, blockSpan]
  cases hs : m.site <;> simp [Mma.exitOff, hs] at hN hx ⊢ <;> omega

/-- **Commits leave notifications on the accumulator-full barrier.** With every commit notified,
the accumulator commits of MMA thread `h` to its leader CTA's buffer-`j` full barrier are at most
the notifications on the full barrier of CTA `h / L.block + a`, for either CTA `a` of the cluster.
Each commit notifies both CTAs (`htarget`, the commit's target by rank), and its notification is a
record of its own identity in the barrier's history. -/
theorem commits_counted_acc (hobj : ObjectsOk X) {j : Fin 2}
    (htarget : ∀ (h k pc : Nat) (sp : TcCommit.Spec) (r : Fin 16), h < L.threads →
      X.get (h, k) = some ⟨pc, .tc (.commit sp)⟩ →
      sp.mbar = Bar.loc L (h / L.block) ⟨.acc, j.val, true⟩ → r.val < 2 →
      TcCommit.target sp r = some (Bar.loc L (h / L.block + r.val) ⟨.acc, j.val, true⟩))
    (hall : ∀ i sp rank m, X.Commit i sp → TcCommit.target sp rank = some m →
      rank ∈ X.tcNotified i)
    {h : Nat} (hh : h < L.threads) (a : Fin 2) :
    (X.tr h).countP (commitsTo (Bar.loc L (h / L.block) ⟨.acc, j.val, true⟩)) ≤
      (X.objects (Bar.loc L (h / L.block + a.val) ⟨.acc, j.val, true⟩)).countP isNotify := by
  let rank : Fin 16 := ⟨a.val, by omega⟩
  refine countP_le_of_records (fun k => Ref.async (h, k) (.tcNotify rank)) ?_ ?_
  · intro i i' _ _ hij
    simp only [Ref.async.injEq, Prod.mk.injEq] at hij
    exact hij.1.2
  · intro k hk
    simp only [indicesP, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hlt, hp⟩ := hk
    obtain ⟨e, he⟩ : ∃ e, (X.tr h)[k]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
    rw [he] at hp
    simp only [Option.map_some, Option.getD_some] at hp
    obtain ⟨pc, ek⟩ := e
    cases ek with
    | tc op =>
      cases op with
      | commit sp =>
        have hmb : sp.mbar = Bar.loc L (h / L.block) ⟨.acc, j.val, true⟩ := by
          simpa [commitsTo] using hp
        have hget : X.get (h, k) = some ⟨pc, .tc (.commit sp)⟩ := he
        have htg := htarget h k pc sp rank hh hget hmb a.isLt
        have hn := hall (h, k) sp rank _ ⟨pc, hget⟩ htg
        have htg' : TcCommit.target sp rank =
            some (Bar.loc L (h / L.block + a.val) ⟨.acc, j.val, true⟩) := htg
        have hact : objectAction X X.async (Bar.loc L (h / L.block + a.val) ⟨.acc, j.val, true⟩)
            (.async (h, k) (.tcNotify rank)) = some (.arrive 1 0) := by
          simp [objectAction, hget, htg', hn]
        obtain ⟨r, hr, hid⟩ := (hobj _).2.2 _ _ hact
        refine ⟨r, hr, hid, ?_⟩
        have hra := ((hobj _).2.1 r hr).1
        rw [hid, hact, Option.some.injEq] at hra
        simp only [isNotify, decide_eq_true_eq]
        exact hra.symm
      | _ => simp [commitsTo] at hp
    | _ => simp [commitsTo] at hp

/-- **A finished producer's accumulator commits are its successful response polls.** An MMA thread
of a leader CTA in an exit stage (its state has an exit offset), whose input commits are 32 per slot
per successful response poll (`mma_leader`'s finished case, `hfin`), has one accumulator commit of
its buffer per successful poll: the accumulator count of its state (`mma_acc_count`) over the input
commits, with no accumulator commit pending. -/
theorem finished_acc_count (ht : ThreadFacts L X) {g : Nat} (hg : g < L.threads)
    (hub : ∀ k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩) {m : Mma.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma m))))
    (hx : Mma.exitOff m ≠ none)
    (hfin : ∀ s : Fin 4, (X.tr g).countP (commitsTo (inputEmpty L (g / L.block) s)) =
      32 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) :
    (X.tr g).countP (commitsTo (Bar.loc L (g / L.block) ⟨.acc, m.w % 2, true⟩)) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  have hc := (ht.mma_acc_count hg hub hσ).1
  have hsite : m.site ≠ .accCommit := by
    intro h
    apply hx
    simp [Mma.exitOff, h]
  have hmm : mmaCount L g (X.tr g) =
      128 * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
    unfold mmaCount
    simp only [hfin]
    simp
    omega
  simp only [hsite, ↓reduceIte, add_zero] at hc
  rw [hc, hmm]
  omega

/-- Notifications and arrivals agree on a full barrier: its records are fault-free. -/
theorem full_notify_eq_arrival (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j k : Fin 2} :
    (X.objects ((slot L c j).full k)).countP isNotify =
      (X.objects ((slot L c j).full k)).countP isArrival := by
  refine List.countP_congr fun q hq => ?_
  have hf := fault_free hpre hX ht c j ((slot L c j).full_mem k) q hq
  simp [isNotify, isArrival, hf]

/-- **The commits are at most the full barrier's phase.** With every commit notified, a leader MMA
thread's accumulator commits to its buffer's full barrier are at most the completed phases of the
barrier in CTA `h / L.block + a` (`full_arrivals`, `full_notify_eq_arrival`): each commit leaves one
notification there (`commits_counted_acc`). -/
theorem commits_le_phase (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hobj : ObjectsOk X) {j : Fin 2}
    (htarget : ∀ (h k pc : Nat) (sp : TcCommit.Spec) (r : Fin 16), h < L.threads →
      X.get (h, k) = some ⟨pc, .tc (.commit sp)⟩ →
      sp.mbar = Bar.loc L (h / L.block) ⟨.acc, j.val, true⟩ → r.val < 2 →
      TcCommit.target sp r = some (Bar.loc L (h / L.block + r.val) ⟨.acc, j.val, true⟩))
    (hall : ∀ i sp rank m, X.Commit i sp → TcCommit.target sp rank = some m →
      rank ∈ X.tcNotified i)
    {h : Nat} (hh : h < L.threads) (hlead : h / L.block % 2 = 0) {a : Fin 2} {before : State}
    (hstate : stateBefore (X.objects (Bar.loc L (h / L.block + a.val) ⟨.acc, j.val, true⟩))
      (X.objects (Bar.loc L (h / L.block + a.val) ⟨.acc, j.val, true⟩)).length = some before) :
    (X.tr h).countP (commitsTo (Bar.loc L (h / L.block) ⟨.acc, j.val, true⟩)) ≤ before.phase := by
  obtain ⟨c, hc⟩ : ∃ c, h / L.block = 2 * c := ⟨h / L.block / 2, by omega⟩
  have hF : Bar.loc L (h / L.block + a.val) ⟨.acc, j.val, true⟩ = (slot L c j).full a := by
    rw [hc]
    rfl
  rw [hF] at hstate
  have hcomm := commits_counted_acc hobj (j := j) htarget hall hh a
  rw [hF] at hcomm
  have hph := full_arrivals hpre hX ht (c := c) (j := j) (k := a) hstate
  rw [full_notify_eq_arrival hpre hX ht] at hcomm
  omega

/-- A successful poll is a wait on its barrier. -/
theorem okPoll_wait_form {m : Loc} {e : Event} (h : okPoll m e = true) :
    ∃ pc p acq sc, e = ⟨pc, .wait m p true acq sc⟩ := by
  obtain ⟨pc, kind⟩ := e
  cases kind
  case wait l p ok acq sc =>
    cases ok
    · simp [okPoll, sourceWaitSuccess] at h
    · simp only [okPoll, sourceWaitSuccess, decide_eq_true_eq] at h
      subst h
      exact ⟨pc, p, acq, sc, rfl⟩
  all_goals simp [okPoll, sourceWaitSuccess] at h

/-- **A consumer's successful polls are on its own buffer.** A consumer thread `g` polls the full
barrier of its own accumulator only (`RingEvent.wait`): the other buffer's barrier has none of its
successful polls. -/
theorem okPolls_other_zero (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g : Nat}
    (hg : g < L.threads)
    {j : Fin 2} (hj : j.val ≠ g % L.block / 32 / 4) :
    okPolls (Bar.loc L (g / L.block) ⟨.acc, j.val, true⟩) (X.tr g) = 0 := by
  unfold V5.okPolls
  refine List.countP_eq_zero.mpr fun e he => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
  intro hok
  obtain ⟨pc, p, acq, sc, he'⟩ := okPoll_wait_form hok
  have hget : X.get (g, k) = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.acc, j.val, true⟩) p true acq sc⟩ := by
    show (X.tr g)[k]? = _
    rw [List.getElem?_eq_getElem hk, he']
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget (by simp)
  have hpb := (ht.ring_event hg hget hσ).wait ⟨.acc, j.val, true⟩ (g / L.block) p true acq sc rfl
    j.isLt
  obtain ⟨⟨cs, -⟩, hjw⟩ : (∃ cs, d = .inr (.cons cs)) ∧ j.val = g % L.block / 32 / 4 := hpb.1
  exact hj hjw

/-- **A consumer's successful polls are its own buffer's.** Its `consCount` is the successful polls
of its own accumulator-full barrier (its warp group `g % L.block / 32 / 4`, below two). -/
theorem consCount_eq_own (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {g : Nat}
    (hg : g < L.threads)
    (hw : g % L.block / 32 / 4 < 2) :
    consCount L g (X.tr g) =
      okPolls (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 / 4, true⟩) (X.tr g) := by
  unfold consCount
  rw [Fin.sum_univ_two]
  rcases (show g % L.block / 32 / 4 = 0 ∨ g % L.block / 32 / 4 = 1 by omega) with h0 | h1
  · rw [okPolls_other_zero hX ht hg (j := 1) (by simp only [Fin.val_one]; omega), h0]
    simp
  · rw [okPolls_other_zero hX ht hg (j := 0) (by simp only [Fin.val_zero]; omega), h1]
    simp
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof
