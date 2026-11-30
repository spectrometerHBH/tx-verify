-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Protocol.Slots
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Ring
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Protocol.MbarRingBlocker
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Values
import Kernels.Fp16Gemm8192.Proof.Protocol.Core

public section

/-! # A no-claim query is a successful poll followed by a read of a response that claims nothing -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A no-claim query is preceded, by two events, by a successful response poll and a read of the
response it reports. -/
theorem noClaim_before (ht : ThreadFacts L X) {g i pc : Nat} {q : ClcQuery} {r : ClcResponse}
    (hg : g < L.threads) (hi : X.get (g, i) = some ⟨pc, .clcQuery q r⟩) :
    ∃ (j : Nat) (pc' p : Nat) (acq : Bool) (sc : MbarScope) (pcr : Nat) (src : Acc)
      (bs : List (Option Byte)), j + 2 ≤ i ∧
      X.get (g, j) = some ⟨pc', .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
      X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩ ∧
      src.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some r := by
  obtain ⟨st, hst⟩ := ht.query_role hg hi
  obtain ⟨j, pc', p, acq, sc, pcr, src, bs, -, hjk, hw, hr, hsf, hres⟩ :=
    ht.clc_query hg hi hst rfl
  exact ⟨j, pc', p, acq, sc, pcr, src, bs, hjk, hw, hr, hsf, hres⟩

/-- A successful poll on `m` is a wait on `m` that succeeds. -/
theorem okPoll_exists {m : Loc} {e : Event} (h : okPoll m e = true) :
    ∃ pc p acq sc, e = ⟨pc, .wait m p true acq sc⟩ := by
  obtain ⟨pc, kind⟩ := e
  cases kind
  case wait target p ok acq sc =>
    cases ok
    · simp [okPoll, sourceWaitSuccess] at h
    · simp only [okPoll, sourceWaitSuccess, decide_eq_true_eq] at h
      subst h
      exact ⟨pc, p, acq, sc, rfl⟩
  all_goals simp [okPoll, sourceWaitSuccess] at h

/-- A successful poll count is reached at a successful poll of the trace: the `n`-th successful poll
of `m` is an event of the trace, after `n - 1` earlier successful polls. -/
theorem exists_count_poll (m : Loc) (es : List Event) (n : Nat) (hn : 0 < n)
    (hle : n ≤ okPolls m es) :
    ∃ j e, es[j]? = some e ∧ okPolls m (es.take j) + 1 = n ∧ okPoll m e = true := by
  induction es generalizing n with
  | nil =>
    exfalso
    simp [okPolls] at hle
    omega
  | cons e es ih =>
    by_cases he : okPoll m e = true
    · by_cases h1 : n = 1
      · subst h1
        exact ⟨0, e, by simp, by simp [okPolls], he⟩
      · obtain ⟨j, e', hj, hc, hok⟩ := ih (n - 1) (by omega)
          (by simp only [okPolls, List.countP_cons, he, ite_true] at hle ⊢; omega)
        refine ⟨j + 1, e', by simpa using hj, ?_, hok⟩
        simp only [okPolls, List.take_succ_cons, List.countP_cons, he, ite_true] at hc ⊢
        omega
    · have he' : okPoll m e = false := by simpa using he
      obtain ⟨j, e', hj, hc, hok⟩ := ih n hn
        (by simp only [okPolls, List.countP_cons, he', Bool.false_eq_true, ite_false] at hle ⊢
            omega)
      refine ⟨j + 1, e', by simpa using hj, ?_, hok⟩
      simp only [okPolls, List.take_succ_cons, List.countP_cons, he', Bool.false_eq_true,
        ite_false] at hc ⊢
      omega

/-- **The exit lemma.** Let `b` read, after its successful response poll `j`, a response that claims
no CTA, and let `g` be a leader scheduler at its acknowledgement wait. Then the poll count of `b`
at `j` (with the poll itself) exceeds the successful response polls of `g`: the response at that
count would be a claiming read of `g` (its own response polls are followed by claiming reads,
`sched_ack_claims`) if `g` had polled that many times, and the readers of one cluster read the
same response at the same count (`AllResponsesAgree`). -/
theorem noclaim_lt (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {g b : Nat}
    {sd : Scheduler.D} (hg : g < L.threads)
    (hcl : g / L.block / 2 = b / L.block / 2)
    (hσg : Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.sched sd))))
    (hsd : sd.site = .ackWait)
    (hgpoll : ∀ j pc p acq sc,
      (X.tr g)[j]? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ →
      j + 1 < (X.tr g).length)
    {j pcb p pcr : Nat} {acq : Bool} {sc : MbarScope} {src : Acc} {bs : List (Option Byte)}
    {rr : ClcResponse}
    (hbw : (X.tr b)[j]? = some ⟨pcb, .wait (Bar.loc L (b / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩)
    (hbr : (X.tr b)[j + 1]? = some ⟨pcr, .rd src bs⟩)
    (hbsrc : src.SameFootprint ⟨⟨.shared, b / L.block, L.sharedBase + 144⟩, 16, false, false, .cta,
      0, false⟩)
    (hrr : responseOf bs = some rr) (hnc : ¬ Loader.claims rr) :
    okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) <
      okPolls (Bar.loc L (b / L.block) ⟨.clc, 0, true⟩) ((X.tr b).take j) + 1 := by
  by_contra hle
  have hle' : okPolls (Bar.loc L (b / L.block) ⟨.clc, 0, true⟩) ((X.tr b).take j) + 1 ≤
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by omega
  obtain ⟨jg, eg, hjg, hcg, hokg⟩ := exists_count_poll (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)
    (X.tr g) (okPolls (Bar.loc L (b / L.block) ⟨.clc, 0, true⟩) ((X.tr b).take j) + 1)
    (by omega) hle'
  obtain ⟨pcg, pg, acqg, scg, rfl⟩ := okPoll_exists hokg
  have hjlt := hgpoll jg pcg pg acqg scg hjg
  obtain ⟨pcr', src', bs', rr', h1, h2, h3, h4⟩ :=
    ht.sched_ack_claims hg hσg hsd jg pcg pg acqg scg hjlt hjg
  have hagree := hag (g / L.block / 2) g b jg j pcg pcb pg p pcr' pcr acqg acq scg sc src' src bs'
    bs rfl hcl.symm hjg hbw (by omega) h1 h2 hbr hbsrc
  rw [hagree, hrr] at h3
  have hrr_eq : rr = rr' := Option.some.inj h3
  exact hnc (by rw [hrr_eq]; exact h4)
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # A thread's acknowledgements are at most its selector's notifications -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
namespace ClcRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **The acknowledgements of a selected thread are its selector's notifications.** A thread `b` of
selector `f` of cluster `c` has at most as many arrivals on the acknowledgement barrier, over its
whole trace, as the barrier records for selector `f`. -/
theorem ack_arrivals_le (hX : Consistent L kernel Prod mem0 X) {c b : Nat} {f : Fin 10}
    (hb : consumerSel L c f b = true) :
    arrivals ((slot L c).empty 0) (X.tr b) ≤
      (X.objects ((slot L c).empty 0)).countP (selectedArrival (consumerSel L c f)) := by
  have hnodup : ((X.objects ((slot L c).empty 0)).map Record.id).Nodup := (hX.tma.2.2.1 _).1.1
  have hwin : ∀ q j, q ∈ X.objects ((slot L c).empty 0) → q.id = .thread (b, j) →
      (q ∈ X.objects ((slot L c).empty 0) ↔ j < (X.tr b).length) := by
    intro q j hq hid
    refine ⟨fun _ => ?_, fun _ => hq⟩
    have ha := ((hX.tma.2.2.1 _).2.1 q hq).1
    rw [hid] at ha
    cases he : X.get (b, j) with
    | none => simp [objectAction, he] at ha
    | some ev => exact len_of_get he
  have hcount := hX.object_thread_arrival_count_window (g := b) (k := (X.tr b).length)
    (X.objects ((slot L c).empty 0)) (fun _ hq => hq) hnodup hwin
  rw [List.take_length] at hcount
  unfold arrivals arrivesOn
  rw [← hcount]
  apply List.countP_mono_left
  intro q _ hthr
  obtain ⟨hsel, _, _, hact⟩ := threadArrival_iff.mp hthr
  obtain ⟨j, hqid⟩ := objectThreadSelected_iff.mp hsel
  simp only [selectedArrival, hqid, hact]
  exact hb
end ClcRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # Who blocks the leader scheduler at its acknowledgement wait -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace ClcRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Whether a record is an arrival. -/
@[expose]
def arrRec (r : Record Ref) : Bool := match r.action with | .arrive _ _ => true | _ => false

/-- The acknowledgements of the ten selectors partition the arrivals on the acknowledgement
barrier. -/
theorem ack_partition (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (c : Nat) :
    ∀ xs : List (Record Ref), (∀ r ∈ xs, r ∈ X.objects ((slot L c).empty 0)) →
      ∑ f : Fin 10, xs.countP (selectedArrival (consumerSel L c f)) =
        xs.countP arrRec := by
  intro xs hxs
  induction xs with
  | nil => simp
  | cons r xs ih =>
    have ih := ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))
    simp only [List.countP_cons, Finset.sum_add_distrib, ih]
    congr 1
    have hr := hxs r List.mem_cons_self
    cases ha : r.action with
    | arrive n tx =>
      cases bar_source (b := ⟨.clc, 0, false⟩) hX ht Nat.one_pos hr with
      | @arrive g jj pc rel sc d hid he ha' hσ hby hcta =>
        have hg := Frame.lt_of_get hX he
        obtain ⟨rr, rfl⟩ := Bar.role_of (.inr (.inl hby))
        have hrw := ht.role_warp hg (idx_le he) hσ
        simp only [Bar.arriveCta, Bar.arriveLeader, ↓reduceIte] at hcta
        obtain ⟨b, hsel⟩ := sel_of_ack (c := c) hpre hby hrw (by omega)
        have hone : ∀ f : Fin 10, selectedArrival (consumerSel L c f) r = if f = b then true else
          false := by
          intro f
          simp only [selectedArrival, hid, ha]
          by_cases hfb : f = b
          · subst hfb; simp [hsel]
          · simp only [hfb, ↓reduceIte]
            cases hq : consumerSel L c f g
            · rfl
            · exact absurd (consumerSel_disjoint hq hsel) hfb
        simp only [hone, arrRec, ha]
        simp
      | init ha' => rw [ha] at ha'; cases ha'
      | poll _ _ ha' => rw [ha] at ha'; cases ha'
      | copy _ _ _ _ _ hby => simp [Bar.copyBy] at hby
      | notify _ _ _ _ _ hby => simp [Bar.commitBy] at hby
      | clc _ _ _ _ _ hby => simp [Bar.clcBy] at hby
    | init n => simp [selectedArrival, arrRec, ha]
    | completeTx n => simp [selectedArrival, arrRec, ha]
    | pollParity p ok => simp [selectedArrival, arrRec, ha]
    | inval => simp [selectedArrival, arrRec, ha]
    | increment => exact (no_increment hX ht hr ha).elim

/-- **The acknowledgement pigeonhole.** The leader scheduler `g` of cluster `c` (the producer of
the cluster's acknowledgement ring, warp 10 of the leader CTA), stopped at a failed poll of
the acknowledgement barrier in a phase not ready for its parity, has polled that barrier
successfully `before.phase + 1` times; and one of the ten selectors has delivered exactly
`before.phase` arrivals to the barrier. -/
theorem ack_pigeonhole (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g : Nat} (hg : g < L.threads) {c : Nat}
    (hc : g / L.block = 2 * c) (hwarp : g % L.block / 32 = 10)
    {pc p : Nat} {acq : Bool} {sc : MbarScope} {s : Scheduler.D}
    (hσp : Frame.stateAt (code L) X g ((X.tr g).length - 1) = some (some (.inr (.sched s))))
    (hlast : (X.tr g).getLast? = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) p false acq sc⟩)
    {before : State}
    (hstate : stateBefore (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩))
      (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩)).length = some before)
    (hpar : before.phase % 2 = p % 2) :
    before.phase + 1 = okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) (X.tr g) ∧
    ∃ f : Fin 10, (X.objects (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩)).countP
      (selectedArrival (consumerSel L c f)) = before.phase := by
  classical
  have hacyc := hX.depAcyclic
  set R := ring hpre hX ht c with hR
  have hE : (slot L c).empty 0 = Bar.loc L (g / L.block) ⟨.clc, 0, false⟩ := by
    rw [hc]
    rfl
  have h0 : ctaOf 2 = 0 := by decide
  have h1 : warpOf 2 = 10 := by decide
  have h2 : laneZero 2 = false := by decide
  have hgsel : consumerSel L c 2 g = true := by
    simp [consumerSel, h0, h1, h2, hc, hwarp]
  -- the failed poll is the last event, after the successful polls `ys`
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : (X.tr g).length - 1 = ys.length := by
    rw [hys]
    simp
  have htake : (X.tr g).take ((X.tr g).length - 1) = ys := by
    rw [hlen, hys, List.take_left' rfl]
  have hok : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) (X.tr g) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) ys := by
    rw [hys, okPolls_snoc]
    simp [okPoll, sourceWaitSuccess]
  have hget : X.get (g, (X.tr g).length - 1) = some
      ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) p false acq sc⟩ := by
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  have hvalid : (⟨.clc, 0, false⟩ : Bar).Valid := by
    simp only [Bar.Valid, Ring.slots]
    decide
  have hpoll := ht.poll_parity (b := ⟨.clc, 0, false⟩) (cta := g / L.block) hg hget hσp rfl hvalid
  have hpo : (⟨.clc, 0, false⟩ : Bar).pollOffset = 1 := rfl
  rw [hpo, htake, ← hok, ← hE] at hpoll
  rw [← hE] at hstate ⊢
  set T := okPolls ((slot L c).empty 0) (X.tr g) with hT
  have hch := (hX.tma.2.2.1 ((slot L c).empty 0)).1
  have hni := objects_noInval hX ht ((slot L c).empty 0)
  -- a successful poller of the acknowledgement barrier in the leader's selector is `g`
  have hprod : ∀ h j pc' p' acq' sc', consumerSel L c 2 h = true →
      X.get (h, j) = some ⟨pc', .wait ((slot L c).empty 0) p' true acq' sc'⟩ → h = g :=
    fun h j pc' p' acq' sc' hh he =>
      sel_eq hpre hX ht hgsel hh hget he ⟨.sched s, hσp, hwarp⟩ trivial trivial
        (wait_role hX ht (Frame.lt_of_get hX he) he rfl)
  -- a counted completion's request follows more of `g`'s successful polls than its number
  have hreq : ∀ (f : Fin 2) s', ((0 : Fin 1), s') ∈ SF L X c f → s' + 1 ≤ T := by
    intro f s' hx
    obtain ⟨r, hr, hid, -⟩ := (mem_SF hX).mp hx
    have hid : r.id = item L X c f s' := hid
    obtain ⟨sp, tg, hci, hct, -, -⟩ := hX.clc_notified hr hid
    obtain ⟨pci, hei⟩ := hci
    obtain ⟨-, -, -, hcb⟩ := issue_facts (c := c) hpre hX ht hei hct (by have := f.isLt; omega)
    rw [issuesBefore_reqIdx hei] at hcb
    obtain ⟨j, pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X)
      (g := producer L X c) (k := reqIdx L X c s') (m := (slot L c).empty 0) (by omega)
    have hpg := hprod _ _ _ _ _ _ (producer_sel hpre c) he'
    rw [hpg] at hcb
    have := MbarRing.Poll.okPolls_mono ((slot L c).empty 0) (X.tr g)
      (show reqIdx L X c s' ≤ (X.tr g).length by
        have : reqIdx L X c s' < (X.tr (producer L X c)).length := len_of_get hei
        rw [hpg] at this
        omega)
    rw [List.take_length] at this
    omega
  -- every counted acknowledgement is of a use below `T`
  have hack : ∀ y ∈ SE L X c, y.2 + 1 ≤ T := by
    intro y hy
    have hgM := R.guardM 0 y hy y.2 le_rfl
    obtain ⟨hx, -⟩ := R.observes_full hacyc (MbarRing.Round.Slot.present_of_guard hgM) 0
    exact hreq _ _ hx
  have hexp := ring_expected (b := ⟨.clc, 0, false⟩) hpre hX ht Nat.one_pos hstate
  simp only [Bar.count] at hexp
  obtain ⟨hpend, hacc⟩ := (hch.accounted hni le_rfl).2 before hstate
  rw [hexp] at hpend hacc
  have hpos := stateBefore_pending_pos hch hstate (ack_tx hX ht hstate)
  have hU := MbarRing.Round.units_le_of_uses hch
    (fun y : Fin 10 × Nat => Ref.thread (ackEv L X c y.1 y.2)) (SE L X c)
    (i := (X.objects ((slot L c).empty 0)).length)
    (fun k q c' tx' hk hqf hqa => (ack_count hpre hX ht k q c' tx' hk hqf hqa).1)
    (fun k _ q c' tx' hk hqf hqa => (ack_count hpre hX ht k q c' tx' hk hqf hqa).2)
  have hC := MbarRing.Round.card_le_of_uses (SE L X c) (Q := T)
    (fun y hy => by have := hack y hy; omega)
  simp only [Fintype.card_fin] at hC
  have hup : before.phase ≤ T := by omega
  -- the last successful poll found the phase `T - 1`
  have hlow : T - 1 ≤ before.phase := by
    rcases Nat.lt_or_ge T 2 with hT2 | hT2
    · omega
    obtain ⟨w, pcw, pw, acqw, scw, -, hew, hcw⟩ := nth_poll (g := g) (j := (X.tr g).length)
      (o := T - 1) (m := (slot L c).empty 0) (by rw [List.take_length]; omega)
    have hpg : g = producer L X c := producer_eq hpre hX ht hgsel hew
    have hnth : MbarRing.Poll.nth X ((slot L c).empty 0) (producer L X c) (T - 1) = w := by
      rw [← hpg, ← hcw]
      exact MbarRing.Poll.nth_eq hew
    have hpres : X.RefPresent (.thread (epoll L X c (T - 1))) := by
      show X.RefPresent (.thread (producer L X c,
        MbarRing.Poll.nth X ((slot L c).empty 0) (producer L X c) (T - 1)))
      rw [hnth, ← hpg]
      exact ⟨_, hew⟩
    obtain ⟨i, w', st, hi, -, -, hst, hph, -⟩ := epoll_phase hpre hX ht (n := T - 1) (by omega)
      hpres
    obtain ⟨t, ht', hle⟩ := hch.phase_mono hni (List.getElem?_eq_some_iff.mp hi).1.le le_rfl hst
    rw [hstate] at ht'
    cases ht'
    omega
  have hT1 : before.phase + 1 = T := by omega
  refine ⟨hT1, ?_⟩
  -- every selector acknowledged the uses below the phase
  have hge : ∀ f : Fin 10, before.phase ≤
      (X.objects ((slot L c).empty 0)).countP (selectedArrival (consumerSel L c f)) := by
    intro f
    obtain ⟨P', hP'⟩ | h0 : (∃ P', before.phase = P' + 1) ∨ before.phase = 0 := by
      rcases Nat.eq_zero_or_pos before.phase with h | h
      · exact .inr h
      · exact .inl ⟨before.phase - 1, by omega⟩
    · obtain ⟨w, pcw, pw, acqw, scw, -, hew, hcw⟩ := nth_poll (g := g) (j := (X.tr g).length)
        (o := P' + 1) (m := (slot L c).empty 0) (by rw [List.take_length]; omega)
      have hpg : g = producer L X c := producer_eq hpre hX ht hgsel hew
      have hnth : MbarRing.Poll.nth X ((slot L c).empty 0) (producer L X c) (P' + 1) = w := by
        rw [← hpg, ← hcw]
        exact MbarRing.Poll.nth_eq hew
      have hpres : X.RefPresent (.thread (epoll L X c (P' + 1))) := by
        show X.RefPresent (.thread (producer L X c,
          MbarRing.Poll.nth X ((slot L c).empty 0) (producer L X c) (P' + 1)))
        rw [hnth, ← hpg]
        exact ⟨_, hew⟩
      obtain ⟨hy, -⟩ := (R.content_empty hacyc (a := 0) (n := P') hpres).2 f
      obtain ⟨r, hr, hid, -⟩ := (mem_SE hX).mp hy
      obtain ⟨ev, he⟩ : X.RefPresent (.thread (ackEv L X c f P')) :=
        hid ▸ object_record_present hX.tma hr
      have hlt := nthEv_lt_iff.mp (List.getElem?_eq_some_iff.mp he).1
      have hle := ack_arrivals_le hX (thr_sel (X := X) hpre c f)
      have : arrivals ((slot L c).empty 0) (X.tr (thr L X c f)) =
          (X.tr (thr L X c f)).countP (ackP L c) := rfl
      omega
    · omega
  -- the acknowledgements are the arrival units, fewer than the phase's ten
  have hsum := ack_partition hpre hX ht c (X.objects ((slot L c).empty 0)) (fun _ h => h)
  have hclean := fault_free hpre hX ht ((slot L c).empty_mem 0)
  have harr : (X.objects ((slot L c).empty 0)).countP arrRec =
      unitsBefore (X.objects ((slot L c).empty 0)) (X.objects ((slot L c).empty 0)).length := by
    unfold unitsBefore
    rw [List.take_length, arrivalUnits_eq_length (fun r hr c' tx hf ha => by
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
        exact (ack_count hpre hX ht k r c' tx hk hf ha).1),
      ← List.countP_eq_length_filter]
    refine List.countP_congr fun q hq => ?_
    rw [countedArrive_iff]
    have hf := hclean q hq
    unfold arrRec
    cases q.action <;> simp [hf]
  obtain ⟨f, -, hf⟩ := MbarRing.Blocker.exists_eq hch hni hstate (ack_tx hX ht hstate)
    (fun _ : Fin 10 => 1)
    (fun f => (X.objects ((slot L c).empty 0)).countP (selectedArrival (consumerSel L c f)))
    (by rw [hexp]; rfl)
    (by simp only [Nat.one_mul]; rw [hsum, harr, unitsBefore, List.take_length]) hge
    (incrementsBefore_zero hX ht _)
  exact ⟨f, hf⟩
end ClcRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The leader scheduler's acknowledgement wait is blocked by an acknowledging thread -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A thread's election events return its own lane: the warp's collective leader is the thread's
lane, or the thread has no election event. -/
@[expose] def ElectedOrIdle (L : Launch) (X : Execution) (b : Nat) : Prop :=
  ∀ j pc mask inst leader, X.get (b, j) = some ⟨pc, .elect mask inst leader⟩ → leader = laneOf L b

theorem countP_take_mono {α : Type} (p : α → Bool) (es : List α) {j k : Nat} (h : j ≤ k) :
    (es.take j).countP p ≤ (es.take k).countP p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.countP_append]
  omega

theorem okPolls_take_mono (m : Loc) (es : List Event) {j k : Nat} (h : j ≤ k) :
    okPolls m (es.take j) ≤ okPolls m (es.take k) :=
  countP_take_mono _ es h

theorem arrivals_take_mono (m : Loc) (es : List Event) {j k : Nat} (h : j ≤ k) :
    arrivals m (es.take j) ≤ arrivals m (es.take k) :=
  countP_take_mono _ es h

/-- Counting one more event of a trace: the successful polls of its prefix grow by the event. -/
theorem okPolls_take_succ {m : Loc} {es : List Event} {j : Nat} {e : Event} (he : es[j]? = some e) :
    okPolls m (es.take (j + 1)) =
      okPolls m (es.take j) + (if okPoll m e = true then 1 else 0) := by
  rw [List.take_add_one, he]
  simp [V5.okPolls, List.countP_append]

/-- The candidate of selector `f` of cluster `c`: a thread of the selector's warp that is elected,
or the warp's first lane when no lane of the warp has an election event. The warp's first lane
(`base`) is a member of the selector. -/
theorem ack_candidate (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hT : ThreadFacts L X) {c : Nat} (f : Fin 10) (hc : 2 * c + 1 < L.grid) :
    ∃ b, b < L.threads ∧ ClcRing.consumerSel L c f b = true ∧
      (ClcRing.laneZero f = true ∨ ElectedOrIdle L X b) := by
  have hblock := hpre.block
  have hgrid := hpre.grid
  have hc' : 2 * c + 1 < 1024 := by rw [← hgrid]; exact hc
  have ht := ClcRing.ctaOf_lt f
  have hw : ClcRing.warpOf f < 12 := by
    unfold ClcRing.warpOf
    fin_cases f <;> simp
  set base := (2 * c + ClcRing.ctaOf f) * L.block + 32 * ClcRing.warpOf f with hbase
  have hbt : base < L.threads := by
    unfold Launch.threads
    rw [hgrid, hblock, hbase, hblock]
    omega
  have hsel_base : ClcRing.consumerSel L c f base = true := by
    simp only [ClcRing.consumerSel, decide_eq_true_eq]
    rw [hbase, hblock]
    refine ⟨by omega, by omega, fun _ => by omega⟩
  by_cases hz : ClcRing.laneZero f = true
  · exact ⟨base, hbt, hsel_base, Or.inl hz⟩
  · by_cases hx : ∃ x, x < L.threads ∧ ClcRing.consumerSel L c f x = true ∧
        ∃ j pc mask inst leader, X.get (x, j) = some ⟨pc, .elect mask inst leader⟩
    · obtain ⟨x, hxt, hxs, j, pc, mask, inst, leader, hev⟩ := hx
      obtain ⟨h, j', hh, hsw, hel'⟩ := elected_of_elect hpre hX (X := X) hev
      refine ⟨h, hh, ?_, Or.inr ?_⟩
      · simp only [ClcRing.consumerSel, decide_eq_true_eq] at hxs ⊢
        obtain ⟨h1, h2, -⟩ := hxs
        obtain ⟨⟨-, -, hcta⟩, hwarp⟩ := hsw
        refine ⟨?_, ?_, fun hz' => absurd hz' hz⟩
        · rw [← hcta]
          exact h1
        · rw [← hwarp]
          exact h2
      · intro j'' pc'' mask'' inst'' leader'' hel''
        have hj := hT.elect_once hh hel'' hel'
        subst hj
        have hsame : leader'' = laneOf L h := by
          have e1 : X.get (h, j'') = some ⟨pc'', .elect mask'' inst'' leader''⟩ := hel''
          have e2 : X.get (h, j'') = some ⟨pc, .elect mask inst (laneOf L h)⟩ := hel'
          rw [e1] at e2
          cases Option.some.inj e2
          rfl
        exact hsame
    · refine ⟨base, hbt, hsel_base, Or.inr ?_⟩
      intro j pc mask inst leader hev
      exact absurd ⟨base, hbt, hsel_base, j, pc, mask, inst, leader, hev⟩ hx

/-- An exit stage holds no response: the held count is zero. -/
theorem clcHeld_of_exitOff {d : ThreadD} (h : d.exitOff ≠ none) : d.clcHeld = 0 := by
  rcases d with p | (l | m | s | c)
  · rfl
  · obtain ⟨site, mm, n, q, cp, r, x⟩ := l
    cases site <;> simp_all [ThreadD.clcHeld, ThreadD.exitOff, Loader.exitOff]
  · obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := m
    cases site <;> simp_all [ThreadD.clcHeld, ThreadD.exitOff, Mma.exitOff]
  · obtain ⟨site, ap, cp, r, x⟩ := s
    cases site <;> simp_all [ThreadD.clcHeld, ThreadD.exitOff, Scheduler.exitOff]
  · obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := c
    cases site <;> simp_all [ThreadD.clcHeld, ThreadD.exitOff, Consumer.exitOff]

/-- A selector of the consumers' laneZero kind lies in a consumer warp. -/
theorem warpOf_lt8_of_laneZero (f : Fin 10) (h : ClcRing.laneZero f = true) : ClcRing.warpOf f <
    8 := by
  revert h
  revert f
  decide

/-- A thread of an acknowledging warp (8 to 11) is elected or idle, as its selector is not a
lane-zero consumer. -/
theorem electedOrIdle_of (hbsel : ClcRing.consumerSel L c f b = true)
    (hbc : ClcRing.laneZero f = true ∨ ElectedOrIdle L X b) (h8 : 8 ≤ b % L.block / 32) :
    ElectedOrIdle L X b := by
  rcases hbc with hz | hEO
  · exfalso
    have hw := warpOf_lt8_of_laneZero f hz
    simp only [ClcRing.consumerSel, decide_eq_true_eq] at hbsel
    omega
  · exact hEO

/-- An elected or idle thread has no election event outside its own lane. -/
theorem not_electOut_of (hEO : ElectedOrIdle L X b) (k : Nat) : ¬ ElectOut L b ((X.tr b).take k) :=
    by
  rintro ⟨i, e, he, x, y, leader, hk, hne⟩
  obtain ⟨pc, kind⟩ := e
  have hget : X.get (b, i) = some ⟨pc, kind⟩ := by
    change (X.tr b)[i]? = _
    rw [List.getElem?_take] at he
    split_ifs at he with hi
    exact he
  simp only at hk
  subst hk
  exact hne (hEO i pc x y leader hget)

/-- **The contradiction of an exit stage.** A thread in an exit stage at `k` whose last successful
response poll before `k` is followed by a read of a response that claims no CTA has at least the
scheduler's acknowledgement count of arrivals, which is more than its arrivals. -/
theorem ack_contra (ht : ThreadFacts L X) (hag : AllResponsesAgree L X) {g b : Nat}
    (hg : g < L.threads) (hb : b < L.threads) (hcl : g / L.block / 2 = b / L.block / 2)
    {sd : Scheduler.D}
    (hσg : Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.sched sd))))
    (hsd : sd.site = .ackWait)
    (hgpoll : ∀ j pc p acq sc,
      (X.tr g)[j]? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ →
      j + 1 < (X.tr g).length)
    (harr : arrivals (clcAck L b) (X.tr b) <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g))
    (hsel : ∃ f, ClcRing.consumerSel L (b / L.block / 2) f b = true)
    {k : Nat} {d : ThreadD} (hk : k ≤ (X.tr b).length)
    (hσk : Frame.stateAt (code L) X b k = some (some d)) (hex : d.exitOff ≠ none)
    {j pc p : Nat} {acq : Bool} {sc : MbarScope} {pcr : Nat} {src : Acc} {bs : List (Option Byte)}
    {rr : ClcResponse} (hjk : j + 1 < k)
    (hbw : (X.tr b)[j]? = some ⟨pc, .wait (Bar.loc L (b / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩)
    (hbr : (X.tr b)[j + 1]? = some ⟨pcr, .rd src bs⟩)
    (hbsrc : src.SameFootprint ⟨⟨.shared, b / L.block, L.sharedBase + 144⟩, 16, false, false, .cta,
      0, false⟩)
    (hrr : responseOf bs = some rr) (hnc : ¬ Loader.claims rr) : False := by
  have hlt := noclaim_lt ht hag hg hcl hσg hsd hgpoll hbw hbr hbsrc hrr hnc
  have hack : okPolls (Bar.loc L (b / L.block) ⟨.clc, 0, true⟩) ((X.tr b).take k) =
      arrivals (clcAck L b) ((X.tr b).take k) + d.clcHeld :=
    ht.ack_exact hb hsel hk hσk
  have hheld : d.clcHeld = 0 := clcHeld_of_exitOff hex
  have hsucc : okPolls (Bar.loc L (b / L.block) ⟨.clc, 0, true⟩) ((X.tr b).take (j + 1)) =
      okPolls (Bar.loc L (b / L.block) ⟨.clc, 0, true⟩) ((X.tr b).take j) + 1 := by
    rw [okPolls_take_succ hbw]
    simp [okPoll, sourceWaitSuccess]
  have hpolls := okPolls_take_mono (Bar.loc L (b / L.block) ⟨.clc, 0, true⟩) (X.tr b)
    (show j + 1 ≤ k by omega)
  have hmono : arrivals (clcAck L b) ((X.tr b).take k) ≤
      arrivals (clcAck L b) (X.tr b) := by
    have h := arrivals_take_mono (clcAck L b) (X.tr b) hk
    rwa [List.take_length] at h
  omega

/-- A no-claim query of the trace is preceded by a successful response poll and the read of the
response it reports. -/
theorem noclaim_of_query (ht : ThreadFacts L X) {b k : Nat} (hb : b < L.threads)
    (hq : NoClaimQ ((X.tr b).take k)) :
    ∃ (j pc p : Nat) (acq : Bool) (sc : MbarScope) (pcr : Nat) (src : Acc)
      (bs : List (Option Byte)) (rr : ClcResponse), j + 1 < k ∧
      (X.tr b)[j]? = some ⟨pc, .wait (Bar.loc L (b / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ ∧
      (X.tr b)[j + 1]? = some ⟨pcr, .rd src bs⟩ ∧
      src.SameFootprint ⟨⟨.shared, b / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
          false⟩ ∧
      responseOf bs = some rr ∧ ¬ Loader.claims rr := by
  obtain ⟨i, e, hi, q, r, hk, hnc⟩ := hq
  have hik : i < k := by
    rcases (List.getElem?_eq_some_iff.mp hi) with ⟨h1, -⟩
    simp only [List.length_take] at h1
    omega
  have hget : (X.tr b)[i]? = some e := by
    rw [List.getElem?_take] at hi
    split_ifs at hi
    exact hi
  obtain ⟨pc, kind⟩ := e
  simp only at hk
  subst hk
  obtain ⟨j, pc', p, acq, sc, pcr, src, bs, hj2, hw, hr, hsf, hres⟩ :=
    noClaim_before ht hb (i := i) (pc := pc) (q := q) (r := r) (show X.get (b, i) = _ from hget)
  exact ⟨j, pc', p, acq, sc, pcr, src, bs, r, by omega, hw, hr, hsf, hres, hnc⟩

/-- A warp of selector 8 or 9 is the leader CTA's: its selector's CTA is zero. -/
theorem ctaOf_of_warp89 : ∀ f : Fin 10, (ClcRing.warpOf f = 8 ∨ ClcRing.warpOf f = 9) →
    ClcRing.ctaOf f = 0 := by decide

/-- **A selected thread outside the exit stage.** A thread `b` of a selector of cluster `g`'s, with
fewer arrivals on the acknowledgement barrier than `g`'s successful response polls, is not in an
exit stage at its trace's end, or has stopped without its exit: an exit stage (or a stop after the
exit) has a no-claim read after a successful poll, which gives at least as many arrivals
(`ack_contra`). -/
theorem ack_nonexit (ht : ThreadFacts L X)
    (hag : AllResponsesAgree L X) {g b : Nat} {f : Fin 10}
    (hg : g < L.threads) (hb : b < L.threads) (hcl : g / L.block / 2 = b / L.block / 2)
    (hbsel : ClcRing.consumerSel L (g / L.block / 2) f b = true)
    (hbc : ClcRing.laneZero f = true ∨ ElectedOrIdle L X b)
    {sd : Scheduler.D}
    (hσg : Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.sched sd))))
    (hsd : sd.site = .ackWait)
    (hgpoll : ∀ j pc p acq sc,
      (X.tr g)[j]? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ →
      j + 1 < (X.tr g).length)
    (harr : arrivals (clcAck L b) (X.tr b) <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g)) :
    (∃ d, Frame.stateAt (code L) X b (X.tr b).length = some (some d) ∧ d.exitOff = none) ∨
      (Frame.stateAt (code L) X b (X.tr b).length = none ∧ ∀ pc', (X.tr b).getLast? ≠
        some ⟨pc', .exit⟩) := by
  have hsel : ∃ f', ClcRing.consumerSel L (b / L.block / 2) f' b = true :=
    ⟨f, by rw [← hcl]; exact hbsel⟩
  have hsel' := hbsel
  simp only [ClcRing.consumerSel, decide_eq_true_eq] at hsel'
  by_contra hcon
  obtain ⟨k, hk, hkend, d, hσk, hex⟩ : ∃ k, k ≤ (X.tr b).length ∧
      (k = (X.tr b).length ∨ (k + 1 = (X.tr b).length ∧ ∃ pc, X.get (b, k) = some ⟨pc, .exit⟩)) ∧
      ∃ d, Frame.stateAt (code L) X b k = some (some d) ∧ d.exitOff ≠ none := by
    rcases hs : Frame.stateAt (code L) X b (X.tr b).length with _ | o
    · obtain ⟨pc', hl⟩ : ∃ pc', (X.tr b).getLast? = some ⟨pc', .exit⟩ := by
        by_contra hnx
        exact hcon (Or.inr ⟨hs, fun pc' h => hnx ⟨pc', h⟩⟩)
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
      have hget : X.get (b, ys.length) = some ⟨pc', .exit⟩ := by
        change (X.tr b)[ys.length]? = _
        rw [hys]
        simp
      have hlen : (X.tr b).length = ys.length + 1 := by rw [hys]; simp
      obtain ⟨d, hd, hdx⟩ := ht.exit_event_state hb hget
      exact ⟨ys.length, by omega, Or.inr ⟨by omega, pc', hget⟩, d, hd, hdx⟩
    · cases o with
      | none => exact absurd hs (ht.tracked b _ hb)
      | some d =>
        by_cases hdx : d.exitOff = none
        · exact absurd (Or.inl ⟨d, hs, hdx⟩) hcon
        · exact ⟨(X.tr b).length, le_rfl, Or.inl rfl, d, hs, hdx⟩
  have hkexit : ∀ pe, k + 1 = (X.tr b).length → X.get (b, k) = some pe → k < (X.tr b).length :=
    fun _ h _ => by omega
  rcases d with p | (l | m | s' | c)
  · simp [ThreadD.exitOff] at hex
  · -- the loader
    have hw := ht.role_warp hb hk hσk
    simp only [roleWarp] at hw
    have hw11 : b % L.block / 32 = 11 := hw
    have hEO := electedOrIdle_of hbsel hbc (by omega)
    have hsite : l.site = .exitArrive ∨ l.site = .exitWait ∨ l.site = .exit := by
      obtain ⟨site, mm, n, q, cp, r, x⟩ := l
      cases site <;> simp [ThreadD.exitOff, Loader.exitOff] at hex ⊢
    have hq := (ht.loader_exit_query hb hσk).1 (by rcases hsite with h | h | h <;> simp [h])
    rcases hq with hNC | hEx
    · obtain ⟨j, pc, p, acq, sc, pcr, src, bs, rr, hjk, h1, h2, h3, h4, h5⟩ :=
        noclaim_of_query ht hb hNC
      exact ack_contra ht hag hg hb hcl hσg hsd hgpoll harr hsel hk hσk hex hjk h1 h2 h3 h4 h5
    · exact absurd hEx (not_electOut_of hEO k)
  · -- the MMA warp
    have hw := ht.role_warp hb hk hσk
    simp only [roleWarp] at hw
    have heven : b / L.block % 2 = 0 := by
      have h89 : ClcRing.warpOf f = 8 ∨ ClcRing.warpOf f = 9 := by omega
      have hc0 := ctaOf_of_warp89 f h89
      omega
    by_cases hE : ∃ j pc mask inst leader, X.get (b, j) = some ⟨pc, .elect mask inst leader⟩
    · obtain ⟨j, pc, mask, inst, leader, hel⟩ := hE
      have hlead := electedOrIdle_of hbsel hbc (by omega) j pc mask inst leader hel
      have hel' : X.Elect (b, j) pc mask inst (laneOf L b) := by
        unfold Execution.Elect
        rw [← hlead]
        exact hel
      rcases ht.mma_leader hb heven (by omega) hel' with hA | hB | hC
      · obtain ⟨m', hm, hx, -⟩ := hA
        exact hcon (Or.inl ⟨.inr (.mma m'), hm, hx⟩)
      · obtain ⟨-, j', pc', p', acq', sc', pcr', src', bs', rr', hl, h1, h2, h3, h4, h5⟩ := hB
        have hlt : j' + 1 < (X.tr b).length := (List.getElem?_eq_some_iff.mp h2).1
        have hjk : j' + 1 < k := by
          rcases hkend with rfl | ⟨hk1, pe, hpe⟩
          · exact hlt
          · have hne : j' + 1 ≠ k := by
              intro hjk
              rw [hjk] at h2
              have : X.get (b, k) = some ⟨pcr', .rd src' bs'⟩ := h2
              rw [hpe] at this
              cases this
            omega
        exact ack_contra ht hag hg hb hcl hσg hsd hgpoll harr hsel hk hσk hex hjk h1 h2 h3 h4 h5
      · obtain ⟨hC1, hC2⟩ := hC
        rcases hkend with rfl | ⟨hk1, pe, hpe⟩
        · rw [hσk] at hC1
          cases hC1
        · have hl : (X.tr b).getLast? = some ⟨pe, .exit⟩ := by
            rw [List.getLast?_eq_getElem?]
            have hlast : (X.tr b).length - 1 = k := by omega
            rw [hlast]
            exact hpe
          exact hC2 pe hl
    · obtain ⟨d', hd', hdx', -⟩ := ht.mma_unelected hb heven (by omega)
        (fun j pc mask inst leader h => hE ⟨j, pc, mask, inst, leader, h⟩)
      exact hcon (Or.inl ⟨d', hd', hdx'⟩)
  · -- the scheduler
    have hw := ht.role_warp hb hk hσk
    simp only [roleWarp] at hw
    have hw10 : b % L.block / 32 = 10 := hw
    have hEO := electedOrIdle_of hbsel hbc (by omega)
    have hsite : s'.site = .exitArrive ∨ s'.site = .exitWait ∨ s'.site = .exit := by
      obtain ⟨site, ap, cp, r, x⟩ := s'
      cases site <;> simp [ThreadD.exitOff, Scheduler.exitOff] at hex ⊢
    have hq := (ht.sched_exit_query hb hσk).1 (by rcases hsite with h | h | h <;> simp [h])
    rcases hq with hNC | hEx
    · obtain ⟨j, pc, p, acq, sc, pcr, src, bs, rr, hjk, h1, h2, h3, h4, h5⟩ :=
        noclaim_of_query ht hb hNC
      exact ack_contra ht hag hg hb hcl hσg hsd hgpoll harr hsel hk hσk hex hjk h1 h2 h3 h4 h5
    · exact absurd hEx (not_electOut_of hEO k)
  · -- the consumer
    have hw := ht.role_warp hb hk hσk
    simp only [roleWarp] at hw
    rcases hkend with rfl | ⟨hk1, pe, hpe⟩
    · obtain ⟨j, pc, p, acq, sc, pcr, src, bs, rr, h1, h2, h3, h4, h5⟩ :=
        ht.cons_exit_read hb hσk hex
      have hjk : j + 1 < (X.tr b).length := (List.getElem?_eq_some_iff.mp h2).1
      exact ack_contra ht hag hg hb hcl hσg hsd hgpoll harr hsel hk hσk hex hjk h1 h2 h3 h4 h5
    · obtain ⟨j, pc, p, acq, sc, pcr, src, bs, rr, hjk, h1, h2, h3, h4, h5⟩ :=
        ht.consumer_exit hb hpe hσk rfl (by omega)
      exact ack_contra ht hag hg hb hcl hσg hsd hgpoll harr hsel hk hσk hex hjk h1 h2 h3 h4 h5

/-- **The leader scheduler's acknowledgement wait is blocked** (`AckBlocked`): at a failed
acknowledgement poll, some thread of a selector has arrived fewer times than the scheduler's
successful polls, and it is not in an exit stage. -/
theorem ack_blocked_proved (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hub : ∀ g k pc f, X.get (g, k) ≠ some ⟨pc, .ub f⟩)
    (hag : AllResponsesAgree L X) :
    AckBlocked L X := by
  intro g pc p acq sc before hg hlead hwarp hlast hstate hpar
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
  have hlen : (X.tr g).length = ys.length + 1 := by rw [hys]; simp
  have hys' : (X.tr g).take ys.length = ys := by rw [hys]; simp
  have hgk : X.get (g, ys.length) = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) p
      false acq sc⟩ := by
    change (X.tr g)[ys.length]? = _
    rw [hys]
    simp
  obtain ⟨r, hσ0, hrw⟩ := wait_role hX ht (Frame.lt_of_get hX hgk) hgk rfl
  obtain ⟨s, rfl⟩ : ∃ s, r = .sched s := by
    cases r with
    | loader l => simp [roleWarp, hwarp] at hrw
    | mma m => simp [roleWarp, hwarp] at hrw
    | cons c => simp [roleWarp, hwarp] at hrw
    | sched s => exact ⟨s, rfl⟩
  have hsite : s.site = .ackWait := ht.sched_ack_wait_site hg hgk hσ0 rfl
  have hσ0' : (code L g).toMachine.after (some (code L g).init) ys =
      some (some (.inr (.sched s))) := by
    unfold Frame.stateAt at hσ0
    rw [hys'] at hσ0
    exact hσ0
  have hσlen : Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.sched s))) := by
    unfold Frame.stateAt
    rw [List.take_length, hys, Machine.after_snoc (code L g).toMachine (some (code L g).init) ys,
      hσ0']
    show (code L g).next (.inr (.sched s)) _ = _
    simp [code, Scheduler.next, hsite]
  have hσp : Frame.stateAt (code L) X g ((X.tr g).length - 1) = some (some (.inr (.sched s))) := by
    rw [hlen]
    simpa using hσ0
  have hc : g / L.block = 2 * (g / L.block / 2) := by omega
  obtain ⟨hT, f, hf⟩ := ClcRing.ack_pigeonhole hpre hX ht hg hc hwarp hσp hlast hstate hpar
  have hN : okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) (X.tr g) =
      okPolls (clcResp L g) (X.tr g) :=
    ht.sched_ack_count hg (fun k pc' f' => hub g k pc' f') hσlen hsite
  have hgrid := hpre.grid
  have hgb : g / L.block < L.grid := by
    unfold Launch.threads at hg
    have hb0 : 0 < L.block := by rw [hpre.block]; norm_num
    rw [Nat.div_lt_iff_lt_mul hb0]
    exact hg
  have hc2 : 2 * (g / L.block / 2) + 1 < L.grid := by omega
  obtain ⟨b, hb, hbsel, hbc⟩ := ack_candidate hpre hX ht f hc2
  have hcl : g / L.block / 2 = b / L.block / 2 := by
    simp only [ClcRing.consumerSel, decide_eq_true_eq] at hbsel
    have := ClcRing.ctaOf_lt f
    omega
  have hstart : X.tr b ≠ [] :=
    ht.cluster_started hg hgk hσ0 hb (by
      rw [clusterOfCta_eq hpre, clusterOfCta_eq hpre]
      omega)
  have hA : clcAck L b = Bar.loc L (g / L.block) ⟨.clc, 0, false⟩ := by
    unfold clcAck
    congr 1
    omega
  have harrf : arrivals (clcAck L b) (X.tr b) ≤ before.phase := by
    have h1 := ClcRing.ack_arrivals_le hX hbsel
    have h2 : (ClcRing.slot L (g / L.block / 2)).empty 0 = clcAck L b := by
      simp only [ClcRing.slot, clcAck]
      congr 1
      omega
    rw [h2] at h1
    rw [← hA] at hf
    omega
  have hgpoll : ∀ j pc' p' acq' sc',
      (X.tr g)[j]? = some ⟨pc', .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p' true acq' sc'⟩ →
      j + 1 < (X.tr g).length := by
    intro j pc' p' acq' sc' hj
    have hjlt : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp hj).1
    have hjk : j ≠ ys.length := by
      intro hj'
      subst hj'
      have h1 := hgk
      change (X.tr g)[ys.length]? = _ at h1
      rw [h1] at hj
      have h2 := congrArg (fun e : Event => e.kind) (Option.some.inj hj)
      simp only [Kind.wait.injEq] at h2
      have h3 := congrArg Loc.addr h2.1
      simp [Bar.loc, Bar.off] at h3
    omega
  have harr' : arrivals (clcAck L b) (X.tr b) < okPolls (clcResp L g) (X.tr g) := by
    rw [← hN, ← hT]
    omega
  refine ⟨b, hb, hstart, ⟨f, hbsel⟩, ?_,
    ack_nonexit ht hag hg hb hcl hbsel hbc hσlen hsite hgpoll harr'⟩
  have hE : arrivals (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) (X.tr b) =
      arrivals (clcAck L b) (X.tr b) := by rw [hA]
  rw [hE, ← hT]
  omega
end
end PTX.Kernels.Fp16Gemm8192.Proof
