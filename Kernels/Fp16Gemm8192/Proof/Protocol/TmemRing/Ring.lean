-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Protocol.Slots
public import Kernels.Fp16Gemm8192.Proof.Protocol.Core
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Lemmas.Exec.Order.CausalThreadCount
public import Lemmas.Protocol.MbarCount
public import Lemmas.Protocol.MbarRingItems
public import Lemmas.Protocol.PollIndex
public import Lemmas.Protocol.Poller
public import Lemmas.Protocol.RingSlot

public section

/-! # The records of the accumulator ring -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An arrival without bytes. -/
@[expose] def isArrival (q : Record Ref) : Bool := decide (q.action = .arrive 1 0 ∧ q.fault = none)

/-- A commit notification, faulting or not. -/
@[expose] def isNotify (q : Record Ref) : Bool := decide (q.action = .arrive 1 0)

theorem isArrival_iff (q : Record Ref) :
    isArrival q = true ↔ q.action = .arrive 1 0 ∧ q.fault = none := by
  simp [isArrival]

/-- The producer of buffer `j`: the thread of MMA warp `8 + j` of the leader CTA that polls the
empty barrier successfully. -/
@[expose] def producer (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) : Nat :=
  pollerOf X (producerThread L c j) ((slot L c j).empty 0) (2 * c * L.block + 32 * (8 + j.val))

theorem producer_thread (hpre : Pre P L mem0) (c : Nat) (j : Fin 2) :
    producerThread L c j (producer L X c j) = true := by
  have := j.isLt
  refine pollerOf_sel ?_
  simp only [producerThread, decide_eq_true_eq, hpre.block]
  omega

theorem producer_cta (hpre : Pre P L mem0) (c : Nat) (j : Fin 2) :
    producer L X c j / L.block = 2 * c := by
  have h := producer_thread (X := X) hpre c j
  simp only [producerThread, decide_eq_true_eq] at h
  exact h.1

/-- A thread of the producer selector that polls the empty barrier successfully is
`producer`. -/
theorem producer_eq (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {j : Fin 2} {g jj pc p : Nat} {acq : Bool} {sc : MbarScope}
    (hg : producerThread L c j g = true)
    (he : X.get (g, jj) = some ⟨pc, .wait ((slot L c j).empty 0) p true acq sc⟩) :
    g = producer L X c j := by
  refine pollerOf_eq (fun hg hh he he' => ?_) hg he
  simp only [producerThread, decide_eq_true_eq] at hg hh
  have := j.isLt
  exact mma_unique hX ht (hg.1.trans hh.1.symm) (hg.2.trans hh.2.symm) (by omega) he he' rfl rfl

/-- The source of a record of buffer `j`'s full barrier `k`. -/
theorem full_src (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {j k : Fin 2} {r : Record Ref} (hr : r ∈ X.objects ((slot L c j).full k)) :
    BarSource L X ⟨.acc, j.val, true⟩ (2 * c + k.val) r :=
  bar_source (b := ⟨.acc, j.val, true⟩) hX ht j.isLt hr

/-- The source of a record of buffer `j`'s empty barrier. -/
theorem empty_src (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {j : Fin 2} {a : Fin 1} {r : Record Ref} (hr : r ∈ X.objects ((slot L c j).empty a)) :
    BarSource L X ⟨.acc, j.val, false⟩ (2 * c) r :=
  bar_source (b := ⟨.acc, j.val, false⟩) hX ht j.isLt hr

/-- A commit notifying a full barrier is the producer's, on its CTA's full barrier. -/
theorem notify_producer (ht : ThreadFacts L X) {c g jj : Nat} {j : Fin 2} {mm : Mma.D}
    (hg : g < L.threads) (hle : jj ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g jj = some (some (.inr (.mma mm)))) (hjw : j.val = mm.w % 2)
    (hc : g / L.block = 2 * c) : producerThread L c j g = true := by
  have hw := ht.role_warp hg hle hσ
  simp only [roleWarp] at hw
  simp only [producerThread, decide_eq_true_eq]
  omega

/-- An object action of a commit notification is of a notified commit to its target. -/
theorem notify_facts {m : Loc} {c : EvId} {rank : Fin 16} {act : MBarrier.Action}
    (h : objectAction X X.async m (.async c (.tcNotify rank)) = some act) :
    ∃ pc s, X.get c = some ⟨pc, .tc (.commit s)⟩ ∧ TcCommit.target s rank = some m ∧
      rank ∈ X.tcNotified c := by
  simp only [objectAction] at h
  cases hg : X.get c with
  | none => simp [hg] at h
  | some ev =>
    obtain ⟨pc, k⟩ := ev
    cases k with
    | tc k' =>
      cases k' with
      | commit s =>
        by_cases hc : TcCommit.target s rank = some m ∧ rank ∈ X.tcNotified c
        · exact ⟨pc, s, rfl, hc.1, hc.2⟩
        · simp [hg, hc] at h
      | _ => simp [hg] at h
    | _ => simp [hg] at h

/-! ### The records of a buffer's barriers -/
/-- Every record of an accumulator barrier is an initialization, a poll, or a unit arrival
without bytes. -/
theorem acc_record_cases (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {j : Fin 2} {f : Bool} {cta : Nat} {r : Record Ref}
    (hr : r ∈ X.objects (Bar.loc L cta ⟨.acc, j.val, f⟩)) :
    (∃ n, r.action = .init n) ∨ (∃ p ok, r.action = .pollParity p ok) ∨
      r.action = .arrive 1 0 := by
  cases bar_source (b := ⟨.acc, j.val, f⟩) hX ht j.isLt hr with
  | init ha => exact .inl ⟨_, ha⟩
  | poll _ _ ha => exact .inr (.inl ⟨_, _, ha⟩)
  | arrive _ _ ha => exact .inr (.inr (by cases f <;> exact ha))
  | notify _ _ _ ha => exact .inr (.inr ha)
  | copy _ _ _ _ _ hby => cases f <;> simp [Bar.copyBy] at hby
  | clc _ _ _ _ _ hby => cases f <;> simp [Bar.clcBy] at hby

/-- The first record of an accumulator barrier is its successful initialization, and every
other record has a state before it. -/
theorem acc_init (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {j : Fin 2} {f : Bool} {cta i : Nat} {r : Record Ref}
    (hi : (X.objects (Bar.loc L cta ⟨.acc, j.val, f⟩))[i]? = some r) :
    (∃ n, r.action = .init n) ∧ i = 0 ∧ r.fault = none ∨
      (∃ s, stateBefore (X.objects (Bar.loc L cta ⟨.acc, j.val, f⟩)) i = some s) := by
  have hr := List.mem_of_getElem? hi
  have hch := X.objects_checked hX (Bar.loc L cta ⟨.acc, j.val, f⟩)
  have hni := objects_noInval hX ht (Bar.loc L cta ⟨.acc, j.val, f⟩)
  obtain ⟨r0, h0, hid0, ha0, hf0⟩ := first_record hpre hX ht (b := ⟨.acc, j.val, f⟩) j.isLt hr
  obtain ⟨hfirst, hstate⟩ := ObjectInit.first_or_initialized hch hni hi h0 ha0 hf0
  by_cases hid : r.id = r0.id
  · have := hfirst hid
    subst this
    rw [h0] at hi
    cases hi
    exact .inl ⟨⟨_, ha0⟩, rfl, hf0⟩
  · exact .inr (hstate hid)

/-- A poll of an accumulator barrier does not fault. -/
theorem poll_clean (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {j : Fin 2} {f : Bool} {cta : Nat} :
    ∀ q ∈ X.objects (Bar.loc L cta ⟨.acc, j.val, f⟩),
      (∃ p ok, q.action = .pollParity p ok) → q.fault = none := by
  intro q hq ⟨p, ok, ha⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  rcases acc_init hpre hX ht hi with ⟨⟨n, hn⟩, -, -⟩ | ⟨s, hs⟩
  · rw [hn] at ha; cases ha
  · exact poll_fault_none (X.objects_checked hX _) hi hs ha

/-- Every state of an accumulator barrier has the barrier's count. -/
theorem expected_eq (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {j : Fin 2} {f : Bool} {cta : Nat} :
    ∀ k st, stateBefore (X.objects (Bar.loc L cta ⟨.acc, j.val, f⟩)) k = some st →
      st.expected = Bar.count ⟨.acc, j.val, f⟩ := by
  intro k st hs
  have hch := X.objects_checked hX (Bar.loc L cta ⟨.acc, j.val, f⟩)
  have hni := objects_noInval hX ht (Bar.loc L cta ⟨.acc, j.val, f⟩)
  unfold stateBefore at hs
  split_ifs at hs with hk0
  obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨r0, h0, -, ha0, hf0⟩ := first_record hpre hX ht (b := ⟨.acc, j.val, f⟩) j.isLt
    (List.mem_of_getElem? hr)
  have hlt := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨s, hs', he⟩ := ObjectInit.checked_expected_after_init hch hni h0 ha0 hf0
    (show 0 < k by omega) (by omega)
  unfold stateBefore at hs'
  simp only [hk0, ↓reduceIte, hs] at hs'
  cases hs'
  exact he

/-- Every state of an accumulator barrier has a zero transaction counter. -/
theorem tx_zero_acc (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {j : Fin 2}
    {f : Bool} {cta k : Nat} {st : State}
    (hs : stateBefore (X.objects (Bar.loc L cta ⟨.acc, j.val, f⟩)) k = some st) : st.tx = 0 :=
  tx_zero (X.objects_checked hX _) (objects_noInval hX ht _)
    (fun r hr n b ha => by
      rcases acc_record_cases hX ht hr with ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> rw [h] at ha <;> cases ha
      rfl)
    (fun r hr n ha => by
      rcases acc_record_cases hX ht hr with ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> rw [h] at ha <;> cases ha)
    hs

/-- A record of an accumulator barrier does not fault when its arrivals neither underflow nor
arrive in an unobserved phase. -/
theorem acc_fault_free (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {j : Fin 2} {f : Bool} {cta i : Nat} {r : Record Ref}
    (hi : (X.objects (Bar.loc L cta ⟨.acc, j.val, f⟩))[i]? = some r)
    (harr : r.action = .arrive 1 0 →
      r.fault ≠ some .arrivalUnderflow ∧ r.fault ≠ some .precedingPhaseNotObserved) :
    r.fault = none := by
  have hr := List.mem_of_getElem? hi
  rcases acc_init hpre hX ht hi with ⟨-, -, hf⟩ | ⟨s, hs⟩
  · exact hf
  rcases acc_record_cases hX ht hr with ⟨n, ha⟩ | ⟨p, ok, ha⟩ | ha
  · -- a second initialization is the first one
    obtain ⟨hid, -⟩ := init_source hX ht (b := ⟨.acc, j.val, f⟩) j.isLt hr ha
    obtain ⟨r0, h0, hid0, -, hf0⟩ := first_record hpre hX ht (b := ⟨.acc, j.val, f⟩) j.isLt hr
    have := ObjectInit.checked_record_index_eq (X.objects_checked hX _) hi h0 (hid.trans hid0.symm)
    subst this
    rw [h0] at hi
    cases hi
    exact hf0
  · exact poll_fault_none (X.objects_checked hX _) hi hs ha
  · exact arrive_fault_none (X.objects_checked hX _) hi hs (tx_zero_acc hX ht hs) ha
      (harr ha).1 (harr ha).2

/-! ### Notifications and arrivals -/
/-- **A notification is of the producer's commit.** An arrival on buffer `j`'s full barrier `k`
is the notification of rank `k` of a commit of the buffer's producer to the leader CTA's full
barrier. -/
theorem notify_record (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j k : Fin 2} {x : Record Ref}
    (hx : x ∈ X.objects ((slot L c j).full k)) (hda : x.action = .arrive 1 0) :
    ∃ jc pc sp, x.id = .async (producer L X c j, jc) (.tcNotify ⟨k.val, by omega⟩) ∧
      X.get (producer L X c j, jc) = some ⟨pc, .tc (.commit sp)⟩ ∧
      sp.mbar = (slot L c j).full 0 ∧
      TcCommit.target sp ⟨k.val, by omega⟩ = some ((slot L c j).full k) ∧
      (⟨k.val, by omega⟩ : Fin 16) ∈ X.tcNotified (producer L X c j, jc) := by
  have hblock := hpre.block
  cases full_src hX ht hx with
  | init ha' => rw [hda] at ha'; cases ha'
  | poll _ _ ha' => rw [hda] at ha'; cases ha'
  | arrive _ _ _ _ hby => exact absurd hby (by simp [Bar.arriveBy])
  | copy _ _ _ _ _ hby => exact absurd hby (by simp [Bar.copyBy])
  | clc _ _ _ _ _ hby => exact absurd hby (by simp [Bar.clcBy])
  | @notify h kk pc sp rank dd hid he htg ha' hσ hby hlead hrank hcta hmb =>
    obtain ⟨mm, rfl, hjw⟩ := hby
    have hh := V5.Frame.lt_of_get hX he
    have hk := k.isLt
    have hprod := notify_producer (c := c) ht hh (idx_le he) hσ hjw (by omega)
    have hcb := ht.commit_budget (b := ⟨.acc, j.val, true⟩) hh he hσ rfl htg j.isLt
    have hlc : h / L.block = 2 * c := by
      simp only [producerThread, decide_eq_true_eq] at hprod; exact hprod.1
    rw [hlc] at hcb hmb
    obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X) (g := h) (k := kk)
      (m := (slot L c j).empty 0) (by exact Nat.lt_of_lt_of_le (Nat.succ_pos _) hcb)
    have hp := producer_eq hX ht hprod he'
    have hr : rank = ⟨k.val, by omega⟩ := Fin.ext (by simp only; omega)
    rw [hr] at hid htg
    have hact := ((hX.tma.2.2.1 _).2.1 x hx).1
    rw [hid] at hact
    obtain ⟨-, -, -, -, hnot⟩ := notify_facts hact
    subst hp
    exact ⟨kk, pc, sp, hid, he, hmb, htg, hnot⟩

/-- The producer's spinning empty polls resume its commits: a commit of the producer to its
buffer's full barrier, with `s` earlier ones, is guarded by its successful empty polls with
`n` earlier ones for `n ≤ s`. -/
theorem commit_guard (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j k : Fin 2} {kk pc : Nat} {sp : TcCommit.Spec}
    (he : X.get (producer L X c j, kk) = some ⟨pc, .tc (.commit sp)⟩)
    (htg : TcCommit.target sp ⟨k.val, by omega⟩ = some ((slot L c j).full k)) {n : Nat}
    (hn : n ≤ ((X.tr (producer L X c j)).take kk).countP (commitsTo ((slot L c j).full 0))) :
    Resumes kernel X
      (producer L X c j, MbarRing.Poll.nth X ((slot L c j).empty 0) (producer L X c j) n)
      (producer L X c j, kk) := by
  have hh := V5.Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  have hcb := ht.commit_budget (b := ⟨.acc, j.val, true⟩) (cta := 2 * c + k.val) hh he hσ rfl
    htg j.isLt
  have hmb : sp.mbar = (slot L c j).full 0 := by
    obtain ⟨-, -, -, -, hmb⟩ := (ht.ring_event hh he hσ).commit _ _ _ _ rfl htg j.isLt
    rw [hmb, producer_cta hpre]
    rfl
  rw [hmb, producer_cta hpre] at hcb
  have hcb' : ((X.tr (producer L X c j)).take kk).countP (commitsTo ((slot L c j).full 0)) + 1 ≤
      okPolls ((slot L c j).empty 0) ((X.tr (producer L X c j)).take kk) := hcb
  exact MbarRing.Poll.guard (fun w pc m q acq sc hw => ht.wait_spins (V5.Frame.lt_of_get hX hw) hw)
    (len_of_get he) (by omega)

/-- An arrival on buffer `j`'s empty barrier is a consumer thread's arrival. -/
theorem empty_arrival (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {x : Record Ref}
    (hx : x ∈ X.objects ((slot L c j).empty 0)) (ha : x.action = .arrive 1 0) :
    ∃ b ka pc rel sc, x.id = .thread (consumerOf L c j b, ka) ∧
      X.get (consumerOf L c j b, ka) = some ⟨pc, .arrive ((slot L c j).empty 0) 0 1 rel sc⟩ := by
  have hblock := hpre.block
  cases empty_src hX ht hx with
  | init ha' => rw [ha] at ha'; cases ha'
  | poll _ _ ha' => rw [ha] at ha'; cases ha'
  | copy _ _ _ _ _ hby => exact absurd hby (by simp [Bar.copyBy])
  | clc _ _ _ _ _ hby => exact absurd hby (by simp [Bar.clcBy])
  | notify _ _ _ _ _ hby => exact absurd hby (by simp [Bar.commitBy])
  | @arrive g jj pc rel sc d hid he ha' hσ hby hcta =>
    obtain ⟨⟨cs, rfl⟩, hjw⟩ := hby
    simp only [Bar.arriveCta, Bar.arriveLeader, ↓reduceIte] at hcta
    have hg := V5.Frame.lt_of_get hX he
    have hw := ht.role_warp hg (idx_le he) hσ
    simp only [roleWarp] at hw
    have hj := j.isLt
    have hc' : g / L.block / 2 = c := by omega
    have hgb := consumerOf_of (L := L) (j := j) hc' hjw.symm
    refine ⟨_, jj, pc, rel, sc, by rw [hgb]; exact hid, by rw [hgb]; exact he⟩

/-- A consumer's spinning full polls guard its arrivals: an arrival of consumer `b` on the
empty barrier, with `t` earlier ones, is guarded by its successful full polls with `j' ≤ t`
earlier ones. -/
theorem arrive_guard (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {b : Fin 256} {ka pc tx cnt : Nat} {rel : Bool}
    {sc : MbarScope}
    (he : X.get (consumerOf L c j b, ka) =
      some ⟨pc, .arrive ((slot L c j).empty 0) tx cnt rel sc⟩) {n : Nat}
    (hn : n ≤ arrivals ((slot L c j).empty 0) ((X.tr (consumerOf L c j b)).take ka)) :
    Resumes kernel X
      (consumerOf L c j b, MbarRing.Poll.nth X ((slot L c j).full ((slot L c j).owner b))
        (consumerOf L c j b) n) (consumerOf L c j b, ka) := by
  have hblock := hpre.block
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  have hab := ht.arrival_budget (b := ⟨.acc, j.val, false⟩) (cta := 2 * c) hg he hσ rfl j.isLt
  have hgate : (Bar.gate ⟨.acc, j.val, false⟩).loc L (consumerOf L c j b / L.block) =
      (slot L c j).full ((slot L c j).owner b) := by
    rw [consumerOf_div (by omega)]
    rfl
  rw [hgate] at hab
  have hab' : arrivals ((slot L c j).empty 0) ((X.tr (consumerOf L c j b)).take ka) + 1 ≤
      okPolls ((slot L c j).full ((slot L c j).owner b))
        ((X.tr (consumerOf L c j b)).take ka) :=
    hab
  exact MbarRing.Poll.guard (fun w pc m q acq sc hw => ht.wait_spins (V5.Frame.lt_of_get hX hw) hw)
    (len_of_get he) (by omega)
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The accumulator ring as a ring of items -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The position of the producer's commit to the buffer's full barrier with `s` earlier ones. -/
@[expose] def commitAt (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) (s : Nat) : Nat :=
  nthEv X (commitsTo ((slot L c j).full 0)) (producer L X c j) s

/-- The position of consumer `b`'s arrival on the empty barrier with `t` earlier ones. -/
@[expose]
def arriveAt (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) (b : Fin 256) (t : Nat) : Nat :=
  nthEv X (arrivesOn ((slot L c j).empty 0)) (consumerOf L c j b) t

/-- The producer's successful empty poll with `n` earlier ones. -/
@[expose] def prodPoll (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) (n : Nat) : EvId :=
  (producer L X c j, MbarRing.Poll.nth X ((slot L c j).empty 0) (producer L X c j) n)

/-- Consumer `b`'s successful full poll with `t` earlier ones. -/
@[expose]
def consPoll (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) (b : Fin 256) (t : Nat) : EvId :=
  (consumerOf L c j b,
    MbarRing.Poll.nth X ((slot L c j).full ((slot L c j).owner b)) (consumerOf L c j b) t)

/-- The notification of rank `k` of the producer's commit of use `s`. -/
@[expose] def notifyRef (L : Launch) (X : Execution) (c : Nat) (j k : Fin 2) (s : Nat) : Ref :=
  .async (producer L X c j, commitAt L X c j s) (.tcNotify ⟨k.val, by omega⟩)

/-- Consumer `b`'s arrival of use `t`. -/
@[expose]
def arriveRef (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) (b : Fin 256) (t : Nat) : Ref :=
  .thread (consumerOf L c j b, arriveAt L X c j b t)

open Classical in
/-- The counted notifications of full barrier `k`: those with a fault-free record. -/
@[expose]
def fullItems (L : Launch) (X : Execution) (c : Nat) (j k : Fin 2) : Finset (Fin 1 × Nat) :=
  (Finset.univ ×ˢ Finset.range ((X.tr (producer L X c j)).length + 1)).filter
    (fun x => ∃ r ∈ X.objects ((slot L c j).full k), r.id = notifyRef L X c j k x.2 ∧
      r.fault = none)

/-- A bound on the consumers' trace lengths. -/
@[irreducible] def consBound (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) : Nat :=
  Finset.univ.sup (fun b : Fin 256 => (X.tr (consumerOf L c j b)).length)

theorem len_le_consBound (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) (b : Fin 256) :
    (X.tr (consumerOf L c j b)).length ≤ consBound L X c j := by
  unfold consBound
  exact Finset.le_sup (f := fun b : Fin 256 => (X.tr (consumerOf L c j b)).length)
    (Finset.mem_univ b)

/-- The consumers. -/
@[irreducible] def allCons : Finset (Fin 256) := Finset.univ

theorem mem_allCons (b : Fin 256) : b ∈ allCons := by
  unfold allCons
  exact Finset.mem_univ b

theorem card_allCons : allCons.card = 256 := by
  unfold allCons
  rw [Finset.card_univ, Fintype.card_fin]

open Classical in
/-- The counted arrivals of the empty barrier: those with a fault-free record. -/
@[expose]
def emptyItems (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) : Finset (Fin 256 × Nat) :=
  (allCons ×ˢ Finset.range (consBound L X c j + 1)).filter
    (fun y => ∃ r ∈ X.objects ((slot L c j).empty 0), r.id = arriveRef L X c j y.1 y.2 ∧
      r.fault = none)

theorem fullItems_mem {c : Nat} {j k : Fin 2} {x : Fin 1 × Nat} :
    x ∈ fullItems L X c j k → ∃ r ∈ X.objects ((slot L c j).full k),
      r.id = notifyRef L X c j k x.2 ∧ r.fault = none := by
  classical
  intro hx
  exact (Finset.mem_filter.mp hx).2

theorem emptyItems_mem {c : Nat} {j : Fin 2} {y : Fin 256 × Nat} :
    y ∈ emptyItems L X c j → ∃ r ∈ X.objects ((slot L c j).empty 0),
      r.id = arriveRef L X c j y.1 y.2 ∧ r.fault = none := by
  classical
  intro hy
  exact (Finset.mem_filter.mp hy).2

/-- A notification's action is a unit arrival without bytes. -/
theorem notify_action (hX : Consistent L kernel Prod mem0 X) {m : Loc} {r : Record Ref}
    (hr : r ∈ X.objects m) {i : EvId} {rank : Fin 16} (hid : r.id = .async i (.tcNotify rank)) :
    r.action = .arrive 1 0 := by
  have h := ((hX.tma.2.2.1 m).2.1 r hr).1
  rw [hid] at h
  simp only [objectAction] at h
  cases hg : X.get i with
  | none => simp [hg] at h
  | some ev =>
    obtain ⟨pc, k⟩ := ev
    cases k with
    | tc k' =>
      cases k' with
      | commit s =>
        by_cases hc : TcCommit.target s rank = some m ∧ rank ∈ X.tcNotified i
        · simp only [hg, hc, and_self, ↓reduceIte, Option.some.injEq] at h
          exact h.symm
        · simp [hg, hc] at h
      | _ => simp [hg] at h
    | _ => simp [hg] at h

/-- A fault-free arrival on full barrier `k` is a counted notification. -/
theorem fullItems_of_record (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j k : Fin 2} {r : Record Ref}
    (hr : r ∈ X.objects ((slot L c j).full k)) (hf : r.fault = none)
    (ha : r.action = .arrive 1 0) :
    ∃ x ∈ fullItems L X c j k, r.id = notifyRef L X c j k x.2 := by
  classical
  obtain ⟨jc, pc, sp, hid, he, hmb, -, -⟩ := notify_record hpre hX ht hr ha
  have hp : commitsTo ((slot L c j).full 0) ⟨pc, .tc (.commit sp)⟩ = true := by
    simp [commitsTo, hmb]
  set s := ((X.tr (producer L X c j)).take jc).countP (commitsTo ((slot L c j).full 0))
  have hs : commitAt L X c j s = jc := nthEv_eq he hp
  have hid' : r.id = notifyRef L X c j k s := by rw [hid, notifyRef, hs]
  refine ⟨(0, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_range.mpr ?_⟩, r, hr, hid', hf⟩, hid'⟩
  have h1 : s ≤ ((X.tr (producer L X c j)).take jc).length := List.countP_le_length
  have h2 := len_of_get he
  simp only [List.length_take] at h1
  change s < _
  omega

/-- A counted notification is of the producer's commit of its use, which notified it. -/
theorem fullItems_commit (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j k : Fin 2} {x : Fin 1 × Nat}
    (hx : x ∈ fullItems L X c j k) :
    ∃ pc sp, X.get (producer L X c j, commitAt L X c j x.2) = some ⟨pc, .tc (.commit sp)⟩ ∧
      TcCommit.target sp ⟨k.val, by omega⟩ = some ((slot L c j).full k) ∧
      (⟨k.val, by omega⟩ : Fin 16) ∈ X.tcNotified (producer L X c j, commitAt L X c j x.2) ∧
      ((X.tr (producer L X c j)).take (commitAt L X c j x.2)).countP
        (commitsTo ((slot L c j).full 0)) = x.2 := by
  obtain ⟨r, hr, hid, -⟩ := fullItems_mem hx
  obtain ⟨jc, pc, sp, hid', he, -, htg, hnot⟩ := notify_record hpre hX ht hr
    (notify_action hX hr hid)
  rw [hid, notifyRef] at hid'
  simp only [Ref.async.injEq, Prod.mk.injEq, true_and] at hid'
  rw [← hid'.1] at he hnot
  exact ⟨pc, sp, he, htg, hnot, (nthEv_spec_of_get he).2⟩

/-- A fault-free arrival on the empty barrier is a counted arrival. -/
theorem emptyItems_of_record (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {r : Record Ref}
    (hr : r ∈ X.objects ((slot L c j).empty 0)) (hf : r.fault = none)
    (ha : r.action = .arrive 1 0) :
    ∃ y ∈ emptyItems L X c j, r.id = arriveRef L X c j y.1 y.2 := by
  classical
  obtain ⟨b, ka, pc, rel, sc, hid, he⟩ := empty_arrival hpre hX ht hr ha
  have hp : arrivesOn ((slot L c j).empty 0) ⟨pc, .arrive ((slot L c j).empty 0) 0 1 rel sc⟩ =
      true := by simp [sourceArrive]
  set t := ((X.tr (consumerOf L c j b)).take ka).countP (arrivesOn ((slot L c j).empty 0))
  have hs : arriveAt L X c j b t = ka := nthEv_eq he hp
  have hid' : r.id = arriveRef L X c j b t := by rw [hid, arriveRef, hs]
  refine ⟨(b, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_allCons _,
    Finset.mem_range.mpr ?_⟩, r, hr, hid', hf⟩, hid'⟩
  have h1 : t ≤ ((X.tr (consumerOf L c j b)).take ka).length := List.countP_le_length
  have h2 := len_of_get he
  have h3 := len_le_consBound L X c j b
  simp only [List.length_take] at h1
  change t < _
  omega

/-- A counted arrival is consumer `b`'s arrival on the empty barrier of its use. -/
theorem emptyItems_arrive (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {y : Fin 256 × Nat}
    (hy : y ∈ emptyItems L X c j) :
    ∃ pc rel sc, X.get (consumerOf L c j y.1, arriveAt L X c j y.1 y.2) =
        some ⟨pc, .arrive ((slot L c j).empty 0) 0 1 rel sc⟩ ∧
      arrivals ((slot L c j).empty 0)
        ((X.tr (consumerOf L c j y.1)).take (arriveAt L X c j y.1 y.2)) = y.2 := by
  obtain ⟨r, hr, hid, -⟩ := emptyItems_mem hy
  have h := ((hX.tma.2.2.1 _).2.1 r hr).1
  rw [hid, arriveRef] at h
  obtain ⟨e, he⟩ : ∃ e, X.get (consumerOf L c j y.1, arriveAt L X c j y.1 y.2) = some e := by
    cases hg : X.get (consumerOf L c j y.1, arriveAt L X c j y.1 y.2) with
    | none => simp [objectAction, hg] at h
    | some e => exact ⟨e, rfl⟩
  obtain ⟨hp, hc⟩ := nthEv_spec_of_get he
  obtain ⟨pc, kind⟩ := e
  cases kind with
  | arrive m tx cnt rel sc =>
    have hm : m = (slot L c j).empty 0 := by simpa [sourceArrive] using hp
    subst hm
    have hg := V5.Frame.lt_of_get hX he
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
    obtain ⟨-, -, rfl, rfl⟩ := (ht.ring_event hg he hσ).arrive ⟨.acc, j.val, false⟩ (2 * c) _ _ _ _
      rfl j.isLt
    exact ⟨pc, rel, sc, he, hc⟩
  | _ => simp [sourceArrive] at hp

/-! ### The barriers' histories -/
/-- A non-initialization record of an accumulator barrier has a state before it. -/
theorem acc_state (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {j : Fin 2} {f : Bool} {cta i : Nat} {r : Record Ref}
    (hi : (X.objects (Bar.loc L cta ⟨.acc, j.val, f⟩))[i]? = some r)
    (hni : ∀ n, r.action ≠ .init n) :
    ∃ s, stateBefore (X.objects (Bar.loc L cta ⟨.acc, j.val, f⟩)) i = some s := by
  rcases acc_init hpre hX ht hi with ⟨⟨n, hn⟩, -, -⟩ | h
  · exact absurd hn (hni n)
  · exact h

/-- Glue from one history: a fault-free arrival in the phase a successful poll observed is
observed by the poll. -/
theorem observed_of_ids (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {m : Loc}
    {i k : Nat}
    {d w : Record Ref} (hi : (X.objects m)[i]? = some d) (hdf : d.fault = none)
    (hda : d.action = .arrive 1 0) (hs : ∃ s, stateBefore (X.objects m) i = some s)
    (hk : (X.objects m)[k]? = some w) (hww : w.reply.waited = some true)
    (ho : ∃ q, observedAt (X.objects m) k = some q)
    (hp : MbarRing.Poll.phaseOf X m d.id = MbarRing.Poll.observedOf X m w.id) :
    MbarObserved X d.id w.id := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨q, ho⟩ := ho
  have h1 := MbarRing.Poll.phaseOf_eq hX hi (q := s.phase) (by simp [phaseAt, hs])
  have h2 := MbarRing.Poll.observedOf_eq hX hk ho
  rw [h1, h2] at hp
  exact hX.observed_of_phase (objects_noInval hX ht _) hi hdf (by rw [hda]; trivial) hk hww
      (by simp [phaseAt, hs, hp]) ho

/-- The arrivals of an accumulator barrier are unit arrivals. -/
theorem acc_unit (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {j : Fin 2}
    {f : Bool} {cta : Nat} :
    ∀ (i : Nat) (r : Record Ref) (n tx : Nat),
      (X.objects (Bar.loc L cta ⟨.acc, j.val, f⟩))[i]? = some r → r.fault = none →
      r.action = .arrive n tx → n = 1 ∧ tx = 0 := by
  intro i r n tx hi _ ha
  rcases acc_record_cases hX ht (List.mem_of_getElem? hi) with ⟨_, h⟩ | ⟨_, _, h⟩ | h <;>
    rw [h] at ha <;> cases ha
  exact ⟨rfl, rfl⟩

/-- Consumer `b`'s successful full polls alternate parity with offset `0`. -/
theorem cons_alt (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (c : Nat) (j : Fin 2) (b : Fin 256) :
    SelectedAlternates (objectThreadSelected (consumerOf L c j b))
      (X.objects ((slot L c j).full ((slot L c j).owner b))) 0 :=
  MbarRing.Poll.alternates hX (poll_clean hpre hX ht (cta := 2 * c + b.val / 128) (f := true))
    (fun k pc p acq sc he => by
      have hg := V5.Frame.lt_of_get hX he
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
      exact ht.poll_parity (b := ⟨.acc, j.val, true⟩) (cta := 2 * c + b.val / 128) hg he hσ rfl
        j.isLt)

/-- The producer's successful empty polls alternate parity with offset `1`. -/
theorem prod_alt (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (c : Nat) (j : Fin 2) :
    SelectedAlternates (objectThreadSelected (producer L X c j))
      (X.objects ((slot L c j).empty 0)) 1 :=
  MbarRing.Poll.alternates hX (poll_clean hpre hX ht (cta := 2 * c) (f := false))
    (fun k pc p acq sc he => by
      have hg := V5.Frame.lt_of_get hX he
      obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
      exact ht.poll_parity (b := ⟨.acc, j.val, false⟩) (cta := 2 * c) hg he hσ rfl j.isLt)

/-- The record of consumer `b`'s successful full poll with `t` earlier ones. -/
theorem consPoll_record (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {b : Fin 256} {t : Nat}
    (h : t < okPolls ((slot L c j).full ((slot L c j).owner b)) (X.tr (consumerOf L c j b))) :
    ∃ k w, (X.objects ((slot L c j).full ((slot L c j).owner b)))[k]? = some w ∧
      w.id = .thread (consPoll L X c j b t) ∧ w.reply.waited = some true ∧ w.fault = none ∧
      selectedBefore (objectThreadSelected (consumerOf L c j b))
        (X.objects ((slot L c j).full ((slot L c j).owner b))) k = t :=
  let ⟨k, w, _, hk, hid, _, hww, hwf, hsel⟩ :=
    MbarRing.Poll.record hX (poll_clean hpre hX ht (cta := 2 * c + b.val / 128) (f := true)) h
  ⟨k, w, hk, hid, hww, hwf, hsel⟩

/-- The record of the producer's successful empty poll with `n` earlier ones. -/
theorem prodPoll_record (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {n : Nat}
    (h : n < okPolls ((slot L c j).empty 0) (X.tr (producer L X c j))) :
    ∃ k w, (X.objects ((slot L c j).empty 0))[k]? = some w ∧
      w.id = .thread (prodPoll L X c j n) ∧ w.reply.waited = some true ∧ w.fault = none ∧
      selectedBefore (objectThreadSelected (producer L X c j))
        (X.objects ((slot L c j).empty 0)) k = n :=
  let ⟨k, w, _, hk, hid, _, hww, hwf, hsel⟩ :=
    MbarRing.Poll.record hX (poll_clean hpre hX ht (cta := 2 * c) (f := false)) h
  ⟨k, w, hk, hid, hww, hwf, hsel⟩

/-! ### The ring -/
/-- **Buffer `j` of cluster `c` as a ring of items.** -/
@[expose]
def ring (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (c : Nat) (j : Fin 2) : MbarRing.Items.Ring L kernel Prod X 1 256 2 (fun _ => 1) where
  owner := (slot L c j).owner
  ownF _ _ := 0
  wE _ n := prodPoll L X c j n
  opF _ _ s := (producer L X c j, commitAt L X c j s)
  itF f _ s := notifyRef L X c j f s
  wF b t := consPoll L X c j b t
  cm b t := (consumerOf L c j b, arriveAt L X c j b t)
  note b _ t := arriveRef L X c j b t
  SF f := fullItems L X c j f
  phF f x := MbarRing.Poll.phaseOf X ((slot L c j).full f) (notifyRef L X c j f x.2)
  SE _ := emptyItems L X c j
  phE _ y := MbarRing.Poll.phaseOf X ((slot L c j).empty 0) (arriveRef L X c j y.1 y.2)
  oF b t := MbarRing.Poll.observedOf X ((slot L c j).full ((slot L c j).owner b))
    (.thread (consPoll L X c j b t))
  oE _ n := MbarRing.Poll.observedOf X ((slot L c j).empty 0) (.thread (prodPoll L X c j n))
  cover _ _ := ⟨0, Subsingleton.elim _ _⟩
  guardP f x hx n _ hn := by
    obtain ⟨pc, sp, he, htg, -, hc⟩ := fullItems_commit hpre hX ht hx
    exact commit_guard hpre hX ht he htg (by rw [hc]; exact hn)
  issueF f x hx := by
    obtain ⟨pc, sp, he, -, hnot, -⟩ := fullItems_commit hpre hX ht hx
    exact .single (DepStep.issue ⟨_, he⟩ hnot (by simp) (by simp) (by simp) (by simp))
  guardM _ y hy t htj := by
    obtain ⟨pc, rel, sc, he, hc⟩ := emptyItems_arrive hX ht hy
    exact arrive_guard hpre hX ht he (by rw [hc]; exact htj)
  issue _ _ _ := .refl
  obsF b t hw x hx hp := by
    obtain ⟨r, hr, hid, hf⟩ := fullItems_mem hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have hda := notify_action hX hr hid
    obtain ⟨k, w, hk, hwid, hww, -, -⟩ := consPoll_record hpre hX ht
      ((MbarRing.Poll.nth_present (X := X)).mp hw)
    obtain ⟨st, -, -, ho⟩ := MbarRing.Poll.observed_some (X.objects_checked hX _)
        (objects_noInval hX ht _) (δ := 0)
      (by omega) (cons_alt hpre hX ht c j b) hk (objectThreadSelected_iff.mpr ⟨_, hwid⟩) hww
      (Nat.zero_le _)
    have := observed_of_ids hX ht hi hf hda
      (acc_state hpre hX ht (cta := 2 * c + b.val / 128) (f := true) hi
        (by intro n h; rw [hda] at h; cases h)) hk hww ⟨_, ho⟩ (by rw [hid, hwid]; exact hp)
    rw [hid, hwid] at this
    exact Witness.of_mbarObserved this
  obsE _ n hn hw y hy hp := by
    obtain ⟨r, hr, hid, hf⟩ := emptyItems_mem hy
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have hda : r.action = .arrive 1 0 := by
      obtain ⟨pc, rel, sc, he, -⟩ := emptyItems_arrive hX ht hy
      have h := ((hX.tma.2.2.1 _).2.1 r hr).1
      rw [hid, arriveRef] at h
      simp [objectAction, he] at h
      exact h.symm
    obtain ⟨k, w, hk, hwid, hww, -, hsel⟩ := prodPoll_record hpre hX ht
      ((MbarRing.Poll.nth_present (X := X)).mp hw)
    obtain ⟨st, -, -, ho⟩ := MbarRing.Poll.observed_some (X.objects_checked hX _)
        (objects_noInval hX ht _) (δ := 1)
      (by omega) (prod_alt hpre hX ht c j) hk (objectThreadSelected_iff.mpr ⟨_, hwid⟩) hww
      (by omega)
    have := observed_of_ids hX ht hi hf hda
      (acc_state hpre hX ht (cta := 2 * c) (f := false) hi
        (by intro n h; rw [hda] at h; cases h)) hk hww ⟨_, ho⟩ (by rw [hid, hwid]; exact hp)
    rw [hid, hwid] at this
    exact Witness.of_mbarObserved this
  fullF b t hw := by
    classical
    obtain ⟨k, w, hk, hwid, hww, -, -⟩ := consPoll_record hpre hX ht
      ((MbarRing.Poll.nth_present (X := X)).mp hw)
    obtain ⟨st, hst, hpos, ho⟩ := MbarRing.Poll.observed_some (X.objects_checked hX _)
        (objects_noInval hX ht _) (δ := 0)
      (by omega) (cons_alt hpre hX ht c j b) hk (objectThreadSelected_iff.mpr ⟨_, hwid⟩) hww
      (Nat.zero_le _)
    have hcard :=
      (X.objects_checked hX ((slot L c j).full ((slot L c j).owner b))).card_unit_arrivals_phase
      (objects_noInval hX ht _) (n := 1) (q := st.phase - 1)
      (fun i r n tx hi hf ha => (acc_unit (cta := 2 * c + b.val / 128) (f := true) hX ht i r n tx
        hi hf ha).1)
      (fun i s _ hs => expected_eq (cta := 2 * c + b.val / 128) (f := true) hpre hX ht i s hs)
      (incrementsBefore_zero hX ht _) (List.getElem?_eq_some_iff.mp hk).1.le hst (by omega)
    obtain ⟨i, hiP⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
    obtain ⟨r, tx, hi, ha, hf, hph⟩ := (Finset.mem_filter.mp hiP).2
    have htx := (acc_unit (cta := 2 * c + b.val / 128) (f := true) hX ht i r 1 tx hi hf ha).2
    subst htx
    obtain ⟨x, hx, hid⟩ := fullItems_of_record hpre hX ht (List.mem_of_getElem? hi) hf ha
    refine Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    show MbarRing.Poll.phaseOf X _ (notifyRef L X c j _ x.2) =
      MbarRing.Poll.observedOf X _ (.thread (consPoll L X c j b t))
    rw [← hid, ← hwid, MbarRing.Poll.phaseOf_eq hX hi hph, MbarRing.Poll.observedOf_eq hX hk ho]
  fullE _ n hn hw := by
    classical
    obtain ⟨k, w, hk, hwid, hww, -, hsel⟩ := prodPoll_record hpre hX ht
      ((MbarRing.Poll.nth_present (X := X)).mp hw)
    obtain ⟨st, hst, hpos, ho⟩ := MbarRing.Poll.observed_some (X.objects_checked hX _)
        (objects_noInval hX ht _) (δ := 1)
      (by omega) (prod_alt hpre hX ht c j) hk (objectThreadSelected_iff.mpr ⟨_, hwid⟩) hww
      (by omega)
    have hcard := (X.objects_checked hX ((slot L c j).empty 0)).card_unit_arrivals_phase
        (objects_noInval hX ht ((slot L c j).empty 0))
      (n := 256) (q := st.phase - 1)
      (fun i r n tx hi hf ha => (acc_unit (cta := 2 * c) (f := false) hX ht i r n tx
        hi hf ha).1)
      (fun i s _ hs => expected_eq (cta := 2 * c) (f := false) hpre hX ht i s hs)
      (incrementsBefore_zero hX ht _) (List.getElem?_eq_some_iff.mp hk).1.le hst (by omega)
    refine (le_of_eq hcard.symm).trans (card_positions_le
      (X.objects_checked hX ((slot L c j).empty 0)) _
      (fun y => arriveRef L X c j y.1 y.2) _ (fun i hiP => ?_))
    obtain ⟨r, tx, hi, ha, hf, hph⟩ := (Finset.mem_filter.mp hiP).2
    have htx := (acc_unit (cta := 2 * c) (f := false) hX ht i r 1 tx hi hf ha).2
    subst htx
    obtain ⟨y, hy, hid⟩ := emptyItems_of_record hpre hX ht (List.mem_of_getElem? hi) hf ha
    refine ⟨r, hi, y, Finset.mem_filter.mpr ⟨hy, ?_⟩, hid⟩
    show MbarRing.Poll.phaseOf X _ (arriveRef L X c j y.1 y.2) =
      MbarRing.Poll.observedOf X _ (.thread (prodPoll L X c j n))
    rw [← hid, ← hwid, MbarRing.Poll.phaseOf_eq hX hi hph, MbarRing.Poll.observedOf_eq hX hk ho]
  ltF b t t' hlt hw := by
    have h := (MbarRing.Poll.nth_present (X := X)).mp hw
    exact ⟨(MbarRing.Poll.nth_present (X := X)).mpr (by omega),
      MbarRing.Poll.observed_lt hX (δ := 0) (by omega)
        (poll_clean hpre hX ht (cta := 2 * c + b.val / 128) (f := true)) (objects_noInval hX ht _)
        (cons_alt hpre hX ht c j b) (Nat.zero_le _) hlt h⟩
  ltE _ n n' h1 hlt hw := by
    have h := (MbarRing.Poll.nth_present (X := X)).mp hw
    exact ⟨(MbarRing.Poll.nth_present (X := X)).mpr (by omega),
      MbarRing.Poll.observed_lt hX (δ := 1) (by omega)
        (poll_clean hpre hX ht (cta := 2 * c) (f := false)) (objects_noInval hX ht _)
        (prod_alt hpre hX ht c j) h1 hlt h⟩
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof
