-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar
public import Lemmas.Protocol.TmaUnitsFault
public import Lemmas.Protocol.TmaUnitsBlock
public import Lemmas.Protocol.PollLe
public import Lemmas.Kernel.ElectSource
public import Lemmas.Protocol.NotifyBlocker
public import Lemmas.Protocol.GatedFaults
public import Lemmas.Protocol.KindRingBlock
public import Lemmas.Protocol.KindRingGate
public import Lemmas.Protocol.NoIncRing
public import Lemmas.Protocol.NoIncBlocker
public import Lemmas.Protocol.NoIncUnits
public import Lemmas.Protocol.UnitBlocker
public import Lemmas.Protocol.UnitObjBlocker
public import Lemmas.Protocol.ReachJoint
public import Lemmas.Protocol.UnitsTrace

public section

/-! # The load rings: Q, K/V and Bias

The Q stages (`qFull`, `qEmpty`), the K/V slots (`kvFull`, `kvEmpty`) and the Bias stages
(`biasFull`, `biasEmpty`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX PTX.V5 PTX.V5.Domain PTX.MbarRing Iface

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Counting -/

/-- A count gated at every event by another count is bounded by it in every prefix. -/
theorem countP_take_le_of_gate {P Q : Event → Bool} (l : List Event)
    (h : ∀ k e, l[k]? = some e → P e = true → (l.take k).countP P < (l.take k).countP Q) :
    ∀ n, (l.take n).countP P ≤ (l.take n).countP Q := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    cases he : l[n]? with
    | none =>
      have hn : l.length ≤ n := by
        by_contra hc
        rw [List.getElem?_eq_getElem (by omega)] at he
        cases he
      rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le hn] at ih
      exact ih
    | some e =>
      rw [List.take_add_one, he]
      simp only [Option.toList_some, List.countP_append, List.countP_singleton]
      by_cases hP : P e = true
      · have := h n e he hP
        simp only [hP, ↓reduceIte]
        split <;> omega
      · simp only [hP, Bool.false_eq_true, ↓reduceIte]
        split <;> omega

/-- A count gated at every event by another count is bounded by it over the whole list. -/
theorem countP_le_of_gate {P Q : Event → Bool} (l : List Event)
    (h : ∀ k e, l[k]? = some e → P e = true → (l.take k).countP P < (l.take k).countP Q) :
    l.countP P ≤ l.countP Q := by
  have := countP_take_le_of_gate l h l.length
  rwa [List.take_length] at this

theorem arrivesOn_kind {l : Loc} {e : Event} (h : arrivesOn l e = true) :
    ∃ tx c rel sc, e.kind = .arrive l tx c rel sc := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [arrivesOn, sourceArrive]

theorem issuesTo_kind {l : Loc} {e : Event} (h : issuesTo l e = true) :
    ∃ a sp, e.kind = .tensorIssue a sp ∧ sp.mbar = l := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [issuesTo]

theorem arriveOnTo_kind {l : Loc} {e : Event} (h : arriveOnTo l e = true) :
    e.kind = .asyncArrive l true := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [arriveOnTo]
  rename_i m' noinc
  cases noinc <;> simp_all

theorem commitsTo_kind {l : Loc} {e : Event} (h : commitsTo l e = true) :
    ∃ sp, e.kind = .tc (.commit sp) ∧ sp.mbar = l :=
  Notify.commit_of_commitsTo h

theorem polls_len (L : Launch) (X : Execution) (g : Nat) (b : Mb) :
    polls L X g (X.tr g).length b = okPolls (b.loc L (cta L g)) (X.tr g) := by
  simp [polls, pre]

theorem arrs_len (L : Launch) (X : Execution) (g : Nat) (b : Mb) :
    arrs L X g (X.tr g).length b = arrivals (b.loc L (cta L g)) (X.tr g) := by
  simp [arrs, pre]

theorem commits_len (L : Launch) (X : Execution) (g : Nat) (b : Mb) :
    Iface.commits L X g (X.tr g).length b = (X.tr g).countP (commitsTo (b.loc L (cta L g))) := by
  simp [Iface.commits, pre]

theorem issues_len (L : Launch) (X : Execution) (g : Nat) (b : Mb) :
    issues L X g (X.tr g).length b = (X.tr g).countP (issuesTo (b.loc L (cta L g))) := by
  simp [issues, pre]

theorem arriveOns_len (L : Launch) (X : Execution) (g : Nat) (b : Mb) :
    arriveOns L X g (X.tr g).length b = (X.tr g).countP (arriveOnTo (b.loc L (cta L g))) := by
  simp [arriveOns, pre]

theorem pollOffset_le (b : Mb) : b.pollOffset ≤ 1 := by
  cases b <;> simp [Mb.pollOffset]

/-! ## Elected lanes -/

/-- Two winners of full-mask elections in one warp are one thread. -/
theorem won_eq (hX : Consistent L kernel Assumptions.all m X) {g h j k pc pc' inst inst' : Nat}
    (hg : g < L.threads) (hh : h < L.threads) (hc : cta L g = cta L h) (hw : warp L g = warp L h)
    (he : At X g j ⟨pc, .elect 4294967295 inst (lane L g)⟩)
    (hf : At X h k ⟨pc', .elect 4294967295 inst' (lane L h)⟩) : g = h := by
  have hl := elect_winner hX (e := (g, j)) (f := (h, k)) he hf ⟨⟨hg, hh, hc⟩, hw⟩
  simp only [laneOf] at hl
  simp only [cta, warp] at hc hw
  have h1 := Nat.div_add_mod g L.block
  have h2 := Nat.div_add_mod h L.block
  have h3 := Nat.div_add_mod (g % L.block) 32
  have h4 := Nat.div_add_mod (h % L.block) 32
  rw [hc] at h1
  rw [hw, hl] at h3
  omega

open Classical in
/-- The winner of the full-mask elections of warp `w` of CTA `c` (thread `w * 32` of the CTA when
none won). -/
@[expose] def elLane (L : Launch) (X : Execution) (c w : Nat) : Nat :=
  if h : ∃ y j pc inst, y < L.threads ∧ cta L y = c ∧ warp L y = w ∧
      At X y j ⟨pc, .elect 4294967295 inst (lane L y)⟩
  then Classical.choose h else c * L.block + 32 * w

theorem elLane_eq (hX : Consistent L kernel Assumptions.all m X) {y j pc inst : Nat}
    (hy : y < L.threads) (he : At X y j ⟨pc, .elect 4294967295 inst (lane L y)⟩) :
    y = elLane L X (cta L y) (warp L y) := by
  have hex : ∃ y' j pc inst, y' < L.threads ∧ cta L y' = cta L y ∧ warp L y' = warp L y ∧
      At X y' j ⟨pc, .elect 4294967295 inst (lane L y')⟩ := ⟨y, j, pc, inst, hy, rfl, rfl, he⟩
  unfold elLane
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨j', pc', i', hy', hc', hw', he'⟩ := Classical.choose_spec hex
  exact won_eq hX hy hy' hc'.symm hw'.symm he he'

theorem elLane_cta (hp : Pre p L m) {c w : Nat} (hc : c < L.grid) (hw : w < 16) :
    elLane L X c w < L.threads ∧ cta L (elLane L X c w) = c ∧ warp L (elLane L X c w) = w := by
  by_cases hex : ∃ y j pc inst, y < L.threads ∧ cta L y = c ∧ warp L y = w ∧
      At X y j ⟨pc, .elect 4294967295 inst (lane L y)⟩
  · have hs : elLane L X c w = Classical.choose hex := by
      unfold elLane
      rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨-, -, -, hy, hc', hw', -⟩ := Classical.choose_spec hex
    rw [hs]
    exact ⟨hy, hc', hw'⟩
  · have he : elLane L X c w = c * L.block + 32 * w := by
      unfold elLane
      rw [dite_eq_right_of_eq_false (eq_false hex)]
    have hb := hp.block
    rw [he]
    have hlt : c * L.block + 32 * w < L.threads := by
      have := Nat.mul_le_mul_right L.block (Nat.succ_le_of_lt hc)
      simp only [Launch.threads]
      rw [Nat.succ_mul] at this
      omega
    refine ⟨hlt, ?_, ?_⟩ <;> simp only [cta, warp, hb] <;> omega

/-- **The elected lane of a warp is a maker**, or no lane of the warp has won an election, so
the warp's makers have produced nothing. -/
theorem elLane_maker (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
    {b : Mb} {c w : Nat} (he : b.elected = true) (hc : cta L (elLane L X c w) = c)
    (hw : warp L (elLane L X c w) = w) (hP : b.Producer L (elLane L X c w)) :
    b.Maker L X (elLane L X c w) ∨ ∀ y', y' < L.threads → cta L y' = cta L (elLane L X c w) →
      warp L y' = warp L (elLane L X c w) → b.Maker L X y' → b.produced L X y' = 0 := by
  by_cases hex : ∃ y j pc inst, y < L.threads ∧ cta L y = c ∧ warp L y = w ∧
      At X y j ⟨pc, .elect 4294967295 inst (lane L y)⟩
  · have hs : elLane L X c w = Classical.choose hex := by
      unfold elLane
      rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨j, pc, inst, -, -, -, hj⟩ := Classical.choose_spec hex
    rw [← hs] at hj
    exact .inl (maker_of_won hX he hP ⟨j, pc, inst, hj⟩)
  · refine .inr fun y' hy' hc' hw' _ => produced_zero ht hy' he ?_
    rintro ⟨j, pc, inst, h⟩
    exact hex ⟨y', j, pc, inst, hy', hc'.trans hc, hw'.trans hw, h⟩

/-! ## Who names an object -/

section
variable (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
include hX ht

/-- An elected producer of object `b` of CTA `c` is the election winner of its warp. -/
theorem elected_lane {g k : Nat} {e : Event} {b : Mb} {c : Nat} (hg : g < L.threads)
    (he : At X g k e) (hm : namedMbar e.kind = some (b.loc L c)) (hel : b.elected = true)
    (hnw : ∀ par ok acq sc, e.kind ≠ .wait (b.loc L c) par ok acq sc) :
    g = elLane L X c (warp L g) := by
  have hc := named_cta ht hg he hm
  subst hc
  obtain ⟨j, -, pc, inst, hj⟩ := ht.ring.elected hg he hm rfl hel hnw
  exact elLane_eq hX hg hj

end

/-! ## The thread facts the load rings use beyond `ThreadFacts`

Change requests CR-7.L1 to CR-7.L4 (`/tmp/tml_v5_iface_cr.md`). -/

/-- **The load rings' extra thread facts**: every
tensor copy moves 16384 bytes; every K/V arrive-on follows a copy of its lane made after the
lane's poll of the slot's empty object; and the lanes of a warp poll in step with the warp's
production (the lockstep of the warp's elections), at the end of the traces. -/
structure LoadExtra (L : Launch) (X : Execution) : Prop where
  tma_bytes : ∀ {g k e a} {sp : TensorCopy.Spec}, g < L.threads → At X g k e →
    e.kind = .tensorIssue a sp → TensorTransfer.bytes sp.descriptor = 16384
  kv_copy : ∀ {g k e} {j : Fin 3} {noinc : Bool}, g < L.threads → At X g k e →
    e.kind = .asyncArrive ((Mb.kvFull j).loc L (cta L g)) noinc →
    ∃ i < k, ∃ pc s, At X g i ⟨pc, .copy s⟩ ∧
      arriveOns L X g k (.kvFull j) < polls L X g i (.kvEmpty j)
  mma_q : ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h → IsMma L h →
    Iface.commits L X g (X.tr g).length (.qEmpty st) ≤ polls L X h (X.tr h).length (.qFull st)
  mma_kv : ∀ {g h} {j : Fin 3}, g < L.threads → h < L.threads → cta L g = cta L h → IsMma L h →
    Iface.commits L X g (X.tr g).length (.kvEmpty j) ≤ polls L X h (X.tr h).length (.kvFull j)
  ld_q : ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h →
    warp L h = 14 →
    arrs L X g (X.tr g).length (.qFull st) ≤ polls L X h (X.tr h).length (.qEmpty st)
  ld_bias : ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h →
    warp L h = 14 →
    arrs L X g (X.tr g).length (.biasFull st) ≤ polls L X h (X.tr h).length (.biasEmpty st)
  soft_bias : ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h →
    warp L g = warp L h → IsSoft L h →
    arrs L X g (X.tr g).length (.biasEmpty st) ≤ polls L X h (X.tr h).length (.biasFull st)

/-- The fields of `LoadExtra` are `ThreadFacts` fields (Iface batch 3). -/
theorem loadExtra (ht : ThreadFacts L X) : LoadExtra L X :=
  ⟨ht.ld.tma_bytes, ht.ld.kv_copy, ht.mma.lock_q, ht.mma.lock_kv, ht.ld.lock_q, ht.ld.lock_bias,
    ht.soft.lock_bias⟩

/-! ## The TMA full objects (`qFull`, `biasFull`) -/

/-- The shape of a TMA full object: warp 14's elected lane arrives expecting two copies of 16384
bytes, and copies. -/
structure TmaFam (b : Mb) : Prop where
  arr : ∀ L g, b.Arriver L g → warp L g = 14
  cop : ∀ L g, b.Copier L g → warp L g = 14
  ncom : ∀ L g, ¬ b.Committer L g
  non : ∀ L g, ¬ b.ArriverOn L g
  el : b.elected = true
  tx : b.txBytes = 2 * 16384
  cnt : b.count = 1
  cop_n : b.copiesPerArrive = 2
  arr' : ∀ L g, warp L g = 14 → b.Arriver L g
  off : b.pollOffset = 0

theorem tmaFam_q (st : Fin 2) : TmaFam (.qFull st) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, rfl, rfl, rfl,
    fun _ _ h => h, rfl⟩

theorem tmaFam_bias (st : Fin 2) : TmaFam (.biasFull st) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, rfl, rfl, rfl,
    fun _ _ h => h, rfl⟩

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (he : LoadExtra L X)
  (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)
include hp hX ht

omit hp hX in
theorem q_gate_pre {g : Nat} (hg : g < L.threads) (st : Fin 2) (n : Nat) :
    arrivals ((Mb.qFull st).loc L (cta L g)) ((X.tr g).take n) ≤
      okPolls ((Mb.qEmpty st).loc L (cta L g)) ((X.tr g).take n) :=
  countP_take_le_of_gate _ (fun _ _ hk hP => by
    obtain ⟨_, _, _, _, hk'⟩ := arrivesOn_kind hP
    simpa [arrs, polls, pre, arrivals, okPolls] using ht.ld.q_gate hg hk hk') n

omit hp hX in
theorem bias_gate_pre {g : Nat} (hg : g < L.threads) (st : Fin 2) (n : Nat) :
    arrivals ((Mb.biasFull st).loc L (cta L g)) ((X.tr g).take n) ≤
      okPolls ((Mb.biasEmpty st).loc L (cta L g)) ((X.tr g).take n) :=
  countP_take_le_of_gate _ (fun _ _ hk hP => by
    obtain ⟨_, _, _, _, hk'⟩ := arrivesOn_kind hP
    simpa [arrs, polls, pre, arrivals, okPolls] using ht.ld.bias_gate hg hk hk') n

omit hp hX in
theorem soft_gate_pre {g : Nat} (hg : g < L.threads) (st : Fin 2) (n : Nat) :
    arrivals ((Mb.biasEmpty st).loc L (cta L g)) ((X.tr g).take n) ≤
      okPolls ((Mb.biasFull st).loc L (cta L g)) ((X.tr g).take n) :=
  countP_take_le_of_gate _ (fun _ _ hk hP => by
    obtain ⟨_, _, _, _, hk'⟩ := arrivesOn_kind hP
    simpa [arrs, polls, pre, arrivals, okPolls] using (ht.soft.bias_gate hg hk hk').1) n

omit hp hX in
theorem kv_gate_pre {g : Nat} (hg : g < L.threads) (j : Fin 3) (n : Nat) :
    ((X.tr g).take n).countP (arriveOnTo ((Mb.kvFull j).loc L (cta L g))) ≤
      okPolls ((Mb.kvEmpty j).loc L (cta L g)) ((X.tr g).take n) :=
  countP_take_le_of_gate _ (fun _ _ hk hP => by
    simpa [arriveOns, polls, pre, okPolls] using ht.ld.kv_gate hg hk (arriveOnTo_kind hP)) n

omit hp hX in
theorem q_release_pre {g : Nat} (hg : g < L.threads) (st : Fin 2) (n : Nat) :
    ((X.tr g).take n).countP (commitsTo ((Mb.qEmpty st).loc L (cta L g))) ≤
      okPolls ((Mb.qFull st).loc L (cta L g)) ((X.tr g).take n) :=
  countP_take_le_of_gate _ (fun _ _ hk hP => by
    obtain ⟨sp, hk', hm⟩ := commitsTo_kind hP
    simpa [Iface.commits, polls, pre, okPolls] using ht.mma.q_release hg hk hk' hm) n

omit hp hX in
theorem kv_release_pre {g : Nat} (hg : g < L.threads) (j : Fin 3) (n : Nat) :
    ((X.tr g).take n).countP (commitsTo ((Mb.kvEmpty j).loc L (cta L g))) ≤
      okPolls ((Mb.kvFull j).loc L (cta L g)) ((X.tr g).take n) :=
  countP_take_le_of_gate _ (fun _ _ hk hP => by
    obtain ⟨sp, hk', hm⟩ := commitsTo_kind hP
    simpa [Iface.commits, polls, pre, okPolls] using ht.mma.kv_release hg hk hk' hm) n

omit hp in
/-- No record is a pending-count increment. -/
theorem no_increment (l : Loc) : ∀ r ∈ X.objects l, r.action ≠ .increment := by
  intro r hr ha
  cases AsyncCopy.record_source hX.tma.2.2.1 hr with
  | increment _ h _ => exact absurd (ht.ring.arriveOn (Frame.lt_of_get hX h) h rfl).1 (by simp)
  | init _ _ ha' | inval _ _ ha' | arrive _ _ ha' | wait _ _ ha' | tensor _ _ _ ha'
  | arriveOn _ _ _ _ ha' | bulk _ _ _ _ ha' | commit _ _ _ ha' | clc _ _ _ _ ha' =>
    rw [ha] at ha'; cases ha'

include he in
/-- **A TMA full object is one lane's `TmaUnits.Obj`.** -/
theorem tmaObj {b : Mb} (hb : TmaFam b) (c : Nat) :
    TmaUnits.Obj X (b.loc L c) (elLane L X c 14) 2 16384 where
  init := by have := initFirst hp hX ht b c; rwa [hb.cnt] at this
  noInval := noInval hX ht _
  incr := no_increment hX ht _
  arrive := by
    intro k c' tx r hr ha
    cases AsyncCopy.record_source hX.tma.2.2.1 (List.mem_of_getElem? hr) with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | tensor _ _ _ ha' | increment _ _ ha'
    | bulk _ _ _ _ ha' | clc _ _ _ _ ha' => rw [ha] at ha'; cases ha'
    | @arrive g j pc tx' cnt rel sc hid hget ha' =>
      rw [ha] at ha'
      simp only [MBarrier.Action.arrive.injEq] at ha'
      obtain ⟨rfl, rfl⟩ := ha'
      have hg := Frame.lt_of_get hX hget
      have hcg := named_cta ht hg hget rfl
      subst hcg
      obtain ⟨hA, htx, hc1, -⟩ := ht.ring.arrive hg hget rfl
      have hw := hb.arr L g hA
      have hy := elected_lane hX ht hg hget rfl hb.el nofun
      rw [hw] at hy
      rw [htx, hb.tx] at hget ⊢
      subst hc1
      rw [← hy]
      exact ⟨rfl, rfl, j, pc, rel, sc, hid, hget⟩
    | arriveOn _ hget hm _ _ =>
      subst hm
      obtain ⟨-, b', hb', hon⟩ := ht.ring.arriveOn (Frame.lt_of_get hX hget) hget rfl
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact (hb.non L _ hon).elim
    | commit _ hget htg _ =>
      obtain ⟨b', hb', hcm, htg'⟩ := ht.ring.commit (Frame.lt_of_get hX hget) hget rfl
      have := htg' _ _ htg
      rw [← this] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact (hb.ncom L _ hcm).elim
  copy := by
    intro k b' r hr ha
    cases AsyncCopy.record_source hX.tma.2.2.1 (List.mem_of_getElem? hr) with
    | init _ _ ha' | inval _ _ ha' | wait _ _ ha' | arrive _ _ ha' | increment _ _ ha'
    | arriveOn _ _ _ _ ha' | commit _ _ _ ha' => rw [ha] at ha'; cases ha'
    | bulk _ hget hc _ _ =>
      have := ht.ring.copy_group (Frame.lt_of_get hX hget) hget rfl
      rw [hc] at this
      cases this
    | clc _ hget _ _ _ => exact (ht.ring.no_clc (Frame.lt_of_get hX hget) hget rfl).elim
    | @tensor i pc a sp hid hget hm ha' =>
      obtain ⟨g, j⟩ := i
      rw [ha] at ha'
      simp only [MBarrier.Action.completeTx.injEq] at ha'
      have hg := Frame.lt_of_get hX hget
      rw [he.tma_bytes hg hget rfl] at ha'
      have hcg := named_cta ht hg hget (show namedMbar (Kind.tensorIssue a sp) = _ from
        congrArg some hm)
      obtain ⟨b'', hb'', hcp⟩ := ht.ring.issue hg hget rfl
      rw [hm, hcg] at hb''
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb''
      have hw := hb.cop L g hcp
      have hy := elected_lane hX ht hg hget (show namedMbar (Kind.tensorIssue a sp) = _ from
        congrArg some hm) hb.el nofun
      rw [hw] at hy
      rw [← hy]
      exact ⟨ha', j, pc, a, sp, hid, hget, hm⟩

omit hp in
/-- **A poll of object `b` has the parity of its thread's successful polls plus the offset.** -/
theorem wait_par {b : Mb} {c h k pc par : Nat} {ok acq : Bool} {sc : MbarScope}
    (hget : X.get (h, k) = some ⟨pc, .wait (b.loc L c) par ok acq sc⟩) :
    cta L h = c ∧ b.Poller L h ∧
      par % 2 = (okPolls (b.loc L c) ((X.tr h).take k) + b.pollOffset) % 2 := by
  have hg := Frame.lt_of_get hX hget
  have hcg := named_cta ht hg hget rfl
  subst hcg
  obtain ⟨hP, -, hpar⟩ := ht.ring.wait hg hget rfl
  exact ⟨rfl, hP, hpar⟩

omit hp in
/-- **A thread's successful polls of object `b` are at most its final phase plus the offset.** -/
theorem polls_le_phase' {b : Mb} {c g : Nat} {before : MBarrier.State}
    (hinit : PairTmaRing.InitFirst X (b.loc L c) b.count)
    (hst : MBarrier.stateBefore (X.objects (b.loc L c)) (X.objects (b.loc L c)).length =
      some before) : okPolls (b.loc L c) (X.tr g) ≤ before.phase + b.pollOffset :=
  okPolls_le_phase hX (pollOffset_le b) (PairTmaRing.poll_clean hX hinit (noInval hX ht _))
    (noInval hX ht _) (fun _ _ _ _ _ hw => (wait_par hX ht hw).2.2) hst

/-- **A thread's successful polls of object `b` are at most its final phase plus the offset.** -/
theorem polls_le_phase {b : Mb} {c g : Nat} {before : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (b.loc L c)) (X.objects (b.loc L c)).length =
      some before) : okPolls (b.loc L c) (X.tr g) ≤ before.phase + b.pollOffset :=
  polls_le_phase' hX ht (initFirst hp hX ht b c) hst

/-! ## The commit objects (`qEmpty`, `kvEmpty`) -/

/-- The shape of an empty object released by the MMA warp's elected lane. -/
structure CommitFam (b : Mb) : Prop where
  narr : ∀ L g, ¬ b.Arriver L g
  ncop : ∀ L g, ¬ b.Copier L g
  non : ∀ L g, ¬ b.ArriverOn L g
  com : ∀ L g, b.Committer L g → warp L g = 12
  com' : ∀ L g, warp L g = 12 → b.Committer L g
  el : b.elected = true
  cnt : b.count = 1
  off : b.pollOffset = 1
  cpa : b.copiesPerArrive = 0

omit hp hX ht in
theorem commitFam_q (st : Fin 2) : CommitFam (.qEmpty st) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, rfl, rfl,
    rfl⟩

omit hp hX ht in
theorem commitFam_kv (j : Fin 3) : CommitFam (.kvEmpty j) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, rfl, rfl, rfl,
    rfl⟩

/-- **An empty object is a commit object of the MMA warp's elected lane.** -/
theorem notifyObj {b : Mb} (hb : CommitFam b) (c : Nat) :
    Notify.Obj X (b.loc L c) (elLane L X c 12) (b.loc L c) 1 := by
  refine Notify.Obj.of_commits hX (by have := initFirst hp hX ht b c; rwa [hb.cnt] at this)
    (fun {h i pc tx cnt rel sc} hget => ?_) (fun {i pc a sp} hget hm => ?_)
    (fun {i pc s} hget hc => ?_) (fun {i pc m' noinc} hget hm => ?_)
    (fun {i pc sp tg} hget => ht.ring.no_clc (Frame.lt_of_get hX hget) hget rfl)
    (fun {i pc m'} hget => ht.ring.no_inval (Frame.lt_of_get hX hget) hget rfl)
    (fun {i pc sp r} hget htg => ?_) (fun {h k pc par acq sc} hget => ?_) le_rfl
  · have hg := Frame.lt_of_get hX hget
    have hcg := named_cta ht hg hget rfl
    subst hcg
    exact hb.narr L h (ht.ring.arrive hg hget rfl).1
  · obtain ⟨g, j⟩ := i
    have hg := Frame.lt_of_get hX hget
    obtain ⟨b', hb', hcp⟩ := ht.ring.issue hg hget rfl
    rw [hm] at hb'
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hb.ncop L g hcp
  · exact absurd (ht.ring.copy_group (Frame.lt_of_get hX hget) hget rfl ▸ hc) (by simp)
  · subst hm
    obtain ⟨g, j⟩ := i
    obtain ⟨-, b', hb', hon⟩ := ht.ring.arriveOn (Frame.lt_of_get hX hget) hget rfl
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hb.non L g hon
  · obtain ⟨g, j⟩ := i
    have hg := Frame.lt_of_get hX hget
    obtain ⟨b', hb', hcm, htg'⟩ := ht.ring.commit hg hget rfl
    have h1 := htg' _ _ htg
    rw [← h1] at hb'
    obtain ⟨rfl, hcg⟩ := Mb.loc_inj hb'
    have hy := elected_lane hX ht hg hget (show namedMbar (Kind.tc (.commit sp)) = _ from
      congrArg some h1.symm) hb.el nofun
    rw [hb.com L g hcm] at hy
    exact ⟨hy, h1.symm⟩
  · have := (wait_par hX ht hget).2.2
    rwa [hb.off] at this

/-! ## The Bias empty objects -/

/-- Lane 0 of softmax warp `4 st + a` of CTA `c`: the Bias-empty producers of stage `st`. -/
@[expose] def biasLane (L : Launch) (c st : Nat) (a : Fin 4) : Nat :=
  c * L.block + 128 * st + 32 * a.val

omit hp hX ht in
theorem biasLane_inj (c st : Nat) : Function.Injective (biasLane L c st) := by
  intro a a' h
  simp only [biasLane] at h
  exact Fin.ext (by omega)

omit hX ht in
theorem biasLane_facts {c : Nat} (hc : c < L.grid) (st : Fin 2) (a : Fin 4) :
    biasLane L c st.val a < L.threads ∧ cta L (biasLane L c st.val a) = c ∧
      warp L (biasLane L c st.val a) = 4 * st.val + a.val ∧
      lane L (biasLane L c st.val a) = 0 := by
  have hb := hp.block
  have := a.isLt
  have := st.isLt
  have hlt : biasLane L c st.val a < L.threads := by
    have := Nat.mul_le_mul_right L.block (Nat.succ_le_of_lt hc)
    simp only [Launch.threads, biasLane]
    rw [Nat.succ_mul] at this
    omega
  refine ⟨hlt, ?_, ?_, ?_⟩ <;> simp only [cta, warp, lane, biasLane, hb] <;> omega

omit hX ht in
/-- A Bias-empty arriver is one of the stage's producers. -/
theorem biasLane_of {g : Nat} {st : Fin 2}
    (hst : softStage L g = st.val) (hl : lane L g = 0) :
    ∃ a, g = biasLane L (cta L g) st.val a := by
  have hb := hp.block
  simp only [softStage, warp, lane, hb] at hst hl
  refine ⟨⟨g % 512 / 32 - 4 * st.val, by omega⟩, ?_⟩
  simp only [biasLane, cta, hb]
  have := Nat.div_add_mod g 512
  have := Nat.div_add_mod (g % 512) 32
  omega

/-- **A Bias-empty object is a unit object of the stage's four lane-0 softmax threads.** -/
theorem biasEmptyObj (st : Fin 2) (c : Nat) :
    Unit.Obj X ((Mb.biasEmpty st).loc L c) 4 (biasLane L c st.val) 1 where
  pos := by decide
  inj := biasLane_inj c st.val
  init := initFirst hp hX ht (.biasEmpty st) c
  noInval := noInval hX ht _
  δ_le := le_rfl
  parity := fun hget => (wait_par hX ht hget).2.2
  src := by
    intro r hr
    cases AsyncCopy.record_source hX.tma.2.2.1 hr with
    | init _ _ ha => exact .init ha
    | wait hid hget ha => exact .poll hid hget ha
    | inval _ hget _ => exact (ht.ring.no_inval (Frame.lt_of_get hX hget) hget rfl).elim
    | increment _ hget ha => exact (no_increment hX ht _ r hr ha).elim
    | bulk _ hget hc _ _ =>
      exact absurd (ht.ring.copy_group (Frame.lt_of_get hX hget) hget rfl ▸ hc) (by simp)
    | clc _ hget _ _ _ => exact (ht.ring.no_clc (Frame.lt_of_get hX hget) hget rfl).elim
    | @tensor i pc a sp hid hget hm ha =>
      obtain ⟨g, j⟩ := i
      obtain ⟨b', hb', hcp⟩ := ht.ring.issue (Frame.lt_of_get hX hget) hget rfl
      rw [hm] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact hcp.elim
    | arriveOn _ hget hm _ _ =>
      subst hm
      obtain ⟨-, b', hb', hon⟩ := ht.ring.arriveOn (Frame.lt_of_get hX hget) hget rfl
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact hon.elim
    | commit _ hget htg _ =>
      obtain ⟨b', hb', hcm, htg'⟩ := ht.ring.commit (Frame.lt_of_get hX hget) hget rfl
      rw [← htg' _ _ htg] at hb'
      obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
      exact hcm.elim
    | @arrive g j pc tx cnt rel sc hid hget ha =>
      have hg := Frame.lt_of_get hX hget
      have hcg := named_cta ht hg hget rfl
      subst hcg
      obtain ⟨⟨hs, hst⟩, htx, hc1, hrel⟩ := ht.ring.arrive hg hget rfl
      have hl := (ht.soft.bias_gate hg hget rfl).2
      obtain ⟨a, ha'⟩ := biasLane_of hp hst hl
      simp only [Mb.txBytes] at htx
      subst htx hc1 hrel
      exact .arrive hid ⟨a, ha'⟩ hget ha

/-! ## The K/V full objects -/

/-- **A K/V full object is an object of no-increment arrive-ons** with count 64. -/
theorem kvFullObj (j : Fin 3) (c : Nat) : NoIncObject X ((Mb.kvFull j).loc L c) 64 := by
  refine NoIncObject.of_issues hX (initFirst hp hX ht (.kvFull j) c)
    (fun ⟨g, k⟩ ⟨pc, hget⟩ => ht.ring.no_inval (Frame.lt_of_get hX hget) hget rfl)
    (fun ⟨g, k⟩ tx cn rel sc ⟨pc, hget⟩ => ?_)
    (fun ⟨g, k⟩ ⟨pc, hget⟩ => absurd (ht.ring.arriveOn (Frame.lt_of_get hX hget) hget rfl).1
      (by simp))
    (fun ⟨g, k⟩ a sp ⟨pc, hget⟩ hm => ?_)
    (fun ⟨g, k⟩ s ⟨pc, hget⟩ hc =>
      absurd (ht.ring.copy_group (Frame.lt_of_get hX hget) hget rfl ▸ hc)
      (by simp))
    (fun ⟨g, k⟩ sp rank ⟨pc, hget⟩ htg => ?_)
    (fun ⟨g, k⟩ sp tg c' ⟨pc, hget⟩ _ => (ht.ring.no_clc (Frame.lt_of_get hX hget) hget rfl).elim)
  · have hg := Frame.lt_of_get hX hget
    have hcg := named_cta ht hg hget rfl
    subst hcg
    exact (ht.ring.arrive hg hget rfl).1
  · obtain ⟨b', hb', hcp⟩ := ht.ring.issue (Frame.lt_of_get hX hget) hget rfl
    rw [hm] at hb'
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hcp
  · obtain ⟨b', hb', hcm, htg'⟩ := ht.ring.commit (Frame.lt_of_get hX hget) hget rfl
    rw [← htg' _ _ htg] at hb'
    obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
    exact hcm

/-! ## The rings -/

include he in
/-- **An item of a TMA full object follows its use's poll of the empty object.** -/
theorem tmaPol {bF bE : Mb} (hb : TmaFam bF)
    (hgate : ∀ {g k e tx c rel sc}, g < L.threads → At X g k e →
      e.kind = .arrive (bF.loc L (cta L g)) tx c rel sc →
      arrs L X g k bF < polls L X g k bE)
    (hpre : ∀ {g}, g < L.threads → ∀ n, arrivals (bF.loc L (cta L g)) ((X.tr g).take n) ≤
      okPolls (bE.loc L (cta L g)) ((X.tr g).take n))
    (c : Nat) {x : Fin 3 × Nat}
    (hxs : x ∈ TmaUnits.S X (bF.loc L c) (elLane L X c 14) 2 16384) :
    ∃ i, TmaUnits.op X (bF.loc L c) (elLane L X c 14) 2 x.1 x.2 = (elLane L X c 14, i) ∧
      i < (X.tr (elLane L X c 14)).length ∧
      x.2 + 1 ≤ okPolls (bE.loc L c) ((X.tr (elLane L X c 14)).take i) := by
  obtain ⟨-, h0, h1⟩ := (tmaObj hp hX ht he hb c).source hxs
  set i := (TmaUnits.op X (bF.loc L c) (elLane L X c 14) 2 x.1 x.2).2 with hi
  refine ⟨i, rfl, ?_⟩
  have hop : TmaUnits.op X (bF.loc L c) (elLane L X c 14) 2 x.1 x.2 = (elLane L X c 14, i) := rfl
  rw [hop] at h0 h1
  clear_value i
  generalize elLane L X c 14 = y at h0 h1 ⊢
  by_cases hk : x.1.val = 0
  · obtain ⟨⟨pc, rel, sc, hget⟩, hcnt⟩ := h0 hk
    have hg := Frame.lt_of_get hX hget
    have hcg := named_cta ht hg hget rfl
    refine ⟨lt_len_of_at hget, ?_⟩
    have := hgate hg hget (by rw [hcg])
    unfold arrs polls pre at this
    rw [hcg, hcnt] at this
    exact this
  · obtain ⟨⟨pc, al, sp, hget, hm⟩, hcnt⟩ := h1 hk
    have hg := Frame.lt_of_get hX hget
    have hcg := named_cta ht hg hget (show namedMbar (Kind.tensorIssue al sp) = _ from
      congrArg some hm)
    refine ⟨lt_len_of_at hget, ?_⟩
    have h2 := ht.ld.copy_after hg hget rfl (by rw [hm, hcg])
    have h3 := hpre hg i
    unfold issues arrs pre at h2
    rw [hcg] at h2 h3
    rw [hcnt, hb.cop_n] at h2
    unfold arrivals at h2 h3
    omega

omit hp ht in
/-- A notification on a commit object follows its commit's issue. -/
theorem notify_issue {l l0 : Loc} {cc δ : Nat} (N : Notify.Obj X l cc l0 δ) {y : Fin 1 × Nat}
    (hy : y ∈ Notify.S X l cc l0) :
    Relation.ReflTransGen (DepStep L kernel X) (.thread (cc, Notify.cm X cc l0 y.2), false)
      (Notify.it X l cc l0 y.2, false) := by
  obtain ⟨⟨k, r, hk, hid, -, -⟩, pc, sp, hget, -⟩ := N.S_rec hy
  obtain ⟨-, -, -, -, hr⟩ := Reach.notify_rec hX (List.mem_of_getElem? hk) hid
  exact .single (Reach.commit_notify hget hr)

omit hp hX ht in
/-- The commit object's counted units. -/
theorem notify_counted {l l0 : Loc} {cc δ : Nat} (N : Notify.Obj X l cc l0 δ) :
    Counted X l (Notify.S X l cc l0) (fun _ t => Notify.it X l cc l0 t) where
  record := fun x hx => by
    obtain ⟨⟨k, r, hk, hid, hf, ha⟩, -⟩ := N.S_rec hx
    exact ⟨k, r, hk, hid, hf, by rw [ha]; trivial⟩
  init := ⟨1, N.init⟩
  noInval := N.noInval

include he hspin in
/-- **Q stage `st` of CTA `c` as a ring of kinds**: warp 14's elected lane produces (an arrival
and two copies per use), the MMA warp's elected lane consumes and releases by its commits. -/
@[expose] def qRing (st : Fin 2) (c : Nat) : KRing L kernel X 1 1 3 :=
  have o := tmaObj hp hX ht he (tmaFam_q st) c
  have N := notifyObj hp hX ht (commitFam_q st) c
  have hparF : ∀ {h k pc par : Nat} {acq : Bool} {sc : MbarScope},
      X.get (h, k) = some ⟨pc, .wait ((Mb.qFull st).loc L c) par true acq sc⟩ →
      par % 2 = (okPolls ((Mb.qFull st).loc L c) ((X.tr h).take k) + 0) % 2 :=
    fun hget => (wait_par hX ht hget).2.2
  { F := (Mb.qFull st).loc L c
    E := (Mb.qEmpty st).loc L c
    prod := fun _ => elLane L X c 14
    cons := fun _ => elLane L X c 12
    ownF := fun _ => 0
    opF := TmaUnits.op X ((Mb.qFull st).loc L c) (elLane L X c 14) 2
    itF := TmaUnits.it X ((Mb.qFull st).loc L c) (elLane L X c 14) 2
    cm := fun _ t => (elLane L X c 12, Notify.cm X (elLane L X c 12) ((Mb.qEmpty st).loc L c) t)
    note := fun _ t => Notify.it X ((Mb.qEmpty st).loc L c) (elLane L X c 12)
      ((Mb.qEmpty st).loc L c) t
    SF := TmaUnits.S X ((Mb.qFull st).loc L c) (elLane L X c 14) 2 16384
    SE := Notify.S X ((Mb.qEmpty st).loc L c) (elLane L X c 12) ((Mb.qEmpty st).loc L c)
    cover := fun _ => ⟨0, Subsingleton.elim _ _⟩
    cF := o.counted
    cE := notify_counted N
    spins := fun w pc l q acq sc h => hspin w pc l q true acq sc h
    parF := fun _ _ _ _ _ _ hget => hparF hget
    parE := fun _ _ _ _ _ _ hget => N.parity hget
    fullF := fun _ j hj => o.card_phase hX (by decide) (by decide) (δ := 0) (Nat.zero_le _)
      (Poll.alternates hX (o.counted.pclean hX) fun _ _ _ _ _ hget => hparF hget)
      (Nat.zero_le _) hj
    fullE := fun _ n hn hj => N.card_phase hX hn hj
    polF := fun _ hx' => tmaPol hp hX ht he (tmaFam_q st)
      (fun hg hget hk => ht.ld.q_gate hg hget hk) (fun hg n => q_gate_pre ht hg st n) c hx'
    polE := fun y hy => by
      obtain ⟨-, pc, sp, hget, hb, -, hcnt⟩ := N.S_rec hy
      refine ⟨_, rfl, lt_len_of_at hget, ?_⟩
      have hg := Frame.lt_of_get hX hget
      have hcg := named_cta ht hg hget (show namedMbar (Kind.tc (.commit sp)) = _ from
        congrArg some hb)
      have := ht.mma.q_release hg hget rfl (by rw [hb, hcg])
      unfold Iface.commits polls pre at this
      rw [hcg, hcnt] at this
      exact this
    issueF := fun _ hx' => o.issue hX hx'
    issueE := fun _ hy => notify_issue hX N hy }

omit hp hX ht in
/-- A unit object's counted units. -/
theorem unit_counted {l : Loc} {N δ : Nat} {pr : Fin N → Nat} (U : Unit.Obj X l N pr δ) :
    Counted X l (Unit.S X l pr) (fun a t => .thread (Unit.it X l pr a t)) where
  record := fun x hx => by
    obtain ⟨⟨k, r, hk, hid, hf, ha⟩, -⟩ := U.S_rec hx
    exact ⟨k, r, hk, hid, hf, by rw [ha]; trivial⟩
  init := ⟨N, U.init⟩
  noInval := U.noInval

include he hspin in
/-- **Bias stage `st` of CTA `c` as a ring of kinds**: warp 14's elected lane produces (an
arrival and two copies per use), lane 0 of each of the stage's softmax warps consumes and
releases by its arrival. -/
@[expose] def biasRing (st : Fin 2) (c : Nat) : KRing L kernel X 1 4 3 :=
  have o := tmaObj hp hX ht he (tmaFam_bias st) c
  have N := biasEmptyObj hp hX ht st c
  have hparF : ∀ {h k pc par : Nat} {acq : Bool} {sc : MbarScope},
      X.get (h, k) = some ⟨pc, .wait ((Mb.biasFull st).loc L c) par true acq sc⟩ →
      par % 2 = (okPolls ((Mb.biasFull st).loc L c) ((X.tr h).take k) + 0) % 2 :=
    fun hget => (wait_par hX ht hget).2.2
  { F := (Mb.biasFull st).loc L c
    E := (Mb.biasEmpty st).loc L c
    prod := fun _ => elLane L X c 14
    cons := biasLane L c st.val
    ownF := fun _ => 0
    opF := TmaUnits.op X ((Mb.biasFull st).loc L c) (elLane L X c 14) 2
    itF := TmaUnits.it X ((Mb.biasFull st).loc L c) (elLane L X c 14) 2
    cm := Unit.it X ((Mb.biasEmpty st).loc L c) (biasLane L c st.val)
    note := fun a t => .thread (Unit.it X ((Mb.biasEmpty st).loc L c) (biasLane L c st.val) a t)
    SF := TmaUnits.S X ((Mb.biasFull st).loc L c) (elLane L X c 14) 2 16384
    SE := Unit.S X ((Mb.biasEmpty st).loc L c) (biasLane L c st.val)
    cover := fun _ => ⟨0, Subsingleton.elim _ _⟩
    cF := o.counted
    cE := unit_counted N
    spins := fun w pc l q acq sc h => hspin w pc l q true acq sc h
    parF := fun _ _ _ _ _ _ hget => hparF hget
    parE := fun _ _ _ _ _ _ hget => (wait_par hX ht hget).2.2
    fullF := fun _ j hj => o.card_phase hX (by decide) (by decide) (δ := 0) (Nat.zero_le _)
      (Poll.alternates hX (o.counted.pclean hX) fun _ _ _ _ _ hget => hparF hget)
      (Nat.zero_le _) hj
    fullE := fun _ n hn hj => N.card_phase hX hn hj
    polF := fun _ hx' => tmaPol hp hX ht he (tmaFam_bias st)
      (fun hg hget hk => ht.ld.bias_gate hg hget hk) (fun hg n => bias_gate_pre ht hg st n) c hx'
    polE := fun y hy => by
      obtain ⟨-, ⟨pc, sc, hget⟩, hcnt⟩ := N.S_rec hy
      refine ⟨_, rfl, lt_len_of_at hget, ?_⟩
      have hg := Frame.lt_of_get hX hget
      have hcg := named_cta ht hg hget rfl
      have := (ht.soft.bias_gate hg hget (by rw [hcg])).1
      unfold arrs polls pre at this
      rw [hcg] at this
      unfold arrivals at hcnt
      unfold arrivals at this
      simp only [Unit.it] at hcnt this ⊢
      omega
    issueF := fun _ hx' => o.issue hX hx'
    issueE := fun _ _ => .refl }

/-! ### The K/V ring -/

/-- Loader lane `a` of CTA `c` (warps 14 and 15). -/
@[expose] def kvProd (L : Launch) (c : Nat) (a : Fin 64) : Nat := c * L.block + 448 + a.val

omit hp hX ht in
theorem kvProd_inj (c : Nat) : Function.Injective (kvProd L c) := by
  intro a a' h
  simp only [kvProd] at h
  exact Fin.ext (by omega)

omit hX ht in
theorem kvProd_facts {c : Nat} (hc : c < L.grid) (a : Fin 64) :
    kvProd L c a < L.threads ∧ cta L (kvProd L c a) = c ∧ IsLd L (kvProd L c a) := by
  have hb := hp.block
  have := a.isLt
  have hlt : kvProd L c a < L.threads := by
    have := Nat.mul_le_mul_right L.block (Nat.succ_le_of_lt hc)
    simp only [Launch.threads, kvProd]
    rw [Nat.succ_mul] at this
    omega
  refine ⟨hlt, ?_, ?_⟩ <;> simp only [cta, IsLd, warp, kvProd, hb] <;> omega

omit hX ht in
theorem kvProd_of {g : Nat} (hl : IsLd L g) : ∃ a, g = kvProd L (cta L g) a := by
  have hb := hp.block
  simp only [IsLd, warp, hb] at hl
  refine ⟨⟨g % 512 - 448, by omega⟩, ?_⟩
  simp only [kvProd, cta, hb]
  have := Nat.div_add_mod g 512
  omega

/-- Every no-increment arrive-on on a K/V full object is a loader lane's. -/
theorem kv_src {j : Fin 3} {c : Nat} {i : EvId}
    (hi : X.AsyncArrive i ((Mb.kvFull j).loc L c) true) : ∃ a, i.1 = kvProd L c a := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, hget⟩ := hi
  obtain ⟨-, b', hb', hon⟩ := ht.ring.arriveOn (Frame.lt_of_get hX hget) hget rfl
  obtain ⟨rfl, hcg⟩ := Mb.loc_inj hb'
  rw [hcg]
  exact kvProd_of hp hon

/-- The copy a K/V arrive-on tracks, made after the lane's poll for the use. -/
@[expose] def KvCopy (L : Launch) (X : Execution) (j : Fin 3) (c : Nat) (a : Fin 64) (t i : Nat) :
    Prop :=
  i < (NoInc.op X ((Mb.kvFull j).loc L c) (kvProd L c) a t).2 ∧
    (∃ pc s, At X (kvProd L c a) i ⟨pc, .copy s⟩ ∧ s.completion = .asyncGroup) ∧
    t + 1 ≤ okPolls ((Mb.kvEmpty j).loc L c) ((X.tr (kvProd L c a)).take i)

open Classical in
/-- That copy. -/
@[expose] def kvOp (L : Launch) (X : Execution) (j : Fin 3) (c : Nat) (a : Fin 64) (t : Nat) :
    EvId :=
  (kvProd L c a, if h : ∃ i, KvCopy L X j c a t i then Classical.choose h else 0)

omit hp in
include he in
theorem kvOp_spec {j : Fin 3} {c : Nat} {a : Fin 64} {t pc : Nat}
    (hget : X.get (NoInc.op X ((Mb.kvFull j).loc L c) (kvProd L c) a t) =
      some ⟨pc, .asyncArrive ((Mb.kvFull j).loc L c) true⟩)
    (hcnt : ((X.tr (kvProd L c a)).take
      (NoInc.op X ((Mb.kvFull j).loc L c) (kvProd L c) a t).2).countP
      (arriveOnTo ((Mb.kvFull j).loc L c)) = t) :
    ∃ i, kvOp L X j c a t = (kvProd L c a, i) ∧ KvCopy L X j c a t i := by
  have hop : NoInc.op X ((Mb.kvFull j).loc L c) (kvProd L c) a t =
      (kvProd L c a, (NoInc.op X ((Mb.kvFull j).loc L c) (kvProd L c) a t).2) := rfl
  rw [hop] at hget
  have hg := Frame.lt_of_get hX hget
  have hcg := named_cta ht hg hget rfl
  obtain ⟨i, hi, pci, s, hs, hpoll⟩ := he.kv_copy hg hget (by rw [hcg])
  unfold arriveOns polls pre at hpoll
  rw [hcg, hcnt] at hpoll
  have hex : ∃ i, KvCopy L X j c a t i :=
    ⟨i, hi, ⟨pci, s, hs, ht.ring.copy_group hg hs rfl⟩, hpoll⟩
  refine ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩
  simp only [kvOp]
  rw [dite_eq_left_of_eq_true (eq_true hex)]

set_option maxRecDepth 4000 in
include he in
theorem kv_polF (j : Fin 3) (c : Nat) {x : Fin 64 × Nat}
    (hx' : x ∈ NoInc.S X ((Mb.kvFull j).loc L c) (kvProd L c)) :
    ∃ i, kvOp L X j c x.1 x.2 = (kvProd L c x.1, i) ∧ i < (X.tr (kvProd L c x.1)).length ∧
      x.2 + 1 ≤ okPolls ((Mb.kvEmpty j).loc L c) ((X.tr (kvProd L c x.1)).take i) := by
  obtain ⟨-, ⟨pc, hget⟩, hcnt, -⟩ := NoInc.S_rec (kvFullObj hp hX ht j c) hx'
  obtain ⟨i, hi, -, ⟨pci, s, hs, -⟩, hpoll⟩ := kvOp_spec hX ht he hget hcnt
  exact ⟨i, hi, lt_len_of_at hs, hpoll⟩

set_option maxRecDepth 4000 in
include he in
theorem kv_issueF (j : Fin 3) (c : Nat) {x : Fin 64 × Nat}
    (hx' : x ∈ NoInc.S X ((Mb.kvFull j).loc L c) (kvProd L c)) :
    Relation.ReflTransGen (DepStep L kernel X) (.thread (kvOp L X j c x.1 x.2), false)
      (NoInc.it X ((Mb.kvFull j).loc L c) (kvProd L c) x.1 x.2, false) := by
  obtain ⟨-, ⟨pc, hget⟩, hcnt, harr⟩ := NoInc.S_rec (kvFullObj hp hX ht j c) hx'
  obtain ⟨i, hi, hlt, ⟨pci, s, hs, hgrp⟩, -⟩ := kvOp_spec hX ht he hget hcnt
  have htr : AsyncCopy.TracksCpAsync X (kvProd L c x.1, i)
      (NoInc.op X ((Mb.kvFull j).loc L c) (kvProd L c) x.1 x.2) :=
    ⟨rfl, hlt, ⟨s, ⟨_, hs⟩, hgrp⟩, _, true, ⟨_, hget⟩⟩
  have hw : X.AsyncPresent (kvProd L c x.1, i) (.write .copy) :=
    (hX.tma.2.2.2 _ harr).2 _ htr
  rw [hi]
  exact (((Relation.TransGen.single (DepStep.issue (L := L) (K := kernel)
    (p := .write .copy) ⟨_, hs⟩ hw (fun _ h => by cases h) (by intro h; cases h)
    (by intro h; cases h) (by intro h; cases h))).tail (DepStep.node hw)).tail
    (DepStep.stage (c := (NoInc.it X ((Mb.kvFull j).loc L c) (kvProd L c) x.1 x.2, false))
      (.inr ⟨rfl, rfl, htr, hw, harr⟩))).to_reflTransGen

set_option maxRecDepth 4000 in
include he hspin in
/-- **K/V slot `j` of CTA `c` as a ring of kinds**: the 64 loader lanes produce (a no-increment
arrive-on each per use), the MMA warp's elected lane consumes and releases by its commits. -/
@[expose] def kvRing (j : Fin 3) (c : Nat) : KRing L kernel X 64 1 64 :=
  have o := kvFullObj hp hX ht j c
  have hsrc : ∀ i, X.AsyncArrive i ((Mb.kvFull j).loc L c) true → ∃ a, i.1 = kvProd L c a :=
    fun _ hi => kv_src hp hX ht hi
  have N := notifyObj hp hX ht (commitFam_kv j) c
  have hparF : ∀ {h k pc par : Nat} {acq : Bool} {sc : MbarScope},
      X.get (h, k) = some ⟨pc, .wait ((Mb.kvFull j).loc L c) par true acq sc⟩ →
      par % 2 = (okPolls ((Mb.kvFull j).loc L c) ((X.tr h).take k) + 0) % 2 :=
    fun hget => (wait_par hX ht hget).2.2
  { F := (Mb.kvFull j).loc L c
    E := (Mb.kvEmpty j).loc L c
    prod := kvProd L c
    cons := fun _ => elLane L X c 12
    ownF := id
    opF := kvOp L X j c
    itF := NoInc.it X ((Mb.kvFull j).loc L c) (kvProd L c)
    cm := fun _ t => (elLane L X c 12, Notify.cm X (elLane L X c 12) ((Mb.kvEmpty j).loc L c) t)
    note := fun _ t => Notify.it X ((Mb.kvEmpty j).loc L c) (elLane L X c 12)
      ((Mb.kvEmpty j).loc L c) t
    SF := NoInc.S X ((Mb.kvFull j).loc L c) (kvProd L c)
    SE := Notify.S X ((Mb.kvEmpty j).loc L c) (elLane L X c 12) ((Mb.kvEmpty j).loc L c)
    cover := fun a => ⟨a, rfl⟩
    cF := NoInc.counted o
    cE := notify_counted N
    spins := fun w pc l q acq sc h => hspin w pc l q true acq sc h
    parF := fun _ _ _ _ _ _ hget => hparF hget
    parE := fun _ _ _ _ _ _ hget => N.parity hget
    fullF := fun _ i hi => NoInc.card_phase hX o hsrc (δ := 0) (Nat.zero_le _)
      (Poll.alternates hX ((NoInc.counted (prod := kvProd L c) o).pclean hX)
        fun _ _ _ _ _ hget => hparF hget) (Nat.zero_le _) hi
    fullE := fun a n hn hj => N.card_phase hX (h := kvProd L c a) hn hj
    polF := fun _ hx' => kv_polF hp hX ht he j c hx'
    polE := fun y hy => by
      obtain ⟨-, pc, sp, hget, hb, -, hcnt⟩ := N.S_rec hy
      refine ⟨_, rfl, lt_len_of_at hget, ?_⟩
      have hg := Frame.lt_of_get hX hget
      have hcg := named_cta ht hg hget (show namedMbar (Kind.tc (.commit sp)) = _ from
        congrArg some hb)
      have := ht.mma.kv_release hg hget rfl (by rw [hb, hcg])
      unfold Iface.commits polls pre at this
      rw [hcg, hcnt] at this
      exact this
    issueF := fun _ hx' => kv_issueF hp hX ht he j c hx'
    issueE := fun _ hy => notify_issue hX N hy }

/-! ## Fault freedom -/

include he in
/-- **A TMA full object in its ring of kinds is fault-free.** -/
theorem tmaFault {bF bE : Mb} (hb : TmaFam bF)
    (hgate : ∀ {g k e tx c rel sc}, g < L.threads → At X g k e →
      e.kind = .arrive (bF.loc L (cta L g)) tx c rel sc →
      arrs L X g k bF < polls L X g k bE)
    (hpre : ∀ {g}, g < L.threads → ∀ n, arrivals (bF.loc L (cta L g)) ((X.tr g).take n) ≤
      okPolls (bE.loc L (cta L g)) ((X.tr g).take n))
    {c nc : Nat} (R : KRing L kernel X 1 (nc + 1) 3) (hF : R.F = bF.loc L c)
    (hE : R.E = bE.loc L c) (hP : R.prod 0 = elLane L X c 14)
    (hS : R.SF = TmaUnits.S X (bF.loc L c) (elLane L X c 14) 2 16384) :
    ∀ r ∈ X.objects (bF.loc L c), r.fault = none := by
  have O := tmaObj hp hX ht he hb c
  set y := elLane L X c 14 with hy
  set F := bF.loc L c with hFd
  -- an event after `t + 1` polls of the empty object, `1 ≤ t`, whose path reaches the record
  have key : ∀ {k i t : Nat} {r : MBarrier.Record AsyncCopy.Ref}, (X.objects F)[k]? = some r →
      ((∃ c tx, r.action = .arrive c tx) ∨ ∃ b, r.action = .completeTx b) →
      i < (X.tr y).length → 1 ≤ t →
      t + 1 ≤ okPolls (bE.loc L c) ((X.tr y).take i) →
      Relation.ReflTransGen (DepStep L kernel X) (.thread (y, i), false) (r.id, false) →
      ∃ kw w sw, kw < k ∧ (X.objects F)[kw]? = some w ∧ w.reply.waited = some true ∧
        MBarrier.stateBefore (X.objects F) kw = some sw ∧ t ≤ sw.phase := by
    intro k i t r hk hact hi ht1 hpoll hpath
    have hg' := R.gateF hX (a := 0) (i := i) (u := t - 1) (by rw [hP]; exact hi)
      (by rw [hE, hP, Nat.sub_add_cancel ht1]; exact hpoll) 0
    rw [hP, hF] at hg'
    obtain ⟨pc, par, acq, sc, hw, hcnt⟩ := poll_of_path hg'
    obtain ⟨kw, w, sw, hkw, hwid, ⟨p', hwa⟩, hww, hsw, hge⟩ := poll_phase_ge_for_thread hX
      (Nat.zero_le 1) O.noInval (PairTmaRing.poll_clean hX O.init O.noInval)
      (fun hget => by have := R.parF 0 (hF ▸ hget); rw [hF] at this; exact this) hw
    refine ⟨kw, w, sw, ?_, hkw, hww, hsw, by omega⟩
    exact Unit.Gate.poll_before hX (hg'.trans_left hpath) hk rfl hkw hwid (by
      rcases hact with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h, hwa] <;> simp)
  refine O.fault_free hX (by decide) (by decide) ?_ ?_
  · intro k r x hk hid hact hpos
    rcases id hact with ⟨c', tx, ha⟩ | ⟨b, ha⟩
    · obtain ⟨-, rfl, j, pc, rel, sc, hj, hget⟩ := O.arrive hk ha
      have hx0 : x.1.val = 0 := by
        by_contra hne
        rw [hj] at hid
        simp [TmaUnits.it, hne] at hid
      have hj2 : j = nthEv X (arrivesOn F) y x.2 := by
        rw [hj] at hid
        simp only [TmaUnits.it, hx0, ↓reduceIte, AsyncCopy.Ref.thread.injEq, TmaUnits.op,
          Prod.mk.injEq, true_and] at hid
        exact hid
      have hc : arrivals F ((X.tr y).take j) = x.2 := by
        unfold arrivals
        rw [hj2]
        exact (nthEv_spec_of_get (hj2 ▸ hget)).2
      have hg := Frame.lt_of_get hX hget
      have hcg := named_cta ht hg hget rfl
      have hb' := hgate hg hget (by rw [hcg])
      unfold arrs polls pre at hb'
      rw [hcg, hc] at hb'
      exact key hk hact (lt_len_of_at hget) hpos hb' (by rw [hj])
    · obtain ⟨-, j, pc, al, sp, hj, hget, hm⟩ := O.copy hk ha
      have hx0 : x.1.val ≠ 0 := by
        intro h0
        rw [hj] at hid
        simp [TmaUnits.it, h0] at hid
      have hj2 : j = nthEv X (issuesTo F) y (2 * x.2 + (x.1.val - 1)) := by
        rw [hj] at hid
        simp only [TmaUnits.it, hx0, ↓reduceIte, AsyncCopy.Ref.async.injEq, and_true,
          TmaUnits.op, Prod.mk.injEq, true_and] at hid
        exact hid
      have hc : ((X.tr y).take j).countP (issuesTo F) = 2 * x.2 + (x.1.val - 1) := by
        rw [hj2]
        exact (nthEv_spec_of_get (hj2 ▸ hget)).2
      have hg := Frame.lt_of_get hX hget
      have hcg := named_cta ht hg hget (show namedMbar (Kind.tensorIssue al sp) = _ from
        congrArg some hm)
      have h2 := ht.ld.copy_after hg hget rfl (by rw [hm, hcg])
      have h3 := hpre hg j
      unfold issues arrs pre at h2
      rw [hcg] at h2 h3
      rw [hc, hb.cop_n] at h2
      unfold arrivals at h2 h3
      have hb' : x.2 + 1 ≤ okPolls (bE.loc L c) ((X.tr y).take j) := by omega
      refine key hk hact (lt_len_of_at hget) hpos hb' ?_
      have hpr := object_record_present hX.tma (List.mem_of_getElem? hk)
      rw [hj] at hpr ⊢
      obtain ⟨ob, hob, hn⟩ := id hpr
      obtain ⟨x', y', k', hwp⟩ := tensor_write_present hX.effectValidity hob hn
      exact (((Relation.TransGen.single (DepStep.issue (L := L) (K := kernel)
        (p := .write (.load x' y' k')) ⟨_, hget⟩ hwp (fun _ h => by cases h)
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h))).tail
        (DepStep.node hwp)).tail (DepStep.stage
          (c := (.async (y, j) (.notify .load), false))
          (.inr ⟨rfl, rfl, rfl, rfl, hwp, hpr⟩))).to_reflTransGen
  · intro t hnot x hx'
    by_contra hlt
    have hr := R.reachF hX (x := x) (by rw [hS]; exact hx') 0 (j := t) (by omega)
    have hu : t < okPolls R.F (X.tr (R.cons 0)) := Poll.nth_present.mp (present_of_path hr)
    have := (R.full_observes hX hu 0).1
    rw [hS] at this
    exact hnot this

include he hspin in
theorem faultFree_qFull (st : Fin 2) : FaultFreeOf L X (.qFull st) := fun c =>
  tmaFault hp hX ht he (tmaFam_q st) (fun hg hget hk => ht.ld.q_gate hg hget hk)
    (fun hg n => q_gate_pre ht hg st n) (qRing hp hX ht he hspin st c) rfl rfl rfl rfl

include he hspin in
theorem faultFree_biasFull (st : Fin 2) : FaultFreeOf L X (.biasFull st) := fun c =>
  tmaFault hp hX ht he (tmaFam_bias st) (fun hg hget hk => ht.ld.bias_gate hg hget hk)
    (fun hg n => bias_gate_pre ht hg st n) (biasRing hp hX ht he hspin st c) rfl rfl rfl rfl

include he hspin in
theorem faultFree_qEmpty (st : Fin 2) : FaultFreeOf L X (.qEmpty st) := by
  intro c
  have O := notifyObj hp hX ht (commitFam_q st) c
  refine O.fault_free hX (Notify.gated_of_paths (A := Assumptions.all)
    fun {i pc sp rank} hget hb htg hrec hpos => ?_)
  obtain ⟨r, hr, hid⟩ := hrec
  obtain ⟨-, -, -, -, hn⟩ := Reach.notify_rec hX hr hid
  have hg := Frame.lt_of_get hX hget
  have hcg := named_cta ht hg hget (show namedMbar (Kind.tc (.commit sp)) = _ from
    congrArg some hb)
  have hq := ht.mma.q_release hg hget rfl (by rw [hb, hcg])
  unfold Iface.commits polls pre at hq
  rw [hcg] at hq
  exact ⟨_, ((qRing hp hX ht he hspin st c).gateE hX (b := 0) (lt_len_of_at hget)
    (t := ((X.tr (elLane L X c 12)).take i).countP (commitsTo ((Mb.qEmpty st).loc L c)) - 1 + 1)
    (by rw [Nat.sub_add_cancel hpos]; exact hq) (by omega) 0).tail
    (Reach.commit_notify hget hn)⟩

set_option maxRecDepth 4000 in
include he hspin in
theorem faultFree_kvEmpty (j : Fin 3) : FaultFreeOf L X (.kvEmpty j) := by
  intro c
  have O := notifyObj hp hX ht (commitFam_kv j) c
  refine O.fault_free hX (Notify.gated_of_paths (A := Assumptions.all)
    fun {i pc sp rank} hget hb htg hrec hpos => ?_)
  obtain ⟨r, hr, hid⟩ := hrec
  obtain ⟨-, -, -, -, hn⟩ := Reach.notify_rec hX hr hid
  have hg := Frame.lt_of_get hX hget
  have hcg := named_cta ht hg hget (show namedMbar (Kind.tc (.commit sp)) = _ from
    congrArg some hb)
  have hq := ht.mma.kv_release hg hget rfl (by rw [hb, hcg])
  unfold Iface.commits polls pre at hq
  rw [hcg] at hq
  exact ⟨_, ((kvRing hp hX ht he hspin j c).gateE hX (b := 0) (lt_len_of_at hget)
    (t := ((X.tr (elLane L X c 12)).take i).countP (commitsTo ((Mb.kvEmpty j).loc L c)) - 1 + 1)
    (by rw [Nat.sub_add_cancel hpos]; exact hq) (by omega) 0).tail
    (Reach.commit_notify hget hn)⟩

include he hspin in
theorem faultFree_biasEmpty (st : Fin 2) : FaultFreeOf L X (.biasEmpty st) := by
  intro c
  have O := biasEmptyObj hp hX ht st c
  refine O.fault_free hX (Unit.gated_of_paths (A := Assumptions.all)
    fun {a i pc sc} hget hpos => ?_)
  have hg := Frame.lt_of_get hX hget
  have hcg := named_cta ht hg hget rfl
  have hq := (ht.soft.bias_gate hg hget (by rw [hcg])).1
  unfold arrs polls pre at hq
  rw [hcg] at hq
  exact ⟨_, (biasRing hp hX ht he hspin st c).gateE hX (b := a) (lt_len_of_at hget)
    (t := arrivals ((Mb.biasEmpty st).loc L c) ((X.tr (biasLane L c st.val a)).take i) - 1 + 1)
    (by rw [Nat.sub_add_cancel hpos]; exact hq) (by omega) 0⟩

set_option maxRecDepth 4000 in
include he hspin in
theorem faultFree_kvFull (j : Fin 3) : FaultFreeOf L X (.kvFull j) := by
  intro c
  have R := kvRing hp hX ht he hspin j c
  refine NoInc.fault_free hX (δ := 0) (Nat.zero_le _) (kvProd_inj c) (kvFullObj hp hX ht j c)
    (fun _ hi => kv_src hp hX ht hi) (selected := fun h => h = elLane L X c 12)
    (fun {h k pc par acq sc} _ hget => (wait_par hX ht hget).2.2)
    (fun {a i pc} hget harr hpos => ⟨_, rfl, ?_⟩)
  have hg := Frame.lt_of_get hX hget
  have hcg := named_cta ht hg hget rfl
  obtain ⟨k, hk, pck, s, hs, hpoll⟩ := he.kv_copy hg hget (by rw [hcg])
  unfold arriveOns polls pre at hpoll
  rw [hcg] at hpoll
  set t := ((X.tr (kvProd L c a)).take i).countP (arriveOnTo ((Mb.kvFull j).loc L c)) with htd
  have hgate := (kvRing hp hX ht he hspin j c).gateF hX (a := a) (u := t - 1) (lt_len_of_at hs)
    (by rw [Nat.sub_add_cancel hpos]; exact hpoll) 0
  have hgrp := ht.ring.copy_group hg hs rfl
  have htr : AsyncCopy.TracksCpAsync X (kvProd L c a, k) (kvProd L c a, i) :=
    ⟨rfl, hk, ⟨s, ⟨_, hs⟩, hgrp⟩, _, true, ⟨_, hget⟩⟩
  have hw : X.AsyncPresent (kvProd L c a, k) (.write .copy) := (hX.tma.2.2.2 _ harr).2 _ htr
  exact ((hgate.tail (DepStep.issue (L := L) (K := kernel) (p := .write .copy) ⟨_, hs⟩ hw
    (fun _ h => by cases h) (by intro h; cases h) (by intro h; cases h)
    (by intro h; cases h))).tail (DepStep.node hw)).tail
    (DepStep.stage (c := (.async (kvProd L c a, i) .arriveOn, false))
      (.inr ⟨rfl, rfl, htr, hw, harr⟩))

/-! ## Shortfall: counting tools -/

omit hp hX ht in
/-- An event of a kind counts once more in the whole list than before it. -/
theorem countP_ge_of_at {P : Event → Bool} {l : List Event} {i : Nat} {e : Event}
    (he : l[i]? = some e) (hP : P e = true) : (l.take i).countP P + 1 ≤ l.countP P := by
  have hi := (List.getElem?_eq_some_iff.mp he).1
  have h1 := countP_take_le P l (show i + 1 ≤ l.length by omega)
  rw [List.take_length, List.take_add_one, List.countP_append, he] at h1
  simpa [hP] using h1

omit hp hX ht in
theorem countP_take_le_all (P : Event → Bool) (l : List Event) (i : Nat) :
    (l.take i).countP P ≤ l.countP P :=
  (List.take_sublist _ _).countP_le

omit hp ht in
/-- **The phase of an object of `N` unit arrivals bounded by their uses.** -/
theorem phase_le_uses {l : Loc} {N : Nat} (hN : 0 < N) (hinit : PairTmaRing.InitFirst X l N)
    (hni : MBarrier.NoInval (X.objects l)) (hinc : ∀ r ∈ X.objects l, r.action ≠ .increment)
    (hone : ∀ {k c tx : Nat} {r : MBarrier.Record AsyncCopy.Ref}, (X.objects l)[k]? = some r →
      r.fault = none → r.action = .arrive c tx → c = 1)
    {κ : Type} [DecidableEq κ] {S : Finset (κ × Nat)} {it : κ → Nat → AsyncCopy.Ref}
    (hrec : ∀ {k c tx : Nat} {r : MBarrier.Record AsyncCopy.Ref}, (X.objects l)[k]? = some r →
      r.fault = none → r.action = .arrive c tx → ∃ x ∈ S, r.id = it x.1 x.2)
    {κ0 : Finset κ} (hκ : κ0.card = N) {B : Nat} (hB : ∀ x ∈ S, x.1 ∈ κ0 ∧ x.2 < B)
    {st : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects l) (X.objects l).length = some st) : st.phase ≤ B := by
  classical
  obtain ⟨h1, h2⟩ := units_bounds hX hinit hni hinc hone hrec hst
  have h3 : S.card ≤ N * B := by
    calc S.card ≤ (κ0 ×ˢ Finset.range B).card := Finset.card_le_card fun x hx => by
          obtain ⟨hk, hb⟩ := hB x hx
          exact Finset.mem_product.mpr ⟨hk, Finset.mem_range.mpr hb⟩
      _ = N * B := by simp [hκ]
  exact Nat.le_of_mul_le_mul_left (h2.trans (h1.trans h3)) hN

omit hp hX in
theorem arrs_zero {b : Mb} {y : Nat} (hy : y < L.threads) (hb : ¬ b.Arriver L y) :
    arrivals (b.loc L (cta L y)) (X.tr y) = 0 := by
  unfold arrivals
  rw [List.countP_eq_zero]
  intro e hmem hP
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨tx, c, rel, sc, hk⟩ := arrivesOn_kind hP
  exact hb (ht.ring.arrive hy hi hk).1

omit hp hX in
theorem commits_zero {b : Mb} {y : Nat} (hy : y < L.threads) (hb : ¬ b.Committer L y) :
    (X.tr y).countP (commitsTo (b.loc L (cta L y))) = 0 := by
  rw [List.countP_eq_zero]
  intro e hmem hP
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨sp, hk, hm⟩ := commitsTo_kind hP
  obtain ⟨b', hb', hcm, -⟩ := ht.ring.commit hy hi hk
  rw [hm] at hb'
  obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
  exact hb hcm

omit hp hX in
theorem arriveOns_zero {b : Mb} {y : Nat} (hy : y < L.threads) (hb : ¬ b.ArriverOn L y) :
    (X.tr y).countP (arriveOnTo (b.loc L (cta L y))) = 0 := by
  rw [List.countP_eq_zero]
  intro e hmem hP
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨-, b', hb', hon⟩ := ht.ring.arriveOn hy hi (arriveOnTo_kind hP)
  obtain ⟨rfl, -⟩ := Mb.loc_inj hb'
  exact hb hon

omit hp hX ht in
theorem cta_lt' {g : Nat} (hg : g < L.threads) : cta L g < L.grid := by
  have : 0 < L.block := by
    rcases Nat.eq_zero_or_pos L.block with h | h
    · simp [Launch.threads, h] at hg
    · exact h
  exact (Nat.div_lt_iff_lt_mul this).2 hg

omit hp hX ht in
/-- A counted TMA item of kind 0 is an arrival: the lane has made more arrivals than its use. -/
theorem tma_arr_count {l : Loc} {y : Nat} (o : TmaUnits.Obj X l y 2 16384) {x : Fin 3 × Nat}
    (hS : x ∈ TmaUnits.S X l y 2 16384) (h0 : x.1.val = 0) :
    x.2 + 1 ≤ arrivals l (X.tr y) := by
  obtain ⟨-, h0', -⟩ := o.source hS
  obtain ⟨⟨pca, rel, sc, hgeta⟩, hcnta⟩ := h0' h0
  have hge := countP_ge_of_at (P := arrivesOn l) hgeta (by simp [arrivesOn, sourceArrive])
  have hop : TmaUnits.op X l y 2 x.1 x.2 = (y, (TmaUnits.op X l y 2 x.1 x.2).2) := rfl
  rw [hop] at hge
  simp only at hge
  unfold arrivals at hcnta ⊢
  omega

omit hp hX ht in
/-- A counted commit unit: the lane has made more commits than its use. -/
theorem notify_count {l l0 : Loc} {cc δ : Nat} (N : Notify.Obj X l cc l0 δ) {x : Fin 1 × Nat}
    (hS : x ∈ Notify.S X l cc l0) : x.2 + 1 ≤ (X.tr cc).countP (commitsTo l0) := by
  obtain ⟨-, pc, sp, hget, hb, -, hcnt⟩ := N.S_rec hS
  have hge := countP_ge_of_at (P := commitsTo l0) hget (by simp [commitsTo, hb])
  simp only at hge
  omega

/-! ## Shortfalls -/

/-- **A blocked poll of a commit object is short** once its phase is below the poller's polls:
the MMA warp's committing lane has not released the waited use, or a commit's notification is
undelivered. -/
theorem commit_short {b : Mb} (hb : CommitFam b) (hff : FaultFreeOf L X b) {g : Nat}
    (hg : g < L.threads) {before : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (b.loc L (cta L g)))
      (X.objects (b.loc L (cta L g))).length = some before)
    (hlt : before.phase < okPolls (b.loc L (cta L g)) (X.tr g)) : Short L X g b := by
  have hc := cta_lt' hg
  obtain ⟨hcc, hccc, hccw⟩ := elLane_cta (X := X) hp (cta_lt' hg) (show 12 < 16 by decide)
  have O := notifyObj hp hX ht hb (cta L g)
  by_cases hob : Descent.Obl L X .commit
  · exact .inl ⟨.commit, .inl rfl, hob⟩
  · simp only [Descent.Obl, not_not] at hob
    have hcm := Notify.Obj.phase_ge_of_records hX O hst le_rfl fun _ ht' =>
      Notify.Obj.notified_rec hX (hff (cta L g))
        (fun hget hm => by
          obtain ⟨r, hr⟩ := ht.ring.commit_self (Frame.lt_of_get hX hget) hget rfl
          exact ⟨r, hm ▸ hr⟩) hob ht'
    refine short_of hp hX hcc hccc (.inr (.inl (hb.com' L _ hccw)))
      (elLane_maker hX ht hb.el hccc hccw (.inr (.inl (hb.com' L _ hccw)))) ?_
    have h1 := arrs_zero ht (b := b) hcc (hb.narr L _)
    have h2 := arriveOns_zero ht (b := b) hcc (hb.non L _)
    rw [hccc] at h1 h2
    unfold Mb.produced Mb.arrUses Mb.need
    simp only [hb.cpa, ↓reduceIte]
    rw [arrs_len, commits_len, arriveOns_len, polls_len, hccc, h1, h2, hb.off]
    omega

include he hspin in
/-- **A blocked poll of a Q-empty object is short**: the MMA warp's committing lane has not
released the waited use, or a commit's notification is undelivered. -/
theorem shortfall_qEmpty (st : Fin 2) : ShortfallOf L X (.qEmpty st) := by
  intro g hg hP before hst hph
  rw [polls_len] at hph
  have hc := cta_lt' hg
  set c := cta L g with hcd
  obtain ⟨hcc, hccc, hccw⟩ := elLane_cta (X := X) hp hc (show 12 < 16 by decide)
  have O := notifyObj hp hX ht (commitFam_q st) c
  set y := elLane L X c 14 with hyd
  obtain ⟨hyt, hyc, -⟩ := elLane_cta (X := X) hp hc (show 14 < 16 by decide)
  -- the phase is at most the poller's polls
  have hA : before.phase ≤ okPolls ((Mb.qEmpty st).loc L c) (X.tr g) := by
    refine phase_le_uses hX (N := 1) one_pos O.init O.noInval (no_increment hX ht _)
      (fun hk _ ha => (O.arrive_rec hk ha).1) (it := fun _ t => Notify.it X _ _ _ t)
      (fun hk hf ha => O.rec_S hk hf ha) (κ0 := {0}) (by simp) (fun x hx' => ?_) hst
    refine ⟨by simp [Fin.fin_one_eq_zero x.1], ?_⟩
    obtain ⟨-, pc, sp, hget, hb, -, hcnt⟩ := O.S_rec hx'
    have hg' := Frame.lt_of_get hX hget
    have hq := ht.mma.q_release hg' hget rfl (by rw [hb, hccc])
    unfold Iface.commits polls pre at hq
    rw [hccc, hcnt] at hq
    have hlt : x.2 < okPolls ((Mb.qFull st).loc L c) (X.tr (elLane L X c 12)) :=
      lt_of_lt_of_le hq (by
        have := countP_take_le (okPoll ((Mb.qFull st).loc L c)) (X.tr (elLane L X c 12))
          (lt_len_of_at hget).le
        rwa [List.take_length] at this)
    have hS := ((qRing hp hX ht he hspin st c).full_observes hX (b := 0) hlt 0).1
    have h1 : x.2 + 1 ≤ arrivals ((Mb.qFull st).loc L c) (X.tr (elLane L X c 14)) :=
      tma_arr_count (tmaObj hp hX ht he (tmaFam_q st) c) hS rfl
    have h2 : arrivals ((Mb.qFull st).loc L c) (X.tr (elLane L X c 14)) ≤
        okPolls ((Mb.qEmpty st).loc L c) (X.tr g) := by
      have := he.ld_q (st := st) hyt hg (by rw [hyc]) hP
      rwa [arrs_len, polls_len, hyc] at this
    omega
  have hlt : before.phase < okPolls ((Mb.qEmpty st).loc L c) (X.tr g) := by
    have := pollOffset_le (.qEmpty st)
    simp only [Mb.pollOffset] at hph
    omega
  exact commit_short hp hX ht (commitFam_q st) (faultFree_qEmpty hp hX ht he hspin st) hg
    hst hlt

set_option maxRecDepth 4000 in
include he hspin in
theorem shortfall_kvEmpty (j : Fin 3) : ShortfallOf L X (.kvEmpty j) := by
  intro g hg hP before hst hph
  rw [polls_len] at hph
  obtain ⟨a, ha⟩ := kvProd_of hp hP
  have O := notifyObj hp hX ht (commitFam_kv j) (cta L g)
  obtain ⟨-, hccc, -⟩ := elLane_cta (X := X) hp (cta_lt' hg) (show 12 < 16 by decide)
  have hA : before.phase ≤ okPolls ((Mb.kvEmpty j).loc L (cta L g)) (X.tr g) := by
    refine phase_le_uses hX (N := 1) one_pos O.init O.noInval (no_increment hX ht _)
      (fun hk _ hac => (O.arrive_rec hk hac).1) (it := fun _ t => Notify.it X _ _ _ t)
      (fun hk hf hac => O.rec_S hk hf hac) (κ0 := {0}) (by simp) (fun x hx' => ?_) hst
    refine ⟨by simp [Fin.fin_one_eq_zero x.1], ?_⟩
    obtain ⟨-, pc, sp, hget, hb, -, hcnt⟩ := O.S_rec hx'
    have hg' := Frame.lt_of_get hX hget
    have hq := ht.mma.kv_release hg' hget rfl (by rw [hb, hccc])
    unfold Iface.commits polls pre at hq
    rw [hccc, hcnt] at hq
    have hlt : x.2 < okPolls ((Mb.kvFull j).loc L (cta L g))
        (X.tr (elLane L X (cta L g) 12)) :=
      lt_of_lt_of_le hq (countP_take_le_all _ _ _)
    have hS := ((kvRing hp hX ht he hspin j (cta L g)).full_observes hX (b := 0) hlt a).1
    obtain ⟨-, ⟨pc', hget'⟩, hcnt', -⟩ := NoInc.S_rec (kvFullObj hp hX ht j (cta L g)) hS
    have hge := countP_ge_of_at (P := arriveOnTo ((Mb.kvFull j).loc L (cta L g))) hget'
      (arriveOnTo_of rfl)
    simp only [NoInc.op] at hge hcnt'
    rw [hcnt', ← ha] at hge
    have hgate := kv_gate_pre ht hg j (X.tr g).length
    simp only [List.take_length] at hgate
    omega
  have hlt : before.phase < okPolls ((Mb.kvEmpty j).loc L (cta L g)) (X.tr g) := by
    simp only [Mb.pollOffset] at hph
    omega
  exact commit_short hp hX ht (commitFam_kv j) (faultFree_kvEmpty hp hX ht he hspin j) hg
    hst hlt

omit hp hX ht in
/-- A counted unit arrival: the producer has made more arrivals than its use. -/
theorem unit_count {l : Loc} {N δ : Nat} {pr : Fin N → Nat} (U : Unit.Obj X l N pr δ)
    {x : Fin N × Nat} (hS : x ∈ Unit.S X l pr) : x.2 + 1 ≤ arrivals l (X.tr (pr x.1)) := by
  obtain ⟨-, ⟨pc, sc, hget⟩, hcnt⟩ := U.S_rec hS
  have hge := countP_ge_of_at (P := arrivesOn l) hget (by simp [arrivesOn, sourceArrive])
  simp only [Unit.it] at hge hcnt
  unfold arrivals at hcnt ⊢
  omega

omit hX ht in
theorem biasLane_warp {g : Nat} {st : Fin 2} (hs : IsSoft L g) (hst : softStage L g = st.val) :
    ∃ a, warp L (biasLane L (cta L g) st.val a) = warp L g := by
  have hb := hp.block
  simp only [IsSoft, softStage, warp, hb] at hs hst
  refine ⟨⟨g % 512 / 32 - 4 * st.val, by omega⟩, ?_⟩
  simp only [biasLane, warp, cta, hb]
  omega

include he in
/-- **A blocked poll of a TMA full object is short** once its phase is at most the poller's polls
and no counted item is of a later use. -/
theorem tma_short {b : Mb} (hb : TmaFam b) (hff : FaultFreeOf L X b) {g : Nat}
    (hg : g < L.threads) {before : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (b.loc L (cta L g)))
      (X.objects (b.loc L (cta L g))).length = some before)
    (hle : before.phase ≤ okPolls (b.loc L (cta L g)) (X.tr g))
    (huse : ∀ x ∈ TmaUnits.S X (b.loc L (cta L g)) (elLane L X (cta L g) 14) 2 16384,
      x.2 ≤ before.phase) : Short L X g b := by
  obtain ⟨hyt, hyc, hyw⟩ := elLane_cta (X := X) hp (cta_lt' hg) (show 14 < 16 by decide)
  by_cases hob : Descent.Obl L X .tensor
  · exact .inl ⟨.tensor, .inr (.inr (.inl rfl)), hob⟩
  have o := tmaObj hp hX ht he hb (cta L g)
  have hsh := o.short hX (by decide) (hff (cta L g)) hob hst huse
  refine short_of hp hX hyt hyc (.inl (hb.arr' L _ hyw))
    (elLane_maker hX ht hb.el hyc hyw (.inl (hb.arr' L _ hyw))) ?_
  have h1 := commits_zero ht (b := b) hyt (hb.ncom L _)
  have h2 := arriveOns_zero ht (b := b) hyt (hb.non L _)
  rw [hyc] at h1 h2
  unfold Mb.produced Mb.arrUses Mb.need
  simp only [hb.cop_n, hb.off, OfNat.ofNat_ne_zero, ↓reduceIte]
  rw [arrs_len, issues_len, commits_len, arriveOns_len, polls_len, hyc, h1, h2]
  have := Nat.min_le_left (arrivals (b.loc L (cta L g)) (X.tr (elLane L X (cta L g) 14)))
    ((X.tr (elLane L X (cta L g) 14)).countP (issuesTo (b.loc L (cta L g))) / 2)
  have := Nat.min_le_right (arrivals (b.loc L (cta L g)) (X.tr (elLane L X (cta L g) 14)))
    ((X.tr (elLane L X (cta L g) 14)).countP (issuesTo (b.loc L (cta L g))) / 2)
  omega

include he in
/-- **The phase of a TMA full object in its ring is at most the poller's polls plus one**, when
every use `s ≥ 1` of the producer needs `s` releases bounded by those polls. -/
theorem tma_phase_le {b : Mb} (hb : TmaFam b) {c B : Nat} {before : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (b.loc L c)) (X.objects (b.loc L c)).length =
      some before)
    (hB : ∀ x ∈ TmaUnits.S X (b.loc L c) (elLane L X c 14) 2 16384, x.1.val = 0 → 1 ≤ x.2 →
      x.2 ≤ B) : before.phase ≤ B + 1 := by
  classical
  have o := tmaObj hp hX ht he hb c
  refine phase_le_uses hX (N := 1) one_pos o.init o.noInval o.incr
    (fun hk _ hac => (o.arrive hk hac).1)
    (S := (TmaUnits.S X (b.loc L c) (elLane L X c 14) 2 16384).filter (fun x => x.1.val = 0))
    (it := TmaUnits.it X (b.loc L c) (elLane L X c 14) 2) (fun hk hf hac => ?_)
    (κ0 := {0}) (by simp) (fun x hx' => ?_) hst
  · obtain ⟨x, hxS, hid⟩ := o.item hk hf (.inl ⟨_, _, hac⟩) (by decide)
    refine ⟨x, Finset.mem_filter.mpr ⟨hxS, ?_⟩, hid⟩
    by_contra hne
    obtain ⟨-, -, j, pc, rel, sc, hj, -⟩ := o.arrive hk hac
    rw [hj] at hid
    simp [TmaUnits.it, hne] at hid
  · obtain ⟨hxS, h0⟩ := Finset.mem_filter.mp hx'
    refine ⟨by simp [Fin.ext_iff, h0], ?_⟩
    rcases Nat.eq_zero_or_pos x.2 with hz | hpos
    · omega
    · have := hB x hxS h0 hpos
      omega

include he hspin in
theorem shortfall_qFull (st : Fin 2) : ShortfallOf L X (.qFull st) := by
  intro g hg hP before hst hph
  rw [polls_len] at hph
  set c := cta L g with hcd
  have hc := cta_lt' hg
  obtain ⟨hcc, hccc, -⟩ := elLane_cta (X := X) hp hc (show 12 < 16 by decide)
  have R := qRing hp hX ht he hspin st c
  have hA := tma_phase_le hp hX ht he (tmaFam_q st) (B := okPolls ((Mb.qFull st).loc L c)
    (X.tr g)) hst fun x hxS _ hpos => by
      obtain ⟨i, hi, -, hpoll⟩ := tmaPol hp hX ht he (tmaFam_q st)
        (fun hg hget hk => ht.ld.q_gate hg hget hk) (fun hg n => q_gate_pre ht hg st n) c hxS
      have hu : x.2 - 1 + 1 < okPolls ((Mb.qEmpty st).loc L c) (X.tr (elLane L X c 14)) :=
        lt_of_lt_of_le (by omega) (hpoll.trans (countP_take_le_all _ _ _))
      have hSE := ((qRing hp hX ht he hspin st c).empty_observes hX (a := 0) hu 0).1
      have h1 := notify_count (notifyObj hp hX ht (commitFam_q st) c) hSE
      have h2 := he.mma_q (st := st) hcc hg (by rw [hccc]) hP
      rw [commits_len, polls_len, hccc] at h2
      simp only [← hcd] at h1 h2
      omega
  have hle : before.phase ≤ okPolls ((Mb.qFull st).loc L c) (X.tr g) := by
    simp only [Mb.pollOffset] at hph
    omega
  refine tma_short hp hX ht he (tmaFam_q st) (faultFree_qFull hp hX ht he hspin st) hg hst hle
    fun x hxS => ?_
  have h1 := (qRing hp hX ht he hspin st c).F_use hX (x := x) hxS 0
  have h2 := polls_le_phase hp hX ht (b := .qFull st) (c := c) (g := elLane L X c 12) hst
  simp only [Mb.pollOffset] at h2
  exact h1.trans h2

include he hspin in
theorem shortfall_biasFull (st : Fin 2) : ShortfallOf L X (.biasFull st) := by
  intro g hg hP before hst hph
  rw [polls_len] at hph
  set c := cta L g with hcd
  have hc := cta_lt' hg
  obtain ⟨a, haw⟩ := biasLane_warp hp hP.1 hP.2
  obtain ⟨hlt', hlc, -, -⟩ := biasLane_facts hp hc st a
  have hA := tma_phase_le hp hX ht he (tmaFam_bias st)
    (B := okPolls ((Mb.biasFull st).loc L c) (X.tr g)) hst fun x hxS _ hpos => by
      obtain ⟨i, hi, -, hpoll⟩ := tmaPol hp hX ht he (tmaFam_bias st)
        (fun hg hget hk => ht.ld.bias_gate hg hget hk) (fun hg n => bias_gate_pre ht hg st n) c
        hxS
      have hu : x.2 - 1 + 1 < okPolls ((Mb.biasEmpty st).loc L c) (X.tr (elLane L X c 14)) :=
        lt_of_lt_of_le (by omega) (hpoll.trans (countP_take_le_all _ _ _))
      have hSE := ((biasRing hp hX ht he hspin st c).empty_observes hX (a := 0) hu a).1
      have h1 := unit_count (biasEmptyObj hp hX ht st c) hSE
      have h2 := he.soft_bias (st := st) hlt' hg (by rw [hlc]) haw hP.1
      rw [arrs_len, polls_len, hlc] at h2
      simp only [← hcd] at h1 h2
      omega
  have hle : before.phase ≤ okPolls ((Mb.biasFull st).loc L c) (X.tr g) := by
    simp only [Mb.pollOffset] at hph
    omega
  refine tma_short hp hX ht he (tmaFam_bias st) (faultFree_biasFull hp hX ht he hspin st) hg hst
    hle fun x hxS => ?_
  have h1 := (biasRing hp hX ht he hspin st c).F_use hX (x := x) hxS 0
  have h2 := polls_le_phase hp hX ht (b := .biasFull st) (c := c)
    (g := biasLane L c st.val 0) hst
  simp only [Mb.pollOffset] at h2
  exact h1.trans h2

set_option maxRecDepth 4000 in
include he hspin in
theorem shortfall_kvFull (j : Fin 3) : ShortfallOf L X (.kvFull j) := by
  classical
  intro g hg hP before hst hph
  rw [polls_len] at hph
  set c := cta L g with hcd
  have hc := cta_lt' hg
  obtain ⟨hcc, hccc, -⟩ := elLane_cta (X := X) hp hc (show 12 < 16 by decide)
  have o := kvFullObj hp hX ht j c
  have hA : before.phase ≤ okPolls ((Mb.kvFull j).loc L c) (X.tr g) + 1 := by
    refine phase_le_uses hX (N := 64) (by decide) o.init o.noInval (no_increment hX ht _)
      (fun hk _ hac => (o.arrive_source hk hac).1) (it := NoInc.it X _ (kvProd L c))
      (fun hk hf hac => NoInc.rec_S o (fun _ hi => kv_src hp hX ht hi) hk hf hac)
      (κ0 := Finset.univ) (by simp) (fun x hx' => ⟨Finset.mem_univ _, ?_⟩) hst
    rcases Nat.eq_zero_or_pos x.2 with hz | hpos
    · omega
    obtain ⟨i, -, -, hpoll⟩ := kv_polF hp hX ht he j c hx'
    have hu : x.2 - 1 + 1 < okPolls ((Mb.kvEmpty j).loc L c) (X.tr (kvProd L c x.1)) :=
      lt_of_lt_of_le (by omega) (hpoll.trans (countP_take_le_all _ _ _))
    have hSE := ((kvRing hp hX ht he hspin j c).empty_observes hX (a := x.1) hu 0).1
    have h1 := notify_count (notifyObj hp hX ht (commitFam_kv j) c) hSE
    have h2 := he.mma_kv (j := j) hcc hg (by rw [hccc]) hP
    rw [commits_len, polls_len, hccc] at h2
    simp only [← hcd] at h1 h2
    omega
  have hle : before.phase ≤ okPolls ((Mb.kvFull j).loc L c) (X.tr g) := by
    simp only [Mb.pollOffset] at hph
    omega
  by_cases hob : Descent.Obl L X .arriveOn
  · exact .inl ⟨.arriveOn, .inr (.inr (.inr (.inr rfl))), hob⟩
  obtain ⟨a, ha⟩ := NoIncObject.blocked hX o (kvProd_inj (L := L) c) hst
  have hrec := arr_recorded hX hob (faultFree_kvFull hp hX ht he hspin j c) (kvProd L c a)
  obtain ⟨hyt, hyc, hyl⟩ := kvProd_facts hp hc a
  refine short_of hp hX hyt hyc (.inr (.inr hyl))
    (.inl (maker_plain rfl (fun _ h => nomatch h) (.inr (.inr hyl)))) ?_
  have h1 := arrs_zero ht (b := .kvFull j) hyt (fun h => h)
  have h2 := commits_zero ht (b := .kvFull j) hyt (fun h => h)
  rw [hyc] at h1 h2
  unfold Mb.produced Mb.arrUses Mb.need
  simp only [Mb.copiesPerArrive, Mb.pollOffset, ↓reduceIte]
  rw [arrs_len, commits_len, arriveOns_len, polls_len, hyc, h1, h2]
  simp only [← hcd] at *
  omega

include he hspin in
theorem shortfall_biasEmpty (st : Fin 2) : ShortfallOf L X (.biasEmpty st) := by
  classical
  intro g hg hP before hst hph
  rw [polls_len] at hph
  set c := cta L g with hcd
  have hc := cta_lt' hg
  obtain ⟨hyt, hyc, -⟩ := elLane_cta (X := X) hp hc (show 14 < 16 by decide)
  have O := biasEmptyObj hp hX ht st c
  have hA : before.phase ≤ okPolls ((Mb.biasEmpty st).loc L c) (X.tr g) := by
    refine phase_le_uses hX (N := 4) (by decide) O.init O.noInval (no_increment hX ht _)
      (fun hk _ hac => (O.arrive_rec hk hac).1)
      (it := fun a t => .thread (Unit.it X _ (biasLane L c st.val) a t))
      (fun hk hf hac => O.rec_S hk hf hac) (κ0 := Finset.univ) (by simp)
      (fun x hx' => ⟨Finset.mem_univ _, ?_⟩) hst
    obtain ⟨-, ⟨pc, sc, hget⟩, hcnt⟩ := O.S_rec hx'
    simp only [Unit.it] at hget hcnt
    have hg' := Frame.lt_of_get hX hget
    have hcg := named_cta ht hg' hget rfl
    have hq := (ht.soft.bias_gate hg' hget (by rw [hcg])).1
    unfold arrs polls pre at hq
    rw [hcg, hcnt] at hq
    have hlt : x.2 < okPolls ((Mb.biasFull st).loc L c) (X.tr (biasLane L c st.val x.1)) :=
      lt_of_lt_of_le hq (countP_take_le_all _ _ _)
    have hS := ((biasRing hp hX ht he hspin st c).full_observes hX (b := x.1) hlt 0).1
    have h1 := tma_arr_count (tmaObj hp hX ht he (tmaFam_bias st) c) hS rfl
    have h2 := he.ld_bias (st := st) hyt hg (by rw [hyc]) hP
    rw [arrs_len, polls_len, hyc] at h2
    simp only [← hcd] at h1 h2
    omega
  have hlt : before.phase < okPolls ((Mb.biasEmpty st).loc L c) (X.tr g) := by
    simp only [Mb.pollOffset] at hph
    omega
  obtain ⟨a, ha⟩ := Unit.Obj.blocked hX O hst
  have hff := faultFree_biasEmpty hp hX ht he hspin st c
  have heq : (X.objects ((Mb.biasEmpty st).loc L c)).countP (Unit.unitRec (biasLane L c st.val a))
      = arrivals ((Mb.biasEmpty st).loc L c) (X.tr (biasLane L c st.val a)) := by
    rw [← Unit.unitsOf_eq_arrivals hX hff]
    refine List.countP_congr fun r _ => ?_
    obtain ⟨id, act, rep, flt⟩ := r
    cases act <;> cases flt <;>
      simp [Unit.unitRec, Unit.unitsOf, MBarrier.countedArrive, Bool.and_comm]
  obtain ⟨hlt', hlc, hlw, -⟩ := biasLane_facts hp hc st a
  simp only [← hcd] at hlt' hlc hlw
  have hsoft : IsSoft L (biasLane L c st.val a) ∧ softStage L (biasLane L c st.val a) = st.val := by
    simp only [IsSoft, softStage, hlw]
    omega
  refine short_of hp hX hlt' hlc (.inl hsoft)
    (.inl (maker_lane0 (.inl hsoft) (by simp only [lane, biasLane]; rw [hp.block]; omega))) ?_
  have h1 := commits_zero ht (b := .biasEmpty st) hlt' (fun h => h)
  have h2 := arriveOns_zero ht (b := .biasEmpty st) hlt' (fun h => h)
  rw [hlc] at h1 h2
  unfold Mb.produced Mb.arrUses Mb.need
  simp only [Mb.copiesPerArrive, Mb.pollOffset, ↓reduceIte]
  rw [arrs_len, commits_len, arriveOns_len, polls_len, hlc, h1, h2]
  simp only [← hcd] at *
  omega

end

end
end PTX.Kernels.TmlFa4Fwd.Proof.Protocol
