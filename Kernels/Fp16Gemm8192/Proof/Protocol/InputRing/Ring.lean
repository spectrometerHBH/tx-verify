-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.Core
public import Kernels.Fp16Gemm8192.Proof.Protocol.Slots
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Protocol.PairTmaRing.Blocker
public import Lemmas.Protocol.PairTmaRing.Final
public import Lemmas.Protocol.PairTmaRing.Items
public import Lemmas.Protocol.PairTmaRing.Order
public import Lemmas.Protocol.Poller
public import Lemmas.Protocol.RecordCount
public import Lemmas.Protocol.RingSlot
public import Lemmas.Hw.Tensor.TensorSwizzle

public section

/-! # One actor per selector of the input ring -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- Two threads of producer `a`'s selector that poll slot `s`'s empty barrier are one. -/
theorem producer_unique (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {cluster : Nat} {a : Fin 2} {s : Fin 4} {g h j k : Nat}
    {e f : Event} (hpg : producerThread L cluster a g = true)
    (hph : producerThread L cluster a h = true) (he : X.get (g, j) = some e)
    (hf : X.get (h, k) = some f) {p p' : Nat} {ok ok' acq acq' : Bool} {sc sc' : MbarScope}
    (hke : e.kind = .wait ((slot L cluster s).empty a) p ok acq sc)
    (hkf : f.kind = .wait ((slot L cluster s).empty a) p' ok' acq' sc') : g = h := by
  simp only [producerThread, decide_eq_true_eq] at hpg hph
  have hg := V5.Frame.lt_of_get hX he
  have hh := V5.Frame.lt_of_get hX hf
  have elected : ∀ {x i : Nat} {ev : Event} {q : Nat} {o a' : Bool} {c : MbarScope},
      x < L.threads → x / L.block = 2 * cluster + a.val → x % L.block / 32 = 11 →
      X.get (x, i) = some ev → ev.kind = .wait ((slot L cluster s).empty a) q o a' c →
      ∃ j' inst leader, X.Elect (x, j') Prologue.Site.roleElect.pc 4294967295 inst leader ∧
        laneOf L x = leader := by
    intro x i ev q o a' c hx hb hw hev hk
    obtain ⟨r, hσ, hr⟩ := wait_role hX ht hx hev hk
    cases r with
    | loader l =>
      obtain ⟨j', inst, leader, -, hget, hl⟩ := ht.elected hx hev hσ rfl (by rw [hk]; trivial)
      exact ⟨j', inst, leader, hget, hl⟩
    | mma m => simp only [roleWarp] at hr; omega
    | sched sd => simp only [roleWarp] at hr; omega
    | cons c => simp only [roleWarp] at hr; omega
  obtain ⟨j1, i1, l1, hE1, hl1⟩ := elected hg hpg.1 hpg.2 he hke
  obtain ⟨j2, i2, l2, hE2, hl2⟩ := elected hh hph.1 hph.2 hf hkf
  exact selected_elect_thread_unique hX.elect hE1 hE2
    ⟨⟨hg, hh, hpg.1.trans hph.1.symm⟩, hpg.2.trans hph.2.symm⟩ hl1 hl2

/-- Two threads of consumer `b`'s selector that poll slot `s`'s full barrier are one. -/
theorem consumer_unique (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {cluster : Nat} {b : Fin 2} {s : Fin 4} {g h j k : Nat}
    {e f : Event} (hcg : consumerThread L cluster b g = true)
    (hch : consumerThread L cluster b h = true) (he : X.get (g, j) = some e)
    (hf : X.get (h, k) = some f) {p p' : Nat} {ok ok' acq acq' : Bool} {sc sc' : MbarScope}
    (hke : e.kind = .wait ((slot L cluster s).full 0) p ok acq sc)
    (hkf : f.kind = .wait ((slot L cluster s).full 0) p' ok' acq' sc') : g = h := by
  simp only [consumerThread, decide_eq_true_eq] at hcg hch
  have := b.isLt
  exact mma_unique hX ht (hcg.1.trans hch.1.symm) (hcg.2.trans hch.2.symm) (by omega) he hf hke hkf
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # Commits leave notifications -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {L : Launch} {mem0 : Mem0} {X : Execution}
/-- With every commit notified, an MMA thread's commits to slot `s`'s empty barrier are at most
its warp's notifications to that barrier in CTA `a` of the cluster. -/
theorem commits_counted (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hall : ∀ i sp rank m, X.Commit i sp → TcCommit.target sp rank = some m →
      rank ∈ X.tcNotified i)
    {h : Nat} (hh : h < L.threads) (b a : Fin 2) (s : Fin 4)
    (hsel : consumerThread L (h / L.block / 2) b h = true) :
    (X.tr h).countP (commitsTo (inputEmpty L (h / L.block) s)) ≤
      (X.objects (emptyLoc L (h / L.block + a.val) s)).countP
        (notification L (h / L.block / 2) a b) := by
  have hsel' := hsel
  simp only [consumerThread, decide_eq_true_eq] at hsel'
  let rank : Fin 16 := ⟨a.val, by omega⟩
  have hloc : inputEmpty L (h / L.block + a.val) s = emptyLoc L (h / L.block + a.val) s := by
    simp only [inputEmpty, emptyLoc, Bar.loc, Bar.off]
    congr 1
    omega
  refine countP_le_of_records (fun k => Ref.async (h, k) (.tcNotify rank)) ?_ ?_
  · intro i j _ _ hij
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
        have hmb : sp.mbar = inputEmpty L (h / L.block) s := by
          simpa [commitsTo] using hp
        have hget : X.get (h, k) = some ⟨pc, .tc (.commit sp)⟩ := he
        obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget nofun
        have htg := ht.commit_ranks s rank hh hget hσ rfl hmb a.isLt
        rw [hloc] at htg
        have hn := hall (h, k) sp rank _ ⟨pc, hget⟩ htg
        have hact : objectAction X X.async (emptyLoc L (h / L.block + a.val) s)
            (.async (h, k) (.tcNotify rank)) = some (.arrive 1 0) := by
          simp only [objectAction, hget, htg, hn, and_self, ite_true]
        obtain ⟨r, hr, hid⟩ := (hX.tma.2.2.1 _).2.2 _ _ hact
        refine ⟨r, hr, hid, ?_⟩
        have hra := ((hX.tma.2.2.1 _).2.1 r hr).1
        rw [hid, hact, Option.some.injEq] at hra
        unfold notification
        rw [hid]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hsel, rfl, hra.symm⟩
      | _ => simp [commitsTo] at hp
    | _ => simp [commitsTo] at hp

/-- **Commits leave notifications.** -/
theorem commitsCounted (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    CommitsCounted L X :=
  fun hall _ b a s hh hsel => commits_counted hX ht hall hh b a s hsel
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The actors of the input ring's records -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The producer thread of selector `a` that polls slot `s`'s empty barrier successfully. -/
@[expose] def producerOf (L : Launch) (X : Execution) (c : Nat) (s : Fin 4) (a : Fin 2) : Nat :=
  pollerOf X (producerThread L c a) ((slot L c s).empty a) ((2 * c + a.val) * L.block + 352)

/-- The consumer thread of selector `b` that polls slot `s`'s full barrier successfully. -/
@[expose] def consumerOf (L : Launch) (X : Execution) (c : Nat) (s : Fin 4) (b : Fin 2) : Nat :=
  pollerOf X (consumerThread L c b) ((slot L c s).full 0) ((2 * c) * L.block + 32 * (8 + b.val))

theorem producerOf_thread (hpre : Pre P L mem0) (c : Nat) (s : Fin 4) (a : Fin 2) :
    producerThread L c a (producerOf L X c s a) = true :=
  pollerOf_sel (by simp only [producerThread, decide_eq_true_eq, hpre.block]; omega)

theorem consumerOf_thread (hpre : Pre P L mem0) (c : Nat) (s : Fin 4) (b : Fin 2) :
    consumerThread L c b (consumerOf L X c s b) = true := by
  have := b.isLt
  exact pollerOf_sel (by simp only [consumerThread, decide_eq_true_eq, hpre.block]; omega)

/-- A producer thread of selector `a` that polls slot `s`'s empty barrier successfully is
`producerOf`. -/
theorem producerOf_eq (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {s : Fin 4} {a : Fin 2} {g j pc p : Nat} {acq : Bool} {sc : MbarScope}
    (hprod : producerThread L c a g = true)
    (he : X.get (g, j) = some ⟨pc, .wait ((slot L c s).empty a) p true acq sc⟩) :
    g = producerOf L X c s a :=
  pollerOf_eq (fun hg hh he he' => producer_unique hX ht hg hh he he' rfl rfl) hprod he

/-- A consumer thread of selector `b` that polls slot `s`'s full barrier successfully is
`consumerOf`. -/
theorem consumerOf_eq (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {s : Fin 4} {b : Fin 2} {g j pc p : Nat} {acq : Bool} {sc : MbarScope}
    (hcons : consumerThread L c b g = true)
    (he : X.get (g, j) = some ⟨pc, .wait ((slot L c s).full 0) p true acq sc⟩) :
    g = consumerOf L X c s b :=
  pollerOf_eq (fun hg hh he he' => consumer_unique hX ht hg hh he he' rfl rfl) hcons he

/-- Two threads of CTAs `2c` and `2c + 1`, and a shared byte of one of those CTAs, are in one
`cta_group::2` pair (EXT-PAIR-ASYNC). -/
theorem pairAsync_of_pair (hpre : Pre P L mem0) {a b : Nat} {l : Loc} (hsh : l.space = .shared)
    (ha : a < L.threads) (hb : b < L.threads)
    (hlc : l.cta = a / L.block ∨ l.cta = b / L.block) (hab : a / L.block / 2 = b / L.block / 2) :
    PairAsync L l a b := by
  have hga : a / L.block < L.grid := by
    unfold Launch.threads at ha
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha)
  have hgb : b / L.block < L.grid := by
    unfold Launch.threads at hb
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
  have hlg : l.cta < L.grid := by rcases hlc with h | h <;> omega
  refine ⟨hsh, (sameCtaGroup_iff L .two _ _).2 ⟨⟨hga, hgb, ?_⟩, ?_⟩,
    (sameCtaGroup_iff L .two _ _).2 ⟨⟨hga, hlg, ?_⟩, ?_⟩⟩ <;>
    simp only [clusterOfCta_eq hpre, rankOfCta_eq hpre, CtaGroup.size] <;> omega
end
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The sources of the input ring's records -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
/-- A fault-free arrival expecting the tile's bytes. -/
@[expose]
def isArrival (q : Record Ref) : Bool := decide (q.action = .arrive 1 98304 ∧ q.fault = none)

/-- A fault-free completion of one copy. -/
@[expose]
def isCompletion (q : Record Ref) : Bool := decide (q.action = .completeTx 16384 ∧ q.fault = none)

theorem isArrival_iff (q : Record Ref) :
    isArrival q = true ↔ q.action = .arrive 1 98304 ∧ q.fault = none := by
  simp [isArrival]

theorem isCompletion_iff (q : Record Ref) :
    isCompletion q = true ↔ q.action = .completeTx 16384 ∧ q.fault = none := by
  simp [isCompletion]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The source of a record of slot `s`'s full barrier. -/
theorem full_src (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {s : Fin 4} {r : Record Ref} (hr : r ∈ X.objects ((slot L c s).full 0)) :
    BarSource L X ⟨.input, s.val, true⟩ (2 * c) r :=
  bar_source (b := ⟨.input, s.val, true⟩) hX ht s.isLt hr

/-- The source of a record of slot `s`'s empty barrier of producer `a`. -/
theorem empty_src (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {s : Fin 4} {a : Fin 2} {r : Record Ref} (hr : r ∈ X.objects ((slot L c s).empty a)) :
    BarSource L X ⟨.input, s.val, false⟩ (2 * c + a.val) r :=
  bar_source (b := ⟨.input, s.val, false⟩) hX ht s.isLt hr

/-- A loader thread of the cluster is the producer of its CTA's rank. -/
theorem loader_producer (ht : ThreadFacts L X) {c g j : Nat} {l : Loader.D}
    (he : j ≤ (X.tr g).length) (hg : g < L.threads)
    (hσ : V5.Frame.stateAt (code L) X g j = some (some (.inr (.loader l))))
    (hc : g / L.block / 2 = c) :
    producerThread L c ⟨g / L.block % 2, Nat.mod_lt _ (by decide)⟩ g = true := by
  have hw := ht.role_warp hg he hσ
  simp only [roleWarp] at hw
  simp only [producerThread, decide_eq_true_eq]
  omega

/-- A notification of consumer `b` to producer `a` is a commit notification of a thread of
selector `b` to rank `a`. -/
theorem notification_facts {c : Nat} {s : Fin 4} {a b : Fin 2} {d : Record Ref}
    (hn : (slot L c s).notification a b d = true) :
    ∃ i rank, d.id = .async i (.tcNotify rank) ∧ consumerThread L c b i.1 = true ∧
      rank.val = a.val ∧ d.action = .arrive 1 0 := by
  simp only [slot, notification] at hn
  split at hn
  · rename_i i rank hid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
    exact ⟨i, rank, hid, hn.1, hn.2.1, hn.2.2⟩
  · cases hn
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The items of an input ring slot -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
/-- Slot `s` of cluster `c` as a pair TMA ring slot. -/
@[expose] def pslot (L : Launch) (X : Execution) (c : Nat) (s : Fin 4) : PairTmaRing.Slot 2 where
  full := (slot L c s).full 0
  empty := (slot L c s).empty
  prod := producerOf L X c s
  cons := consumerOf L X c s
  n := 3
  bytes := 16384

theorem pslot_tx (L : Launch) (X : Execution) (c : Nat) (s : Fin 4) :
    (pslot L X c s).tx = 98304 := by
  simp only [PairTmaRing.Slot.tx, pslot]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-! ### The producers and consumers -/
theorem producerOf_inj (hpre : Pre P L mem0) {c : Nat} {s : Fin 4} {a a' : Fin 2}
    (h : producerOf L X c s a = producerOf L X c s a') : a = a' := by
  have h1 := producerOf_thread (X := X) hpre c s a
  have h2 := producerOf_thread (X := X) hpre c s a'
  rw [h] at h1
  simp only [producerThread, decide_eq_true_eq] at h1 h2
  exact Fin.ext (by omega)

theorem consumerOf_inj (hpre : Pre P L mem0) {c : Nat} {s : Fin 4} {b b' : Fin 2}
    (h : consumerOf L X c s b = consumerOf L X c s b') : b = b' := by
  have h1 := consumerOf_thread (X := X) hpre c s b
  have h2 := consumerOf_thread (X := X) hpre c s b'
  rw [h] at h1
  simp only [consumerThread, decide_eq_true_eq] at h1 h2
  exact Fin.ext (by omega)

/-- A tensor issue on slot `s`'s full barrier is a loader's of cluster `c`, after more successful
polls of its CTA's empty barrier than its earlier issues there over three. -/
theorem issue_facts (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {s : Fin 4} {g k pc a : Nat} {sp : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩) (hm : sp.mbar = (slot L c s).full 0) :
    g < L.threads ∧ g / L.block / 2 = c ∧
      producerThread L c ⟨g / L.block % 2, Nat.mod_lt _ (by decide)⟩ g = true ∧
      ((X.tr g).take k).countP (issuesTo ((slot L c s).full 0)) + 1 ≤
        3 * okPolls ((slot L c s).empty ⟨g / L.block % 2, Nat.mod_lt _ (by decide)⟩)
          ((X.tr g).take k) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨hby, hcta, -⟩ := (ht.ring_event hg he hσ).tensor a sp ⟨.input, s.val, true⟩ (2 * c) rfl
    hm s.isLt
  obtain ⟨l, rfl⟩ := hby
  have hc : g / L.block / 2 = c := by omega
  have hprod := loader_producer ht (idx_le he) hg hσ hc
  have hib := ht.issue_budget (b := ⟨.input, s.val, true⟩) (cta := 2 * c) hg he hσ
    (by simp only [issuesTo, hm, slot, decide_true]) s.isLt
  have hloc : (slot L c s).empty ⟨g / L.block % 2, Nat.mod_lt _ (by decide)⟩ =
      (Bar.partner ⟨.input, s.val, true⟩).loc L (g / L.block) := by
    simp only [slot, Bar.partner, Bool.not_true, Bar.loc, Loc.mk.injEq, and_true, true_and]
    omega
  refine ⟨hg, hc, hprod, ?_⟩
  rw [hloc]
  exact hib

/-- A tensor issue on slot `s`'s full barrier is producer `a`'s, for the rank `a` of its CTA. -/
theorem issue_producer (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {s : Fin 4} {g k pc al : Nat} {sp : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩) (hm : sp.mbar = (slot L c s).full 0) :
    ∃ a : Fin 2, g = producerOf L X c s a ∧ g / L.block = 2 * c + a.val ∧
      ((X.tr g).take k).countP (issuesTo ((slot L c s).full 0)) + 1 ≤
        3 * okPolls ((slot L c s).empty a) ((X.tr g).take k) := by
  obtain ⟨-, hc, hprod, hib⟩ := issue_facts hX ht he hm
  obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X) (g := g) (k := k)
    (m := (slot L c s).empty ⟨g / L.block % 2, Nat.mod_lt _ (by decide)⟩) (by omega)
  refine ⟨_, producerOf_eq hX ht hprod he', by simp only; omega, hib⟩

/-- An arrival on slot `s`'s full barrier is the leader loader's, with one unit expecting the
tile's bytes, after more successful polls of its CTA's empty barrier than its earlier arrivals. -/
theorem arrival_producer (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {s : Fin 4} {r : Record Ref} (hr : r ∈ X.objects ((slot L c s).full 0)) {n tx : Nat}
    (ha : r.action = .arrive n tx) :
    n = 1 ∧ tx = 98304 ∧ ∃ j pc rel sc, r.id = .thread (producerOf L X c s 0, j) ∧
      X.get (producerOf L X c s 0, j) =
        some ⟨pc, .arrive ((slot L c s).full 0) 98304 1 rel sc⟩ ∧
      arrivals ((slot L c s).full 0) ((X.tr (producerOf L X c s 0)).take j) + 1 ≤
        okPolls ((slot L c s).empty 0) ((X.tr (producerOf L X c s 0)).take j) := by
  cases full_src hX ht hr with
  | init ha' => rw [ha] at ha'; cases ha'
  | poll _ _ ha' => rw [ha] at ha'; cases ha'
  | copy _ _ _ ha' => rw [ha] at ha'; cases ha'
  | notify _ _ _ _ _ hby => exact absurd hby (by simp [Bar.commitBy])
  | clc _ _ _ _ _ hby => exact absurd hby (by simp [Bar.clcBy])
  | @arrive g j pc rel sc d hid he ha' hσ hby hcta =>
    rw [ha] at ha'
    simp only [Action.arrive.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨⟨l, rfl⟩, hlead⟩ := hby
    simp only [Bar.arriveCta, Bar.arriveLeader, ↓reduceIte] at hcta
    have hg := V5.Frame.lt_of_get hX he
    have hprod := loader_producer ht (idx_le he) hg hσ (c := c) (by omega)
    have h0 : (⟨g / L.block % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := Fin.ext hlead
    rw [h0] at hprod
    have hab := ht.arrival_budget (b := ⟨.input, s.val, true⟩) hg he hσ rfl s.isLt
    have hloc : (Bar.gate ⟨.input, s.val, true⟩).loc L (g / L.block) = (slot L c s).empty 0 := by
      simp only [slot, Bar.gate, Fin.val_zero, Nat.add_zero]
      congr 1
      omega
    rw [hloc] at hab
    simp only [Bar.gateSlack] at hab
    obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X) (g := g) (k := j)
      (m := (slot L c s).empty 0) (by omega)
    have hg' := producerOf_eq hX ht hprod he'
    subst hg'
    exact ⟨rfl, rfl, j, pc, rel, sc, hid, he, hab⟩

/-- A notification of consumer `b` to producer `a` on slot `s`'s empty barrier is of a commit of
`b`'s thread to the slot's empty barrier, notifying the producer's rank. -/
theorem notification_commit (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {c : Nat} {s : Fin 4} {a b : Fin 2} {x : Record Ref}
    (hx : x ∈ X.objects ((slot L c s).empty a)) (hn : (slot L c s).notification a b x = true) :
    ∃ jc pc sp, x.id = .async (consumerOf L X c s b, jc) (.tcNotify ⟨a.val, by omega⟩) ∧
      X.get (consumerOf L X c s b, jc) = some ⟨pc, .tc (.commit sp)⟩ ∧
      sp.mbar = (slot L c s).empty 0 ∧
      TcCommit.target sp ⟨a.val, by omega⟩ = some ((slot L c s).empty a) := by
  obtain ⟨i, rank, hid, hcons, hrank, -⟩ := notification_facts hn
  cases empty_src hX ht hx with
  | init _ _ hid' => rw [hid] at hid'; cases hid'
  | poll hid' => rw [hid] at hid'; cases hid'
  | arrive hid' => rw [hid] at hid'; cases hid'
  | copy hid' => rw [hid] at hid'; cases hid'
  | clc hid' => rw [hid] at hid'; cases hid'
  | @notify h k pc sp rank' dd hid' he htg ha' hσ hby hlead hrank' hcta hmb =>
    rw [hid] at hid'
    cases hid'
    simp only [consumerThread, decide_eq_true_eq] at hcons
    have hg := V5.Frame.lt_of_get hX he
    have hcb := ht.commit_budget (b := ⟨.input, s.val, false⟩) hg he hσ rfl htg s.isLt
    have hfull : (Bar.partner ⟨.input, s.val, false⟩).loc L (h / L.block) =
        (slot L c s).full 0 := by
      simp only [slot, Bar.partner, Bool.not_false, hcons.1]
    rw [hfull] at hcb
    obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X) (g := h) (k := k)
      (m := (slot L c s).full 0) (by omega)
    have hh := consumerOf_eq hX ht (by simpa [consumerThread] using hcons) he'
    have hr : rank = ⟨a.val, Nat.lt_of_lt_of_le a.isLt (by decide)⟩ := Fin.ext hrank
    rw [hr] at hid htg
    refine ⟨k, pc, sp, by rw [hid, ← hh], by rw [← hh]; exact he, ?_, ?_⟩
    · rw [hmb]; simp only [slot, hcons.1, Nat.add_zero, Fin.val_zero]
    · rw [htg]; simp only [slot, Bar.loc, hcta, hcons.1]

/-- An arrival on producer `a`'s empty barrier of slot `s` is a unit notification of consumer
`b`'s commit to the slot, after more successful full polls of `b`'s thread than its earlier
commits there. -/
theorem notify_consumer (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {c : Nat} {s : Fin 4} {a : Fin 2} {r : Record Ref}
    (hr : r ∈ X.objects ((slot L c s).empty a)) {n tx : Nat} (ha : r.action = .arrive n tx) :
    n = 1 ∧ tx = 0 ∧ ∃ (b : Fin 2) (j pc : Nat) (sp : TcCommit.Spec),
      r.id = .async (consumerOf L X c s b, j) (.tcNotify (PairTmaRing.rankOf a)) ∧
      X.get (consumerOf L X c s b, j) = some ⟨pc, .tc (.commit sp)⟩ ∧
      sp.mbar = (slot L c s).empty 0 ∧
      TcCommit.target sp (PairTmaRing.rankOf a) = some ((slot L c s).empty a) ∧
      ((X.tr (consumerOf L X c s b)).take j).countP (commitsTo ((slot L c s).empty 0)) + 1 ≤
        okPolls ((slot L c s).full 0) ((X.tr (consumerOf L X c s b)).take j) := by
  cases empty_src hX ht hr with
  | init ha' => rw [ha] at ha'; cases ha'
  | poll _ _ ha' => rw [ha] at ha'; cases ha'
  | arrive _ _ _ _ hby => exact absurd hby (by simp [Bar.arriveBy])
  | copy _ _ _ _ _ hby => exact absurd hby (by simp [Bar.copyBy])
  | clc _ _ _ _ _ hby => exact absurd hby (by simp [Bar.clcBy])
  | @notify g k pc sp rank d hid he htg ha' hσ hby hlead hrank hcta hmb =>
    rw [ha] at ha'
    simp only [Action.arrive.injEq] at ha'
    obtain ⟨rfl, rfl⟩ := ha'
    obtain ⟨mm, rfl⟩ := hby
    have hg := V5.Frame.lt_of_get hX he
    have hw := ht.role_warp hg (idx_le he) hσ
    simp only [roleWarp] at hw
    have ha2 := a.isLt
    let b : Fin 2 := ⟨g % L.block / 32 - 8, by omega⟩
    have hcons : consumerThread L c b g = true := by
      simp only [consumerThread, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      show g % L.block / 32 = 8 + (g % L.block / 32 - 8)
      omega
    have hcb := ht.commit_budget (b := ⟨.input, s.val, false⟩) hg he hσ rfl htg s.isLt
    have hfull : (Bar.partner ⟨.input, s.val, false⟩).loc L (g / L.block) =
        (slot L c s).full 0 := by
      simp only [slot, Bar.partner, Bool.not_false, Bar.loc, Loc.mk.injEq, and_true, true_and]
      omega
    rw [hfull] at hcb
    obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X) (g := g) (k := k)
      (m := (slot L c s).full 0) (by omega)
    have hgb := consumerOf_eq hX ht hcons he'
    have hrk : rank = PairTmaRing.rankOf a := Fin.ext (by simp only [PairTmaRing.rankOf]; omega)
    subst hrk
    have hmb' : sp.mbar = (slot L c s).empty 0 := by
      rw [hmb]; simp only [slot, Bar.loc, Fin.val_zero, Nat.add_zero, Loc.mk.injEq, and_true,
        true_and]; omega
    have htg' : TcCommit.target sp (PairTmaRing.rankOf a) = some ((slot L c s).empty a) := by
      rw [htg]; rfl
    rw [hmb'] at hcb
    rw [hgb] at hid he hcb
    exact ⟨rfl, rfl, b, k, pc, sp, hid, he, hmb', htg', hcb⟩

/-! ### The slot's hypotheses -/
/-- **The hypotheses of slot `s` of cluster `c`.** -/
theorem hyp (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (c : Nat) (s : Fin 4) : PairTmaRing.Hyp L kernel Prod X (pslot L X c s) where
  n_pos := Nat.zero_lt_succ _
  bytes_pos := Nat.zero_lt_succ _
  nc_pos := Nat.zero_lt_succ _
  tx_le := by rw [pslot_tx]; decide
  prod_inj _ _ h := producerOf_inj hpre h
  cons_inj _ _ h := consumerOf_inj hpre h
  full_src r hr := by
    cases full_src hX ht hr with
    | init ha => exact .init ha
    | poll hid he ha => exact .poll hid he ha
    | arrive _ _ ha =>
      obtain ⟨-, -, j, pc, rel, sc, hid, he, hb⟩ := arrival_producer hX ht hr ha
      rw [← pslot_tx L X c s] at he
      exact .arrive hid he (by rw [ha, pslot_tx]; rfl) hb
    | copy hid he hm ha => exact .copy hid he hm ha
    | notify _ _ _ _ _ hby => exact absurd hby (by simp [Bar.commitBy])
    | clc _ _ _ _ _ hby => exact absurd hby (by simp [Bar.clcBy])
  empty_src a r hr := by
    cases empty_src hX ht hr with
    | init ha => exact .init ha
    | poll hid he ha => exact .poll hid he ha
    | notify _ _ _ ha =>
      obtain ⟨-, -, b, j, pc, sp, hid, he, hm, htg, hb⟩ := notify_consumer hX ht hr ha
      exact .notify hid he hm htg ha hb
    | arrive _ _ _ _ hby => exact absurd hby (by simp [Bar.arriveBy])
    | copy _ _ _ _ _ hby => exact absurd hby (by simp [Bar.copyBy])
    | clc _ _ _ _ _ hby => exact absurd hby (by simp [Bar.clcBy])
  issue he hm := by
    obtain ⟨a, hg, -, hib⟩ := issue_producer hX ht he hm
    exact ⟨a, hg, hib⟩
  full_init r hr := by
    obtain ⟨r0, h0, hid0, ha0, hf0⟩ :=
      first_record hpre hX ht (b := ⟨.input, s.val, true⟩) s.isLt hr
    refine ⟨r0, h0, ha0, hf0, fun q hq ⟨n, ha⟩ => hX.record_eq hq (List.mem_of_getElem? h0) ?_⟩
    rw [(init_source hX ht (b := ⟨.input, s.val, true⟩) s.isLt hq ha).1, hid0]
  empty_init a r hr := by
    obtain ⟨r0, h0, hid0, ha0, hf0⟩ :=
      first_record hpre hX ht (b := ⟨.input, s.val, false⟩) s.isLt hr
    refine ⟨r0, h0, ha0, hf0, fun q hq ⟨n, ha⟩ => hX.record_eq hq (List.mem_of_getElem? h0) ?_⟩
    rw [(init_source hX ht (b := ⟨.input, s.val, false⟩) s.isLt hq ha).1, hid0]
  full_noInval := objects_noInval hX ht _
  empty_noInval _ := objects_noInval hX ht _
  full_parity he := by
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
    exact ht.poll_parity (b := ⟨.input, s.val, true⟩) (cta := 2 * c) (V5.Frame.lt_of_get hX he) he
      hσ rfl s.isLt
  empty_parity {a} _ _ _ _ _ _ he := by
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
    exact ht.poll_parity (b := ⟨.input, s.val, false⟩) (cta := 2 * c + a.val)
      (V5.Frame.lt_of_get hX he) he hσ rfl s.isLt
  spins := by
    intro w pc m q acq sc he
    obtain ⟨g, k⟩ := w
    exact ht.wait_spins (V5.Frame.lt_of_get hX he) he
  full_acq he := by
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
    exact (ht.sync_flags (V5.Frame.lt_of_get hX he) he hσ).1 _ _ _ _ _ rfl
  empty_acq he := by
    obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
    exact (ht.sync_flags (V5.Frame.lt_of_get hX he) he hσ).1 _ _ _ _ _ rfl
  cluster a b := by
    have h1 := producerOf_thread (X := X) hpre c s a
    have h2 := consumerOf_thread (X := X) hpre c s b
    simp only [producerThread, consumerThread, decide_eq_true_eq] at h1 h2
    simp only [pslot, clusterOfCta_eq hpre, h1.1, h2.1]
    omega
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The input ring's records are fault-free -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **Every record of the input ring's objects is fault-free.** -/
theorem fault_free (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {s : Fin 4} {m : Loc}
    (hm : m ∈ (slot L c s).objects) {r : Record Ref} (hr : r ∈ X.objects m) : r.fault = none := by
  refine PairTmaRing.fault_free hX (hyp hpre hX ht c s) ?_ hr
  rcases (slot L c s).objects_cases hm with ⟨k, rfl⟩ | ⟨a, rfl⟩
  · exact .inl (by rw [Subsingleton.elim k 0]; rfl)
  · exact .inr ⟨a, rfl⟩

/-- On producer `a`'s empty barrier, consumer `b`'s notifications are the slot's notification
selector's. -/
theorem notification_iff (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {s : Fin 4} {a b : Fin 2} {x : Record Ref}
    (hx : x ∈ X.objects ((slot L c s).empty a)) :
    (slot L c s).notification a b x = PairTmaRing.notifies (pslot L X c s) a b x := by
  have hcons := consumerOf_thread (X := X) hpre c s b
  cases hn : (slot L c s).notification a b x
  · cases hm : PairTmaRing.notifies (pslot L X c s) a b x
    · rfl
    · obtain ⟨jc, pc, sp, hid, -⟩ := PairTmaRing.notifies_commit (hyp hpre hX ht c s) hx hm
      have ha : x.action = .arrive 1 0 := by
        simp only [PairTmaRing.notifies, hid, decide_eq_true_eq] at hm
        exact hm.2.2
      simp only [slot, notification, hid, pslot, hcons, ha, Bool.true_and, and_true] at hn
      simp [PairTmaRing.rankOf] at hn
  · obtain ⟨jc, pc, sp, hid, -⟩ := notification_commit hX ht hx hn
    obtain ⟨-, -, -, -, -, ha⟩ := notification_facts hn
    simp only [PairTmaRing.notifies, hid, pslot, PairTmaRing.rankOf, ha, decide_true, and_true]
end InputRing

/-- The input ring's interface (`InputFacts`) holds in every execution with the thread facts. -/
theorem inputFacts {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    InputFacts L X :=
  ⟨fun hm _ hr => InputRing.fault_free hpre hX ht hm hr⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # An input ring slot's barriers at the end of an execution -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A thread of producer `a`'s selector that polls its empty barrier has the producer's
successful polls. -/
theorem producer_okPolls (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {s : Fin 4} {a : Fin 2} {g j : Nat} {e : Event}
    (hprod : producerThread L c a g = true) (he : X.get (g, j) = some e) {p : Nat}
    {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait ((slot L c s).empty a) p ok acq sc) :
    okPolls ((slot L c s).empty a) (X.tr g) =
      okPolls ((slot L c s).empty a) (X.tr (producerOf L X c s a)) := by
  by_cases hpos : 0 < okPolls ((slot L c s).empty a) (X.tr g)
  · obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X) (g := g)
      (k := (X.tr g).length) (m := (slot L c s).empty a) (by rw [List.take_length]; exact hpos)
    rw [← producerOf_eq hX ht hprod he']
  · by_cases hpos' : 0 < okPolls ((slot L c s).empty a) (X.tr (producerOf L X c s a))
    · obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X)
        (g := producerOf L X c s a) (k := (X.tr (producerOf L X c s a)).length)
        (m := (slot L c s).empty a) (by rw [List.take_length]; exact hpos')
      have := producer_unique hX ht (producerOf_thread hpre c s a) hprod he' he rfl hk
      rw [← this]
    · omega

/-- A thread of consumer `b`'s selector that polls the full barrier has the consumer's
successful polls. -/
theorem consumer_okPolls (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {s : Fin 4} {b : Fin 2} {g j : Nat} {e : Event}
    (hcons : consumerThread L c b g = true) (he : X.get (g, j) = some e) {p : Nat}
    {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait ((slot L c s).full 0) p ok acq sc) :
    okPolls ((slot L c s).full 0) (X.tr g) =
      okPolls ((slot L c s).full 0) (X.tr (consumerOf L X c s b)) := by
  by_cases hpos : 0 < okPolls ((slot L c s).full 0) (X.tr g)
  · obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X) (g := g)
      (k := (X.tr g).length) (m := (slot L c s).full 0) (by rw [List.take_length]; exact hpos)
    rw [← consumerOf_eq hX ht hcons he']
  · by_cases hpos' : 0 < okPolls ((slot L c s).full 0) (X.tr (consumerOf L X c s b))
    · obtain ⟨j', pc', p', acq', sc', -, he'⟩ := exists_okPoll (X := X)
        (g := consumerOf L X c s b) (k := (X.tr (consumerOf L X c s b)).length)
        (m := (slot L c s).full 0) (by rw [List.take_length]; exact hpos')
      have := consumer_unique hX ht (consumerOf_thread hpre c s b) hcons he' he rfl hk
      rw [← this]
    · omega
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # Who blocks a loader at an empty slot -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
theorem emptyLoc_eq_inputEmpty (L : Launch) (cta : Nat) (s : Fin 4) :
    emptyLoc L cta s = inputEmpty L cta s := by
  simp only [emptyLoc, inputEmpty, Bar.loc, Bar.off]
  congr 1
  omega

/-- A loader stopped at a failed poll of slot `s`'s empty barrier, with its own next poll's parity
`q` (`hparity`) that the barrier's phase does not make ready, is blocked by an MMA consumer whose
notifications to the barrier number its phase. -/
theorem slot_blocker (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g : Nat} (hg : g < L.threads) {l : Loader.D} {s : Fin 4} {q : Nat}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.loader l))))
    {pc : Nat} {m : Loc} {p : Nat} {acq : Bool} {sc : MbarScope}
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait m p false acq sc⟩)
    (hm : m = emptyLoc L (g / L.block) s)
    (hparity : q % 2 = (okPolls (emptyLoc L (g / L.block) s) (X.tr g) + 1) % 2) {before : State}
    (hstate : stateBefore (X.objects (emptyLoc L (g / L.block) s))
      (X.objects (emptyLoc L (g / L.block) s)).length = some before)
    (hpar : before.phase % 2 = q % 2) :
    before.phase + 1 = okPolls (emptyLoc L (g / L.block) s) (X.tr g) ∧
    ∃ b' : Fin 2, (X.objects (emptyLoc L (g / L.block) s)).countP
      (notification L (g / L.block / 2) ⟨g / L.block % 2, Nat.mod_lt _ (by decide)⟩ b') =
        before.phase := by
  have hblock := hpre.block
  set cta := g / L.block
  set c := cta / 2
  let a : Fin 2 := ⟨cta % 2, Nat.mod_lt _ (by decide)⟩
  have hE : (slot L c s).empty a = emptyLoc L cta s := by
    rw [emptyLoc_bar]
    simp only [slot, a]
    congr 1
    omega
  have hprod : producerThread L c a g = true :=
    loader_producer ht (le_refl _) hg hσ rfl
  have hgl : X.get (g, (X.tr g).length - 1) = some ⟨pc, .wait m p false acq sc⟩ := by
    change (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  have hN := producer_okPolls hpre hX ht hprod hgl (by rw [hm, hE])
  rw [← hE] at hstate hparity ⊢
  rw [hN] at hparity ⊢
  obtain ⟨hout, b', hb'⟩ := PairTmaRing.producer_blocker hX (hyp hpre hX ht c s) hstate
    (show before.phase % 2 = (okPolls ((slot L c s).empty a) (X.tr (producerOf L X c s a)) + 1) % 2
      by omega)
  refine ⟨hout, b', ?_⟩
  have hc : ∀ x ∈ X.objects ((slot L c s).empty a),
      notification L c a b' x = PairTmaRing.notifies (pslot L X c s) a b' x :=
    fun x hx => notification_iff hpre hX ht hx
  rw [List.countP_congr (fun x hx => by rw [hc x hx])]
  exact hb'

/-- A loader stopped at a failed poll of a slot's empty barrier whose phase is not ready for its
parity is blocked by an MMA consumer whose notifications to the barrier number its phase. -/
theorem loader_blocker (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g : Nat} (hg : g < L.threads) {l : Loader.D} {b : Fin 8}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.loader l))))
    (hs : l.site = .wait b)
    {pc : Nat} {m : Loc} {p : Nat} {acq : Bool} {sc : MbarScope}
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait m p false acq sc⟩) {before : State}
    (hstate : stateBefore (X.objects (emptyLoc L (g / L.block) (slotOf b)))
      (X.objects (emptyLoc L (g / L.block) (slotOf b))).length = some before)
    (hpar : before.phase % 2 = producerParity b % 2) :
    before.phase + 1 = okPolls (emptyLoc L (g / L.block) (slotOf b)) (X.tr g) ∧
    ∃ b' : Fin 2, (X.objects (emptyLoc L (g / L.block) (slotOf b))).countP
      (notification L (g / L.block / 2) ⟨g / L.block % 2, Nat.mod_lt _ (by decide)⟩ b') =
        before.phase := by
  obtain ⟨hm, hparity⟩ := ht.loader_wait hg hσ hs hlast
  exact slot_blocker hpre hX ht hg hσ hlast hm hparity hstate hpar

/-- A loader stopped at a failed poll of its tail drain of slot `i` (parity 1) whose phase is not
ready for it is blocked by an MMA consumer whose notifications to the barrier number its phase. The
loader's polls of the slot are even in number there (`hev`). -/
theorem drain_blocker (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g : Nat} (hg : g < L.threads) {l : Loader.D} {i : Fin 4}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.loader l))))
    (hs : l.site = .drain i)
    {pc : Nat} {m : Loc} {p : Nat} {acq : Bool} {sc : MbarScope}
    (hlast : (X.tr g).getLast? = some ⟨pc, .wait m p false acq sc⟩)
    (hm : m = emptyLoc L (g / L.block) i)
    {before : State}
    (hstate : stateBefore (X.objects (emptyLoc L (g / L.block) i))
      (X.objects (emptyLoc L (g / L.block) i)).length = some before)
    (hpar : before.phase % 2 = 1) :
    before.phase + 1 = okPolls (emptyLoc L (g / L.block) i) (X.tr g) ∧
    ∃ b' : Fin 2, (X.objects (emptyLoc L (g / L.block) i)).countP
      (notification L (g / L.block / 2) ⟨g / L.block % 2, Nat.mod_lt _ (by decide)⟩ b') =
        before.phase := by
  obtain ⟨hrk, -⟩ := ht.loader_rank hg hσ
  have hcount := ht.loader_site_count hg hσ
  rw [hs] at hcount
  simp only at hcount
  have hr : okPolls (emptyLoc L (g / L.block) i) (X.tr g) =
      (loaderCount L g (X.tr g) + 3 - i.val) / 4 := by
    rw [emptyLoc_eq_inputEmpty]
    exact hrk i
  have hi := i.isLt
  refine slot_blocker hpre hX ht hg hσ hlast hm (q := 1) ?_ hstate hpar
  rw [hr]
  omega

/-- **The input ring's blocked loader.** -/
theorem inputBlocked (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : InputBlocked L X :=
  fun _ _ _ _ _ _ _ _ _ hg hσ hs hlast hstate hpar =>
    loader_blocker hpre hX ht hg hσ hs hlast hstate hpar

/-- **The input ring's blocked draining loader.** -/
theorem drainBlocked (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : DrainBlocked L X :=
  fun _ _ _ _ _ _ _ _ _ hg hσ hs hlast hm hstate hpar =>
    drain_blocker hpre hX ht hg hσ hs hlast hm hstate hpar
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # Who blocks an MMA thread at a full wait -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain MBarrier AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The full object of a slot is the slot's full barrier in the leader CTA. -/
theorem slot_full_eq (L : Launch) (c : Nat) (s : Fin 4) :
    (slot L c s).full 0 = fullLoc L c s :=
  (fullLoc_bar L c s).symm

/-- The lane `0` of warp 11 of CTA `d` (for a CTA `d` of the grid). -/
theorem warp11_lane (hpre : Pre P L mem0) {d : Nat} (hd : d < L.grid) :
    d * L.block + 32 * 11 < L.threads ∧ (d * L.block + 32 * 11) / L.block = d ∧
      (d * L.block + 32 * 11) % L.block / 32 = 11 := by
  have hb := hpre.block
  unfold Launch.threads
  rw [hb]
  exact ⟨by omega, by omega, by omega⟩

/-- **The blocker of a full phase.** The full barrier of slot `s` in cluster `c`, in the phase
`before` it is in, is not complete at the end of the execution, and one of its blockers holds. -/
theorem full_blocked (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (c : Nat) (s : Fin 4) (hc : 2 * c < L.grid) {before : MBarrier.State}
    (hstate : MBarrier.stateBefore (X.objects (fullLoc L c s))
      (X.objects (fullLoc L c s)).length = some before) :
    (∃ i mapAddress s', X.TensorIssue i mapAddress s' ∧ s'.mbar = fullLoc L c s ∧
        ¬ ∃ obs, X.tensor i = some obs ∧ obs.effects.notified = true) ∨
    (∃ h, h < L.threads ∧ h / L.block / 2 = c ∧ h % L.block / 32 = 11 ∧
        (∃ j pc' mask inst, X.Elect (h, j) pc' mask inst (laneOf L h)) ∧
        (X.tr h).countP (issuesTo (fullLoc L c s)) < 3 * (before.phase + 1)) ∨
    (∃ h, h < L.threads ∧ h / L.block = 2 * c ∧ h % L.block / 32 = 11 ∧
        (∃ j pc' mask inst, X.Elect (h, j) pc' mask inst (laneOf L h)) ∧
        arrivals (fullLoc L c s) (X.tr h) < before.phase + 1) ∨
    (∃ h, h < L.threads ∧ h / L.block / 2 = c ∧ h % L.block / 32 = 11 ∧
        ∀ j pc' mask inst leader, ¬ X.Elect (h, j) pc' mask inst leader) := by
  have hblock := hpre.block
  have hgrid := hpre.grid
  have hF : (slot L c s).full 0 = fullLoc L c s := slot_full_eq L c s
  have hst' : stateBefore (X.objects ((slot L c s).full 0))
      (X.objects ((slot L c s).full 0)).length = some before := by rw [hF]; exact hstate
  have H := hyp hpre hX ht c s
  have hshort := PairTmaRing.full_short hX H hst'
  simp only [pslot, hF] at hshort
  rcases hshort with harr1 | ⟨harr0, hlt⟩
  swap
  · -- the phase's arrival is in, and its copies are not all complete
    by_cases hE1 : ∃ h, h < L.threads ∧ h / L.block = 2 * c + 1 ∧ h % L.block / 32 = 11 ∧
        ∃ j pc' mask inst, X.Elect (h, j) pc' mask inst (laneOf L h)
    · by_cases hE0 : ∃ h, h < L.threads ∧ h / L.block = 2 * c ∧ h % L.block / 32 = 11 ∧
          ∃ j pc' mask inst, X.Elect (h, j) pc' mask inst (laneOf L h)
      · obtain ⟨h0, hh0, hh0c, hh0w, hel0⟩ := hE0
        obtain ⟨h1, hh1, hh1c, hh1w, hel1⟩ := hE1
        by_cases hM : ∀ i mapAddress s', X.TensorIssue i mapAddress s' →
            s'.mbar = fullLoc L c s → ∃ r ∈ X.objects (fullLoc L c s), r.id =
              .async i (.notify .load)
        · -- every copy on the barrier is notified: the two loaders' copies are its completions
          have hne : h0 ≠ h1 := by
            intro e
            subst e
            omega
          have hsum := PairTmaRing.issues_le_completions hX H hne (fun i ma s' hT hmb => by
            simp only [pslot, hF] at hmb ⊢
            exact hM i ma s' hT hmb)
          simp only [pslot, hF] at hsum
          by_cases hc0 : (X.tr h0).countP (issuesTo (fullLoc L c s)) < 3 * (before.phase + 1)
          · exact Or.inr (Or.inl ⟨h0, hh0, by omega, hh0w, hel0, hc0⟩)
          · exact Or.inr (Or.inl ⟨h1, hh1, by omega, hh1w, hel1, by omega⟩)
        · -- a copy on the barrier is not notified
          push Not at hM
          obtain ⟨i, mapAddress, s', hT, hmb, hnr⟩ := hM
          exact Or.inl ⟨i, mapAddress, s', hT, hmb, PairTmaRing.unnotified hX hT hmb hnr⟩
      · -- no loader of CTA `2c` is elected: its warp-11 lane `0` has no election event
        obtain ⟨hl0, hd0, hw0⟩ := warp11_lane hpre (d := 2 * c) hc
        refine Or.inr (Or.inr (Or.inr ⟨2 * c * L.block + 32 * 11, hl0, ?_, hw0, ?_⟩))
        · rw [hd0]
          omega
        · intro j pc' mask inst leader hel
          obtain ⟨h', j', hh', ⟨⟨-, -, hdiv'⟩, hwarp'⟩, hE'⟩ := elected_of_elect hpre hX hel
          exact hE0 ⟨h', hh', by omega, by omega, j', pc', mask, inst, hE'⟩
    · -- no loader of CTA `2c + 1` is elected: its warp-11 lane `0` is not
      obtain ⟨hl1, hd1, hw1⟩ := warp11_lane hpre (d := 2 * c + 1) (by omega)
      refine Or.inr (Or.inr (Or.inr ⟨(2 * c + 1) * L.block + 32 * 11, hl1, ?_, hw1, ?_⟩))
      · rw [hd1]
        omega
      · intro j pc' mask inst leader hel
        obtain ⟨h', j', hh', ⟨⟨-, -, hdiv'⟩, hwarp'⟩, hE'⟩ := elected_of_elect hpre hX hel
        exact hE1 ⟨h', hh', by omega, by omega, j', pc', mask, inst, hE'⟩
  · -- the phase's arrival is pending: the leader CTA's loader has not arrived for it
    by_cases hE0 : ∃ h, h < L.threads ∧ h / L.block = 2 * c ∧ h % L.block / 32 = 11 ∧
        ∃ j pc' mask inst, X.Elect (h, j) pc' mask inst (laneOf L h)
    · obtain ⟨h, hh, hhc, hhw, hel⟩ := hE0
      refine Or.inr (Or.inr (Or.inl ⟨h, hh, hhc, hhw, hel, ?_⟩))
      have := PairTmaRing.arrivals_le_units hX H h
      simp only [pslot, hF] at this
      omega
    · obtain ⟨hl0, hd0, hw0⟩ := warp11_lane hpre (d := 2 * c) hc
      refine Or.inr (Or.inr (Or.inr ⟨2 * c * L.block + 32 * 11, hl0, ?_, hw0, ?_⟩))
      · rw [hd0]
        omega
      · intro j pc' mask inst leader hel
        obtain ⟨h', j', hh', ⟨⟨-, -, hdiv'⟩, hwarp'⟩, hE'⟩ := elected_of_elect hpre hX hel
        exact hE0 ⟨h', hh', by omega, by omega, j', pc', mask, inst, hE'⟩

/-- **The blocked MMA thread's phase is its successful polls of the full barrier.** The thread's
failed poll is its last event. The successful polls of its consumer on the full barrier are its own
(`consumer_unique`), so the consumer's count is the thread's successful polls. The phase is that
count or one more (the ring invariant), and the parities agree (`poll_parity`). -/
theorem phase_eq_polls (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g : Nat} {m : Mma.D} {s : Fin 4} {pc : Nat} {sc : MbarScope}
    {before : MBarrier.State} (hg : g < L.threads) (hlead : g / L.block % 2 = 0)
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.mma m))))
    (hlast : (X.tr g).getLast? =
      some ⟨pc, .wait (fullLoc L (g / L.block / 2) s) (m.fp % 2) false true sc⟩)
    (hstate : MBarrier.stateBefore (X.objects (fullLoc L (g / L.block / 2) s))
      (X.objects (fullLoc L (g / L.block / 2) s)).length = some before)
    (hpar : before.phase % 2 = m.fp % 2) :
    before.phase = okPolls (fullLoc L (g / L.block / 2) s) (X.tr g) := by
  have hblock := hpre.block
  obtain ⟨c, hc⟩ : ∃ c, g / L.block / 2 = c := ⟨_, rfl⟩
  rw [hc] at hlast hstate ⊢
  have hgc : g / L.block = 2 * c := by omega
  -- the failed poll is the last event of the thread
  obtain ⟨pre, hpre_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hk : X.get (g, pre.length) =
      some ⟨pc, .wait (fullLoc L c s) (m.fp % 2) false true sc⟩ := by
    show (X.tr g)[pre.length]? = _
    rw [hpre_eq]
    simp
  have htake : (X.tr g).take pre.length = pre := by
    rw [hpre_eq]
    exact List.take_left' rfl
  have hPe : okPolls (fullLoc L c s) (X.tr g) = okPolls (fullLoc L c s) pre := by
    rw [hpre_eq]
    apply okPolls_snoc_zero
    simp [okPoll, sourceWaitSuccess]
  obtain ⟨d, hσk⟩ : ∃ d, V5.Frame.stateAt (code L) X g pre.length = some (some d) := by
    obtain ⟨d', hσ'⟩ := V5.Frame.event_state ht.sound hX ht.tracked hk nofun
    exact ⟨d', hσ'⟩
  -- the failed poll's parity is the parity of the thread's successful polls
  have hpp := ht.poll_parity (b := ⟨.input, s.val, true⟩) (cta := 2 * c) (p := m.fp % 2)
    (ok := false) (acq := true) (sc := sc) hg hk hσk (by rw [fullLoc_bar])
    (by simp only [Bar.Valid, Ring.slots]; exact s.isLt)
  have hoff : (⟨.input, s.val, true⟩ : Bar).pollOffset = 0 := rfl
  rw [hoff, htake, ← fullLoc_bar] at hpp
  -- the thread is the consumer of its warp
  have hrole := ht.role_warp hg (le_refl _) hσ
  simp only [roleWarp] at hrole
  obtain ⟨-, hw89⟩ := hrole
  let b : Fin 2 := ⟨g % L.block / 32 - 8, by omega⟩
  have hcons : consumerThread L c b g = true := by
    simp only [consumerThread, decide_eq_true_eq]
    refine ⟨hgc, ?_⟩
    show g % L.block / 32 = 8 + (g % L.block / 32 - 8)
    omega
  have hN := consumer_okPolls hpre hX ht hcons hk (by rw [slot_full_eq])
  rw [slot_full_eq] at hN
  have hst' : stateBefore (X.objects ((slot L c s).full 0))
      (X.objects ((slot L c s).full 0)).length = some before := by rw [slot_full_eq]; exact hstate
  obtain ⟨h1, h2⟩ := PairTmaRing.full_final_phase hX (hyp hpre hX ht c s) b hst'
  simp only [pslot] at h1 h2
  rw [slot_full_eq, ← hN] at h1 h2
  omega

/-- **The input ring's blocked MMA thread at a full wait** (the export `InputFullBlocked`). -/
theorem inputFullBlocked (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : InputFullBlocked L X := by
  intro g m s pc sc before hg hlead hσ _ hlast hstate hpar
  have hblock := hpre.block
  have hgrid : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact this
  have hdiv : 2 * (g / L.block / 2) = g / L.block := by omega
  have hc : 2 * (g / L.block / 2) < L.grid := by omega
  refine ⟨phase_eq_polls hpre hX ht hg hlead hσ hlast hstate hpar, ?_⟩
  rcases full_blocked hpre hX ht (g / L.block / 2) s hc hstate with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨h', hh, hdh, hw, hel, harr⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨h', hh, hdh.trans hdiv, hw, hel, harr⟩))
  · exact Or.inr (Or.inr (Or.inr h))
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # A tensor load of the input ring is visible to the MMA reads that follow its phase's poll -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **A copy is observed by its production's poll.** The successful full poll of MMA thread
`b` with `n` earlier ones observes the completion of a tensor issue on the slot's full barrier of
production `n` (its loader's earlier issues there over three). -/
theorem copy_observed (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {s : Fin 4} {b : Fin 2} {g k pc al : Nat}
    {sp : TensorCopy.Spec} (he : X.get (g, k) = some ⟨pc, .tensorIssue al sp⟩)
    (hm : sp.mbar = (slot L c s).full 0) {j pcw p : Nat} {acq : Bool} {sc : MbarScope}
    (hew : X.get (consumerOf L X c s b, j) = some ⟨pcw, .wait ((slot L c s).full 0) p true acq sc⟩)
    (hj : okPolls ((slot L c s).full 0) ((X.tr (consumerOf L X c s b)).take j) =
      ((X.tr g).take k).countP (issuesTo ((slot L c s).full 0)) / 3) :
    AsyncObserved X (g, k) (.notify .load) (consumerOf L X c s b, j) true sc :=
  PairTmaRing.copy_observed hX (hyp hpre hX ht c s) he hm hew hj
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The tensor loads of an input ring slot -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- Two tensor issues on slot `s`'s full barrier by loaders of one CTA, with as many earlier issues
there, are one issue. -/
theorem issue_inj (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {c : Nat}
    {s : Fin 4} {g1 k1 pc1 a1 g2 k2 pc2 a2 : Nat} {sp1 sp2 : TensorCopy.Spec}
    (he1 : X.get (g1, k1) = some ⟨pc1, .tensorIssue a1 sp1⟩) (hm1 : sp1.mbar = (slot L c s).full 0)
    (he2 : X.get (g2, k2) = some ⟨pc2, .tensorIssue a2 sp2⟩) (hm2 : sp2.mbar = (slot L c s).full 0)
    (hcta : g1 / L.block = g2 / L.block)
    (hcnt : ((X.tr g1).take k1).countP (issuesTo ((slot L c s).full 0)) =
      ((X.tr g2).take k2).countP (issuesTo ((slot L c s).full 0))) : g1 = g2 ∧ k1 = k2 := by
  obtain ⟨-, -, hp1, hb1⟩ := issue_facts hX ht he1 hm1
  obtain ⟨-, -, hp2, hb2⟩ := issue_facts hX ht he2 hm2
  obtain ⟨j1, pw1, qw1, aw1, cw1, -, hw1⟩ := exists_okPoll (X := X) (g := g1) (k := k1)
    (m := (slot L c s).empty ⟨g1 / L.block % 2, Nat.mod_lt _ (by decide)⟩) (by omega)
  obtain ⟨j2, pw2, qw2, aw2, cw2, -, hw2⟩ := exists_okPoll (X := X) (g := g2) (k := k2)
    (m := (slot L c s).empty ⟨g2 / L.block % 2, Nat.mod_lt _ (by decide)⟩) (by omega)
  have hp2' : producerThread L c ⟨g1 / L.block % 2, Nat.mod_lt _ (by decide)⟩ g2 = true := by
    rw [hcta]; exact hp2
  have hw2' := hw2
  rw [show (⟨g2 / L.block % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
    ⟨g1 / L.block % 2, Nat.mod_lt _ (by decide)⟩ by rw [hcta]] at hw2'
  have hg : g1 = g2 := (producerOf_eq hX ht hp1 hw1).trans (producerOf_eq hX ht hp2' hw2').symm
  subst hg
  exact ⟨rfl, PairTmaRing.issue_index_unique he1 hm1 he2 hm2 hcnt⟩
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # A loader reuses a slot only after the MMA reads of its earlier productions -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **A loader's empty poll.** A successful poll of slot `s`'s empty barrier by producer `a`'s
thread, with `q + 1` earlier successful polls, has a fault-free record that observes the
barrier's phase `q`, with at least `q + 1` notifications of each MMA thread before it. -/
theorem producer_poll (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {s : Fin 4} {a : Fin 2} {gl jl pc p : Nat} {acq : Bool}
    {sc : MbarScope} (hprod : producerThread L c a gl = true)
    (hwl : X.get (gl, jl) = some ⟨pc, .wait ((slot L c s).empty a) p true acq sc⟩) {q : Nat}
    (hq : okPolls ((slot L c s).empty a) ((X.tr gl).take jl) = q + 1) :
    ∃ jr w, (X.objects ((slot L c s).empty a))[jr]? = some w ∧ w.id = .thread (gl, jl) ∧
      w.fault = none ∧ w.reply.waited = some true ∧
      observedAt (X.objects ((slot L c s).empty a)) jr = some q ∧
      ∀ b, q + 1 ≤ ((X.objects ((slot L c s).empty a)).take jr).countP
        ((slot L c s).notification a b) := by
  have hg := producerOf_eq hX ht hprod hwl
  subst hg
  obtain ⟨jr, w, hjr, hwid, hwf, hww, ho, hnot⟩ :=
    PairTmaRing.producer_poll hX (hyp hpre hX ht c s) hwl hq
  refine ⟨jr, w, hjr, hwid, hwf, hww, ho, fun b => ?_⟩
  rw [List.countP_congr (fun x hx => by
    rw [notification_iff hpre hX ht (List.mem_of_mem_take hx)])]
  exact hnot b
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The order of a tensor load and an MMA read of one slot -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace InputRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **A tensor load before an MMA read.** A tensor load of slot `s` of production `n` is ordered
before an MMA read, at a byte both cover, of an MMA thread of the slot that has polled the slot's
full barrier at least `n + 1` times before the read. -/
theorem copy_before_read (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {s : Fin 4} {b : Fin 2} {km : Nat}
    (hkm : km < (X.tr (consumerOf L X c s b)).length)
    {gl kl pcl al : Nat} {spl : TensorCopy.Spec}
    (hel : X.get (gl, kl) = some ⟨pcl, .tensorIssue al spl⟩) (hml : spl.mbar = (slot L c s).full 0)
    (hpolls : ((X.tr gl).take kl).countP (issuesTo ((slot L c s).full 0)) / 3 + 1 ≤
      okPolls ((slot L c s).full 0) ((X.tr (consumerOf L X c s b)).take km))
    {x y z : Nat} {l : Loc} {isB : Bool} {idx : Nat}
    (hca : AsyncCovers X (gl, kl) (.write (.load x y z)) l)
    (hcb : AsyncCovers X (consumerOf L X c s b, km) (.mmaRead isB idx) l) :
    AsyncBefore L X l ((gl, kl), .write (.load x y z))
      ((consumerOf L X c s b, km), .mmaRead isB idx) :=
  PairTmaRing.copy_before_read hX (hyp hpre hX ht c s) hkm hel hml hpolls hca hcb

/-- **An MMA read before a tensor load.** An MMA read of slot `s` is ordered before a tensor
load of the slot, at a byte both cover, when the MMA thread's commits to the slot's empty
barrier up to the read are two fewer than the loader's successful empty polls before the load. -/
theorem read_before_copy (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {s : Fin 4} {b : Fin 2} {km : Nat}
    (hR : X.TcAsync (consumerOf L X c s b, km))
    {gl kl pcl al : Nat} {spl : TensorCopy.Spec}
    (hel : X.get (gl, kl) = some ⟨pcl, .tensorIssue al spl⟩) (hml : spl.mbar = (slot L c s).full 0)
    (hcnt : ((X.tr (consumerOf L X c s b)).take (km + 1)).countP
        (commitsTo ((slot L c s).empty 0)) + 2 ≤
      okPolls ((slot L c s).empty ⟨gl / L.block % 2, Nat.mod_lt _ (by decide)⟩)
        ((X.tr gl).take kl))
    {x y z : Nat} {l : Loc} {isB : Bool} {idx : Nat}
    (hca : AsyncCovers X (consumerOf L X c s b, km) (.mmaRead isB idx) l)
    (hcb : AsyncCovers X (gl, kl) (.write (.load x y z)) l) :
    AsyncBefore L X l ((consumerOf L X c s b, km), .mmaRead isB idx)
      ((gl, kl), .write (.load x y z)) ∧
      ∃ w ws, AsyncObserved X (consumerOf L X c s b, km) .mmaDone w true ws := by
  obtain ⟨a, rfl, hcta, -⟩ := issue_producer hX ht hel hml
  have ha : (⟨producerOf L X c s a / L.block % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = a :=
    Fin.ext (by simp only; omega)
  rw [ha] at hcnt
  exact PairTmaRing.read_before_copy hX (hyp hpre hX ht c s) hR hel hcnt hca hcb
end InputRing
end
end PTX.Kernels.Fp16Gemm8192.Proof
