-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
import Lemmas.Hw.Step.WarpShfl
import Lemmas.Hw.Step.WarpLanes
import Lemmas.Hw.Step.WarpVote
import Lemmas.Protocol.CountNth

public section

/-! # The warp-uniform collective schedule (`Ref/TraceSched.lean`)

A lane's control machine gives the lane up when a shuffle returns something other than a 32-bit
word, which `ShflOk` allows only when the shuffle's source lane exited before it; a ballot's bit of
a lane that exited is unconstrained. Excluding both is a warp-uniformity fact: the lanes of a warp
make the same collectives before they exit.

This file reduces it, together with tracking, to **lane-local** facts about a closed-form schedule
`S : CollSched L` of every thread's warp collectives (shuffles and full-mask ballots, `isColl`):
`S.shfl g n` says whether thread `g`'s collective number `n` is a shuffle, `S.op g n` is its
operand (a shuffle), `S.pred g n` its predicate (a ballot), and `S.total g` the number of
collectives it makes before it exits; the kinds and the total are the same on the lanes of a warp.
The ledger `SchedLedger` asks, at a followed state of a thread whose earlier collectives received
the scheduled values (`RecvBefore`), that its collective is the scheduled one and that it exits
only after all of them. `sched` proves, by induction on the collective ordinal over all threads,
that every thread is followed, every collective receives the scheduled value (a shuffle its source
lane's operand, a ballot the lanes' predicates), and no source lane exits early (`NoShflExit`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Thread

noncomputable section

/-- Whether an event is a warp collective of the scheduler: a shuffle or a ballot. -/
@[expose] def isColl (e : Event) : Bool :=
  match e.kind with
  | .shfl .. | .vote .. => true
  | _ => false

/-- The collectives of thread `g` before its event `k`. -/
abbrev colls (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP isColl

/-- **A closed-form schedule of the threads' warp collectives**: whether each thread's collective
of each ordinal (the startup's three shuffles included) is a shuffle, the operand of a shuffle, the
predicate of a ballot, and the number of collectives each thread makes before it exits; the kinds
and the total are the same on the lanes of a warp. -/
structure CollSched (L : Launch) where
  shfl : Nat → Nat → Bool
  op : Nat → Nat → Value
  pred : Nat → Nat → Bool
  total : Nat → Nat
  warp : ∀ {g h}, SameWarp L g h → total g = total h ∧ shfl g = shfl h

/-- The ballot of the warp of `g` at collective ordinal `n`: bit `l` is lane `l`'s predicate. -/
@[expose] def CollSched.ballot {L : Launch} (S : CollSched L) (g n : Nat) : BitVec 32 :=
  (BitVec.ofBoolListLE ((List.range 32).map fun l => S.pred (g - laneOf L g + l) n)).setWidth 32

theorem CollSched.getLsbD_ballot {L : Launch} (S : CollSched L) (g n : Nat) {l : Nat}
    (hl : l < 32) : (S.ballot g n).getLsbD l = S.pred (g - laneOf L g + l) n := by
  rw [CollSched.ballot, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hl]

theorem CollSched.ballot_eq {L : Launch} (S : CollSched L) {g n : Nat} {b : BitVec 32}
    (h : ∀ l < 32, b.getLsbD l = S.pred (g - laneOf L g + l) n) : b = S.ballot g n :=
  BitVec.eq_of_getLsbD_eq fun l hl => by rw [h l hl, S.getLsbD_ballot g n hl]

/-- Thread `g`'s collectives before its event `k` received the scheduled values: a shuffle its
source lane's operand, a ballot the predicates of the lanes of the warp. -/
@[expose] def RecvBefore (L : Launch) (X : Execution) (S : CollSched L) (g k : Nat) : Prop :=
  ∀ i < k,
    (∀ pc md a b c r o, X.get (g, i) = some ⟨pc, .shfl md a b c r o⟩ →
      r = S.op (shflSrc L g md b c) (colls X g i)) ∧
    (∀ pc mask a bal, X.get (g, i) = some ⟨pc, .vote mask a bal⟩ →
      bal = S.ballot g (colls X g i))

/-- **The lane-local ledger of a collective schedule**: at a followed state of a launched thread
whose earlier collectives received the scheduled values, a shuffle is the scheduled one with a
32-bit operand, a ballot is the scheduled full-mask one, neither is past the thread's total, no
mode vote occurs, and an exit is after all the thread's collectives. -/
structure SchedLedger (p : Params) (L : Launch) (X : Execution) (S : CollSched L) : Prop where
  shfl : ∀ {g i} {σ : (ctl p L g).D} {pc md a b c r o}, g < L.threads →
    Frame.stateAt (ctl p L) X g i = some (some σ) → RecvBefore L X S g i →
    X.get (g, i) = some ⟨pc, .shfl md a b c r o⟩ →
    S.shfl g (colls X g i) = true ∧ a = S.op g (colls X g i) ∧ colls X g i < S.total g ∧
      ∃ x, a = .bits 32 x
  vote : ∀ {g i} {σ : (ctl p L g).D} {pc mask a bal}, g < L.threads →
    Frame.stateAt (ctl p L) X g i = some (some σ) → RecvBefore L X S g i →
    X.get (g, i) = some ⟨pc, .vote mask a bal⟩ →
    S.shfl g (colls X g i) = false ∧ mask = 2 ^ 32 - 1 ∧ a = S.pred g (colls X g i) ∧
      colls X g i < S.total g
  mode : ∀ {g i} {σ : (ctl p L g).D} {pc md mask a v}, g < L.threads →
    Frame.stateAt (ctl p L) X g i = some (some σ) → RecvBefore L X S g i →
    X.get (g, i) ≠ some ⟨pc, .voteMode md mask a v⟩
  exit : ∀ {g k} {σ : (ctl p L g).D} {pc}, g < L.threads →
    Frame.stateAt (ctl p L) X g k = some (some σ) → RecvBefore L X S g k →
    X.get (g, k) = some ⟨pc, .exit⟩ → S.total g ≤ colls X g k

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {S : CollSched L}

/-- Role `r`'s control machine gives a thread up at a followed state, whose earlier collectives
received their scheduled values, only on a shuffle result that is not a 32-bit word
(`Thread.KeepsAt` with the `RecvBefore` premise: a scan read's address comes from earlier
collectives). -/
@[expose] def KeepsAtR (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat)
    (r : Role) : Prop :=
  ∀ k (d : (roleCtl p L g r).D) e,
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨r, d⟩)) → RecvBefore L X S g k →
    X.get (g, k) = some e →
    (∀ pc md a b c recv ok, e = ⟨pc, .shfl md a b c recv ok⟩ → ∃ x, recv = .bits 32 x) →
    (roleCtl p L g r).next d e ≠ some none

/-- `Thread.KeepsAt` gives `KeepsAtR`. -/
theorem KeepsAt.keepsAtR {p : Params} {L : Launch} {X : Execution} {S : CollSched L} {g : Nat}
    {r : Role} (h : KeepsAt p L X g r) : KeepsAtR p L X S g r :=
  fun k d e hs _ he hw => h k d e hs he hw

/-- An event at a dead state is undefined behaviour. -/
private theorem live_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : Frame.stateAt (ctl p L) X g k ≠ some none) :
    ∃ σ, Frame.stateAt (ctl p L) X g k = some (some σ) := by
  rcases Frame.fired (ctlSound hp) hX he with ⟨σ, o, hσ, -⟩ | ⟨-, pc, f, rfl⟩
  · cases σ with
    | none => exact absurd hσ hk
    | some d => exact ⟨d, hσ⟩
  · exact absurd rfl (hub f)

/-! ### Counting the collectives by kind -/

/-- The collectives of one kind: shuffles (`true`) or full-mask votes (`false`, the count of
`MaskK voteClass`). -/
private def isK : Bool → Event → Bool
  | true, e => Execution.isShfl e
  | false, e => (voteClass e.kind).any (·.mask == 2 ^ 32 - 1)

/-- An event of the kind the schedule gives ordinal `n`, if a collective. -/
private def KOk (S : CollSched L) (h n : Nat) (e : Event) : Prop :=
  ∀ b, isK b e = (isColl e && (S.shfl h n == b))

private theorem count_eq {h k : Nat}
    (hk : ∀ i < k, ∀ e, X.get (h, i) = some e → KOk S h (colls X h i) e) (b : Bool) :
    ((X.tr h).take k).countP (isK b) =
      (List.range (colls X h k)).countP (fun j => S.shfl h j == b) := by
  induction k with
  | zero => simp [colls]
  | succ k ih =>
    have ih := ih fun i hi => hk i (by omega)
    rcases Nat.lt_or_ge k (X.tr h).length with hl | hl
    · obtain ⟨e, he⟩ := get_of_lt (X := X) hl
      have hK := hk k (by omega) e he b
      simp only [colls] at hK ⊢
      rw [countP_succ he, countP_succ he, ih, hK]
      cases hc : isColl e
      · simp
      · simp [List.range_succ, List.countP_append]
    · simp only [colls] at ih ⊢
      rw [List.take_of_length_le (show (X.tr h).length ≤ k + 1 by omega),
        ← List.take_of_length_le hl]
      exact ih

private theorem range_mono (f : Nat → Bool) {a c : Nat} (h : a ≤ c) :
    (List.range a).countP f ≤ (List.range c).countP f := by
  induction c with
  | zero => rw [Nat.le_zero.mp h]
  | succ c ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · have := ih (by omega)
      rw [List.range_succ, List.countP_append]
      omega
    · exact le_rfl

private theorem range_lt (f : Nat → Bool) (b : Bool) {a c : Nat} (hf : f a = b) (h : a < c) :
    (List.range a).countP (fun j => f j == b) < (List.range c).countP (fun j => f j == b) := by
  have h1 := range_mono (fun j => f j == b) (show a + 1 ≤ c by omega)
  rw [List.range_succ, List.countP_append] at h1
  simp [hf] at h1
  omega

private theorem kind_cases (e : Event) :
    (isColl e = false ∧ Execution.isShfl e = false ∧ voteClass e.kind = none) ∨
    (∃ md a b c r o, e.kind = .shfl md a b c r o) ∨ (∃ mask a bal, e.kind = .vote mask a bal) ∨
    (∃ md mask a v, e.kind = .voteMode md mask a v) := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp [isColl, Execution.isShfl, voteClass]

/-- A vote counts with its own mask (stated for any mask: no kernel evaluation of a literal). -/
private theorem any_vote (m : Nat) (a : Bool) (bal : BitVec 32) :
    (voteClass (Kind.vote m a bal)).any (·.mask == m) = true := by
  simp [voteClass]

private theorem isK_shfl (b : Bool) (pc : Nat) (md : ShflMode) (a : Value) (b' c : Nat)
    (r : Value) (o : Bool) : isK b ⟨pc, .shfl md a b' c r o⟩ = b := by
  cases b <;> rfl

private theorem isK_vote (b : Bool) (pc : Nat) (a : Bool) (bal : BitVec 32) :
    isK b ⟨pc, .vote (2 ^ 32 - 1) a bal⟩ = !b := by
  cases b
  · exact any_vote (2 ^ 32 - 1) a bal
  · rfl

/-- The kind of an event at a good position is the scheduled one. -/
private theorem kok (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : SchedLedger p L X S) {h i : Nat} (hh : h < L.threads)
    (hG : Frame.stateAt (ctl p L) X h i ≠ some none) (hr : RecvBefore L X S h i) {e : Event}
    (he : X.get (h, i) = some e) : KOk S h (colls X h i) e := by
  intro b
  rcases kind_cases e with ⟨h1, h2, h3⟩ | ⟨md, a, b', c, r, o, hk⟩ | ⟨mask, a, bal, hk⟩ |
      ⟨md, mask, a, v, hk⟩
  · rw [h1, Bool.false_and]
    cases b
    · show (voteClass e.kind).any _ = false
      rw [h3]; rfl
    · exact h2
  · obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    obtain ⟨σ, hσ⟩ := live_of hp hX he (fun f h => by cases h) hG
    rw [isK_shfl, (hS.shfl hh hσ hr he).1]
    cases b <;> rfl
  · obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    obtain ⟨σ, hσ⟩ := live_of hp hX he (fun f h => by cases h) hG
    obtain ⟨h1, rfl, -⟩ := hS.vote hh hσ hr he
    rw [isK_vote, h1]
    cases b <;> rfl
  · obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    obtain ⟨σ, hσ⟩ := live_of hp hX he (fun f h => by cases h) hG
    exact absurd he (hS.mode hh hσ hr)

/-! ### Matching the instances of a warp -/

/-- Thread `h` is followed before its event `k` and its earlier collectives received the
scheduled values. -/
private abbrev Good (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (h k : Nat) :
    Prop :=
  Frame.stateAt (ctl p L) X h k ≠ some none ∧ RecvBefore L X S h k

/-- Every launched thread is good before its events with at most `n` collectives before them. -/
private abbrev GoodUpTo (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (n : Nat) :
    Prop :=
  ∀ y j, y < L.threads → colls X y j ≤ n → Good p L X S y j

private theorem count_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : SchedLedger p L X S) {n : Nat} (hG : GoodUpTo p L X S n) {y k : Nat}
    (hy : y < L.threads) (hk : colls X y k ≤ n) (b : Bool) :
    ((X.tr y).take k).countP (isK b) =
      (List.range (colls X y k)).countP (fun j => S.shfl y j == b) :=
  count_eq (fun i hi _ he =>
    have hG' := hG y i hy ((countP_mono isColl (Nat.le_of_lt hi)).trans hk)
    kok hp hX hS hy hG'.1 hG'.2 he) b

/-- **A lane is not past the instance**: a position of lane `y` with at most the instance's count
of the instance's kind has at most the instance's collectives before it. -/
private theorem src_le (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : SchedLedger p L X S) {n : Nat} (hG : GoodUpTo p L X S n) {y j : Nat} {b : Bool}
    (hy : y < L.threads) (hf : S.shfl y n = b)
    (hj : ((X.tr y).take j).countP (isK b) ≤
      (List.range n).countP (fun i => S.shfl y i == b)) : colls X y j ≤ n := by
  by_contra hlt
  obtain ⟨j1, e1, hj1, hc1, hn1⟩ :=
    MbarRing.Slot.exists_nth_countP isColl (xs := (X.tr y).take j) (c := n)
      (by simp only [colls] at hlt; omega)
  have hlt1 : j1 < j := by
    have := (List.getElem?_eq_some_iff.mp hj1).1
    rw [List.length_take] at this
    exact (Nat.lt_min.mp this).1
  have he1 : X.get (y, j1) = some e1 := by
    change ((X.tr y).take j)[j1]? = some e1 at hj1
    rw [List.getElem?_take_of_lt hlt1] at hj1
    exact hj1
  rw [List.take_take, Nat.min_eq_left hlt1.le] at hn1
  change colls X y j1 = n at hn1
  have hG1 := hG y j1 hy hn1.le
  have hK := kok hp hX hS hy hG1.1 hG1.2 he1 b
  rw [hn1, hc1, hf] at hK
  have h1 := count_of hp hX hS hG hy hn1.le b
  rw [hn1] at h1
  have h2 := countP_succ (f := isK b) he1
  have h3 := countP_mono (X := X) (g := y) (isK b) (show j1 + 1 ≤ j by omega)
  simp at hK
  rw [hK] at h2
  simp at h2
  omega

/-- **A lane's collective of the instance**: a collective of lane `y` of the instance's kind and
count has exactly the instance's collectives before it. -/
private theorem src_eq (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : SchedLedger p L X S) {n : Nat} (hG : GoodUpTo p L X S n) {y j : Nat} {b : Bool}
    {e : Event} (hy : y < L.threads) (hf : S.shfl y n = b) (he : X.get (y, j) = some e)
    (hb : isK b e = true)
    (hj : ((X.tr y).take j).countP (isK b) =
      (List.range n).countP (fun i => S.shfl y i == b)) : colls X y j = n := by
  have hle := src_le hp hX hS hG hy hf hj.le
  have hGj := hG y j hy hle
  have hK := kok hp hX hS hy hGj.1 hGj.2 he b
  rw [hb] at hK
  have hfj : S.shfl y (colls X y j) = b := by
    cases hc : isColl e <;> rw [hc] at hK <;> simp at hK
    exact hK
  rw [count_of hp hX hS hG hy hle b] at hj
  rcases Nat.lt_or_eq_of_le hle with hlt | h
  · exact absurd hj (Nat.ne_of_lt (range_lt _ b hfj hlt))
  · exact h

/-- At a good collective of ordinal `n`, the count of its kind is the schedule's. -/
private theorem own_count (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : SchedLedger p L X S) {n : Nat} (hG : GoodUpTo p L X S n) {h k : Nat} {e : Event}
    {b : Bool} (hh : h < L.threads) (hc : colls X h k = n) (he : X.get (h, k) = some e)
    (hb : isK b e = true) :
    S.shfl h n = b ∧ ((X.tr h).take k).countP (isK b) =
      (List.range n).countP (fun i => S.shfl h i == b) := by
  have hGk := hG h k hh hc.le
  have hK := kok hp hX hS hh hGk.1 hGk.2 he b
  rw [hb, hc] at hK
  refine ⟨?_, by rw [count_of hp hX hS hG hh hc.le b, hc]⟩
  cases hc' : isColl e <;> rw [hc'] at hK <;> simp at hK
  exact hK

private theorem src_lane (hb : L.block % 32 = 0) {h : Nat} (hh : h < L.threads) (md : ShflMode)
    (b c : Nat) : SameWarp L h (shflSrc L h md b c) ∧ shflSrc L h md b c < L.threads :=
  have hw := (Step.sameWarp_lane hb hh
    (Step.shflSource_lt md (show laneOf L h < 32 from Nat.mod_lt _ (by decide)) b c)).1
  ⟨hw, hw.1.2.1⟩

/-- **The source lane of a good shuffle has not exited before the instance.** -/
private theorem src_no_exit (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : SchedLedger p L X S) {n : Nat} (hG : GoodUpTo p L X S n) {h k pc : Nat}
    {md : ShflMode} {a : Value} {b c : Nat} {r : Value} {o : Bool} (hh : h < L.threads)
    (hc : colls X h k = n) (he : X.get (h, k) = some ⟨pc, .shfl md a b c r o⟩) {ks pcs : Nat}
    (hex : X.get (shflSrc L h md b c, ks) = some ⟨pcs, .exit⟩)
    (hcs : ((X.tr (shflSrc L h md b c)).take ks).countP Execution.isShfl ≤
      ((X.tr h).take k).countP Execution.isShfl) : False := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨hw, hsg⟩ := src_lane hb hh md b c
  obtain ⟨hf, hcnt⟩ := own_count hp hX hS hG (b := true) hh hc he rfl
  have hwarp := S.warp hw
  rw [hwarp.2] at hf hcnt
  have hle := src_le hp hX hS hG (b := true) hsg hf (hcs.trans hcnt.le)
  have hGs := hG _ ks hsg hle
  obtain ⟨σs, hσs⟩ := live_of hp hX hex (fun f h => by cases h) hGs.1
  have h1 := hS.exit hsg hσs hGs.2 hex
  have hGh := hG h k hh hc.le
  obtain ⟨σ, hσ⟩ := live_of hp hX he (fun f h => by cases h) hGh.1
  have h2 := (hS.shfl hh hσ hGh.2 he).2.2.1
  rw [hc, hwarp.1] at h2
  omega

/-- **A good shuffle receives its source lane's scheduled 32-bit operand.** -/
private theorem shfl_recv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : SchedLedger p L X S) {n : Nat} (hG : GoodUpTo p L X S n) {h k pc : Nat}
    {md : ShflMode} {a : Value} {b c : Nat} {r : Value} {o : Bool} (hh : h < L.threads)
    (hc : colls X h k = n) (he : X.get (h, k) = some ⟨pc, .shfl md a b c r o⟩) :
    r = S.op (shflSrc L h md b c) n ∧ ∃ x, r = .bits 32 x := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  obtain ⟨hw, hsg⟩ := src_lane hb hh md b c
  have hK : X.ShflK (h, k) (((X.tr h).take k).countP Execution.isShfl) :=
    ⟨⟨_, _, _, _, _, _, _, he⟩, rfl⟩
  obtain ⟨-, hsrc⟩ := hX.shfl h k _ pc md a b c r o he hK
  rcases hsrc with ⟨j, pc', b', c', r', o', hKs, hes⟩ | ⟨ks, pcs, hex, hcs⟩
  · obtain ⟨hf, hcnt⟩ := own_count hp hX hS hG (b := true) hh hc he rfl
    have hwarp := S.warp hw
    rw [hwarp.2] at hf hcnt
    have hj := src_eq hp hX hS hG (b := true) hsg hf hes rfl (hKs.2.trans hcnt)
    have hGs := hG _ j hsg hj.le
    obtain ⟨σs, hσs⟩ := live_of hp hX hes (fun f h => by cases h) hGs.1
    obtain ⟨-, h1, -, h2⟩ := hS.shfl hsg hσs hGs.2 hes
    rw [hj] at h1
    exact ⟨h1, h2⟩
  · exact (src_no_exit hp hX hS hG hh hc he hex hcs).elim

/-- **A good ballot receives the scheduled predicates of the lanes of its warp.** -/
private theorem vote_recv (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hS : SchedLedger p L X S) {n : Nat} (hG : GoodUpTo p L X S n) {h k pc mask : Nat}
    {a : Bool} {bal : BitVec 32} (hh : h < L.threads) (hc : colls X h k = n)
    (he : X.get (h, k) = some ⟨pc, .vote mask a bal⟩) : bal = S.ballot h n := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  have hGh := hG h k hh hc.le
  obtain ⟨σ, hσ⟩ := live_of hp hX he (fun f h => by cases h) hGh.1
  obtain ⟨-, rfl, -⟩ := hS.vote hh hσ hGh.2 he
  obtain ⟨hf, hcnt⟩ := own_count hp hX hS hG (b := false) hh hc he (by rw [isK_vote]; rfl)
  set v := (List.range n).countP (fun i => S.shfl h i == false) with hv
  have hK : X.MaskK voteClass (h, k) (2 ^ 32 - 1) v :=
    ⟨⟨_, ⟨2 ^ 32 - 1, .ballot, a⟩, he, rfl, rfl⟩, hcnt⟩
  have lane : ∀ l < 32, ∃ j pc' a' b', X.get (h - laneOf L h + l, j) =
      some ⟨pc', .vote (2 ^ 32 - 1) a' b'⟩ ∧
      X.MaskK voteClass (h - laneOf L h + l, j) (2 ^ 32 - 1) v ∧
      a' = S.pred (h - laneOf L h + l) n := by
    intro l hl
    obtain ⟨hw, hll⟩ := Step.sameWarp_lane hb hh hl
    have hy : h - laneOf L h + l < L.threads := hw.1.2.1
    have hwarp := S.warp hw
    have hf' : S.shfl (h - laneOf L h + l) n = false := by rw [← hwarp.2]; exact hf
    have hcnt' : v = (List.range n).countP
        (fun i => S.shfl (h - laneOf L h + l) i == false) := by rw [hv, ← hwarp.2]
    have hbit : (2 ^ 32 - 1 : Nat).testBit (laneOf L (h - laneOf L h + l)) = true := by
      rw [hll, Nat.testBit_two_pow_sub_one]; simpa using hl
    by_cases hA : ∃ j, X.MaskK voteClass (h - laneOf L h + l, j) (2 ^ 32 - 1) v
    · obtain ⟨j, ⟨ev, q, hev, hq, hqm⟩, hcj⟩ := hA
      have hbv : isK false ev = true := by
        show (voteClass ev.kind).any (·.mask == 2 ^ 32 - 1) = true
        rw [hq, Option.any_some, hqm]
        exact beq_self_eq_true _
      have hj := src_eq hp hX hS hG (b := false) hy hf' hev hbv (hcj.trans hcnt')
      have hGj := hG _ j hy hj.le
      obtain ⟨pcv, kd⟩ := ev
      cases kd with
      | vote mask' a' b' =>
        obtain ⟨σs, hσs⟩ := live_of hp hX hev (fun f h => by cases h) hGj.1
        obtain ⟨-, rfl, h1, -⟩ := hS.vote hy hσs hGj.2 hev
        exact ⟨j, pcv, a', b', hev, ⟨⟨_, _, hev, hq, hqm⟩, hcj⟩, hj ▸ h1⟩
      | voteMode md mask' a' v' =>
        obtain ⟨σs, hσs⟩ := live_of hp hX hev (fun f h => by cases h) hGj.1
        exact absurd hev (hS.mode hy hσs hGj.2)
      | _ => simp [voteClass] at hq
    · exfalso
      obtain ⟨kx, pcx, hx⟩ := (Step.vote_lane_of_ready hX hK hw hbit).resolve_left hA
      have hvx : ((X.tr (h - laneOf L h + l)).take kx).countP (isK false) ≤ v := by
        by_contra hgt
        obtain ⟨j0, e0, hj0, hv0, hc0⟩ := MbarRing.Slot.exists_nth_countP (isK false)
          (xs := (X.tr (h - laneOf L h + l)).take kx) (c := v) (by omega)
        have hlt0 : j0 < kx := by
          have := (List.getElem?_eq_some_iff.mp hj0).1
          rw [List.length_take] at this
          exact (Nat.lt_min.mp this).1
        rw [List.take_take, Nat.min_eq_left hlt0.le] at hc0
        change ((X.tr _).take kx)[j0]? = some e0 at hj0
        rw [List.getElem?_take_of_lt hlt0] at hj0
        simp only [isK, Option.any_eq_true, beq_iff_eq] at hv0
        obtain ⟨q, hq, hqm⟩ := hv0
        exact hA ⟨j0, ⟨e0, q, hj0, hq, hqm⟩, hc0⟩
      have hle := src_le hp hX hS hG (b := false) hy hf' (hvx.trans hcnt'.le)
      have hGs := hG _ kx hy hle
      obtain ⟨σs, hσs⟩ := live_of hp hX hx (fun f h => by cases h) hGs.1
      have h1 := hS.exit hy hσs hGs.2 hx
      have h2 := (hS.vote hh hσ hGh.2 he).2.2.2
      rw [hc, hwarp.1] at h2
      omega
  choose j pc' a' b' hget hmk hP using lane
  let part : Nat → Option Bool := fun l => if hl : l < 32 then some (a' l hl) else none
  have hMI : MaskInstance L voteClass X h (2 ^ 32 - 1) v .ballot part := by
    intro l hl
    refine ⟨fun _ => .inl ⟨j l hl, pc' l hl, _, a' l hl, hget l hl, rfl, hmk l hl, by
      simp [part, hl]⟩, fun hb => ?_⟩
    rw [Nat.testBit_two_pow_sub_one] at hb
    simp at hb; omega
  refine S.ballot_eq fun l hl => ?_
  rw [(hX.vote h k v pc _ _ bal he hK part hMI l hl).1 (a' l hl) (by simp [part, hl])]
  exact hP l hl

/-! ### The induction -/

/-- **The collective schedule holds**: every thread is followed, every collective receives the
scheduled value, and no shuffle's source lane exits before it. -/
theorem sched (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (hK : ∀ g < L.threads, KeepsAtR p L X S g (Role.ofWarp (warp L g)))
    (hS : SchedLedger p L X S) :
    Frame.Tracked (ctl p L) X ∧ (∀ g < L.threads, ∀ k, RecvBefore L X S g k) ∧
      NoShflExit L X := by
  -- `Good h k` before every event with at most `n` collectives before it
  have main : ∀ n, GoodUpTo p L X S n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro h k hh
    induction k with
    | zero =>
      intro _
      refine ⟨by rw [Frame.stateAt_zero]; simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ihk =>
      intro hc
      have hc' : colls X h k ≤ n := (countP_mono isColl (Nat.le_succ k)).trans hc
      obtain ⟨hk, hrb⟩ := ihk hc'
      by_cases hl : k < (X.tr h).length
      swap
      · refine ⟨?_, fun i hi => ?_⟩
        · rw [Frame.stateAt_of_le (by omega)]
          rwa [Frame.stateAt_of_le (by omega)] at hk
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
          · exact hrb i h'
          · refine ⟨fun pc md a b c r o he => ?_, fun pc mask a bal he => ?_⟩ <;>
              exact absurd (List.getElem?_eq_some_iff.mp he).1 hl
      obtain ⟨e, he⟩ := get_of_lt (X := X) hl
      -- a collective at `k` has fewer than `n` collectives before it
      have hlt : isColl e = true → colls X h k < n := fun hce => by
        have := countP_succ he isColl
        simp only [colls] at hc hc' ⊢
        rw [hce] at this; simp at this; omega
      have hG : isColl e = true → GoodUpTo p L X S (colls X h k) := fun hce y j hy hj =>
        ihn _ (hlt hce) y j hy hj
      have hshfl : ∀ pc md a b c r o, e = ⟨pc, .shfl md a b c r o⟩ →
          r = S.op (shflSrc L h md b c) (colls X h k) ∧ ∃ x, r = .bits 32 x := by
        rintro pc md a b c r o rfl
        exact shfl_recv hp hX hS (hG rfl) hh rfl he
      have hrb' : RecvBefore L X S h (k + 1) := by
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
        · exact hrb i h'
        refine ⟨fun pc md a b c r o hei => ?_, fun pc mask a bal hei => ?_⟩
        · rw [he] at hei
          exact (hshfl pc md a b c r o (Option.some.inj hei)).1
        · rw [he] at hei
          cases Option.some.inj hei
          exact vote_recv hp hX hS (hG rfl) hh rfl he
      refine ⟨?_, hrb'⟩
      rw [Frame.stateAt_succ he]
      rcases hs : Frame.stateAt (ctl p L) X h k with _ | _ | σ
      · intro h; cases h
      · exact absurd hs hk
      simp only [Option.bind_some]
      change (ctl p L h).next σ e ≠ some none
      cases σ with
      | inl s =>
        have hR : ∀ j < 3, RecvOk X L h j := fun j hj => recvOk hp hX j hj h hh
        have hst := start_keeps hR (words hp hX hh hs) he
        intro hn
        change ((Startup.code p L h).next s e).map _ = _ at hn
        rcases hn' : (Startup.code p L h).next s e with _ | _ | s'
        · rw [hn'] at hn; cases hn
        · exact hst hn'
        · rw [hn'] at hn; cases hn
      | inr a =>
        obtain ⟨i, d⟩ := a
        have hi := no_stub hp hX hh hs
        subst hi
        intro hn
        rw [br_next_inr] at hn
        rcases hn' : (roleCtl p L h (Role.ofWarp (warp L h))).next d e with _ | _ | d'
        · rw [hn'] at hn; cases hn
        · exact hK h hh k d e hs hrb he
            (fun pc md a b c r o he' => (hshfl pc md a b c r o he').2) hn'
        · rw [hn'] at hn; cases hn
  refine ⟨fun g k hg => (main _ g k hg le_rfl).1, fun g hg k => (main _ g k hg le_rfl).2, ?_⟩
  -- no source lane exits early
  intro g i n pc md a b c r o hg he hK' ⟨ks, pcs, hex, hcs⟩
  have hG : GoodUpTo p L X S (colls X g i) := main _
  exact src_no_exit hp hX hS hG hg rfl he hex (hcs.trans hK'.2.ge)

/-! ### The ledger from the roles -/

/-- **A role's share of the ledger**: at its followed states. -/
structure RoleLedger (p : Params) (L : Launch) (X : Execution) (S : CollSched L) (g : Nat)
    (r : Role) : Prop where
  shfl : ∀ {i} {d : (roleCtl p L g r).D} {pc md a b c rr o},
    Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨r, d⟩)) → RecvBefore L X S g i →
    X.get (g, i) = some ⟨pc, .shfl md a b c rr o⟩ →
    S.shfl g (colls X g i) = true ∧ a = S.op g (colls X g i) ∧ colls X g i < S.total g ∧
      ∃ x, a = .bits 32 x
  vote : ∀ {i} {d : (roleCtl p L g r).D} {pc mask a bal},
    Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨r, d⟩)) → RecvBefore L X S g i →
    X.get (g, i) = some ⟨pc, .vote mask a bal⟩ →
    S.shfl g (colls X g i) = false ∧ mask = 2 ^ 32 - 1 ∧ a = S.pred g (colls X g i) ∧
      colls X g i < S.total g
  mode : ∀ {i} {d : (roleCtl p L g r).D} {pc md mask a v},
    Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨r, d⟩)) → RecvBefore L X S g i →
    X.get (g, i) ≠ some ⟨pc, .voteMode md mask a v⟩
  exit : ∀ {k} {d : (roleCtl p L g r).D} {pc},
    Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨r, d⟩)) → RecvBefore L X S g k →
    X.get (g, k) = some ⟨pc, .exit⟩ → S.total g ≤ colls X g k

/-- At a startup state, the collectives are the shuffles. -/
private theorem start_colls (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g : Nat} (hg : g < L.threads) :
    ∀ k, InStart p L X g k → colls X g k = ((X.tr g).take k).countP Execution.isShfl := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro ⟨s, hs⟩
    obtain ⟨s', hs'⟩ := inl_le (R := roleCtl p L) hs (Nat.le_succ k)
    have ih := ih ⟨s', hs'⟩
    rcases Nat.lt_or_ge k (X.tr g).length with hl | hl
    · obtain ⟨e, he⟩ := get_of_lt (X := X) hl
      simp only [colls] at ih ⊢
      rw [countP_succ he, countP_succ he, ih]
      obtain ⟨pc, kd⟩ := e
      cases kd with
      | vote mask a b =>
        exfalso
        rcases TraceStart.start_kind hp hX hg he (fun f h => by cases h) ⟨s', hs'⟩ with
          ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h
      | _ => simp [isColl, Execution.isShfl]
    · simp only [colls] at ih ⊢
      rw [List.take_of_length_le (show (X.tr g).length ≤ k + 1 by omega),
        ← List.take_of_length_le hl]
      exact ih

/-- The startup makes no ballot, mode vote or exit. -/
private theorem start_not (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    {g k : Nat} (hg : g < L.threads) {s : Startup.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inl s))) {e : Event}
    (he : X.get (g, k) = some e)
    (hk : (∃ mask a b, e.kind = .vote mask a b) ∨ (∃ md mask a v, e.kind = .voteMode md mask a v) ∨
      e.kind = .exit) : False := by
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f h
    rcases hk with ⟨_, _, _, h'⟩ | ⟨_, _, _, _, h'⟩ | h' <;> rw [h] at h' <;> cases h'
  rcases TraceStart.start_kind hp hX hg he hub ⟨s, hσ⟩ with
    ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
    rcases hk with ⟨_, _, _, h'⟩ | ⟨_, _, _, _, h'⟩ | h' <;> rw [h] at h' <;> cases h'

/-- **The ledger from the roles' shares**, when the schedule starts with the startup's three
shuffles. -/
theorem ledger_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (h0 : ∀ g j, j < 3 → S.shfl g j = true ∧ S.op g j = vOf L g j) (hT : ∀ g, 3 ≤ S.total g)
    (hr : ∀ g < L.threads, RoleLedger p L X S g (Role.ofWarp (warp L g))) :
    SchedLedger p L X S where
  shfl := by
    intro g i σ pc md a b c rr o hg hσ hrb he
    cases σ with
    | inl s =>
      have hE := start_ev hp hX he (fun f h => by cases h) hσ
      have hx := inl_exit (R := roleCtl p L) hσ
      obtain ⟨-, w2, -, w4⟩ := words hp hX hg hσ
      have hcl := start_colls hp hX hg i ⟨s, hσ⟩
      unfold Startup.Ev at hE
      cases hs : s.site with
      | sh j =>
        rw [hs] at hE
        have hc := w4 j hs
        rw [hcl, hc, (h0 g j j.isLt).2]
        refine ⟨(h0 g j j.isLt).1, ?_, by have := hT g; omega, ?_⟩
        · rcases j with ⟨_ | _ | _ | j, hj⟩
          · obtain ⟨r', o', h⟩ := hE; simp only [Kind.shfl.injEq] at h; rw [h.2.1]; rfl
          · obtain ⟨r', o', h⟩ := hE; simp only [Kind.shfl.injEq] at h; rw [h.2.1]; rfl
          · obtain ⟨r', o', h⟩ := hE; simp only [Kind.shfl.injEq] at h
            rw [h.2.1, w2 hs]; rfl
          · omega
        · rcases j with ⟨_ | _ | _ | j, hj⟩
          · obtain ⟨r', o', h⟩ := hE; simp only [Kind.shfl.injEq] at h; exact ⟨_, h.2.1⟩
          · obtain ⟨r', o', h⟩ := hE; simp only [Kind.shfl.injEq] at h; exact ⟨_, h.2.1⟩
          · obtain ⟨r', o', h⟩ := hE; simp only [Kind.shfl.injEq] at h; exact ⟨_, h.2.1⟩
          · omega
      | elect j =>
        rw [hs] at hE; rcases hE with ⟨_, _, -, h⟩ | ⟨_, h⟩ <;> cases h
      | init n => rw [hs] at hE; rcases hE with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
      | fence => rw [hs] at hE; cases hE
      | bar => rw [hs] at hE; cases hE
      | enter r => unfold exit at hx; rw [hs] at hx; cases hx
    | inr a =>
      obtain ⟨i', d⟩ := a
      have hi := no_stub hp hX hg hσ
      subst hi
      exact (hr g hg).shfl hσ hrb he
  vote := by
    intro g i σ pc mask a bal hg hσ hrb he
    cases σ with
    | inl s => exact (start_not hp hX hg hσ he (.inl ⟨_, _, _, rfl⟩)).elim
    | inr a =>
      obtain ⟨i', d⟩ := a
      have hi := no_stub hp hX hg hσ
      subst hi
      exact (hr g hg).vote hσ hrb he
  mode := by
    intro g i σ pc md mask a v hg hσ hrb he
    cases σ with
    | inl s => exact start_not hp hX hg hσ he (.inr (.inl ⟨_, _, _, _, rfl⟩))
    | inr a =>
      obtain ⟨i', d⟩ := a
      have hi := no_stub hp hX hg hσ
      subst hi
      exact (hr g hg).mode hσ hrb he
  exit := by
    intro g k σ pc hg hσ hrb he
    cases σ with
    | inl s => exact (start_not hp hX hg hσ he (.inr (.inr rfl))).elim
    | inr a =>
      obtain ⟨i', d⟩ := a
      have hi := no_stub hp hX hg hσ
      subst hi
      exact (hr g hg).exit hσ hrb he

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceSched
