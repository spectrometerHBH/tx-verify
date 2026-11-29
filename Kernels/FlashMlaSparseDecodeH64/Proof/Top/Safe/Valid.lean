-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.UbBefore
public import Lemmas.Tcgen05.TcFence
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Base
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.ValidSnoc
public import Lemmas.Order.OrderBaseCausality
public import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Inputs
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.ValidCore
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.MaskWord
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MustSeen
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.RowMaxPeer
public import Lemmas.Flow.ScalarOut
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Bar
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.W0Value
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.MmaResults
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.ResultFloat
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Shared.PExchange
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.VoteSeen
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.SldCol
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.SegEvent
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.PeerPairs
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TmemLoad
import Lemmas.Flow.MemTmpl
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.PeerStore
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.RowMaxRead
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscB
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.HasFin
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.FinLen
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Seen
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.PeerPlace
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.RowMaxCarry
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.BlockList
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.BlockLoad
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MstFin
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.PoVote
import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Result.ScoreWord
import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Result.RsOldAt
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.LdWait
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.StageOnce
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.OutGeom
import Kernels.FlashMlaSparseDecodeH64.Proof.Top.Result.LoWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.PeerPair

public section
-- Merged from TcSource.lean
/-! # An event in the tcgen05 order below another is no undefined behaviour

`tcStep_nonUb`: the source of a step of the tcgen05 order (`TcMma.TcStep`) is no undefined
behaviour. A source is before a later event of its lane (program order, a barrier arrival, a
barrier wait, an MMA's commit) or is an event of a kind that is none (an arrival, a store, a fence).
So the facts of the events below an event hold for each of them, whatever the kind of the event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow

variable {L : Launch} {m : Mem0} {X : Execution}

private theorem nu_succ (hX : Consistent L kernel Assumptions.all m X) {x j i : Nat} {e : Event}
    (he : X.get (x, j) = some e) (hi : j < i) (hl : i < (X.tr x).length) :
    ∀ f, e.kind ≠ .ub f := noUb_kind_of_lt hX he hi hl

private theorem nu_kind {a : EvId} {e : Event} {k : Kind} {pc : Nat}
    (he : X.get a = some e) (h : X.get a = some ⟨pc, k⟩) (hk : ∀ f, k ≠ .ub f) :
    ∀ f, e.kind ≠ .ub f := by
  rw [he] at h
  obtain rfl := Option.some.inj h
  exact hk

private theorem len_of {x j : Nat} {ev : Event} (h : X.get (x, j) = some ev) :
    j < (X.tr x).length := (List.getElem?_eq_some_iff.mp h).1

/-- The source of a step of the program order, a synchronization or a fence order. -/
private theorem step_nonUb (hX : Consistent L kernel Assumptions.all m X) {a b : EvId} {e : Event}
    (h : po X a b ∨ CtaBarSync L X a b ∨ MSync L X a b ∨ ClusterSync L X a b ∨
      WarpBarSync L X a b ∨ synchronizesWith L X a b ∨ FenceSync L X a b)
    (he : X.get a = some e) : ∀ f, e.kind ≠ .ub f := by
  obtain ⟨x, j⟩ := a
  rcases h with ⟨rfl, hj, hb, -⟩ | ⟨-, key, i, j', ⟨-, ⟨c, pc, mode, hg⟩, -⟩, -, hi, -⟩ |
    ⟨x', w, mm, rs, as, ⟨tx, c, pc, hg⟩, -, -, -, -, -, hx, hjx⟩ |
    ⟨-, i, j', -, hl, hi, -⟩ |
    ⟨i, j', ⟨-, mask, inst, ⟨pc, hg⟩, -⟩, hi, -⟩ | ⟨a', b', bs, cs, hw, -⟩ | hF
  · exact nu_succ hX he hj hb
  · exact nu_succ hX he hi (len_of hg)
  · obtain ⟨x1, x2⟩ := x'
    subst hx
    rcases Nat.lt_or_ge j x2 with h | h
    · exact nu_succ hX he h (len_of hg)
    · obtain rfl : j = x2 := by simp only at hjx; omega
      exact nu_kind he hg (fun _ h => by cases h)
  · exact nu_succ hX he hi hl
  · exact nu_succ hX he hi (len_of hg)
  · rcases hw with ⟨pc, hg⟩ | ⟨old, pc, hg⟩
    · exact nu_kind he hg (fun _ h => by cases h)
    · exact nu_kind he hg (fun _ h => by cases h)
  · rcases hF with ⟨w, r, a', b', bs, cs, se, sf, hw, -, -, hrel, -, -⟩ | ⟨⟨s, s', hs, -, -⟩, -⟩
    · rcases hrel with ⟨rfl, -⟩ | ⟨sem, ⟨pc, hg⟩, -, -, -⟩
      · rcases hw with ⟨pc, hg⟩ | ⟨old, pc, hg⟩
        · exact nu_kind he hg (fun _ h => by cases h)
        · exact nu_kind he hg (fun _ h => by cases h)
      · exact nu_kind he hg (fun _ h => by cases h)
    · obtain ⟨pc, hg⟩ := hs
      exact nu_kind he hg (fun _ h => by cases h)

/-- **The source of a step of the tcgen05 order is no undefined behaviour.** -/
theorem tcStep_nonUb (hX : Consistent L kernel Assumptions.all m X) {a b : EvId}
    (h : TcMma.TcStep L X a b) {e : Event} (he : X.get a = some e) : ∀ f, e.kind ≠ .ub f := by
  rcases h with hb | ⟨mm, tx, c, rel, rs, acq, ws, ⟨pc, hg⟩, -⟩ |
    ⟨acq, ws, ⟨n, mm, ⟨commit, s, rank, -, ⟨hc1, hc2, -, s', ⟨pc, hg⟩⟩, -⟩, -⟩, -⟩
  · induction hb using Relation.TransGen.head_induction_on with
    | single hs => exact step_nonUb hX hs he
    | head hs _ _ => exact step_nonUb hX hs he
  · exact nu_kind he hg (fun _ h => by cases h)
  · obtain ⟨x, j⟩ := a
    obtain ⟨cx, cj⟩ := commit
    simp only at hc1 hc2 hg
    subst hc1
    exact nu_succ hX he hc2 (len_of hg)

/-- **An event below another in the tcgen05 order is no undefined behaviour.** -/
theorem tcTrans_nonUb (hX : Consistent L kernel Assumptions.all m X) {a b : EvId}
    (h : Relation.TransGen (TcMma.TcStep L X) a b) {e : Event} (he : X.get a = some e) :
    ∀ f, e.kind ≠ .ub f := by
  induction h using Relation.TransGen.head_induction_on with
  | single hs => exact tcStep_nonUb hX hs he
  | head hs _ _ => exact tcStep_nonUb hX hs he

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from RunClass.lean
/-! # The elements of a vector access and the pcs that are not quiet

Facts of runs (`SameAccess`) used by the step of warpgroup 0's trace: the consecutive elements of a
run are consecutive accesses (`sameAccess_adj`), every event of a run has an access, and an
event that is not quiet is at one of the pcs a clause lemma handles (`w0Quiet_or`). -/

/-! # Validity through the end of a vector access

`W0Run P L X w`: for an event `w = (g, k)` of warpgroup 0 the lane's prefix is valid through
every element `m` of the vector access that starts at `k`. Its proof at `w` starts from the run
start `s` of `w` (`runStart`: the least `s` with `SameAccess (g, s) (g, k)`, or `k`), where the
program order gives the validity of the prefix before the run, and steps through the run
(`W0Run.of_step`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow MbarRow

noncomputable section

variable {P : Params} {L : Launch} {X : Execution}

theorem Acc.shift_shift (a b : Nat) (x : Acc) :
    Acc.shift a (Acc.shift b x) = Acc.shift (b + a) x := by
  simp only [Acc.shift, Loc.at, Nat.add_mul, Nat.add_assoc]

/-- **A prefix of a run is a run.** -/
theorem sameAccess_mid {g s j m : Nat} (h : SameAccess X (g, s) (g, m)) (h1 : s ≤ j)
    (h2 : j ≤ m) : SameAccess X (g, s) (g, j) := by
  obtain ⟨hf, hd⟩ := h
  have hs : ((X.get (g, s)).bind Event.acc).isSome := by
    have := hd (m - s) le_rfl
    rw [show s + (m - s) = m by omega] at this
    cases ha : (X.get (g, s)).bind Event.acc with
    | none => rw [ha] at this; simp [this] at hf
    | some a => simp
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨?_, fun d hd' => hd d (by simp only at hd' ⊢; omega)⟩
  have := hd (j - s) (by omega)
  rw [show s + (j - s) = j by omega, ha] at this
  simp [this]

/-- **Runs compose.** -/
theorem sameAccess_trans {g s k m : Nat} (h1 : SameAccess X (g, s) (g, k))
    (h2 : SameAccess X (g, k) (g, m)) (hsk : s ≤ k) (hkm : k ≤ m) :
    SameAccess X (g, s) (g, m) := by
  refine ⟨h2.1, fun d hd => ?_⟩
  simp only at hd ⊢
  by_cases hdk : d ≤ k - s
  · exact h1.2 d (by simpa using hdk)
  · have e1 := h1.2 (k - s) le_rfl
    have e2 := h2.2 (d - (k - s)) (by simp only; omega)
    simp only [show s + (k - s) = k by omega] at e1
    simp only [show k + (d - (k - s)) = s + d by omega] at e2
    rw [e2, e1]
    cases (X.get (g, s)).bind Event.acc <;> simp [Acc.shift_shift, show
      k - s + (d - (k - s)) = d by omega]

/-- **The run start of an event.** -/
theorem runStart (X : Execution) (g k : Nat) :
    ∃ s, s ≤ k ∧ (s = k ∨ SameAccess X (g, s) (g, k)) ∧
      ∀ j, j < s → ¬ SameAccess X (g, j) (g, k) := by
  classical
  have hex : ∃ s, s ≤ k ∧ (s = k ∨ SameAccess X (g, s) (g, k)) := ⟨k, le_rfl, Or.inl rfl⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hs => ?_⟩
  have hjk : j ≤ k := by have := (Nat.find_spec hex).1; omega
  exact Nat.find_min hex hj ⟨hjk, Or.inr hs⟩

/-- A run element is a memory access, unless the run is the single event. -/
@[expose]
def RunIn (X : Execution) (g s m j : Nat) : Prop :=
  s ≤ j ∧ j ≤ m ∧ (j = s ∨ SameAccess X (g, s) (g, j))

/-- **The claim `Q`**: the lane's prefix is valid through every element of the run at `w` that is
no undefined behaviour. -/
@[expose]
def W0Run (P : Params) (L : Launch) (X : Execution) (w : EvId) : Prop :=
  warp L w.1 < 4 → ∀ m, w.2 ≤ m → (m = w.2 ∨ SameAccess X w (w.1, m)) → NonUbAt X (w.1, m) →
    W0Valid P.scale ((X.tr w.1).take (m + 1))

theorem W0Run.valid {w : EvId} (h : W0Run P L X w) (hw : warp L w.1 < 4) (hn : NonUbAt X w) :
    W0Valid P.scale ((X.tr w.1).take (w.2 + 1)) := h hw w.2 le_rfl (Or.inl rfl) hn

/-- **The run step**: the prefix before the run and a step for each run element at `w` give
the claim at `w`. `hpre` is the validity of the prefix of the lane before the run start,
`hstep` the step of an element `j` of the run from `s` through `m`. -/
theorem W0Run.of_step {L : Launch} {m : Mem0}
    (hX : Consistent L kernel Assumptions.all m X) {g k : Nat} (hk : k < (X.tr g).length)
    (hpre : ∀ s, s ≤ k → (s = k ∨ SameAccess X (g, s) (g, k)) →
      (∀ j, j < s → ¬ SameAccess X (g, j) (g, k)) → W0Valid P.scale ((X.tr g).take s))
    (hstep : ∀ s m j, s ≤ k → (s = k ∨ SameAccess X (g, s) (g, k)) → k ≤ m →
      (m = k ∨ SameAccess X (g, k) (g, m)) → RunIn X g s m j → NonUbAt X (g, j) →
      W0Valid P.scale ((X.tr g).take j) → W0Valid P.scale ((X.tr g).take (j + 1))) :
    W0Run P L X (g, k) := by
  intro _ m hkm hm hnm
  have hml : m < (X.tr g).length := by
    rcases hm with rfl | hm
    · exact hk
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (Option.isSome_of_isSome_bind hm.1)
      exact (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨s, hsk, hs, hmin⟩ := runStart X g k
  have hsm : SameAccess X (g, s) (g, m) ∨ s = m := by
    rcases hm with rfl | hm
    · rcases hs with rfl | hs
      · exact Or.inr rfl
      · exact Or.inl hs
    · rcases hs with rfl | hs
      · exact Or.inl hm
      · exact Or.inl (sameAccess_trans hs hm hsk hkm)
  have hall : ∀ t, s ≤ t → t ≤ m → W0Valid P.scale ((X.tr g).take (t + 1)) := by
    intro t hst htm
    induction t, hst using Nat.le_induction with
    | base =>
      refine hstep s m s hsk hs hkm hm ⟨le_rfl, by omega, Or.inl rfl⟩ ?_ (hpre s hsk hs hmin)
      intro e he f
      rcases Nat.lt_or_ge s m with h | h
      · exact noUb_kind_of_lt hX he h hml f
      · obtain rfl : s = m := by omega
        exact hnm e he f
    | succ t hst ih =>
      have ht : W0Valid P.scale ((X.tr g).take (t + 1)) := ih (by omega)
      refine hstep s m (t + 1) hsk hs hkm hm ⟨by omega, htm, Or.inr ?_⟩ ?_ ht
      · rcases hsm with h | rfl
        · exact sameAccess_mid h (by omega) htm
        · omega
      · intro e he f
        rcases Nat.lt_or_ge (t + 1) m with h | h
        · exact noUb_kind_of_lt hX he h hml f
        · obtain rfl : t + 1 = m := by omega
          exact hnm e he f
  exact hall m (by omega) le_rfl

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow MbarRow

noncomputable section

variable {X : Execution}

/-- The first element of a run has an access. -/
theorem shift_zero_aux (x : Acc) : Acc.shift 0 x = x := by
  obtain ⟨⟨a, b⟩, sz, ac, rl, sc, el, rx⟩ := x
  simp [Acc.shift, Loc.at]

theorem sameAccess_first {g s m : Nat} (h : SameAccess X (g, s) (g, m)) (hsm : s ≤ m) :
    ((X.get (g, s)).bind Event.acc).isSome := by
  have := h.2 (m - s) (by simp only; omega)
  rw [show s + (m - s) = m by omega] at this
  cases ha : (X.get (g, s)).bind Event.acc with
  | none =>
    rw [ha] at this
    have h1 := h.1
    simp only [this, Option.map_none] at h1
    simp at h1
  | some a => simp

/-- Every event of a run has an access. -/
theorem sameAccess_acc {g s m j : Nat} (h : SameAccess X (g, s) (g, m)) (h1 : s ≤ j)
    (h2 : j ≤ m) : ((X.get (g, j)).bind Event.acc).isSome := by
  have hs := sameAccess_first h (by omega)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  have := h.2 (j - s) (by simp only; omega)
  rw [show s + (j - s) = j by omega, ha] at this
  simp only [Option.map_some] at this
  rw [this]; rfl

/-- **The elements of a run are consecutive accesses.** -/
theorem sameAccess_adj {g s m j : Nat} (h : SameAccess X (g, s) (g, m)) (h1 : s ≤ j)
    (h2 : j < m) : SameAccess X (g, j) (g, j + 1) := by
  have hs := sameAccess_first h (by omega)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  have e1 := h.2 (j - s) (by simp only; omega)
  have e2 := h.2 (j + 1 - s) (by simp only; omega)
  rw [show s + (j - s) = j by omega, ha] at e1
  rw [show s + (j + 1 - s) = j + 1 by omega, ha] at e2
  refine ⟨by simp [e2], fun d hd => ?_⟩
  simp only at hd ⊢
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · have hz : Acc.shift 0 = id := funext shift_zero_aux
    cases (X.get (g, j)) <;> simp [hz]
  · rw [e1, e2]
    simp only [Option.map_some, Option.some.injEq]
    rw [show j + 1 - s = (j - s) + 1 by omega]
    simp [Acc.shift_shift]

/-- The pcs at which a clause lemma of warpgroup 0's trace is needed. -/
theorem w0Quiet_or (f : Event) : W0Quiet f ∨ f.pc = 103 ∨ f.pc = 156 ∨ f.pc = 200 ∨
    f.pc = 1122 ∨ f.pc = 278 ∨ f.pc = 280 ∨ f.pc = 283 ∨ f.pc = 285 ∨ f.pc = 289 ∨
    f.pc = 572 ∨ f.pc = 578 ∨ f.pc = 1157 ∨ (∃ k0, k0 < 8 ∧ f.pc = 477 + 5 * k0) ∨
    f.pc ∈ w0OPcs := by
  by_cases h1 : f.pc = 103; · exact Or.inr (Or.inl h1)
  by_cases h2 : f.pc = 156; · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : f.pc = 200; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  by_cases h4 : f.pc = 1122; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  by_cases h5 : f.pc = 278; · simp [h5]
  by_cases h6 : f.pc = 280; · simp [h6]
  by_cases h7 : f.pc = 283; · simp [h7]
  by_cases h8 : f.pc = 285; · simp [h8]
  by_cases h9 : f.pc = 289; · simp [h9]
  by_cases h10 : f.pc = 572; · simp [h10]
  by_cases h11 : f.pc = 578; · simp [h11]
  by_cases h12 : f.pc = 1157; · simp [h12]
  by_cases h13 : ∃ k0, k0 < 8 ∧ f.pc = 477 + 5 * k0
  · simp [h13]
  by_cases h14 : f.pc ∈ w0OPcs
  · simp [h14]
  refine Or.inl ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨h12, h14⟩, ?_⟩
  · exact ⟨h4, h3⟩
  · exact ⟨h6, h7⟩
  · exact ⟨h5, h8⟩
  · exact h9
  · exact h10
  · exact h11
  · exact fun k hk hq => h13 ⟨k, hk, hq⟩
  · exact ⟨h1, h2⟩

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from VoteValid.lean
/-! # The vote keeps warpgroup 0's trace valid

At the vote (pc 578) the block in progress has read every word (`w0_block_seen`), and the words
are the valid block's (`W0Early` of the trace before it): each field that was read differs from its
default, so it is the valid block's. The exchange word's reading is the previous event's
(`hpm`, from the clause of the exchange load). The vote changes only its own result. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- The last load of a half among the block's events reads 32 words. -/
theorem w0Last_tc_len (hp : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hFw : Follow P L X) {pcs : List Nat} {seg : List Event} {K : Nat} (hal : LaneUbFree X g K)
    (hseg : ∀ ev ∈ seg, ∃ i, i < K ∧ X.get (g, i) = some ev)
    (hpcs : ∀ p ∈ pcs, p = 278 ∨ p = 280 ∨ p = 283 ∨ p = 285)
    (hex : ∃ ev ∈ seg, ev.pc ∈ pcs) :
    ∃ v, w0Last w0TcVals pcs seg = some v ∧ v.length = 32 := by
  obtain ⟨ev, hev, hpc⟩ := hex
  obtain ⟨i, hik, hi⟩ := hseg ev hev
  obtain ⟨a, vals, hk, -⟩ := wg0_sldKind hp hX hFw hi (hal.ne hik hi) (hpcs _ hpc)
  obtain ⟨v, hv⟩ := w0Last_some (f := w0TcVals) (seg := seg)
    ⟨ev, hev, hpc, by simp [w0TcVals, hk]⟩
  obtain ⟨ev', hev', hpc', hv'⟩ := w0Last_event hv
  obtain ⟨i', hik', hi'⟩ := hseg ev' hev'
  obtain ⟨a', vals', hk', -⟩ := wg0_sldKind hp hX hFw hi' (hal.ne hik' hi') (hpcs _ hpc')
  refine ⟨v, hv, ?_⟩
  have : w0TcVals ev' = some vals' := by simp [w0TcVals, hk']
  rw [this] at hv'
  obtain rfl := Option.some.inj hv'
  exact scoreLdLen hp hX hi' hk' (by simpa using hpcs _ hpc')

/-- The last mask word read of a block is a 32-bit word. -/
theorem w0Last_mask (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hw : warp L g < 4) {seg : List Event} {K : Nat} (hal : LaneUbFree X g K)
    (hseg : ∀ ev ∈ seg, ∃ i, i < K ∧ X.get (g, i) = some ev)
    (hex : ∃ ev ∈ seg, ev.pc = 289) :
    ∃ x : BitVec 64, w0Last w0RdVal [289] seg = some (.bits 32 x) := by
  have key : ∀ ev ∈ seg, ev.pc = 289 → ∃ x : BitVec 64, w0RdVal ev = some (.bits 32 x) := by
    intro ev hev hpc
    obtain ⟨i, hik, hi⟩ := hseg ev hev
    obtain ⟨a, bs, hk⟩ := wg0_vmKind hp hX hFw hi (hal.ne hik hi) hpc
    obtain ⟨pc, kd⟩ := ev
    simp only at hpc hk
    subst hpc hk
    obtain ⟨x, hx, -⟩ := valid_read_word hp hX hFw (hIn.mbar hp X hX hFw)
      (hIn.initRows hp X hX hFw) (hIn.bar0 hp X hX hFw) (hIn.coord hp X hX hFw)
      (hal.mono hik.le) hi
      ⟨hw, by norm_num, by norm_num⟩
    exact ⟨x, by simp [w0RdVal, hx]⟩
  obtain ⟨ev, hev, hpc⟩ := hex
  obtain ⟨x0, hx0⟩ := key ev hev hpc
  obtain ⟨v, hv⟩ := w0Last_some (f := w0RdVal) (pcs := [289]) (seg := seg)
    ⟨ev, hev, by simp [hpc], by simp [hx0]⟩
  obtain ⟨ev', hev', hpc', hv'⟩ := w0Last_event hv
  obtain ⟨x, hx⟩ := key ev' hev' (by simpa using hpc')
  rw [hx] at hv'
  exact ⟨x, by rw [hv, ← Option.some.inj hv']⟩

/-- **A complete peer pair is not the default**: the first element read is a value of eight
bytes, or the zero word. -/
theorem w0_peer_ne_default (hp : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k k0 : Nat}
    (hv : W0Valid P.scale ((X.tr g).take k)) (hk0 : k0 < 8)
    (hn2 : 2 ≤ ((w0Scan ((X.tr g).take k)).2.filter fun e =>
      e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length) (hal : LaneUbFree X g k) :
    (w0Words (w0Fin ((X.tr g).take k)).2).pw k0 ≠ (.pred false, .pred false) := by
  obtain ⟨j0, j1, x, y, a0, b0, a1, b1, hj0, hj1, hx, hy, -, -, hkx, hky, hpx, hpy, hw0, hw1,
    hpeer⟩ := w0_peer_events hp hX hFw hw hv hk0 (Nat.le_succ k) hn2 hal
  have hpw : (w0Words (w0Fin ((X.tr g).take k)).2).pw k0 =
      w0Peer (w0Fin ((X.tr g).take k)).2 k0 := by simp [w0Words, hk0]
  rw [hpw, hpeer]
  intro h
  have h1 := congrArg Prod.fst h
  simp only at h1
  obtain ⟨pc, kd⟩ := x
  simp only at hkx
  subst hkx
  have hlen : b0.length = 8 := by
    have := (hX.rf (.thread (g, j0)) a0 b0 (Or.inl ⟨pc, hx⟩)).1
    rw [this]; exact hw0.2
  simp only [w0A0] at h1
  cases hr : rebuild 3 b0 with
  | error f => simp [hr, Except.toOption] at h1
  | ok v =>
    have hb := PTX.Proof.rebuild_bytes_eq_length 3 b0 v hr
    rw [hlen] at hb
    simp only [hr, Except.toOption, Option.getD_some] at h1
    subst h1
    simp [Value.bytes] at hb

/-- **The block's words at the exchange store and at the vote agree with a valid block** on the
high half, the mask word and the peer pairs (they were read: `w0_block_seen`), and on the low
half and the exchange word where those were read (`W0Early`). -/
theorem w0_early_agree (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hw : warp L g < 4) {k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ u, e.kind ≠ .ub u) (hpc : e.pc = 566 ∨ e.pc = 578) (h : W0Valid P.scale
    ((X.tr g).take k)) :
    ∃ w' : W0Words, W0Ok P.scale w' ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).lo = [] ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).lo = w'.lo) ∧
      (w0Words (w0Fin ((X.tr g).take k)).2).hi = w'.hi ∧
      (w0Words (w0Fin ((X.tr g).take k)).2).mw = w'.mw ∧
      (∀ k0 < 8, (w0Words (w0Fin ((X.tr g).take k)).2).pw k0 = w'.pw k0) ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).pm = .pred false ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).pm = w'.pm) := by
  have hal := noUbBefore_of_get hX he
  obtain ⟨hlo, hhi, hmw, hpw⟩ := w0_block_seen hp hX hFw (LaneAlive.of_get hal he hub) hw he hpc h
  have hfs : (w0Scan ((X.tr g).take k)).2 = (w0Fin ((X.tr g).take k)).2 := (w0Fin_snd _).symm
  have hseg := w0_block_events X g k
  rw [hfs] at hlo hhi hmw
  obtain ⟨w', hw', e_lo, e_hi, e_mw, e_pw, e_pm⟩ : ∃ w' : W0Words, W0Ok P.scale w' ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).lo = [] ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).lo = w'.lo) ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).hi = [] ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).hi = w'.hi) ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).mw = .pred false ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).mw = w'.mw) ∧
      (∀ k0 < 8, (w0Words (w0Fin ((X.tr g).take k)).2).pw k0 = (.pred false, .pred false) ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).pw k0 = w'.pw k0) ∧
      ((w0Words (w0Fin ((X.tr g).take k)).2).pm = .pred false ∨
        (w0Words (w0Fin ((X.tr g).take k)).2).pm = w'.pm) := by
    rcases h.early with h0 | h1
    · obtain ⟨ev, hev, -⟩ := hlo
      rw [h0] at hev
      cases hev
    · exact h1
  refine ⟨w', hw', e_lo, ?_, ?_, fun k0 hk0 => ?_, e_pm⟩
  · refine e_hi.resolve_left fun h0 => ?_
    obtain ⟨v, hv, hl⟩ := w0Last_tc_len hp hX hFw hal hseg (pcs := [278, 285])
      (by intro p hp'; simp at hp'; omega)
      (by obtain ⟨ev, hev, hc⟩ := hhi; exact ⟨ev, hev, by simpa using hc⟩)
    simp only [w0Words, hv, Option.getD_some] at h0
    rw [h0] at hl
    cases hl
  · refine e_mw.resolve_left fun h0 => ?_
    obtain ⟨x, hx⟩ := w0Last_mask hp hIn hX hFw hw hal hseg hmw
    simp only [w0Words, hx, Option.getD_some] at h0
    cases h0
  · exact (e_pw k0 hk0).resolve_left (w0_peer_ne_default hp hX hFw hw h hk0 (hpw k0 hk0) hal)

/-- **The vote keeps the trace valid.** `hpm` is the exchange word's reading (the clause of the
event before the vote): it differs from the default. -/
theorem w0Valid_snoc_vote (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ u, e.kind ≠ .ub u)
    (hw : warp L g < 4) (hpc : e.pc = 578)
    (hpm : (w0Words (w0Fin ((X.tr g).take k)).2).pm ≠ .pred false)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  rw [trace_take_succ he]
  have hal := noUbBefore_of_get hX he
  obtain ⟨hlo, hhi, hmw, hpw⟩ := w0_block_seen hp hX hFw (LaneAlive.of_get hal he hub) hw he
    (Or.inr hpc) h
  have hfs : (w0Scan ((X.tr g).take k)).2 = (w0Fin ((X.tr g).take k)).2 := (w0Fin_snd _).symm
  have hseg := w0_block_events X g k
  rw [hfs] at hlo hhi hmw
  refine w0Core_vote hpc ?_ ?_ ?_ (fun k0 hk0 => w0_peer_ne_default hp hX hFw hw h hk0
    (hpw k0 hk0) hal) hpm h
  · obtain ⟨v, hv, hl⟩ := w0Last_tc_len hp hX hFw hal hseg (pcs := [280, 283])
      (by intro p hp'; simp at hp'; omega)
      (by obtain ⟨ev, hev, hc⟩ := hlo; exact ⟨ev, hev, by simpa using hc⟩)
    simp only [w0Words, hv, Option.getD_some]
    intro h0
    rw [h0] at hl
    cases hl
  · obtain ⟨v, hv, hl⟩ := w0Last_tc_len hp hX hFw hal hseg (pcs := [278, 285])
      (by intro p hp'; simp at hp'; omega)
      (by obtain ⟨ev, hev, hc⟩ := hhi; exact ⟨ev, hev, by simpa using hc⟩)
    simp only [w0Words, hv, Option.getD_some]
    intro h0
    rw [h0] at hl
    cases hl
  · obtain ⟨x, hx⟩ := w0Last_mask hp hIn hX hFw hw hal hseg hmw
    simp only [w0Words, hx, Option.getD_some]
    intro h0
    cases h0

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from PmValid.lean
/-! # The exchange load keeps warpgroup 0's trace valid

The exchange load at pc 572 reads the word the partner's store at pc 566 wrote (`rmax_read_bytes`
with the partner's valid prefixes below the load). That store's word depends only on the block's
high words, mask word and peer pairs, which the partner's block had read (`w0_block_seen`) and
which agree with a valid block (`w0_early_agree`), so it is a number or negative infinity
(`w0_mst_word`, `SK.ni`): the word keeps the block's words valid. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The word of a store at pc 566 is a scalar number or negative infinity**, from the validity
of the lane's prefix before the store. -/
theorem w0_mst_store (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hw : warp L g < 4) {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hpc : e.pc = 566)
    (h : W0Valid P.scale ((X.tr g).take k)) :
    ∀ a bs, e.kind = .wr a bs → ∃ v : Value, bs = v.toBytes ∧ Scal v ∧ SK.ni.Has v := by
  intro a bs hk
  obtain ⟨w', hw', -, eH, eM, eP, -⟩ := w0_early_agree hp hIn hX hFw hw he
    (fun _ h => by rw [hk] at h; cases h) (Or.inl hpc) h
  have hw'' : W0Ok P.scale { w' with pw := (w0Words (w0Fin ((X.tr g).take k)).2).pw } :=
    ⟨hw'.scale, hw'.hiLen, hw'.hi, hw'.loLen, hw'.lo, hw'.mask,
      fun j hj => by simpa only [eP j hj] using hw'.peer j hj, hw'.pm⟩
  obtain ⟨v, h1, h2, h4⟩ := w0_mst_word hp hX hFw hw he hpc h hw'' eH eM (fun _ => rfl)
    a bs hk
  exact ⟨v, h1, h2, h4⟩

/-- **The exchange load reads the partner's store at pc 566** (valid rows): with the partner's
valid prefixes below the load (`hbelow`), the load at pc 572 of lane `g` returns the word `v` the
partner's store at pc 566 after `2 r + 1` barrier-9 events wrote (`r` the blocks `g` has closed
before the load), a scalar number or negative infinity. -/
theorem w0_pm_peer_read (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨572, .rd a bs⟩)
    (hw : warp L g < 4) (hbelow : W0Below P L X (w0Partner L g) g k) :
    ∃ (j : Nat) (f : Event) (a' : Acc) (ws : List Byte) (v : Value),
      X.get (w0Partner L g, j) = some f ∧ f.pc = 566 ∧ f.kind = .wr a' ws ∧
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take k)).1.length + 1 ∧
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) ∧
      bs = ws.map some ∧ ws = v.toBytes ∧ Scal v ∧ SK.ni.Has v ∧ rebuild 3 bs = .ok v := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨-, hwh, hdiv, -⟩ := w0Partner_facts hp hw hg
  have hub : ∀ u, (⟨572, .rd a bs⟩ : Event).kind ≠ .ub u := fun _ h => by cases h
  have hcnt := w0_cnt_exch hp hX hFw hw he hub (Or.inl rfl)
  have hrR := w0_len_lt hp hX hFw hw he hub (Or.inr rfl)
  have hpl : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 1155 →
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) →
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take k)).1.length + 1 → False := by
    intro j f hf h1155 htc hcj
    have h1 := w0Fin_length_st hp hX hFw hwh hf (hbelow j f hf htc).2 (Or.inr h1155) hcj
    have h2 := w0_len_epi hp hX hFw hwh hf (hbelow j f hf htc).2 (Or.inl h1155)
    have h3 : blocksOf P L (w0Partner L g / L.block) = blocksOf P L (g / L.block) := by
      rw [hdiv]
    omega
  have hlen : ∀ j f a' ws, X.get (w0Partner L g, j) = some f → (f.pc = 566 ∨ f.pc = 1155) →
      f.kind = .wr a' ws → Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) →
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take k)).1.length + 1 → ws.length = 4 := by
    intro j f a' ws hf hfpc hk' htc hcj
    rcases hfpc with h566 | h1155
    · obtain ⟨v, h1, -, h3⟩ := w0_mst_store hp hIn hX hFw hwh hf h566
        (Wg0.W0Valid.take_le (hbelow j f hf htc).1 (Nat.le_succ j)) a' ws hk'
      rw [h1]
      simp [Value.toBytes, (SK.clean h3).1]
    · exact (hpl j f hf h1155 htc hcj).elim
  obtain ⟨j, f, a', ws, hf, hfpc, hk', hcj, htc, hbs⟩ := rmax_read_bytes hp hX hFw
    (hIn.bar hp X hX hFw) hw he (Or.inl rfl) hcnt hrR.le hbelow hlen
  have h566 : f.pc = 566 := hfpc.resolve_right fun h1155 => hpl j f hf h1155 htc hcj
  obtain ⟨v, hv1, hv2, hv3⟩ := w0_mst_store hp hIn hX hFw hwh hf h566
    (Wg0.W0Valid.take_le (hbelow j f hf htc).1 (Nat.le_succ j)) a' ws hk'
  refine ⟨j, f, a', ws, v, hf, h566, hk', hcj, htc, hbs, hv1, hv2, hv3, ?_⟩
  rw [hbs, hv1]
  exact rebuild_of_scal (by rw [(SK.clean hv3).1]; omega) hv2

/-- **The word of the exchange load** (valid rows): a clean finite number or negative infinity. -/
theorem w0_pay_pm (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨572, .rd a bs⟩)
    (hw : warp L g < 4) (hbelow : W0Below P L X (w0Partner L g) g k) :
    ∃ v, rebuild 3 bs = .ok v ∧ PTX.Flow.Clean v ∧ (W0Fin v ∨ v = w0NegInf) := by
  obtain ⟨j, f, a', ws, v, -, -, -, -, -, -, -, -, hv3, hrb⟩ :=
    w0_pm_peer_read hp hIn hX hFw he hw hbelow
  exact ⟨v, hrb, SK.clean hv3, (w0Ok_pm_of_has hv3).2⟩

/-- **The exchange load keeps the trace valid**: the new exchange word differs from the default. -/
theorem w0Valid_snoc_pm (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {a : Acc} {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨572, .rd a bs⟩)
    (hw : warp L g < 4) (hbelow : W0Below P L X (w0Partner L g) g k)
    (h : W0Valid P.scale ((X.tr g).take k)) :
    W0Valid P.scale ((X.tr g).take (k + 1)) ∧
      (w0Words (w0Fin ((X.tr g).take (k + 1))).2).pm ≠ .pred false := by
  obtain ⟨hb, -, -⟩ := w0_boundSeen hp hX hFw hw he (fun f hf => by cases hf)
    (by show 103 ≤ 572; omega) h
  rw [trace_take_succ he]
  exact w0Core_pm hp.scalePos rfl rfl hb (w0_pay_pm hp hIn hX hFw he hw hbelow) h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from PeCarry.lean
/-! # The two lanes of a pair carry the same maximum, from valid prefixes

`W0Under P L X g k`: every event of a lane of warps 0 to 3 below the event `(g, k)` in the tcgen05
order has a valid prefix of its lane through it. At the epilogue's row-sum load of lane `g`
(pc 1157) and the partner's row-sum store (pc 1155) that the load reads, the blocks the two
lanes finished fold to the same true maximum (`w0_carry_eq`): block `t` of each lane has the
exchange word of the other's block `t` (`w0_pm_link`, both ways). -/

/-! # A block's exchange word is the partner's maximum, from valid prefixes

Block `t` of lane `x`, closed within the first `Nx` events, read at its exchange load (pc 572)
the word the partner's store at pc 566 of its block `t` wrote (`w0_pm_peer_read`); the partner's
block `t`, closed within its first `Ny` events, has the words that store reads as the partner's
`w0Loc` (`w0_mst_value_fin`), and the block's `pm` word is the load's value. The proof uses the
prefixes `W0Valid` of the two lanes only (no complete execution), and the guard `W0Below` of the
partner's events below the load. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {x : Nat}

/-- **Block `t` of a lane and of its partner** (valid prefixes): the exchange word of the lane's
block `t` reads as the `w0Loc` of the partner's block `t`. -/
theorem w0_pm_link (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    (hw : warp L x < 4) {t Nx Ny : Nat} (hax : LaneUbFree X x Nx)
    (hay : LaneUbFree X (w0Partner L x) Ny) (hvx : W0Valid P.scale ((X.tr x).take Nx))
    (hvy : W0Valid P.scale ((X.tr (w0Partner L x)).take Ny))
    (htx : t < (w0Fin ((X.tr x).take Nx)).1.length)
    (hty : t < (w0Fin ((X.tr (w0Partner L x)).take Ny)).1.length)
    (hG : ∀ kt a bs, kt < Nx → X.get (x, kt) = some ⟨572, .rd a bs⟩ →
      W0Below P L X (w0Partner L x) x kt) :
    ∃ sx sy, (w0Fin ((X.tr x).take Nx)).1[t]? = some sx ∧
      (w0Fin ((X.tr (w0Partner L x)).take Ny)).1[t]? = some sy ∧
      w0FE (w0Words sx).pm = w0Loc P.scale (w0Words sy) := by
  have hno : ∀ k, k ≤ Nx → W0NoEarlyClose ((X.tr x).take k) := fun k hk =>
    w0_noEarly_pre hp hX hFw hw (hax.mono hk)
  obtain ⟨K, c, hKc, hKpc, hct⟩ := w0_close_idx (l := (X.tr x).take Nx) (t := t)
    (by rw [← w0Fin_length (hno Nx le_rfl)]; exact htx)
  have hKk : K < Nx := by
    have := (List.getElem?_eq_some_iff.mp hKc).1
    simp only [List.length_take] at this
    omega
  have hK : X.get (x, K) = some c := by
    rw [List.getElem?_take_of_lt hKk] at hKc
    exact hKc
  have hg := Frame.lt_of_get hX hK
  obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
  have hnoh : ∀ k, k ≤ Ny → W0NoEarlyClose ((X.tr (w0Partner L x)).take k) := fun k hk =>
    w0_noEarly_pre hp hX hFw hwh (hay.mono hk)
  have hlK : (w0Fin ((X.tr x).take K)).1.length = t := by
    rw [w0Fin_length (hno K hKk.le), ← hct, List.take_take, Nat.min_eq_left hKk.le]
  obtain ⟨kt, a, bs, hkK, hget, hcnt⟩ := w0_load_of_close hp hX hFw hw
    (hax.mono hKk.le) (NoUbBefore.ne hax hKk hK)
    (Wg0.W0Valid.take_le hvx hKk.le) hK hKpc
  rw [hlK] at hcnt
  have hlkt : (w0Fin ((X.tr x).take kt)).1.length = t :=
    w0Fin_length_exch hp hX hFw hw hget (NoUbBefore.ne hax (by omega) hget) (Or.inl rfl) hcnt
  obtain ⟨j, f, a', ws, v, hf, h566, hk', hcj, htcf, hbs, hv1, hv2, -, hrb⟩ :=
    w0_pm_peer_read hp hIn hX hFw hget hw (hG kt a bs (by omega) hget)
  rw [hlkt] at hcj
  have hlj := w0Fin_length_st hp hX hFw hwh hf (tcTrans_nonUb hX htcf hf) (Or.inl h566) hcj
  obtain ⟨K', c', hKc', hKpc', hct'⟩ := w0_close_idx
    (l := (X.tr (w0Partner L x)).take Ny) (t := t)
    (by rw [← w0Fin_length (hnoh Ny le_rfl)]; exact hty)
  have hKk' : K' < Ny := by
    have := (List.getElem?_eq_some_iff.mp hKc').1
    simp only [List.length_take] at this
    omega
  have hK' : X.get (w0Partner L x, K') = some c' := by
    rw [List.getElem?_take_of_lt hKk'] at hKc'
    exact hKc'
  have hlK' : (w0Fin ((X.tr (w0Partner L x)).take K')).1.length = t := by
    rw [w0Fin_length (hnoh K' hKk'.le), ← hct', List.take_take, Nat.min_eq_left hKk'.le]
  have hjK' : j < K' := by
    by_contra hnot
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hlt
    · rw [hf] at hK'
      cases hK'
      omega
    · exact w0_noClose_between (X := X) (g := w0Partner L x) (k := K') (K := j)
        (by rw [← w0Fin_length (w0_noEarly_pre hp hX hFw hwh (noUbBefore_of_get hX hf)),
          ← w0Fin_length (hnoh K' hKk'.le), hlj, hlK']) K' le_rfl hlt c' hK'
        hKpc'
  obtain ⟨K0, hjK0, hK0K', ⟨c0, hc0, hc0pc⟩, hsame, hval⟩ := w0_mst_value_fin hp hX hFw hwh
    (Wg0.W0Valid.take_le hvy (by omega : K' + 1 ≤ Ny)) hf h566 hK'
    (NoUbBefore.ne hay hKk' hK') hKpc' hjK'
  obtain ⟨v2, hv2b, hv2s, hRd⟩ := hval a' ws hk'
  have hblocky := w0Fin_block_of_close hp hX hFw hwh hc0 hc0pc (by omega : K0 < Ny) hay
  rw [hsame, hlj] at hblocky
  obtain ⟨K0x, hkK0x, hK0xK, ⟨c0x, hc0x, hc0xpc⟩, hfirst⟩ := w0_first_close hK hKpc hkK
  have hpm := w0_pm_fin hp hX hFw hw (Wg0.W0Valid.take_le hvx (by omega : K0x ≤ Nx)) hget
    rfl rfl hc0x hkK0x hfirst
  have hrd := w0_pm_rd (Wg0.W0Valid.take_le hvx (by omega : K0x + 1 ≤ Nx)) hc0x hc0xpc
  have hlx : (w0Fin ((X.tr x).take K0x)).1.length = t := by
    rw [w0Fin_length (hno K0x (by omega)), w0Closed_take_eq hkK0x.le (fun q hq1 hq2 ev hev => by
      rcases Nat.eq_or_lt_of_le hq1 with rfl | hq
      · rw [hget] at hev; cases hev; simp
      · exact hfirst q hq hq2 ev hev), ← w0Fin_length (hno kt (by omega))]
    exact hlkt
  have hblockx := w0Fin_block_of_close hp hX hFw hw hc0x hc0xpc (by omega : K0x < Nx) hax
  rw [hlx] at hblockx
  refine ⟨_, _, hblockx, hblocky, ?_⟩
  have hb4 : 0 < v2.bytes := by rw [hRd.1.1]; omega
  have hvv : v = v2 := by
    have h1 : rebuild 3 bs = .ok v2 := by
      rw [hbs, hv2b]
      exact rebuild_of_scal hb4 hv2s
    rw [hrb] at h1
    exact Except.ok.inj h1
  have hpmv : (w0Words (w0Fin ((X.tr x).take K0x)).2).pm = v2 := by
    rw [hpm, hrb, hvv]
    rfl
  rw [hpmv] at hrd ⊢
  exact rd_unique hrd hRd

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The events below an event are valid**: the induction hypothesis of the trace's proof. -/
@[expose]
def W0Under (P : Params) (L : Launch) (X : Execution) (g k : Nat) : Prop :=
  ∀ y j f, X.get (y, j) = some f → warp L y < 4 →
    Relation.TransGen (TcMma.TcStep L X) (y, j) (g, k) → W0Valid P.scale ((X.tr y).take (j + 1))

/-- **The maxima of two folds of blocks agree** when the exchange word of each block of the
first is the maximum of the second's block, and the other way. -/
theorem w0MxCarry_eq {sc : ℝ} {A B : List (List Event)} (hlen : A.length = B.length)
    (h1 : ∀ t < A.length, ∃ sa sb, A[t]? = some sa ∧ B[t]? = some sb ∧
      w0FE (w0Words sa).pm = w0Loc sc (w0Words sb))
    (h2 : ∀ t < A.length, ∃ sb sa, B[t]? = some sb ∧ A[t]? = some sa ∧
      w0FE (w0Words sb).pm = w0Loc sc (w0Words sa)) : w0MxCarry sc A = w0MxCarry sc B := by
  let term : List Event → EReal := fun seg =>
    max (w0Loc sc (w0Words seg)) (w0FE (w0Words seg).pm)
  have hfold : ∀ bs : List (List Event), w0MxCarry sc bs = (bs.map term).foldl max ⊥ := by
    intro bs
    unfold w0MxCarry
    rw [List.foldl_map]
  have hmap : A.map term = B.map term := by
    refine List.ext_getElem? fun t => ?_
    by_cases ht : t < A.length
    · obtain ⟨sa, sb, ha, hb, h3⟩ := h1 t ht
      obtain ⟨sb', sa', hb', ha', h3'⟩ := h2 t ht
      rw [hb] at hb'
      rw [ha] at ha'
      cases hb'
      cases ha'
      simp only [List.getElem?_map, ha, hb, Option.map_some, term]
      rw [h3, h3', max_comm]
    · have h1 : A[t]? = none := by rw [List.getElem?_eq_none_iff]; omega
      have h2 : B[t]? = none := by rw [List.getElem?_eq_none_iff]; omega
      simp [List.getElem?_map, h1, h2]
  rw [hfold, hfold, hmap]

/-- **The carried maxima of a lane and its partner agree** (valid prefixes): at the lane's
row-sum load (pc 1157) and the partner's row-sum store (pc 1155) that it reads, the blocks of the
two lanes fold to the same true maximum. -/
theorem w0_carry_eq (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k j : Nat} {a : Acc} {bs : List (Option Byte)} {f : Event} (hw : warp L g < 4)
    (he : X.get (g, k) = some ⟨1157, .rd a bs⟩) (hv : W0Valid P.scale ((X.tr g).take k))
    (hf : X.get (w0Partner L g, j) = some f) (hpc : f.pc = 1155)
    (htc : Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k))
    (hU : W0Under P L X g k) :
    w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1 =
      w0MxCarry P.scale (w0Fin ((X.tr (w0Partner L g)).take j)).1 := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨-, hwh, hdiv, -⟩ := w0Partner_facts hp hw hg
  have hpp := w0Partner_partner hp hw hg
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hjl : j < (X.tr (w0Partner L g)).length := (List.getElem?_eq_some_iff.mp hf).1
  have hlx := w0_len_epi hp hX hFw hw he (fun _ h => by cases h) (Or.inr rfl)
  have hly := w0_len_epi hp hX hFw hwh hf (tcTrans_nonUb hX htc hf) (Or.inl hpc)
  rw [hdiv] at hly
  have hvj : W0Valid P.scale ((X.tr (w0Partner L g)).take (j + 1)) := hU _ j f hf hwh htc
  have hvj' : W0Valid P.scale ((X.tr (w0Partner L g)).take j) :=
    Wg0.W0Valid.take_le hvj (Nat.le_succ j)
  refine w0MxCarry_eq (by rw [hlx, hly]) (fun t ht => ?_) (fun t ht => ?_)
  · refine w0_pm_link hp hIn hX hFw hw (noUbBefore_of_get hX he) (noUbBefore_of_get hX hf) hv hvj'
      ht (by omega) ?_
    intro kt a' bs' hkt hget j' e' hget' htc'
    exact ⟨hU _ j' e' hget' hwh (htc'.trans (w0_tc_572 hp hX hFw hw hget rfl
      (Wg0.W0Valid.take_le hv (by omega)) hkt hkl)),
      tcTrans_nonUb hX (htc'.trans (w0_tc_572 hp hX hFw hw hget rfl
        (Wg0.W0Valid.take_le hv (by omega)) hkt hkl)) hget'⟩
  · have key := w0_pm_link hp hIn hX hFw hwh (t := t) (Nx := j) (Ny := k) (noUbBefore_of_get hX hf)
      (by rw [hpp]; exact noUbBefore_of_get hX he) hvj'
      (by rw [hpp]; exact hv) (by omega) (by rw [hpp]; omega) (by
        intro kt a' bs' hkt hget j' e' hget' htc'
        rw [hpp] at hget' htc'
        have := hU g j' e' hget' hw (htc'.trans ((w0_tc_572 hp hX hFw hwh hget rfl
          (Wg0.W0Valid.take_le hvj (by omega)) hkt hjl).trans htc))
        rw [hpp]
        exact ⟨this, tcTrans_nonUb hX (htc'.trans ((w0_tc_572 hp hX hFw hwh hget rfl
          (Wg0.W0Valid.take_le hvj (by omega)) hkt hjl).trans htc)) hget'⟩)
    rw [hpp] at key
    obtain ⟨sx, sy, h1, h2, h3⟩ := key
    exact ⟨sx, sy, h1, h2, h3⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from PeValid.lean
/-! # The row-sum load keeps warpgroup 0's trace valid

The load at pc 1157 of lane `g` reads the word the partner's row-sum store at pc 1155 wrote
(`rmax_read_bytes`, with the partner's valid prefixes below the load): that word reads as
`w0ESum` of the partner's carried statistics (`w0_est_word`), which is nonnegative, and zero when
the lane's own true maximum is `-inf`, as the partner's carried maximum is the lane's
(`w0_carry_eq`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The word of the row-sum load** (valid rows): it reads as `p`, with `0 ≤ p`, and `p = 0`
while the lane's true maximum is `-inf`. -/
theorem w0_pe_payload (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {a : Acc} {bs : List (Option Byte)} (hw : warp L g < 4)
    (he : X.get (g, k) = some ⟨1157, .rd a bs⟩) (hv : W0Valid P.scale ((X.tr g).take k))
    (hU : W0Under P L X g k) :
    ∃ (v : Value) (p : ℝ), rebuild 3 bs = .ok v ∧ 0 ≤ p ∧ Rd v p ∧
      (w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1 = ⊥ → p = 0) := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨-, hwh, hdiv, -⟩ := w0Partner_facts hp hw hg
  have hub : ∀ u, (⟨1157, .rd a bs⟩ : Event).kind ≠ .ub u := fun _ h => by cases h
  have hcnt := w0_cnt_exch hp hX hFw hw he hub (Or.inr rfl)
  have hlx := w0_len_epi hp hX hFw hw he hub (Or.inr rfl)
  have hbelow : W0Below P L X (w0Partner L g) g k := fun j f hf htc =>
    ⟨hU _ j f hf hwh htc, tcTrans_nonUb hX htc hf⟩
  have hp566 : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 566 →
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) →
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take k)).1.length + 1 → False := by
    intro j f hf h566 htc hcj
    have h1 := w0Fin_length_st hp hX hFw hwh hf (tcTrans_nonUb hX htc hf) (Or.inl h566) hcj
    have h2 := w0_len_lt hp hX hFw hwh hf (tcTrans_nonUb hX htc hf) (Or.inl h566)
    rw [hdiv] at h2
    omega
  have hlen : ∀ j f a' ws, X.get (w0Partner L g, j) = some f → (f.pc = 566 ∨ f.pc = 1155) →
      f.kind = .wr a' ws → Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) →
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) =
        2 * (w0Fin ((X.tr g).take k)).1.length + 1 → ws.length = 4 := by
    intro j f a' ws hf hfpc hk' htc hcj
    rcases hfpc with h566 | h1155
    · exact (hp566 j f hf h566 htc hcj).elim
    · obtain ⟨v, h1, -, hRd⟩ := w0_est_word hp hX hFw hwh hf h1155
        (Wg0.W0Valid.take_le (hbelow j f hf htc).1 (Nat.le_succ j)) a' ws hk'
      rw [h1]
      simp [Value.toBytes, hRd.1.1]
  obtain ⟨j, f, a', ws, hf, hfpc, hk', hcj, htc, hbs⟩ := rmax_read_bytes hp hX hFw
    (hIn.bar hp X hX hFw) hw he (Or.inr rfl) hcnt hlx.le hbelow hlen
  have h1155 : f.pc = 1155 := hfpc.resolve_left fun h566 => hp566 j f hf h566 htc hcj
  obtain ⟨v, hv1, hv2, hRd⟩ := w0_est_word hp hX hFw hwh hf h1155
    (Wg0.W0Valid.take_le (hbelow j f hf htc).1 (Nat.le_succ j)) a' ws hk'
  have hcar := w0_carry_eq hp hIn hX hFw hw he hv hf h1155 htc hU
  refine ⟨v, _, ?_, ?_, hRd, fun hbot => ?_⟩
  · rw [hbs, hv1]
    exact rebuild_of_scal (by rw [hRd.1.1]; omega) hv2
  · unfold w0ESum
    split_ifs
    · exact le_rfl
    · exact w0Carry_nonneg _ _
  · have hb : w0MxCarry P.scale (w0Fin ((X.tr (w0Partner L g)).take j)).1 = ⊥ := hcar ▸ hbot
    simp [w0ESum, hb]

/-- **The row-sum load keeps the trace valid.** -/
theorem w0Valid_snoc_pe (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {a : Acc} {bs : List (Option Byte)} (hw : warp L g < 4)
    (he : X.get (g, k) = some ⟨1157, .rd a bs⟩) (hv : W0Valid P.scale ((X.tr g).take k))
    (hU : W0Under P L X g k) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  rw [trace_take_succ he]
  exact w0Core_pe hp.scalePos rfl rfl (w0_pe_payload hp hIn hX hFw hw he hv hU) hv

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from ScoreValid.lean
/-! # A score load keeps warpgroup 0's trace valid

The load at pc 278, 280, 283 or 285 reads 32 words of the QK chain's cells (`score_ld_word_at`,
from the Tensor Memory words of the events before it in the tcgen05 order): each reads as a
single-precision number, so the new half of the block's words is valid. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The words of a score load** (valid rows): 32 words that read as `f32` numbers, the high
half's clean and finite, the low half's score halves. -/
theorem w0_pay_score (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hw : warp L g < 4) (hpc : e.pc = 278 ∨ e.pc = 280 ∨ e.pc = 283 ∨ e.pc = 285)
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w) :
    ∃ vals, w0TcVals e = some vals ∧ vals.length = 32 ∧ ∀ c < 32,
      W0HiWord (vals.getD c (.pred false)) ∧ W0LoWord (vals.getD c (.pred false)) := by
  obtain ⟨a, vals, hk, -, -⟩ := wg0_sldKind hp hX hFw he hub hpc
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk
  subst hk
  obtain ⟨hc4, hc3⟩ := wg0_sldCol hp hX hFw he hpc
  have hlen : vals.length = 32 := scoreLdLen hp hX he rfl (by simp only [List.mem_cons]; omega)
  have hat : Wg0At L g pc := ⟨hw, by omega, by omega⟩
  refine ⟨vals, rfl, hlen, fun c hc => ?_⟩
  obtain ⟨-, -, ⟨x, hx⟩, -⟩ := score_ld_word_at hp hIn hX hFw hbelow he hat
    (by by_cases h1 : pc = 278 ∨ pc = 283
        · have := hc4 h1; omega
        · have := hc3 (by omega); omega)
    (j := c) (by omega)
  rw [List.getD_eq_getElem?_getD, hx]
  exact ⟨⟨clean_float x, x, by simp [valFloat]; rfl⟩, trivial⟩

/-- **A score load keeps the trace valid.** -/
theorem w0Valid_snoc_score (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {g k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hw : warp L g < 4)
    (hpc : e.pc = 278 ∨ e.pc = 280 ∨ e.pc = 283 ∨ e.pc = 285)
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  obtain ⟨vals, hv, hlen, hpay⟩ := w0_pay_score hp hIn hX hFw he hub hw hpc hbelow
  rw [trace_take_succ he]
  obtain ⟨hb, -, -⟩ := w0_boundSeen hp hX hFw hw he hub (by omega : 103 ≤ e.pc) h
  exact w0Core_score hp.scalePos hpc hv hb (fun _ => ⟨hlen, fun c hc => (hpay c hc).1⟩)
    (fun _ => ⟨hlen, fun c hc => (hpay c hc).2⟩) h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from OpcValid.lean
/-! # An accumulator load keeps warpgroup 0's trace valid

The load at a pc of `w0OPcs` (the rescale arm's and the epilogue's chunk loads) reads 64 words
that read as single-precision numbers (`rs_ld_word_at`, `old_ld_word_at`, from the words of the
events before the load in the tcgen05 order): the accumulator words of the block are valid. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}

/-- **The words of an accumulator load** (valid rows): 64 words that read as numbers. -/
theorem w0_pay_opc (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hw : warp L g < 4)
    (hpc : e.pc ∈ w0OPcs)
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (hEb : ∀ w, (w = (g, k) ∨ Relation.TransGen (TcMma.TcStep L X) w (g, k)) →
      MmaElemAt X w)
    :
    ∃ vals, w0TcVals e = some vals ∧ vals.length = 64 ∧
      ∃ O : Nat → ℝ, ∀ i < 64, Rd (vals.getD i (.pred false)) (O i) := by
  obtain ⟨a, vals, c, hk, ha, hpcc⟩ := wg0_opcKind_hub hp hX hFw he hub hpc
  have he0 := he
  obtain ⟨pc, kd⟩ := e
  simp only at hk hpc hpcc
  subst hk
  have hlen : vals.length = 64 := by
    rcases hpcc with h1 | h1
    · exact rsLdLen hp hX he0 rfl (by rw [h1]; fin_cases c <;> simp)
    · exact outLdLen hp hX he0 rfl (by rw [h1]; fin_cases c <;> simp)
  have hx : ∀ i < 64, ∃ x : ℝ, vals.getD i (.pred false) = .float .f32 x := by
    intro i hi
    have hil : i < vals.length := by omega
    rcases hpcc with h1 | h1
    · subst h1
      obtain ⟨r, h1r, hr⟩ := wg0_rldPlace hp hX hFw c he0 hw
      obtain ⟨-, x, hx, -⟩ := rs_ld_word_at hp hIn hX hFw hbelow hEb he0 hil h1r hr
      exact ⟨x, by rw [List.getD_eq_getElem?_getD, hx]; rfl⟩
    · obtain ⟨jw, p0, hjw, hpoll⟩ := wg0_old_poll hp hX hFw hw he0
        ⟨c.val, c.isLt, h1⟩ (by simp only [w0OPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
                                omega)
      obtain ⟨-, x, hx, -⟩ := old_ld_word_at hp hIn hX hFw hbelow hEb he0
        (by rw [ha]; have := c.isLt; omega) hil hjw hpoll
      exact ⟨x, by rw [List.getD_eq_getElem?_getD, hx]; rfl⟩
  have hx' : ∀ i, ∃ x : ℝ, i < 64 → vals.getD i (.pred false) = .float .f32 x := fun i => by
    by_cases hi : i < 64
    · obtain ⟨x, hxx⟩ := hx i hi
      exact ⟨x, fun _ => hxx⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose O hO using hx'
  exact ⟨vals, rfl, hlen, O, fun i hi => by rw [hO i hi]; exact rd_float_f32 _⟩

/-- **An accumulator load keeps the trace valid.** -/
theorem w0Valid_snoc_opc (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hw : warp L g < 4) (hpc : e.pc ∈ w0OPcs)
    (hbelow : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (hEb : ∀ w, (w = (g, k) ∨ Relation.TransGen (TcMma.TcStep L X) w (g, k)) →
      MmaElemAt X w)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  obtain ⟨vals, hv, hpay⟩ := w0_pay_opc hp hIn hX hFw he hub hw hpc hbelow hEb
  rw [trace_take_succ he]
  exact w0Core_opc hp.scalePos hpc hv hpay h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end

public section
-- Merged from PeerValid.lean
/-! # A peer read keeps warpgroup 0's trace valid

The read at pc `477 + 5 k0` is element 0 or 1 of the lane's slot (`w0_pld_el`). Element 0 leaves
the block's pair `k0` unchanged. Element 1 finishes it, and the pair is the partner's low words
at its peer store (`peer_pair_at`), which read as numbers (`lo_at_pst_at`) from the partner's
prefix before the store and the words of the events before the read in the tcgen05 order. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
open PTX PTX.Flow MbarRow

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The bar events before an access run are the same**: no event of `[a, b)` is a barrier. -/
theorem countP_bar_run {X : Execution} {g n a b : Nat} (hab : a ≤ b) (hb : b ≤ (X.tr g).length)
    (hacc : ∀ q, a ≤ q → q < b → ((X.get (g, q)).bind Event.acc).isSome) :
    ((X.tr g).take a).countP (Execution.isBarId n) =
      ((X.tr g).take b).countP (Execution.isBarId n) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    obtain ⟨ev, hev⟩ : ∃ ev, X.get (g, b) = some ev :=
      ⟨_, (List.getElem?_eq_getElem (by omega : b < (X.tr g).length) : (X.tr g)[b]? = _)⟩
    rw [ih (by omega) (fun q h1 h2 => hacc q h1 (by omega)), trace_take_succ hev,
      List.countP_append]
    have := hacc b hab (by omega)
    rw [hev] at this
    obtain ⟨pc, kd⟩ := ev
    cases kd <;> simp_all [Event.acc, Execution.isBarId]

/-- **The partner's low words at its peer stores below a read** (valid rows): not empty, finite. -/
theorem w0_peer_lo (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {g kb k0 : Nat}
    (hg : g < L.threads) (hw : warp L g < 4) (hk0 : k0 < 8)
    (hbelow : W0Below P L X (w0Partner L g) g kb)
    (hcl : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, kb) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w) :
    ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 →
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) →
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo ≠ [] ∧ ∀ c < 32, ∃ x : ℝ,
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD c (.pred false) =
        .float .f32 x := fun j f hf hfp htc => by
  obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
  obtain ⟨hne, -, hfl, -⟩ := lo_at_pst_at hp hIn hX hFw hwh
    (Wg0.W0Valid.take_le (hbelow j f hf htc).1 (Nat.le_succ j))
    (fun w e' hw' htc' => hcl w e' hw' (htc'.trans htc)) hk0 hf (tcTrans_nonUb hX htc hf) hfp
  exact ⟨hne, hfl⟩

/-- **The words of a peer read** (valid rows): the two halves of the 64-bit word read as finite
numbers. -/
theorem w0_pay_peer (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X) {g k k0 : Nat}
    {a : Acc} {bs : List (Option Byte)} (hw : warp L g < 4) (hk0 : k0 < 8)
    (he : X.get (g, k) = some ⟨477 + 5 * k0, .rd a bs⟩)
    (hbelow : W0Below P L X (w0Partner L g) g k)
    (hcl : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, k) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w) :
    ∃ v, rebuild 3 bs = .ok v ∧ W0Fin (splitValue 64 v).1 ∧ W0Fin (splitValue 64 v).2 := by
  obtain ⟨r, hr, -, hcnt⟩ := peer_cnt hp hX hFw hw hk0 he
  have hne := w0_peer_lo hp hIn hX hFw (Frame.lt_of_get hX he) hw hk0 hbelow hcl
  obtain ⟨j, f, el, hf, hfp, -, htc, hel, -, hval⟩ := peer_read_value hp hX hFw
    (hIn.bar hp X hX hFw) hw hk0 he hcnt (List.getElem?_eq_some_iff.mp he).1 hcnt hr hbelow
    (fun j f hf hfp htc => (hne j f hf hfp htc).1) (fun j f hf hfp htc => (hne j f hf hfp htc).2)
  obtain ⟨x0, h0⟩ := (hne j f hf hfp htc).2 (4 * k0 + 2 * el) (by omega)
  obtain ⟨x1, h1⟩ := (hne j f hf hfp htc).2 (4 * k0 + 2 * el + 1) (by omega)
  rw [h0, h1] at hval
  simp only [w0RdVal, Option.some.injEq] at hval
  cases hrb : rebuild 3 bs with
  | error f => simp [hrb, Except.toOption] at hval
  | ok v =>
    simp only [hrb, Except.toOption, Option.getD_some] at hval
    subst hval
    exact ⟨_, rfl, ⟨x0, by simp [valFloat]; rfl⟩, ⟨x1, by simp [valFloat]; rfl⟩⟩

/-- **A peer read keeps the trace valid**: `hbelow` is the partner's valid prefixes before the
base event `(g, kb)` of the read's vector access in the tcgen05 order, `hcl` the words of the
Tensor Memory below it; between the read and the base only memory accesses occur. -/
theorem w0Valid_snoc_peer (hp : Pre P L mem0) (hIn : Top.Inputs P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hFw : Follow P L X)
    {g k kb : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hw : warp L g < 4) {k0 : Nat}
    (hk0 : k0 < 8) (hpc : e.pc = 477 + 5 * k0) (hkbl : kb < (X.tr g).length)
    (hbtw : ∀ q, min k kb ≤ q → q ≤ max k kb → ((X.get (g, q)).bind Event.acc).isSome)
    (hbelow : W0Below P L X (w0Partner L g) g kb)
    (hcl : ∀ w e', X.get w = some e' → Relation.TransGen (TcMma.TcStep L X) w (g, kb) →
      TmRace.TmClaim L X w ∧ TmRace.RfClaim L X w)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  have he0 := he
  rw [trace_take_succ he]
  obtain ⟨a, bs, el, hk, hel, hws, hpar⟩ := w0_peer_el hp hX hFw hw h hk0 he hub hpc
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk
  subst hk
  have hr : (w0RdVal ⟨pc, .rd a bs⟩).isSome := by simp [w0RdVal]
  have hc : (⟨pc, .rd a bs⟩ : Event).pc ≠ w0ArrSPc ∧ (⟨pc, .rd a bs⟩ : Event).pc ≠ w0ArrLPc := by
    show pc ≠ w0ArrSPc ∧ pc ≠ w0ArrLPc
    simp only [w0ArrSPc, w0ArrLPc]; omega
  obtain ⟨hb, -, -⟩ := w0_boundSeen hp hX hFw hw he (fun f hf => by cases hf)
    (by simp only; omega) h
  have hfs : (w0Fin ((X.tr g).take k)).2 = (w0Scan ((X.tr g).take k)).2 := w0Fin_snd _
  refine w0Core_peer hp.scalePos hk0 hpc hb ?_ h
  rw [hfs]
  have hel' : el = 0 ∨ el = 1 := by omega
  rcases hel' with rfl | rfl
  · exact Or.inl (w0Peer_snoc_first hpc hr hpar)
  · refine Or.inr ?_
    have he1 : X.get (g, k) = some ⟨477 + 5 * k0, .rd a bs⟩ := by rw [← hpc]; exact he0
    have hg := Frame.lt_of_get hX he0
    obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
    obtain ⟨r, -, hr1, hcnt⟩ := peer_cnt hp hX hFw hw hk0 he1
    have hkb : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he0).1
    have hsp := trace_take_succ he0
    have hcl' : w0Closed ((X.tr g).take (k + 1)) = w0Closed ((X.tr g).take k) := by
      rw [hsp]
      simp only [w0Closed, List.countP_append, List.countP_cons, List.countP_nil]
      have : ¬ pc = w0ArrSPc := hc.1
      simp [this]
    have hsc : (w0Scan ((X.tr g).take (k + 1))).2 =
        (w0Scan ((X.tr g).take k)).2 ++ [⟨pc, .rd a bs⟩] := by
      rw [hsp, w0Scan_snoc_quiet hc]
    have hn2 : 2 ≤ ((w0Scan ((X.tr g).take (k + 1))).2.filter fun e =>
        e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length := by
      rw [hsc, List.filter_append]
      simp only [List.length_append]
      have h2 : ([(⟨pc, .rd a bs⟩ : Event)].filter fun e =>
          e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length = 1 := by
        simp [hpc, w0RdVal]
      rw [h2]
      omega
    have hnb : ((X.tr g).take kb).countP (Execution.isBarId (10 + warp L g % 2)) =
        w0Closed ((X.tr g).take (k + 1)) + 1 := by
      have hbase : ((X.tr g).take k).countP (Execution.isBarId (10 + warp L g % 2)) =
          w0Closed ((X.tr g).take (k + 1)) + 1 := by rw [hcnt, hcl', hr1]
      rw [← hbase]
      rcases le_total k kb with hle | hle
      · exact (countP_bar_run hle hkbl.le (fun q h1 h2 => hbtw q (by omega) (by omega))).symm
      · exact countP_bar_run hle hkb.le (fun q h1 h2 => hbtw q (by omega) (by omega))
    have hne := w0_peer_lo hp hIn hX hFw hg hw hk0 hbelow hcl
    obtain ⟨j, f, hf, hfp, htc, -, hpeer⟩ := peer_pair_at hp hX hFw (hIn.bar hp X hX hFw) hw
      h hk0 le_rfl hkbl hn2 (LaneUbFree.succ (noUbBefore_of_get hX he0) he0 hub) hnb hbelow
      (fun j f hf hfp htc => (hne j f hf hfp htc).1)
      (fun j f hf hfp htc => (hne j f hf hfp htc).2)
    have hfin : (w0Fin ((X.tr g).take (k + 1))).2 = (w0Scan ((X.tr g).take k)).2 ++
        [⟨pc, .rd a bs⟩] := by rw [w0Fin_snd, hsc]
    rw [hfin] at hpeer
    rw [hpeer]
    obtain ⟨-, hfl⟩ := hne j f hf hfp htc
    have hfin' : ∀ c < 32, W0Fin ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD c
        (.pred false)) := fun c hc => by
      obtain ⟨x, hx⟩ := hfl c hc
      rw [hx]
      exact ⟨x, by simp [valFloat]; rfl⟩
    exact ⟨hfin' _ (by omega), hfin' _ (by omega), hfin' _ (by omega), hfin' _ (by omega)⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Top
end
