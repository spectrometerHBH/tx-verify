-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsCorrMma
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftAccept
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftRegs
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWarps
public import Kernels.FlashAttn4Fwd.Proof.Ref.Follow
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStoreTrace
public import Kernels.FlashAttn4Fwd.Proof.Support

public section

-- (merged from Ref.FactsSchedCorrBlk)
/-! # The blocks of a correction warp's warp-collective `tcgen05` events

An item of `n` trips has `V = 2 (n - 1)` votes. A correction thread's warp-collective
`tcgen05` events come in blocks: block `r < V` of item `i` is the rescale after vote `V i + r`,
twenty-five events when that vote's ballot is nonzero and none otherwise; block `V` is the item's
final part, thirty-two events. With `v m` the nonzero ballots among the first `m`, block `r` of
item `i` starts at ordinal `25 v (V i + r) + 32 i` (`bS`). Block `q` of the run is block
`q % (V + 1)` of item `q / (V + 1)` (`blkB`, `blkT`).

Event `o` of a rescale is in the vote's slot and band at `+6 + 2 o` (the chunks' loads, waits and
stores, then the store wait at `+54`); event `o` of a final part is in slot `n`, in the band of
stage `o / 16`, at `+12 + 20 j` (a chunk's load, `j = (o % 16) / 2`) or two later (its wait)
(`tmB`). Times increase along a block and from a block to the next (`blkT_step`,
`blkT_next`).

The schedule `sch` maps an ordinal `N` to the block `q` with `blkB q ≤ N < blkB (q + 1)` (the
least `q` with `N < blkB (q + 1)`) and to the event `N - blkB q` of it. It increases
(`sch_mono`), it is the block's time inside a block (`sch_eq`), and it is no earlier than the
time of every event of a block that starts at or before `N` (`le_sch`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace CorrTc

/-- The votes of an item of `n` trips. -/
abbrev nV (n : Nat) : Nat := 2 * (n - 1)

/-- The first ordinal of block `r` of item `i`. -/
@[expose] def bS (n : Nat) (v : Nat → Nat) (i r : Nat) : Nat := 25 * v (nV n * i + r) + 32 * i

/-- The first ordinal of block `q` of the run. -/
@[expose]
def blkB (n : Nat) (v : Nat → Nat) (q : Nat) : Nat := bS n v (q / (nV n + 1)) (q % (nV n + 1))

/-- The time of event `o` of block `r` of item `i`. -/
@[expose] def tmB (n i r o : Nat) : Nat :=
  if r < nV n then slotTime n i (r / 2 + 1) (bandC (r % 2) + 6 + 2 * o)
  else slotTime n i n (bandC (o / 16) + 12 + 20 * (o % 16 / 2) + 2 * (o % 2))

/-- The time of event `o` of block `q` of the run. -/
@[expose] def blkT (n q o : Nat) : Nat := tmB n (q / (nV n + 1)) (q % (nV n + 1)) o

/-- The count of nonzero ballots: it starts at zero and grows by at most one per ballot. -/
structure VOk (v : Nat → Nat) : Prop where
  zero : v 0 = 0
  step : ∀ m, v m ≤ v (m + 1) ∧ v (m + 1) ≤ v m + 1

theorem dec_eq {W i r : Nat} (hr : r < W) : (W * i + r) / W = i ∧ (W * i + r) % W = r := by
  have hW : 0 < W := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hr, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

theorem blkB_at {n : Nat} {v : Nat → Nat} {i r : Nat} (hr : r ≤ nV n) :
    blkB n v ((nV n + 1) * i + r) = bS n v i r := by
  obtain ⟨h1, h2⟩ := dec_eq (W := nV n + 1) (i := i) (r := r) (by omega)
  rw [blkB, h1, h2]

theorem blkT_at {n i r o : Nat} (hr : r ≤ nV n) :
    blkT n ((nV n + 1) * i + r) o = tmB n i r o := by
  obtain ⟨h1, h2⟩ := dec_eq (W := nV n + 1) (i := i) (r := r) (by omega)
  rw [blkT, h1, h2]

/-- Every block of the run is block `r ≤ V` of an item `i`. -/
theorem blk_cases (n q : Nat) : ∃ i r, r ≤ nV n ∧ q = (nV n + 1) * i + r :=
  ⟨q / (nV n + 1), q % (nV n + 1), by have := Nat.mod_lt q (show 0 < nV n + 1 by omega); omega,
    (Nat.div_add_mod q (nV n + 1)).symm⟩

/-! ### Ordinals of the blocks -/

theorem bS_next {n : Nat} {v : Nat → Nat} (i : Nat) :
    bS n v (i + 1) 0 = bS n v i (nV n) + 32 := by
  simp only [bS, Nat.add_zero, Nat.mul_succ]
  omega

theorem blkB_step {n : Nat} {v : Nat → Nat} (hv : VOk v) (q : Nat) :
    blkB n v q ≤ blkB n v (q + 1) ∧ blkB n v (q + 1) ≤ blkB n v q + 32 := by
  obtain ⟨i, r, hr, rfl⟩ := blk_cases n q
  rcases Nat.lt_or_ge r (nV n) with h | h
  · rw [blkB_at hr, show (nV n + 1) * i + r + 1 = (nV n + 1) * i + (r + 1) by omega,
      blkB_at h]
    have := hv.step (nV n * i + r)
    simp only [bS, show nV n * i + (r + 1) = nV n * i + r + 1 by omega]
    omega
  · rw [show r = nV n by omega, blkB_at le_rfl,
      show (nV n + 1) * i + nV n + 1 = (nV n + 1) * (i + 1) + 0 by ring, blkB_at (Nat.zero_le _),
      bS_next]
    omega

theorem blkB_mono {n : Nat} {v : Nat → Nat} (hv : VOk v) {q q' : Nat} (h : q ≤ q') :
    blkB n v q ≤ blkB n v q' := by
  induction q' with
  | zero => rw [Nat.le_zero.mp h]
  | succ q' ih =>
    rcases Nat.lt_or_ge q (q' + 1) with h' | h'
    · exact (ih (by omega)).trans (blkB_step hv q').1
    · rw [show q = q' + 1 by omega]

theorem blkB_zero {n : Nat} {v : Nat → Nat} (hv : VOk v) : blkB n v 0 = 0 := by
  rw [show (0 : Nat) = (nV n + 1) * 0 + 0 by rfl, blkB_at (Nat.zero_le _)]
  simp [bS, hv.zero]

theorem exists_blk (n : Nat) (v : Nat → Nat) (N : Nat) : ∃ q, N < blkB n v (q + 1) := by
  refine ⟨(nV n + 1) * N + nV n, ?_⟩
  rw [show (nV n + 1) * N + nV n + 1 = (nV n + 1) * (N + 1) + 0 by ring,
    blkB_at (Nat.zero_le _)]
  simp only [bS]
  omega

/-! ### Times of the blocks -/

theorem tmB_step {n i r o : Nat} : tmB n i r o < tmB n i r (o + 1) := by
  unfold tmB
  split_ifs
  · exact Progress.Time.lt_of_off (by omega)
  · exact Progress.Time.lt_of_off (by simp only [bandC]; omega)

theorem tmB_next_rs {n i r o : Nat} (hr : r < nV n) (ho : o < 32) :
    tmB n i r o < tmB n i (r + 1) 0 := by
  unfold tmB
  simp only [hr, ↓reduceIte]
  split_ifs with h
  · rcases Nat.mod_two_eq_zero_or_one r with h2 | h2
    · rw [show (r + 1) / 2 = r / 2 by omega]
      exact Progress.Time.lt_of_off (by simp only [bandC]; omega)
    · exact Progress.Time.lt_of_slot (by omega) (by simp only [bandC, span]; omega)
  · exact Progress.Time.lt_of_slot (by simp only [nV] at *; omega)
      (by simp only [bandC, span]; omega)

theorem tmB_next_fin {n i o : Nat} (ho : o < 32) :
    tmB n i (nV n) o < tmB n (i + 1) 0 0 := by
  unfold tmB
  simp only [lt_irrefl, ↓reduceIte]
  split_ifs <;> exact Progress.Time.lt_of_item le_rfl (by omega) (by simp only [bandC, span]; omega)

theorem blkT_step {n q o : Nat} : blkT n q o < blkT n q (o + 1) :=
  tmB_step

theorem blkT_next {n q o : Nat} (ho : o < 32) : blkT n q o < blkT n (q + 1) 0 := by
  obtain ⟨i, r, hr, rfl⟩ := blk_cases n q
  rcases Nat.lt_or_ge r (nV n) with h | h
  · rw [blkT_at hr, show (nV n + 1) * i + r + 1 = (nV n + 1) * i + (r + 1) by omega,
      blkT_at h]
    exact tmB_next_rs h ho
  · rw [show r = nV n by omega, blkT_at le_rfl,
      show (nV n + 1) * i + nV n + 1 = (nV n + 1) * (i + 1) + 0 by ring,
      blkT_at (Nat.zero_le _)]
    exact tmB_next_fin ho

theorem blkT_le_off {n q o o' : Nat} (h : o ≤ o') : blkT n q o ≤ blkT n q o' := by
  induction o' with
  | zero => rw [Nat.le_zero.mp h]
  | succ o' ih =>
    rcases Nat.lt_or_ge o (o' + 1) with h' | h'
    · exact (ih (by omega)).trans blkT_step.le
    · rw [show o = o' + 1 by omega]

theorem blkT_off {n q o : Nat} : blkT n q 0 ≤ blkT n q o :=
  blkT_le_off (Nat.zero_le _)

theorem blkT_mono {n q q' : Nat} (h : q ≤ q') : blkT n q 0 ≤ blkT n q' 0 := by
  induction q' with
  | zero => rw [Nat.le_zero.mp h]
  | succ q' ih =>
    rcases Nat.lt_or_ge q (q' + 1) with h' | h'
    · exact (ih (by omega)).trans (blkT_next (by decide)).le
    · rw [show q = q' + 1 by omega]

/-! ### The schedule -/

/-- The block of ordinal `N`: the least `q` with `N < blkB (q + 1)`. -/
@[expose] def blkOf (n : Nat) (v : Nat → Nat) (N : Nat) : Nat := Nat.find (exists_blk n v N)

/-- **The time of the `N`-th event**: event `N - blkB q` of its block `q`. -/
@[expose] def sch (n : Nat) (v : Nat → Nat) (N : Nat) : Nat :=
  blkT n (blkOf n v N) (N - blkB n v (blkOf n v N))

theorem blkOf_spec {n : Nat} {v : Nat → Nat} (hv : VOk v) (N : Nat) :
    blkB n v (blkOf n v N) ≤ N ∧ N < blkB n v (blkOf n v N + 1) := by
  refine ⟨?_, Nat.find_spec (exists_blk n v N)⟩
  cases h : blkOf n v N with
  | zero => rw [blkB_zero hv]; exact Nat.zero_le _
  | succ p =>
    have := Nat.find_min (exists_blk n v N) (m := p) (by unfold blkOf at h; omega)
    omega

theorem blkOf_off {n : Nat} {v : Nat → Nat} (hv : VOk v) (N : Nat) :
    N - blkB n v (blkOf n v N) < 32 := by
  have h := blkOf_spec (n := n) hv N
  have := (blkB_step (n := n) hv (blkOf n v N)).2
  omega

/-- **Inside a block** the schedule is the block's time. -/
theorem sch_eq {n : Nat} {v : Nat → Nat} (hv : VOk v) {q N : Nat} (h1 : blkB n v q ≤ N)
    (h2 : N < blkB n v (q + 1)) : sch n v N = blkT n q (N - blkB n v q) := by
  have hq : blkOf n v N = q := by
    refine le_antisymm (Nat.find_min' _ h2) ?_
    by_contra hlt
    have := blkB_mono (n := n) hv (show blkOf n v N + 1 ≤ q by omega)
    have := (blkOf_spec (n := n) hv N).2
    omega
  rw [sch, hq]

/-- **The schedule is no earlier** than event `o` of a block that starts `o` or more before
`N`. -/
theorem le_sch {n : Nat} {v : Nat → Nat} (hv : VOk v) {q o N : Nat} (h : blkB n v q + o ≤ N)
    (ho : o < 32) : blkT n q o ≤ sch n v N := by
  have hs := blkOf_spec (n := n) hv N
  have hoff := blkOf_off (n := n) hv N
  unfold sch
  rcases Nat.lt_trichotomy (blkOf n v N) q with hlt | heq | hgt
  · have := blkB_mono (n := n) hv (show blkOf n v N + 1 ≤ q by omega)
    omega
  · rw [heq] at hoff ⊢
    exact blkT_le_off (by omega)
  · have h1 := blkT_next (n := n) (q := q) ho
    have h2 := blkT_mono (n := n) (show q + 1 ≤ blkOf n v N by omega)
    have h3 := blkT_off (n := n) (q := blkOf n v N) (o := N - blkB n v (blkOf n v N))
    omega

/-- **The schedule increases.** -/
theorem sch_mono {n : Nat} {v : Nat → Nat} (hv : VOk v) (N : Nat) :
    sch n v N < sch n v (N + 1) := by
  have hs := blkOf_spec (n := n) hv N
  have hoff := blkOf_off (n := n) hv N
  have hN : sch n v N = blkT n (blkOf n v N) (N - blkB n v (blkOf n v N)) := rfl
  rcases Nat.lt_or_ge (N + 1) (blkB n v (blkOf n v N + 1)) with h | h
  · rw [hN, sch_eq hv (by omega) h, show N + 1 - blkB n v (blkOf n v N) =
      N - blkB n v (blkOf n v N) + 1 by omega]
    exact blkT_step
  · have h1 := le_sch (n := n) hv (q := blkOf n v N + 1) (o := 0) (N := N + 1) (by omega)
      (by decide)
    have h2 := blkT_next (n := n) (q := blkOf n v N) hoff
    rw [hN]
    omega

/-! ### The schedule at the blocks of an item -/

/-- Event `o` of the rescale of block `r` (its vote nonzero) is at the event's time. -/
theorem sch_at_rs {n : Nat} {v : Nat → Nat} (hv : VOk v) {i r o N : Nat} (hr : r < nV n)
    (hz : v (nV n * i + r + 1) = v (nV n * i + r) + 1) (ho : o < 25)
    (hN : N = bS n v i r + o) : sch n v N = tmB n i r o := by
  have h1 := blkB_at (v := v) (i := i) hr.le
  have h2 := blkB_at (v := v) (i := i) (show r + 1 ≤ nV n by omega)
  rw [← Nat.add_assoc] at h2
  rw [sch_eq hv (q := (nV n + 1) * i + r) (by omega)
    (by rw [h2]; simp only [bS, ← Nat.add_assoc, hz] at hN ⊢; omega), h1,
    show N - bS n v i r = o by omega, blkT_at hr.le]

/-- Event `o` of the final part is at the event's time. -/
theorem sch_at_fin {n : Nat} {v : Nat → Nat} (hv : VOk v) {i o N : Nat} (ho : o < 32)
    (hN : N = bS n v i (nV n) + o) : sch n v N = tmB n i (nV n) o := by
  have h1 := blkB_at (v := v) (i := i) (le_refl (nV n))
  have h2 := blkB_at (n := n) (v := v) (i := i + 1) (Nat.zero_le _)
  rw [bS_next, show (nV n + 1) * (i + 1) + 0 = (nV n + 1) * i + nV n + 1 by ring] at h2
  rw [sch_eq hv (q := (nV n + 1) * i + nV n) (by omega) (by omega), h1,
    show N - bS n v i (nV n) = o by omega, blkT_at le_rfl]

/-- A time before event `o` of a block that starts `o` or more before `N` is before the
schedule. -/
theorem lt_sch {n : Nat} {v : Nat → Nat} (hv : VOk v) {i r o N x : Nat} (hr : r ≤ nV n)
    (ho : o < 32) (hN : bS n v i r + o ≤ N) (h : x < tmB n i r o) : x < sch n v N := by
  have := le_sch (n := n) hv (q := (nV n + 1) * i + r) (o := o) (N := N)
    (by rw [blkB_at hr]; exact hN) ho
  rw [blkT_at hr] at this
  omega

/-- A time before the next item is before the schedule past the final part. -/
theorem lt_sch_next {n : Nat} {v : Nat → Nat} (hv : VOk v) {i N x : Nat}
    (hN : bS n v i (nV n) + 32 ≤ N) (h : x < tmB n (i + 1) 0 0) : x < sch n v N :=
  lt_sch hv (Nat.zero_le _) (by decide) (by rw [bS_next]; omega) h

end CorrTc
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedCorrSite)
/-! # The correction sites against the blocks of their `tcgen05` events

A correction state's next warp-collective `tcgen05` event is event `oOf d` of block `rOf d` of
its item (`Thread/FactsSchedCorrBlk.lean`): in a rescale, the block of the trip's last vote
(the votes before the state less one) at the rescale's offset (`25 - tcLack`); elsewhere, the
block after the votes before the state, at the final part's offset `finTc` (zero outside a final
part). The site table (`Time.correction`) puts a state at a `tcgen05` site at that event's time,
and every other state before it, or, when the final part is complete (`oOf d = 32`), before the
first event of the next item (`site_ok`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace CorrTc

/-- One at the sites of a rescale (its events still to come), zero elsewhere. -/
@[expose] def isRs (d : Correction.D) : Nat :=
  match d.site with
  | .rld _ _ | .rldW _ _ | .rst _ _ | .rwait _ => 1
  | _ => 0

/-- The offset of a rescale site's event in its rescale (zero elsewhere). -/
@[expose] def rsO (d : Correction.D) : Nat :=
  match d.site with
  | .rld _ j => 3 * j.val
  | .rldW _ j => 3 * j.val + 1
  | .rst _ j => 3 * j.val + 2
  | .rwait _ => 24
  | _ => 0

/-- The block of a correction state's next warp-collective `tcgen05` event in its item. -/
@[expose] def rOf (L : Launch) (d : Correction.D) : Nat :=
  Correction.votePos L 0 d + Correction.votePos L 1 d - isRs d

/-- The offset of a correction state's next warp-collective `tcgen05` event in its block. -/
@[expose] def oOf (d : Correction.D) : Nat := Correction.finTc d + rsO d

/-- The events of a rescale still to come and its offset. -/
theorem tcLack_eq (d : Correction.D) :
    Correction.tcLack d + rsO d = 25 * isRs d ∧ (isRs d = 0 → Correction.tcLack d = 0) ∧
      (isRs d = 1 → Correction.finTc d = 0) ∧ isRs d ≤ 1 ∧ rsO d < 25 := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  cases site <;> simp [Correction.tcLack, rsO, isRs, Correction.finTc] <;> omega

/-- A rescale follows a vote of the item. -/
theorem rs_votes {d : Correction.D} (h : isRs d = 1) :
    1 ≤ Correction.votePos L 0 d + Correction.votePos L 1 d := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  cases site with
  | rld st j | rldW st j | rst st j | rwait st =>
    fin_cases st <;> simp [Correction.votePos] <;> omega
  | _ => simp [isRs] at h

/-- **A correction site against its block**: at a `tcgen05` site at the time of its event, in
a rescale (a block before the final part, the rescale's events still to come) or in the final
part; at another site before the event, or before the next item. -/
@[expose] def SiteOk (L : Launch) (n T : Nat) (d : Correction.D) : Prop :=
  rOf L d ≤ nV n ∧
  (tcKind (corrKind d.site) = true →
    ((rOf L d < nV n ∧ oOf d < 25 ∧ isRs d = 1) ∨
      (rOf L d = nV n ∧ oOf d < 32)) ∧
    correction n T d = tmB n d.i (rOf L d) (oOf d)) ∧
  (tcKind (corrKind d.site) = false →
    (oOf d < 32 ∧ correction n T d < tmB n d.i (rOf L d) (oOf d)) ∨
      (oOf d = 32 ∧ rOf L d = nV n ∧ correction n T d < tmB n (d.i + 1) 0 0))

/-- The sites of warp-collective `tcgen05` events. -/
@[expose] def isTcSite : Correction.Site → Bool
  | .rld _ _ | .rldW _ _ | .rst _ _ | .rwait _ | .fld _ _ | .fldW _ _ => true
  | _ => false

theorem tcKind_corr (s : Correction.Site) : tcKind (corrKind s) = isTcSite s := by
  cases s <;> rfl

/-- Close a site's comparison: unfold the tables to the slots' arithmetic. -/
macro "site_close" : tactic => `(tactic|
  (simp only [SiteOk, rOf, oOf, Correction.votePos, isRs, rsO, Correction.finTc,
      correction, tcKind_corr, isTcSite, nV, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.val_zero, Fin.val_one, lt_self_iff_false, Nat.lt_irrefl,
      reduceCtorEq, beq_self_eq_true, Bool.or_false, Bool.false_or, Bool.or_true,
      Bool.true_or, beq_iff_eq, Bool.false_eq_true, Bool.true_eq_false, false_implies,
      true_implies, true_and, and_true, Nat.add_zero, Nat.zero_add, Nat.sub_zero,
      ↓reduceIte] <;>
    simp only [tmB, nV] <;>
    (try simp (disch := omega) only [ite_eq_left, ite_eq_right]) <;>
    (try split) <;>
    (try simp (disch := omega) only [ite_eq_left, ite_eq_right]) <;>
    simp only [slotTime, gslot, tailTime, Nat.add_mul, Nat.one_mul, bandC, span, base, regT,
      bar0T, freeT] <;>
    omega))

private theorem site_ok_rld {g : Nat} {d : Correction.D} (hn : 0 < Work.n L)
    (hi : Correction.Inv L g d)
    (hs : (∃ st j, d.site = .rld st j ∨ d.site = .rldW st j ∨ d.site = .rst st j ∨
        d.site = .fld st j ∨ d.site = .fldW st j) ∨
      (∃ st fin, d.site = .oFree st fin) ∨ (∃ st j h el, d.site = .fst st j h el)) :
    SiteOk L (Work.n L) (Work.T L g) d := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htrip := hi.trip
  have hN : Correction.trips L = Work.n L := Corr.trips_eq
  simp only at htrip hs
  rw [Corr.trips_eq] at htrip
  rcases hs with ⟨st, j, rfl | rfl | rfl | rfl | rfl⟩ | ⟨st, fin, rfl⟩ | ⟨st, j, h, el, rfl⟩
  · have hj := j.isLt; fin_cases st <;> (try have ht := htrip rfl) <;> site_close
  · have hj := j.isLt; fin_cases st <;> (try have ht := htrip rfl) <;> site_close
  · have hj := j.isLt; fin_cases st <;> (try have ht := htrip rfl) <;> site_close
  · have hj := j.isLt; fin_cases st <;> site_close
  · have hj := j.isLt; fin_cases st <;> site_close
  · fin_cases st <;> cases fin <;> (try have ht := htrip rfl) <;> site_close
  · have hj := j.isLt; have hh := h.isLt; have he := el.isLt; fin_cases st <;> site_close

theorem site_ok {g : Nat} {d : Correction.D} (hn : 0 < Work.n L) (hi : Correction.Inv L g d) :
    SiteOk L (Work.n L) (Work.T L g) d := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have htrip := hi.trip
  have htail := hi.tail
  have hstart := hi.start
  simp only at htrip htail hstart
  rw [Corr.trips_eq] at htrip
  rw [Corr.items_eq] at htail
  have hN : Correction.trips L = Work.n L := Corr.trips_eq
  cases site with
  | setMaxReg | bar0 | free st =>
    obtain rfl := hstart (by simp)
    site_close
  | tailWait | barEnd | exit =>
    obtain rfl := htail (by simp [Correction.Site.inItem]) (by simp) (by simp) (by simp)
    site_close
  | sync st gen =>
    fin_cases st <;> cases gen <;> (try have ht := htrip rfl) <;> site_close
  | credit c =>
    rcases Corr.fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try have ht := htrip rfl) <;> site_close
  | ldA st | vote st | rwait st | ldL st | oWait st | fWait st | fence st | staged st =>
    fin_cases st <;> (try have ht := htrip rfl) <;> site_close
  | rld st j => exact site_ok_rld hn hi (.inl ⟨st, j, .inl rfl⟩)
  | rldW st j => exact site_ok_rld hn hi (.inl ⟨st, j, .inr (.inl rfl)⟩)
  | rst st j => exact site_ok_rld hn hi (.inl ⟨st, j, .inr (.inr (.inl rfl))⟩)
  | fld st j => exact site_ok_rld hn hi (.inl ⟨st, j, .inr (.inr (.inr (.inl rfl)))⟩)
  | fldW st j => exact site_ok_rld hn hi (.inl ⟨st, j, .inr (.inr (.inr (.inr rfl)))⟩)
  | oFree st fin => exact site_ok_rld hn hi (.inr (.inl ⟨st, fin, rfl⟩))
  | fst st j h el => exact site_ok_rld hn hi (.inr (.inr ⟨st, j, h, el, rfl⟩))

end CorrTc
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedCorrTc)
/-! # The correction warps' warp-collective `tcgen05` schedule (`Sched.CorrTcSched`)

The schedule of a correction warp is `sch` (`Thread/FactsSchedCorrBlk.lean`) with the nonzero
ballots `vS` of one lane of the warp (`rep`, any launched lane with the warp's key). A lane's
count of nonzero ballots agrees with the representative's up to the ballots the lane has made
(`corr_vS_eq`: the lanes' `k`-th ballots are equal), so at a state of a lane the count of
warp-collective `tcgen05` events, `25 vS m + 32 i + finTc` less the rescale's events still to
come (`Counts.tcColl`, `Counts.voteN`), is the first ordinal of the state's block in the
representative's blocks plus its offset; in a rescale the vote's ballot is nonzero
(`Counts.rsNz`), so the block has its twenty-five events (`corr_count`). The site table then
places each state against the schedule (`site_ok`, `sch_at_rs`, `sch_at_fin`, `lt_sch`,
`lt_sch_next`). The prologue makes no such event and is before every slot. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time CorrTc PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A collective schedule from the site tables against the counts of the trace.** -/
theorem collSched_of_take {κ : Type} {p : Event → Bool} {key : Nat → κ} {Grp : Nat → Prop}
    {S : κ → Nat → Nat} (isP : Nat → ThreadD → Bool)
    (hev : ∀ {g k : Nat} {d : ThreadD} {e : Event}, g < L.threads → Grp g →
      St L X g k = some (some d) → X.get (g, k) = some e → p e = isP g d)
    (htime : ∀ {g k : Nat} {d : ThreadD}, g < L.threads → Grp g → k ≤ (X.tr g).length →
      St L X g k = some (some d) →
        (isP g d = true → stateTime L g d = S (key g) (((X.tr g).take k).countP p)) ∧
        (isP g d = false → stateTime L g d < S (key g) (((X.tr g).take k).countP p)))
    (hmono : ∀ c n, S c n < S c (n + 1)) : V5.Progress.CollSched (timed L) X p key Grp S where
  atEv := by
    intro g k d e hg hG hσ he hp
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    exact (htime hg hG hk.le hσ).1 (by rw [← hev hg hG hσ he]; exact hp)
  nonEv := by
    intro g k d e hg hG hσ he hp
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    exact (htime hg hG hk.le hσ).2 (by rw [← hev hg hG hσ he]; exact hp)
  endLe := by
    intro g d hg hG hσ
    have h := htime hg hG le_rfl hσ
    rw [List.take_length] at h
    cases hP : isP g d
    · exact (h.2 hP).le
    · exact (h.1 hP).le
  mono := hmono

/-- A launched lane of the warp with key `c`, when there is one. -/
@[expose] def rep (L : Launch) (c : Nat × Nat) : Nat :=
  if h : ∃ g, g < L.threads ∧ warpKey L g = c then Classical.choose h else 0

theorem rep_same {g : Nat} (hg : g < L.threads) : SameWarp L g (rep L (warpKey L g)) := by
  have h : ∃ h, h < L.threads ∧ warpKey L h = warpKey L g := ⟨g, hg, rfl⟩
  have hs := Classical.choose_spec h
  unfold rep
  rw [dite_eq_left h]
  exact sameWarp_of_key hg hs.1 hs.2.symm

/-- A lane's count of nonzero ballots is a count of the blocks (`VOk`). -/
theorem vS_ok (h : Nat) : VOk (vS X h) where
  zero := by simp [vS]
  step m := by
    simp only [vS, List.range_succ, List.countP_append]
    cases hz : voteNz X h m <;> simp [hz]

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)

section
include hpre hX ht

/-- **The count at a correction state in the representative's blocks**, and the nonzero ballot
of a rescale's vote. -/
theorem corr_count {g k : Nat} {c : Correction.D} (hg : g < L.threads) (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hk : k ≤ (X.tr g).length)
    (hc : Correction.Counts L g c ((X.tr g).take k)) :
    ((X.tr g).take k).countP isTcColl =
        bS (Work.n L) (vS X (rep L (warpKey L g))) c.i (rOf L c) + oOf c ∧
      (isRs c = 1 → vS X (rep L (warpKey L g)) (nV (Work.n L) * c.i + rOf L c + 1) =
        vS X (rep L (warpKey L g)) (nV (Work.n L) * c.i + rOf L c) + 1) := by
  have hvN := hc.voteN
  have htc := hc.tcColl
  rw [countP_nz_take, ← Correction.isVote_eq_isBallot] at htc
  obtain ⟨e1, e2, e3, e4, e5⟩ := tcLack_eq c
  have hR : isRs c = 1 → 1 ≤ Correction.votePos L 0 c + Correction.votePos L 1 c := rs_votes
  have hE : ∀ M, M ≤ ((X.tr g).take k).countP Correction.isVote →
      vS X g M = vS X (rep L (warpKey L g)) M :=
    fun M hM => corr_vS_eq hpre hX ht hw hw' (rep_same hg) hM
  set M := ((X.tr g).take k).countP Correction.isVote with hMdef
  set v := vS X (rep L (warpKey L g)) with hvdef
  set A := nV (Work.n L) * c.i + rOf L c with hAdef
  have htc' : ((X.tr g).take k).countP isTcColl + Correction.tcLack c =
      25 * vS X g M + 32 * c.i + Correction.finTc c := htc
  rw [hE M le_rfl] at htc'
  have hA : A + isRs c = M := by
    rw [Corr.trips_eq] at hvN
    simp only [hAdef, rOf, nV]
    rcases (show isRs c = 0 ∨ isRs c = 1 by omega) with h | h
    · rw [h]; omega
    · have := hR h; rw [h]; omega
  have hz : isRs c = 1 → v (A + 1) = v A + 1 := by
    intro h1
    have htl : 0 < Correction.tcLack c := by omega
    obtain ⟨u, hu, vpc, vm, va, vb, hget, hb, hcnt⟩ := hc.rsNz htl
    have huk : u < k := by rw [List.length_take] at hu; omega
    rw [take_get huk] at hget
    rw [take_take_le huk.le] at hcnt
    have hn := nthEv_eq (p := Correction.isVote) hget rfl
    have hnz : voteNz X g A = true := by
      rw [show ((X.tr g).take u).countP Correction.isVote = A by omega] at hn
      unfold voteNz
      rw [← Correction.isVote_eq_isBallot, hn, hget]
      simpa [isNzVote] using hb
    rw [← hE A (by omega), ← hE (A + 1) (by omega)]
    exact vS_succ hnz
  refine ⟨?_, hz⟩
  simp only [bS, oOf, ← hAdef]
  rw [← hA] at htc'
  rcases (show isRs c = 0 ∨ isRs c = 1 by omega) with h | h
  · rw [h, Nat.add_zero] at htc'
    have := e2 h
    omega
  · rw [h, hz h] at htc'
    have := e3 h
    omega

end

include hpre hX ht hok

/-- **The correction warps' warp-collective `tcgen05` schedule.** -/
theorem corrTcSched : CorrTcSched L X := by
  refine ⟨fun c N => sch (Work.n L) (vS X (rep L c)) N,
    collSched_of_take (fun _ d => tcKind (nextKind d)) ?_ ?_ fun c N => sch_mono (vS_ok _) N⟩
  · intro g k d e hg _ hσ he
    exact (fired_kind hpre hX hok hg hσ he).2.1
  · intro g k d hg hG hk hσ
    obtain ⟨hJ, hinv, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    have hv := vS_ok (X := X) (rep L (warpKey L g))
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
        ⟨hw', -⟩ | ⟨-, -, c, rfl⟩
    · rw [prologue_tcKind p, prologue_not_tc hJ.1]
      refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
      refine lt_sch hv (i := 0) (r := 0) (o := 0) (Nat.zero_le _) (by decide)
        (by simp [bS, hv.zero]) ?_
      have h1 := Progress.Time.prologue_lt_reg p.site
      simp only [stateTime]
      exact h1.trans (by unfold tmB; split <;> exact Progress.Time.fixed_lt (by decide))
    all_goals (try omega)
    have hn : 0 < Work.n L := trips_pos hpre
    obtain ⟨hr, htc, hntc⟩ := site_ok hn (g := g) hinv
    obtain ⟨hcnt, hz⟩ := corr_count hpre hX ht hg hG.1 hG.2 hk hJ
    simp only [stateTime, nextKind]
    rw [hcnt]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hcase, heq⟩ := htc h
      rw [heq]
      rcases hcase with ⟨hr', ho, h1⟩ | ⟨hr', ho⟩
      · exact (sch_at_rs hv hr' (hz h1) ho rfl).symm
      · rw [hr']
        exact (sch_at_fin hv ho rfl).symm
    · rcases hntc h with ⟨ho, hlt⟩ | ⟨ho, hr', hlt⟩
      · exact lt_sch hv hr ho le_rfl hlt
      · exact lt_sch_next hv (by rw [hr', ho]) hlt

/-- **`Cross.TcSched`** of every warp. -/
theorem tcSched_all : TcSched L X := tcSched hpre hX ht hok (corrTcSched hpre hX ht hok)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedWarpBase)
/-! # The warp collectives' schedule from the counts and the site tables (`Cross.WarpSched`)

`WarpSched` is a collective schedule of `V5.Progress.isWarpColl` with the warp as key and three
    strict
clauses. From the per-thread data of `V5.Progress.collSched_of` (the count `C g d`, the site tables
against `S`) with the collective sites the warp-collective kinds (`nextKind d = .warp`):

* `endAt`, `endLt` are the two halves of the site-table comparison at the state at the trace's
  end;
* `stopLt` asks a stopped machine's last state to be more than one before the next collective:
  the event it stopped at is not a warp collective, so the count is the state's; this is the
  premise `hstop` (per role: the times are even, or the machine never stops at a site one before
  a collective);
* `gap`: consecutive collectives more than one apart.

`warpSched_of` assembles it. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The warp collectives' schedule of the warps of a group (the threads `Grp` selects, closed
under the warp): `Cross.WarpSched`'s clauses for those threads. -/
structure WarpSchedG (L : Launch) (X : Execution) (Grp : Nat → Prop) (S : Nat × Nat → Nat → Nat) :
    Prop where
  sched : V5.Progress.CollSched (timed L) X V5.Progress.isWarpColl (warpKey L) Grp S
  endAt : ∀ {g : Nat} {d : ThreadD}, g < L.threads → Grp g →
    St L X g (X.tr g).length = some (some d) →
    nextKind d = .warp → stateTime L g d = S (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)
  endLt : ∀ {g : Nat} {d : ThreadD}, g < L.threads → Grp g →
    St L X g (X.tr g).length = some (some d) →
    nextKind d ≠ .warp → stateTime L g d < S (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)
  stopLt : ∀ {g : Nat} {d : ThreadD} {e : Event}, g < L.threads → Grp g →
    St L X g (X.tr g).length = none → St L X g ((X.tr g).length - 1) = some (some d) →
    X.get (g, (X.tr g).length - 1) = some e → V5.Progress.isWarpColl e = false →
    stateTime L g d + 1 < S (warpKey L g) ((X.tr g).countP V5.Progress.isWarpColl)
  gap : ∀ c n, S c n + 1 < S c (n + 1)

/-- The schedule of all threads is `Cross.WarpSched`. -/
theorem WarpSchedG.toWarpSched {S : Nat × Nat → Nat → Nat} (h : WarpSchedG L X (fun _ => True) S) :
    WarpSched L X S where
  sched := h.sched
  endAt hg := h.endAt hg trivial
  endLt hg := h.endLt hg trivial
  stopLt hg := h.stopLt hg trivial
  gap := h.gap

/-- **Two groups' schedules** cut by a predicate of the warp make one of their union. -/
theorem warpSchedG_union {G : Nat → Prop} {Q : Nat × Nat → Prop} [DecidablePred Q]
    {S1 S2 : Nat × Nat → Nat → Nat}
    (h1 : WarpSchedG L X (fun g => G g ∧ Q (warpKey L g)) S1)
    (h2 : WarpSchedG L X (fun g => G g ∧ ¬ Q (warpKey L g)) S2) :
    WarpSchedG L X G (fun c n => if Q c then S1 c n else S2 c n) where
  sched := V5.Progress.collSched_union h1.sched h2.sched
  endAt := by
    intro g d hg hG hσ hk
    by_cases hq : Q (warpKey L g)
    · simp only [hq, ↓reduceIte]; exact h1.endAt hg ⟨hG, hq⟩ hσ hk
    · simp only [hq, ↓reduceIte]; exact h2.endAt hg ⟨hG, hq⟩ hσ hk
  endLt := by
    intro g d hg hG hσ hk
    by_cases hq : Q (warpKey L g)
    · simp only [hq, ↓reduceIte]; exact h1.endLt hg ⟨hG, hq⟩ hσ hk
    · simp only [hq, ↓reduceIte]; exact h2.endLt hg ⟨hG, hq⟩ hσ hk
  stopLt := by
    intro g d e hg hG h0 hσ he hp
    by_cases hq : Q (warpKey L g)
    · simp only [hq, ↓reduceIte]; exact h1.stopLt hg ⟨hG, hq⟩ h0 hσ he hp
    · simp only [hq, ↓reduceIte]; exact h2.stopLt hg ⟨hG, hq⟩ h0 hσ he hp
  gap := by
    intro c n
    by_cases hq : Q c
    · simp only [hq, ↓reduceIte]; exact h1.gap c n
    · simp only [hq, ↓reduceIte]; exact h2.gap c n

/-- A group's schedule is one of each smaller group. -/
theorem WarpSchedG.mono {G G' : Nat → Prop} {S : Nat × Nat → Nat → Nat}
    (h : WarpSchedG L X G S) (hG : ∀ g, G' g → G g) : WarpSchedG L X G' S where
  sched := h.sched.mono_grp hG
  endAt hg hg' := h.endAt hg (hG _ hg')
  endLt hg hg' := h.endLt hg (hG _ hg')
  stopLt hg hg' := h.stopLt hg (hG _ hg')
  gap := h.gap

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- **A run invariant holds at every followed state**, before an event or at the trace's end. -/
theorem runInv_at {g k : Nat} {d : ThreadD} {J : ThreadD → List Event → Prop}
    (hJ : RunInv L g J) (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : St L X g k = some (some d)) : J d ((X.tr g).take k) := by
  rcases Nat.lt_or_ge k (X.tr g).length with hlt | hge
  · exact RunInv.holds_of (fun _ hg => sound hpre hg) hX hg hJ hlt hσ
  have hk' : k = (X.tr g).length := by omega
  subst hk'
  rw [List.take_length]
  by_cases hl : (X.tr g).length = 0
  · have h0 : X.tr g = [] := List.length_eq_zero_iff.mp hl
    have hi : St L X g (X.tr g).length = some (some (code L g).init) := by
      rw [hl]; exact V5.Frame.stateAt_zero
    rw [hσ] at hi
    cases hi
    rw [h0]
    exact hJ.init
  · obtain ⟨d0, hσ0⟩ := V5.Frame.stateAt_live (C := code L) ht hg hσ (Nat.sub_le _ 1)
    obtain ⟨t, ins, u, hat, hinv, hc, hf, hn⟩ := last_step hpre hX hok hg hσ (by omega) hσ0
    have h := hJ.step
        (RunInv.holds_of (fun _ hg => sound hpre hg) hX hg hJ (by omega) hσ0) hat hinv hc hf hn
    rwa [← List.take_succ_eq_append_getElem (by omega), Nat.sub_add_cancel (by omega),
      List.take_length] at h

omit ht in
/-- **The warp collectives' schedule from the counts and the site tables.** -/
theorem warpSched_of {Grp : Nat → Prop} {S : Nat × Nat → Nat → Nat} (C : Nat → ThreadD → Nat)
    (hcnt : ∀ {g k : Nat} {d : ThreadD}, g < L.threads → Grp g → k ≤ (X.tr g).length →
      St L X g k = some (some d) → ((X.tr g).take k).countP V5.Progress.isWarpColl = C g d)
    (htime : ∀ {g k : Nat} {d : ThreadD}, g < L.threads → Grp g → k ≤ (X.tr g).length →
      St L X g k = some (some d) →
        (nextKind d = .warp → stateTime L g d = S (warpKey L g) (C g d)) ∧
        (nextKind d ≠ .warp → stateTime L g d < S (warpKey L g) (C g d)))
    (hstop : ∀ {g : Nat} {d : ThreadD} {e : Event}, g < L.threads → Grp g →
      St L X g (X.tr g).length = none → St L X g ((X.tr g).length - 1) = some (some d) →
      X.get (g, (X.tr g).length - 1) = some e → V5.Progress.isWarpColl e = false →
      stateTime L g d + 1 < S (warpKey L g) (C g d))
    (hgap : ∀ c n, S c n + 1 < S c (n + 1)) : WarpSchedG L X Grp S where
  sched := V5.Progress.collSched_of C (fun _ d => nextKind d == .warp)
    (fun hg hG hk hσ => hcnt hg hG hk hσ)
    (fun hg _ hσ he => (fired_kind hpre hX hok hg hσ he).1)
    (fun hg hG hk hσ => ⟨fun h => (htime hg hG hk hσ).1 (beq_iff_eq.mp h),
      fun h => (htime hg hG hk hσ).2 (by simpa using h)⟩)
    (fun c n => (Nat.lt_succ_self _).trans (hgap c n))
  endAt := by
    intro g d hg hG hσ hk
    have h := hcnt hg hG le_rfl hσ
    rw [List.take_length] at h
    rw [h]
    exact (htime hg hG le_rfl hσ).1 hk
  endLt := by
    intro g d hg hG hσ hk
    have h := hcnt hg hG le_rfl hσ
    rw [List.take_length] at h
    rw [h]
    exact (htime hg hG le_rfl hσ).2 hk
  stopLt := by
    intro g d e hg hG hσ0 hσ he hp
    have hlen := V5.Progress.len_pos_of_stop hσ0
    have h := hcnt hg hG (Nat.sub_le _ 1) hσ
    have hsp := V5.Progress.split_last (X := X) (g := g) hlen
    have hge : (X.tr g)[(X.tr g).length - 1] = e := by
      have hj : (X.tr g).length - 1 < (X.tr g).length := by omega
      have : X.get (g, (X.tr g).length - 1) = some (X.tr g)[(X.tr g).length - 1] :=
        List.getElem?_eq_getElem hj
      rw [this] at he
      exact Option.some.inj he
    have h2 := congrArg (List.countP V5.Progress.isWarpColl) hsp
    rw [List.countP_append, hge] at h2
    simp only [List.countP_singleton, hp] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h2
    rw [h2, h]
    exact hstop hg hG hσ0 hσ he hp
  gap := hgap

omit ht in
/-- The event fired from a followed state is fired from a template of the site's kind. -/
theorem fired_tmpl {g k : Nat} {d : ThreadD} {e : Event} (hg : g < L.threads)
    (hσ : St L X g k = some (some d)) (he : X.get (g, k) = some e) :
    ∃ pc m o, KindTmpl (nextKind d) m ∧ Fires pc m e o := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := V5.Frame.fired_site hC hX he hσ (.inl rfl)
  rcases tmpl_kind hat hc with ⟨f, hub⟩ | hk
  · exact absurd hub (hok g hg d t ins hat hinv hc f)
  · exact ⟨_, _, o, hk, hf⟩

omit hpre hX ht hok in
/-- The state after a loader event, from the state before it. -/
theorem loader_succ {g j : Nat} {e : Event} {d : Loader.D}
    (he : X.get (g, j) = some e) (hσ : St L X g j = some (some (.inr (.loader d)))) :
    St L X g (j + 1) = (Loader.next L g d e).map (Option.map (.inr ∘ .loader)) := by
  unfold St at hσ ⊢
  rw [V5.Frame.stateAt_succ he, hσ]
  rfl

omit ht in
/-- **The loader never stops at its sites one before a collective**: its empty polls, its
arrivals and its copies continue on their events. -/
theorem loader_tight {g j : Nat} {e : Event} {d : Loader.D} (hg : g < L.threads)
    (he : X.get (g, j) = some e) (hσ : St L X g j = some (some (.inr (.loader d))))
    (hs : (∃ u, d.site = .wait u) ∨ (∃ u, d.site = .arrive u) ∨ ∃ u jj, d.site = .copy u jj) :
    St L X g (j + 1) ≠ none := by
  rw [loader_succ he hσ]
  obtain ⟨pc, m, o, hk, hf⟩ := fired_tmpl hpre hX hok hg hσ he
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  rcases hs with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, jj, rfl⟩
  all_goals simp only [nextKind, loaderKind, KindTmpl] at hk
  all_goals (try casesm* _ ∨ _, ∃ _, _, _ ∧ _)
  all_goals subst_vars
  all_goals simp only [Fires] at hf
  all_goals (try casesm* _ ∨ _, ∃ _, _, _ ∧ _)
  all_goals subst_vars
  all_goals simp [Loader.next]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedWarpPos)
/-! # A lane waiting at a warp collective is past the first state (`Cross.WarpLagPos`)

Only the machine's first state, the prologue's first shuffle, has time 0: every other prologue
site is later, every role site is at a fixed time from `setmaxnreg` on or in a slot
(`stateTime_pos`). No step returns to the first state (`next_ne_init`), so a thread there has an
empty trace and has made no warp collective. A lane of its warp with no more of them that is not
at a warp collective has no event either (its first event, from the first state, is the first
shuffle) and is then at the first state, a warp collective. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Every state but the first has a positive time. -/
theorem stateTime_pos {g : Nat} (d : ThreadD) (hd : d ≠ .inl ⟨.shfl0⟩) : 0 < stateTime L g d := by
  have hb : ∀ x, 0 < base + x := fun x => by simp only [base]; omega
  have hb2 : ∀ x y, 0 < base + x + y := fun x y => by simp only [base]; omega
  rcases d with p | r
  · obtain ⟨s⟩ := p
    cases s <;> simp_all [stateTime, prologue, clArriveT, clWaitT]
  · cases r with
    | idle s => obtain ⟨site⟩ := s; cases site <;> simp [stateTime, idle, regT, idleExitT]
    | loader l =>
      obtain ⟨s, i, t, a, b, c⟩ := l
      cases s <;> simp only [stateTime, loader, loaderUse, slotTime, tailTime, regT] <;>
        first | decide | exact hb _ | exact hb2 _ _
    | mma m =>
      obtain ⟨s, i, t, b⟩ := m
      cases s <;> simp only [stateTime, mma, mmaAt, mmaTail, slotTime, tailTime, regT, allocT,
        allocWriteT, bar0T, ldBaseT, shflQT] <;> (try split_ifs) <;>
        first | decide | exact hb2 _ _
    | store s =>
      obtain ⟨s, i⟩ := s
      cases s <;> simp only [stateTime, store, storeAt, slotTime, tailTime, regT] <;>
        first | decide | exact hb2 _ _
    | softmax sd =>
      obtain ⟨s, i, t, w, m, l⟩ := sd
      cases s <;> simp only [stateTime, softmax, slotTime, tailTime, regT, bar0T] <;>
        (try split) <;> first | decide | exact hb2 _ _
    | corr cd =>
      obtain ⟨s, i, t, aw, a, o⟩ := cd
      cases s <;>
        simp only [stateTime, correction, slotTime, tailTime, regT, bar0T, freeT, base] <;>
        (try split) <;> omega

/-- No step of a thread's machine returns to its first state. -/
theorem next_ne_init {g : Nat} (d : ThreadD) (e : Event) :
    (code L g).next d e ≠ some (some (.inl ⟨.shfl0⟩)) := by
  intro h
  rcases d with p | r
  · change (Prologue.next L g p e).map (Option.bind · (handoff L g)) = _ at h
    cases hx : Prologue.next L g p e with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      rcases x with _ | ⟨p' | k⟩
      · cases h
      · simp only [Option.map_some, Option.bind_some, handoff, Option.some.injEq,
          Sum.inl.injEq] at h
        subst h
        obtain ⟨s⟩ := p
        have hag : ∀ k : Fin 14, Prologue.afterGroup k ≠ .shfl0 := by
          intro k; fin_cases k <;> simp [Prologue.afterGroup]
        have hin : ∀ j : Fin 36, Prologue.initNext j ≠ .shfl0 := by
          intro j; fin_cases j <;>
            simp [Prologue.initNext, Prologue.afterGroup, Prologue.groupOf,
              Prologue.groupStart, Prologue.groupSize]
        cases s <;> simp only [Prologue.next] at hx
        all_goals (repeat' split at hx)
        all_goals simp_all
      · simp only [Option.map_some, Option.bind_some, handoff] at h
        cases hs : Role.start L g k <;> rw [hs] at h <;> simp at h
  · obtain ⟨r', h', -⟩ := code_next_inr h
    cases h'

/-- A thread at its first state, before an event or at the trace's end, has made none. -/
theorem init_zero {g k : Nat} (hk : k ≤ (X.tr g).length)
    (hσ : St L X g k = some (some (.inl ⟨.shfl0⟩))) : k = 0 := by
  cases k with
  | zero => rfl
  | succ j =>
    exfalso
    have hj : j < (X.tr g).length := by omega
    have he : (X.tr g)[j]? = some (X.tr g)[j] := List.getElem?_eq_getElem hj
    unfold St at hσ
    rw [V5.Frame.stateAt_succ he] at hσ
    cases hs : V5.Frame.stateAt (code L) X g j with
    | none => rw [hs] at hσ; cases hσ
    | some σ =>
      rw [hs] at hσ
      cases σ with
      | none => cases hσ
      | some d => exact next_ne_init d _ hσ

/-- **`Cross.WarpLagPos`.** -/
theorem warpLagPos (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hok : SitesTmplOk L) : WarpLagPos L X := by
  intro g h d hg hh hw hσ hk hc hn
  by_contra h0
  have hd : d = .inl ⟨.shfl0⟩ := by
    by_contra hne
    exact h0 (stateTime_pos d hne)
  subst hd
  have hl := init_zero le_rfl hσ
  have hcg : (X.tr g).countP V5.Progress.isWarpColl = 0 := by
    rw [List.length_eq_zero_iff.mp hl]; rfl
  rw [hcg] at hc hn
  have hch : (X.tr h).countP V5.Progress.isWarpColl = 0 := by omega
  rcases Nat.eq_zero_or_pos (X.tr h).length with hlh | hlh
  · apply hn
    refine ⟨hch, (code L h).init, ?_, rfl⟩
    rw [hlh]
    exact V5.Frame.stateAt_zero
  · have he : X.get (h, 0) = some (X.tr h)[0] := List.getElem?_eq_getElem hlh
    have hσ0 : St L X h 0 = some (some (code L h).init) := V5.Frame.stateAt_zero
    have hwc := (fired_kind hpre hX hok hh hσ0 he).1
    have h1 : 0 < (X.tr h).countP V5.Progress.isWarpColl := by
      refine List.countP_pos_iff.mpr ⟨(X.tr h)[0], List.getElem_mem hlh, ?_⟩
      rw [hwc]; rfl
    omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedWarpQuiet)
/-! # The warp collectives of the store and idle warps

Warps 13 and 15 make only the prologue's four shuffles (`shfl0`, `shfl1`, `shfl2` at `0`, `2`,
`4`, the rank broadcast `shfl3` at `24`): their prologue has no election (those of warps 0 and
12), their roles no warp collective. So their warp collectives before a state are its shuffles
(`shflCnt`, `TrackedCount.shflJ`), and the schedule `quietS` is the shuffles' times, then the
tail. All their times are even (`even_time`), so a state before a collective is more than one
before it. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The warp collectives' schedule of warps 13 and 15. -/
@[expose] def quietS (n T : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 24
  | k + 4 => tailTime n T (4000 + 2 * k)

theorem quietS_gap (n T k : Nat) : quietS n T k + 1 < quietS n T (k + 1) := by
  match k with
  | 0 => simp [quietS]
  | 1 => simp [quietS]
  | 2 => simp [quietS]
  | 3 => simp only [quietS, tailTime]; exact Progress.Time.fixed_lt (by decide)
  | k + 4 =>
    show tailTime n T (4000 + 2 * k) + 1 < tailTime n T (4000 + 2 * (k + 1))
    unfold tailTime slotTime; omega

theorem slot_even {n i s o : Nat} (ho : o % 2 = 0) : slotTime n i s o % 2 = 0 := by
  unfold slotTime; simp only [base, span]; omega

theorem quietS_even (n T k : Nat) : quietS n T k % 2 = 0 := by
  match k with
  | 0 | 1 | 2 | 3 => simp [quietS]
  | k + 4 => exact slot_even (by omega)

/-- The store and idle warps' and the prologue's times are even. -/
theorem even_time {g : Nat} (d : ThreadD) (hd : ∀ m, d ≠ .inr (.loader m))
    (hm : ∀ m, d ≠ .inr (.mma m)) (hs : ∀ m, d ≠ .inr (.softmax m))
    (hc : ∀ m, d ≠ .inr (.corr m)) : stateTime L g d % 2 = 0 := by
  rcases d with p | r
  · obtain ⟨s⟩ := p
    cases s <;> simp only [stateTime, prologue, clArriveT, clWaitT] <;> (try split_ifs) <;> omega
  · cases r with
    | idle s => obtain ⟨site⟩ := s; cases site <;> simp [stateTime, idle, regT, idleExitT]
    | loader l => exact absurd rfl (hd l)
    | mma m => exact absurd rfl (hm m)
    | store s =>
      obtain ⟨s, i⟩ := s
      cases s <;> simp only [stateTime, store, storeAt, tailTime, regT] <;>
        first | exact slot_even (by unfold bandST; omega) | exact slot_even (by omega)
    | softmax sd => exact absurd rfl (hs sd)
    | corr cd => exact absurd rfl (hc cd)

theorem isShfl_warp {e : Event}
    (h : Execution.isShfl e = true) : V5.Progress.isWarpColl e = true := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [Execution.isShfl, V5.Progress.isWarpColl]

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- A state of warp 13 or 15: a prologue state off the elections, or a store or idle state. -/
theorem quiet_state {g k : Nat} {d : ThreadD} (hg : g < L.threads)
    (hG : warpOf L g = 13 ∨ warpOf L g = 15) (hk : k ≤ (X.tr g).length)
    (hσ : St L X g k = some (some d)) :
    (∃ s, d = .inl ⟨s⟩ ∧ (∀ e, s ≠ .elect e) ∧ (∀ j, s ≠ .init j) ∧ s ≠ .elect12 ∧
      s ≠ .init320) ∨ (∃ s, d = .inr (.store s)) ∨ (∃ s, d = .inr (.idle s)) := by
  obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hk hσ
  rcases role_cases hw with ⟨⟨s⟩, rfl⟩ | ⟨-, s, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨-, s, rfl⟩ |
      ⟨hw', -⟩ | ⟨hw', hw'', -⟩
  · have hi : Prologue.Inv L g ⟨s⟩ := hinv
    refine .inl ⟨s, rfl, fun e he => ?_, fun j hj => ?_, fun h => ?_, fun h => ?_⟩
    · have := hi.warp0 (.inl ⟨e, he⟩); omega
    · have := hi.warp0 (.inr ⟨j, hj⟩); omega
    · have := hi.warp12 (.inl h); omega
    · have := hi.warp12 (.inr h); omega
  · exact .inr (.inr ⟨s, rfl⟩)
  · omega
  · omega
  · exact .inr (.inl ⟨s, rfl⟩)
  · omega
  · omega

/-- **The store and idle warps' schedule of warp collectives.** -/
theorem quietWarpSched :
    WarpSchedG L X (fun g => warpOf L g = 13 ∨ warpOf L g = 15)
      (fun c k => quietS (Work.n L) (Tc L c.1) k) := by
  -- the warp collectives are the shuffles
  have hev : ∀ {g j : Nat} {d : ThreadD} {e : Event}, g < L.threads →
      (warpOf L g = 13 ∨ warpOf L g = 15) → j < (X.tr g).length →
      St L X g j = some (some d) → X.get (g, j) = some e →
      V5.Progress.isWarpColl e = Execution.isShfl e := by
    intro g j d e hg hG hj hσ he
    have hk := (fired_kind hpre hX hok hg hσ he).1
    rcases quiet_state hpre hX ht hok hg hG hj.le hσ with
      ⟨s, rfl, h1, h2, h3, h4⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have hE := pro_event hpre hX he hσ
        (fun f h => not_ub hpre hX ht hok hg hσ he e.pc f (by rw [← h]))
      obtain ⟨pc, k⟩ := e
      cases s <;> simp only [Prologue.EvOk] at hE
      all_goals (try exact absurd rfl (h1 _))
      all_goals (try exact absurd rfl (h2 _))
      all_goals (try exact absurd rfl h3)
      all_goals (try exact absurd rfl h4)
      all_goals (try (obtain ⟨_, _, _, _, _, _, hE⟩ := hE))
      all_goals (try (obtain ⟨_, hE⟩ := hE))
      all_goals rfl
    all_goals
      have hf : V5.Progress.isWarpColl e = false := by
        rw [hk]; cases hs : s.site <;> simp [nextKind, storeKind, idleKind, hs]
      rw [hf]
      cases h : Execution.isShfl e
      · rfl
      · rw [isShfl_warp h] at hf; cases hf
  have hcnt : ∀ {g k : Nat} {d : ThreadD}, g < L.threads →
      (warpOf L g = 13 ∨ warpOf L g = 15) → k ≤ (X.tr g).length →
      St L X g k = some (some d) →
          ((X.tr g).take k).countP V5.Progress.isWarpColl = shflCnt L g d := by
    intro g k d hg hG hk hσ
    have h := V5.Progress.countP_take_congr (p := V5.Progress.isWarpColl)
        (q := Execution.isShfl) ht hg hσ
      fun {j d' e} hj hσ' he => hev hg hG (by omega) hσ' he
    rw [h]
    exact (runInv_at hpre hX ht hok (shflJ_run hpre hg) hg hk hσ).2.1
  have htime : ∀ {g k : Nat} {d : ThreadD}, g < L.threads →
      (warpOf L g = 13 ∨ warpOf L g = 15) → k ≤ (X.tr g).length →
      St L X g k = some (some d) →
        (nextKind d = .warp →
          stateTime L g d = quietS (Work.n L) (Tc L (warpKey L g).1) (shflCnt L g d)) ∧
        (nextKind d ≠ .warp →
          stateTime L g d < quietS (Work.n L) (Tc L (warpKey L g).1) (shflCnt L g d)) := by
    intro g k d hg hG hk hσ
    obtain ⟨-, hinv, -⟩ := state_facts hpre hX ht hok hg hk hσ
    rcases quiet_state hpre hX ht hok hg hG hk hσ with
      ⟨s, rfl, h1, h2, h3, h4⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · cases s
      all_goals (try exact absurd rfl (h1 _))
      all_goals (try exact absurd rfl (h2 _))
      all_goals (try exact absurd rfl h3)
      all_goals (try exact absurd rfl h4)
      all_goals simp only [stateTime, prologue, shflCnt, Prologue.Site.shfls, quietS, nextKind,
        prologueKind, ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false,
        IsEmpty.forall_iff, true_implies, and_true, true_and, clArriveT, clWaitT]
      all_goals first | decide | (unfold tailTime slotTime; simp only [base]; omega)
    · simp only [stateTime, shflCnt, quietS, nextKind]
      refine ⟨fun h => by cases hs : s.site <;> simp [storeKind, hs] at h, fun _ => ?_⟩
      exact (Store.time_lt hinv).trans (Progress.Time.tail_lt (by omega))
    · simp only [stateTime, shflCnt, quietS, nextKind]
      refine ⟨fun h => by obtain ⟨site⟩ := s; cases site <;> simp [idleKind] at h, fun _ => ?_⟩
      exact Idle.time_lt s.site
  refine warpSched_of hpre hX hok (fun g d => shflCnt L g d) hcnt htime ?_
    (fun c k => quietS_gap _ _ k)
  intro g d e hg hG h0 hσ he hp
  have hlen := V5.Progress.len_pos_of_stop h0
  have hk : (X.tr g).length - 1 ≤ (X.tr g).length := Nat.sub_le _ 1
  have hnk : nextKind d ≠ .warp := by
    intro h
    have := (fired_kind hpre hX hok hg hσ he).1
    rw [h, hp] at this
    simp at this
  have hlt := (htime hg hG hk hσ).2 hnk
  have he1 := even_time (L := L) (g := g) d
    (by rcases quiet_state hpre hX ht hok hg hG hk hσ with ⟨s, rfl, -⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
      simp)
    (by rcases quiet_state hpre hX ht hok hg hG hk hσ with ⟨s, rfl, -⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
      simp)
    (by rcases quiet_state hpre hX ht hok hg hG hk hσ with ⟨s, rfl, -⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
      simp)
    (by rcases quiet_state hpre hX ht hok hg hG hk hσ with ⟨s, rfl, -⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
      simp)
  have he2 := quietS_even (Work.n L) (Tc L (warpKey L g).1) (shflCnt L g d)
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedCorrVote)
/-! # The correction warps' votes against their site table

A correction warp's warp collectives are the prologue's four shuffles (at `0`, `2`, `4`, `24`)
and its votes. An item of `n` trips has `V = 2 (n - 1)` votes: vote `r` of item `i` is the vote
of stage `r % 2` in trip `r / 2`, in slot `r / 2 + 1`, band `C (r % 2)`, at `+4` (`voteS`); past
the cluster's `T` items the schedule is in the tail (`+4000`). The schedule `corrWS` is the
shuffles' times, then `voteS`. Consecutive collectives are more than one apart (`corrWS_gap`),
and all its times are even (`corrWS_even`), as are the correction's site times (`corr_even`).

A correction state before its vote `r = votePos 0 + votePos 1` of its item is at the vote's time
(a vote site) or earlier: in the same band before `+4`, in an earlier band or slot, before the next
item when the item's votes are done, before every slot (the role's entry), or in the tail before
the schedule's tail (`SiteOkW`, `siteW_ok`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time CorrTc PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace CorrW

/-- The time of a correction warp's vote `m` in a cluster of `T` items of `n` trips. -/
@[expose] def voteS (n T m : Nat) : Nat :=
  if m < nV n * T then slotTime n (m / nV n) (m % nV n / 2 + 1) (bandC (m % nV n % 2) + 4)
  else tailTime n T (4000 + 2 * (m - nV n * T))

/-- The times of the prologue's shuffles. -/
@[expose] def shflT : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | _ => 24

/-- **The warp collectives' schedule of a correction warp**: the prologue's shuffles, then its
votes. -/
@[expose] def corrWS (n T k : Nat) : Nat := if k < 4 then shflT k else voteS n T (k - 4)

theorem voteS_at {n T i r : Nat} (hi : i < T) (hr : r < nV n) :
    voteS n T (nV n * i + r) = slotTime n i (r / 2 + 1) (bandC (r % 2) + 4) := by
  have hlt : nV n * i + r < nV n * T := by
    have := Nat.mul_le_mul_left (nV n) (show i + 1 ≤ T by omega)
    rw [Nat.mul_succ] at this
    omega
  obtain ⟨h1, h2⟩ := dec_eq (W := nV n) (i := i) hr
  simp only [voteS, hlt, ↓reduceIte, h1, h2]

theorem voteS_tail {n T : Nat} : voteS n T (nV n * T) = tailTime n T 4000 := by
  simp [voteS]

theorem voteS_ge (n T m : Nat) : base ≤ voteS n T m := by
  unfold voteS tailTime
  split <;> exact Progress.Time.base_le

theorem slot_item_le {n a b o : Nat} (h : a ≤ b) : slotTime n a 0 0 ≤ slotTime n b 0 o := by
  have := Nat.mul_le_mul_right (n + 1) h
  unfold slotTime gslot
  simp only [span, base]
  omega

/-- When the item's votes are done, the next vote is no earlier than the next item. -/
theorem voteS_next {n T i : Nat} (hi : i < T) :
    slotTime n (i + 1) 0 0 ≤ voteS n T (nV n * i + nV n) := by
  by_cases h : nV n * i + nV n < nV n * T
  · have hT : i + 1 < T := by
      by_contra hc
      have := Nat.mul_le_mul_left (nV n) (show T ≤ i + 1 by omega)
      rw [Nat.mul_succ] at this
      omega
    have hV : 0 < nV n := by
      rcases Nat.eq_zero_or_pos (nV n) with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0
    rw [show nV n * i + nV n = nV n * (i + 1) + 0 by ring, voteS_at hT hV]
    unfold slotTime gslot
    simp only [span, base, bandC]
    omega
  · unfold voteS tailTime
    rw [ite_eq_right h]
    exact slot_item_le (by omega)

theorem slot_succ_lt {n i i' s s' o o' : Nat} (h : slotTime n i s (o + 1) < slotTime n i' s' o') :
    slotTime n i s o + 1 < slotTime n i' s' o' := by
  unfold slotTime at *; omega

theorem voteS_gap (n T m : Nat) : voteS n T m + 1 < voteS n T (m + 1) := by
  by_cases h0 : m < nV n * T
  · have hV : 0 < nV n := by
      rcases Nat.eq_zero_or_pos (nV n) with hz | hz
      · rw [hz] at h0; simp at h0
      · exact hz
    obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < nV n ∧ m = nV n * i + r :=
      ⟨m / nV n, m % nV n, Nat.mod_lt _ hV, (Nat.div_add_mod m (nV n)).symm⟩
    have hi : i < T := by
      by_contra hc
      have := Nat.mul_le_mul_left (nV n) (show T ≤ i by omega)
      omega
    rw [voteS_at hi hr]
    rcases Nat.lt_or_ge (r + 1) (nV n) with h1 | h1
    · rw [show nV n * i + r + 1 = nV n * i + (r + 1) by omega, voteS_at hi h1]
      unfold slotTime gslot
      simp only [bandC, span, base]
      omega
    · rw [show r = nV n - 1 by omega, show nV n * i + (nV n - 1) + 1 = nV n * i + nV n by omega]
      refine lt_of_lt_of_le (slot_succ_lt (Progress.Time.lt_of_item (s' := 0) (o' := 0) ?_
        (Nat.lt_succ_self i) ?_)) (voteS_next hi)
      · simp only [nV] at *; omega
      · simp only [bandC, span]; omega
  · unfold voteS tailTime
    rw [ite_eq_right h0, ite_eq_right (by omega)]
    unfold slotTime
    omega

theorem corrWS_gap (n T k : Nat) : corrWS n T k + 1 < corrWS n T (k + 1) := by
  unfold corrWS
  rcases Nat.lt_or_ge k 3 with h | h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide
  · rcases Nat.eq_or_lt_of_le h with rfl | h'
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      show shflT 3 + 1 < voteS n T 0
      have := voteS_ge n T 0
      simp only [shflT, base] at *
      omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show k + 1 - 4 = k - 4 + 1 by omega]
      exact voteS_gap n T (k - 4)

theorem voteS_even (n T m : Nat) : voteS n T m % 2 = 0 := by
  unfold voteS tailTime
  split <;> exact slot_even (by (try simp only [bandC]); omega)

theorem corrWS_even (n T k : Nat) : corrWS n T k % 2 = 0 := by
  unfold corrWS
  split
  · unfold shflT; split <;> rfl
  · exact voteS_even n T _

/-- Every correction time is even. -/
theorem corr_even (n T : Nat) (d : Correction.D) : correction n T d % 2 = 0 := by
  obtain ⟨s, i, t, aw, a, o⟩ := d
  cases s <;>
    simp only [correction, slotTime, tailTime, regT, bar0T, freeT, base, bandC, span] <;>
    (try split) <;> omega

/-! ### The sites against the votes -/

/-- The votes of the item before a correction state. -/
@[expose] def rOfW (L : Launch) (d : Correction.D) : Nat :=
  Correction.votePos L 0 d + Correction.votePos L 1 d

/-- **A correction site against the votes.** -/
@[expose] def SiteOkW (L : Launch) (n T : Nat) (d : Correction.D) : Prop :=
  rOfW L d ≤ nV n ∧
  (corrKind d.site = .warp → d.i < T ∧ rOfW L d < nV n ∧
    correction n T d = slotTime n d.i (rOfW L d / 2 + 1) (bandC (rOfW L d % 2) + 4)) ∧
  (corrKind d.site ≠ .warp →
    (d.i < T ∧ rOfW L d < nV n ∧
      correction n T d < slotTime n d.i (rOfW L d / 2 + 1) (bandC (rOfW L d % 2) + 4)) ∨
    (d.i < T ∧ rOfW L d = nV n ∧ correction n T d < slotTime n (d.i + 1) 0 0) ∨
    correction n T d < base ∨
    (d.i = T ∧ rOfW L d = 0 ∧ correction n T d < tailTime n T 4000))

/-- Close a site's comparison with the votes. -/
macro "vote_close" : tactic => `(tactic|
  (simp only [SiteOkW, rOfW, Correction.votePos, correction, corrKind, nV, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, reduceCtorEq, ne_eq,
      not_false_eq_true, not_true_eq_false, false_implies, true_implies, true_and, and_true,
      Nat.add_zero, Nat.zero_add, ↓reduceIte] <;>
    simp only [slotTime, gslot, tailTime, Nat.add_mul, Nat.one_mul, bandC, span, base, regT,
      bar0T, freeT] <;>
    omega))

theorem siteW_ok {g : Nat} {d : Correction.D} (hn : 0 < Work.n L) (hi : Correction.Inv L g d) :
    SiteOkW L (Work.n L) (Work.T L g) d := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have hitem := hi.item
  have htrip := hi.trip
  have htail := hi.tail
  have hstart := hi.start
  simp only at hitem htrip htail hstart
  rw [Corr.trips_eq] at htrip
  rw [Corr.items_eq] at htail hitem
  have hN : Correction.trips L = Work.n L := Corr.trips_eq
  cases site with
  | setMaxReg | bar0 | free st =>
    obtain rfl := hstart (by simp)
    vote_close
  | tailWait | barEnd | exit =>
    obtain rfl := htail (by simp [Correction.Site.inItem]) (by simp) (by simp) (by simp)
    vote_close
  | sync st gen =>
    have hiT := hitem rfl
    fin_cases st <;> cases gen <;> (try have ht := htrip rfl) <;> vote_close
  | credit c =>
    have hiT := hitem rfl
    rcases Corr.fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try have ht := htrip rfl) <;> vote_close
  | ldA st | vote st | rwait st | ldL st | oWait st | fWait st | fence st | staged st =>
    have hiT := hitem rfl
    fin_cases st <;> (try have ht := htrip rfl) <;> vote_close
  | rld st j | rldW st j | rst st j | fld st j | fldW st j =>
    have hiT := hitem rfl
    have hj := j.isLt
    fin_cases st <;> (try have ht := htrip rfl) <;> vote_close
  | oFree st fin =>
    have hiT := hitem rfl
    fin_cases st <;> cases fin <;> (try have ht := htrip rfl) <;> vote_close
  | fst st j h el =>
    have hiT := hitem rfl
    have hj := j.isLt
    have hh := h.isLt
    have he := el.isLt
    fin_cases st <;> vote_close

end CorrW
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedWarp)
/-! # `Cross.WarpSched` from the roles' schedules

The warp collectives' schedule of all threads joins the schedules of the warps of each role
(`warpSchedG_union`, the role a function of the warp): the store and idle warps'
(`quietWarpSched`, proved), and the softmax, correction, MMA and loader warps', premises of
`warpSched` until their counts' inversions to the site tables are written (`WarpRoleSched`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A schedule of the warp collectives of the warps `G` selects (a role's warps). -/
@[expose] def WarpRoleSched (L : Launch) (X : Execution) (G : Nat → Prop) : Prop :=
  ∃ S, WarpSchedG L X (fun g => G (warpOf L g)) S

theorem warp_lt (hpre : Pre P L mem0) (g : Nat) : warpOf L g < 16 := by
  unfold warpOf; rw [hpre.block]; omega

/-- **`Cross.WarpSched`** from the softmax, correction, MMA and loader warps' schedules. -/
theorem warpSched (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
    (hsoft : WarpRoleSched L X (· < 8)) (hcorr : WarpRoleSched L X (fun w => 8 ≤ w ∧ w < 12))
    (hmma : WarpRoleSched L X (· = 12)) (hload : WarpRoleSched L X (· = 14)) :
    ∃ S, WarpSched L X S := by
  obtain ⟨S1, h1⟩ := hsoft
  obtain ⟨S2, h2⟩ := hcorr
  obtain ⟨S3, h3⟩ := hmma
  obtain ⟨S4, h4⟩ := hload
  have h5 := quietWarpSched hpre hX ht hok
  refine ⟨_, WarpSchedG.toWarpSched (warpSchedG_union (Q := fun c : Nat × Nat => c.2 < 8)
    (h1.mono fun g h => h.2)
    (warpSchedG_union (Q := fun c : Nat × Nat => c.2 < 12) (h2.mono fun g h => ⟨?_, h.2⟩)
      (warpSchedG_union (Q := fun c : Nat × Nat => c.2 = 12) (h3.mono fun g h => h.2)
        (warpSchedG_union (Q := fun c : Nat × Nat => c.2 = 14) (h4.mono fun g h => h.2)
          (h5.mono fun g h => ?_)))))⟩
  · have := h.1.2; simp only [warpKey] at this; omega
  · have := warp_lt hpre g
    have := h.1.1.1.2; have := h.1.1.2; have := h.1.2; have := h.2
    simp only [warpKey] at *
    omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedCorrWarp)
/-! # The correction warps' warp collectives (`WarpRoleSched`, the exit counts)

A correction warp's warp collectives are its shuffles and its votes: its prologue has no
election (those of warps 0 and 12) and no correction site makes a shuffle, an election or a warp
barrier (`warp_ev`). Before a state there are `shflCnt` shuffles (four from the role's entry on)
and `V i + votePos 0 + votePos 1` votes (`Counts.voteN`), so the count is a function of the state
(`warp_cnt`). Against the schedule `corrWS` (`Thread/FactsSchedCorrVote.lean`) a state at a
vote or a shuffle is at its time and every other state earlier; all these times are even, so a
stopped machine's last state is more than one before the next collective (`corrWarpSched`).

At its exit a correction lane has made `4 + V T` warp collectives (`corr_exit_warp`), the same for
the lanes of a warp (one cluster, one `T`), and more than a lane of its warp at a shuffle or a vote
(`Cross.WarpExitAgree_corr`, `Cross.WarpExitAbove_corr`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time CorrTc CorrW PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem prologue_not_vote {es : List Event} (h : ∀ x ∈ es, Prologue.ProKind x.kind) :
    es.countP Correction.isVote = 0 := by
  refine List.countP_eq_zero.mpr fun x hx => ?_
  have := h x hx
  obtain ⟨pc, k⟩ := x
  cases k <;> simp_all [Prologue.ProKind, Correction.isVote]

theorem countP_shfl_vote (l : List Event) :
    l.countP (fun e => Execution.isShfl e || Correction.isVote e) =
      l.countP Execution.isShfl + l.countP Correction.isVote := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.countP_cons, ih]
    obtain ⟨pc, k⟩ := x
    cases k <;> (simp [Execution.isShfl, Correction.isVote]; try omega)

/-- The votes of the current item before a correction state. -/
@[expose] def vCnt (L : Launch) : ThreadD → Nat
  | .inr (.corr c) => nV (Work.n L) * c.i + Correction.votePos L 0 c + Correction.votePos L 1 c
  | _ => 0

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- **A correction lane's warp collectives are its shuffles and its votes.** -/
theorem warp_ev {g j : Nat} {d : ThreadD} {e : Event} (hg : g < L.threads)
    (hG : 8 ≤ warpOf L g ∧ warpOf L g < 12) (hj : j ≤ (X.tr g).length)
    (hσ : St L X g j = some (some d)) (he : X.get (g, j) = some e) :
    V5.Progress.isWarpColl e = (Execution.isShfl e || Correction.isVote e) := by
  have hub := not_ub hpre hX ht hok hg hσ he
  obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hj hσ
  rcases role_cases hw with ⟨⟨s⟩, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
      ⟨hw', -⟩ | ⟨-, -, c, rfl⟩
  · have hi : Prologue.Inv L g ⟨s⟩ := hinv
    have hE := pro_event hpre hX he hσ (fun f h => hub e.pc f (by rw [← h]))
    obtain ⟨pc, k⟩ := e
    cases k
    all_goals first
      | rfl
      | (cases s <;> simp [Prologue.EvOk] at hE <;>
          first
            | (have := hi.warp12 (.inl rfl); omega)
            | (have := hi.warp0 (.inl ⟨_, rfl⟩); omega))
  all_goals (try omega)
  rcases corr_origin hpre hX ht he hG.1 hG.2 hub with ⟨p, hp, -⟩ |
    ⟨c', t, ins, o, hc', -, -, -, -, -, hev⟩
  · have : St L X g j = some (some (.inl p)) := hp
    rw [hσ] at this
    cases this
  · have : St L X g j = some (some (.inr (.corr c'))) := hc'
    rw [hσ] at this
    simp only [Option.some.injEq, Sum.inr.injEq, Role.corr.injEq] at this
    subst this
    obtain ⟨pc, k⟩ := e
    cases k
    all_goals first
      | rfl
      | (obtain ⟨-, hk⟩ := hev (by simp)
         obtain ⟨site, i, t, aw, a, o⟩ := c
         cases site <;> simp at hk)

/-- **The warp collectives before a correction lane's state.** -/
theorem warp_cnt {g k : Nat} {d : ThreadD} (hg : g < L.threads)
    (hG : 8 ≤ warpOf L g ∧ warpOf L g < 12) (hk : k ≤ (X.tr g).length)
    (hσ : St L X g k = some (some d)) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl = shflCnt L g d + vCnt L d := by
  have h := V5.Progress.countP_take_congr (p := V5.Progress.isWarpColl)
    (q := fun e => Execution.isShfl e || Correction.isVote e) ht hg hσ
    fun {j d' e} hj hσ' he => warp_ev hpre hX ht hok hg hG (by omega) hσ' he
  rw [h, countP_shfl_vote, (runInv_at hpre hX ht hok (shflJ_run hpre hg) hg hk hσ).2.1]
  obtain ⟨hJ, -, hw⟩ := state_facts hpre hX ht hok hg hk hσ
  congr 1
  rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
      ⟨hw', -⟩ | ⟨-, -, c, rfl⟩
  · exact prologue_not_vote hJ.1
  all_goals (try omega)
  exact hJ.voteN

/-- **The correction warps' schedule of warp collectives.** -/
theorem corrWarpSched : WarpRoleSched L X (fun w => 8 ≤ w ∧ w < 12) := by
  have htime : ∀ {g k : Nat} {d : ThreadD}, g < L.threads →
      (8 ≤ warpOf L g ∧ warpOf L g < 12) → k ≤ (X.tr g).length →
      St L X g k = some (some d) →
        (nextKind d = .warp → stateTime L g d =
          corrWS (Work.n L) (Tc L (warpKey L g).1) (shflCnt L g d + vCnt L d)) ∧
        (nextKind d ≠ .warp → stateTime L g d <
          corrWS (Work.n L) (Tc L (warpKey L g).1) (shflCnt L g d + vCnt L d)) := by
    intro g k d hg hG hk hσ
    rw [show Tc L (warpKey L g).1 = Work.T L g from rfl]
    have hv := voteS_ge (Work.n L) (Work.T L g) 0
    simp only [base] at hv
    obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    rcases role_cases hw with ⟨⟨s⟩, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
        ⟨hw', -⟩ | ⟨-, -, c, rfl⟩
    · have hi : Prologue.Inv L g ⟨s⟩ := hinv
      cases s
      all_goals (try (exfalso; have := hi.warp12 (.inl rfl); omega))
      all_goals (try (exfalso; have := hi.warp12 (.inr rfl); omega))
      all_goals (try (exfalso; have := hi.warp0 (.inl ⟨_, rfl⟩); omega))
      all_goals (try (exfalso; have := hi.warp0 (.inr ⟨_, rfl⟩); omega))
      all_goals simp only [stateTime, prologue, shflCnt, vCnt, Prologue.Site.shfls,
        nextKind, prologueKind, ne_eq, reduceCtorEq, not_false_eq_true,
        not_true_eq_false, IsEmpty.forall_iff, true_implies, and_true, true_and, clArriveT,
        clWaitT, Nat.add_zero]
      all_goals simp only [corrWS, shflT, ↓reduceIte, Nat.reduceLT, Nat.reduceSub]
      all_goals omega
    all_goals (try omega)
    have hn : 0 < Work.n L := trips_pos hpre
    obtain ⟨hr, hwarp, hnw⟩ := siteW_ok hn (g := g) hinv
    have hS : corrWS (Work.n L) (Work.T L g)
        (shflCnt L g (.inr (.corr c)) + vCnt L (.inr (.corr c))) =
        voteS (Work.n L) (Work.T L g) (nV (Work.n L) * c.i + rOfW L c) := by
      simp only [shflCnt, vCnt, rOfW]
      unfold corrWS
      rw [ite_eq_right (by omega)]
      congr 1
      omega
    rw [hS]
    simp only [stateTime, nextKind]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hiT, hr', heq⟩ := hwarp h
      rw [heq, voteS_at hiT hr']
    · rcases hnw h with ⟨hiT, hr', hlt⟩ | ⟨hiT, hr', hlt⟩ | hlt | ⟨hiT, hr', hlt⟩
      · rw [voteS_at hiT hr']
        exact hlt
      · rw [hr']
        exact lt_of_lt_of_le hlt (voteS_next hiT)
      · exact lt_of_lt_of_le hlt (voteS_ge _ _ _)
      · rw [hiT, hr', Nat.add_zero, voteS_tail]
        exact hlt
  refine ⟨fun c k => corrWS (Work.n L) (Tc L c.1) k,
    warpSched_of hpre hX hok (fun g d => shflCnt L g d + vCnt L d)
    (fun hg hG hk hσ => warp_cnt hpre hX ht hok hg hG hk hσ) htime ?_
    fun c k => corrWS_gap _ _ k⟩
  intro g d e hg hG h0 hσ he hp
  have hk : (X.tr g).length - 1 ≤ (X.tr g).length := Nat.sub_le _ 1
  have hnk : nextKind d ≠ .warp := by
    intro h
    have := (fired_kind hpre hX hok hg hσ he).1
    rw [h, hp] at this
    simp at this
  have hlt := (htime hg hG hk hσ).2 hnk
  have he1 : stateTime L g d % 2 = 0 := by
    obtain ⟨-, -, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
        ⟨hw', -⟩ | ⟨-, -, c, rfl⟩
    · exact even_time _ (by simp) (by simp) (by simp) (by simp)
    all_goals (try omega)
    exact corr_even _ _ c
  have he2 := corrWS_even (Work.n L) (Tc L (warpKey L g).1) (shflCnt L g d + vCnt L d)
  omega

/-- **The warp collectives of a correction lane at its exit.** -/
theorem corr_exit_warp {g k pc : Nat} (hg : g < L.threads) (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl = 4 + nV (Work.n L) * Work.T L g := by
  obtain ⟨d, hσ, -, hi, hs⟩ := corr_exit_state hpre hX ht hw hw' he
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  rw [warp_cnt hpre hX ht hok hg ⟨hw, hw'⟩ hk hσ]
  have hti := hi.tail (by rw [hs]; rfl) (by rw [hs]; simp) (by rw [hs]; simp)
    (fun _ => by rw [hs]; simp)
  obtain ⟨site, i, t, aw, a, o⟩ := d
  simp only at hs hti
  subst hs hti
  simp only [shflCnt, vCnt, Correction.votePos, Nat.add_zero]
  rfl

/-- **The correction part of `Cross.WarpExitAgree`.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.Cross.WarpExitAgree_corr
    {g h k k' pc pc' : Nat} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hs : SameWarp L g h) (he : X.get (g, k) = some ⟨pc, .exit⟩)
    (he' : X.get (h, k') = some ⟨pc', .exit⟩) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
        ((X.tr h).take k').countP V5.Progress.isWarpColl := by
  have hwh : warpOf L h = warpOf L g := hs.2.symm
  rw [corr_exit_warp hpre hX ht hok hs.1.1 hw hw' he,
    corr_exit_warp hpre hX ht hok hs.1.2.1 (by omega) (by omega) he', ← Corr.items_eq,
    ← Corr.items_eq, corr_items_eq hs]

/-- **The correction part of `Cross.WarpExitAbove`.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.Cross.WarpExitAbove_corr
    {g h k pc : Nat} {d : ThreadD} (hw : 8 ≤ warpOf L g)
    (hw' : warpOf L g < 12) (hs : SameWarp L g h)
    (hσ : St L X g (X.tr g).length = some (some d)) (hk : nextKind d = .warp)
    (he' : X.get (h, k) = some ⟨pc, .exit⟩) :
    (X.tr g).countP V5.Progress.isWarpColl < ((X.tr h).take k).countP V5.Progress.isWarpColl := by
  have hwh : warpOf L h = warpOf L g := hs.2.symm
  have hg := hs.1.1
  have hc := warp_cnt hpre hX ht hok hg ⟨hw, hw'⟩ le_rfl hσ
  rw [List.take_length] at hc
  rw [hc, corr_exit_warp hpre hX ht hok hs.1.2.1 (by omega) (by omega) he', ← Corr.items_eq,
    ← corr_items_eq hs, Corr.items_eq]
  obtain ⟨-, hinv, hw0⟩ := state_facts hpre hX ht hok hg le_rfl hσ
  rcases role_cases hw0 with ⟨⟨s⟩, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
      ⟨hw', -⟩ | ⟨-, -, c, rfl⟩
  · have hi : Prologue.Inv L g ⟨s⟩ := hinv
    cases s
    all_goals (try (exfalso; have := hi.warp12 (.inl rfl); omega))
    all_goals (try (exfalso; have := hi.warp0 (.inl ⟨_, rfl⟩); omega))
    all_goals simp only [nextKind, prologueKind, reduceCtorEq] at hk
    all_goals simp only [shflCnt, vCnt, Prologue.Site.shfls]
    all_goals omega
  all_goals (try omega)
  obtain ⟨hiT, hr, -⟩ := (siteW_ok (trips_pos hpre) (g := g) hinv).2.1 hk
  have := Nat.mul_le_mul_left (nV (Work.n L)) (show c.i + 1 ≤ Work.T L g by omega)
  rw [Nat.mul_succ] at this
  simp only [shflCnt, vCnt]
  simp only [rOfW] at hr
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedNoExit)
/-! # A participant exits after all its events on a named barrier (`Cross.BarNoExit`)

A thread's exit is its trace's last event, fired from its role's exit site, where it has made
all its events on each named barrier (`barCnt`): two on barrier 2, `(n + 1) T` on its statistics
barriers (`exit_count`). A thread's event on a barrier comes before that many of its own
(`ord_lt`): on barrier 2 the start barrier is its first and the end barrier (or the MMA warp's
second `bar.sync`) its second; a statistics event of item `i < T` has ordinal
`(n + 1) i + p` with `p ≤ n`. So a participant with no more events than a thread's ordinal there
has not exited. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The events on barrier `id` a participant of warp `w` makes in all. -/
@[expose] def barTotal (L : Launch) (g id : Nat) : Nat :=
  if id = 2 then 2 else (Work.n L + 1) * Work.T L g

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- **At its exit a participant has made all its events on the barrier.** -/
theorem exit_count {y k pc id : Nat} (hy : y < L.threads) (hG : BarGroup id (warpOf L y))
    (he : X.get (y, k) = some ⟨pc, .exit⟩) :
    (X.tr y).countP (Execution.isBarId id) = barTotal L y id := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  obtain ⟨d, hσ⟩ := V5.Frame.event_state hC hX ht he (fun _ _ h => by cases h)
  have hpc := Lag.exit_pc hpre hX he hσ
  have hk : k < (X.tr y).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨o, hr⟩ := hX.thr y hy
  have hlast := run_end_last hr he (.inr rfl)
  have htr : X.tr y = (X.tr y).take k ++ [⟨pc, .exit⟩] := by
    rw [← Option.toList_some, ← he, Execution.get, ← List.take_add_one, hlast, List.take_length]
  have hcnt := barCnt_eq hpre hX ht hok hy hG hk.le hσ
  rw [htr, List.countP_append, hcnt]
  simp only [List.countP_singleton, Execution.isBarId, reduceCtorEq, ite_false, Nat.add_zero]
  obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hy hk.le hσ
  have hlt := barGroup_lt hG
  rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', l, rfl⟩ | ⟨hw', m, rfl⟩ |
      ⟨hw', s, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', hw'', c, rfl⟩
  · exact absurd hpc (Prologue.site_ne_exit p.site)
  · omega
  · omega
  · have hs := Mma.site_exit m.site hpc
    have h2 := barGroup_mma (hw' ▸ hG)
    subst h2
    simp [barCnt, barTotal, Mma.bar2A, hs]
  · omega
  · have hs := Facts.soft_site_ret s.site (List.mem_singleton.mpr hpc)
    have hinv' : Softmax.Inv L y s := hinv
    obtain ⟨hi, -⟩ := hinv'.tail (by simp [hs])
    rcases barGroup_soft hG hw' with rfl | rfl
    · simp [barCnt, barTotal, Softmax.bar2Sync, Softmax.bar2Arrive, hs]
    · have h2 : ¬ (warpOf L y + 3 = 2) := by omega
      simp [barCnt, barTotal, Softmax.genPos, hs, h2, hi, Softmax.Site.tile0, Softmax.Site.inTrip]
  · have hs := Facts.corr_site_ret c.site (List.mem_singleton.mpr hpc)
    have hinv' : Correction.Inv L y c := hinv
    have hi := hinv'.tail (by simp [hs, Correction.Site.inItem]) (by simp [hs]) (by simp [hs])
      (fun _ => by simp [hs])
    rcases barGroup_corr hG hw' hw'' with rfl | rfl | rfl
    · have a : ¬ (2 = warpOf L y - 5) := by omega
      have b : ¬ (2 = warpOf L y - 1) := by omega
      simp [barCnt, barTotal, Correction.bar2Sync, Correction.bar2Arrive, hs, a, b]
    · have a : ¬ (warpOf L y - 5 = 2) := by omega
      have b : ¬ (warpOf L y - 5 = warpOf L y - 1) := by omega
      simp [barCnt, barTotal, Correction.syncPos, hs, a, b, hi]
      rfl
    · have a : ¬ (warpOf L y - 1 = 2) := by omega
      have b : ¬ (warpOf L y - 1 = warpOf L y - 5) := by omega
      simp [barCnt, barTotal, Correction.syncPos, hs, a, b, hi]
      rfl

/-- **A thread's event on a barrier comes before all of its events there.** -/
theorem ord_lt {g j pc id : Nat} {cnt : Option Nat} {m : BarMode} (hg : g < L.threads)
    (he : X.get (g, j) = some ⟨pc, .bar id cnt m⟩) :
    barOrd X g j id < barTotal L g id := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  obtain ⟨d, hσ⟩ := V5.Frame.event_state hC hX ht he (fun _ _ h => by cases h)
  have hid := bar_site hpre hX ht hok hg he hσ
  have hG := barMember hpre hX ht hok hg he
  have hj : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hn : 0 < Work.n L := trips_pos hpre
  unfold barOrd
  rw [barCnt_eq hpre hX ht hok hg hG hj.le hσ]
  obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hj.le hσ
  rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', l, rfl⟩ | ⟨hw', mm, rfl⟩ |
      ⟨hw', s, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', hw'', c, rfl⟩
  · simp [barIdOf] at hid
  · simp [barIdOf] at hid
  · simp [barIdOf] at hid
  · obtain ⟨site, i, t, b⟩ := mm
    cases site <;> simp only [barIdOf, reduceCtorEq, Option.some.injEq] at hid <;> subst hid <;>
      simp [barCnt, barTotal, Mma.bar2A]
  · simp [barIdOf] at hid
  · have hinv' : Softmax.Inv L g s := hinv
    obtain ⟨site, i, t, w, mm, l⟩ := s
    have hitem := hinv'.item
    have htrip := hinv'.trip
    have hlast := hinv'.last
    simp only at hitem htrip hlast
    have hN0 : Softmax.trips L = Work.n L := rfl
    rw [hN0] at htrip hlast
    cases site <;> simp only [barIdOf, reduceCtorEq, Option.some.injEq] at hid <;> subst hid
    · simp [barCnt, barTotal, Softmax.bar2Sync, Softmax.bar2Arrive]
    · rename_i jj
      have hiT : i < Work.T L g := hitem rfl
      have h2 : ¬ (warpOf L g + 3 = 2) := by omega
      have hp : Softmax.genPos ⟨.gen jj, i, t, w, mm, l⟩ ≤ Work.n L := by
        rcases Softmax.fin3_cases jj with rfl | rfl | rfl
        · simp [Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.afterGen]
        · have := htrip rfl
          simp [Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.afterGen,
            Softmax.Site.inTrip]
          omega
        · have := hlast (by simp)
          simp [Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.afterGen,
            Softmax.Site.inTrip]
          omega
      simp only [barCnt, barTotal, h2, ↓reduceIte, Nat.zero_add]
      have : (Work.n L + 1) * (i + 1) ≤ (Work.n L + 1) * Work.T L g :=
        Nat.mul_le_mul_left _ hiT
      have hN : Softmax.trips L = Work.n L := rfl
      rw [hN]
      rw [Nat.mul_succ] at this
      omega
    · simp [barCnt, barTotal, Softmax.bar2Sync, Softmax.bar2Arrive]
  · have hinv' : Correction.Inv L g c := hinv
    obtain ⟨site, i, t, aw, a, o⟩ := c
    have hitem := hinv'.item
    have htrip := hinv'.trip
    simp only at hitem htrip
    cases site <;> simp only [barIdOf, reduceCtorEq, Option.some.injEq] at hid <;> subst hid
    · have a : ¬ (2 = warpOf L g - 5) := by omega
      have b : ¬ (2 = warpOf L g - 1) := by omega
      simp [barCnt, barTotal, Correction.bar2Sync, Correction.bar2Arrive, a, b]
    · rename_i st gen
      have hiT : i < Work.T L g := hitem rfl
      have hst := st.isLt
      have h2 : ¬ (warpOf L g - 5 + 4 * st.val = 2) := by omega
      have hp : Correction.syncPos L st.val ⟨.sync st gen, i, t, aw, a, o⟩ ≤ Work.n L := by
        have hN : Correction.trips L = Work.n L := rfl
        rcases Softmax.fin2_cases st with rfl | rfl <;> cases gen <;>
          simp [Correction.syncPos, hN]
        all_goals (have := htrip rfl; omega)
      have : (Work.n L + 1) * (i + 1) ≤ (Work.n L + 1) * Work.T L g :=
        Nat.mul_le_mul_left _ hiT
      rw [Nat.mul_succ] at this
      have hN : Correction.trips L = Work.n L := rfl
      rcases Softmax.fin2_cases st with rfl | rfl
      · simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] at h2 hp
        have b : ¬ (warpOf L g - 5 = warpOf L g - 1) := by omega
        simp only [barCnt, barTotal, Fin.val_zero, Nat.mul_zero, Nat.add_zero, h2, b,
          ↓reduceIte, Nat.zero_add, hN]
        omega
      · simp only [Fin.val_one, Nat.mul_one] at h2 hp
        have e1 : warpOf L g - 5 + 4 = warpOf L g - 1 := by omega
        have b : ¬ (warpOf L g - 1 = warpOf L g - 5) := by omega
        have h2' : ¬ (warpOf L g - 1 = 2) := by omega
        simp only [barCnt, barTotal, Fin.val_one, Nat.mul_one, e1, h2', b, ↓reduceIte,
          Nat.zero_add, hN]
        omega
    · have a : ¬ (2 = warpOf L g - 5) := by omega
      have b : ¬ (2 = warpOf L g - 1) := by omega
      simp [barCnt, barTotal, Correction.bar2Sync, Correction.bar2Arrive, a, b]

/-- **`Cross.BarNoExit`.** -/
theorem barNoExit : BarNoExit L X := by
  intro g y j pc id cnt m hg hy hc hG he hcnt k pc' hx
  have h1 := exit_count hpre hX ht hok hy hG hx
  have h2 := ord_lt hpre hX ht hok hg he
  have hT : barTotal L y id = barTotal L g id := by
    simp only [barTotal, T_eq]
    have : ctaOf L y = ctaOf L g := hc
    rw [this]
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedLoaderWarp)
/-! # The loader warp's warp collectives (`WarpRoleSched` of warp 14)

A thread of warp 14 makes the prologue's four shuffles, then the loader's: one rank broadcast at
each item's head (`Loader.shfls`) and the elections of its sites (`Loader.Counts.elects`), none
of them a warp barrier or a ballot (`loader_noWV`). So its warp collectives before a state are
`collL` (`loader_count`).

The schedule `loadS` is the prologue's shuffle times, then an item table (`tabL`): the head's
broadcast and the elections of the head's four uses in slot 0, the elections of a trip's K and V
uses in the trip's slot, at the loader's offsets (`Time.loader`). On the leader CTA every use
starts with the arrival's election (`r0 = 1`); on the other only the copies elect. After the
items: the tail's election at `+14` on the leader CTA, then times past the exit.

A state of an item is at the schedule's time when it is an election or the head, and earlier
otherwise (`loader_item`, from the per-site check `check_sites`). Every time of the schedule is
even, and so is every loader time but the polls', the arrivals' and the copies' (offset odd), at
which the machine never stops (`loader_tight`); hence the strict clause of a stopped machine. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### Warp collectives: shuffles, elections, warp barriers and ballots -/

/-- A warp barrier or a ballot. -/
@[expose] def isWV (e : Event) : Bool :=
  match e.kind with
  | .warpBar .. | .vote .. => true
  | _ => false

/-- The warp collectives are the shuffles, the elections, the warp barriers and the ballots. -/
theorem warpColl_split (l : List Event) :
    l.countP V5.Progress.isWarpColl =
      l.countP Execution.isShfl + l.countP Loader.isElectE + l.countP isWV := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.countP_cons, ih]
    obtain ⟨pc, k⟩ := e
    cases k <;> simp [V5.Progress.isWarpColl, Execution.isShfl, Loader.isElectE, isWV] <;> omega

theorem isWV_warp {e : Event} (h : isWV e = true) : V5.Progress.isWarpColl e = true := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [isWV, V5.Progress.isWarpColl]

theorem prologue_isWV {e : Event} (h : Prologue.ProKind e.kind) : isWV e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [isWV, Prologue.ProKind]

/-- The prologue's election count is the loader's. -/
theorem elects_pro (l : List Event) :
    l.countP Loader.isElectE = l.countP (fun x => Prologue.isElect x.kind) :=
  List.countP_congr fun x _ => by
    obtain ⟨pc, k⟩ := x
    cases k <;> simp [Loader.isElectE, Prologue.isElect]

/-! ### The count -/

/-- The elections before a state of warp 14. -/
@[expose] def elCntL (L : Launch) (g : Nat) : ThreadD → Nat
  | .inl p => p.site.elects (warpOf L g)
  | .inr (.loader l) => Loader.electOf L g l
  | _ => 0

/-- The warp collectives before a state of warp 14. -/
@[expose] def collL (L : Launch) (g : Nat) (d : ThreadD) : Nat := shflCnt L g d + elCntL L g d

/-! ### The schedule -/

/-- One on an even CTA (the leader of its pair). -/
@[expose] def r0c (c : Nat) : Nat := if c % 2 = 0 then 1 else 0

theorem r0c_eq (L : Launch) (g : Nat) : r0c (ctaOf L g) = Loader.r0 L g := rfl

theorem r0_cases (L : Launch) (g : Nat) : Loader.r0 L g = 0 ∨ Loader.r0 L g = 1 := by
  unfold Loader.r0; split_ifs <;> simp

/-- The loader's item table: on the leader CTA (`r0 = 1`) each use's arrival election `+2`
before its copy elections `+4`, `+6`; the head's broadcast at `0`; bands of 16. -/
@[expose] def tabL : Nat → Sched.ItemTab
  | 1 => ⟨[0, 2, 4, 6, 18, 20, 22, 34, 36, 38, 50, 52], [2, 4, 6, 18, 20], []⟩
  | _ => ⟨[0, 4, 6, 20, 22, 36, 38, 52], [4, 6, 20], []⟩

/-- The prologue's four shuffles. -/
@[expose] def fixL : List Nat := [0, 2, 4, prologue .shfl3]

/-- The tail: the leader's election at `+14`, then past the exit at `+18`. -/
@[expose] def tailL (r0 j : Nat) : Nat := if r0 = 1 ∧ j = 0 then 14 else 20 + 2 * j

/-- The warp collectives' schedule of warp 14. -/
@[expose] def loadS (L : Launch) (c : Nat × Nat) (k : Nat) : Nat :=
  (tabL (r0c c.1)).sched slotTime fixL (tailL (r0c c.1)) (Work.n L) (Tc L c.1) (Tc L c.1) k

theorem tabL_ok (r0 : Nat) : (tabL r0).Ok span := by
  unfold tabL Sched.ItemTab.Ok; split <;> decide

theorem tabL_even (r0 : Nat) : Sched.ItemTab.EvenOk (tabL r0).pre = true ∧
    Sched.ItemTab.EvenOk (tabL r0).trip = true ∧ Sched.ItemTab.EvenOk (tabL r0).post = true := by
  unfold tabL; split <;> decide

theorem tailL_gap (r0 j : Nat) : tailL r0 j + 1 < tailL r0 (j + 1) := by
  unfold tailL
  by_cases h1 : j = 0 <;> by_cases h2 : r0 = 1 <;> simp [h1, h2] <;> omega

theorem loadS_gap (hpre : Pre P L mem0) (c : Nat × Nat) (k : Nat) :
    loadS L c k + 1 < loadS L c (k + 1) := by
  have hn : 1 ≤ Work.n L := by
    have := skOf_eq hpre; have := hpre.skPos
    unfold Work.n Work.sk; omega
  exact Sched.ItemTab.sched_gap slotClock (tabL_ok _) (by decide) (tailL_gap _) hn le_rfl k

theorem loadS_even (c : Nat × Nat) (k : Nat) : loadS L c k % 2 = 0 := by
  obtain ⟨h1, h2, h3⟩ := tabL_even (r0c c.1)
  exact Sched.ItemTab.sched_even slotClock (by decide) h1 h2 h3
    (fun j => by unfold tailL; by_cases h : r0c c.1 = 1 ∧ j = 0 <;> simp [h]) k

theorem tabL_len (L : Launch) (g : Nat) (n : Nat) (hn : n = Work.n L) :
    (tabL (Loader.r0 L g)).len n = 1 + Loader.itemElects L g := by
  subst hn
  unfold Loader.itemElects
  rcases r0_cases L g with h | h <;> rw [h] <;> simp [tabL, Sched.ItemTab.len] <;> ring

/-! ### The sites of an item -/

/-- The region of an item site: the head and the head's uses (1), a trip's uses (2). -/
@[expose] def regionL : Loader.Site → Nat
  | .head => 1
  | .wait u | .elA u | .arrive u | .elC u _ | .copy u _ => if u.trip then 2 else 1
  | _ => 0

/-- The collectives of the region before use `u`. -/
@[expose] def uOff (r0 : Nat) : Loader.UseK → Nat
  | .k0 => 1 | .q0 => r0 + 3 | .q1 => 2 * r0 + 5 | .v0 => 3 * r0 + 7 | .k => 0 | .v => r0 + 2

/-- The collectives of the region before an item site. -/
@[expose] def idxL (r0 : Nat) : Loader.Site → Nat
  | .head => 0
  | .wait u | .elA u => uOff r0 u
  | .arrive u => uOff r0 u + 1
  | .elC u j => uOff r0 u + r0 + j.val
  | .copy u j => uOff r0 u + r0 + j.val + 1
  | _ => 0

/-- The offset of an item site in its slot (`Time.loader`). -/
@[expose] def offL : Loader.Site → Nat
  | .head => 0
  | .wait u => 16 * loaderBand u + 1
  | .elA u => 16 * loaderBand u + 2
  | .arrive u => 16 * loaderBand u + 3
  | .elC u j => 16 * loaderBand u + 4 + 2 * j.val
  | .copy u j => 16 * loaderBand u + 5 + 2 * j.val
  | _ => 0

/-- The item sites. -/
@[expose] def itemSitesL : List Loader.Site :=
  .head :: [Loader.UseK.k0, .q0, .q1, .v0, .k, .v].flatMap fun u =>
    [.wait u, .elA u, .arrive u, .elC u 0, .elC u 1, .copy u 0, .copy u 1]

/-- The sites a thread with `r0` visits: the arrivals on the leader CTA, the copies a use has. -/
@[expose] def validL (r0 : Nat) (s : Loader.Site) : Bool :=
  (!s.leadOnly || r0 == 1) &&
    match s with
    | .elC u j | .copy u j => decide (j.val < u.copies)
    | _ => true

/-- The check of an item site against the item table. -/
@[expose] def siteOkL (r0 : Nat) (s : Loader.Site) : Bool :=
  let l := (tabL r0).rlist (regionL s)
  let a := idxL r0 s
  if loaderKind s == .warp then decide (a < l.length) && l.getD a 0 == offL s
  else (decide (a < l.length) && decide (offL s < l.getD a 0)) || a == l.length

theorem check_sites : ∀ r0 ∈ [0, 1], itemSitesL.all (fun s => !validL r0 s || siteOkL r0 s) := by
  decide

theorem siteOkL_spec {r0 : Nat} {s : Loader.Site} (h : siteOkL r0 s = true) :
    (loaderKind s = .warp → idxL r0 s < ((tabL r0).rlist (regionL s)).length ∧
      ((tabL r0).rlist (regionL s)).getD (idxL r0 s) 0 = offL s) ∧
    (loaderKind s ≠ .warp →
      (idxL r0 s < ((tabL r0).rlist (regionL s)).length ∧
        offL s < ((tabL r0).rlist (regionL s)).getD (idxL r0 s) 0) ∨
      idxL r0 s = ((tabL r0).rlist (regionL s)).length) := by
  unfold siteOkL at h
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · simp only [hk] at h; simpa using h
  · have : (loaderKind s == .warp) = false := by
      cases h' : loaderKind s <;> simp_all
    simp only [this] at h; simpa using h

theorem loaderBand_le (u : Loader.UseK) : loaderBand u ≤ 3 := by cases u <;> decide

theorem offL_lt (s : Loader.Site) : offL s < 64 := by
  cases s <;> simp only [offL] <;> (try have := loaderBand_le ‹Loader.UseK›) <;>
    (try have := (‹Fin 2›).isLt) <;> omega

variable {g : Nat} {l : Loader.D}

/-- The time of an item site. -/
theorem time_itemL {n T : Nat} (hit : l.site.inItem = true) :
    loader n T l = slotTime n l.i (Sched.ItemTab.rslot n l.t (regionL l.site)) (offL l.site) := by
  obtain ⟨s, i, t, a, b, c⟩ := l
  cases s <;> simp only [Loader.Site.inItem, Bool.false_eq_true] at hit
  all_goals (try (rename_i u _; cases u))
  all_goals (try (rename_i u; cases u))
  all_goals simp [loader, loaderUse, loaderSlot, loaderBand, regionL, offL, Sched.ItemTab.rslot,
    Loader.UseK.trip]
  all_goals congr 1; omega

/-- The count of an item site. -/
theorem coll_itemL (hit : l.site.inItem = true) :
    collL L g (.inr (.loader l)) = fixL.length + ((tabL (Loader.r0 L g)).len (Work.n L) * l.i +
      (Sched.ItemTab.rbase (tabL (Loader.r0 L g)) (Work.n L) l.t (regionL l.site) +
        idxL (Loader.r0 L g) l.site)) := by
  rw [tabL_len L g _ rfl]
  obtain ⟨s, i, t, a, b, c⟩ := l
  unfold collL elCntL shflCnt
  rcases r0_cases L g with h | h
  all_goals cases s <;> simp only [Loader.Site.inItem, Bool.false_eq_true] at hit
  all_goals (try (rename_i u _; cases u))
  all_goals (try (rename_i u; cases u))
  all_goals simp only [Loader.shfls, Loader.electOf, Loader.preElects, idxL, uOff, regionL,
    Loader.UseK.trip, Sched.ItemTab.rbase, h, tabL, fixL, List.length_cons, List.length_nil,
    Loader.itemElects]
  all_goals simp
  all_goals ring

/-- **An item site of the loader against the schedule.** -/
theorem loader_item (hn : 1 ≤ Work.n L) (hi : Loader.Inv L g l) (hit : l.site.inItem = true) :
    (loaderKind l.site = .warp →
      loader (Work.n L) (Work.T L g) l = loadS L (warpKey L g) (collL L g (.inr (.loader l)))) ∧
    (loaderKind l.site ≠ .warp →
      loader (Work.n L) (Work.T L g) l < loadS L (warpKey L g) (collL L g (.inr (.loader l)))) := by
  have hiT : l.i < Work.T L g := hi.item hit
  have hmem : l.site ∈ itemSitesL := by
    obtain ⟨s, i, t, a, b, c⟩ := l
    cases s <;> simp only [Loader.Site.inItem, Bool.false_eq_true] at hit
    all_goals (try (rename_i u j; cases u <;> fin_cases j))
    all_goals (try (rename_i u; cases u))
    all_goals simp [itemSitesL]
  have hval : validL (Loader.r0 L g) l.site = true := by
    have hl := hi.lead
    have h1 := hi.one
    obtain ⟨s, i, t, a, b, c⟩ := l
    simp only at hl h1
    cases s <;> simp only [Loader.Site.inItem, Bool.false_eq_true] at hit
    all_goals simp only [validL, Loader.Site.leadOnly, Bool.not_true, Bool.false_or,
      Bool.not_false, Bool.true_or, Bool.true_and, Bool.and_true]
    all_goals (try simp [Loader.r0, hl rfl])
    all_goals (try (rename_i u j; simpa using h1 u j (.inl rfl)))
    all_goals (try (rename_i u j; simpa using h1 u j (.inr rfl)))
  have hchk : siteOkL (Loader.r0 L g) l.site = true := by
    have h := check_sites (Loader.r0 L g) (by rcases r0_cases L g with h | h <;> simp [h])
    rw [List.all_eq_true] at h
    simpa [hval] using h _ hmem
  have hreg : Sched.ItemTab.RegOk (Work.n L) l.t (regionL l.site) := by
    have htr := hi.trip
    obtain ⟨s, i, t, a, b, c⟩ := l
    simp only at htr ⊢
    cases s <;> simp only [Loader.Site.inItem, Bool.false_eq_true] at hit
    all_goals (try (rename_i u _; cases u))
    all_goals (try (rename_i u; cases u))
    all_goals simp [regionL, Loader.UseK.trip, Sched.ItemTab.RegOk, Loader.Site.inTrip] at htr ⊢
    all_goals omega
  have ho : offL l.site < span := (offL_lt _).trans (by decide)
  obtain ⟨hw, hnw⟩ := siteOkL_spec hchk
  unfold loadS
  rw [show (warpKey L g).1 = ctaOf L g from rfl, r0c_eq, coll_itemL hit, time_itemL hit]
  have hT : Tc L (ctaOf L g) = Work.T L g := rfl
  rw [hT]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨ha, hget⟩ := hw hk
    rw [Sched.ItemTab.sched_reg hreg hiT ha, hget]
  · exact Sched.ItemTab.lt_sched_reg slotClock hn hreg hiT le_rfl ho (hnw hk)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedLoaderSched)
/-! # The loader warp's schedule of warp collectives

Warp 14's states are its prologue's, off warp 0's and warp 12's elections, and the loader's
(`loader_state`). Its warp collectives before a state are `collL` (`loader_count`): the
shuffles (`shflJ`), the elections (the prologue's `elects`, `Loader.Counts.elects`), and no
warp barrier or ballot (`loader_noWV`: the prologue's events are of its kinds, the loader's
warp-collective sites continue only on a shuffle or an election). Every state is at the
schedule `loadS` or before it (`loader_time`): the prologue's shuffles at the fixed times, the
item sites by the table (`loader_item`), the setup below the items, the drain, the tail's
election and the exit at the tail's offsets. With the even times and `loader_tight` this is the
role's `WarpRoleSched` (`loaderWarpSched`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem n_pos (hpre : Pre P L mem0) : 1 ≤ Work.n L := by
  have := skOf_eq hpre; have := hpre.skPos
  unfold Work.n Work.sk; omega

theorem loadS_fix (c : Nat × Nat) : loadS L c 0 = 0 ∧ loadS L c 1 = 2 ∧ loadS L c 2 = 4 ∧
    loadS L c 3 = prologue .shfl3 := by
  unfold loadS
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Sched.ItemTab.sched_fix (by decide)] <;> rfl

theorem loadS_base (c : Nat × Nat) (m : Nat) : base ≤ loadS L c (4 + m) :=
  Sched.ItemTab.base_le_sched slotClock (fix := fixL) (by simp [fixL])

/-- The count of a tail site: the items' collectives and the tail's `j` before it. -/
theorem loadS_tail {g : Nat} (j : Nat) :
    loadS L (warpKey L g) (4 + Work.T L g + Work.T L g * Loader.itemElects L g + j) =
      tailTime (Work.n L) (Work.T L g) (tailL (Loader.r0 L g) j) := by
  unfold loadS
  rw [show (warpKey L g).1 = ctaOf L g from rfl, r0c_eq,
    show Tc L (ctaOf L g) = Work.T L g from rfl]
  have hl := tabL_len L g (Work.n L) rfl
  have he : 4 + Work.T L g + Work.T L g * Loader.itemElects L g + j =
      fixL.length + ((tabL (Loader.r0 L g)).len (Work.n L) * Work.T L g + j) := by
    rw [hl]; simp only [fixL, List.length_cons, List.length_nil]; ring
  rw [he, Sched.ItemTab.sched_tail (by rw [Nat.mul_comm]; omega)]
  congr 2
  rw [Nat.mul_comm]; omega

/-- The tail's collectives before a tail site of the loader. -/
@[expose] def tailJ (r0 : Nat) : Loader.Site → Nat
  | .arriveTail => 1
  | .exit => r0
  | _ => 0

theorem coll_tailL {g : Nat} {l : Loader.D} (h : l.site.inItem = false)
    (hs : l.site ≠ .setMaxReg) :
    collL L g (.inr (.loader l)) = 4 + Work.T L g + Work.T L g * Loader.itemElects L g +
      tailJ (Loader.r0 L g) l.site := by
  obtain ⟨s, i, t, a, b, c⟩ := l
  cases s <;> simp_all [collL, shflCnt, elCntL, Loader.shfls, Loader.electOf, tailJ,
    Loader.Site.inItem] <;> ring

/-- The loader's times are even but at the polls, the arrivals and the copies. -/
theorem loader_even {n T : Nat} {l : Loader.D}
    (h : ¬ ((∃ u, l.site = .wait u) ∨ (∃ u, l.site = .arrive u) ∨ ∃ u jj, l.site = .copy u jj)) :
    loader n T l % 2 = 0 := by
  obtain ⟨s, i, t, a, b, c⟩ := l
  cases s <;> simp only [loader, loaderUse, tailTime, bandL]
  all_goals first
    | decide
    | exact slot_even (by omega)
    | (exfalso; apply h; simp)

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- A state of warp 14: a prologue state off the elections, or a loader state. -/
theorem loader_state {g k : Nat} {d : ThreadD} (hg : g < L.threads) (hw : warpOf L g = 14)
    (hk : k ≤ (X.tr g).length) (hσ : St L X g k = some (some d)) :
    (∃ s, d = .inl ⟨s⟩ ∧ (∀ e, s ≠ .elect e) ∧ (∀ j, s ≠ .init j) ∧ s ≠ .elect12 ∧
      s ≠ .init320) ∨ ∃ l, d = .inr (.loader l) := by
  obtain ⟨-, hinv, hw'⟩ := state_facts hpre hX ht hok hg hk hσ
  rcases role_cases hw' with ⟨⟨s⟩, rfl⟩ | ⟨h', -⟩ | ⟨-, l, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩ |
      ⟨h', -⟩ | ⟨h', h'', -⟩
  · have hi : Prologue.Inv L g ⟨s⟩ := hinv
    refine .inl ⟨s, rfl, fun e he => ?_, fun j hj => ?_, fun h => ?_, fun h => ?_⟩
    · have := hi.warp0 (.inl ⟨e, he⟩); omega
    · have := hi.warp0 (.inr ⟨j, hj⟩); omega
    · have := hi.warp12 (.inl h); omega
    · have := hi.warp12 (.inr h); omega
  all_goals (try omega)
  exact .inr ⟨l, rfl⟩

/-- **Warp 14 makes no warp barrier and no ballot** before a followed state. -/
theorem loader_noWV {g k j : Nat} {d d' : ThreadD} {e : Event} (hg : g < L.threads)
    (hw : warpOf L g = 14) (hjk : j < k) (hσ : St L X g k = some (some d))
    (hσj : St L X g j = some (some d')) (he : X.get (g, j) = some e) : isWV e = false := by
  have hjl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases loader_state hpre hX ht hok hg hw hjl.le hσj with ⟨s, rfl, -⟩ | ⟨l, rfl⟩
  · have hE := pro_event hpre hX he hσj
      (fun f h => not_ub hpre hX ht hok hg hσj he e.pc f (by rw [← h]))
    exact prologue_isWV hE.proKind
  · by_contra hv
    have hv : isWV e = true := by simpa using hv
    have hkind := (fired_kind hpre hX hok hg hσj he).1
    rw [isWV_warp hv] at hkind
    obtain ⟨d'', hσ'⟩ := V5.Frame.stateAt_live (C := code L) ht hg hσ (show j + 1 ≤ k by omega)
    have hs := loader_succ he hσj
    change St L X g (j + 1) = _ at hσ'
    rw [hs] at hσ'
    obtain ⟨site, i, t, a, b, c⟩ := l
    obtain ⟨pc, kk⟩ := e
    cases site <;> simp [nextKind, loaderKind] at hkind <;> cases kk <;> simp [isWV] at hv <;>
      simp [Loader.next] at hσ'

/-- **The warp collectives before a state of warp 14.** -/
theorem loader_count {g k : Nat} {d : ThreadD} (hg : g < L.threads) (hw : warpOf L g = 14)
    (hk : k ≤ (X.tr g).length) (hσ : St L X g k = some (some d)) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl = collL L g d := by
  rw [warpColl_split]
  have hwv : ((X.tr g).take k).countP isWV = 0 := by
    rw [V5.Progress.countP_take_congr (q := fun _ => false) ht hg hσ
      (fun hj hσj he => loader_noWV hpre hX ht hok hg hw hj hσ hσj he)]
    simp
  have hsh := (runInv_at hpre hX ht hok (shflJ_run hpre hg) hg hk hσ).2.1
  obtain ⟨hJ, -, -⟩ := state_facts hpre hX ht hok hg hk hσ
  rcases loader_state hpre hX ht hok hg hw hk hσ with ⟨s, rfl, -⟩ | ⟨l, rfl⟩
  · rw [hwv, hsh, elects_pro, hJ.2.1 (by omega)]; rfl
  · rw [hwv, hsh, (show Loader.Counts L g l _ from hJ).elects]; rfl

/-- **Every state of warp 14 against the schedule.** -/
theorem loader_time {g k : Nat} {d : ThreadD} (hg : g < L.threads) (hw : warpOf L g = 14)
    (hk : k ≤ (X.tr g).length) (hσ : St L X g k = some (some d)) :
    (nextKind d = .warp → stateTime L g d = loadS L (warpKey L g) (collL L g d)) ∧
    (nextKind d ≠ .warp → stateTime L g d < loadS L (warpKey L g) (collL L g d)) := by
  obtain ⟨-, hinv, -⟩ := state_facts hpre hX ht hok hg hk hσ
  have hf := loadS_fix (L := L) (warpKey L g)
  simp only [prologue] at hf
  rcases loader_state hpre hX ht hok hg hw hk hσ with ⟨s, rfl, h1, h2, h3, h4⟩ | ⟨l, rfl⟩
  · have hb := loadS_base (L := L) (warpKey L g) 0
    cases s
    all_goals (try exact absurd rfl (h1 _))
    all_goals (try exact absurd rfl (h2 _))
    all_goals (try exact absurd rfl h3)
    all_goals (try exact absurd rfl h4)
    all_goals simp only [stateTime, prologue, collL, shflCnt, elCntL, Prologue.Site.shfls,
      Prologue.Site.elects, hw, nextKind, prologueKind, hf, clArriveT, clWaitT] at hb ⊢
    all_goals simp [base] at hb ⊢
    all_goals omega
  · have hi : Loader.Inv L g l := hinv
    by_cases hit : l.site.inItem = true
    · exact loader_item (n_pos hpre) hi hit
    have hl := hi.lead
    by_cases hs0 : l.site = .setMaxReg
    · obtain ⟨site, i, t, a, b, c⟩ := l
      simp only at hs0
      subst hs0
      have := loadS_base (L := L) (warpKey L g) 0
      refine ⟨fun h => absurd h (by simp [nextKind, loaderKind]), fun _ => ?_⟩
      simp only [stateTime, loader, collL, shflCnt, elCntL, Loader.shfls,
        Loader.electOf, Nat.add_zero, base, regT] at this ⊢
      omega
    simp only [stateTime, nextKind]
    rw [coll_tailL (by simpa using hit) hs0, loadS_tail]
    obtain ⟨site, i, t, a, b, c⟩ := l
    simp only at hl hs0 ⊢
    cases site <;> simp only [Loader.Site.inItem, not_true_eq_false] at hit
    all_goals (try exact absurd rfl hs0)
    all_goals simp only [Loader.Site.leadOnly, true_implies] at hl
    all_goals simp only [loaderKind, loader, tailJ, tailL, Loader.r0, hl, ne_eq, reduceCtorEq,
      not_false_eq_true, true_implies, IsEmpty.forall_iff, and_true, true_and, and_self,
      ↓reduceIte, not_true_eq_false]
    all_goals (try (split_ifs <;> exact Progress.Time.tail_lt (by omega)))
    all_goals (apply Progress.Time.tail_lt; by_cases hr : Work.rank L g = 0 <;> simp [hr])

/-- **The loader warp's schedule of warp collectives.** -/
theorem loaderWarpSched : WarpRoleSched L X (· = 14) := by
  refine ⟨loadS L, warpSched_of hpre hX hok (fun g d => collL L g d)
    (fun hg hG hk hσ => loader_count hpre hX ht hok hg hG hk hσ)
    (fun hg hG hk hσ => loader_time hpre hX ht hok hg hG hk hσ) ?_
    (fun c k => loadS_gap hpre c k)⟩
  intro g d e hg hG h0 hσ he hp
  have hlen := V5.Progress.len_pos_of_stop h0
  have hk : (X.tr g).length - 1 ≤ (X.tr g).length := Nat.sub_le _ 1
  have hnk : nextKind d ≠ .warp := by
    intro h
    have := (fired_kind hpre hX hok hg hσ he).1
    simp [h, hp] at this
  have hlt := (loader_time hpre hX ht hok hg hG hk hσ).2 hnk
  have he2 := loadS_even (L := L) (warpKey L g) (collL L g d)
  rcases loader_state hpre hX ht hok hg hG hk hσ with ⟨s, rfl, -⟩ | ⟨l, rfl⟩
  · have he1 := even_time (L := L) (g := g) (.inl ⟨s⟩) (by simp) (by simp) (by simp) (by simp)
    omega
  · by_cases hodd : (∃ u, l.site = .wait u) ∨ (∃ u, l.site = .arrive u) ∨
        ∃ u jj, l.site = .copy u jj
    · have := loader_tight hpre hX hok hg he hσ hodd
      rw [Nat.sub_add_cancel hlen] at this
      exact absurd h0 this
    · have he1 := loader_even (n := Work.n L) (T := Work.T L g) hodd
      change loader (Work.n L) (Work.T L g) l < _ at hlt
      show loader (Work.n L) (Work.T L g) l + 1 < _
      omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedLoaderExit)
/-! # The loader warp's counts at the exit (`Cross.WarpExitAgree`, `Cross.WarpExitAbove`)

Both premises follow from a schedule of the warp collectives of a group of warps (`WarpSchedG`)
and two facts of the group's times (`warpExit_of_sched`):

* every lane exits at one time (`heq`);
* every state at a warp collective is earlier than the exit of every lane of its warp (`hlt`).

Two lanes exiting with counts `c < c'`: the second made its `c`-th collective at a state of time
`S c`, earlier than its exit, which is the first lane's exit, earlier than `S c` (the first's
next collective). A lane at a warp collective with count `c` no below an exiting lane's `c'`:
its time `S c ≥ S c'` is after the exit, but it is earlier.

For warp 14 the exit is at `tailTime … 18`, after the prologue, the items' slots and the tail's
election at `+14` (`loaderWarpExitAgree`, `loaderWarpExitAbove`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The event at which a count passes `c`. -/
theorem exists_nth {α : Type} {p : α → Bool} : ∀ {l : List α} {c : Nat}, c < l.countP p →
    ∃ j, ∃ h : j < l.length, (l.take j).countP p = c ∧ p l[j] = true
  | [], c, h => by simp at h
  | a :: l, c, h => by
    by_cases ha : p a = true
    · rcases c with _ | c
      · exact ⟨0, by simp, by simp, by simpa using ha⟩
      · rw [List.countP_cons_of_pos ha] at h
        obtain ⟨j, hj, h1, h2⟩ := exists_nth (p := p) (l := l) (c := c) (by omega)
        exact ⟨j + 1, by simp; omega, by simp [List.countP_cons_of_pos ha, h1], by simpa using h2⟩
    · rw [List.countP_cons_of_neg ha] at h
      obtain ⟨j, hj, h1, h2⟩ := exists_nth (p := p) (l := l) (c := c) h
      exact ⟨j + 1, by simp; omega, by simp [List.countP_cons_of_neg ha, h1], by simpa using h2⟩

theorem sameWarp_symm {g h : Nat} (hs : SameWarp L g h) : SameWarp L h g := by
  obtain ⟨⟨hg, hh, hc⟩, hw⟩ := hs
  exact ⟨⟨hh, hg, hc.symm⟩, hw.symm⟩

theorem sameWarp_warp {g h : Nat} (hs : SameWarp L g h) : warpOf L h = warpOf L g :=
  (congrArg Prod.snd (warpKey_eq hs)).symm

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)

/-- The exit times of a group of warps: one per warp, after every warp collective. -/
structure ExitTimes (L : Launch) (X : Execution) (Grp : Nat → Prop) : Prop where
  grp : ∀ {g h : Nat}, SameWarp L g h → Grp g → Grp h
  lt : ∀ {g h k k' : Nat} {d d' : ThreadD}, SameWarp L g h → Grp g → k ≤ (X.tr g).length →
    St L X g k = some (some d) → nextKind d = .warp → k' ≤ (X.tr h).length →
    St L X h k' = some (some d') → (code L h).pc d' = Ref.Sites.exit_0 →
    stateTime L g d < stateTime L h d'
  eq : ∀ {g h k k' : Nat} {d d' : ThreadD}, SameWarp L g h → Grp g → k ≤ (X.tr g).length →
    St L X g k = some (some d) → (code L g).pc d = Ref.Sites.exit_0 → k' ≤ (X.tr h).length →
    St L X h k' = some (some d') → (code L h).pc d' = Ref.Sites.exit_0 →
    stateTime L g d = stateTime L h d'

include hpre hX ht hok in
theorem exit_lt {Grp : Nat → Prop} {S : Nat × Nat → Nat → Nat} (hs : WarpSchedG L X Grp S)
    (hE : ExitTimes L X Grp) {g h k k' pc pc' : Nat} {d d' : ThreadD} (hG : Grp g)
    (hsw : SameWarp L g h) (hσ : St L X g k = some (some d)) (hσ' : St L X h k' = some (some d'))
    (he : X.get (g, k) = some ⟨pc, .exit⟩) (he' : X.get (h, k') = some ⟨pc', .exit⟩) :
    ¬ ((X.tr g).take k).countP V5.Progress.isWarpColl <
        ((X.tr h).take k').countP V5.Progress.isWarpColl := by
  intro hc
  have hg := hsw.1.1
  have hh := hsw.1.2.1
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hk' : k' < (X.tr h).length := (List.getElem?_eq_some_iff.mp he').1
  obtain ⟨j, hj, h1, h2⟩ := exists_nth hc
  rw [List.length_take] at hj
  have hjk : j < k' := by omega
  rw [List.take_take, Nat.min_eq_left hjk.le] at h1
  rw [List.getElem_take] at h2
  obtain ⟨dj, hσj⟩ := V5.Frame.stateAt_live (C := code L) ht hh hσ' hjk.le
  have hej : X.get (h, j) = some (X.tr h)[j] :=
    List.getElem?_eq_getElem (show j < (X.tr h).length by omega)
  have hG' := hE.grp hsw hG
  have hat : stateTime L _ _ = _ := hs.sched.atEv hh hG' hσj hej h2
  have hkind := (fired_kind hpre hX hok hh hσj hej).1
  rw [h2] at hkind
  have hlt := hE.lt ⟨⟨hh, hh, rfl⟩, rfl⟩ hG'
    (hjk.le.trans hk'.le) hσj (beq_iff_eq.mp hkind.symm) hk'.le hσ' (Lag.exit_pc hpre hX he' hσ')
  have hnon : stateTime L _ _ < _ := hs.sched.nonEv hg hG hσ he rfl
  have heq := hE.eq hsw hG hk.le hσ (Lag.exit_pc hpre hX he hσ) hk'.le hσ'
    (Lag.exit_pc hpre hX he' hσ')
  rw [h1, ← warpKey_eq hsw] at hat
  omega

include hpre hX ht hok in
/-- **Lanes of a group exit with one count of warp collectives.** -/
theorem exitAgree_of {Grp : Nat → Prop} {S : Nat × Nat → Nat → Nat}
    (hs : WarpSchedG L X Grp S) (hE : ExitTimes L X Grp) :
    ∀ {g h k k' pc pc' : Nat} {d d' : ThreadD}, Grp g → SameWarp L g h →
      St L X g k = some (some d) → St L X h k' = some (some d') →
      X.get (g, k) = some ⟨pc, .exit⟩ → X.get (h, k') = some ⟨pc', .exit⟩ →
      ((X.tr g).take k).countP V5.Progress.isWarpColl =
          ((X.tr h).take k').countP V5.Progress.isWarpColl := by
  intro g h k k' pc pc' d d' hG hsw hσ hσ' he he'
  have h1 := exit_lt hpre hX ht hok hs hE hG hsw hσ hσ' he he'
  have h2 := exit_lt hpre hX ht hok hs hE (hE.grp hsw hG) (sameWarp_symm hsw) hσ' hσ he' he
  omega

include hpre hX in
/-- **A lane of a group at a warp collective has made fewer than an exiting lane of its warp.** -/
theorem exitAbove_of {Grp : Nat → Prop} {S : Nat × Nat → Nat → Nat}
    (hs : WarpSchedG L X Grp S) (hE : ExitTimes L X Grp) :
    ∀ {g h k pc : Nat} {d d' : ThreadD}, Grp g → SameWarp L g h →
      St L X g (X.tr g).length = some (some d) → nextKind d = .warp →
      St L X h k = some (some d') → X.get (h, k) = some ⟨pc, .exit⟩ →
      (X.tr g).countP V5.Progress.isWarpColl < ((X.tr h).take k).countP V5.Progress.isWarpColl := by
  intro g h k pc d d' hG hsw hσ hk hσ' he'
  have hg := hsw.1.1
  have hh := hsw.1.2.1
  have hk' : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp he').1
  by_contra hc
  have hat := hs.endAt hg hG hσ hk
  have hnon : stateTime L _ _ < _ := hs.sched.nonEv hh (hE.grp hsw hG) hσ' he' rfl
  have hle := V5.Progress.sched_le hs.sched.mono (warpKey L g)
    (show ((X.tr h).take k).countP V5.Progress.isWarpColl ≤ (X.tr g).countP V5.Progress.isWarpColl
        by omega)
  have hlt := hE.lt hsw hG le_rfl hσ hk hk'.le hσ' (Lag.exit_pc hpre hX he' hσ')
  rw [← warpKey_eq hsw] at hnon
  omega

/-! ### Warp 14 -/

theorem T_same {g h : Nat} (hsw : SameWarp L g h) : Work.T L h = Work.T L g := by
  have := congrArg Prod.fst (warpKey_eq hsw)
  simp only [warpKey] at this
  rw [show Work.T L g = Tc L (ctaOf L g) from rfl, show Work.T L h = Tc L (ctaOf L h) from rfl,
    this]

theorem rslot_leL {g : Nat} {l : Loader.D} (hi : Loader.Inv L g l)
    (hit : l.site.inItem = true) :
    Sched.ItemTab.rslot (Work.n L) l.t (regionL l.site) ≤ Work.n L := by
  have htr := hi.trip
  obtain ⟨s, i, t, a, b, c⟩ := l
  simp only at htr ⊢
  cases s <;> simp only [Loader.Site.inItem, Bool.false_eq_true] at hit
  all_goals (try (rename_i u _; cases u))
  all_goals (try (rename_i u; cases u))
  all_goals simp [regionL, Loader.UseK.trip, Sched.ItemTab.rslot, Loader.Site.inTrip] at htr ⊢
  all_goals omega

include hpre hX ht hok in
/-- The exit of a lane of warp 14: the loader's exit site. -/
theorem loader_exit_site {h k : Nat} {d : ThreadD} (hh : h < L.threads) (hw : warpOf L h = 14)
    (hk : k ≤ (X.tr h).length) (hσ : St L X h k = some (some d))
    (hpc : (code L h).pc d = Ref.Sites.exit_0) :
    stateTime L h d = tailTime (Work.n L) (Work.T L h) 18 := by
  rcases loader_state hpre hX ht hok hh hw hk hσ with ⟨s, rfl, -⟩ | ⟨l, rfl⟩
  · exact absurd hpc (Prologue.site_ne_exit s)
  · have hs := Loader.site_exit l.site hpc
    obtain ⟨site, i, t, a, b, c⟩ := l
    simp only at hs
    subst hs
    rfl

include hpre hX ht hok in
theorem loaderExitTimes : ExitTimes L X (fun g => warpOf L g = 14) where
  grp hsw hG := (sameWarp_warp hsw).trans hG
  lt := by
    intro g h k k' d d' hsw hG hk hσ hkd hk' hσ' hpc
    have hh := hsw.1.2.1
    rw [loader_exit_site hpre hX ht hok hh ((sameWarp_warp hsw).trans hG) hk' hσ' hpc,
      T_same hsw]
    obtain ⟨-, hinv, -⟩ := state_facts hpre hX ht hok hsw.1.1 hk hσ
    rcases loader_state hpre hX ht hok hsw.1.1 hG hk hσ with ⟨s, rfl, -⟩ | ⟨l, rfl⟩
    · exact ((Progress.Time.prologue_lt_reg s).trans (by decide)).trans_le Progress.Time.base_le
    · have hi : Loader.Inv L g l := hinv
      change loader _ _ l < _
      by_cases hit : l.site.inItem = true
      · rw [time_itemL hit]
        exact Progress.Time.lt_tail (rslot_leL hi hit) (hi.item hit) ((offL_lt _).trans (by decide))
      · obtain ⟨site, i, t, a, b, c⟩ := l
        cases site <;> simp only [Loader.Site.inItem, not_true_eq_false] at hit <;>
          simp only [nextKind, loaderKind, reduceCtorEq] at hkd
        exact Progress.Time.tail_lt (by decide)
  eq := by
    intro g h k k' d d' hsw hG hk hσ hpc hk' hσ' hpc'
    rw [loader_exit_site hpre hX ht hok hsw.1.1 hG hk hσ hpc,
      loader_exit_site hpre hX ht hok hsw.1.2.1 ((sameWarp_warp hsw).trans hG) hk' hσ' hpc',
      T_same hsw]

include hpre hX ht hok in
/-- **`Cross.WarpExitAgree` for the lanes of warp 14.** -/
theorem loaderWarpExitAgree : ∀ {g h k k' pc pc' : Nat} {d d' : ThreadD}, warpOf L g = 14 →
    SameWarp L g h → St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (g, k) = some ⟨pc, .exit⟩ → X.get (h, k') = some ⟨pc', .exit⟩ →
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
        ((X.tr h).take k').countP V5.Progress.isWarpColl := by
  obtain ⟨S, hs⟩ := loaderWarpSched hpre hX ht hok
  exact exitAgree_of hpre hX ht hok hs (loaderExitTimes hpre hX ht hok)

include hpre hX ht hok in
/-- **`Cross.WarpExitAbove` for the lanes of warp 14.** -/
theorem loaderWarpExitAbove : ∀ {g h k pc : Nat} {d d' : ThreadD}, warpOf L g = 14 →
    SameWarp L g h → St L X g (X.tr g).length = some (some d) → nextKind d = .warp →
    St L X h k = some (some d') → X.get (h, k) = some ⟨pc, .exit⟩ →
    (X.tr g).countP V5.Progress.isWarpColl < ((X.tr h).take k).countP V5.Progress.isWarpColl := by
  obtain ⟨S, hs⟩ := loaderWarpSched hpre hX ht hok
  exact exitAbove_of hpre hX hs (loaderExitTimes hpre hX ht hok)

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedMmaWarpTab)
/-! # The MMA warp's item table of warp collectives

A thread of warp 12 makes the prologue's four shuffles and its election (before the handshake
barrier's initialization), then the Q descriptor's broadcast `shflQ`, then per item the constant
broadcasts and the elections of its sites: before the trip loop three broadcasts and five
elections in slot 0, per trip six and eight in the trip's slot, after the loop five and seven
in slot `n` (`Mma.shA`, `Mma.elA`: `6 n + 2` and `8 n + 4` per item). The table `tabM` lists
their offsets in the MMA warp's band (`100 + mmaOff`), in program order.

An item site of region `k` has `idxM s` of the region's collectives before it, read off the
count formulas (`shA s + elA s` less the `shflQ` and the eight before the loop); the check over
every site (`check_sitesM`, by evaluation) compares each with the table: a broadcast or an
election is the table's entry, every other site is before it or past the region's last. The
MMAs' offsets are odd (one per MMA after the election), the others even (`check_evenM`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The MMA warp's item table: the offsets of its broadcasts and elections in its band. -/
@[expose] def tabM : Sched.ItemTab :=
  ⟨[104, 106, 108, 120, 126, 128, 140, 144],
    [104, 106, 108, 110, 124, 126, 136, 142, 144, 146, 160, 164, 174, 178],
    [100, 104, 112, 114, 116, 118, 132, 138, 140, 142, 156, 160]⟩

/-- The prologue's four shuffles and election, the Q descriptor's broadcast. -/
@[expose] def fixM : List Nat := [0, 2, 4, 6, prologue .shfl3, shflQT]

/-- The tail, past the exit at `+3024`. -/
@[expose] def tailM (j : Nat) : Nat := 3030 + 2 * j

/-- The warp collectives' schedule of warp 12: on the odd CTA no item. -/
@[expose] def mmaS (L : Launch) (c : Nat × Nat) (k : Nat) : Nat :=
  tabM.sched slotTime fixM tailM (Work.n L) (if c.1 % 2 = 0 then Tc L c.1 else 0) (Tc L c.1) k

theorem tabM_ok : tabM.Ok span := by unfold tabM Sched.ItemTab.Ok; decide

theorem mmaS_gap (hpre : Pre P L mem0) (c : Nat × Nat) (k : Nat) :
    mmaS L c k + 1 < mmaS L c (k + 1) :=
  Sched.ItemTab.sched_gap slotClock tabM_ok (by decide) (fun j => by unfold tailM; omega)
    (n_pos hpre) (by split_ifs <;> omega) k

theorem mmaS_even (c : Nat × Nat) (k : Nat) : mmaS L c k % 2 = 0 :=
  Sched.ItemTab.sched_even slotClock (by decide) (by decide) (by decide) (by decide)
    (fun j => by unfold tailM; omega) k

theorem tabM_len {n : Nat} (hn : 1 ≤ n) : tabM.len n = 14 * n + 6 := by
  simp only [Sched.ItemTab.len, tabM, List.length_cons, List.length_nil]
  omega

/-! ### The sites of an item -/

/-- The region's collectives before an item site. -/
@[expose]
def idxM (s : Mma.Site) : Nat := Mma.shA s + Mma.elA s - 1 - (if Mma.region s = 1 then 0 else 8)

/-- The offset of an MMA warp site in its slot. -/
@[expose] def offM (s : Mma.Site) : Nat := 100 + mmaOff s

/-- The check of an item site against the item table. -/
@[expose] def siteOkM (s : Mma.Site) : Bool :=
  let k := Mma.region s
  let l := tabM.rlist k
  let a := idxM s
  k == 0 ||
    (decide (1 + (if k = 1 then 0 else 8) ≤ Mma.shA s + Mma.elA s) &&
      s.loop == (if k = 1 then 0 else 1) &&
      if mmaKind s == .warp then decide (a < l.length) && l.getD a 0 == offM s
      else (decide (a < l.length) && decide (offM s < l.getD a 0)) || a == l.length)

theorem check_sitesM : Mma.allSites.all siteOkM = true := by decide +kernel

/-- The MMAs' offsets are odd, the other sites' even. -/
theorem check_evenM : Mma.allSites.all (fun s => s.isMma || mmaOff s % 2 == 0) = true := by
  decide +kernel

theorem siteOkM_of (s : Mma.Site) : siteOkM s = true :=
  List.all_eq_true.mp check_sitesM s (Mma.mem_allSites s)

theorem itemSite_region {s : Mma.Site} (h : Mma.ItemSite s) :
    Mma.region s = 1 ∨ Mma.region s = 2 ∨ Mma.region s = 3 := by
  cases s <;> simp only [Mma.ItemSite] at h <;>
    (repeat' (first | revert ‹Fin _› | revert ‹Bool›)) <;> decide

/-- The facts of an item site from the check. -/
theorem siteOkM_spec {s : Mma.Site} (hk : Mma.region s ≠ 0) :
    1 + (if Mma.region s = 1 then 0 else 8) ≤ Mma.shA s + Mma.elA s ∧
    s.loop = (if Mma.region s = 1 then 0 else 1) ∧
    (mmaKind s = .warp → idxM s < (tabM.rlist (Mma.region s)).length ∧
      (tabM.rlist (Mma.region s)).getD (idxM s) 0 = offM s) ∧
    (mmaKind s ≠ .warp →
      (idxM s < (tabM.rlist (Mma.region s)).length ∧
        offM s < (tabM.rlist (Mma.region s)).getD (idxM s) 0) ∨
      idxM s = (tabM.rlist (Mma.region s)).length) := by
  have h := siteOkM_of s
  unfold siteOkM at h
  simp only [show (Mma.region s == 0) = false from by simpa using hk, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun hw => ?_, fun hw => ?_⟩
  · simp only [hw, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h3
    exact h3
  · simp only [hw, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h3
    exact h3

/-- The slot of an item site's region. -/
theorem time_itemM {n T : Nat} {d : Mma.D} (hs : Mma.ItemSite d.site) :
    mma n T d = slotTime n d.i (Sched.ItemTab.rslot n d.t (Mma.region d.site)) (offM d.site) := by
  rw [Mma.time_item_eq d hs]
  unfold mmaAt offM
  rcases itemSite_region hs with h | h | h <;> simp [h, Sched.ItemTab.rslot]

/-- The count of an item site. -/
theorem coll_itemM {d : Mma.D} (hn : 1 ≤ Work.n L) (hs : Mma.ItemSite d.site)
    (htr : Mma.TripOk L d) :
    4 + Mma.cnt L Mma.shA 6 2 d + (1 + Mma.cnt L Mma.elA 8 4 d) =
      fixM.length + (tabM.len (Work.n L) * d.i +
        (Sched.ItemTab.rbase tabM (Work.n L) d.t (Mma.region d.site) + idxM d.site)) := by
  have hk := itemSite_region hs
  obtain ⟨h1, h2, -⟩ := siteOkM_spec (s := d.site) (by omega)
  rw [tabM_len hn]
  have htn : Mma.trips L = Work.n L := rfl
  obtain ⟨n', hn'⟩ : ∃ n', Work.n L = n' + 1 := ⟨Work.n L - 1, by omega⟩
  unfold Mma.TripOk at htr
  unfold Mma.cnt idxM
  rw [h2, htn, hn']
  simp only [fixM, List.length_cons, List.length_nil]
  rw [htn, hn'] at htr
  rcases hk with hk | hk | hk <;> rw [hk] at h1 htr ⊢ <;>
    simp [Sched.ItemTab.rbase, tabM] at h1 htr ⊢
  · ring_nf; omega
  · ring_nf; omega
  · rw [show d.t = n' by omega]; ring_nf; omega

/-- **An item site of the MMA warp against the schedule.** -/
theorem mma_item (hpre : Pre P L mem0) {g : Nat} {d : Mma.D} (hi : Mma.Inv L g d)
    (hs : Mma.ItemSite d.site) :
    (mmaKind d.site = .warp → mma (Work.n L) (Work.T L g) d =
      mmaS L (warpKey L g) (4 + Mma.cnt L Mma.shA 6 2 d + (1 + Mma.cnt L Mma.elA 8 4 d))) ∧
    (mmaKind d.site ≠ .warp → mma (Work.n L) (Work.T L g) d <
      mmaS L (warpKey L g) (4 + Mma.cnt L Mma.shA 6 2 d + (1 + Mma.cnt L Mma.elA 8 4 d))) := by
  have hn := n_pos hpre
  obtain ⟨hw0, hr0⟩ := hi.i hs
  have hiT : d.i < Work.T L g := (Work.mma_work_lt hpre).mp hw0
  have hk := itemSite_region hs
  obtain ⟨-, -, hw, hnw⟩ := siteOkM_spec (s := d.site) (by omega)
  have hreg : Sched.ItemTab.RegOk (Work.n L) d.t (Mma.region d.site) := by
    have htr := hi.trip
    unfold Mma.TripOk at htr
    rcases hk with hk | hk | hk <;> rw [hk] at htr ⊢
    · exact .inl rfl
    · exact .inr (.inl ⟨rfl, htr⟩)
    · exact .inr (.inr rfl)
  have ho : offM d.site < span := by
    have := mmaOff_lt d.site; unfold offM; simp only [span]; omega
  unfold mmaS
  have hc : (warpKey L g).1 % 2 = 0 := hr0
  rw [Sched.ite_yes hc, show Tc L (warpKey L g).1 = Work.T L g from rfl, coll_itemM hn hs hi.trip,
    time_itemM hs]
  refine ⟨fun hk' => ?_, fun hk' => ?_⟩
  · obtain ⟨ha, hget⟩ := hw hk'
    rw [Sched.ItemTab.sched_reg hreg hiT ha, hget]
  · exact Sched.ItemTab.lt_sched_reg slotClock hn hreg hiT le_rfl ho (hnw hk')

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedMmaWarp)
/-! # The MMA warp's schedule of warp collectives (`WarpRoleSched` of warp 12)

Warp 12's states are its prologue's, off warp 0's elections, and the MMA warp's (`mma_state`).
Its warp collectives before a state are `collM` (`mma_count`): the shuffles (`shflJ`: the
prologue's four, `shflQ`, `Mma.shA`), the elections (the prologue's one, `Mma.Counts.elects`),
and no warp barrier or ballot (`mma_noWV`). Every state is at the schedule `mmaS` or before it
(`mma_time`): the prologue's collectives and `shflQ` at the fixed times, the item sites by the
table (`mma_item`), the exit stage in the tail (past the items: `Counts.done` on the leader CTA,
no item on the other). The times of the schedule are even, and so are the MMA warp's but the
MMAs', at which the machine never stops (`Mma.next` continues on every event); hence the strict
clause of a stopped machine (`mmaWarpSched`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The elections before a state of warp 12. -/
@[expose] def elCntM (L : Launch) (g : Nat) : ThreadD → Nat
  | .inl p => p.site.elects (warpOf L g)
  | .inr (.mma m) => 1 + Mma.cnt L Mma.elA 8 4 m
  | _ => 0

/-- The warp collectives before a state of warp 12. -/
@[expose] def collM (L : Launch) (g : Nat) (d : ThreadD) : Nat := shflCnt L g d + elCntM L g d

theorem elects_mma (l : List Event) : l.countP Loader.isElectE = l.countP Mma.isElectE :=
  List.countP_congr fun x _ => by
    obtain ⟨pc, k⟩ := x
    cases k <;> simp [Loader.isElectE, Mma.isElectE]

theorem mmaS_fix (c : Nat × Nat) : mmaS L c 0 = 0 ∧ mmaS L c 1 = 2 ∧ mmaS L c 2 = 4 ∧
    mmaS L c 3 = 6 ∧ mmaS L c 4 = prologue .shfl3 ∧ mmaS L c 5 = shflQT := by
  unfold mmaS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Sched.ItemTab.sched_fix (by decide)] <;> rfl

/-- The MMA warp's times are even but at the MMAs. -/
theorem mma_even {n T : Nat} {d : Mma.D} (h : d.site.isMma = false) : mma n T d % 2 = 0 := by
  have he := List.all_eq_true.mp check_evenM d.site (Mma.mem_allSites _)
  simp only [h, Bool.false_or, beq_iff_eq] at he
  by_cases hs : Mma.ItemSite d.site
  · rw [time_itemM hs]
    exact slot_even (by unfold offM; omega)
  · obtain ⟨s, i, t, b⟩ := d
    cases s <;> simp only [Mma.ItemSite, not_true_eq_false, not_false_eq_true] at hs
    all_goals simp only [mma, mmaTail, tailTime]
    all_goals first | decide | exact slot_even (by omega)

-- (`mma_succ` is in Ref/FactsSoftAccept.)

theorem coll_phase0 {g : Nat} {s : Mma.Site} {t : Nat} {b : Value}
    (h : s.phase = 0) : collM L g (.inr (.mma ⟨s, 0, t, b⟩)) = 5 := by
  cases s <;> (try simp [Mma.Site.phase] at h) <;>
    simp [collM, shflCnt, elCntM, Mma.shfls, Mma.cnt, Mma.shA, Mma.elA, Mma.Site.after,
      Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord, Mma.Site.phase]

theorem coll_tailM {g : Nat} {s : Mma.Site} {i t : Nat} {b : Value}
    (h : s.phase = 2) : collM L g (.inr (.mma ⟨s, i, t, b⟩)) =
      fixM.length + ((14 * Work.n L + 6) * i + 0) := by
  have htn : Mma.trips L = Work.n L := rfl
  cases s <;> (try simp [Mma.Site.phase] at h) <;>
    simp [collM, shflCnt, elCntM, Mma.shfls, Mma.cnt, Mma.shA, Mma.elA, Mma.Site.after,
      Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord, Mma.Site.phase, fixM, htn] <;> ring

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- A state of warp 12: a prologue state off warp 0's elections, or an MMA warp state. -/
theorem mma_state {g k : Nat} {d : ThreadD} (hg : g < L.threads) (hw : warpOf L g = 12)
    (hk : k ≤ (X.tr g).length) (hσ : St L X g k = some (some d)) :
    (∃ s, d = .inl ⟨s⟩ ∧ (∀ e, s ≠ .elect e) ∧ (∀ j, s ≠ .init j)) ∨
      ∃ m, d = .inr (.mma m) := by
  obtain ⟨-, hinv, hw'⟩ := state_facts hpre hX ht hok hg hk hσ
  rcases role_cases hw' with ⟨⟨s⟩, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, m, rfl⟩ | ⟨h', -⟩ |
      ⟨h', -⟩ | ⟨h', h'', -⟩
  · have hi : Prologue.Inv L g ⟨s⟩ := hinv
    refine .inl ⟨s, rfl, fun e he => ?_, fun j hj => ?_⟩
    · have := hi.warp0 (.inl ⟨e, he⟩); omega
    · have := hi.warp0 (.inr ⟨j, hj⟩); omega
  all_goals (try omega)
  exact .inr ⟨m, rfl⟩

/-- **Warp 12 makes no warp barrier and no ballot** before a followed state. -/
theorem mma_noWV {g k j : Nat} {d d' : ThreadD} {e : Event} (hg : g < L.threads)
    (hw : warpOf L g = 12) (hjk : j < k) (hσ : St L X g k = some (some d))
    (hσj : St L X g j = some (some d')) (he : X.get (g, j) = some e) : isWV e = false := by
  have hjl : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases mma_state hpre hX ht hok hg hw hjl.le hσj with ⟨s, rfl, -⟩ | ⟨m, rfl⟩
  · have hE := pro_event hpre hX he hσj
      (fun f h => not_ub hpre hX ht hok hg hσj he e.pc f (by rw [← h]))
    exact prologue_isWV hE.proKind
  · by_contra hv
    have hv : isWV e = true := by simpa using hv
    have hkind := (fired_kind hpre hX hok hg hσj he).1
    rw [isWV_warp hv] at hkind
    obtain ⟨d'', hσ'⟩ := V5.Frame.stateAt_live (C := code L) ht hg hσ (show j + 1 ≤ k by omega)
    have hs := mma_succ he hσj
    change St L X g (j + 1) = _ at hσ'
    rw [hs] at hσ'
    obtain ⟨site, i, t, b⟩ := m
    obtain ⟨pc, kk⟩ := e
    cases site <;> simp [nextKind, mmaKind] at hkind <;> cases kk <;> simp [isWV] at hv <;>
      simp [Mma.next] at hσ'

/-- **The warp collectives before a state of warp 12.** -/
theorem mma_count {g k : Nat} {d : ThreadD} (hg : g < L.threads) (hw : warpOf L g = 12)
    (hk : k ≤ (X.tr g).length) (hσ : St L X g k = some (some d)) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl = collM L g d := by
  rw [warpColl_split]
  have hwv : ((X.tr g).take k).countP isWV = 0 := by
    rw [V5.Progress.countP_take_congr (q := fun _ => false) ht hg hσ
      (fun hj hσj he => mma_noWV hpre hX ht hok hg hw hj hσ hσj he)]
    simp
  have hsh := (runInv_at hpre hX ht hok (shflJ_run hpre hg) hg hk hσ).2.1
  obtain ⟨hJ, -, -⟩ := state_facts hpre hX ht hok hg hk hσ
  rcases mma_state hpre hX ht hok hg hw hk hσ with ⟨s, rfl, -⟩ | ⟨m, rfl⟩
  · rw [hwv, hsh, elects_pro, hJ.2.1 (by omega)]; rfl
  · rw [hwv, hsh, elects_mma, (show Mma.Counts L g m _ from hJ).elects]; rfl

/-- **Every state of warp 12 against the schedule.** -/
theorem mma_time {g k : Nat} {d : ThreadD} (hg : g < L.threads) (hw : warpOf L g = 12)
    (hk : k ≤ (X.tr g).length) (hσ : St L X g k = some (some d)) :
    (nextKind d = .warp → stateTime L g d = mmaS L (warpKey L g) (collM L g d)) ∧
    (nextKind d ≠ .warp → stateTime L g d < mmaS L (warpKey L g) (collM L g d)) := by
  obtain ⟨hJ, hinv, -⟩ := state_facts hpre hX ht hok hg hk hσ
  have hf := mmaS_fix (L := L) (warpKey L g)
  simp only [prologue, shflQT] at hf
  rcases mma_state hpre hX ht hok hg hw hk hσ with ⟨s, rfl, h1, h2⟩ | ⟨m, rfl⟩
  · cases s
    all_goals (try exact absurd rfl (h1 _))
    all_goals (try exact absurd rfl (h2 _))
    all_goals simp only [stateTime, prologue, collM, shflCnt, elCntM, Prologue.Site.shfls,
      Prologue.Site.elects, hw, nextKind, prologueKind, hf, clArriveT, clWaitT]
    all_goals simp [hf]
  · have hi : Mma.Inv L g m := hinv.1
    have hC : Mma.Counts L g m _ := hJ
    change (mmaKind m.site = .warp → mma _ _ m = _) ∧ (mmaKind m.site ≠ .warp → mma _ _ m < _)
    by_cases hs : Mma.ItemSite m.site
    · exact mma_item hpre hi hs
    have hpre0 := hC.pre
    have hdone := hC.done
    obtain ⟨site, i, t, b⟩ := m
    simp only at hpre0 hdone hs ⊢
    by_cases hp0 : site.phase = 0
    · have hi0 := hpre0 hp0
      subst hi0
      rw [coll_phase0 hp0]
      cases site <;> simp only [Mma.ItemSite, not_true_eq_false, not_false_eq_true] at hs <;>
        (try simp [Mma.Site.phase] at hp0)
      all_goals simp [mma, mmaKind, hf, regT, allocT, allocWriteT, bar0T, ldBaseT, shflQT]
    have hp2 : site.phase = 2 := by
      cases site <;> simp only [Mma.ItemSite, not_true_eq_false, not_false_eq_true] at hs <;>
        simp_all [Mma.Site.phase]
    have hTi : (if (warpKey L g).1 % 2 = 0 then Tc L (warpKey L g).1 else 0) *
        tabM.len (Work.n L) ≤ (14 * Work.n L + 6) * i := by
      rw [tabM_len (n_pos hpre), Nat.mul_comm]
      split_ifs with hr
      · exact Nat.mul_le_mul_left _ (Nat.le_of_not_lt fun hlt =>
          absurd ((Work.mma_work_lt hpre).mpr hlt) (Nat.not_lt.mpr (hdone hp2 hr)))
      · simp
    rw [coll_tailM hp2]
    unfold mmaS
    rw [Sched.ItemTab.sched_tail (by omega), show Tc L (warpKey L g).1 = Work.T L g from rfl]
    cases site <;> simp only [Mma.ItemSite, not_true_eq_false, not_false_eq_true] at hs <;>
      (try simp [Mma.Site.phase] at hp2)
    all_goals simp only [mma, mmaKind, mmaTail, reduceCtorEq, ne_eq, not_false_eq_true,
      true_implies, IsEmpty.forall_iff, true_and]
    all_goals exact Progress.Time.tail_lt (by unfold tailM; omega)

/-- **The MMA warp's schedule of warp collectives.** -/
theorem mmaWarpSched : WarpRoleSched L X (· = 12) := by
  refine ⟨mmaS L, warpSched_of hpre hX hok (fun g d => collM L g d)
    (fun hg hG hk hσ => mma_count hpre hX ht hok hg hG hk hσ)
    (fun hg hG hk hσ => mma_time hpre hX ht hok hg hG hk hσ) ?_
    (fun c k => mmaS_gap hpre c k)⟩
  intro g d e hg hG h0 hσ he hp
  have hlen := V5.Progress.len_pos_of_stop h0
  have hk : (X.tr g).length - 1 ≤ (X.tr g).length := Nat.sub_le _ 1
  have hnk : nextKind d ≠ .warp := by
    intro h
    have := (fired_kind hpre hX hok hg hσ he).1
    simp [h, hp] at this
  have hlt := (mma_time hpre hX ht hok hg hG hk hσ).2 hnk
  have he2 := mmaS_even (L := L) (warpKey L g) (collM L g d)
  rcases mma_state hpre hX ht hok hg hG hk hσ with ⟨s, rfl, -⟩ | ⟨m, rfl⟩
  · have he1 := even_time (L := L) (g := g) (.inl ⟨s⟩) (by simp) (by simp) (by simp) (by simp)
    omega
  · cases hm : m.site.isMma
    · have he1 := mma_even (n := Work.n L) (T := Work.T L g) hm
      change mma (Work.n L) (Work.T L g) m < _ at hlt
      show mma (Work.n L) (Work.T L g) m + 1 < _
      omega
    · exfalso
      have hs := mma_succ he hσ
      rw [Nat.sub_add_cancel hlen, h0] at hs
      obtain ⟨site, i, t, b⟩ := m
      cases site <;> simp [Mma.Site.isMma] at hm
      simp [Mma.next] at hs

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedMmaWarpExit)
/-! # The MMA warp's counts at the exit (`Cross.WarpExitAgree`, `Cross.WarpExitAbove`)

A lane of warp 12 exits at `mmaTail … 24`, the same time on every lane of the warp, after its
prologue, its `shflQ` and every item site (`Mma.time_item`), so its schedule (`mmaWarpSched`)
gives both premises for warp 12 (`exitAgree_of`, `exitAbove_of`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- The exit of a lane of warp 12: the MMA warp's exit site. -/
theorem mma_exit_site {h k : Nat} {d : ThreadD} (hh : h < L.threads) (hw : warpOf L h = 12)
    (hk : k ≤ (X.tr h).length) (hσ : St L X h k = some (some d))
    (hpc : (code L h).pc d = Ref.Sites.exit_0) :
    stateTime L h d = mmaTail (Work.n L) (Work.T L h) 24 := by
  rcases mma_state hpre hX ht hok hh hw hk hσ with ⟨s, rfl, -⟩ | ⟨m, rfl⟩
  · exact absurd hpc (Prologue.site_ne_exit s)
  · have hs := Mma.site_exit m.site hpc
    obtain ⟨site, i, t, b⟩ := m
    simp only at hs
    subst hs
    rfl

theorem mmaExitTimes : ExitTimes L X (fun g => warpOf L g = 12) where
  grp hsw hG := (sameWarp_warp hsw).trans hG
  lt := by
    intro g h k k' d d' hsw hG hk hσ hkd hk' hσ' hpc
    rw [mma_exit_site hpre hX ht hok hsw.1.2.1 ((sameWarp_warp hsw).trans hG) hk' hσ' hpc,
      T_same hsw]
    obtain ⟨-, hinv, -⟩ := state_facts hpre hX ht hok hsw.1.1 hk hσ
    rcases mma_state hpre hX ht hok hsw.1.1 hG hk hσ with ⟨s, rfl, -⟩ | ⟨m, rfl⟩
    · exact ((Progress.Time.prologue_lt_reg s).trans (by decide)).trans_le Progress.Time.base_le
    · have hi : Mma.Inv L g m := hinv.1
      change mma _ _ m < _
      by_cases hs : Mma.ItemSite m.site
      · exact (Mma.time_item hpre hi hs).2.trans (Progress.Time.tail_lt (by decide))
      · obtain ⟨site, i, t, b⟩ := m
        cases site <;> simp only [Mma.ItemSite, not_true_eq_false, not_false_eq_true] at hs <;>
          simp only [nextKind, mmaKind, reduceCtorEq] at hkd
        simp only [mma, mmaTail, tailTime, shflQT]
        exact Progress.Time.fixed_lt (by decide)
  eq := by
    intro g h k k' d d' hsw hG hk hσ hpc hk' hσ' hpc'
    rw [mma_exit_site hpre hX ht hok hsw.1.1 hG hk hσ hpc,
      mma_exit_site hpre hX ht hok hsw.1.2.1 ((sameWarp_warp hsw).trans hG) hk' hσ' hpc',
      T_same hsw]

/-- **`Cross.WarpExitAgree` for the lanes of warp 12.** -/
theorem mmaWarpExitAgree : ∀ {g h k k' pc pc' : Nat} {d d' : ThreadD}, warpOf L g = 12 →
    SameWarp L g h → St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (g, k) = some ⟨pc, .exit⟩ → X.get (h, k') = some ⟨pc', .exit⟩ →
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
        ((X.tr h).take k').countP V5.Progress.isWarpColl := by
  obtain ⟨S, hs⟩ := mmaWarpSched hpre hX ht hok
  exact exitAgree_of hpre hX ht hok hs (mmaExitTimes hpre hX ht hok)

/-- **`Cross.WarpExitAbove` for the lanes of warp 12.** -/
theorem mmaWarpExitAbove : ∀ {g h k pc : Nat} {d d' : ThreadD}, warpOf L g = 12 →
    SameWarp L g h → St L X g (X.tr g).length = some (some d) → nextKind d = .warp →
    St L X h k = some (some d') → X.get (h, k) = some ⟨pc, .exit⟩ →
    (X.tr g).countP V5.Progress.isWarpColl < ((X.tr h).take k).countP V5.Progress.isWarpColl := by
  obtain ⟨S, hs⟩ := mmaWarpSched hpre hX ht hok
  exact exitAbove_of hpre hX hs (mmaExitTimes hpre hX ht hok)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedSoftWarpCount)
/-! # The warp collectives of a softmax warp before a state

A softmax thread's warp collectives are its shuffles, its elections and its warp barriers: the
prologue makes shuffles and elections, the role elections and warp barriers, and no event of
either is a ballot. Their counts are the shuffle count (`TrackedCount.shflJ`: four after the
prologue) and the roles' run invariant (`roleJ`): in the prologue its elections (warp 0's
`elects0`; none in warps 1 to 7), in the role `Softmax.Counts.elects` (the prologue's fourteen in
warp 0, then one per tile) and `Softmax.Counts.warpBar` (one per tile). So before a state there
are `cnt L g d` of them (`soft_warp_cnt`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace SoftW

/-- The prologue's warp collectives of warp `w` before site `s`: its shuffles and, in warp 0,
its elections. -/
@[expose]
def proCnt (w : Nat) (s : Prologue.Site) : Nat := s.shfls + (if w = 0 then s.elects0 else 0)

/-- The prologue's warp collectives of softmax warp `w`: four shuffles and, in warp 0, fourteen
elections. -/
@[expose] def pro (w : Nat) : Nat := if w = 0 then 18 else 4

/-- The warp collectives of a softmax thread before a state: the prologue's, then per tile a
warp barrier and an election. -/
@[expose] def cnt (L : Launch) (g : Nat) : ThreadD → Nat
  | .inl p => proCnt (warpOf L g) p.site
  | .inr (.softmax d) =>
    pro (warpOf L g) + 2 * Softmax.trips L * d.i + Softmax.wbPos d + Softmax.elPos d
  | _ => 0

/-- No softmax site fires a ballot. -/
theorem ev_not_vote {g : Nat} {d : Softmax.D} {e : Event} (hev : Softmax.Ev L g d e)
    (m a b) : e.kind ≠ .vote m a b := by
  intro hk
  unfold Softmax.Ev at hev
  cases hs : d.site <;> simp [hs, hk] at hev

/-- A warp collective that is not a ballot is a shuffle, an election or a warp barrier. -/
theorem coll_split {e : Event} (hv : ∀ m a b, e.kind ≠ .vote m a b) :
    (if V5.Progress.isWarpColl e then 1 else 0) = (if Execution.isShfl e then 1 else 0) +
      (if Softmax.isElectE e then 1 else 0) + (if Execution.isWarpBar e then 1 else 0) := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [V5.Progress.isWarpColl, Execution.isShfl, Softmax.isElectE,
      Execution.isWarpBar]

end SoftW

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- **The warp collectives of a softmax thread before a state.** -/
theorem soft_warp_cnt {g k : Nat} {d : ThreadD} (hg : g < L.threads) (hw : warpOf L g < 8)
    (hk : k ≤ (X.tr g).length) (hσ : St L X g k = some (some d)) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl = SoftW.cnt L g d := by
  have hsplit : ((X.tr g).take k).countP V5.Progress.isWarpColl =
      ((X.tr g).take k).countP Execution.isShfl + ((X.tr g).take k).countP Softmax.isElectE +
        ((X.tr g).take k).countP Execution.isWarpBar := by
    refine countP_split3 fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hjk : j < k := by
      have := List.length_take_le k (X.tr g)
      omega
    rw [List.getElem_take]
    have hjl : j < (X.tr g).length := by omega
    have he : X.get (g, j) = some (X.tr g)[j] := List.getElem?_eq_getElem hjl
    obtain ⟨d', hσ'⟩ := V5.Frame.stateAt_live (C := code L) ht hg hσ hjk.le
    refine SoftW.coll_split fun m a b hv => ?_
    rcases soft_origin hpre hX ht he hw (not_ub hpre hX ht hok hg hσ' he) with
      ⟨_, _, hpk⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hev⟩
    · rw [hv] at hpk; exact hpk
    · exact SoftW.ev_not_vote hev m a b hv
  obtain ⟨hJ, hS, -⟩ := runInv_at hpre hX ht hok (shflJ_run hpre hg) hg hk hσ
  obtain ⟨-, hinv, hwr⟩ := state_facts hpre hX ht hok hg hk hσ
  rw [hsplit, hS]
  rcases role_cases hwr with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
      ⟨-, s, rfl⟩ | ⟨hw', hw'', -⟩
  · obtain ⟨hall, hel, hel0⟩ := hJ
    have hpi : Prologue.Inv L g p := hinv
    have hwb : ((X.tr g).take k).countP Execution.isWarpBar = 0 :=
      List.countP_eq_zero.mpr fun x hx => by
        have := hall x hx
        obtain ⟨pc, kx⟩ := x
        cases kx <;> simp_all [Prologue.ProKind, Execution.isWarpBar]
    have hce : ((X.tr g).take k).countP Softmax.isElectE =
        ((X.tr g).take k).countP (Prologue.isElect ·.kind) :=
      List.countP_congr fun x _ => by
        obtain ⟨pc, kx⟩ := x
        cases kx <;> simp [Softmax.isElectE, Prologue.isElect]
    rw [hwb, hce]
    simp only [shflCnt, SoftW.cnt, SoftW.proCnt]
    by_cases hw0 : warpOf L g = 0
    · simp [hel0 hw0, hw0]
    · rw [hel hw0]
      obtain ⟨s⟩ := p
      have h12 : s ≠ .init320 := fun h => by have := hpi.warp12 (.inr h); omega
      have hw12 : warpOf L g ≠ 12 := by omega
      cases s <;> simp_all [Prologue.Site.elects]
  all_goals (try omega)
  have hc : Softmax.Counts L g s ((X.tr g).take k) := hJ
  rw [hc.elects, hc.warpBar]
  simp only [shflCnt, SoftW.cnt, SoftW.pro]
  split_ifs <;> ring

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched
