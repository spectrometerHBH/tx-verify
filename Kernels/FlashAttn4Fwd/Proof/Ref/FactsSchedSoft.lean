-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsMmaCover
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSchedRoles
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftRegs
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites

public section

-- (merged from Ref.FactsSchedSoftWarpTime)
/-! # The softmax tiles' warp collectives against the schedule

A softmax tile makes two warp collectives, its warp barrier (`+38` of its slot in the band of
the warp's stage, `Time.softmax`) and its election (`+40`). An item has `n` tiles, tile `τ` in
slot `τ`; before a softmax state the role has made `2 n i + wbPos d + elPos d` of them
(`Softmax.Counts.warpBar`, `Softmax.Counts.elects`). The role's `r`-th collective is collective
`r % 2` of tile `m = r / 2` of the cluster's run, in global slot `m + m / n` (`wS`); past the
cluster's items the schedule is in the tail, after every softmax state, two apart. A state at a
warp barrier or an election is at its collective's time; every other state is before the next
collective: earlier in its slot, or the next tile is in a later slot (`role_time`). All these
times are even (`wS_even`, `soft_even`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace SoftW

/-- The time of the role's `r`-th warp collective of a softmax warp of stage `st` in a cluster
of `T` items of `n` tiles. -/
@[expose] def wS (n T st r : Nat) : Nat :=
  if r < 2 * (n * T) then base + span * (r / 2 + r / 2 / n) + (bandS st + 38 + 2 * (r % 2))
  else tailTime n T (4000 + 600 * st + 2 * (r - 2 * (n * T)))

/-- Collective `p` of tile `τ < n` of item `i < T`. -/
theorem wS_at {n T st i τ p : Nat} (hi : i < T) (hτ : τ < n) (hp : p < 2) :
    wS n T st (2 * n * i + (2 * τ + p)) = slotTime n i τ (bandS st + 38 + 2 * p) := by
  have hn : 0 < n := by omega
  have h2 : 2 * n * i = 2 * (n * i) := by ring
  have hlt : 2 * n * i + (2 * τ + p) < 2 * (n * T) := by
    have : n * (i + 1) ≤ n * T := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this
    omega
  have h1 : (2 * n * i + (2 * τ + p)) / 2 = n * i + τ := by rw [h2]; omega
  have h3 : (2 * n * i + (2 * τ + p)) % 2 = p := by rw [h2]; omega
  have h4 : (n * i + τ) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hτ, Nat.zero_add]
  simp only [wS, hlt, ↓reduceIte, h1, h3, h4, slotTime, gslot]
  ring

/-- Past the cluster's items the schedule is in the tail. -/
theorem wS_tail {n T st : Nat} : wS n T st (2 * n * T) = tailTime n T (4000 + 600 * st) := by
  have : 2 * n * T = 2 * (n * T) := by ring
  simp [wS, this]

/-- Consecutive collectives are more than one apart. -/
theorem wS_gap (n T st r : Nat) : wS n T st r + 1 < wS n T st (r + 1) := by
  unfold wS
  by_cases h1 : r + 1 < 2 * (n * T)
  · have h0 : r < 2 * (n * T) := by omega
    simp only [h0, h1, ↓reduceIte]
    by_cases hp : r % 2 = 0
    · have hq : (r + 1) / 2 = r / 2 := by omega
      have hr : (r + 1) % 2 = 1 := by omega
      rw [hq, hr, hp]
      omega
    · have hq : (r + 1) / 2 = r / 2 + 1 := by omega
      rw [hq]
      have : r / 2 / n ≤ (r / 2 + 1) / n := Nat.div_le_div_right (by omega)
      have : span * (r / 2 + r / 2 / n) + span ≤ span * (r / 2 + 1 + (r / 2 + 1) / n) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      simp only [bandS, span] at *
      omega
  · simp only [h1, ↓reduceIte]
    by_cases h0 : r < 2 * (n * T)
    · simp only [h0, ↓reduceIte]
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp at h0
        · exact h
      have hm : r / 2 < n * T := by omega
      have hmn : r / 2 / n < T := (Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.mul_comm]; exact hm)
      unfold tailTime slotTime gslot
      have : span * (r / 2 + r / 2 / n) + span * 2 ≤ span * (T * (n + 1) + 0) := by
        rw [← Nat.mul_add]
        refine Nat.mul_le_mul_left _ ?_
        have : n * T = T * n := Nat.mul_comm _ _
        rw [Nat.mul_succ]
        omega
      simp only [bandS, span] at *
      omega
    · simp only [h0, ↓reduceIte]
      unfold tailTime slotTime
      omega

theorem wS_even (n T st r : Nat) : wS n T st r % 2 = 0 := by
  unfold wS
  split_ifs
  · simp only [base, span, bandS]; omega
  · exact slot_even (by omega)

theorem wS_ge (n T st r : Nat) : base ≤ wS n T st r := by
  unfold wS
  split_ifs
  · omega
  · exact Progress.Time.base_le

/-- Before the next tile: a time in slot `τ < n` of item `i < T` is before the next tile's warp
barrier. -/
theorem next_tile {n T st i τ o : Nat} (hi : i < T) (hτ : τ < n) (ho : o < span) :
    slotTime n i τ o < wS n T st (2 * n * i + 2 * (τ + 1)) := by
  by_cases h : τ + 1 < n
  · rw [show 2 * (τ + 1) = 2 * (τ + 1) + 0 by rfl, wS_at hi h (by decide)]
    exact Progress.Time.lt_of_slot (by omega) ho
  · have hτ' : τ + 1 = n := by omega
    rw [hτ', show 2 * n * i + 2 * n = 2 * n * (i + 1) by ring]
    by_cases hT : i + 1 < T
    · rw [show 2 * n * (i + 1) = 2 * n * (i + 1) + (2 * 0 + 0) by ring,
        wS_at hT (by omega) (by decide)]
      exact Progress.Time.lt_of_item (by omega) (by omega) ho
    · rw [show i + 1 = T by omega, wS_tail]
      exact Progress.Time.lt_tail (by omega) hi ho

/-- The end of an item: a time in slot `s ≤ n` of item `i < T` is before the next item's first
collective. -/
theorem next_item {n T st i s o : Nat} (hn : 0 < n) (hi : i < T) (hs : s ≤ n) (ho : o < span) :
    slotTime n i s o < wS n T st (2 * n * i + 2 * n) := by
  rw [show 2 * n * i + 2 * n = 2 * n * (i + 1) by ring]
  by_cases hT : i + 1 < T
  · rw [show 2 * n * (i + 1) = 2 * n * (i + 1) + (2 * 0 + 0) by ring,
      wS_at hT hn (by decide)]
    exact Progress.Time.lt_of_item hs (by omega) ho
  · rw [show i + 1 = T by omega, wS_tail]
    exact Progress.Time.lt_tail hs hi ho

/-- Before the tile's warp barrier. -/
theorem at_lt {n T st i τ o : Nat} (hi : i < T) (hτ : τ < n) (ho : o < 38) :
    slotTime n i τ (bandS st + o) < wS n T st (2 * n * i + 2 * τ) := by
  rw [show 2 * τ = 2 * τ + 0 by rfl, wS_at hi hτ (by decide)]
  exact Progress.Time.lt_of_off (by omega)

/-- Before the item's first warp barrier. -/
theorem at_lt0 {n T st i o : Nat} (hi : i < T) (hn : 0 < n) (ho : o < 38) :
    slotTime n i 0 (bandS st + o) < wS n T st (2 * n * i) := by
  have := at_lt (st := st) (τ := 0) hi hn ho
  simpa using this

/-- **The softmax sites against the schedule**: the role's collectives before a state are
`2 n i + wbPos d + elPos d`. -/
theorem role_time {L : Launch} {g : Nat} {d : Softmax.D} (hn : 0 < Work.n L)
    (hi : Softmax.Inv L g d) {st : Nat} (hst : st < 2) :
    (softmaxKind d.site = .warp → softmax (Work.n L) (Work.T L g) st d =
      wS (Work.n L) (Work.T L g) st (2 * Work.n L * d.i + Softmax.wbPos d + Softmax.elPos d)) ∧
    (softmaxKind d.site ≠ .warp → softmax (Work.n L) (Work.T L g) st d <
      wS (Work.n L) (Work.T L g) st (2 * Work.n L * d.i + Softmax.wbPos d + Softmax.elPos d)) := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  have hitem := hi.item
  have htail := hi.tail
  have hstart := hi.start
  have htrip := hi.trip
  have hlast := hi.last
  simp only at hitem htail hstart htrip hlast
  have hN : Softmax.trips L = Work.n L := rfl
  have hI : Softmax.items L g = Work.T L g := rfl
  rw [hN] at htrip hlast
  rw [hI] at hitem htail
  have hb : ∀ o, o < 600 → bandS st + o < span := fun o ho => by simp only [bandS, span]; omega
  have hsl : ∀ lp : Bool, (lp = true → t + 1 < Work.n L) → (if lp then t + 1 else 0) < Work.n L :=
    fun lp h => by cases lp <;> simp_all
  cases site with
  | setMaxReg | bar0 =>
    obtain ⟨rfl, rfl⟩ := hstart (by simp)
    simp only [softmax, softmaxKind, Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0,
      Softmax.Site.inTrip, Nat.mul_zero]
    refine ⟨by simp, fun _ => ?_⟩
    refine lt_of_lt_of_le ?_ (wS_ge _ _ _ _)
    simp only [regT, bar0T, base]
    omega
  | statsW w =>
    rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl
    · have hiT := hitem rfl
      simp only [softmax, softmaxKind]
      refine ⟨by simp, fun _ => ?_⟩
      simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.tileNo,
        Softmax.Site.afterWB, Softmax.Site.afterEl]
      simpa using at_lt0 (st := st) (o := 0) hiT hn (by decide)
    · have hiT := hitem rfl
      simp only [softmax, softmaxKind]
      refine ⟨by simp, fun _ => ?_⟩
      simp only [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.tileNo,
        Softmax.Site.afterWB, Softmax.Site.afterEl, Bool.true_or, ↓reduceIte]
      rw [show 2 * Work.n L * i + (0 + 1) + (0 + 1) = 2 * Work.n L * i + 2 * (0 + 1) by ring]
      by_cases h1 : 1 < Work.n L
      · rw [show 2 * (0 + 1) = 2 * 1 by rfl]
        exact at_lt (τ := 1) hiT h1 (by decide)
      · have h1' : Work.n L = 1 := by omega
        rw [h1']
        exact next_item (by decide) hiT le_rfl (hb _ (by decide))
    · have hiT := hitem rfl
      have ht := htrip rfl
      simp only [softmax, softmaxKind]
      refine ⟨by simp, fun _ => ?_⟩
      simp only [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
        Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl, Bool.false_or,
        Bool.true_or, ↓reduceIte, Bool.false_eq_true]
      rw [show 2 * Work.n L * i + (t + 1 + 1) + (t + 1 + 1) = 2 * Work.n L * i + 2 * (t + 2) by
        ring]
      by_cases h1 : t + 2 < Work.n L
      · exact at_lt hiT h1 (by decide)
      · rw [show 2 * (t + 2) = 2 * Work.n L by omega]
        exact next_item hn hiT (by omega) (hb _ (by decide))
    · obtain ⟨rfl, rfl⟩ := htail (by simp)
      simp only [softmax, softmaxKind]
      refine ⟨by simp, fun _ => ?_⟩
      simp only [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip]
      simp only [Bool.false_eq_true, Bool.or_false, reduceCtorEq, decide_false, ↓reduceIte,
        Nat.add_zero, wS_tail]
      exact Progress.Time.tail_lt (by simp only [bandS]; omega)
  | sW lp =>
    simp only [softmax, softmaxKind, softSlot]
    refine ⟨by simp, fun _ => ?_⟩
    have hτ := hsl lp fun h => htrip (by subst h; rfl)
    have hiT := hitem rfl
    cases lp <;> simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
      Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl] at hτ ⊢
    · exact at_lt0 hiT hτ (by decide)
    · rw [show 2 * Work.n L * i + (t + 1) + (t + 1) = 2 * Work.n L * i + 2 * (t + 1) by ring]
      exact at_lt hiT hτ (by decide)
  | ld lp c | ldW lp c | pst lp c =>
    simp only [softmax, softmaxKind, softSlot]
    refine ⟨by simp, fun _ => ?_⟩
    have hτ := hsl lp fun h => htrip (by subst h; rfl)
    have hiT := hitem rfl
    have hc := c.isLt
    cases lp <;> simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
      Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl] at hτ ⊢
    all_goals first
      | exact at_lt0 hiT hτ (by first | omega | (split_ifs <;> omega))
      | (rw [show 2 * Work.n L * i + (t + 1) + (t + 1) = 2 * Work.n L * i + 2 * (t + 1) by ring]
         exact at_lt hiT hτ (by first | omega | (split_ifs <;> omega)))
  | pwait lp h =>
    simp only [softmax, softmaxKind, softSlot]
    refine ⟨by simp, fun _ => ?_⟩
    have hτ := hsl lp fun h => htrip (by subst h; rfl)
    have hiT := hitem rfl
    have hh := h.isLt
    cases lp <;> simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
      Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl] at hτ ⊢
    · exact at_lt0 hiT hτ (by omega)
    · rw [show 2 * Work.n L * i + (t + 1) + (t + 1) = 2 * Work.n L * i + 2 * (t + 1) by ring]
      exact at_lt hiT hτ (by omega)
  | pArr lp =>
    simp only [softmax, softmaxKind, softSlot]
    refine ⟨by simp, fun _ => ?_⟩
    have hτ := hsl lp fun h => htrip (by subst h; rfl)
    have hiT := hitem rfl
    cases lp <;> simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
      Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl] at hτ ⊢
    · exact at_lt0 hiT hτ (by decide)
    · rw [show 2 * Work.n L * i + (t + 1) + (t + 1) = 2 * Work.n L * i + 2 * (t + 1) by ring]
      exact at_lt hiT hτ (by decide)
  | alphaSt =>
    simp only [softmax, softmaxKind]
    refine ⟨by simp, fun _ => ?_⟩
    simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
      Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl]
    rw [show 2 * Work.n L * i + (t + 1) + (t + 1) = 2 * Work.n L * i + 2 * (t + 1) by ring]
    exact at_lt (hitem rfl) (htrip rfl) (by decide)
  | gen j =>
    rcases Softmax.fin3_cases j with rfl | rfl | rfl
    · simp only [softmax, softmaxKind]
      refine ⟨by simp, fun _ => ?_⟩
      simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.tileNo,
        Softmax.Site.afterWB, Softmax.Site.afterEl]
      exact at_lt0 (hitem rfl) hn (by decide)
    · simp only [softmax, softmaxKind]
      refine ⟨by simp, fun _ => ?_⟩
      simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
        Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl]
      rw [show 2 * Work.n L * i + (t + 1) + (t + 1) = 2 * Work.n L * i + 2 * (t + 1) by ring]
      exact at_lt (hitem rfl) (htrip rfl) (by decide)
    · have hl := hlast (.inr rfl)
      simp only [softmax, softmaxKind]
      refine ⟨by simp, fun _ => ?_⟩
      simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
        Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl]
      rw [show 2 * Work.n L * i + (t + 1) + (t + 1) = 2 * Work.n L * i + 2 * Work.n L by omega]
      exact next_item hn (hitem rfl) le_rfl (hb _ (by decide))
  | lSt =>
    have hl := hlast (.inl rfl)
    simp only [softmax, softmaxKind]
    refine ⟨by simp, fun _ => ?_⟩
    simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
      Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl]
    rw [show 2 * Work.n L * i + (t + 1) + (t + 1) = 2 * Work.n L * i + 2 * Work.n L by omega]
    exact next_item hn (hitem rfl) le_rfl (hb _ (by decide))
  | warpBar lp =>
    simp only [softmax, softmaxKind, softSlot]
    refine ⟨fun _ => ?_, by simp⟩
    have hτ := hsl lp fun h => htrip (by subst h; rfl)
    have hiT := hitem rfl
    cases lp <;> simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
      Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl] at hτ ⊢
    · rw [show 2 * Work.n L * i = 2 * Work.n L * i + (2 * 0 + 0) by ring, wS_at hiT hτ
        (by decide)]
    · rw [show 2 * Work.n L * i + (t + 1) + (t + 1) = 2 * Work.n L * i + (2 * (t + 1) + 0) by
        ring, wS_at hiT hτ (by decide)]
  | el lp =>
    simp only [softmax, softmaxKind, softSlot]
    refine ⟨fun _ => ?_, by simp⟩
    have hτ := hsl lp fun h => htrip (by subst h; rfl)
    have hiT := hitem rfl
    cases lp <;> simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
      Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl] at hτ ⊢
    · rw [show 2 * Work.n L * i + 1 = 2 * Work.n L * i + (2 * 0 + 1) by ring, wS_at hiT hτ
        (by decide)]
    · rw [show 2 * Work.n L * i + (t + 1 + 1) + (t + 1) = 2 * Work.n L * i + (2 * (t + 1) + 1)
        by ring, wS_at hiT hτ (by decide)]
  | p2Arr lp =>
    simp only [softmax, softmaxKind, softSlot]
    refine ⟨by simp, fun _ => ?_⟩
    have hτ := hsl lp fun h => htrip (by subst h; rfl)
    have hiT := hitem rfl
    cases lp <;> simp [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip,
      Softmax.tileNo, Softmax.Site.afterWB, Softmax.Site.afterEl] at hτ ⊢
    · rw [show 2 * Work.n L * i + 1 + 1 = 2 * Work.n L * i + 2 * (0 + 1) by ring]
      exact next_tile hiT hτ (hb _ (by decide))
    · rw [show 2 * Work.n L * i + (t + 1 + 1) + (t + 1 + 1) = 2 * Work.n L * i + 2 * (t + 1 + 1)
        by ring]
      exact next_tile hiT hτ (hb _ (by decide))
  | barEnd | exit =>
    obtain ⟨rfl, rfl⟩ := htail (by simp)
    simp only [softmax, softmaxKind]
    refine ⟨by simp, fun _ => ?_⟩
    simp only [Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip]
    simp only [Bool.false_eq_true, Bool.or_false, reduceCtorEq, decide_false, ↓reduceIte,
      Nat.add_zero, wS_tail]
    exact Progress.Time.tail_lt (by omega)

/-- The softmax times are even. -/
theorem soft_even (n T st : Nat) (d : Softmax.D) : softmax n T st d % 2 = 0 := by
  obtain ⟨s, i, t, w, m, l⟩ := d
  cases s <;> simp only [softmax, tailTime, regT, bar0T]
  all_goals (try split)
  all_goals (try decide)
  all_goals refine slot_even ?_
  all_goals (try simp only [bandS])
  all_goals (try split_ifs)
  all_goals omega

end SoftW

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedSoftWarp)
/-! # The softmax warps' warp collectives: schedule and exit counts

**Schedule** (`softWarpSched`). The prologue of warps 1 to 7 makes the four shuffles (`shfl0`,
`shfl1`, `shfl2` at `0`, `2`, `4`, the rank broadcast `shfl3` at `24`) and no election. Warp 0
makes the three shuffles, its first two elections (`12`, `18`), the rank broadcast (`24`) and
its other twelve elections (`28` to `110`; `proS0`). Their roles make a warp barrier and an
election per tile (`SoftW.wS`). The schedule `softS` is the prologue's times, then the role's
(`pro_time`, `SoftW.role_time`). Every time is even, so a state before a collective is more
than one before it.

**Exit counts** (`soft_exit_cnt`). At the exit a softmax thread has made the prologue's
collectives (`SoftW.pro`) and two per tile of its `T` items; two lanes of a warp have one warp
index and one item count, so they agree (`softWarpExitAgree`), and a lane at a warp collective
has made fewer (`softWarpExitAbove`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace SoftW

/-- The prologue's shuffles of warps 1 to 7. -/
@[expose] def proS1 : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | _ => 24

/-- The prologue's collectives of warp 0: three shuffles, two elections, the rank broadcast,
twelve elections (`Time.prologue`). -/
@[expose] def proS0 : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 12 | 4 => 18 | 5 => 24 | 6 => 28 | 7 => 42 | 8 => 56
  | 9 => 62 | 10 => 68 | 11 => 74 | 12 => 80 | 13 => 86 | 14 => 92 | 15 => 98 | 16 => 104
  | _ => 110

/-- The prologue's collectives of softmax warp `w`. -/
@[expose] def proS (w k : Nat) : Nat := if w = 0 then proS0 k else proS1 k

/-- The warp collectives' schedule of softmax warp `w`. -/
@[expose] def softS (n T w k : Nat) : Nat :=
  if k < pro w then proS w k else wS n T (w / 4) (k - pro w)

theorem proS_gap (w k : Nat) (hk : k + 1 < pro w) : proS w k + 1 < proS w (k + 1) := by
  have h0 : ∀ k, k < 17 → proS0 k + 1 < proS0 (k + 1) := by decide
  have h1 : ∀ k, k < 3 → proS1 k + 1 < proS1 (k + 1) := by decide
  unfold pro at hk
  unfold proS
  split_ifs at hk ⊢
  · exact h0 k (by omega)
  · exact h1 k (by omega)

theorem proS_le (w k : Nat) : proS w k ≤ 110 := by
  unfold proS proS0 proS1
  split_ifs <;> split <;> decide

theorem softS_gap (n T w k : Nat) : softS n T w k + 1 < softS n T w (k + 1) := by
  unfold softS
  by_cases h3 : k + 1 < pro w
  · simp only [show k < pro w by omega, h3, ↓reduceIte]
    exact proS_gap w k h3
  · by_cases h0 : k < pro w
    · have hk : k + 1 - pro w = 0 := by omega
      have := wS_ge n T (w / 4) 0
      have := proS_le w k
      simp only [h0, h3, ↓reduceIte, hk]
      simp only [base] at *
      omega
    · simp only [h0, h3, ↓reduceIte, show k + 1 - pro w = k - pro w + 1 by omega]
      exact wS_gap _ _ _ _

theorem softS_even (n T w k : Nat) : softS n T w k % 2 = 0 := by
  unfold softS
  split_ifs
  · unfold proS proS0 proS1; split_ifs <;> split <;> decide
  · exact wS_even _ _ _ _

theorem prologue_even (s : Prologue.Site) : prologue s % 2 = 0 := by
  cases s <;> simp only [prologue, clArriveT, clWaitT] <;> (try split_ifs) <;> omega

/-- The prologue's warp collectives at a warp-collective site are fewer than all of them. -/
theorem proCnt_lt {w : Nat} {s : Prologue.Site} (hk : prologueKind s = .warp)
    (hw : w = 0 ∨ s ≠ .elect12) (h0 : w ≠ 0 → ∀ e, s ≠ .elect e) : proCnt w s < pro w := by
  cases s <;> simp only [prologueKind, reduceCtorEq] at hk <;>
    simp only [proCnt, pro, Prologue.Site.shfls, Prologue.Site.elects0]
  case elect e =>
    by_cases hw0 : w = 0
    · have := e.isLt; simp only [hw0, ↓reduceIte]; split_ifs <;> omega
    · exact absurd rfl (h0 hw0 e)
  case elect12 => simp_all
  all_goals (by_cases hw0 : w = 0 <;> simp [hw0])

/-- Warp 0's elections are at their schedule times. -/
theorem elect0_time : ∀ e : Fin 14,
    proCnt 0 (.elect e) < 18 ∧ prologue (.elect e) = proS0 (proCnt 0 (.elect e)) := by
  decide

/-- Warp 0's initializations are before the next collective. -/
theorem init0_time : ∀ j : Fin 36, proCnt 0 (.init j) ≤ 18 ∧
    (proCnt 0 (.init j) < 18 → prologue (.init j) < proS0 (proCnt 0 (.init j))) ∧
    prologue (.init j) < base := by
  decide

/-- **The prologue's sites against the schedule**, at the sites of softmax warp `w` (warp 0's
elections and initializations only in warp 0, those of warp 12 in none). -/
theorem pro_time (n T : Nat) {w : Nat} {s : Prologue.Site}
    (h0 : w ≠ 0 → (∀ e, s ≠ .elect e) ∧ ∀ j, s ≠ .init j) (h12 : s ≠ .elect12)
    (h320 : s ≠ .init320) :
    (prologueKind s = .warp → prologue s = softS n T w (proCnt w s)) ∧
    (prologueKind s ≠ .warp → prologue s < softS n T w (proCnt w s)) := by
  have hge := wS_ge n T (w / 4) 0
  simp only [base] at hge
  by_cases hw0 : w = 0
  · subst hw0
    have hge' : 256 ≤ wS n T 0 0 := by simpa using hge
    cases s
    all_goals (try exact absurd rfl h12)
    all_goals (try exact absurd rfl h320)
    case elect e =>
      obtain ⟨hlt, heq⟩ := elect0_time e
      simp only [prologueKind, softS, pro, proS, ↓reduceIte, hlt]
      exact ⟨fun _ => heq, fun h => absurd rfl h⟩
    case init j =>
      obtain ⟨hle, hlt, hb⟩ := init0_time j
      simp only [prologueKind, softS, pro, proS, ↓reduceIte, ne_eq, reduceCtorEq,
        IsEmpty.forall_iff, not_false_eq_true, true_implies, true_and]
      split_ifs with h
      · exact hlt h
      · simp only [base] at hb
        rw [show proCnt 0 (.init j) - 18 = 0 by omega]
        omega
    all_goals simp only [prologueKind, softS, pro, proS, proS0, proCnt, Prologue.Site.shfls,
      Prologue.Site.elects0, prologue, ↓reduceIte, clArriveT, clWaitT]
    all_goals simp (config := { decide := true })
    all_goals omega
  · obtain ⟨he, hj⟩ := h0 hw0
    cases s
    all_goals (try exact absurd rfl h12)
    all_goals (try exact absurd rfl h320)
    all_goals (try exact absurd rfl (he _))
    all_goals (try exact absurd rfl (hj _))
    all_goals simp only [prologueKind, softS, pro, proS, proS1, proCnt, Prologue.Site.shfls,
      hw0, prologue, ↓reduceIte, clArriveT, clWaitT, Nat.add_zero]
    all_goals simp (config := { decide := true })
    all_goals omega

end SoftW

theorem sameWarp_items {g h : Nat} (hs : SameWarp L g h) :
    Softmax.items L g = Softmax.items L h := by
  obtain ⟨⟨-, -, hc⟩, -⟩ := hs
  simp only [Softmax.items, Work.T, Work.cid, clusterOf, ctaOf]
  rw [hc]

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- **The schedule of the softmax warps' warp collectives.** -/
theorem softWarpSched :
    WarpSchedG L X (fun g => warpOf L g < 8)
      (fun c k => SoftW.softS (Work.n L) (Tc L c.1) c.2 k) := by
  have hn : 0 < Work.n L := trips_pos hpre
  have htime : ∀ {g k : Nat} {d : ThreadD}, g < L.threads → warpOf L g < 8 →
      k ≤ (X.tr g).length → St L X g k = some (some d) →
        (nextKind d = .warp → stateTime L g d =
          SoftW.softS (Work.n L) (Tc L (warpKey L g).1) (warpKey L g).2 (SoftW.cnt L g d)) ∧
        (nextKind d ≠ .warp → stateTime L g d <
          SoftW.softS (Work.n L) (Tc L (warpKey L g).1) (warpKey L g).2 (SoftW.cnt L g d)) := by
    intro g k d hg hG hk hσ
    obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    rcases role_cases hw with ⟨⟨s⟩, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
        ⟨-, s, rfl⟩ | ⟨hw', hw'', -⟩
    · have hi : Prologue.Inv L g ⟨s⟩ := hinv
      simp only [stateTime, SoftW.cnt, nextKind, warpKey]
      refine SoftW.pro_time _ _ (fun hw0 => ⟨fun e he => hw0 (hi.warp0 (.inl ⟨e, he⟩)),
        fun j hj => hw0 (hi.warp0 (.inr ⟨j, hj⟩))⟩) (fun h => ?_) (fun h => ?_)
      · have := hi.warp12 (.inl h); omega
      · have := hi.warp12 (.inr h); omega
    all_goals (try omega)
    have h := SoftW.role_time hn (hinv : Softmax.Inv L g s) (st := warpOf L g / 4) (by omega)
    simp only [stateTime, SoftW.cnt, SoftW.softS, warpKey]
    have hr : ¬ (SoftW.pro (warpOf L g) + 2 * Softmax.trips L * s.i + Softmax.wbPos s +
        Softmax.elPos s < SoftW.pro (warpOf L g)) := by omega
    simp only [hr, ↓reduceIte]
    rw [show SoftW.pro (warpOf L g) + 2 * Softmax.trips L * s.i + Softmax.wbPos s +
          Softmax.elPos s - SoftW.pro (warpOf L g) =
        2 * Work.n L * s.i + Softmax.wbPos s + Softmax.elPos s by
          simp only [show Softmax.trips L = Work.n L from rfl]; omega]
    exact h
  refine warpSched_of hpre hX hok (fun g d => SoftW.cnt L g d)
    (fun hg hG hk hσ => soft_warp_cnt hpre hX ht hok hg hG hk hσ) htime ?_
    (fun c k => SoftW.softS_gap _ _ _ k)
  intro g d e hg hG h0 hσ he hp
  have hk : (X.tr g).length - 1 ≤ (X.tr g).length := Nat.sub_le _ 1
  have hnk : nextKind d ≠ .warp := by
    intro h
    have := (fired_kind hpre hX hok hg hσ he).1
    rw [h, hp] at this
    simp at this
  have hlt := (htime hg hG hk hσ).2 hnk
  have he2 := SoftW.softS_even (Work.n L) (Tc L (warpKey L g).1) (warpKey L g).2
    (SoftW.cnt L g d)
  have he1 : stateTime L g d % 2 = 0 := by
    obtain ⟨-, -, hw⟩ := state_facts hpre hX ht hok hg hk hσ
    rcases role_cases hw with ⟨⟨s⟩, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
        ⟨-, s, rfl⟩ | ⟨hw', hw'', -⟩
    · exact SoftW.prologue_even s
    all_goals (try omega)
    exact SoftW.soft_even _ _ _ s
  omega

/-- **The softmax part of `Sched.warpSched`.** -/
theorem softWarpRoleSched : WarpRoleSched L X (· < 8) :=
  ⟨_, softWarpSched hpre hX ht hok⟩

/-- The warp collectives of a softmax thread at its exit. -/
theorem soft_exit_cnt {g k pc : Nat} (hw : warpOf L g < 8)
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
      SoftW.pro (warpOf L g) + 2 * Softmax.trips L * Softmax.items L g := by
  obtain ⟨d, hσ, hc, hi, hs⟩ := soft_exit_state hpre hX ht hw he
  have hg := V5.Frame.lt_of_get hX he
  have hlen : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  rw [soft_warp_cnt hpre hX ht hok hg hw hlen hσ]
  obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at hs
  subst hs
  obtain ⟨hiT, -⟩ := hi.tail (by simp)
  simp only at hiT
  subst hiT
  simp [SoftW.cnt, Softmax.wbPos, Softmax.elPos, Softmax.Site.tile0, Softmax.Site.inTrip]

/-- **The softmax part of `Cross.WarpExitAgree`.** -/
theorem softWarpExitAgree {g h k k' pc pc' : Nat} (hw : warpOf L g < 8) (hs : SameWarp L g h)
    (he : X.get (g, k) = some ⟨pc, .exit⟩) (he' : X.get (h, k') = some ⟨pc', .exit⟩) :
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
        ((X.tr h).take k').countP V5.Progress.isWarpColl := by
  have hwh := sameWarp_warp hs
  rw [soft_exit_cnt hpre hX ht hok hw he, soft_exit_cnt hpre hX ht hok (hwh ▸ hw) he', hwh,
    sameWarp_items hs]

/-- **The softmax part of `Cross.WarpExitAbove`.** -/
theorem softWarpExitAbove {g h k pc : Nat} {d : ThreadD} (hw : warpOf L g < 8)
    (hs : SameWarp L g h) (hσ : St L X g (X.tr g).length = some (some d))
    (hk : nextKind d = .warp) (he : X.get (h, k) = some ⟨pc, .exit⟩) :
    (X.tr g).countP V5.Progress.isWarpColl < ((X.tr h).take k).countP V5.Progress.isWarpColl := by
  have hwh := sameWarp_warp hs
  have hg := hs.1.1
  rw [soft_exit_cnt hpre hX ht hok (hwh ▸ hw) he, hwh, ← sameWarp_items hs]
  have hc := soft_warp_cnt hpre hX ht hok hg hw le_rfl hσ
  rw [List.take_length] at hc
  rw [hc]
  obtain ⟨-, hinv, hwr⟩ := state_facts hpre hX ht hok hg le_rfl hσ
  rcases role_cases hwr with ⟨⟨s⟩, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ |
      ⟨-, s, rfl⟩ | ⟨hw', hw'', -⟩
  · have hi : Prologue.Inv L g ⟨s⟩ := hinv
    have := SoftW.proCnt_lt (w := warpOf L g) hk
      (by by_cases h0 : warpOf L g = 0
          · exact .inl h0
          · exact .inr fun h => by have := hi.warp12 (.inl h); omega)
      (fun h0 e he => h0 (hi.warp0 (.inl ⟨e, he⟩)))
    dsimp only at this
    simp only [SoftW.cnt]
    omega
  all_goals (try omega)
  have hi : Softmax.Inv L g s := hinv
  obtain ⟨site, i, t, w, m, l⟩ := s
  have hiT := hi.item
  have htr := hi.trip
  simp only at hiT htr
  simp only [nextKind, softmaxKind] at hk
  have hlt : ∀ {a b : Nat}, a < b → 2 * Softmax.trips L * a + 2 * Softmax.trips L ≤
      2 * Softmax.trips L * b := fun {a b} hab => by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hab
  have h1 := soft_trips_pos hpre
  clear hc hσ
  cases site <;> simp only [reduceCtorEq] at hk
  all_goals rename_i lp
  all_goals have hiT' := hlt (hiT rfl)
  all_goals cases lp <;> simp only [SoftW.cnt, Softmax.wbPos, Softmax.elPos,
    Softmax.Site.tile0, Softmax.Site.inTrip, Softmax.tileNo, Softmax.Site.afterWB,
    Softmax.Site.afterEl, Bool.true_or, Bool.or_true, ↓reduceIte,
    Bool.false_eq_true, forall_const] at htr ⊢
  all_goals omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSchedWarpAll)
/-! # The warp collectives of all warps but the correction warps

* `Cross.WarpSched` (`warpSched_of_corr`): `Sched.warpSched` with the softmax
  (`softWarpRoleSched`), MMA (`mmaWarpSched`) and loader (`loaderWarpSched`) warps' schedules;
  the correction warps' schedule is the premise.
* `Cross.WarpExitAgree`, `Cross.WarpExitAbove` (`warpExitAgree_of_corr`,
  `warpExitAbove_of_corr`), by cases on the warp: the softmax, MMA and loader warps' parts,
  the store and idle warps' (`exitAgree_of`, `exitAbove_of` with `quietWarpSched`: their warp
  collectives are the prologue's, before every store or idle time), and the correction warps'
  part as the premise (`CorrWarpExitAgree`, `CorrWarpExitAbove`).
* With the correction warps' parts (`corrWarpSched`, `Cross.WarpExitAgree_corr`,
  `Cross.WarpExitAbove_corr`): `warpSched_all`, `warpExitAgree_all`, `warpExitAbove_all`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain
open PTX.Kernels.FlashAttn4Fwd.Proof.Cross

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The correction warps' part of `Cross.WarpExitAgree`. -/
@[expose] def CorrWarpExitAgree (L : Launch) (X : Execution) : Prop :=
  ∀ {g h k k' pc pc' : Nat} {d d' : ThreadD}, 8 ≤ warpOf L g → warpOf L g < 12 →
    SameWarp L g h → St L X g k = some (some d) → St L X h k' = some (some d') →
    X.get (g, k) = some ⟨pc, .exit⟩ → X.get (h, k') = some ⟨pc', .exit⟩ →
    ((X.tr g).take k).countP V5.Progress.isWarpColl =
        ((X.tr h).take k').countP V5.Progress.isWarpColl

/-- The correction warps' part of `Cross.WarpExitAbove`. -/
@[expose] def CorrWarpExitAbove (L : Launch) (X : Execution) : Prop :=
  ∀ {g h k pc : Nat} {d d' : ThreadD}, 8 ≤ warpOf L g → warpOf L g < 12 → SameWarp L g h →
    St L X g (X.tr g).length = some (some d) → nextKind d = .warp →
    St L X h k = some (some d') → X.get (h, k) = some ⟨pc, .exit⟩ →
    (X.tr g).countP V5.Progress.isWarpColl < ((X.tr h).take k).countP V5.Progress.isWarpColl

theorem Store.site_exit (s : Store.Site) : s.pc = Ref.Sites.exit_0 → s = .exit := by
  cases s with
  | exit => intro _; rfl
  | _ => intro h; exact absurd h (by site_decide)

theorem Idle.site_exit (s : Idle.Site) : s.pc = Ref.Sites.exit_0 → s = .exit := by
  cases s with
  | exit => intro _; rfl
  | _ => intro h; exact absurd h (by site_decide)

/-- Every store and idle time is from the role entries on. -/
theorem store_ge_reg {n T : Nat} (d : Store.D) : regT ≤ store n T d := by
  obtain ⟨s, i⟩ := d
  cases s <;> simp only [store, storeAt, tailTime, slotTime, regT, base] <;> omega

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- **`Cross.WarpSched`** from the correction warps' schedule. -/
theorem warpSched_of_corr (hcorr : WarpRoleSched L X (fun w => 8 ≤ w ∧ w < 12)) :
    ∃ S, WarpSched L X S :=
  warpSched hpre hX ht hok (softWarpRoleSched hpre hX ht hok) hcorr
    (mmaWarpSched hpre hX ht hok) (loaderWarpSched hpre hX ht hok)

/-- A lane of warp 13 or 15 at an exit: the store's or the idle warp's exit site. -/
theorem quiet_exit_site {h k : Nat} {d : ThreadD} (hh : h < L.threads)
    (hw : warpOf L h = 13 ∨ warpOf L h = 15) (hk : k ≤ (X.tr h).length)
    (hσ : St L X h k = some (some d)) (hpc : (code L h).pc d = Ref.Sites.exit_0) :
    (warpOf L h = 13 ∧ stateTime L h d = tailTime (Work.n L) (Work.T L h) 2000) ∨
      (warpOf L h = 15 ∧ stateTime L h d = idleExitT) := by
  obtain ⟨-, -, hw'⟩ := state_facts hpre hX ht hok hh hk hσ
  rcases quiet_state hpre hX ht hok hh hw hk hσ with ⟨s, rfl, -⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact absurd hpc (Prologue.site_ne_exit s)
  · have hs := Store.site_exit s.site hpc
    have h13 := hw' _ rfl
    simp only [Role.kind, RoleKind.Warp] at h13
    obtain ⟨site, i⟩ := s
    simp only at hs
    subst hs
    exact .inl ⟨h13, rfl⟩
  · have hs := Idle.site_exit s.site hpc
    have h15 := hw' _ rfl
    simp only [Role.kind, RoleKind.Warp] at h15
    obtain ⟨site⟩ := s
    simp only at hs
    subst hs
    exact .inr ⟨h15, rfl⟩

theorem quietExitTimes : ExitTimes L X (fun g => warpOf L g = 13 ∨ warpOf L g = 15) where
  grp hsw hG := by rw [sameWarp_warp hsw]; exact hG
  lt := by
    intro g h k k' d d' hsw hG hk hσ hkd hk' hσ' hpc
    have hG' : warpOf L h = 13 ∨ warpOf L h = 15 := by rw [sameWarp_warp hsw]; exact hG
    have hlo : regT ≤ stateTime L h d' := by
      rcases quiet_state hpre hX ht hok hsw.1.2.1 hG' hk' hσ' with ⟨s, rfl, -⟩ | ⟨s, rfl⟩ |
          ⟨s, rfl⟩
      · exact absurd hpc (Prologue.site_ne_exit s)
      · exact store_ge_reg s
      · obtain ⟨site⟩ := s; cases site <;> simp [stateTime, idle, regT, idleExitT]
    rcases quiet_state hpre hX ht hok hsw.1.1 hG hk hσ with ⟨s, rfl, -⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact (Progress.Time.prologue_lt_reg s).trans_le hlo
    · obtain ⟨site, i⟩ := s
      cases site <;> simp [nextKind, storeKind] at hkd
    · obtain ⟨site⟩ := s
      cases site <;> simp [nextKind, idleKind] at hkd
  eq := by
    intro g h k k' d d' hsw hG hk hσ hpc hk' hσ' hpc'
    have hG' : warpOf L h = 13 ∨ warpOf L h = 15 := by rw [sameWarp_warp hsw]; exact hG
    have hwe := sameWarp_warp hsw
    rcases quiet_exit_site hpre hX ht hok hsw.1.1 hG hk hσ hpc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases quiet_exit_site hpre hX ht hok hsw.1.2.1 hG' hk' hσ' hpc' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h2, h4, T_same hsw]
    · omega
    · omega
    · rw [h2, h4]

/-- **`Cross.WarpExitAgree`** from the correction warps' part. -/
theorem warpExitAgree_of_corr (hcorr : CorrWarpExitAgree L X) : WarpExitAgree L X := by
  intro g h k k' pc pc' d d' hsw hσ hσ' he he'
  have hw := warp_lt hpre g
  have hsched := quietWarpSched hpre hX ht hok
  by_cases h8 : warpOf L g < 8
  · exact softWarpExitAgree hpre hX ht hok h8 hsw he he'
  by_cases h12 : warpOf L g < 12
  · exact hcorr (by omega) h12 hsw hσ hσ' he he'
  by_cases h12' : warpOf L g = 12
  · exact mmaWarpExitAgree hpre hX ht hok h12' hsw hσ hσ' he he'
  by_cases h14 : warpOf L g = 14
  · exact loaderWarpExitAgree hpre hX ht hok h14 hsw hσ hσ' he he'
  exact exitAgree_of hpre hX ht hok hsched (quietExitTimes hpre hX ht hok) (by omega) hsw hσ hσ'
    he he'

/-- **`Cross.WarpExitAbove`** from the correction warps' part. -/
theorem warpExitAbove_of_corr (hcorr : CorrWarpExitAbove L X) : WarpExitAbove L X := by
  intro g h k pc d d' hsw hσ hk hσ' he'
  have hw := warp_lt hpre g
  have hsched := quietWarpSched hpre hX ht hok
  by_cases h8 : warpOf L g < 8
  · exact softWarpExitAbove hpre hX ht hok h8 hsw hσ hk he'
  by_cases h12 : warpOf L g < 12
  · exact hcorr (by omega) h12 hsw hσ hk hσ' he'
  by_cases h12' : warpOf L g = 12
  · exact mmaWarpExitAbove hpre hX ht hok h12' hsw hσ hk hσ' he'
  by_cases h14 : warpOf L g = 14
  · exact loaderWarpExitAbove hpre hX ht hok h14 hsw hσ hk hσ' he'
  exact exitAbove_of hpre hX hsched (quietExitTimes hpre hX ht hok) (by omega) hsw hσ hk hσ' he'

/-- **`Cross.WarpSched`.** -/
theorem warpSched_all : ∃ S, WarpSched L X S :=
  warpSched_of_corr hpre hX ht hok (corrWarpSched hpre hX ht hok)

/-- **`Cross.WarpExitAgree`.** -/
theorem warpExitAgree_all : WarpExitAgree L X :=
  warpExitAgree_of_corr hpre hX ht hok fun hw hw' hs _ _ he he' =>
    Cross.WarpExitAgree_corr hpre hX ht hok hw hw' hs he he'

/-- **`Cross.WarpExitAbove`.** -/
theorem warpExitAbove_all : WarpExitAbove L X :=
  warpExitAbove_of_corr hpre hX ht hok fun hw hw' hs hσ hk _ he' =>
    Cross.WarpExitAbove_corr hpre hX ht hok hw hw' hs hσ hk he'

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsSoftValBase)
/-! # The softmax values: the recurrence and the loaded scores

The reference exponent and row sum of tile `u` for the scores `S` are the recurrence of the code
(`Softmax.refM`, `Softmax.rowL` with the scale `P.scale` and `n = kvBlocks P` tiles per item):
`softC P S u = P.scale · refM … u`, `softL P S u = rowL … u`. Their relations (`sumFirst`,
`refStep`, `sumStep`) hold by the recurrence. The scale register reads as `P.scale`
(`soft_sc_eq`). Under `SoftLoads S`, every load of the thread returned single-precision numbers
(`soft_loadsF32`), and the scores of the trace prefix (`Softmax.tsc`) are `S` on every loaded
tile (`soft_tsc_S`), hence so are the recurrence's values (`soft_refM_S`, `soft_rowL_S`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The reference exponent of tile `u`. -/
@[expose] def softC (P : Params) (S : Nat → Nat → ℝ) (u : Nat) : ℝ :=
  P.scale * Softmax.refM P.scale (kvBlocks P) S u

/-- The row sum after tile `u`. -/
@[expose] def softL (P : Params) (S : Nat → Nat → ℝ) (u : Nat) : ℝ :=
  Softmax.rowL P.scale (kvBlocks P) S u

theorem softValues_sumFirst (P : Params) (S : Nat → Nat → ℝ) (u : Nat)
    (h : u % kvBlocks P = 0) :
    softL P S u = ∑ k ∈ Finset.range 128, (2 : ℝ) ^ (P.scale * S u k - softC P S u) := by
  rw [softL, Softmax.rowL_first h]
  rfl

theorem softValues_refStep (P : Params) (S : Nat → Nat → ℝ) (u : Nat)
    (h : u % kvBlocks P ≠ 0) : softC P S (u - 1) ≤ softC P S u := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by cases u <;> simp_all⟩
  exact Softmax.refM_mono h

theorem softValues_sumStep (P : Params) (S : Nat → Nat → ℝ) (u : Nat)
    (h : u % kvBlocks P ≠ 0) :
    softL P S u = softL P S (u - 1) * 2 ^ (softC P S (u - 1) - softC P S u) +
      ∑ k ∈ Finset.range 128, (2 : ℝ) ^ (P.scale * S u k - softC P S u) := by
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by cases u <;> simp_all⟩
  rw [softL, Softmax.rowL_loop h]
  rfl

/-- The scale register reads as the scale. -/
theorem soft_sc_eq (hpre : Pre P L mem0) : Softmax.sc L = P.scale := by
  obtain ⟨bits, hb, hp, hv⟩ := hpre.paramScale
  cases hq : f32Value bits with
  | none => simp [hq] at hv
  | some q =>
    simp only [hq, Option.map_some, Option.some.injEq] at hv
    have hs : Softmax.scaleV L = b32 bits := by
      simp only [Softmax.scaleV, hp, Option.getD_some, truncBits, BitVec.toNat_ofNat, b32]
      congr 2
      omega
    have h1 := Softmax.scale_ok hpre
    rw [hs, valFloat_b32 hq (by omega)] at h1
    injection h1 with h1
    rw [← h1, hv]

/-- The reference after a loop tile from the previous reference and the tile's scores. -/
theorem soft_mN_refM {L : Launch} {d : Softmax.D} {sc : ℝ} {n v : Nat} {S : Nat → Nat → ℝ}
    (hsc : Softmax.sc L = sc) (hm : d.mR = Softmax.refM sc n S v)
    (hs : ∀ j < 128, d.s j = S (v + 1) j) (hmod : (v + 1) % n ≠ 0) :
    Softmax.mN L d = Softmax.refM sc n S (v + 1) := by
  rw [Softmax.refM_loop hmod, ← hm, Softmax.mNr_congr (fun k hk => (hs k hk).symm)]
  unfold Softmax.mN Softmax.gap Softmax.mNr
  rw [hsc]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **Under `SoftLoads`, every load of the thread returned 32 single-precision numbers.** -/
theorem soft_loadsF32 {h : Nat} {S : Nat → Nat → ℝ} (hw : warpOf L h < 8)
    (hS : SoftLoads L X h S) (i : Nat) : Softmax.LoadsF32 ((X.tr h).take i) := by
  intro x hx pc a vals hxe
  subst hxe
  obtain ⟨j, -, hget⟩ := get_of_mem_take hx
  have hl := (soft_tld hpre hX ht hw hget).choose_spec.choose_spec.choose_spec.2.2.2.2.2
  refine ⟨hl, fun v hv => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hv
  have hpos := (ScoreFacts_soft_ld hpre hX ht (V5.Frame.lt_of_get hX hget) hw ⟨pc, hget⟩).2.2
  have := hS ⟨pc, hget⟩ (u := sPolls L X h (warpOf L h / 4) j - 1) (by omega) hp
  rw [List.getElem?_eq_getElem hp] at this
  exact ⟨_, Option.some.inj this⟩

/-- **Under `SoftLoads`, the scores of a loaded tile of the trace prefix are `S`.** -/
theorem soft_tsc_S {h : Nat} {S : Nat → Nat → ℝ} (hw : warpOf L h < 8)
    (hS : SoftLoads L X h S) {i u k : Nat}
    (h4 : 4 * u + 4 ≤ tcLdsIn (Softmax.tmem L h 0) (Softmax.tmem L h 128) ((X.tr h).take i))
    (hk : k < 128) : Softmax.tsc L h ((X.tr h).take i) u k = S u k := by
  have ho : 4 * u + k / 32 <
      ((X.tr h).take i).countP (tcLdAt (Softmax.tmem L h 0) (Softmax.tmem L h 128)) := by
    unfold tcLdsIn at h4; omega
  obtain ⟨b, hb, x, hxb, hpx, hcb⟩ := nth_countP ho
  obtain ⟨xpc, a, vals, sh, rfl⟩ : ∃ pc a vals sh, x = ⟨pc, .tc (.ld a vals sh)⟩ := by
    obtain ⟨pc, kd⟩ := x
    cases kd <;> simp [tcLdAt] at hpx
    rename_i tk
    cases tk <;> simp_all
  obtain rfl := tc_shape_of_get hpre hX ht hxb (.inl rfl)
  have hget : X.get (h, b) = some ⟨xpc, .tc (.ld a vals .s32x32b)⟩ := hxb
  obtain ⟨d, lp, c, -, hc, hi, hs, ha, hl⟩ := soft_tld hpre hX ht hw hget
  obtain ⟨h1, h2, -, -⟩ := soft_tile hpre hi (.inl ⟨lp, c, hs⟩)
  have q := hc.tcLd
  unfold tcLdsIn at q
  rw [hcb, Softmax.ldPos_ld hs] at q
  have e4 : 4 * Softmax.trips L * d.i = 4 * (Softmax.trips L * d.i) := by ring
  have hu : u = Softmax.trips L * d.i + Softmax.tileNo d := by omega
  have hcc : c.val = k / 32 := by omega
  -- the load's S-full polls and columns
  have hsp : sPolls L X h (warpOf L h / 4) b = u + 1 := by
    unfold sPolls; rw [soft_sFullBar, hc.score, h1]; omega
  have hS' := hS ⟨xpc, hget⟩ hsp (p := k % 32) (by rw [hl]; omega)
  have hcol : (tcDataCell32 L h a (k % 32)).column - 128 * (warpOf L h / 4) = k := by
    rw [ha, soft_column L h h _ _ hw (by omega)]
    have : Softmax.stOf L h = warpOf L h / 4 := rfl
    omega
  rw [hcol] at hS'
  -- the load is the one of the trace prefix's ordinal
  have hlv : Softmax.loadValsAt L h ((X.tr h).take i) (4 * u + k / 32) = vals := by
    have hxi : ((X.tr h).take i)[b]? = some ⟨xpc, .tc (.ld a vals .s32x32b)⟩ := by
      rw [List.getElem?_take_of_lt hb]; exact hxb
    have hf := Softmax.filter_getElem_countP
        (p := tcLdAt (Softmax.tmem L h 0) (Softmax.tmem L h 128))
      hxi hpx
    rw [List.take_take, Nat.min_eq_left (by omega), hcb] at hf
    unfold Softmax.loadValsAt
    rw [hf]
  unfold Softmax.tsc
  rw [hlv, List.getD_eq_getElem?_getD, hS', Option.getD_some]
  simp [rd32, valFloat, pure, Except.pure, Except.toOption]

theorem soft_refM_S {h : Nat} {S : Nat → Nat → ℝ} (hw : warpOf L h < 8)
    (hS : SoftLoads L X h S) {i u : Nat}
    (h4 : 4 * u + 4 ≤ tcLdsIn (Softmax.tmem L h 0) (Softmax.tmem L h 128) ((X.tr h).take i))
    (sc : ℝ) (n : Nat) :
    Softmax.refM sc n (Softmax.tsc L h ((X.tr h).take i)) u = Softmax.refM sc n S u :=
  Softmax.refM_congr fun _ hu' _ hk => soft_tsc_S hpre hX ht hw hS (by omega) hk

theorem soft_rowL_S {h : Nat} {S : Nat → Nat → ℝ} (hw : warpOf L h < 8)
    (hS : SoftLoads L X h S) {i u : Nat}
    (h4 : 4 * u + 4 ≤ tcLdsIn (Softmax.tmem L h 0) (Softmax.tmem L h 128) ((X.tr h).take i))
    (sc : ℝ) (n : Nat) :
    Softmax.rowL sc n (Softmax.tsc L h ((X.tr h).take i)) u = Softmax.rowL sc n S u :=
  Softmax.rowL_congr fun _ hu' _ hk => soft_tsc_S hpre hX ht hw hS (by omega) hk

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsSoftValues)
/-! # `ValueFacts.soft`: the softmax values

For scores `S` its loads returned (`SoftLoads`), a softmax thread's values are the recurrence
`softC P S`, `softL P S` (`FactsSoftValBase`). At its state, the reference and the row sum are
the recurrence of the trace prefix's scores (`Counts.refs`), the state's scores are the tile's
loaded scores (`words_scores`), and those are `S` on loaded tiles (`soft_tsc_S`):

* a probability store of tile `u` writes, at source `p` of the store of columns `64 + 16 c …`,
  the pack of keys `32 c + 2 p` and `32 c + 2 p + 1` (`pst_keys_*`; the low half is the lower
  key, as `pKey`), each `2 ^ (P.scale · S u k - softC u)` (`p0_eq`, `p1_eq`, the reference
  `refM` of the tile);
* the store of the rescale factor of loop trip `t` (generation `(n + 1) j + 1 + t`) reads as
  `2 ^ (c (n j + t) - c (n j + t + 1))` (`alpha_eq`); the store of the row sum (generation
  `(n + 1) j + n`) is the row sum after the item's last tile. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The probability of key `k` at a store site of the first tile (`p0`) or a loop tile (`p1`). -/
@[expose] def pkVal (L : Launch) (lp : Bool) (d : Softmax.D) (k : Nat) : ℝ :=
  if lp then Softmax.p1 L d k else Softmax.p0 L d k

/-- The keys of every store site, when the scale word reads as a number and the reference and
the words are single-precision payloads. -/
theorem pst_keys {g : Nat} {d : Softmax.D} {t : TState} {ta : Nat} {ss : List Opnd} {lp : Bool}
    {c : Fin 4} (hsc : Softmax.ScaleOk L) {x : ℝ} (hm : d.m = .float .f32 x)
    (hwf : Softmax.WordsF32 d.w) (hs : d.site = .pst lp c) (h : Softmax.AtD L g d t)
    (hc : kernel.code[(Softmax.Site.pst lp c).pc]? = some ⟨none, .tcSt ta ss⟩) :
    ∀ p < 16, ∃ r, ss[p]? = some (.reg r) ∧ t.regs r = some (.pair
      (.float .f16 (pkVal L lp d (32 * c.val + 2 * p)))
      (.float .f16 (pkVal L lp d (32 * c.val + 2 * p + 1)))) := by
  cases lp <;> rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
  · exact Softmax.pst_keys_0 hsc hm hwf hs h hc
  · exact Softmax.pst_keys_1 hsc hm hwf hs h hc
  · exact Softmax.pst_keys_2 hsc hm hwf hs h hc
  · exact Softmax.pst_keys_3 hsc hm hwf hs h hc
  · exact Softmax.pst_keys_4 hsc hm hwf hs h hc
  · exact Softmax.pst_keys_5 hsc hm hwf hs h hc
  · exact Softmax.pst_keys_6 hsc hm hwf hs h hc
  · exact Softmax.pst_keys_7 hsc hm hwf hs h hc

/-- The reading of a reference that is a single-precision payload. -/
theorem mR_of {d : Softmax.D} {x : ℝ} (h : d.m = .float .f32 x) : d.mR = x := by
  rw [Softmax.D.mR, h, Softmax.rd32_float]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`SoftValues.pStore`.** -/
theorem SoftValues_pStore {h : Nat} {S : Nat → Nat → ℝ} (hw : warpOf L h < 8)
    (hS : SoftLoads L X h S) :
    SoftPStores L X h fun u k => (2 : ℝ) ^ (P.scale * S u k - softC P S u) := by
  intro i a p u vals hst hsp hp
  obtain ⟨pc, he⟩ := hst
  obtain ⟨d, t, ins, o, -, hc, hi, hat, hcode, hf, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  have hscE := soft_sc_eq hpre
  have hnE := soft_trips_eq hpre
  have hsc0 := Softmax.scale_ok hpre
  have hF := soft_loadsF32 hpre hX ht hw hS i
  obtain ⟨hH, hRl⟩ := hc.refs hF hsc0
  cases hsd : d.site with
  | pst lp cc =>
    simp only [Softmax.Ev, hsd] at hev
    obtain ⟨vals', hk⟩ := hev
    injection hk with hk
    injection hk with ha hv
    subst ha hv
    obtain ⟨ta, ss, hcd, hl⟩ := pst_len lp cc
    rw [hsd] at hcode hf
    obtain rfl := Option.some.inj (hcode.symm.trans hcd)
    have hp16 : p < 16 := by rw [fires_tcSt_len (fun _ h => by cases h) hf rfl, hl] at hp; exact hp
    have hwf := Softmax.words_f32 hc.words hF (by simp [Softmax.chunks, hsd])
    obtain ⟨xm, hmx⟩ : ∃ x, d.m = .float .f32 x := by
      cases lp
      · exact ⟨_, hH (by rw [hsd]; rfl)⟩
      · exact ⟨_, (hRl (.inl (by rw [hsd]; rfl))).1⟩
    obtain ⟨r, hss, hr⟩ := pst_keys hsc0 hmx hwf hsd hat hcd p hp16
    rw [fires_tcSt_vals (fun _ h => by cases h) hf rfl hss hr]
    have hkey : pKey L h (Softmax.tmem L h (64 + 16 * cc.val)) p = 32 * cc.val + 2 * p := by
      unfold pKey
      rw [soft_column L h h _ _ hw (by omega)]
      have : Softmax.stOf L h = warpOf L h / 4 := rfl
      omega
    rw [hkey]
    -- the tile and its loads
    obtain ⟨h1, h2, -, h0⟩ := soft_tile hpre hi (.inr ⟨lp, cc, hsd⟩)
    have hu : u = Softmax.trips L * d.i + Softmax.tileNo d := by
      unfold sPolls at hsp; rw [soft_sFullBar, hc.score, h1] at hsp; omega
    have hld : Softmax.ldPos d = 4 * Softmax.tileNo d + 4 := by
      obtain ⟨site, ii, tt, w, mm, ll⟩ := d
      simp only at hsd ⊢
      subst hsd
      cases lp <;> simp [Softmax.ldPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip]
    have h4 : 4 * u + 4 ≤ tcLdsIn (Softmax.tmem L h 0) (Softmax.tmem L h 128)
        ((X.tr h).take i) := by
      rw [hc.tcLd, hld, hu]; ring_nf; omega
    have hsc := Softmax.words_scores hc.words hF (by simp [Softmax.chunks, hsd])
    rw [← hu] at hsc
    have hsS : ∀ k < 128, d.s k = S u k := fun k hk =>
      (hsc k hk).trans (soft_tsc_S hpre hX ht hw hS h4 hk)
    -- the probability of a key
    have hp1 : ∀ k < 128, pkVal L lp d k = (2 : ℝ) ^ (P.scale * S u k - softC P S u) := by
      intro k hk
      cases lp
      · have hT : Softmax.tileNo d = 0 := (h0.mp (by rw [hsd]; rfl))
        rw [hT, Nat.add_zero] at hu
        have hm := mR_of (hH (by rw [hsd]; rfl))
        rw [← hu, soft_refM_S hpre hX ht hw hS h4] at hm
        simp only [pkVal, Bool.false_eq_true, ↓reduceIte]
        rw [Softmax.p0_eq, hsS k hk, hm, hscE, softC, hnE]
      · have htr := hi.trip (by rw [hsd]; rfl)
        have hT : Softmax.tileNo d = d.t + 1 := by
          simp [Softmax.tileNo, hsd, Softmax.Site.tile0]
        rw [hT] at hu
        have hm := mR_of (hRl (.inl (by rw [hsd]; rfl))).1
        rw [soft_refM_S hpre hX ht hw hS (u := Softmax.trips L * d.i + d.t) (by omega)] at hm
        have hmod : (Softmax.trips L * d.i + d.t + 1) % Softmax.trips L ≠ 0 := by
          rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hscE] at hm
        have hmN := soft_mN_refM (n := Softmax.trips L) hscE hm
          (fun j hj => by rw [hsS j hj, hu, Nat.add_assoc]) hmod
        simp only [pkVal, ↓reduceIte]
        rw [Softmax.p1_eq, hsS k hk, hmN, hscE, softC, hu, Nat.add_assoc, hnE]
    rw [hp1 _ (by omega), hp1 _ (by omega)]
  | _ => all_goals exfalso; simp [Softmax.Ev, hsd] at hev

/-- The statistics store of a softmax thread at generation `(n + 1) j + 1 + t` (`t + 1 < n`) is
loop trip `t`'s store of the rescale factor, at a state of item `j` and trip `t`; at generation
`(n + 1) j + n` it is item `j`'s store of the row sum, at its last trip. -/
theorem soft_store_gen {g i pc : Nat} {a : Acc} {ws : List Byte} (hw : warpOf L g < 8)
    (he : X.get (g, i) = some ⟨pc, .wr a ws⟩) {j t : Nat} (hlast : t + 1 ≤ Softmax.trips L)
    (hb : barOrd X g i (warpOf L g + 3) = (Softmax.trips L + 1) * j + 1 + t) :
    ∃ d : Softmax.D, Softmax.Counts L g d ((X.tr g).take i) ∧ Softmax.Inv L g d ∧
      d.i = j ∧ d.t = t ∧
      ((t + 1 < Softmax.trips L ∧ d.site = .alphaSt ∧ ws = (Softmax.alphaV L d).toBytes) ∨
        (t + 1 = Softmax.trips L ∧ d.site = .lSt ∧
          ∃ v, storeValue 32 d.l = .ok v ∧ ws = v.toBytes)) := by
  obtain ⟨d, -, hc, hi, -, -, hs⟩ := soft_wr hpre hX ht hw he
  have hs' : d.site = .alphaSt ∨ d.site = .lSt := hs.imp (·.1) (·.1)
  obtain ⟨-, hb', -⟩ := soft_wr_counts hpre hX ht hw hc hi hs'
  rw [hb'] at hb
  have hdt : d.t + 1 ≤ Softmax.trips L := by
    rcases hs' with h | h
    · exact Nat.le_of_lt (hi.trip (by rw [h]; rfl))
    · exact le_of_eq (hi.last (.inl h))
  obtain ⟨hij, htt⟩ := tile_inj (n := Softmax.trips L + 1) (i := d.i) (i' := j) (T := d.t + 1)
    (T' := t + 1) (by omega) (by omega) (by omega)
  refine ⟨d, hc, hi, hij, by omega, ?_⟩
  rcases hs with ⟨h, hw'⟩ | ⟨h, hw'⟩
  · exact .inl ⟨by have := hi.trip (by rw [h]; rfl); omega, h, hw'⟩
  · exact .inr ⟨by have := hi.last (.inl h); omega, h, hw'⟩

/-- **`SoftValues.alphaStore`.** -/
theorem SoftValues_alphaStore {h : Nat} {S : Nat → Nat → ℝ} (hw : warpOf L h < 8)
    (hS : SoftLoads L X h S) {i pc j t : Nat} {a : Acc} {ws : List Byte}
    (he : X.get (h, i) = some ⟨pc, .wr a ws⟩) (_hs : SoftStore L X h i a true)
    (ht1 : t + 1 < kvBlocks P)
    (hb : barOrd X h i (warpOf L h + 3) = (kvBlocks P + 1) * j + 1 + t) :
    F32Word ws ((2 : ℝ) ^ (softC P S (kvBlocks P * j + t) -
      softC P S (kvBlocks P * j + t + 1))) := by
  have hscE := soft_sc_eq hpre
  have hnE := soft_trips_eq hpre
  rw [← hnE] at ht1 hb ⊢
  obtain ⟨d, hc, hi, rfl, rfl, hcase⟩ := soft_store_gen hpre hX ht hw he (by omega) hb
  rcases hcase with ⟨-, hs, rfl⟩ | ⟨h1, -⟩
  swap
  · omega
  have hF := soft_loadsF32 hpre hX ht hw hS i
  obtain ⟨-, hRl⟩ := hc.refs hF (Softmax.scale_ok hpre)
  have hmx := (hRl (.inl (by rw [hs]; rfl))).1
  have hwf := Softmax.words_f32 hc.words hF (by simp [Softmax.chunks, hs])
  have hm := mR_of hmx
  have hld : Softmax.ldPos d = 4 * (d.t + 1) + 4 := by
    simp [Softmax.ldPos, hs, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip]
  have h4 : 4 * (Softmax.trips L * d.i + d.t + 1) + 4 ≤
      tcLdsIn (Softmax.tmem L h 0) (Softmax.tmem L h 128) ((X.tr h).take i) := by
    rw [hc.tcLd, hld]; ring_nf; omega
  rw [soft_refM_S hpre hX ht hw hS (by omega), hscE] at hm
  have hT : Softmax.tileNo d = d.t + 1 := by simp [Softmax.tileNo, hs, Softmax.Site.tile0]
  have hsc := Softmax.words_scores hc.words hF (by simp [Softmax.chunks, hs])
  rw [hT, ← Nat.add_assoc] at hsc
  have hmod : (Softmax.trips L * d.i + d.t + 1) % Softmax.trips L ≠ 0 := by
    rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have hmN := soft_mN_refM (n := Softmax.trips L) hscE hm
    (fun k hk => (hsc k hk).trans (soft_tsc_S hpre hX ht hw hS h4 hk)) hmod
  have hα : Softmax.alpha L d = (2 : ℝ) ^ (softC P S (Softmax.trips L * d.i + d.t) -
      softC P S (Softmax.trips L * d.i + d.t + 1)) := by
    rw [(Softmax.alpha_eq L d).1, hmN, hm, hscE, softC, softC, hnE]
  rw [← hα]
  exact f32Word_of (alphaV_f32Val (Softmax.scale_ok hpre) hmx hwf)

/-- **`SoftValues.sumStore`.** -/
theorem SoftValues_sumStore {h : Nat} {S : Nat → Nat → ℝ} (hw : warpOf L h < 8)
    (hS : SoftLoads L X h S) {i pc j : Nat} {a : Acc} {ws : List Byte}
    (he : X.get (h, i) = some ⟨pc, .wr a ws⟩) (_hs : SoftStore L X h i a true)
    (hb : barOrd X h i (warpOf L h + 3) = (kvBlocks P + 1) * j + kvBlocks P) :
    F32Word ws (softL P S (kvBlocks P * j + kvBlocks P - 1)) := by
  have hnE := soft_trips_eq hpre
  have hT := soft_trips_pos hpre
  rw [← hnE] at hb ⊢
  obtain ⟨d, hc, hi, rfl, ht', hcase⟩ := soft_store_gen hpre hX ht hw he (j := j)
    (t := Softmax.trips L - 1)
    (by omega) (by rw [hb]; omega)
  rcases hcase with ⟨h1, -⟩ | ⟨-, hs, v, hv, rfl⟩
  · omega
  have hF := soft_loadsF32 hpre hX ht hw hS i
  obtain ⟨-, hRl⟩ := hc.refs hF (Softmax.scale_ok hpre)
  obtain ⟨-, hl⟩ := hRl (.inr (.inl hs))
  rw [hl, storeValue_of_bytes (by rfl)] at hv
  cases hv
  have hld : Softmax.ldPos d = 4 * (d.t + 1) := by
    simp [Softmax.ldPos, hs, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip]
  rw [soft_rowL_S hpre hX ht hw hS (by rw [hc.tcLd, hld]; ring_nf; omega), soft_sc_eq hpre]
  rw [show Softmax.trips L * d.i + Softmax.trips L - 1 = Softmax.trips L * d.i + d.t by omega,
    softL, ← hnE]
  exact f32Word_of (f32Val_float _)

/-- **`ValueFacts.soft`**: every softmax thread computes on the scores it loaded. -/
theorem ValueFacts_soft {h : Nat} {S : Nat → Nat → ℝ} (_hh : h < L.threads)
    (hw : warpOf L h < 8) (hS : SoftLoads L X h S) : ∃ c l, SoftValues P L X h S c l :=
  ⟨softC P S, softL P S,
    { pStore := SoftValues_pStore hpre hX ht hw hS
      sumFirst := softValues_sumFirst P S
      refStep := softValues_refStep P S
      sumStep := softValues_sumStep P S
      alphaStore := fun he hs ht1 hb => SoftValues_alphaStore hpre hX ht hw hS he hs ht1 hb
      sumStore := fun he hs hb => SoftValues_sumStore hpre hX ht hw hS he hs hb }⟩

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
