-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5LoadWait
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsCorrMma
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftRegs
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5Common
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
public meta import Lean

public section

-- ===== from FactsSchedBarCorr =====
/-! # The correction warps' named-barrier schedules against their site table

Barrier 2: the start barrier at `bar0T`, the initial O-free arrivals, every item site and the tail
wait before the end arrival at `tailTime … 2000` (`time_item`), the exit after it (`b2_time`).
The statistics barrier of stage `st`: its syncs are in the slot of their generation, band `C st`
(`+0`, the item's last `+2`); a site of the stage's band after a sync, or of a later band or slot,
is before the next sync in the schedule, a site before it is earlier in its slot
(`sync_time`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.PCC Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Corr

/-- Close a site's comparison with the statistics schedule. -/
macro "stat_close" : tactic => `(tactic| first
  | (apply lt_statS' <;> (try simp only [bandC, span]) <;> omega)
  | (apply lt_same' <;> (try simp only [bandC, span]) <;> (try split_ifs) <;> omega)
  | (apply eq_same' <;> (try simp only [bandC, span]) <;> (try split_ifs) <;> omega))

theorem fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  fin_cases x <;> simp

theorem trips_eq : Correction.trips L = Work.n L := rfl

theorem items_eq (L : Launch) (g : Nat) : Correction.items L g = Work.T L g := rfl

/-- **Every item site of a correction warp is before the tail.** -/
theorem time_item {g : Nat} {d : Correction.D} (hi : Correction.Inv L g d)
    (hin : d.site.inItem = true) :
    correction (Work.n L) (Work.T L g) d < tailTime (Work.n L) (Work.T L g) 0 := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have hiT : i < Work.T L g := hi.item hin
  have htrip := hi.trip
  simp only at htrip hin
  rw [trips_eq] at htrip
  have hb : ∀ (st : Fin 2) (o : Nat), o < 400 → bandC st.val + o < span := fun st o ho => by
    have := st.isLt; simp only [bandC, span]; omega
  cases site with
  | setMaxReg | bar0 | free _ | tailWait | barEnd | exit => simp [Correction.Site.inItem] at hin
  | sync st gen =>
    cases gen
    · exact Progress.Time.lt_tail (by omega) hiT (hb st _ (by decide))
    · exact Progress.Time.lt_tail (by have := htrip rfl; dsimp only; omega) hiT
        (hb st _ (by decide))
    · exact Progress.Time.lt_tail le_rfl hiT (hb st _ (by decide))
  | credit a =>
    fin_cases a
    · exact Progress.Time.lt_tail (by omega) hiT (hb 0 _ (by decide))
    · exact Progress.Time.lt_tail (by have := htrip rfl; dsimp only; omega) hiT (hb 0 _ (by decide))
    · exact Progress.Time.lt_tail (by have := htrip rfl; dsimp only; omega) hiT (hb 1 _ (by decide))
    · exact Progress.Time.lt_tail le_rfl hiT (hb 0 _ (by decide))
    · exact Progress.Time.lt_tail le_rfl hiT (hb 0 _ (by decide))
    · exact Progress.Time.lt_tail le_rfl hiT (hb 1 _ (by decide))
  | ldA st | vote st | rwait st =>
    exact Progress.Time.lt_tail (by have := htrip rfl; dsimp only; omega) hiT (hb st _ (by decide))
  | rld st j | rldW st j | rst st j =>
    exact Progress.Time.lt_tail (by have := htrip rfl; dsimp only; omega) hiT (hb st _ (by omega))
  | oFree st fin =>
    cases fin
    · exact Progress.Time.lt_tail (by have := htrip rfl; dsimp only; omega) hiT
        (hb st _ (by decide))
    · exact Progress.Time.lt_tail le_rfl hiT (hb st _ (by decide))
  | ldL st | oWait st | fWait st | fence st | staged st =>
    exact Progress.Time.lt_tail le_rfl hiT (hb st _ (by decide))
  | fld st j | fldW st j => exact Progress.Time.lt_tail le_rfl hiT (hb st _ (by omega))
  | fst st j h el => exact Progress.Time.lt_tail le_rfl hiT (hb st _ (by omega))

/-- The start and end barriers. -/
@[expose] def isB2 : Correction.Site → Bool
  | .bar0 | .barEnd => true
  | _ => false

/-- **The correction sites against barrier 2's schedule.** -/
theorem b2_time {g : Nat} {d : Correction.D} (hi : Correction.Inv L g d) :
    (isB2 d.site = true → correction (Work.n L) (Work.T L g) d =
      b2S (Work.n L) (Work.T L g) (Correction.bar2Sync d + Correction.bar2Arrive d)) ∧
    (isB2 d.site = false → correction (Work.n L) (Work.T L g) d <
      b2S (Work.n L) (Work.T L g) (Correction.bar2Sync d + Correction.bar2Arrive d)) := by
  by_cases hin : d.site.inItem = true
  · have h1 : isB2 d.site = false := by
      cases hs : d.site <;> simp_all [isB2, Correction.Site.inItem]
    have h2 : Correction.bar2Sync d + Correction.bar2Arrive d = 1 := by
      cases hs : d.site <;>
        simp_all [Correction.bar2Sync, Correction.bar2Arrive, Correction.Site.inItem]
    rw [h1, h2]
    exact ⟨fun h => absurd h (by simp),
      fun _ => (time_item hi hin).trans (Progress.Time.tail_lt (by decide))⟩
  · obtain ⟨site, i, t, aw, a, o⟩ := d
    cases site with
    | setMaxReg =>
      simp only [correction, isB2, Correction.bar2Sync, Correction.bar2Arrive, b2S]; decide
    | bar0 => simp only [correction, isB2, Correction.bar2Sync, Correction.bar2Arrive, b2S]; decide
    | free st =>
      have := st.isLt
      simp only [correction, isB2, Correction.bar2Sync, Correction.bar2Arrive, b2S, freeT]
      exact ⟨fun h => absurd h (by simp),
        fun _ => Progress.Time.fixed_lt (by simp only [base]; omega)⟩
    | tailWait =>
      simp only [correction, isB2, Correction.bar2Sync, Correction.bar2Arrive, b2S]
      exact ⟨fun h => absurd h (by simp), fun _ => Progress.Time.tail_lt (by decide)⟩
    | barEnd =>
      simp only [correction, isB2, Correction.bar2Sync, Correction.bar2Arrive, b2S]
      exact ⟨fun _ => trivial, fun h => absurd h (by simp)⟩
    | exit =>
      simp only [correction, isB2, Correction.bar2Sync, Correction.bar2Arrive, b2S]
      exact ⟨fun h => absurd h (by simp), fun _ => Progress.Time.tail_lt (by decide)⟩
    | _ => simp [Correction.Site.inItem] at hin

/-- The syncs of stage `st`. -/
@[expose] def isSync (st : Nat) : Correction.Site → Bool
  | .sync st' _ => st'.val == st
  | _ => false

/-- **The correction sites against stage `st`'s statistics schedule.** -/
theorem sync_time {g st : Nat} {d : Correction.D} (hn : 0 < Work.n L) (hi : Correction.Inv L g d)
    (hst : st < 2) :
    let c := (Work.n L + 1) * d.i + Correction.syncPos L st d
    (isSync st d.site = true → correction (Work.n L) (Work.T L g) d =
      statS (Work.n L) (Work.T L g) (bandC st) 2 c) ∧
    (isSync st d.site = false → correction (Work.n L) (Work.T L g) d <
      statS (Work.n L) (Work.T L g) (bandC st) 2 c) := by
  intro c
  obtain ⟨site, i, t, aw, a, o⟩ := d
  have hitem := hi.item
  have htail := hi.tail
  have hstart := hi.start
  have htrip := hi.trip
  simp only at hitem htail hstart htrip
  rw [trips_eq] at htrip
  rw [items_eq] at hitem htail
  simp only [c]
  rcases (show st = 0 ∨ st = 1 by omega) with rfl | rfl
  all_goals cases site with
    | setMaxReg | bar0 | free _ =>
      have := hstart (by simp)
      subst this
      simp only [isSync, Correction.syncPos, Nat.mul_zero, Nat.zero_add,
        IsEmpty.forall_iff, true_and, Bool.false_eq_true]
      refine fun _ => fixed_lt_statS ?_
      simp only [correction, freeT, regT, bar0T, base]
      omega
    | tailWait | barEnd | exit =>
      have := htail (by simp [Correction.Site.inItem]) (by simp) (by simp) (by simp)
      subst this
      simp only [isSync, Correction.syncPos, Nat.add_zero,
        IsEmpty.forall_iff, true_and, Bool.false_eq_true]
      exact fun _ => tail_lt_statS (by decide)
    | sync st' gen =>
      have hiT := hitem rfl
      fin_cases st' <;> cases gen <;> (try have ht := htrip rfl) <;>
        simp only [correction, isSync, Correction.syncPos, trips_eq, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, beq_iff_eq, reduceCtorEq,
          ↓reduceIte] <;>
        first
          | (refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩; stat_close)
          | (refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩; stat_close)
    | credit a =>
      have hiT := hitem rfl
      rcases fin6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try have ht := htrip rfl) <;>
        simp only [correction, isSync, Correction.syncPos, trips_eq, Fin.isValue, Fin.val_zero,
          Fin.val_one, reduceCtorEq, Bool.false_eq_true,
          ↓reduceIte] <;>
        (refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩; stat_close)
    | ldA st' | vote st' | rwait st' | ldL st' | oWait st' | fWait st' | fence st' | staged st' =>
      have hiT := hitem rfl
      fin_cases st' <;> (try have ht := htrip rfl) <;>
        simp only [correction, isSync, Correction.syncPos, trips_eq, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, reduceCtorEq, Bool.false_eq_true,
          ↓reduceIte] <;>
        (refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩; stat_close)
    | rld st' j | rldW st' j | rst st' j | fld st' j | fldW st' j =>
      have hiT := hitem rfl
      fin_cases st' <;> (try have ht := htrip rfl) <;>
        simp only [correction, isSync, Correction.syncPos, trips_eq, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, reduceCtorEq, Bool.false_eq_true,
          ↓reduceIte] <;>
        (refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩; stat_close)
    | oFree st' fin =>
      have hiT := hitem rfl
      fin_cases st' <;> cases fin <;> (try have ht := htrip rfl) <;>
        simp only [correction, isSync, Correction.syncPos, trips_eq, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, reduceCtorEq, Bool.false_eq_true,
          ↓reduceIte] <;>
        (refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩; stat_close)
    | fst st' j h el =>
      have hiT := hitem rfl
      fin_cases st' <;>
        simp only [correction, isSync, Correction.syncPos, trips_eq, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, reduceCtorEq, Bool.false_eq_true,
          ↓reduceIte] <;>
        (refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩; stat_close)

end Corr
end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched
-- ===== from FactsSchedBarAll =====
/-! # The per-warp schedules of every named barrier (`Cross.BarSched`)

The schedule of barrier `id` for warp `w` of CTA `c` (`barS`) is its role's: barrier 2 at `b2S`
for the softmax and correction warps and at `b2M` for the MMA warp; the softmax warp's statistics
barrier `w + 3` at `statS` with offset `bandS (w / 4) + 22`; the correction warp's barriers
`w - 5` and `w - 1` (its stages 0 and 1) at `statS` with offset `bandC st`, `+2` in an item's last
slot. Each warp's events are at their times (`barCollSched`, from `barCnt`, `fired_barId` and the
roles' site tables). A thread waits only at a `bar.sync`: on barrier 2 the participants' start
barrier (ordinal 0, all at `bar0T`) and the MMA warp's second one (ordinal 1, after the arrivals
of the end barrier); on a statistics barrier the correction warp's syncs, after the softmax
warp's arrivals of the same ordinal (band `S st` before band `C st`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.PCC Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The MMA warp's barrier 2 -/

/-- The MMA warp's barrier sites. -/
@[expose] def Mma.isB2 : Mma.Site → Bool
  | .bar0 | .bar1 => true
  | _ => false

theorem Mma.item_b2 {s : Mma.Site} (hs : Mma.ItemSite s) : Mma.bar2A s = 1 ∧ Mma.isB2 s = false :=
  by cases s <;> simp_all [Mma.ItemSite, Mma.bar2A, Mma.isB2]

/-- **The MMA warp's sites against barrier 2's schedule.** -/
theorem Mma.b2_time (hpre : Pre P L mem0) {g : Nat} {d : Mma.D} (hi : Mma.Inv L g d) :
    (Mma.isB2 d.site = true →
      mma (Work.n L) (Work.T L g) d = b2M (Work.n L) (Work.T L g) (Mma.bar2A d.site)) ∧
    (Mma.isB2 d.site = false →
      mma (Work.n L) (Work.T L g) d < b2M (Work.n L) (Work.T L g) (Mma.bar2A d.site)) := by
  by_cases hI : Mma.ItemSite d.site
  · obtain ⟨h1, h2⟩ := Mma.item_b2 hI
    rw [h1, h2]
    exact ⟨fun h => absurd h (by simp),
      fun _ => (Mma.time_item hpre hi hI).2.trans (Progress.Time.tail_lt (by decide))⟩
  · obtain ⟨s, i, t, b⟩ := d
    cases s <;> simp only [Mma.ItemSite, not_true_eq_false] at hI
    all_goals simp only [mma, Mma.bar2A, Mma.isB2, b2M, reduceCtorEq, IsEmpty.forall_iff,
      true_and, and_true, Bool.false_eq_true, forall_const]
    all_goals first
      | decide
      | exact Progress.Time.fixed_lt (by decide)
      | exact Progress.Time.tail_lt (by decide)


/-! ### The schedule -/

/-- The schedule of named barrier `id` for warp `cw.2` of CTA `cw.1`. -/
@[expose] def barS (L : Launch) (id : Nat) (cw : Nat × Nat) (k : Nat) : Nat :=
  if cw.2 < 8 then
    (if id = 2 then b2S (Work.n L) (Tc L cw.1) k
      else statS (Work.n L) (Tc L cw.1) (bandS (cw.2 / 4) + 22) 0 k)
  else if cw.2 < 12 then
    (if id = 2 then b2S (Work.n L) (Tc L cw.1) k
      else if id = cw.2 - 5 then statS (Work.n L) (Tc L cw.1) (bandC 0) 2 k
      else statS (Work.n L) (Tc L cw.1) (bandC 1) 2 k)
  else b2M (Work.n L) (Tc L cw.1) k

theorem barS_mono (L : Launch) (id : Nat) (cw : Nat × Nat) (k : Nat) :
    barS L id cw k < barS L id cw (k + 1) := by
  unfold barS
  split_ifs with h1 h2 h3 h4 h5
  · exact b2S_mono _ _ k
  · exact statS_mono (by simp only [bandS, span]; omega) k
  · exact b2S_mono _ _ k
  · exact statS_mono (by decide) k
  · exact statS_mono (by decide) k
  · exact b2M_mono _ _ k

theorem barGroup_lt {id w : Nat} (h : BarGroup id w) : w < 13 := by
  rcases h with ⟨-, h⟩ | ⟨st, k, hst, hk, -, h | h⟩ <;> omega

theorem barGroup_soft {id w : Nat} (h : BarGroup id w) (hw : w < 8) : id = 2 ∨ id = w + 3 := by
  rcases h with ⟨h, -⟩ | ⟨st, k, hst, hk, rfl, h | h⟩
  · exact .inl h
  · right; simp only [statsId]; omega
  · omega

theorem barGroup_corr {id w : Nat} (h : BarGroup id w) (hw : 8 ≤ w) (hw' : w < 12) :
    id = 2 ∨ id = w - 5 ∨ id = w - 1 := by
  rcases h with ⟨h, -⟩ | ⟨st, k, hst, hk, rfl, h | h⟩
  · exact .inl h
  · omega
  · right; simp only [statsId]; omega

theorem barGroup_mma {id : Nat} (h : BarGroup id 12) : id = 2 := by
  rcases h with ⟨h, -⟩ | ⟨st, k, hst, hk, rfl, h | h⟩ <;> omega

theorem barS_ge (L : Launch) (id : Nat) (cw : Nat × Nat) (k : Nat) : bar0T ≤ barS L id cw k := by
  have h1 : ∀ n T k, bar0T ≤ b2S n T k := fun n T k => by
    match k with
    | 0 => exact le_rfl
    | 1 => exact (Progress.Time.fixed_lt (by decide)).le
    | k + 2 => exact (Progress.Time.fixed_lt (by decide)).le
  have h2 : ∀ n T k, bar0T ≤ b2M n T k := fun n T k => by
    match k with
    | 0 => exact le_rfl
    | 1 => exact (Progress.Time.fixed_lt (by decide)).le
    | k + 2 => exact (Progress.Time.fixed_lt (by decide)).le
  unfold barS
  split_ifs
  all_goals first | exact h1 _ _ _ | exact h2 _ _ _ | exact (fixed_lt_statS (by decide)).le

theorem barS_zero (L : Launch) (cw : Nat × Nat) : barS L 2 cw 0 = bar0T := by
  unfold barS; split_ifs <;> first | rfl | (exfalso; omega)

theorem barS_one (L : Launch) (cw : Nat × Nat) :
    barS L 2 cw 1 ≤ b2M (Work.n L) (Tc L cw.1) 1 := by
  unfold barS
  split_ifs
  all_goals first | exact le_rfl | exact b2S_le_b2M _ _ le_rfl | (exfalso; omega)

theorem statS_le {n T a b a' b' c : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    statS n T a b c ≤ statS n T a' b' c := by
  unfold statS; split_ifs <;> omega

/-! ### The sites against the schedules -/

theorem soft_isB2 (L : Launch) (g : Nat) (s : Softmax.D) :
    (barIdOf L g (.inr (.softmax s)) == some 2) = Soft.isB2 s.site := by
  cases h : s.site <;> simp [barIdOf, Soft.isB2, h]

theorem soft_isGen (L : Launch) (g : Nat) (s : Softmax.D) :
    (barIdOf L g (.inr (.softmax s)) == some (warpOf L g + 3)) = Soft.isGen s.site := by
  cases h : s.site <;> simp [barIdOf, Soft.isGen, h]

theorem corr_isB2 (L : Launch) (g : Nat) (c : Correction.D) (hw : 8 ≤ warpOf L g) :
    (barIdOf L g (.inr (.corr c)) == some 2) = Corr.isB2 c.site := by
  cases h : c.site <;> simp [barIdOf, Corr.isB2, h]
  omega

theorem corr_isSync (L : Launch) (g : Nat) (c : Correction.D) (hw : 8 ≤ warpOf L g) (st : Nat)
    (hst : st < 2) :
    (barIdOf L g (.inr (.corr c)) == some (warpOf L g - 5 + 4 * st)) = Corr.isSync st c.site := by
  cases h : c.site <;> simp [barIdOf, Corr.isSync, h] <;> omega

theorem mma_isB2 (L : Launch) (g : Nat) (m : Mma.D) :
    (barIdOf L g (.inr (.mma m)) == some 2) = Mma.isB2 m.site := by
  cases h : m.site <;> simp [barIdOf, Mma.isB2, h]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched
-- ===== from FactsSchedBarW =====
/-! # `Cross.BarSched`: every named barrier's per-warp schedule

Each participant warp's events on barrier `id` are at the times of `barS L id` (`barCollSched`),
and a thread's `bar.sync` is no earlier than the other participants' events of its ordinal
(`barSync`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.PCC Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- A followed state's events on each barrier, for a participant. -/
theorem barCnt_eq {g k id : Nat} {d : ThreadD} (hg : g < L.threads)
    (hG : BarGroup id (warpOf L g)) (hk : k ≤ (X.tr g).length) (hσ : St L X g k = some (some d)) :
    ((X.tr g).take k).countP (Execution.isBarId id) = barCnt L g id d := by
  obtain ⟨hJ, -, hw⟩ := state_facts hpre hX ht hok hg hk hσ
  have hlt := barGroup_lt hG
  rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', m, rfl⟩ | ⟨hw', -⟩ |
      ⟨hw', s, rfl⟩ | ⟨hw', hw'', c, rfl⟩
  · exact prologue_not_bar hJ.1 id
  · omega
  · omega
  · exact mma_barCnt hpre hX ht hw' hJ
  · omega
  · exact soft_barCnt hpre hX ht hw' hJ
  · exact corr_barCnt hpre hX ht hw' hw'' hJ

/-- **Each participant warp's events on barrier `id` are on its schedule.** -/
theorem barCollSched (id : Nat) :
    V5.Progress.CollSched (timed L) X (Execution.isBarId id) (warpKey L)
      (fun g => BarGroup id (warpOf L g)) (barS L id) := by
  have hn : 0 < Work.n L := (trips_pos hpre)
  refine V5.Progress.collSched_of (fun g d => barCnt L g id d) (fun g d => barIdOf L g d == some id)
    (fun hg hG hk hσ => barCnt_eq hpre hX ht hok hg hG hk hσ)
    (fun hg _ hσ he => fired_barId hpre hX ht hok hg hσ he) ?_ (barS_mono L id)
  intro g k d hg hG hk hσ
  obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hk hσ
  have hlt := barGroup_lt hG
  rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', -⟩ | ⟨hw', -⟩ | ⟨hw', m, rfl⟩ | ⟨hw', -⟩ |
      ⟨hw', s, rfl⟩ | ⟨hw', hw'', c, rfl⟩
  · refine ⟨fun h => absurd h (by simp [barIdOf]), fun _ => ?_⟩
    have := Progress.Time.prologue_lt_reg p.site
    have := barS_ge L id (warpKey L g) (barCnt L g id (.inl p))
    simp only [stateTime]
    simp only [regT, bar0T] at *
    omega
  · omega
  · omega
  · have h2 := barGroup_mma (hw' ▸ hG)
    subst h2
    have hh := Mma.b2_time hpre (g := g) (d := m) (by simp at hinv; exact hinv.1)
    have hS : barS L 2 (warpKey L g) = b2M (Work.n L) (Work.T L g) := by
      funext k; simp [barS, warpKey, hw', T_eq]
    simp only [stateTime, barCnt, ↓reduceIte, mma_isB2, hS]
    exact hh
  · omega
  · have hst : warpOf L g / 4 < 2 := by omega
    have hinv' : Softmax.Inv L g s := hinv
    rcases barGroup_soft hG hw' with rfl | rfl
    · have hh := Soft.b2_time hn hinv' hst
      have hS : barS L 2 (warpKey L g) = b2S (Work.n L) (Work.T L g) := by
        funext k; simp [barS, warpKey, hw', T_eq]
      have h3 : ¬ (2 = warpOf L g + 3) := by omega
      simp only [stateTime, barCnt, ↓reduceIte, h3, Nat.add_zero, soft_isB2, hS]
      exact hh
    · have hh := Soft.gen_time hn hinv' hst
      have h2 : ¬ (warpOf L g + 3 = 2) := by omega
      have hS : barS L (warpOf L g + 3) (warpKey L g) =
          statS (Work.n L) (Work.T L g) (bandS (warpOf L g / 4) + 22) 0 := by
        funext k; simp [barS, warpKey, hw', h2, T_eq]
      simp only [stateTime, barCnt, ↓reduceIte, h2, Nat.zero_add, soft_isGen, hS]
      exact hh
  · have hinv' : Correction.Inv L g c := hinv
    rcases barGroup_corr hG hw' hw'' with rfl | rfl | rfl
    · have hh := Corr.b2_time hinv'
      have hS : barS L 2 (warpKey L g) = b2S (Work.n L) (Work.T L g) := by
        funext k
        have : ¬ warpOf L g < 8 := by omega
        simp [barS, warpKey, this, hw'', T_eq]
      have h5 : ¬ (2 = warpOf L g - 5) := by omega
      have h1 : ¬ (2 = warpOf L g - 1) := by omega
      simp only [stateTime, barCnt, ↓reduceIte, h5, h1, Nat.add_zero, corr_isB2 L g c hw', hS]
      exact hh
    · have hh := Corr.sync_time hn hinv' (st := 0) (by decide)
      have h2 : ¬ (warpOf L g - 5 = 2) := by omega
      have h1 : ¬ (warpOf L g - 5 = warpOf L g - 1) := by omega
      have hS : barS L (warpOf L g - 5) (warpKey L g) =
          statS (Work.n L) (Work.T L g) (bandC 0) 2 := by
        funext k
        have : ¬ warpOf L g < 8 := by omega
        simp [barS, warpKey, this, hw'', h2, T_eq]
      have hc := corr_isSync L g c hw' 0 (by decide)
      simp only [Nat.mul_zero, Nat.add_zero] at hc
      simp only [stateTime, barCnt, ↓reduceIte, h2, h1, Nat.add_zero, Nat.zero_add, hc, hS]
      exact hh
    · have hh := Corr.sync_time hn hinv' (st := 1) (by decide)
      have h2 : ¬ (warpOf L g - 1 = 2) := by omega
      have h5 : ¬ (warpOf L g - 1 = warpOf L g - 5) := by omega
      have hS : barS L (warpOf L g - 1) (warpKey L g) =
          statS (Work.n L) (Work.T L g) (bandC 1) 2 := by
        funext k
        have : ¬ warpOf L g < 8 := by omega
        simp [barS, warpKey, this, hw'', h2, h5, T_eq]
      have hc := corr_isSync L g c hw' 1 (by decide)
      rw [show warpOf L g - 5 + 4 * 1 = warpOf L g - 1 by omega] at hc
      simp only [stateTime, barCnt, ↓reduceIte, h2, h5, Nat.zero_add, hc, hS]
      exact hh

/-- The barrier of a followed state's barrier event is its site's. -/
theorem bar_site {g j pc id : Nat} {cnt : Option Nat} {m : BarMode} {d : ThreadD}
    (hg : g < L.threads) (he : X.get (g, j) = some ⟨pc, .bar id cnt m⟩)
    (hσ : St L X g j = some (some d)) : barIdOf L g d = some id := by
  have h := fired_barId hpre hX ht hok (id := id) hg hσ he
  simp only [Execution.isBarId, beq_self_eq_true] at h
  exact (beq_iff_eq.mp h.symm)

/-- **A thread's `bar.sync` is no earlier than the other participants' events of its
ordinal.** -/
theorem barSync {id g y j pc : Nat} {cnt : Option Nat} {d : ThreadD} (hg : g < L.threads)
    (_hy : y < L.threads) (hc : y / L.block = g / L.block) (hG : BarGroup id (warpOf L y))
    (he : X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩) (hσ : St L X g j = some (some d)) :
    barS L id (warpKey L y) (barOrd X g j id) ≤ barS L id (warpKey L g) (barOrd X g j id) := by
  have hj : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hid := bar_site hpre hX ht hok hg he hσ
  have hcta : ctaOf L y = ctaOf L g := hc
  obtain ⟨hJ, -, hw⟩ := state_facts hpre hX ht hok hg hj.le hσ
  rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', l, rfl⟩ | ⟨hw', m, rfl⟩ |
      ⟨hw', s, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', hw'', c, rfl⟩
  · simp [barIdOf] at hid
  · simp [barIdOf] at hid
  · simp [barIdOf] at hid
  · -- the MMA warp: its start barrier (ordinal 0) or its second `bar.sync` (ordinal 1)
    have hb : Execution.isBar ⟨pc, .bar id cnt .sync⟩ = true := rfl
    have hcl := mma_counts_class hpre hX ht hw' j
    rcases mma_bar_event hpre hX ht hw' he hb with ⟨hx, h0⟩ | ⟨hx, h1⟩
    · simp only [Event.mk.injEq, Kind.bar.injEq] at hx
      obtain ⟨-, rfl, -, -⟩ := hx
      have : barOrd X g j 2 = 0 := by unfold barOrd; rw [← hcl.1, h0]
      rw [this, barS_zero, barS_zero]
    · simp only [Event.mk.injEq, Kind.bar.injEq] at hx
      obtain ⟨-, rfl, -, -⟩ := hx
      have : barOrd X g j 2 = 1 := by unfold barOrd; rw [← hcl.1, h1]
      rw [this]
      refine (barS_one L _).trans (le_of_eq ?_)
      simp [barS, warpKey, hw', hcta]
  · simp [barIdOf] at hid
  · -- a softmax thread syncs only at its start barrier
    rcases soft_origin hpre hX ht he hw' (not_ub hpre hX ht hok hg hσ he) with
      ⟨p, hp, -⟩ | ⟨s', t, ins, o, hs', -, -, -, -, -, hev⟩
    · have hp' : St L X g j = some (some (.inl p)) := hp
      rw [hσ] at hp'; cases hp'
    have hs'' : St L X g j = some (some (.inr (.softmax s'))) := hs'
    rw [hσ] at hs''
    cases hs''
    have hb0 : s.site = .bar0 := by
      cases hs : s.site <;> simp only [Softmax.Ev, hs] at hev <;> simp_all
    have hid2 : id = 2 := by simp [barIdOf, hb0] at hid; exact hid.symm
    subst hid2
    have h0 := barCnt_eq hpre hX ht hok hg (.inl ⟨rfl, by omega⟩) hj.le hσ
    have : barOrd X g j 2 = 0 := by
      unfold barOrd; rw [h0]
      simp [barCnt, Softmax.bar2Sync, Softmax.bar2Arrive, hb0]
    rw [this, barS_zero, barS_zero]
  · -- a correction thread: its start barrier, or a sync of a stage after the softmax arrivals
    rcases corr_origin hpre hX ht he hw' hw'' (not_ub hpre hX ht hok hg hσ he) with
      ⟨p, hp, -⟩ | ⟨c', t, ins, o, hs', -, -, -, -, -, hev⟩
    · have hp' : St L X g j = some (some (.inl p)) := hp
      rw [hσ] at hp'; cases hp'
    have hs'' : St L X g j = some (some (.inr (.corr c'))) := hs'
    rw [hσ] at hs''
    cases hs''
    have hev := (hev (fun h => by cases h)).2
    have hk0 := corr_kOf (L := L) hw' hw''
    cases hs : c.site with
    | bar0 =>
      have hid2 : id = 2 := by simp [barIdOf, hs] at hid; exact hid.symm
      subst hid2
      have h0 := barCnt_eq hpre hX ht hok hg (.inl ⟨rfl, by omega⟩) hj.le hσ
      have : barOrd X g j 2 = 0 := by
        unfold barOrd; rw [h0]
        have a : ¬ (2 = warpOf L g - 5) := by omega
        have b : ¬ (2 = warpOf L g - 1) := by omega
        simp [barCnt, Correction.bar2Sync, Correction.bar2Arrive, hs, a, b]
      rw [this, barS_zero, barS_zero]
    | sync st gen =>
      have hid' : id = warpOf L g - 5 + 4 * st.val := by
        simp [barIdOf, hs] at hid; exact hid.symm
      have hst := st.isLt
      have h2 : id ≠ 2 := by omega
      -- the participants of the barrier: the softmax warp of the stage and this warp
      rcases hG with ⟨h, -⟩ | ⟨st', k, hst', hk, hidk, hwy | hwy⟩
      · exact absurd h h2
      · have hk' : k = warpOf L g - 8 ∧ st' = st.val := by
          simp only [statsId] at hidk; omega
        have hwy8 : warpOf L y < 8 := by omega
        have hS1 : barS L id (warpKey L y) = statS (Work.n L) (Tc L (ctaOf L g))
            (bandS st.val + 22) 0 := by
          funext n
          have : warpOf L y / 4 = st.val := by omega
          simp [barS, warpKey, hwy8, h2, hcta, this]
        rw [hS1]
        rcases Softmax.fin2_cases st with rfl | rfl
        · have hS2 : barS L id (warpKey L g) = statS (Work.n L) (Tc L (ctaOf L g))
              (bandC 0) 2 := by
            funext n
            unfold barS
            simp only [warpKey, Fin.val_zero] at hid' ⊢
            split_ifs <;> first | (exfalso; omega) | simp [show id = warpOf L g - 5 by omega]
          rw [hS2]
          exact statS_le (by simp only [bandS, bandC]; omega) (by omega)
        · have hS2 : barS L id (warpKey L g) = statS (Work.n L) (Tc L (ctaOf L g))
              (bandC 1) 2 := by
            funext n
            unfold barS
            simp only [warpKey, Fin.val_one] at hid' ⊢
            split_ifs <;> first | (exfalso; omega) |
              simp [show ¬ id = warpOf L g - 5 by omega]
          rw [hS2]
          exact statS_le (by simp only [bandS, bandC]; omega) (by omega)
      · have hwe : warpOf L y = warpOf L g := by simp only [statsId] at hidk; omega
        rw [show warpKey L y = warpKey L g by simp [warpKey, hwe, hcta]]
    | barEnd => simp only [hs] at hev; cases hev
    | _ => simp [barIdOf, hs] at hid

/-- **The per-warp schedules of every named barrier.** -/
theorem barSched : BarSched L X := fun id =>
  ⟨barS L id, barCollSched hpre hX ht hok id,
    fun hg hy hc hG he hσ => barSync hpre hX ht hok hg hy hc hG he hσ⟩

/-- **`Cross.BarMember`**: a thread's event on a named barrier is a participant warp's. -/
theorem barMember : BarMember L X := by
  intro g j pc id cnt m hg he
  obtain ⟨d, hσ⟩ := V5.Frame.event_state (C := code L) (fun _ hg => sound hpre hg) hX ht he
    (fun _ _ h => by cases h)
  have hid := bar_site hpre hX ht hok hg he hσ
  have hj : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, -, hw⟩ := state_facts hpre hX ht hok hg hj.le hσ
  rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', l, rfl⟩ | ⟨hw', mm, rfl⟩ |
      ⟨hw', s, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', hw'', c, rfl⟩
  · simp [barIdOf] at hid
  · simp [barIdOf] at hid
  · simp [barIdOf] at hid
  · have : id = 2 := by
      revert hid; simp only [barIdOf]; split <;> simp <;> omega
    exact .inl ⟨this, by omega⟩
  · simp [barIdOf] at hid
  · revert hid; simp only [barIdOf]; split
    · intro h; exact .inl ⟨by simp at h; omega, by omega⟩
    · intro h; exact .inl ⟨by simp at h; omega, by omega⟩
    · intro h
      simp at h
      exact .inr ⟨warpOf L g / 4, warpOf L g % 4, by omega, by omega,
        by simp only [statsId]; omega, .inl (by omega)⟩
    · simp
  · revert hid; simp only [barIdOf]; split
    · intro h; exact .inl ⟨by simp at h; omega, by omega⟩
    · intro h; exact .inl ⟨by simp at h; omega, by omega⟩
    · rename_i st _ _
      intro h
      simp at h
      exact .inr ⟨st.val, warpOf L g - 8, st.isLt, by omega,
        by simp only [statsId]; omega, .inr (by omega)⟩
    · simp

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched
-- ===== from FactsSchedStep =====
/-! # The state after a named-barrier event (`Cross.BarStepUp`)

After a named-barrier event a thread's machine is at a later state, or has stopped:

* the softmax warps: the start barrier moves to the first item's first statistics poll (or the
  tail's), a `gen` to the tile's first store (or the machine stops when the exponent run rejects
  its inputs), the item's last `gen` to the next item's first poll or the tail, the end barrier to
  the exit (`barStepUp_soft`);
* the MMA warp: the start barrier to the base's read-back, the second `bar.sync` to the hand-off
  arrival (`barStepUp_mma`);
* the correction warps: `Cross.barStepUp_corr`;
* no other site is a named barrier (`barIdOf`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.PCC Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The state after a softmax event, from the state before it. -/
theorem soft_succ {g j : Nat} {e : Event} {d : Softmax.D}
    (he : X.get (g, j) = some e) (hσ : St L X g j = some (some (.inr (.softmax d)))) :
    St L X g (j + 1) = (Softmax.next L g d e).map (Option.map (.inr ∘ .softmax)) := by
  unfold St at hσ ⊢
  rw [V5.Frame.stateAt_succ he, hσ]
  rfl

/-- The state after an MMA event, from the state before it. -/
theorem mma_succ {g j : Nat} {e : Event} {d : Mma.D}
    (he : X.get (g, j) = some e) (hσ : St L X g j = some (some (.inr (.mma d)))) :
    St L X g (j + 1) = (Mma.next L g d e).map (Option.map (.inr ∘ .mma)) := by
  unfold St at hσ ⊢
  rw [V5.Frame.stateAt_succ he, hσ]
  rfl

/-- **`BarStepUp`, softmax part.** -/
theorem barStepUp_soft {g j : Nat} {e : Event} {s : Softmax.D} (hi : Softmax.Inv L g s)
    (he : X.get (g, j) = some e) (hσ : St L X g j = some (some (.inr (.softmax s))))
    (hb : (barIdOf L g (.inr (.softmax s))).isSome) :
    (∃ d', St L X g (j + 1) = some (some d') ∧
      stateTime L g (.inr (.softmax s)) < stateTime L g d') ∨ St L X g (j + 1) = none := by
  rw [soft_succ he hσ]
  obtain ⟨site, i, t, w, m, l⟩ := s
  have hitem := hi.item
  simp only at hitem
  have hI : Softmax.items L g = Work.T L g := rfl
  rw [hI] at hitem
  have hb' : ∀ o, o < 600 → bandS (Softmax.stOf L g) + o < span := fun o ho => by
    have := hi.warp; simp only [bandS, span, Softmax.stOf]; omega
  cases site with
  | bar0 =>
    left
    simp only [Softmax.next]
    split_ifs
    · exact ⟨_, rfl, by
        simp only [stateTime, softmax]; exact Progress.Time.fixed_lt (by decide)⟩
    · exact ⟨_, rfl, by
        simp only [stateTime, softmax, tailTime]; exact Progress.Time.fixed_lt (by decide)⟩
  | barEnd =>
    left
    exact ⟨_, rfl, by simp only [stateTime, softmax]; exact Progress.Time.tail_lt (by decide)⟩
  | gen jj =>
    rcases Softmax.fin3_cases jj with rfl | rfl | rfl
    · simp only [Softmax.next]
      split_ifs
      · left
        exact ⟨_, rfl, by
          simp only [stateTime, softmax, Function.comp, softSlot]
          exact Progress.Time.lt_of_off (by simp)⟩
      · right; rfl
    · simp only [Softmax.next]
      split_ifs
      · left
        exact ⟨_, rfl, by
          simp only [stateTime, softmax, Function.comp, softSlot]
          exact Progress.Time.lt_of_off (by simp)⟩
      · right; rfl
    · left
      have hiT : i < Work.T L g := hitem rfl
      simp only [Softmax.next, Softmax.nextItem]
      split_ifs
      · exact ⟨_, rfl, by
          simp only [stateTime, softmax, Function.comp]
          exact Progress.Time.lt_of_item le_rfl (by omega) (hb' _ (by decide))⟩
      · refine ⟨_, rfl, ?_⟩
        simp only [stateTime, softmax, Function.comp]
        exact Progress.Time.lt_tail le_rfl hiT (hb' _ (by decide))
  | _ => simp [barIdOf] at hb

/-- **`BarStepUp`, MMA part.** -/
theorem barStepUp_mma {g j : Nat} {e : Event} {m : Mma.D}
    (he : X.get (g, j) = some e) (hσ : St L X g j = some (some (.inr (.mma m))))
    (hb : (barIdOf L g (.inr (.mma m))).isSome) :
    ∃ d', St L X g (j + 1) = some (some d') ∧
      stateTime L g (.inr (.mma m)) < stateTime L g d' := by
  rw [mma_succ he hσ]
  obtain ⟨site, i, t, b⟩ := m
  cases site with
  | bar0 => exact ⟨_, rfl, by simp only [stateTime, mma, Function.comp]; decide⟩
  | bar1 =>
    exact ⟨_, rfl, by
      simp only [stateTime, mma, mmaTail, Function.comp]; exact Progress.Time.tail_lt (by decide)⟩
  | _ => simp [barIdOf] at hb

/-- **`TcStepUp`, MMA part**: after an allocation, relinquishment or deallocation. -/
theorem tcStepUp_mma {g j : Nat} {e : Event} {m : Mma.D}
    (he : X.get (g, j) = some e) (hσ : St L X g j = some (some (.inr (.mma m))))
    (hk : mmaKind m.site = .tmem) :
    ∃ d', St L X g (j + 1) = some (some d') ∧
      stateTime L g (.inr (.mma m)) < stateTime L g d' := by
  rw [mma_succ he hσ]
  obtain ⟨site, i, t, b⟩ := m
  cases site <;> simp only [mmaKind, reduceCtorEq] at hk
  · simp only [Mma.next]
    split_ifs
    · exact ⟨_, rfl, by simp only [stateTime, mma, Function.comp]; decide⟩
    · exact ⟨_, rfl, by simp only [stateTime, mma, Function.comp]; decide⟩
  · exact ⟨_, rfl, by
      simp only [stateTime, mma, mmaTail, Function.comp]; exact Progress.Time.tail_lt (by decide)⟩
  · exact ⟨_, rfl, by
      simp only [stateTime, mma, mmaTail, Function.comp]; exact Progress.Time.tail_lt (by decide)⟩

/-- **`TcStepUp`, softmax part**: after a load, its wait, a store or a store wait; the machine
stops at a load's wait whose words it rejects. -/
theorem tcStepUp_soft {g j : Nat} {e : Event} {s : Softmax.D}
    (he : X.get (g, j) = some e) (hσ : St L X g j = some (some (.inr (.softmax s))))
    (hev : Softmax.Ev L g s e) (hk : tcKind (softmaxKind s.site) = true) :
    (∃ d', St L X g (j + 1) = some (some d') ∧
      stateTime L g (.inr (.softmax s)) < stateTime L g d') ∨ St L X g (j + 1) = none := by
  rw [soft_succ he hσ]
  obtain ⟨site, i, t, w, m, l⟩ := s
  cases site with
  | ld lp c =>
    obtain ⟨vals, hv⟩ := hev
    left
    simp only [Softmax.next, hv]
    exact ⟨_, rfl, by
      simp only [stateTime, softmax, Function.comp]; exact Progress.Time.lt_of_off (by omega)⟩
  | ldW lp c =>
    simp only [Softmax.next]
    split_ifs
    · left
      rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
      all_goals (try cases lp)
      all_goals exact ⟨_, rfl, by
        simp only [stateTime, softmax, Function.comp, Softmax.afterLoad, softSlot]
        exact Progress.Time.lt_of_off (by simp)⟩
    · right; rfl
  | pst lp c =>
    left
    rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
    all_goals exact ⟨_, rfl, by
      simp only [stateTime, softmax, Function.comp]; exact Progress.Time.lt_of_off (by simp)⟩
  | pwait lp h =>
    left
    rcases Softmax.fin2_cases h with rfl | rfl
    all_goals exact ⟨_, rfl, by
      simp only [stateTime, softmax, Function.comp]; exact Progress.Time.lt_of_off (by simp)⟩
  | _ => simp [softmaxKind, tcKind] at hk

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X) (hok : SitesTmplOk L)
include hpre hX ht hok

/-- **`Cross.TcStepUp`.** -/
theorem tcStepUp : TcStepUp L X := by
  intro g j k d hg hK hσ
  obtain ⟨⟨e, he, hp⟩, -⟩ := hK
  have hj : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hkind := (fired_kind hpre hX hok hg hσ he).2.1
  rw [hp] at hkind
  obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hj.le hσ
  rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', l, rfl⟩ | ⟨hw', m, rfl⟩ |
      ⟨hw', s, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', hw'', c, rfl⟩
  · rw [prologue_tcKind p] at hkind; cases hkind
  · obtain ⟨site⟩ := s; cases site <;> simp [nextKind, idleKind, tcKind] at hkind
  · cases hs : l.site <;> simp [nextKind, loaderKind, tcKind, hs] at hkind
  · refine .inl (tcStepUp_mma he hσ ?_)
    have := mma_tcKind m.site
    simp only [nextKind] at hkind
    rw [this] at hkind
    exact beq_iff_eq.mp hkind.symm
  · cases hs : s.site <;> simp [nextKind, storeKind, tcKind, hs] at hkind
  · rcases soft_origin hpre hX ht he hw' (not_ub hpre hX ht hok hg hσ he) with
      ⟨p, hp', -⟩ | ⟨s', t, ins, o, hs', -, -, -, -, -, hev⟩
    · have hp'' : St L X g j = some (some (.inl p)) := hp'
      rw [hσ] at hp''; cases hp''
    have hs'' : St L X g j = some (some (.inr (.softmax s'))) := hs'
    rw [hσ] at hs''
    cases hs''
    exact tcStepUp_soft he hσ hev hkind.symm
  · exact Cross.tcStepUp_corr hpre hX ht hw' hw'' ⟨⟨e, he, hp⟩, rfl⟩ hσ

/-- **`Cross.BarStepUp`.** -/
theorem barStepUp : BarStepUp L X := by
  intro g j pc id cnt md d hg he hσ
  have hid := bar_site hpre hX ht hok hg he hσ
  have hj : j < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨-, hinv, hw⟩ := state_facts hpre hX ht hok hg hj.le hσ
  rcases role_cases hw with ⟨p, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', l, rfl⟩ | ⟨hw', m, rfl⟩ |
      ⟨hw', s, rfl⟩ | ⟨hw', s, rfl⟩ | ⟨hw', hw'', c, rfl⟩
  · simp [barIdOf] at hid
  · simp [barIdOf] at hid
  · simp [barIdOf] at hid
  · exact .inl (barStepUp_mma he hσ (by rw [hid]; rfl))
  · simp [barIdOf] at hid
  · exact barStepUp_soft hinv he hσ (by rw [hid]; rfl)
  · exact .inl (Cross.barStepUp_corr hpre hX ht hw' hw'' he hσ)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- ===== from FactsSoftScore =====
/-! # The softmax fields of `ScoreFacts`

A softmax load of tile `T` of item `i` reads its row of its stage's scores, with `n i + T + 1`
successful S-full polls and `n i + T` P-ready arrivals before it, and its implicit
`tcgen05.wait::ld` is the thread's next event (`ScoreFacts_soft_ld`). The loads of a tile come
before its stores, since at a load the thread has made the stores of the earlier tiles only
(`ScoreFacts_soft_ld_st`), and a store site is passed once per tile, so two stores of a cell in
one tile are one event (`ScoreFacts_soft_st_one`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The instruction of a load's wait site is the load. -/
theorem Softmax.code_ldW (lp : Bool) (c : Fin 4) :
    ∃ ds ta, kernel.code[(Softmax.Site.ldW lp c).pc]? = some ⟨none, .tcLd ds ta⟩ := by
  cases lp
  · exact ⟨_, _, Softmax.code_ld false c⟩
  · exact ⟨_, _, Softmax.code_ld true c⟩

/-- At a load's wait every event is the wait. -/
theorem ldW_event {g : Nat} {d : Softmax.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {lp : Bool} {c : Fin 4} (hs : d.site = .ldW lp c)
    (h : Softmax.AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e o) :
    e.kind = .tc .waitLd := by
  rw [hs] at hc hf
  obtain ⟨ds, ta, hc'⟩ := Softmax.code_ldW lp c
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have hw : asms.any (·.tcLdWait t.pc) = true := by
    rw [h.1, hs]
    cases lp
    · exact Softmax.wait_ld false c
    · exact Softmax.wait_ld true c
  have hsub : t.sub ≠ 0 := by rw [h.2.1, hs]; simp [Softmax.Site.sub]
  simp only [eventTmpl, tcLdTmpl, hw, ↓reduceIte, hsub, Fires] at hf
  rw [hf.1]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **`ScoreFacts.soft_ld`.** -/
theorem ScoreFacts_soft_ld {h i a : Nat} {vals : List Value} (_hh : h < L.threads)
    (hw : warpOf L h < 8) (he : X.TLd (h, i) a vals .s32x32b) :
    (∀ j < vals.length, InS (warpOf L h / 4) (tcDataCell32 L h a j)) ∧
    (i + 1 < (X.tr h).length → ∃ pc, X.get (h, i + 1) = some ⟨pc, .tc .waitLd⟩) ∧
    pArr L X h (warpOf L h / 4) i + 1 = sPolls L X h (warpOf L h / 4) i := by
  obtain ⟨pc, he⟩ := he
  obtain ⟨d, lp, c, hσ, hc, hi, hs, ha, hl⟩ := soft_tld hpre hX ht hw he
  have hst : Softmax.stOf L h = warpOf L h / 4 := rfl
  refine ⟨fun j hj => ?_, fun hlen => ?_, ?_⟩
  · simp only [InS]
    rw [ha, soft_column L h h (32 * c.val) j hw (by omega)]
    omega
  · obtain ⟨x, hx⟩ : ∃ x, X.get (h, i + 1) = some x := ⟨_, List.getElem?_eq_getElem hlen⟩
    have hn : Softmax.next L h d ⟨pc, .tc (.ld a vals .s32x32b)⟩ =
        some (some { d with site := .ldW lp c, w := Softmax.loadW d.w c.val vals }) := by
      simp only [Softmax.next, hs]
    have hσ' : V5.Frame.stateAt (code L) X h (i + 1) = some (some (.inr (.softmax
        { d with site := .ldW lp c, w := Softmax.loadW d.w c.val vals }))) := by
      rw [soft_succ hσ he, hn]
      rfl
    have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
    obtain ⟨t, ins, o, hat, -, hcd, hf⟩ := V5.Frame.fired_site hC hX hx hσ' (.inl rfl)
    have hk := ldW_event (d := { d with site := .ldW lp c, w := Softmax.loadW d.w c.val vals })
      rfl hat hcd hf
    exact ⟨x.pc, by rw [hx, ← hk]⟩
  · unfold pArr sPolls
    rw [soft_pReadyBar, soft_sFullBar, hc.pReady, hc.score]
    have ht0 := hi.tile0
    have htr := hi.trip
    obtain ⟨site, ii, tt, w, mm, l⟩ := d
    simp only at hs ht0 htr ⊢
    subst hs
    cases lp <;>
      simp [Softmax.pPos, Softmax.sPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.inTrip, Softmax.Site.tile0Ld, Softmax.Site.afterP] at ht0 htr ⊢
    omega

omit hX ht in
/-- The S-full polls before a load or store site are `n i + T + 1` for its tile `T < n`, and
the stores before it are `4 n i + 4 T` plus the stores of the tile made. -/
theorem soft_tile {g : Nat} {d : Softmax.D} (hi : Softmax.Inv L g d)
    (hs : (∃ lp c, d.site = .ld lp c) ∨ ∃ lp c, d.site = .pst lp c) :
    Softmax.sPos d = Softmax.tileNo d + 1 ∧ Softmax.tileNo d < Softmax.trips L ∧
      Softmax.stPos d = 4 * Softmax.tileNo d + (match d.site with | .pst _ c => c.val | _ => 0) ∧
      (d.site.tile0 = true ↔ Softmax.tileNo d = 0) := by
  have ht0 := hi.tile0
  have htr := hi.trip
  have hn := soft_trips_pos hpre
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs ht0 htr ⊢
  rcases hs with ⟨lp, c, rfl⟩ | ⟨lp, c, rfl⟩ <;> cases lp
  all_goals simp [Softmax.sPos, Softmax.tileNo, Softmax.stPos, Softmax.Site.tile0,
    Softmax.Site.tile0Ld, Softmax.Site.inTrip] at ht0 htr ⊢
  all_goals omega

/-- **`ScoreFacts.soft_ld_st`.** -/
theorem ScoreFacts_soft_ld_st {h i i' a a' : Nat} {vals vals' : List Value}
    (_hh : h < L.threads) (hw : warpOf L h < 8) (he : X.TLd (h, i) a vals .s32x32b)
    (he' : X.TSt (h, i') a' vals' .s32x32b)
    (hs : sPolls L X h (warpOf L h / 4) i = sPolls L X h (warpOf L h / 4) i') : i < i' := by
  obtain ⟨pc, he⟩ := he
  obtain ⟨pc', he'⟩ := he'
  obtain ⟨d, lp, c, -, hc, hi, hsd, -, -⟩ := soft_tld hpre hX ht hw he
  obtain ⟨d', lp', c', -, hc', hi', hsd', ha', -⟩ := soft_tst hpre hX ht hw he'
  obtain ⟨h1, h2, h3, -⟩ := soft_tile hpre hi (.inl ⟨lp, c, hsd⟩)
  obtain ⟨h1', h2', h3', -⟩ := soft_tile hpre hi' (.inr ⟨lp', c', hsd'⟩)
  unfold sPolls at hs
  rw [soft_sFullBar, hc.score, hc'.score, h1, h1'] at hs
  obtain ⟨hii, hT⟩ := tile_inj (i := d.i) (i' := d'.i) h2 h2' (by omega)
  by_contra hlt
  have hne : i ≠ i' := by
    intro hh; subst hh; rw [he] at he'; cases he'
  have hcnt := countP_take_lt (k := i)
    (p := tcStAt (Softmax.tmem L h 64) (Softmax.tmem L h 128)) he'
    (by rw [ha']; simp [tcStAt, Softmax.tmem]; omega) (by omega)
  have q1 := hc.tcSt
  have q2 := hc'.tcSt
  unfold tcStsIn at q1 q2
  rw [q1, q2, h3, h3', hii, hT, hsd, hsd'] at hcnt
  simp only at hcnt
  omega

/-- **`ScoreFacts.soft_st_one`.** -/
theorem ScoreFacts_soft_st_one {h i i' a a' j j' : Nat} {vals vals' : List Value}
    (_hh : h < L.threads) (hw : warpOf L h < 8) (he : X.TSt (h, i) a vals .s32x32b)
    (he' : X.TSt (h, i') a' vals' .s32x32b) (hj : j < vals.length) (hj' : j' < vals'.length)
    (hcell : tcDataCell32 L h a j = tcDataCell32 L h a' j')
    (hs : sPolls L X h (warpOf L h / 4) i = sPolls L X h (warpOf L h / 4) i') : i = i' := by
  obtain ⟨pc, he⟩ := he
  obtain ⟨pc', he'⟩ := he'
  obtain ⟨d, lp, c, -, hc, hi, hsd, ha, hl⟩ := soft_tst hpre hX ht hw he
  obtain ⟨d', lp', c', -, hc', hi', hsd', ha', hl'⟩ := soft_tst hpre hX ht hw he'
  obtain ⟨h1, h2, h3, -⟩ := soft_tile hpre hi (.inr ⟨lp, c, hsd⟩)
  obtain ⟨h1', h2', h3', -⟩ := soft_tile hpre hi' (.inr ⟨lp', c', hsd'⟩)
  unfold sPolls at hs
  rw [soft_sFullBar, hc.score, hc'.score, h1, h1'] at hs
  obtain ⟨hii, hT⟩ := tile_inj (i := d.i) (i' := d'.i) h2 h2' (by omega)
  have hcol := congrArg TcMma.Cell.column hcell
  rw [ha, ha', soft_column L h h _ _ hw (by omega), soft_column L h h _ _ hw (by omega)] at hcol
  have hcc : c.val = c'.val := by omega
  have hP : ∀ {x y : Nat} {e : Event}, X.get (h, x) = some e →
      tcStAt (Softmax.tmem L h 64) (Softmax.tmem L h 128) e = true →
      x < y → ((X.tr h).take x).countP (tcStAt (Softmax.tmem L h 64) (Softmax.tmem L h 128)) + 1
        ≤ ((X.tr h).take y).countP (tcStAt (Softmax.tmem L h 64) (Softmax.tmem L h 128)) :=
    fun hx hp hxy => countP_take_lt hx hp hxy
  have q1 := hc.tcSt
  have q2 := hc'.tcSt
  unfold tcStsIn at q1 q2
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · have := hP he (by rw [ha]; simp [tcStAt, Softmax.tmem]; omega) hlt
    rw [q1, q2, h3, h3', hii, hT, hsd, hsd'] at this
    simp only at this
    omega
  · exact heq
  · have := hP he' (by rw [ha']; simp [tcStAt, Softmax.tmem]; omega) hgt
    rw [q1, q2, h3, h3', hii, hT, hsd, hsd'] at this
    simp only at this
    omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftSt =====
/-! # `ScoreFacts.soft_st`

No softmax site has an undefined-behaviour template (`Softmax.tmpl_ok`), so every event at a
softmax state is the event of its site (`soft_ev_at`). A store `pst lp c` is followed by the
stores `pst lp (c + 1) …` of its group and then a `tcgen05.wait::st` (`pwait`), all `tcgen05`
events and none a poll: a later event that is not a `tcgen05` event comes after that wait, with
the same S-full polls before it (`pst_wait`). The rest of the field is the store's columns and the
counts of its state: `n i + T + 1` S-full polls, `n i + T` warp barriers, and `n i + T` P-ready
arrivals before the stores of columns below `112`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An index below a trace's length has an event. -/
theorem get_of_lt {g j : Nat} (h : j < (X.tr g).length) : ∃ x, X.get (g, j) = some x :=
  ⟨_, List.getElem?_eq_getElem h⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- One step after a store: the next event is a store of the group or the group's wait, at the
next state, with the same S-full polls before it. -/
theorem pst_step {g k e : Nat} {d : Softmax.D} {lp : Bool} {c : Fin 4}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.softmax d))))
    (hs : d.site = .pst lp c) (hke : k < e) (hlen : e < (X.tr g).length) :
    sPolls L X g (warpOf L g / 4) (k + 1) = sPolls L X g (warpOf L g / 4) k ∧
      ∃ d' : Softmax.D, V5.Frame.stateAt (code L) X g (k + 1) = some (some (.inr (.softmax d'))) ∧
        ((∃ c' : Fin 4, c.val + 1 = c'.val ∧ c' ≠ 3 ∧ d'.site = .pst lp c') ∨
          ∃ hh, d'.site = .pwait lp hh) := by
  obtain ⟨x, hx⟩ := get_of_lt (X := X) (g := g) (j := k) (by omega)
  obtain ⟨hev, -, -⟩ := soft_ev_at hpre hX ht hσ hx
  simp only [Softmax.Ev, hs] at hev
  obtain ⟨vals, hk⟩ := hev
  refine ⟨?_, ?_⟩
  · unfold sPolls
    exact okPolls_take_succ _ hx (by intro l p ok acq sc h; rw [hk] at h; cases h)
  have hσ' := soft_succ hσ hx
  rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
  · refine ⟨{ d with site := .pst lp 1 }, ?_, .inl ⟨1, rfl, by decide, rfl⟩⟩
    rw [hσ']; simp only [Softmax.next, hs]; rfl
  · refine ⟨{ d with site := .pst lp 2 }, ?_, .inl ⟨2, rfl, by decide, rfl⟩⟩
    rw [hσ']; simp only [Softmax.next, hs]; rfl
  · refine ⟨{ d with site := .pwait lp 0 }, ?_, .inr ⟨0, rfl⟩⟩
    rw [hσ']; simp only [Softmax.next, hs]; rfl
  · refine ⟨{ d with site := .pwait lp 1 }, ?_, .inr ⟨1, rfl⟩⟩
    rw [hσ']; simp only [Softmax.next, hs]; rfl

/-- **After a store, a later event that is not a `tcgen05` event comes after the group's
`tcgen05.wait::st`**, with the same S-full polls before it. -/
theorem pst_wait {g k e : Nat} {d : Softmax.D} {lp : Bool} {c : Fin 4}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.softmax d))))
    (hs : d.site = .pst lp c) (hne : NonTcAfter X g k e) :
    ∃ w pc, k < w ∧ w < e ∧ X.get (g, w) = some ⟨pc, .tc .waitSt⟩ ∧
      sPolls L X g (warpOf L g / 4) w = sPolls L X g (warpOf L g / 4) k := by
  obtain ⟨hke, ev, hev, hnt⟩ := hne
  have hlen : e < (X.tr g).length := (List.getElem?_eq_some_iff.mp hev).1
  -- the event at a state of the group is a `tcgen05` event, so it is not `e`
  have htc : ∀ {j : Nat} {d' : Softmax.D},
      V5.Frame.stateAt (code L) X g j = some (some (.inr (.softmax d'))) →
      ((∃ c', d'.site = .pst lp c') ∨ ∃ hh, d'.site = .pwait lp hh) → j ≤ e →
      ∃ x, X.get (g, j) = some x ∧ ∃ tk, x.kind = .tc tk := by
    intro j d' hσj hsj hje
    obtain ⟨x, hx⟩ := get_of_lt (X := X) (g := g) (j := j) (by omega)
    obtain ⟨hevx, -, -⟩ := soft_ev_at hpre hX ht hσj hx
    refine ⟨x, hx, ?_⟩
    rcases hsj with ⟨c', hs'⟩ | ⟨hh, hs'⟩ <;> simp only [Softmax.Ev, hs'] at hevx
    · obtain ⟨vals, hk⟩ := hevx; exact ⟨_, hk⟩
    · exact ⟨_, hevx⟩
  -- one step: from a group state at `j < e` either the wait at `j + 1 < e` or a store state
  have one : ∀ {j : Nat} {d' : Softmax.D} {c' : Fin 4},
      V5.Frame.stateAt (code L) X g j = some (some (.inr (.softmax d'))) → d'.site = .pst lp c' →
      j < e →
      sPolls L X g (warpOf L g / 4) (j + 1) = sPolls L X g (warpOf L g / 4) j ∧ j + 1 < e ∧
      ((∃ pc, X.get (g, j + 1) = some ⟨pc, .tc .waitSt⟩) ∨
        ∃ d'' c'', c'.val + 1 = c''.val ∧ c'' ≠ 3 ∧
          V5.Frame.stateAt (code L) X g (j + 1) = some (some (.inr (.softmax d''))) ∧
          d''.site = .pst lp c'') := by
    intro j d' c' hσj hsj hje
    obtain ⟨hS, d'', hσ'', hs''⟩ := pst_step hpre hX ht hσj hsj hje hlen
    have hj1 : j + 1 < e := by
      rcases Nat.lt_or_ge (j + 1) e with h | h
      · exact h
      · have heq : j + 1 = e := by omega
        subst heq
        obtain ⟨x, hx, tk, hk⟩ := htc hσ'' (hs''.imp (fun ⟨c'', _, _, h⟩ => ⟨c'', h⟩) id)
          le_rfl
        rw [hev] at hx
        cases hx
        exact absurd hk (hnt.1 tk)
    refine ⟨hS, hj1, ?_⟩
    rcases hs'' with ⟨c'', h1, h2, h3⟩ | ⟨hh, h3⟩
    · exact .inr ⟨d'', c'', h1, h2, hσ'', h3⟩
    · obtain ⟨x, hx⟩ := get_of_lt (X := X) (g := g) (j := j + 1) (by omega)
      obtain ⟨hevx, -, -⟩ := soft_ev_at hpre hX ht hσ'' hx
      simp only [Softmax.Ev, h3] at hevx
      exact .inl ⟨x.pc, by rw [hx, ← hevx]⟩
  obtain ⟨hS1, h1, r1⟩ := one hσ hs hke
  rcases r1 with ⟨pc, hw⟩ | ⟨d1, c1, hc1, -, hσ1, hs1⟩
  · exact ⟨k + 1, pc, by omega, h1, hw, hS1⟩
  obtain ⟨hS2, h2, r2⟩ := one hσ1 hs1 h1
  rcases r2 with ⟨pc, hw⟩ | ⟨d2, c2, hc2, -, hσ2, hs2⟩
  · exact ⟨k + 2, pc, by omega, h2, hw, hS2.trans hS1⟩
  obtain ⟨hS3, h3, r3⟩ := one hσ2 hs2 h2
  rcases r3 with ⟨pc, hw⟩ | ⟨d3, c3, hc3, hne3, -, -⟩
  · exact ⟨k + 3, pc, by omega, h3, hw, (hS3.trans hS2).trans hS1⟩
  · exfalso
    have := c3.isLt
    omega

/-- **`ScoreFacts.soft_st`.** -/
theorem ScoreFacts_soft_st {h i a : Nat} {vals : List Value} (_hh : h < L.threads)
    (hw : warpOf L h < 8) (he : X.TSt (h, i) a vals .s32x32b) :
    (∀ j < vals.length, InP (warpOf L h / 4) (tcDataCell32 L h a j)) ∧
    ((∀ j < vals.length, ¬ InPHigh (warpOf L h / 4) (tcDataCell32 L h a j)) ∨
      ∀ j < vals.length, InPHigh (warpOf L h / 4) (tcDataCell32 L h a j)) ∧
    1 ≤ sPolls L X h (warpOf L h / 4) i ∧
    warpBars X h i + 1 = sPolls L X h (warpOf L h / 4) i ∧
    ((∀ j < vals.length, InPHigh (warpOf L h / 4) (tcDataCell32 L h a j)) ∨
      pArr L X h (warpOf L h / 4) i + 1 = sPolls L X h (warpOf L h / 4) i) ∧
    ∀ e, NonTcAfter X h i e →
    ∃ w pc, i < w ∧ w < e ∧ X.get (h, w) = some ⟨pc, .tc .waitSt⟩ ∧
      sPolls L X h (warpOf L h / 4) w = sPolls L X h (warpOf L h / 4) i := by
  obtain ⟨pc, he⟩ := he
  obtain ⟨d, lp, c, hσ, hc, hi, hs, ha, hl⟩ := soft_tst hpre hX ht hw he
  have hso : Softmax.stOf L h = warpOf L h / 4 := rfl
  have hcol : ∀ j < vals.length, (tcDataCell32 L h a j).column =
      128 * (warpOf L h / 4) + (64 + 16 * c.val) + j := by
    intro j hj
    rw [ha, soft_column L h h _ _ hw (by omega), hso]
  have hcv := c.isLt
  obtain ⟨h1, h2, -, h0⟩ := soft_tile hpre hi (.inr ⟨lp, c, hs⟩)
  have hS : sPolls L X h (warpOf L h / 4) i = Softmax.trips L * d.i + (Softmax.tileNo d + 1) := by
    unfold sPolls; rw [soft_sFullBar, hc.score, h1]
  have hW : warpBars X h i = Softmax.trips L * d.i + Softmax.tileNo d := by
    unfold warpBars
    rw [hc.warpBar]
    obtain ⟨site, ii, tt, w, mm, l⟩ := d
    simp only at hs ⊢
    subst hs
    cases lp <;> simp [Softmax.wbPos, Softmax.Site.tile0, Softmax.Site.inTrip,
      Softmax.Site.afterWB]
  refine ⟨fun j hj => ?_, ?_, by omega, by omega, ?_, fun e hne => pst_wait hpre hX ht hσ hs hne⟩
  · simp only [InP]; rw [hcol j hj]; omega
  · rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
    · exact .inl fun j hj => by simp only [InPHigh]; rw [hcol j hj]; simp at hl ⊢; omega
    · exact .inl fun j hj => by simp only [InPHigh]; rw [hcol j hj]; simp at hl ⊢; omega
    · exact .inl fun j hj => by simp only [InPHigh]; rw [hcol j hj]; simp at hl ⊢; omega
    · exact .inr fun j hj => by simp only [InPHigh]; rw [hcol j hj]; simp
  · rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl
    rotate_right
    · exact .inl fun j hj => by simp only [InPHigh]; rw [hcol j hj]; simp
    all_goals
      refine .inr ?_
      unfold pArr
      rw [soft_pReadyBar, hc.pReady, hS]
      obtain ⟨site, ii, tt, w, mm, l⟩ := d
      simp only at hs ⊢
      subst hs
      cases lp
      all_goals simp only [Softmax.pPos, Softmax.tileNo, Softmax.Site.tile0,
        Softmax.Site.inTrip, Softmax.Site.afterP, Bool.true_or, Bool.false_or, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true]
      all_goals omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftBarAgree =====
/-! # The softmax parts of `Cross.BarAgree` and `Cross.NoRegReentry`

A softmax thread's named-barrier events are its start barrier, one arrival on its statistics
barrier per generation (`n + 1` per item: `gen 0`, `gen 1` per loop trip, `gen 2`) and its end
barrier (`soft_bar`). So its `N`-th one is `softBarAt L g N`: the start barrier for `N = 0`,
the end barrier after the items, else the arrival at the site of generation `(N - 1) % (n + 1)`
of its item. This depends only on the warp (its cluster's item count, its barrier id), so two
lanes of a warp make the same `N`-th named-barrier event. No step of the softmax machine enters
its register request. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The softmax machine never steps to its register request. -/
theorem Softmax.next_ne_setMaxReg {L : Launch} {g : Nat} {d d' : Softmax.D} {e : Event}
    (hn : Softmax.next L g d e = some (some d')) : d'.site ≠ .setMaxReg := by
  intro h
  obtain ⟨site, i, t, w, m, l⟩ := d
  rcases site with _ | _ | w | lp | ⟨lp, c⟩ | ⟨lp, c⟩ | _ | j | ⟨lp, c⟩ | ⟨lp, c⟩ | lp |
    lp | lp | lp | _ | _ | _
  all_goals (try rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin3_cases j with rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin2_cases c with rfl | rfl)
  all_goals (try cases lp)
  all_goals simp only [Softmax.next, Softmax.nextItem, Softmax.afterStats,
    Softmax.afterLoad] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all

/-- **The softmax part of `Cross.NoRegReentry`.** -/
theorem Cross.NoRegReentry_soft {L : Launch} {g : Nat} {d : Softmax.D} {r' : Role} {e : Event}
    (h : (code L g).next (.inr (.softmax d)) e = some (some (.inr r'))) :
    nextKind (.inr r') ≠ .reg := by
  simp only [code] at h
  rcases hm : Softmax.next L g d e with _ | _ | d'
  · rw [hm] at h; cases h
  · rw [hm] at h; cases h
  · rw [hm] at h
    simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Sum.inr.injEq] at h
    subst h
    have hs := Softmax.next_ne_setMaxReg hm
    simp only [nextKind]
    cases hd : d'.site <;> simp_all [softmaxKind]

/-- The `N`-th named-barrier event of a softmax thread. -/
@[expose] def softBarAt (L : Launch) (g N : Nat) : Event :=
  if N = 0 then ⟨Softmax.Site.bar0.pc, .bar 2 (some 416) .sync⟩
  else if N = 1 + (Softmax.trips L + 1) * Softmax.items L g then
    ⟨Softmax.Site.barEnd.pc, .bar 2 (some 416) .arrive⟩
  else
    ⟨(if (N - 1) % (Softmax.trips L + 1) = 0 then Softmax.Site.gen 0
      else if (N - 1) % (Softmax.trips L + 1) = Softmax.trips L then Softmax.Site.gen 2
      else Softmax.Site.gen 1).pc, .bar (warpOf L g + 3) (some 64) .arrive⟩

/-- Two lanes of a warp have one barrier sequence. -/
theorem softBarAt_warp {g h : Nat} (hs : SameWarp L g h) (N : Nat) :
    softBarAt L g N = softBarAt L h N := by
  obtain ⟨⟨-, -, hc⟩, hw⟩ := hs
  have hw' : warpOf L g = warpOf L h := hw
  have hi : Softmax.items L g = Softmax.items L h := by
    simp only [Softmax.items, Work.T, Work.cid, clusterOf, ctaOf]
    rw [hc]
  unfold softBarAt
  rw [hi, hw']

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- A softmax thread's named-barrier events before an event split into its start barriers, its
statistics arrivals and its end barriers. -/
theorem soft_isBar_split {g k : Nat} (hw : warpOf L g < 8) :
    ((X.tr g).take k).countP Execution.isBar = barEvents 2 416 .sync ((X.tr g).take k) +
      barEvents (warpOf L g + 3) 64 .arrive ((X.tr g).take k) +
      barEvents 2 416 .arrive ((X.tr g).take k) := by
  unfold barEvents
  apply countP_split3
  intro x hx
  obtain ⟨j, -, hj⟩ := get_of_mem_take hx
  obtain ⟨pc, kd⟩ := x
  cases kd with
  | bar id cnt m =>
    rcases soft_bar hpre hX ht hw hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · cases m <;> simp [Execution.isBar, barIs]
    · simp [Execution.isBar, barIs]
  | _ => simp [Execution.isBar, barIs]

/-- **A softmax thread's `N`-th named-barrier event is `softBarAt L g N`.** -/
theorem soft_bar_at {g i : Nat} {x : Event} (hw : warpOf L g < 8) (he : X.get (g, i) = some x)
    (hb : Execution.isBar x = true) :
    x = softBarAt L g (((X.tr g).take i).countP Execution.isBar) := by
  obtain ⟨pc, kd⟩ := x
  obtain ⟨id, cnt, m, rfl⟩ : ∃ id cnt m, kd = .bar id cnt m := by
    cases kd <;> simp_all [Execution.isBar]
  obtain ⟨d, t, ins, o, -, hc, hi, -, -, hf, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  have hpc : d.site.pc = pc := (fires_pc hf).symm
  rw [soft_isBar_split hpre hX ht hw, ← soft_statsId, hc.gen, hc.bar2.1, hc.bar2.2]
  have hT := soft_trips_pos hpre
  have hst := hi.start
  have htl := hi.tail
  have hit := hi.item
  have htr := hi.trip
  have hla := hi.last
  have ht0 := hi.tile0
  have hk := soft_statsId L g
  obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
  simp only at hpc hst htl hit htr hla ht0
  subst hpc
  cases site <;> simp only [Softmax.Ev, Kind.bar.injEq, reduceCtorEq, exists_false] at hev
  · obtain ⟨rfl, rfl, rfl⟩ := hev
    obtain ⟨rfl, rfl⟩ := hst (.inr rfl)
    simp [softBarAt, Softmax.bar2Sync, Softmax.bar2Arrive, Softmax.genPos, Softmax.Site.tile0,
      Softmax.Site.inTrip]
  case gen j =>
    obtain ⟨rfl, rfl, rfl⟩ := hev
    have hi' := hit rfl
    have hg : ∃ r, Softmax.genPos ⟨.gen j, ii, tt, ww, mm, ll⟩ = r ∧ r ≤ Softmax.trips L ∧
        (j = 0 ↔ r = 0) ∧ (j = 2 ↔ r = Softmax.trips L) := by
      rcases Softmax.fin3_cases j with rfl | rfl | rfl
      · refine ⟨0, by simp [Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
          Softmax.Site.afterGen], by omega, ⟨fun _ => rfl, fun _ => rfl⟩,
          ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
      · have := htr rfl
        refine ⟨tt + 1, by simp [Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
          Softmax.Site.inTrip, Softmax.Site.afterGen], by omega,
          ⟨fun h => absurd h (by decide), fun h => by omega⟩,
          ⟨fun h => absurd h (by decide), fun h => by omega⟩⟩
      · have := hla (.inr rfl)
        refine ⟨tt + 1, by simp [Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0,
          Softmax.Site.inTrip, Softmax.Site.afterGen], by omega,
          ⟨fun h => absurd h (by decide), fun h => by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩
    obtain ⟨r, hr, hrn, h0, h2⟩ := hg
    rw [hr]
    simp only [Softmax.bar2Sync, Softmax.bar2Arrive, Nat.add_zero]
    have hmod : ((1 + ((Softmax.trips L + 1) * ii + r)) - 1) % (Softmax.trips L + 1) = r := by
      rw [show 1 + ((Softmax.trips L + 1) * ii + r) - 1 = (Softmax.trips L + 1) * ii + r by
        omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hne : 1 + ((Softmax.trips L + 1) * ii + r) ≠ 1 + (Softmax.trips L + 1) *
        Softmax.items L g := by
      intro heq
      have : (Softmax.trips L + 1) * (ii + 1) ≤ (Softmax.trips L + 1) * Softmax.items L g :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at this
      omega
    have hn0 : ¬ (1 + ((Softmax.trips L + 1) * ii + r) = 0) := by omega
    unfold softBarAt
    simp only [hn0, hne, hmod, hk, ↓reduceIte]
    rcases Softmax.fin3_cases j with rfl | rfl | rfl
    · simp [h0.mp rfl]
    · have a1 : ¬ r = 0 := fun h => absurd (h0.mpr h) (by decide)
      have a2 : ¬ r = Softmax.trips L := fun h => absurd (h2.mpr h) (by decide)
      simp [a1, a2]
    · have a1 : ¬ Softmax.trips L = 0 := by omega
      simp [a1, h2.mp rfl]
  · obtain ⟨rfl, rfl, rfl⟩ := hev
    obtain ⟨rfl, rfl⟩ := htl (.inr (.inl rfl))
    simp [softBarAt, Softmax.bar2Sync, Softmax.bar2Arrive, Softmax.genPos, Softmax.Site.tile0,
      Softmax.Site.inTrip]

/-- **The softmax part of `Cross.BarAgree`**: two lanes of a softmax warp make the same
named-barrier event as their `N`-th. -/
theorem Cross.BarAgree_soft {g h i j : Nat} {x y : Event} (hw : warpOf L g < 8)
    (hs : SameWarp L g h) (hx : X.get (g, i) = some x) (hy : X.get (h, j) = some y)
    (hbx : Execution.isBar x = true) (hby : Execution.isBar y = true)
    (hn : ((X.tr g).take i).countP Execution.isBar =
      ((X.tr h).take j).countP Execution.isBar) : x = y := by
  have hw' : warpOf L h < 8 := by
    have : warpOf L g = warpOf L h := hs.2
    omega
  rw [soft_bar_at hpre hX ht hw hx hbx, soft_bar_at hpre hX ht hw' hy hby, hn,
    softBarAt_warp hs]

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftP2 =====
/-! # The second P-ready objects, the warp barriers and the Tensor Memory roles

Only the elected softmax lane arrives on a second P-ready object (`P2Facts_p2_arrive`): the
loader arrives on ring full barriers, the MMA warp on the handshake barrier, the store warp on
the free barriers, the correction warps on the credit, staged and first P-ready barriers. At its
`p2Arr` site the thread has made one arrival per earlier tile, one warp barrier per tile
(`Counts.warpBar`), and led every election of its trace (`Counts.lead` with the dichotomy of
`Static.elect_dichotomy_take`). A softmax warp barrier names every lane (its code's mask is
`-1`). Tensor Memory loads and stores are instructions of the softmax and correction sites only
(`ScoreFacts_tc_role`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **Only softmax threads arrive on a second P-ready object.** -/
theorem soft_p2_only {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}
    (hg : g < L.threads) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .arrive (pReady2Bar L c st) tx cnt rel sc⟩) :
    warpOf L g < 8 := by
  obtain ⟨r, t, ins, u, hσ, hJ, hat, hi, hc, hf⟩ :=
    role_event hpre hX ht he (fun h => by rcases h with ⟨f, h⟩ | h <;> cases h) (fun h => h)
  have hw := Cross.role_of_state hpre hX hg hσ
  have hk : (⟨pc, .arrive (pReady2Bar L c st) tx cnt rel sc⟩ : Event).kind =
      .arrive (pReady2Bar L c st) tx cnt rel sc := rfl
  have hb := pReady2Bar_eq L c ⟨st, hst⟩
  cases r with
  | softmax d => exact hi.warp
  | store d =>
    exfalso
    obtain ⟨st0, -, h1, -⟩ := Store.ev_arrive (Store.shapeT hpre hg hat hi hc hf)
    rw [Store.freeAt_eq, freeBar_fbar L _ st0.isLt, hb] at h1
    exact absurd (FBar.loc_inj h1).1 (by simp)
  | loader d =>
    exfalso
    obtain ⟨b', hb', hm', -⟩ := Loader.arrive_fact hpre hg hJ hi
      hat hc hf hk
    rw [hb] at hm'
    obtain ⟨rfl, -⟩ := FBar.loc_inj hm'
    simp [FBar.isFull] at hb'
  | mma d =>
    exfalso
    obtain ⟨-, hm', -⟩ := arrive_ev (Mma.site_event hpre hg hat hi hc hf) hk
    rw [hb] at hm'
    exact absurd (FBar.loc_inj hm').1 (by simp)
  | corr d =>
    exfalso
    obtain ⟨hw8, hw12⟩ := hw
    obtain ⟨-, -, d', -, -, -, -, h⟩ := corr_arrive hpre hX ht hw8 hw12 he
    rcases h with ⟨a, -, hm⟩ | ⟨st', -, hm⟩ | ⟨st', -, hm⟩ <;>
      simp only [pReady2Bar, Correction.ownLoc, Correction.leadLoc, Correction.sb,
        Loc.mk.injEq] at hm <;> omega
  | idle s =>
    exfalso
    obtain ⟨b, off, tx', c', cl, sc0, st', hop, -⟩ := fires_arrive_flags hf hk
    exact (Idle.site_not_poll s.site).2 (OpPcsFast.mem kernel_arrive_pcs hc (by rw [hop]; rfl))

/-- **`P2Facts.p2_arrive`**: an arrival on a second P-ready object is the elected softmax lane's
of the stage, of the pair led by the object's CTA, one release unit at cluster scope, after one
arrival per earlier tile, the tile's warp barrier and an election that returned its lane. -/
theorem P2Facts_p2_arrive {g k pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}
    (hg : g < L.threads) (hst : st < 2)
    (he : X.get (g, k) = some ⟨pc, .arrive (pReady2Bar L c st) tx cnt rel sc⟩) :
    leadCta (ctaOf L g) = c ∧ warpOf L g < 8 ∧ warpOf L g / 4 = st ∧
      tx = 0 ∧ cnt = 1 ∧ rel = true ∧ sc = .cluster ∧
      arrivals (pReady2Bar L c st) ((X.tr g).take k) + 1 = sPolls L X g st k ∧
      warpBars X g k = sPolls L X g st k ∧
      ∃ e pce inst, e < k ∧ X.get (g, e) = some ⟨pce, .elect fullMask inst (laneOf L g)⟩ := by
  have hw := soft_p2_only hpre hX ht hg hst he
  obtain ⟨d, -, hc, hi, hpc, htx, hcnt, h⟩ := soft_arrive hpre hX ht hw he
  have hat := Static.arrive_attr hX he
  have hso : Softmax.stOf L g = warpOf L g / 4 := rfl
  rcases h with ⟨lp, -, hm⟩ | ⟨lp, hs, hm⟩
  · simp only [pReady2Bar, Softmax.leadLoc, Softmax.sb, Loc.mk.injEq] at hm
    omega
  have hm' := hm
  simp only [pReady2Bar, Softmax.leadLoc, Softmax.sb, Loc.mk.injEq] at hm'
  obtain ⟨-, hcc, hoff⟩ := hm'
  have hst' : warpOf L g / 4 = st := by omega
  subst hst'
  have hcl : leadCta (ctaOf L g) = c := by simp only [leadCta]; omega
  subst hcl
  have hlead := hc.lead lp hs
  have hL : ElectLead L g ((X.tr g).take k) :=
    (Static.elect_dichotomy_take hX g k).resolve_right hlead
  have ht0 := hi.tile0
  have htr := hi.trip
  refine ⟨rfl, hw, rfl, htx, hcnt, hat.1, hat.2 (by rw [← hpc, hs]; exact (soft_arr_cluster lp).2),
    ?_, ?_, ?_⟩
  · unfold sPolls
    rw [soft_pReady2Bar, hc.pReady2 hL, soft_sFullBar, hc.score]
    obtain ⟨site, ii, tt, w, mm, l⟩ := d
    simp only at hs ht0 htr ⊢
    subst hs
    cases lp <;> simp [Softmax.p2Pos, Softmax.sPos, Softmax.tileNo, Softmax.Site.tile0,
      Softmax.Site.inTrip, Softmax.Site.tile0Ld, Softmax.Site.afterP2] at ht0 htr ⊢
    omega
  · unfold sPolls warpBars
    rw [hc.warpBar, soft_sFullBar, hc.score]
    obtain ⟨site, ii, tt, w, mm, l⟩ := d
    simp only at hs ht0 htr ⊢
    subst hs
    cases lp <;> simp [Softmax.wbPos, Softmax.sPos, Softmax.tileNo, Softmax.Site.tile0,
      Softmax.Site.inTrip, Softmax.Site.tile0Ld, Softmax.Site.afterWB] at ht0 htr ⊢
    omega
  · simp only [ElectNonLead, not_forall, Classical.not_not] at hlead
    obtain ⟨x, hx, mask, inst, ld, hk, hld⟩ := hlead
    obtain ⟨j, hj, hxj⟩ := get_of_mem_take hx
    have hmask := Static.elect_mask hX g x (List.mem_of_mem_take hx) mask inst ld hk
    subst hld hmask
    refine ⟨j, x.pc, inst, hj, ?_⟩
    rw [hxj]
    obtain ⟨xp, xk⟩ := x
    simp only at hk ⊢
    rw [hk]
    rfl

/-- **`P2Facts.soft_warpBar`**: a softmax thread's warp barriers name every lane. -/
theorem P2Facts_soft_warpBar {h j m inst : Nat} (_hh : h < L.threads) (hw : warpOf L h < 8)
    (he : X.WarpBar (h, j) m inst) : m = fullMask := by
  obtain ⟨pc, he⟩ := he
  obtain ⟨d, t, ins, o, -, -, -, -, hcode, hf, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  cases hsd : d.site with
  | warpBar lp =>
    rw [hsd] at hcode hf
    have hop : ins.op = .warp ⟨.barWarp, none, [], [], some (.imm (-1))⟩ := by
      cases lp
      · exact congrArg Instr.op (Option.some.inj (hcode.symm.trans Cert.Shard5.code_bar_6))
      · exact congrArg Instr.op (Option.some.inj (hcode.symm.trans Cert.Shard6.code_bar_8))
    rw [hop] at hf
    simp only [eventTmpl, warpTmpl_barWarp, warpBarTmpl, readBits, pure, Except.pure] at hf
    split_ifs at hf
    · obtain ⟨inst', hk, -⟩ := hf
      injection hk with h1 h2
      injection h2 with h3 h4
    · simp [Fires] at hf
  | _ => all_goals exfalso; simp [Softmax.Ev, hsd] at hev

/-- **`ScoreFacts.tc_role`**: Tensor Memory loads and stores are made by softmax and correction
threads. -/
theorem ScoreFacts_tc_role {g i a : Nat} {vals : List Value} {sh : TcShape}
    (htc : X.TLd (g, i) a vals sh ∨ X.TSt (g, i) a vals sh) : g < L.threads ∧ warpOf L g < 12 := by
  obtain ⟨pc, tk, he, htk⟩ : ∃ pc tk, X.get (g, i) = some ⟨pc, .tc tk⟩ ∧
      (tk = .ld a vals sh ∨ tk = .st a vals sh) := by
    rcases htc with ⟨pc, he⟩ | ⟨pc, he⟩
    · exact ⟨pc, _, he, .inl rfl⟩
    · exact ⟨pc, _, he, .inr rfl⟩
  have hg := V5.Frame.lt_of_get hX he
  refine ⟨hg, ?_⟩
  obtain ⟨r, t, ins, u, hσ, -, -, hi, hc, hf⟩ :=
    role_event hpre hX ht he (fun h => by rcases h with ⟨f, h⟩ | h <;> cases h)
      (by simp [Prologue.ProKind])
  have hw := Cross.role_of_state hpre hX hg hσ
  have hd : tcDataOp ins.op = true :=
    fires_tcData_op hf (by rcases htk with rfl | rfl <;> rfl)
  have hany : tcAnyOp ins.op = true := by
    revert hd; cases ins.op <;> simp [tcDataOp, tcAnyOp]
  cases r with
  | softmax d => exact Nat.lt_trans hi.warp (by decide)
  | corr d => exact hw.2
  | loader d =>
    exact absurd (OpPcsFast.mem Loader.kernel_tc_pcs hc hany) (Loader.site_not_tc d.site)
  | store d => exact absurd he (Cross.hi_no_tc hpre hX ht (.inl hw))
  | idle s => exact absurd he (Cross.hi_no_tc hpre hX ht (.inr hw))
  | mma d =>
    have := Mma.tcData_ops.op (s := d.site) rfl hc
    rw [hd] at this
    cases this

/-- **`ScoreFacts.tc_shape`**: Tensor Memory loads and stores have the shape `.32x32b`, the shape
of every `tcgen05.ld` and `tcgen05.st` of the kernel (`kernel_tc_shape`). -/
theorem ScoreFacts_tc_shape {e : EvId} {a : Nat} {vals : List Value} {sh : TcShape}
    (htc : X.TLd e a vals sh ∨ X.TSt e a vals sh) : sh = .s32x32b := by
  obtain ⟨g, i⟩ := e
  rcases htc with ⟨pc, he⟩ | ⟨pc, he⟩
  · exact tc_shape_of_get hpre hX ht he (.inl rfl)
  · exact tc_shape_of_get hpre hX ht he (.inr rfl)

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftStore =====
/-! # The softmax warps' statistics words

A softmax thread's only memory accesses are its 4-byte stores of its statistics word, at the
sites `alphaSt` (the rescale factor's register) and `lSt` (the row sum's register)
(`soft_wr`). At such a store it has one more successful credit poll than arrivals on its
statistics barrier, and its next event is the arrival (the site `gen 1` or `gen 2`): the
softmax part of `StatsFacts.stats_access`. The stores of an item are of distinct generations
of the barrier, and each store site is passed once per trip (`FloatFacts_soft_store_one`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **A softmax thread's write** is a 4-byte store of its statistics word, of the rescale
factor at `alphaSt` or of the row sum at `lSt`. -/
theorem soft_wr {g i pc : Nat} {a : Acc} {bs : List Byte} (hw : warpOf L g < 8)
    (he : X.get (g, i) = some ⟨pc, .wr a bs⟩) :
    ∃ d : Softmax.D, V5.Frame.stateAt (code L) X g i = some (some (.inr (.softmax d))) ∧
      Softmax.Counts L g d ((X.tr g).take i) ∧ Softmax.Inv L g d ∧
      a.loc = Softmax.statsWord L g ∧ a.size = 4 ∧
      ((d.site = .alphaSt ∧ bs = (Softmax.alphaV L d).toBytes) ∨
        (d.site = .lSt ∧ ∃ v, storeValue 32 d.l = .ok v ∧ bs = v.toBytes)) := by
  obtain ⟨d, t, ins, o, hσ, hc, hi, hat, hcode, hf, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  cases o with
  | none => exact absurd (fires_none_ends hf) (by simp [V5.EventEnds])
  | some u =>
  refine ⟨d, hσ, hc, hi, ?_⟩
  have h4 := hat
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have htid : Softmax.tidOf L g < 512 := by
    simp only [Softmax.tidOf, hpre.block]; exact Nat.mod_lt _ (by decide)
  have key : ∀ {r src : Nat} {ik : IType} {v : Value}, t.sub = 0 →
      kernel.code[d.site.pc]? = some ⟨none, .mem
        { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int ik 32,
          addr := ⟨.reg r 32, 332⟩, srcs := [.reg src] }⟩ →
      t.regs r = some (Prologue.sb L (4 * Softmax.tidOf L g)) → t.regs src = some v →
      a.loc = Softmax.statsWord L g ∧ a.size = 4 ∧
        ∃ v', storeValue 32 v = .ok v' ∧ bs = v'.toBytes := by
    intro r src ik v hsub hcd hr hv
    obtain rfl := Option.some.inj (hcode.symm.trans hcd)
    simp only [Prologue.sb] at hr
    obtain ⟨v', hsv, acc, hk, hl, hsz⟩ := fires_st_val (off := 332) hr (by omega) hsub hv hf
    injection hk with h1 h2
    subst h1 h2
    refine ⟨?_, hsz, v', hsv, rfl⟩
    rw [hl]
    simp only [Softmax.statsWord, Softmax.ownLoc, Softmax.sb, Loc.mk.injEq, true_and]
    constructor
    · rfl
    · omega
  cases hsd : d.site with
  | alphaSt =>
    obtain ⟨r1, r2⟩ := Softmax.regs_alphaSt hsd h4
    obtain ⟨h1, h2, v', hsv, h3⟩ := key (by rw [hat.2.1, hsd]; rfl)
      (by rw [hsd]; exact Cert.Shard5.code_store_0) r1 r2
    rw [storeValue_of_bytes (Softmax.alphaV_bytes L d)] at hsv
    obtain rfl := (Except.ok.inj hsv).symm
    exact ⟨h1, h2, .inl ⟨rfl, h3⟩⟩
  | lSt =>
    obtain ⟨r1, r2⟩ := Softmax.regs_lSt hsd h4
    obtain ⟨h1, h2, h3⟩ := key (by rw [hat.2.1, hsd]; rfl)
      (by rw [hsd]; exact Cert.Shard7.code_store_1) r1 r2
    exact ⟨h1, h2, .inr ⟨rfl, h3⟩⟩
  | _ => all_goals exfalso; simp [Softmax.Ev, hsd] at hev

/-- At a statistics store the thread has one more credit poll than arrivals on its statistics
barrier, and it is generation `(n + 1) i + t + 1` of trip `t`. -/
theorem soft_wr_counts {g i : Nat} {d : Softmax.D} (hw : warpOf L g < 8)
    (hc : Softmax.Counts L g d ((X.tr g).take i)) (hi : Softmax.Inv L g d)
    (hs : d.site = .alphaSt ∨ d.site = .lSt) :
    okPolls (statsBar L (ctaOf L g) (warpOf L g / 4)) ((X.tr g).take i) =
      barOrd X g i (warpOf L g + 3) + 1 ∧
    barOrd X g i (warpOf L g + 3) = (Softmax.trips L + 1) * d.i + d.t + 1 ∧
    writesAt (Softmax.statsWord L g) ((X.tr g).take i) = Softmax.trips L * d.i + d.t := by
  rw [soft_barOrd_gen hpre hX ht hw hc, soft_statsBar, hc.stats, hc.word]
  obtain ⟨site, ii, tt, w, mm, l⟩ := d
  simp only at hs ⊢
  rcases hs with rfl | rfl <;>
    simp [Softmax.statsPos, Softmax.genPos, Softmax.wrPos, Softmax.tileNo, Softmax.Site.inItem,
      Softmax.Site.tile0, Softmax.Site.inTrip, Softmax.Site.afterGen, Softmax.Site.afterAlpha] <;>
    omega

/-- **`StatsFacts.stats_access`, softmax part.** -/
theorem Facts.Soft.stats_access {g i : Nat} {a : Acc} {w : Bool} {l : Loc}
    (hw : warpOf L g < 8) (hacc : X.Access (g, i) a w) (_hcov : a.Covers l)
    (_hin : InStatsArea L l) :
    (warpOf L g < 8 ∧ SoftStore L X g i a w) ∨
      (8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ ∃ st < 2, CorrLoad L X g i a w st) := by
  rcases hacc with ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨old, new, pc, he⟩
  · exfalso
    obtain ⟨d, t, ins, o, -, -, -, -, -, -, hev⟩ :=
      soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
    obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
    cases site <;> simp [Softmax.Ev] at hev
  swap
  · exfalso
    obtain ⟨d, t, ins, o, -, -, -, -, -, -, hev⟩ :=
      soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
    obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
    cases site <;> simp [Softmax.Ev] at hev
  refine .inl ⟨hw, rfl, ?_, ?_, ?_, ?_⟩
  · obtain ⟨d, -, -, -, hl, -⟩ := soft_wr hpre hX ht hw he
    rw [hl]
    have hb := hpre.block
    simp only [Softmax.statsWord, Softmax.ownLoc, Softmax.sb, statsWord, rowOf, Softmax.tidOf,
      Loc.mk.injEq, true_and]
    simp only [warpOf] at hw ⊢
    omega
  · obtain ⟨d, -, -, -, -, hsz, -⟩ := soft_wr hpre hX ht hw he
    exact hsz
  · obtain ⟨d, -, hc, hi, -, -, hs⟩ := soft_wr hpre hX ht hw he
    exact (soft_wr_counts hpre hX ht hw hc hi (hs.imp (·.1) (·.1))).1
  · intro hlen
    obtain ⟨d, hσ, -, hi, -, -, hs⟩ := soft_wr hpre hX ht hw he
    obtain ⟨x, hx⟩ : ∃ x, X.get (g, i + 1) = some x := ⟨_, List.getElem?_eq_getElem hlen⟩
    have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
    have hσ' := soft_succ hσ he
    obtain ⟨j, d', hσ'', hs'⟩ : ∃ (j : Fin 3) (d' : Softmax.D),
        V5.Frame.stateAt (code L) X g (i + 1) = some (some (.inr (.softmax d'))) ∧
          d'.site = .gen j := by
      rcases hs with ⟨hs, -⟩ | ⟨hs, -⟩
      · refine ⟨1, { d with site := .gen 1 }, ?_, rfl⟩
        rw [hσ']
        simp only [Softmax.next, hs]
        rfl
      · refine ⟨2, { d with site := .gen 2 }, ?_, rfl⟩
        rw [hσ']
        simp only [Softmax.next, hs]
        rfl
    obtain ⟨t, ins, o, hat, -, hcd, hf⟩ := V5.Frame.fired_site hC hX hx hσ'' (.inl rfl)
    have hr := Softmax.regs_gen hs' hat
    rw [soft_statsId] at hr
    have hcode : ∃ al, ins.op = .barArrive (.reg 1017) (.imm 64) al := by
      change kernel.code[d'.site.pc]? = some ins at hcd
      rw [hs'] at hcd
      rcases Softmax.fin3_cases j with rfl | rfl | rfl
      · exact ⟨_, congrArg Instr.op (Option.some.inj (hcd.symm.trans Cert.Shard3.code_bar_5))⟩
      · exact ⟨_, congrArg Instr.op (Option.some.inj (hcd.symm.trans Cert.Shard5.code_bar_7))⟩
      · exact ⟨_, congrArg Instr.op (Option.some.inj (hcd.symm.trans Cert.Shard7.code_bar_9))⟩
    obtain ⟨al, hop⟩ := hcode
    rw [hop] at hf
    have := fires_barArrive_reg_any hr (by omega) (by decide) (by decide) (by decide)
      (by rw [hpre.block]; decide) hf
    exact ⟨_, by rw [hx, this]⟩

/-- **`FloatFacts.soft_store_one`**: a softmax thread stores its statistics word once per
generation of its statistics barrier. -/
theorem FloatFacts_soft_store_one {g i i' pc pc' : Nat} {a a' : Acc} {ws ws' : List Byte}
    (_hg : g < L.threads) (hw : warpOf L g < 8) (he : X.get (g, i) = some ⟨pc, .wr a ws⟩)
    (he' : X.get (g, i') = some ⟨pc', .wr a' ws'⟩) (_hs : SoftStore L X g i a true)
    (_hs' : SoftStore L X g i' a' true)
    (hb : barOrd X g i (warpOf L g + 3) = barOrd X g i' (warpOf L g + 3)) : i = i' := by
  obtain ⟨d, -, hc, hi, hl, -, hs⟩ := soft_wr hpre hX ht hw he
  obtain ⟨d', -, hc', hi', hl', -, hs'⟩ := soft_wr hpre hX ht hw he'
  have hs1 : d.site = .alphaSt ∨ d.site = .lSt := hs.imp (·.1) (·.1)
  have hs2 : d'.site = .alphaSt ∨ d'.site = .lSt := hs'.imp (·.1) (·.1)
  obtain ⟨-, hb1, hw1⟩ := soft_wr_counts hpre hX ht hw hc hi hs1
  obtain ⟨-, hb2, hw2⟩ := soft_wr_counts hpre hX ht hw hc' hi' hs2
  have htr1 : d.t + 1 < Softmax.trips L ∨ d.t + 1 = Softmax.trips L := by
    rcases hs1 with h | h
    · exact .inl (hi.trip (by rw [h]; rfl))
    · exact .inr (hi.last (.inl h))
  have htr2 : d'.t + 1 < Softmax.trips L ∨ d'.t + 1 = Softmax.trips L := by
    rcases hs2 with h | h
    · exact .inl (hi'.trip (by rw [h]; rfl))
    · exact .inr (hi'.last (.inl h))
  rw [hb1, hb2] at hb
  have hit : d.i = d'.i ∧ d.t = d'.t := by
    have := tile_inj (n := Softmax.trips L + 1) (i := d.i) (i' := d'.i) (T := d.t + 1)
      (T' := d'.t + 1) (by omega) (by omega) (by omega)
    omega
  have hP : ∀ {x y : Nat} {e : Event} {b : Acc} {v : List Byte}, X.get (g, x) = some e →
      e.kind = .wr b v → b.loc = Softmax.statsWord L g → x < y →
      writesAt (Softmax.statsWord L g) ((X.tr g).take x) + 1 ≤
        writesAt (Softmax.statsWord L g) ((X.tr g).take y) := by
    intro x y e b v hx hk hbl hxy
    refine countP_take_lt hx ?_ hxy
    obtain ⟨epc, ek⟩ := e
    simp only at hk
    subst hk
    simp [writeAt, hbl]
  rw [hit.1, hit.2] at hw1
  rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
  · have := hP he rfl hl hlt
    omega
  · exact heq
  · have := hP he' rfl hl' hgt
    omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftCross =====
/-! # The softmax parts of the cross-warp premises

A softmax thread's accesses are its statistics-word stores (`soft_wr`): 4 bytes at
`+332 + 4 tid`, above the base word and below the ring regions (`LowAccessLow`, `BaseFree`). Its
arrivals name the leader's P-ready barriers of its stage and its polls its CTA's credit and S-full
barriers of its stage (`SyncNamed`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- The footprint of a softmax thread's access: its statistics word. -/
theorem soft_access_range {g k : Nat} {a : Acc} {w : Bool} {l : Loc} (hw : warpOf L g < 8)
    (h : X.Access (g, k) a w) (hc : a.Covers l) :
    L.sharedBase + 332 ≤ l.addr ∧ l.addr < L.sharedBase + 1356 := by
  obtain ⟨-, -, h1, h2⟩ := hc
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩
  · exfalso
    obtain ⟨d, t, ins, o, -, -, -, -, -, -, hev⟩ :=
      soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
    obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
    cases site <;> simp [Softmax.Ev] at hev
  swap
  · exfalso
    obtain ⟨d, t, ins, o, -, -, -, -, -, -, hev⟩ :=
      soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
    obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
    cases site <;> simp [Softmax.Ev] at hev
  · obtain ⟨d, -, -, -, hl, hs, -⟩ := soft_wr hpre hX ht hw he
    rw [hl] at h1 h2
    rw [hs] at h2
    have hb := hpre.block
    simp only [Softmax.sb, Softmax.tidOf] at h1 h2
    simp only [warpOf] at hw
    constructor <;> omega

/-- **`LowAccessLow`, softmax part.** -/
theorem lowAccessLow_soft {g k : Nat} {a : Acc} {w : Bool} {l : Loc} (hw : warpOf L g < 8)
    (h : X.Access (g, k) a w) (hc : a.Covers l) : l.addr < L.sharedBase + 68608 := by
  have := soft_access_range hpre hX ht hw h hc
  omega

/-- **`BaseFree`, softmax part.** -/
theorem baseFree_soft {g k : Nat} {a : Acc} {w : Bool} {l : Loc} (hw : warpOf L g < 8)
    (h : X.Access (g, k) a w) (hc : a.Covers l) (_h1 : L.sharedBase + 328 ≤ l.addr)
    (h2 : l.addr < L.sharedBase + 332) : False := by
  have := soft_access_range hpre hX ht hw h hc
  omega

/-- **`SyncNamed`, softmax part.** -/
theorem syncNamed_soft {g k pc : Nat} {m : Loc} {kd : Kind} (hw : warpOf L g < 8)
    (he : X.get (g, k) = some ⟨pc, kd⟩)
    (hk : (∃ tx c rel sc, kd = .arrive m tx c rel sc) ∨ (∃ p ok acq sc, kd = .wait m p ok acq sc)) :
    ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ c / 2 = ctaOf L g / 2 ∧ ∀ i st, b ≠ .spare i st := by
  have hst : Softmax.stOf L g < 2 := by simp only [Softmax.stOf]; omega
  rcases hk with ⟨tx, c, rel, sc, rfl⟩ | ⟨p, ok, acq, sc, rfl⟩
  · obtain ⟨d, -, -, -, -, -, -, hs⟩ := soft_arrive hpre hX ht hw he
    rcases hs with ⟨lp, -, rfl⟩ | ⟨lp, -, rfl⟩
    · refine ⟨.pReady ⟨_, hst⟩, 2 * (ctaOf L g / 2), ?_, by omega, by simp⟩
      rw [← pReadyBar_eq]; rfl
    · refine ⟨.pReady2 ⟨_, hst⟩, 2 * (ctaOf L g / 2), ?_, by omega, by simp⟩
      rw [← pReady2Bar_eq]; rfl
  · obtain ⟨d, -, -, -, -, hs⟩ := soft_wait hpre hX ht hw he
    rcases hs with ⟨w, -, rfl, -⟩ | ⟨lp, -, rfl, -⟩
    · refine ⟨.stats ⟨_, hst⟩, ctaOf L g, ?_, rfl, by simp⟩
      rw [← statsBar_eq]; rfl
    · refine ⟨.sFull ⟨_, hst⟩, ctaOf L g, ?_, rfl, by simp⟩
      rw [← sFullBar_eq]; rfl

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- ===== from FactsSoftPoll =====
/-! # The softmax part of `Cross.PollAgree`

Two lanes of a softmax warp polling at one position poll the same site (`Softmax.pc_poll`):
its barrier is the warp's stage's credit or S-full barrier of its CTA. Their rounds there are
the site's round formula of their states (`Counts.rounds`), which fixes the item (and the loop
trip, by `tile_inj`); so their successful polls of the barrier, and the parities, agree. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Two lanes of a warp have one item count. -/
theorem soft_items_warp {g h : Nat} (hs : SameWarp L g h) :
    Softmax.items L g = Softmax.items L h := by
  obtain ⟨⟨-, -, hc⟩, -⟩ := hs
  simp only [Softmax.items, Work.T, Work.cid, clusterOf, ctaOf]
  rw [hc]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **The softmax part of `Cross.PollAgree`**: two lanes of a softmax warp polling at one
position in one round poll one barrier with one parity. -/
theorem Cross.PollAgree_soft {g h k k' pc p p' : Nat} {m m' : Loc} {ok ok' acq acq' : Bool}
    {sc sc' : MbarScope} (hw : warpOf L g < 8) (hs : SameWarp L g h)
    (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (he' : X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩)
    (hr : pollRound pc ((X.tr g).take k) = pollRound pc ((X.tr h).take k')) :
    m = m' ∧ p % 2 = p' % 2 := by
  have hww : warpOf L g = warpOf L h := hs.2
  have hw' : warpOf L h < 8 := by omega
  have hcta : ctaOf L g = ctaOf L h := hs.1.2.2
  have hst : Softmax.stOf L g = Softmax.stOf L h := by simp only [Softmax.stOf]; rw [hww]
  have hT := soft_trips_pos hpre
  obtain ⟨d, -, hc, hi, hpc, hsd⟩ := soft_wait hpre hX ht hw he
  obtain ⟨d', -, hc', hi', hpc', hsd'⟩ := soft_wait hpre hX ht hw' he'
  have hpoll' : d'.site.isPoll = true := by
    rcases hsd' with ⟨w, h1, -⟩ | ⟨lp, h1, -⟩ <;> rw [h1] <;> rfl
  have hsite : d.site = d'.site := Softmax.pc_poll _ _ hpoll' (hpc.trans hpc'.symm)
  have r1 := hc.rounds d'.site hpoll'
  have r2 := hc'.rounds d'.site hpoll'
  rw [← hsite, hpc] at r1
  rw [hpc'] at r2
  unfold pollRound at hr
  rw [r1, r2] at hr
  have hI := soft_items_warp hs
  have hs1 := hc.stats
  have hs2 := hc'.stats
  have hS1 := hc.score
  have hS2 := hc'.score
  have ht01 := hi.tile0
  have ht02 := hi'.tile0
  have htr1 := hi.trip
  have htr2 := hi'.trip
  have htl1 := hi.tail
  have htl2 := hi'.tail
  have hown : ∀ off, Softmax.ownLoc L g off = Softmax.ownLoc L h off := by
    intro off; simp only [Softmax.ownLoc, hcta]
  obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
  obtain ⟨site', ii', tt', ww', mm', ll'⟩ := d'
  simp only at hsite hr hs1 hs2 hS1 hS2 ht01 ht02 htr1 htr2 htl1 htl2 hsd hsd'
  subst hsite
  rcases hsd with ⟨w, hw1, rfl, hp⟩ | ⟨lp, hw1, rfl, hp⟩ <;>
    rcases hsd' with ⟨w', hw2, rfl, hp'⟩ | ⟨lp', hw2, rfl, hp'⟩ <;>
    subst hw1 <;> simp only [Softmax.Site.statsW.injEq, Softmax.Site.sW.injEq,
      reduceCtorEq] at hw2
  · subst hw2
    rw [hst, hown] at hp hs1 ⊢
    refine ⟨rfl, ?_⟩
    rw [hp, hp', hs1, hs2]
    rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl
    · simp [Softmax.roundOf, Softmax.statsPos, Softmax.Site.inItem] at hr ⊢
      rw [hr]
    · simp [Softmax.roundOf, Softmax.statsPos, Softmax.Site.inItem, Softmax.Site.tile0] at hr ⊢
      rw [hr]
    · have a1 := htr1 rfl
      have a2 := htr2 rfl
      simp [Softmax.roundOf, Softmax.statsPos, Softmax.Site.inItem, Softmax.Site.tile0,
        Softmax.Site.inTrip] at hr ⊢
      obtain ⟨e1, e2⟩ := tile_inj (n := Softmax.trips L - 1) (i := ii) (i' := ii') (T := tt)
        (T' := tt') (by omega) (by omega) hr
      rw [e1, e2]
    · obtain ⟨e1, -⟩ := htl1 (.inl rfl)
      obtain ⟨e2, -⟩ := htl2 (.inl rfl)
      simp [Softmax.tailPos, Softmax.Site.inItem]
      rw [e1, e2, hI]
  · subst hw2
    rw [hst, hown] at hp hS1 ⊢
    refine ⟨rfl, ?_⟩
    rw [hp, hp', hS1, hS2]
    cases lp
    · simp [Softmax.roundOf, Softmax.sPos, Softmax.Site.tile0Ld, Softmax.Site.inTrip] at hr ⊢
      rw [hr]
    · have a1 := htr1 rfl
      have a2 := htr2 rfl
      simp [Softmax.roundOf, Softmax.sPos, Softmax.Site.inTrip, Softmax.Site.afterS1] at hr ⊢
      obtain ⟨e1, e2⟩ := tile_inj (n := Softmax.trips L - 1) (i := ii) (i' := ii') (T := tt)
        (T' := tt') (by omega) (by omega) hr
      rw [e1, e2]

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
-- ===== from FactsSoftPollRest =====
/-! # The softmax part of `Cross.PollRest`

Two lanes `g`, `h` of a softmax warp poll one site, `g` in an earlier round than `h`. Every
tile of the softmax has one warp barrier, after its polls (`Counts.warpBar`, `Counts.rounds`):
with `W` the warp barriers before `g`'s poll, `h` has made more than `W` before its poll, so its
`W`-th warp barrier is before its poll. That barrier's partner of `g` (full masks) is `g`'s
`W`-th warp barrier (`WarpBar.ordinal_eq`), after `g`'s poll. That barrier of `g` is a witness
of the return of `h`'s, which precedes `h`'s poll in the execution-dependency order
(`WarpBar.depStep`, `WarpBar.resumes`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- A softmax thread's warp barriers name every lane. -/
theorem soft_warpBar_member {g j m inst : Nat} (hg : g < L.threads) (hw : warpOf L g < 8)
    (he : X.WarpBar (g, j) m inst) (lane : Nat) (hl : lane < 32) : electMember m lane := by
  rw [P2Facts_soft_warpBar hpre hX ht hg hw he]
  exact electMember_full hl

/-- The warp barriers before a softmax poll grow with its round at the site. -/
theorem soft_poll_wb {g h k k' pc p p' : Nat} {m m' : Loc} {ok ok' acq acq' : Bool}
    {sc sc' : MbarScope} (hw : warpOf L g < 8) (hs : SameWarp L g h)
    (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (he' : X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩)
    (hr : pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k')) :
    warpBars X g k < warpBars X h k' := by
  have hww : warpOf L g = warpOf L h := hs.2
  have hw' : warpOf L h < 8 := by omega
  have hT := soft_trips_pos hpre
  obtain ⟨d, -, hc, hi, hpc, hsd⟩ := soft_wait hpre hX ht hw he
  obtain ⟨d', -, hc', hi', hpc', hsd'⟩ := soft_wait hpre hX ht hw' he'
  have hpoll' : d'.site.isPoll = true := by
    rcases hsd' with ⟨w, h1, -⟩ | ⟨lp, h1, -⟩ <;> rw [h1] <;> rfl
  have hsite : d.site = d'.site := Softmax.pc_poll _ _ hpoll' (hpc.trans hpc'.symm)
  have r1 := hc.rounds d'.site hpoll'
  have r2 := hc'.rounds d'.site hpoll'
  rw [← hsite, hpc] at r1
  rw [hpc'] at r2
  unfold pollRound at hr
  rw [r1, r2] at hr
  unfold warpBars
  rw [hc.warpBar, hc'.warpBar]
  have ht01 := hi.tile0
  have ht02 := hi'.tile0
  have htr1 := hi.trip
  have htr2 := hi'.trip
  have htl1 := hi.tail
  obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
  obtain ⟨site', ii', tt', ww', mm', ll'⟩ := d'
  simp only at hsite hr ht01 ht02 htr1 htr2 htl1 hsd hsd'
  subst hsite
  rcases hsd with ⟨w, rfl, -⟩ | ⟨lp, rfl, -⟩
  · rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl
    · simp [Softmax.roundOf, Softmax.Site.inItem] at hr
      simp [Softmax.wbPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.afterWB]
      exact Nat.mul_lt_mul_of_pos_left hr (by omega)
    · simp [Softmax.roundOf, Softmax.Site.inItem, Softmax.Site.tile0] at hr
      simp [Softmax.wbPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.afterWB]
      exact Nat.mul_lt_mul_of_pos_left hr (by omega)
    · have a1 := htr1 rfl
      have a2 := htr2 rfl
      simp [Softmax.roundOf, Softmax.Site.inTrip] at hr
      simp [Softmax.wbPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip,
        Softmax.Site.afterWB]
      rcases Nat.lt_or_ge ii ii' with hl | hl
      · have : Softmax.trips L * ii + Softmax.trips L ≤ Softmax.trips L * ii' := by
          have := Nat.mul_le_mul_left (Softmax.trips L) (Nat.succ_le_of_lt hl)
          rw [Nat.mul_succ] at this
          exact this
        omega
      · rcases Nat.lt_or_ge ii' ii with hl' | hl'
        · have : (Softmax.trips L - 1) * ii' + (Softmax.trips L - 1) ≤
              (Softmax.trips L - 1) * ii := by
            have := Nat.mul_le_mul_left (Softmax.trips L - 1) (Nat.succ_le_of_lt hl')
            rw [Nat.mul_succ] at this
            exact this
          omega
        · have : ii = ii' := by omega
          subst this
          omega
    · simp [Softmax.roundOf, Softmax.tailPos] at hr
  · cases lp
    · simp [Softmax.roundOf, Softmax.Site.inItem] at hr
      simp [Softmax.wbPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.afterWB]
      exact Nat.mul_lt_mul_of_pos_left hr (by omega)
    · have a1 := htr1 rfl
      have a2 := htr2 rfl
      simp [Softmax.roundOf, Softmax.Site.inTrip, Softmax.Site.afterS1] at hr
      simp [Softmax.wbPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.inTrip,
        Softmax.Site.afterWB]
      rcases Nat.lt_or_ge ii ii' with hl | hl
      · have : Softmax.trips L * ii + Softmax.trips L ≤ Softmax.trips L * ii' := by
          have := Nat.mul_le_mul_left (Softmax.trips L) (Nat.succ_le_of_lt hl)
          rw [Nat.mul_succ] at this
          exact this
        omega
      · rcases Nat.lt_or_ge ii' ii with hl' | hl'
        · have : (Softmax.trips L - 1) * ii' + (Softmax.trips L - 1) ≤
              (Softmax.trips L - 1) * ii := by
            have := Nat.mul_le_mul_left (Softmax.trips L - 1) (Nat.succ_le_of_lt hl')
            rw [Nat.mul_succ] at this
            exact this
          omega
        · have : ii = ii' := by omega
          subst this
          omega

/-- **The softmax part of `Cross.PollRest`**: two distinct lanes of a softmax warp polling at
one position in different rounds are ordered through the tile's warp barrier. -/
theorem Cross.PollRest_soft {g h k k' pc p p' : Nat} {m m' : Loc} {ok ok' acq acq' : Bool}
    {sc sc' : MbarScope} (hg : g < L.threads) (hh : h < L.threads) (hw : warpOf L g < 8)
    (hs : SameWarp L g h) (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩)
    (he' : X.get (h, k') = some ⟨pc, .wait m' p' ok' acq' sc'⟩)
    (hr : pollRound pc ((X.tr g).take k) < pollRound pc ((X.tr h).take k')) :
    ∃ a, k < a ∧ DepBefore L kernel X (g, a) (h, k') := by
  have hww : warpOf L g = warpOf L h := hs.2
  have hw' : warpOf L h < 8 := by omega
  have hwb := soft_poll_wb hpre hX ht hw hs he he' hr
  -- `h`'s warp barrier of ordinal `W` before its poll
  obtain ⟨x, hxk, ev, hev, hq, hcnt⟩ := exists_nth Execution.isWarpBar (X.tr h)
    (n := warpBars X g k) (k := k') hwb
  obtain ⟨pcx, mx, ix, rfl⟩ : ∃ pc m inst, ev = ⟨pc, .warpBar m inst⟩ := by
    obtain ⟨pc0, kind⟩ := ev
    cases kind <;> simp_all [Execution.isWarpBar]
  have hxb : X.WarpBar (h, x) mx ix := ⟨pcx, hev⟩
  have hsh : SameWarp L h g := sameWarp_symm hs
  have hlg : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  have hlh : laneOf L h < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨y, hp⟩ := WarpBar.partner hX hsh hxb
    (soft_warpBar_member hpre hX ht hh hw' hxb _ hlg)
  have hord := WarpBar.ordinal_eq hX hsh
    (fun j m inst hj => soft_warpBar_member hpre hX ht hh hw' hj _ hlg)
    (fun j m inst hj => soft_warpBar_member hpre hX ht hg hw hj _ hlh) hp
  -- `g`'s partner barrier is after its poll
  obtain ⟨my, iy, hxb2, hyb⟩ := hp
  have hord' : warpBars X g y = warpBars X g k := by
    rw [← hord]; exact hcnt
  have hky : k < y := by
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
    · have h1 := WarpBar.warpBars_succ hyb
      have h2 := V5.Core.countP_take_mono Execution.isWarpBar (X.tr g) (show y + 1 ≤ k by omega)
      simp only [warpBars] at h1 h2 hord'
      omega
    · subst heq
      obtain ⟨pcy, hy⟩ := hyb
      rw [he] at hy
      cases hy
  have hk' : k' < (X.tr h).length := (List.getElem?_eq_some_iff.mp he').1
  exact ⟨y, hky, .tail (.single (.inl (WarpBar.depStep hX hs ⟨my, iy, hyb, hxb2⟩)))
    (.inl (WarpBar.resumes hxb2 hxk hk'))⟩

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof
