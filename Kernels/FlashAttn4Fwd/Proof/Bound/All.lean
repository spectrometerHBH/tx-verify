-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.Follow
public import Lemmas.V5.Kernel.Bound
public import Lemmas.Arith.RankItems

public section

/-! # Per-role decreasing rank functions for the thread step bound -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Bound
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The KV trips of an item, `⌈sk / 128⌉`, as every role's machine computes them. -/
abbrev trips (L : Launch) : Nat := (skOf L + 127) / 128

/-- The rank of one item: above the counted events of any role in an item. -/
abbrev perItem (L : Launch) : Nat := 256 * (trips L + 1)

/-- A bound on the rank of every role's first state. -/
@[expose] def cap (L : Launch) : Nat := perItem L * (totOf L + 1) + 64

/-- The uniform bound on the threads' initial ranks. -/
@[expose] def N (P : Params) : Nat := 256 + 256 * (P.sk / 128 + 1) * (P.items + 1) + 64

theorem perItem_ge (L : Launch) : 256 ≤ perItem L := by
  unfold perItem
  omega

/-- An event counts at most once. -/
theorem counts_le (e : Event) : (if e.counts then 1 else 0) ≤ 1 := by
  split <;> omega

/-- A poll counts exactly when it succeeds. -/
theorem counts_wait {e : Event} {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait m p ok acq sc) : e.counts = ok := by
  obtain ⟨pc, kind⟩ := e
  simp only at hk
  subst hk
  cases ok <;> rfl

/-- A role's item rank is at most `cap` once its items are at most the item count. -/
theorem entry_le {L : Launch} {B x : Nat} (hB : B ≤ totOf L) (hx : x ≤ perItem L + 64) :
    perItem L * B + x ≤ cap L := by
  unfold cap
  have := Nat.mul_le_mul_left (perItem L) hB
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Under the precondition `cap` is the uniform bound less the prologue's `256`. -/
theorem cap_eq {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    cap L + 256 = N P := by
  have hs := skOf_eq hpre
  have ht := totOf_eq hpre
  have hk := hpre.skDiv128
  have hr := hpre.scheduleRange
  have htr : trips L = P.sk / 128 := by unfold trips; omega
  have hto : totOf L = P.items := by omega
  unfold cap N perItem
  rw [htr, hto]
  omega

/-- Closes a rank step: rewrites a poll's count by its success, splits the conditions of the
successor and compares the ranks (unfolded by the given lemmas), with one block of the role's
item count `B` freed when the step moves to the next item. -/
syntax "rk_close" "[" Lean.Parser.Tactic.simpLemma,* "]" term:max : tactic
macro_rules
  | `(tactic| rk_close [$l,*] $B) => `(tactic| (
      (try rw [counts_wait (by assumption)])
      (try split_ifs) <;>
        simp only [$l,*, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, Fin.reduceFinMk,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, Nat.reduceAdd, Nat.reduceLT] <;>
        (try have := RankItems.mul_sub_succ (perItem ‹Launch›) (B := $B) (by assumption)) <;>
        (have _hQ := perItem_ge ‹Launch›) <;>
        first | omega | exact absurd trivial ‹¬True›))

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Bound

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Prologue
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The position of a prologue site along every run. -/
@[expose] def ord : Site → Nat
  | .shfl0 => 0 | .shfl1 => 1 | .shfl2 => 2 | .elect12 => 3 | .init320 => 4 | .fence0 => 5
  | .elect e => 6 + e.val + (groupStart e).val + (if 2 ≤ e.val then 1 else 0)
  | .init j => 7 + (groupOf j).val + j.val + (if 2 ≤ (groupOf j).val then 1 else 0)
  | .shfl3 => 12 | .fence1 => 57 | .clArrive => 58 | .clWait => 59

theorem ord_lt (s : Site) : ord s < 60 := by
  cases s with
  | elect e => revert e; decide
  | init j => revert j; decide
  | _ => decide

theorem ord_groupStart : ∀ e : Fin 14, ord (.elect e) < ord (.init (groupStart e)) := by
  decide

theorem ord_afterGroup : ∀ e : Fin 14, ord (.elect e) < ord (afterGroup e) := by
  decide

theorem ord_initNext : ∀ j : Fin 36, ord (.init j) < ord (initNext j) := by
  decide

/-- **Every prologue step moves to a later site.** -/
theorem next_ord {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (h : next L g d e = some (some (.inl d'))) : ord d.site < ord d'.site := by
  obtain ⟨s⟩ := d
  cases s <;> simp only [next] at h
  all_goals (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq,
    Sum.inl.injEq] at h <;> subst h
  all_goals first
    | (simp only [ord]; omega)
    | decide
    | exact ord_groupStart _
    | exact ord_afterGroup _
    | exact ord_initNext _

/-- The prologue leaves to a role only at the cluster wait. -/
theorem next_role {L : Launch} {g : Nat} {d : D} {e : Event} {k : RoleKind}
    (h : next L g d e = some (some (.inr k))) : d.site = .clWait := by
  obtain ⟨s⟩ := d
  cases s <;> simp only [next] at h
  all_goals (repeat' split at h) <;> simp_all

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Prologue

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Bound
open PTX PTX.Proof Loader PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The events of the uses of an item after use `u`, within its part (before the trip loop, or
within a trip). -/
@[expose] def useOff : UseK → Nat
  | .k0 => 21 | .q0 => 14 | .q1 => 7 | .v0 => 0 | .k => 7 | .v => 0

/-- The uses of a trip. -/
@[expose] def useInTrip : UseK → Bool
  | .k | .v => true
  | _ => false

/-- The counted events left in its use from a loader site. -/
@[expose] def usePos : Loader.Site → Nat
  | .wait _ => 7 | .elA _ => 6 | .arrive _ => 5
  | .elC _ 0 => 4 | .copy _ 0 => 3 | .elC _ 1 => 2 | .copy _ 1 => 1
  | _ => 0

/-- The rank of a site of a use in item `i`, trip `t`. -/
@[expose] def useRank (L : Launch) (g : Nat) (d : Loader.D) (u : UseK) : Nat :=
  perItem L * (Work.T L g - d.i) + 64 + 3 + useOff u + usePos d.site +
    (if useInTrip u then 14 * (Work.n L - d.t) else 14 * (Work.n L + 1))

/-- The loader's rank: the entry, the item's broadcast, its uses, and the drain. -/
@[expose] def loaderRank (L : Launch) (g : Nat) (d : Loader.D) : Nat :=
  match d.site with
  | .setMaxReg => perItem L * Work.T L g + perItem L + 63
  | .head => perItem L * (Work.T L g - d.i) + 64 + 14 * (Work.n L + 1) + 32
  | .wait u | .elA u | .arrive u | .elC u _ | .copy u _ => useRank L g d u
  | .drain k => 9 - k.val
  | .drainQ => 3 | .elTail => 2 | .arriveTail => 1 | .exit => 0

theorem loaderRank_entry (L : Launch) (g : Nat) {d : Loader.D} (h : d.site = .setMaxReg) :
    loaderRank L g d ≤ cap L := by
  simp only [loaderRank, h]
  exact (Nat.add_assoc _ _ _).le.trans (entry_le (StaticSchedule.count_le _ _ _) (by omega))

/-- **Every loader step lowers the rank by its count.** -/
theorem loaderRank_step {L : Launch} {g : Nat} {d d' : Loader.D} {e : Event}
    (h : Loader.next L g d e = some (some d')) :
    loaderRank L g d' + (if e.counts then 1 else 0) ≤ loaderRank L g d := by
  have hc := counts_le e
  have hQ : perItem L = 256 * (Work.n L + 1) := rfl
  obtain ⟨s, i, t, sl, ph, qp⟩ := d
  rcases s with _ | _ | u | u | u | ⟨u, j⟩ | ⟨u, j⟩ | k | _ | _ | _ | _
  all_goals (try cases u) <;> (try fin_cases j)
  all_goals simp only [Loader.next] at h
  all_goals (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals (try simp only [Loader.afterCopy, Loader.afterUse, Loader.afterUse.itemEndOf,
    UseK.copies])
  all_goals rk_close [loaderRank, useRank, useOff, usePos, useInTrip] (Work.T L g)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Bound

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Bound
open PTX PTX.Proof Mma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The band before the loop: above every trip. -/
abbrev mmaPre (L : Launch) : Nat := 96 * (Mma.trips L + 1) + 55

/-- The band of loop trip `t`. -/
abbrev mmaLoop (L : Launch) (t : Nat) : Nat := 96 * (Mma.trips L - t) + 55

/-- The position of a poll in the item, with its band. -/
@[expose] def qWaitPos (L : Launch) : Fin 2 → Nat
  | 0 => mmaPre L + 48 | 1 => mmaPre L + 24

@[expose] def kvWaitPos (L : Launch) (t : Nat) : Fin 4 → Nat
  | 0 => mmaPre L + 47 | 1 => mmaLoop L t + 90 | 2 => mmaLoop L t + 67 | 3 => 50

@[expose] def pWaitPos (L : Launch) (t : Nat) : Fin 4 → Nat
  | 0 => mmaLoop L t + 89 | 1 => mmaLoop L t + 45 | 2 => 49 | 3 => 25

@[expose] def p2WaitPos (L : Launch) (t : Nat) : Fin 4 → Nat
  | 0 => mmaLoop L t + 73 | 1 => mmaLoop L t + 30 | 2 => 33 | 3 => 10

/-- The position of a broadcast in the item, with its band. -/
@[expose] def shflPos (L : Launch) (t : Nat) : Fin 14 → Nat
  | 0 => mmaPre L + 46 | 1 => mmaPre L + 45 | 2 => mmaPre L + 23
  | 3 => mmaLoop L t + 88 | 4 => mmaLoop L t + 87 | 5 => mmaLoop L t + 86
  | 6 => mmaLoop L t + 66 | 7 => mmaLoop L t + 44 | 8 => mmaLoop L t + 43
  | 9 => 48 | 10 => 47 | 11 => 46 | 12 => 24 | 13 => 23

/-- The position of asm block `b`'s election, with its band; its MMA `j` is `2 j + 1`
below it (so the second P-ready poll fits between MMAs `5` and `6`). -/
@[expose] def elMPos (L : Launch) (t : Nat) : Fin 8 → Nat
  | 0 => mmaPre L + 44 | 1 => mmaPre L + 22 | 2 => mmaLoop L t + 85 | 3 => mmaLoop L t + 65
  | 4 => mmaLoop L t + 42 | 5 => mmaLoop L t + 22 | 6 => 45 | 7 => 22

/-- The position of commit election `c`, with its band; its commit is one below. -/
@[expose] def elCPos (L : Launch) (t : Nat) : Fin 12 → Nat
  | 0 => mmaPre L + 26 | 1 => mmaPre L + 4 | 2 => mmaPre L + 2
  | 3 => mmaLoop L t + 47 | 4 => mmaLoop L t + 24 | 5 => mmaLoop L t + 4
  | 6 => mmaLoop L t + 2 | 7 => 54 | 8 => 52 | 9 => 27 | 10 => 4 | 11 => 2

/-- The MMA warp's rank: the entry, the item (below `55` after the loop, a trip of `96` in
the loop, above every trip before it) and the tail. -/
@[expose] def mmaRank (L : Launch) (_g : Nat) (d : Mma.D) : Nat :=
  let Q := perItem L
  let T := totOf L
  let item := Q * (T - d.i) + 64
  match d.site with
  | .setMaxReg => Q * T + Q + 63
  | .alloc => Q * T + Q + 62
  | .allocWrite => Q * T + Q + 61
  | .bar0 => Q * T + Q + 60
  | .ldBase => Q * T + Q + 59
  | .shflQ => Q * T + Q + 58
  | .qWait k => item + qWaitPos L k
  | .kvWait k => item + kvWaitPos L d.t k
  | .pWait k => item + pWaitPos L d.t k
  | .p2Wait k _ => item + p2WaitPos L d.t k
  | .shfl k => item + shflPos L d.t k
  | .elM b => item + elMPos L d.t b
  | .mma b j => item + elMPos L d.t b - 1 - 2 * j.val
  | .elC c => item + elCPos L d.t c
  | .commit c => item + elCPos L d.t c - 1
  | .relinquish => 5
  | .bar1 => 4
  | .arrivePeer => 3
  | .waitDealloc => 2
  | .dealloc => 1
  | .exit => 0

theorem mmaRank_entry (L : Launch) (g : Nat) {d : Mma.D} (h : d.site = .setMaxReg) :
    mmaRank L g d ≤ cap L := by
  simp only [mmaRank, h]
  exact (Nat.add_assoc _ _ _).le.trans (entry_le (le_refl _) (by omega))

/-- The `k`-th work item is at least `k`. -/
theorem le_work {L : Launch} (g : Nat) {k : Nat} (hG : 0 < Mma.clusters L) :
    k ≤ Mma.work L g k := by
  have : k ≤ k * Mma.clusters L := Nat.le_mul_of_pos_right k hG
  unfold Mma.work
  omega

/-- **Every MMA step lowers the rank by its count.** -/
theorem mmaRank_step {L : Launch} {g : Nat} {d d' : Mma.D} {e : Event}
    (hG : 0 < Mma.clusters L) (h : Mma.next L g d e = some (some d')) :
    mmaRank L g d' + (if e.counts then 1 else 0) ≤ mmaRank L g d := by
  have hc := counts_le e
  have hQ : perItem L = 256 * (Mma.trips L + 1) := rfl
  obtain ⟨s, i, t, base⟩ := d
  have hw := le_work g (k := i + 1) hG
  rcases s with _ | _ | _ | _ | _ | _ | k | k | k | ⟨k, lead⟩ | k | k | ⟨k, j⟩ | k | k
    | _ | _ | _ | _ | _ | _
  all_goals (try fin_cases k) <;> (try cases lead)
  all_goals simp only [Mma.next, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    reduceCtorEq] at h
  all_goals (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals (try simp only [Mma.mmaNext, Mma.isPv, Mma.pvIdx, Mma.skipGrp, Mma.afterGrp,
    Mma.pvGrp, Mma.p2Next, Mma.kvNext, Mma.pNext, Mma.shflNext, Mma.afterCommit, Mma.firstItem,
    Fin.reduceEq, Fin.isValue, decide_false, decide_true, Bool.or_false,
    Bool.or_true, Bool.false_eq_true, false_and, true_and, ↓reduceIte])
  all_goals (try generalize Mma.work L g (i + 1) = w at *)
  all_goals (try generalize Mma.work L g 0 = w at *)
  all_goals (try rw [counts_wait (by assumption)])
  all_goals (try generalize (if e.counts = true then 1 else 0) = cnt at *)
  all_goals ((try split_ifs) <;>
    simp only [mmaRank, qWaitPos, kvWaitPos, pWaitPos, p2WaitPos, shflPos, elMPos, elCPos,
      mmaPre, mmaLoop, Nat.sub_zero, Fin.isValue] <;>
    (try have := RankItems.mul_sub_succ (perItem L) (show i + 1 < totOf L by omega)) <;>
    omega)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Bound

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Bound
open PTX PTX.Proof Store PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The counted events left in the item from a store site. -/
@[expose] def storePos : Store.Site → Nat
  | .wait st => 12 - 4 * st.val
  | .tma st h => 11 - 4 * st.val - h.val
  | .commit st => 9 - 4 * st.val
  | .drain r => 4 - 2 * r.val
  | .free st => 3 - 2 * st.val
  | .setMaxReg | .exit => 0

/-- The store warp's rank. -/
@[expose] def storeRank (L : Launch) (g : Nat) (d : Store.D) : Nat :=
  match d.site with
  | .setMaxReg => perItem L * Work.T L g + perItem L + 63
  | .exit => 0
  | s => perItem L * (Work.T L g - d.i) + 64 + storePos s

theorem storeRank_entry (L : Launch) (g : Nat) {d : Store.D} (h : d.site = .setMaxReg) :
    storeRank L g d ≤ cap L := by
  simp only [storeRank, h]
  exact (Nat.add_assoc _ _ _).le.trans (entry_le (StaticSchedule.count_le _ _ _) (by omega))

/-- **Every store step lowers the rank by its count.** -/
theorem storeRank_step {L : Launch} {g : Nat} {d d' : Store.D} {e : Event}
    (h : Store.next L g d e = some (some d')) :
    storeRank L g d' + (if e.counts then 1 else 0) ≤ storeRank L g d := by
  have hc := counts_le e
  obtain ⟨s, i⟩ := d
  cases s <;> simp only [Store.next] at h
  case exit => cases h
  case setMaxReg =>
    simp only [Option.some.injEq] at h
    subst h
    rk_close [storeRank, storePos] (Work.T L g)
  all_goals (split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals subst h
  all_goals (try simp only [itemEnd])
  all_goals rk_close [storeRank, storePos] (Work.T L g)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Bound

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Bound
open PTX PTX.Proof Softmax PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The counted events left in a tile from a softmax site. -/
@[expose] def tilePos : Softmax.Site → Nat
  | .statsW 0 => 24 | .statsW _ => 2
  | .sW _ => 23
  | .ld _ 0 => 22 | .ldW _ 0 => 21 | .ld _ 1 => 20 | .ldW _ 1 => 19
  | .ld _ 2 => 18 | .ldW _ 2 => 17 | .ld _ 3 => 16 | .ldW _ 3 => 15
  | .alphaSt => 14 | .gen _ => 13
  | .pst _ 0 => 12 | .pst _ 1 => 11 | .pst _ 2 => 10 | .pwait _ 0 => 9 | .pArr _ => 8
  | .pst _ 3 => 7 | .pwait _ 1 => 6
  | .warpBar _ => 5 | .el _ => 4 | .p2Arr _ => 3
  | .setMaxReg | .bar0 | .lSt | .barEnd | .exit => 0

/-- The softmax warps' rank: the entry, the first tile, a loop trip, the end of an item and the
tail. -/
@[expose] def softmaxRank (L : Launch) (g : Nat) (d : Softmax.D) : Nat :=
  let Q := perItem L
  let B := Softmax.items L g
  let n := Softmax.trips L
  match d.site with
  | .setMaxReg => Q * B + Q + 63
  | .bar0 => Q * B + Q + 62
  | .statsW 3 => 2
  | .barEnd => 1
  | .exit => 0
  | .lSt => Q * (B - d.i) + 64 + 2
  | .gen 2 => Q * (B - d.i) + 64 + 1
  | s => Q * (B - d.i) + 64 + 3 + tilePos s +
      (if s.inTrip then 32 * (n - d.t) else 32 * (n + 1))

theorem softmaxRank_entry (L : Launch) (g : Nat) {d : Softmax.D} (h : d.site = .setMaxReg) :
    softmaxRank L g d ≤ cap L := by
  simp only [softmaxRank, h]
  exact (Nat.add_assoc _ _ _).le.trans (entry_le (StaticSchedule.count_le _ _ _) (by omega))

set_option maxRecDepth 100000 in
/-- **Every softmax step lowers the rank by its count.** -/
theorem softmaxRank_step {L : Launch} {g : Nat} {d d' : Softmax.D} {e : Event}
    (h : Softmax.next L g d e = some (some d')) :
    softmaxRank L g d' + (if e.counts then 1 else 0) ≤ softmaxRank L g d := by
  have hc := counts_le e
  have hQ : perItem L = 256 * (Softmax.trips L + 1) := rfl
  obtain ⟨s, i, t, sc, m, l⟩ := d
  rcases s with _ | _ | w | lp | ⟨lp, c⟩ | ⟨lp, c⟩ | _ | j | ⟨lp, c⟩ | ⟨lp, k⟩ | lp | lp | lp | lp
    | _ | _ | _
  all_goals (try fin_cases w) <;> (try fin_cases c) <;> (try fin_cases j) <;>
    (try fin_cases k) <;> (try cases lp)
  all_goals simp only [Softmax.next] at h
  all_goals (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals (try simp only [Softmax.nextItem, Softmax.afterStats, Softmax.afterLoad])
  all_goals rk_close [softmaxRank, tilePos, Site.inTrip] (Softmax.items L g)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Bound

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Bound
open PTX PTX.Proof Correction PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The counted events left in the item from a correction site in trip `t` of `n`. -/
@[expose] def corrPos (n t : Nat) : Correction.Site → Nat
  | .sync st .first => 64 * (n + 1) + 181 - 2 * st.val
  | .credit a =>
    if a.val = 0 then 64 * (n + 1) + 180
    else if a.val < 3 then 64 * (n - t) + 178 + 31 * (2 - a.val) + 2
    else if a.val = 3 then 177
    else 88 * (5 - a.val) + 86
  | .sync st .loop => 64 * (n - t) + 178 + 31 * (1 - st.val) + 31
  | .ldA st => 64 * (n - t) + 178 + 31 * (1 - st.val) + 30
  | .vote st => 64 * (n - t) + 178 + 31 * (1 - st.val) + 29
  | .rld st j => 64 * (n - t) + 178 + 31 * (1 - st.val) + 28 - 3 * j.val
  | .rldW st j => 64 * (n - t) + 178 + 31 * (1 - st.val) + 27 - 3 * j.val
  | .rst st j => 64 * (n - t) + 178 + 31 * (1 - st.val) + 26 - 3 * j.val
  | .rwait st => 64 * (n - t) + 178 + 31 * (1 - st.val) + 4
  | .oFree st false => 64 * (n - t) + 178 + 31 * (1 - st.val) + 3
  | .sync st .last => 88 * (1 - st.val) + 88
  | .ldL st => 88 * (1 - st.val) + 87
  | .oWait st => 88 * (1 - st.val) + 85
  | .fWait st => 88 * (1 - st.val) + 84
  | .fld st j => 88 * (1 - st.val) + 83 - 10 * j.val
  | .fldW st j => 88 * (1 - st.val) + 82 - 10 * j.val
  | .fst st j h el => 88 * (1 - st.val) + 81 - 10 * j.val - 4 * h.val - el.val
  | .fence st => 88 * (1 - st.val) + 3
  | .oFree st true => 88 * (1 - st.val) + 2
  | .staged st => 88 * (1 - st.val) + 1
  | .setMaxReg | .bar0 | .free _ | .tailWait | .barEnd | .exit => 0

/-- The correction warps' rank: the entry, the item's events and the tail. -/
@[expose] def corrRank (L : Launch) (g : Nat) (d : Correction.D) : Nat :=
  let Q := perItem L
  let B := Correction.items L g
  match d.site with
  | .setMaxReg => Q * B + Q + 63
  | .bar0 => Q * B + Q + 62
  | .free st => Q * B + Q + 61 - st.val
  | .tailWait => 2
  | .barEnd => 1
  | .exit => 0
  | s => Q * (B - d.i) + 64 + corrPos (Correction.trips L) d.t s

theorem corrRank_entry (L : Launch) (g : Nat) {d : Correction.D} (h : d.site = .setMaxReg) :
    corrRank L g d ≤ cap L := by
  simp only [corrRank, h]
  exact (Nat.add_assoc _ _ _).le.trans (entry_le (StaticSchedule.count_le _ _ _) (by omega))

/-- One block freed by the next item. -/
theorem corr_item {L : Launch} {g i : Nat} (h : i + 1 < Correction.items L g) :
    perItem L * (Correction.items L g - i) =
      perItem L * (Correction.items L g - (i + 1)) + perItem L :=
  RankItems.mul_sub_succ _ h

/-- Closes a correction step (as `rk_close`, with the values of `Fin` literals). -/
macro "corr_close" : tactic => `(tactic| (
  (try rw [counts_wait (by assumption)])
  (try split_ifs) <;>
    simp only [corrRank, corrPos, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, Fin.val_mk,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    (try split_ifs) <;>
    (try have := corr_item (by assumption)) <;>
    (have _hQ := perItem_ge ‹Launch›) <;>
    first | omega | exact absurd trivial ‹¬True› | exact ‹False›.elim))

set_option maxRecDepth 100000 in
/-- **Every correction step lowers the rank by its count.** -/
theorem corrRank_step {L : Launch} {g : Nat} {d d' : Correction.D} {e : Event}
    (h : Correction.next L g d e = some (some d')) :
    corrRank L g d' + (if e.counts then 1 else 0) ≤ corrRank L g d := by
  have hc := counts_le e
  have hQ : perItem L = 256 * (Correction.trips L + 1) := rfl
  obtain ⟨s, i, t, aw, a, o⟩ := d
  rcases s with _ | _ | st | ⟨st, gn⟩ | c | s1 | s1 | ⟨s1, j⟩ | ⟨s1, j⟩ | ⟨s1, j⟩ | s1
    | ⟨st, fn⟩ | s1 | s1 | s1 | ⟨s1, j⟩ | ⟨s1, j⟩ | ⟨s1, j, hh, el⟩ | s1 | st | _ | _ | _
  all_goals (try fin_cases st) <;> (try fin_cases c) <;> (try cases gn) <;> (try cases fn)
  all_goals try have := s1.isLt
  all_goals try have := j.isLt
  all_goals try have := hh.isLt
  all_goals try have := el.isLt
  all_goals simp only [Correction.next] at h
  all_goals (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals (try simp only [Correction.nextItem, Correction.afterTrip])
  all_goals corr_close

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Bound

/-! # The rank of a thread's machine

The rank of a thread's state (`rank`): along the prologue `cap L + 256` minus the prologue's
position, then its role's rank (`Bound/{Loader,Mma,Store,Softmax,Correction}.lean`), at most
`cap L` at the role's first state (`roleRank_start`). Every step of the machine lowers the rank by
its count (`rank_step`; the MMA warp's rank needs at least one cluster), and the initial rank is
the uniform bound `N P` (`rank_init`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Bound
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The idle warp's rank: its register reduction, then nothing. -/
@[expose] def idleRank (s : Idle.D) : Nat :=
  match s.site with
  | .setMaxReg => 1
  | .exit => 0

/-- The rank of a role's state. -/
@[expose] def roleRank (L : Launch) (g : Nat) : Role → Nat
  | .idle s => idleRank s
  | .loader d => loaderRank L g d
  | .mma d => mmaRank L g d
  | .store d => storeRank L g d
  | .softmax d => softmaxRank L g d
  | .corr d => corrRank L g d

/-- The rank of a thread's state. -/
@[expose] def rank (L : Launch) (g : Nat) : ThreadD → Nat
  | .inl p => cap L + 256 - Prologue.ord p.site
  | .inr r => roleRank L g r

theorem idleRank_step {s s' : Idle.D} {e : Event} (h : Idle.next s e = some (some s')) :
    idleRank s' + (if e.counts then 1 else 0) ≤ idleRank s := by
  have hc := counts_le e
  obtain ⟨site⟩ := s
  cases site <;> simp only [Idle.next, Option.some.injEq, reduceCtorEq] at h
  subst h
  simp only [idleRank]
  omega

/-- A role's first state has rank at most `cap L`. -/
theorem roleRank_start {L : Launch} {g : Nat} {k : RoleKind} {r : Role}
    (h : Role.start L g k = some r) : roleRank L g r ≤ cap L := by
  cases k <;> simp only [Role.start, Option.some.injEq] at h <;> subst h
  case idle =>
    simp only [roleRank, idleRank, Idle.start]
    unfold cap
    omega
  case loader =>
    simp only [roleRank]
    exact loaderRank_entry L g rfl
  case mma =>
    simp only [roleRank]
    exact mmaRank_entry L g rfl
  case store =>
    simp only [roleRank]
    exact storeRank_entry L g rfl
  case softmax =>
    simp only [roleRank]
    exact softmaxRank_entry L g rfl
  case corr =>
    simp only [roleRank]
    exact corrRank_entry L g rfl

/-- A role step of the machine: the role's own step, mapped into the thread's states. -/
theorem role_map {α : Type} {f : α → Role} {o : Option (Option α)} {r' : Role}
    (h : o.map (Option.map (Sum.inr ∘ f)) = some (some (Sum.inr r' : ThreadD))) :
    ∃ a, o = some (some a) ∧ f a = r' := by
  rcases o with _ | _ | a
  · cases h
  · cases h
  · simp only [Option.map_some, Function.comp_apply, Option.some.injEq, Sum.inr.injEq] at h
    exact ⟨a, rfl, h⟩

/-- A composed role's step lowers its rank by its count. -/
theorem roleRank_step {L : Launch} {g : Nat} {r r' : Role} {e : Event}
    (hG : 0 < Mma.clusters L) (h : (code L g).next (.inr r) e = some (some (.inr r'))) :
    roleRank L g r' + (if e.counts then 1 else 0) ≤ roleRank L g r := by
  cases r with
  | idle s =>
    obtain ⟨_, hn, rfl⟩ := role_map h
    exact idleRank_step hn
  | loader d =>
    obtain ⟨_, hn, rfl⟩ := role_map h
    exact loaderRank_step hn
  | mma d =>
    obtain ⟨_, hn, rfl⟩ := role_map h
    exact mmaRank_step hG hn
  | store d =>
    obtain ⟨_, hn, rfl⟩ := role_map h
    exact storeRank_step hn
  | softmax d =>
    obtain ⟨_, hn, rfl⟩ := role_map h
    exact softmaxRank_step hn
  | corr d =>
    obtain ⟨_, hn, rfl⟩ := role_map h
    exact corrRank_step hn

/-- **Every step of a thread's machine lowers its rank by its count.** -/
theorem rank_step {L : Launch} {g : Nat} {d d' : ThreadD} {e : Event} (hG : 0 < Mma.clusters L)
    (h : (code L g).next d e = some (some d')) :
    rank L g d' + (if e.counts then 1 else 0) ≤ rank L g d := by
  have hc := counts_le e
  rcases d with p | r
  · have hp := Prologue.ord_lt p.site
    simp only [code, Option.map_eq_some_iff] at h
    obtain ⟨o, hn, ho⟩ := h
    rcases o with _ | p' | k
    · cases ho
    · simp only [Option.bind_some, handoff, Option.some.injEq] at ho
      subst ho
      have := Prologue.next_ord hn
      simp only [rank]
      omega
    · simp only [Option.bind_some, handoff, Option.map_eq_some_iff] at ho
      obtain ⟨r, hr, rfl⟩ := ho
      have := roleRank_start hr
      simp only [rank]
      omega
  · rcases d' with p' | r'
    · cases r <;> simp only [code, Option.map_eq_some_iff] at h <;> obtain ⟨o, -, ho⟩ := h <;>
        cases o <;> simp at ho
    · exact roleRank_step hG h

/-- **The initial rank is the uniform bound.** -/
theorem rank_init {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) (g : Nat) :
    rank L g (code L g).init ≤ N P := by
  have := cap_eq hpre
  simp only [rank, Prologue.ord]
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Bound

/-! # `BoundGoal`

Every step of a thread's machine lowers its rank by the step's count (`Bound.rank_step`; a
failed poll leaves the state unchanged and is not counted), and every thread starts at rank at
most `Bound.N P = 256 + 256 (sk / 128 + 1) (items + 1) + 64` (`Bound.rank_init`). Along every
consistent execution the machines follow the threads (`tracked`), so a thread has at most
`N P + 2` counted events (`Frame.bound_of_rank`), and every consistent execution has bounded
size.

The machine follows every thread of every consistent execution (`tracked`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0}

private theorem kernel_noBulk' : kernel.code.all (fun ins => !bulkOp ins.op) = true := by
  decide +kernel

/-- The kernel has no asynchronous copy. -/
private theorem no_bulk {X : Execution} (hX : Consistent L kernel asms mem0 X) :
    ∀ {i : EvId} {pc : Nat} {s : AsyncCopy.Spec}, X.get i ≠ some ⟨pc, .copy s⟩ :=
  fun he => no_kind_of_code hX bulkOp (fun k => ∃ s, k = .copy s)
    (fun _ ⟨_, h⟩ => by cases h) (fun hf ⟨_, hk⟩ => fires_bulk_op hf hk)
    kernel_noBulk' he ⟨_, rfl⟩

/-- The MMA warp's rank decreases given at least one cluster (`Bound.mmaRank_step`); the
precondition gives it. -/
theorem mma_clusters_pos (hpre : Pre P L mem0) : 0 < Mma.clusters L := by
  have := hpre.clustersPos
  simp only [Mma.clusters, hpre.grid, hpre.cluster]
  omega

/-- **`BoundGoal`**: consistent executions have bounded size. FA4 issues no linear copy, so no
copy destination is too large. -/
theorem bound_goal (hpre : Pre P L mem0) : BoundGoal kernel asms L mem0 :=
  Frame.bound_of_rank (fun _ hg => sound hpre hg) (fun _ hX => tracked hpre hX) (Bound.rank L)
    (fun _ _ _ _ _ h => Bound.rank_step (mma_clusters_pos hpre) h) (Bound.N P)
    (fun g _ => Bound.rank_init hpre g) (fun _ hX _ _ ⟨_, he⟩ => (no_bulk hX he).elim)

end
end PTX.Kernels.FlashAttn4Fwd.Proof
