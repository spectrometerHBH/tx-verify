-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.BoundSites
public import Kernels.TmlFa4Fwd.Proof.Ref.LocalWords
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceLoader
public import Kernels.TmlFa4Fwd.Proof.Math.Mask
public import Kernels.TmlFa4Fwd.Proof.Protocol.RingsLoad
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftLedger
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoft
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceSoftScan
import Kernels.TmlFa4Fwd.Proof.Ref.LoaderV5
import Kernels.TmlFa4Fwd.Proof.Progress.Bar
import Kernels.TmlFa4Fwd.Proof.Ref.SoftmaxControlV5
import Tactics.KernelRfl

public section

/-! # The softmax warps' rank and the loader warps' invariant (`Ref/BoundRanks.lean`)

This file also carries the loader control-state invariant behind the loaders' global reads
(`Orders.GlobLd`, below) and the softmax lanes' Bias-read ledger and observations
(`Orders.Fence`, `Orders.Obs`, below), used by `Ref/Orders.lean`.

The softmax premise of `Thread.bound_of_soft_ld`. As for the other roles (`Ref/BoundSites.lean`),
the rank of a softmax control state is a forward measure on its position (four per pc, plus the
sub-step of a site that steps in place) plus, per loop, a measure of the rounds it still has room
for, weighted above every position:

* the two passes' scheduler loop scans (`room grp`, `grp` advancing by 31 a round, below the
  batch by the loop's invariant);
* the rounds with bias (`nb` rising by one a round until it reaches `-1`);
* the plain rounds (`pl` rising by one a round until it reaches `0`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

namespace SoftRank
open _root_.PTX.Kernels.TmlFa4Fwd.Proof.Softmax
  (Site Rd loopOf batchOf paramW pstNext headsW ctaOf)
open _root_.PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Control
open _root_.PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)

/-! ### Positions, measures and the rank -/

/-- The sites that step in place: the bias loads, a plain round's load waits and the first P
store of a round with a delayed store. -/
@[expose] def isSub : Site → Bool
  | .bld _ _ | .sldw _ | .pst .first 0 | .pst .bias 0 => true
  | _ => false

/-- The sub-step that counts in a position. -/
@[expose] def kOf (s : Site) (k : Fin 4) : Nat := if isSub s then k.val else 0

/-- The position of a state: four per pc, plus its sub-step. -/
@[expose] def pos (d : D) : Nat := 4 * d.site.pc + kOf d.site d.k

abbrev rA (x : Nat) : Bool := inR 12676 12831 x
abbrev rB (x : Nat) : Bool := inR 20436 26235 x
abbrev rC (x : Nat) : Bool := inR 26704 29855 x
abbrev rS (x : Nat) : Bool := inR 30708 30863 x

abbrev room (grp : BitVec 64) : Nat := 2 ^ 32 - v32 grp
/-- The rounds with bias left after the current one. -/
abbrev mB (nb : BitVec 64) : Nat := (2 ^ 33 - 2 - v32 nb) % 2 ^ 32
/-- The plain rounds left after the current one. -/
abbrev mC (pl : BitVec 64) : Nat := 2 ^ 32 - 1 - v32 pl

theorem mC_le (pl : BitVec 64) : mC pl ≤ 2 ^ 32 := by simp only [mC]; omega

/-- The loop regions' terms of a state. -/
@[expose] def tsum (d : D) : Nat :=
  term 12676 12831 (pos d) (2 ^ 32) (room d.v.sc.grp) +
    term 20436 26235 (pos d) (2 ^ 32) (mB d.v.nb) +
    term 26704 29855 (pos d) (2 ^ 32) (mC d.v.pl) +
    term 30708 30863 (pos d) (2 ^ 32) (room d.v.sc.grp)

/-- **The softmax warps' rank.** -/
@[expose] def rank (d : D) : Nat := (40000 - pos d) + 100000 * tsum d

/-- The loop scans' invariant. -/
@[expose] def Inv (p : Params) (d : D) : Prop :=
  (rA (pos d) = true → v32 d.v.sc.grp + 31 < p.batch) ∧
  (rS (pos d) = true → v32 d.v.sc.grp + 31 < p.batch)

theorem mB_lt (nb : BitVec 64) : mB nb < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem rank_le (d : D) : rank d ≤ 40000 + 100000 * (4 * 2 ^ 32) := by
  have h1 := term_le_M 12676 12831 (pos d) (2 ^ 32) (room d.v.sc.grp) (Nat.sub_le _ _)
  have h2 := term_le_M 20436 26235 (pos d) (2 ^ 32) (mB d.v.nb) (mB_lt _).le
  have h3 := term_le_M 26704 29855 (pos d) (2 ^ 32) (mC d.v.pl) (mC_le _)
  have h4 := term_le_M 30708 30863 (pos d) (2 ^ 32) (room d.v.sc.grp) (Nat.sub_le _ _)
  simp only [rank, tsum]
  omega

theorem inv_out {d : D} (hA : rA (pos d) = false) (hS : rS (pos d) = false) : Inv p d := by
  simp only [Inv, hA, hS]; simp

theorem fwd' {d d' : D} {e : Event} (hI' : Inv p d') (hpos : pos d < pos d')
    (hle : pos d' ≤ 40000)
    (hA : rA (pos d') = true → rA (pos d) = true → d'.v.sc.grp = d.v.sc.grp)
    (hB : rB (pos d') = true → rB (pos d) = true → d'.v.nb = d.v.nb)
    (hC : rC (pos d') = true → rC (pos d) = true → d'.v.pl = d.v.pl)
    (hS : rS (pos d') = true → rS (pos d) = true → d'.v.sc.grp = d.v.sc.grp) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hc := counts_le' e
  refine ⟨hI', ?_⟩
  have h1 := term_le (lo := 12676) (hi := 12831) (M := 2 ^ 32) (m := room d.v.sc.grp)
    (m' := room d'.v.sc.grp) hpos (Nat.sub_le _ _) (fun a b => by rw [hA a b])
  have h2 := term_le (lo := 20436) (hi := 26235) (M := 2 ^ 32) (m := mB d.v.nb)
    (m' := mB d'.v.nb) hpos (mB_lt _).le (fun a b => by rw [hB a b])
  have h3 := term_le (lo := 26704) (hi := 29855) (M := 2 ^ 32) (m := mC d.v.pl)
    (m' := mC d'.v.pl) hpos (mC_le _) (fun a b => by rw [hC a b])
  have h4 := term_le (lo := 30708) (hi := 30863) (M := 2 ^ 32) (m := room d.v.sc.grp)
    (m' := room d'.v.sc.grp) hpos (Nat.sub_le _ _) (fun a b => by rw [hS a b])
  simp only [rank, tsum]
  omega

theorem fwd {d d' : D} {e : Event} (hI : Inv p d) (hpos : pos d < pos d')
    (hle : pos d' ≤ 40000) (hg : d'.v.sc.grp = d.v.sc.grp) (hn : d'.v.nb = d.v.nb)
    (hl : d'.v.pl = d.v.pl)
    (hA : rA (pos d') = true → rA (pos d) = true)
    (hS : rS (pos d') = true → rS (pos d) = true) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  refine fwd' ?_ hpos hle (fun _ _ => hg) (fun _ _ => hn) (fun _ _ => hl) (fun _ _ => hg)
  simp only [Inv, hg] at hI ⊢
  exact ⟨fun h => hI.1 (hA h), fun h => hI.2 (hS h)⟩

/-- A term of a loop region that neither position is in. -/
theorem term_same {lo hi x x' M m m' : Nat} (hlo : lo ≤ hi)
    (h : (x < lo ∧ x' < lo) ∨ (hi < x ∧ hi < x')) :
    term lo hi x' M m' = term lo hi x M m := by
  simp only [term]; split_ifs <;> omega

/-- A term of a loop region that both positions are in. -/
theorem term_in {lo hi x M m : Nat} (h : inR lo hi x = true) : term lo hi x M m = m := by
  simp only [inR, decide_eq_true_eq] at h
  simp only [term]; split_ifs <;> omega

theorem stay {d : D} {e : Event} (hI : Inv p d) (he : e.counts = false) :
    Inv p d ∧ rank d + cOf e ≤ rank d := by
  simp [cOf, hI, he]

theorem word32_some {v : Value} {f : BitVec 64 → D} {d' : D}
    (h : word32 v f = some (some d')) : ∃ x, d' = f x := by
  unfold word32 at h
  split at h
  · simp only [Option.some.injEq] at h; exact ⟨_, h.symm⟩
  · cases h

/-- Decide a closed fact about the positions of two literal states. -/
local macro "pdec" : tactic => `(tactic| (
  first
    | decide
    | (simp +decide only [pos, kOf, scAt, D.mk', ↓reduceIte] <;> decide)))

set_option hygiene false in
/-- Close the steps of a softmax site family whose successors are later sites with the loop
registers kept, or the same state after a failed poll. -/
local macro "soft_close" : tactic => `(tactic| (
  repeat' (first | (obtain ⟨_, rfl⟩ := word32_some hn; clear hn) |
    (simp only [Bool.false_eq_true, ↓reduceIte] at hn) | split at hn |
    (cases hn; done) | (split <;> skip));
  all_goals (try simp only [Bool.false_eq_true, ↓reduceIte] at *)
  all_goals first
    | (cases hn; done)
    | (exfalso; rename_i hx; simp at hx; done)
    | (refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ <;> pdec)
    | (cases hn; refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ <;> pdec)
    | (cases hn; exact stay hI (by rename_i hk hok; rw [counts_wait' hk]; simpa using hok))))

theorem step_setmax {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .setmax) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  soft_close

theorem step_bar1 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .bar1) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  soft_close

theorem step_word {d d' : D} {e : Event} {k : Scan}
    (hI : Inv p d) (hs : d.site = .word k) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases k <;> soft_close

theorem step_down {d d' : D} {e : Event} {k : Scan}
    (hI : Inv p d) (hs : d.site = .down k) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases k <;> soft_close

theorem step_up {d d' : D} {e : Event} {k : Scan} {j : Fin 5}
    (hI : Inv p d) (hs : d.site = .up k j) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases k <;> fin_cases j <;> soft_close

theorem step_vote {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .vote l) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases l <;> soft_close

theorem step_pre {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .pre l) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases l <;> soft_close

theorem step_q0 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .q0) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  soft_close

theorem step_q1 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .q1) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  soft_close

theorem step_uk {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .uk) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  soft_close

theorem step_wq {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .wq) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  soft_close

theorem step_ws {d d' : D} {e : Event} {r : Rd}
    (hI : Inv p d) (hs : d.site = .ws r) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases r <;> soft_close

theorem step_sld {d d' : D} {e : Event} {r : Rd} {c : Fin 4}
    (hI : Inv p d) (hs : d.site = .sld r c) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases r <;> fin_cases c <;> soft_close

theorem step_wb {d d' : D} {e : Event} {b : Bool}
    (hI : Inv p d) (hs : d.site = .wb b) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases b <;> soft_close

theorem step_fence {d d' : D} {e : Event} {b : Bool}
    (hI : Inv p d) (hs : d.site = .fence b) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases b <;> soft_close

theorem step_bsync {d d' : D} {e : Event} {b : Bool}
    (hI : Inv p d) (hs : d.site = .bsync b) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases b <;> soft_close

theorem step_barr {d d' : D} {e : Event} {b : Bool}
    (hI : Inv p d) (hs : d.site = .barr b) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases b <;> soft_close

theorem step_stat {d d' : D} {e : Event} {b : Bool}
    (hI : Inv p d) (hs : d.site = .stat b) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases b <;> soft_close

theorem step_narr {d d' : D} {e : Event} {r : Rd}
    (hI : Inv p d) (hs : d.site = .narr r) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases r <;> soft_close

theorem step_pwst {d d' : D} {e : Event} {r : Rd} {j : Fin 2}
    (hI : Inv p d) (hs : d.site = .pwst r j) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases r <;> fin_cases j <;> soft_close

theorem step_parr {d d' : D} {e : Event} {r : Rd}
    (hI : Inv p d) (hs : d.site = .parr r) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases r <;> soft_close

theorem step_pws {d d' : D} {e : Event} {r : Rd}
    (hI : Inv p d) (hs : d.site = .pws r) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases r <;> soft_close

theorem step_pel {d d' : D} {e : Event} {r : Rd}
    (hI : Inv p d) (hs : d.site = .pel r) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases r <;> soft_close

theorem step_parr2 {d d' : D} {e : Event} {r : Rd}
    (hI : Inv p d) (hs : d.site = .parr2 r) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases r <;> soft_close

theorem step_fin {d d' : D} {e : Event} {j : Fin 2}
    (hI : Inv p d) (hs : d.site = .fin j) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  fin_cases j <;> soft_close

theorem step_finarr {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .finarr) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  soft_close

theorem step_wend {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .wend l) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases l <;> soft_close

theorem step_barEnd {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .barEnd l) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases l <;> soft_close

theorem step_exit {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .exit l) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  cases l <;> soft_close

/-! ### Steps in place and between the loop regions -/

theorem kOf_zero (s : Site) : kOf s 0 = 0 := by simp [kOf]

theorem pos_le_sub (d : D) : pos d ≤ 4 * d.site.pc + 3 := by
  have := d.k.isLt
  simp only [pos, kOf]; split <;> omega

/-- **A forward step outside the scan loops**, keeping the round counters. -/
theorem mid {d d' : D} {e : Event} (h1 : 12832 ≤ pos d) (h2 : pos d < pos d')
    (h3 : pos d' < 30708) (hn : d'.v.nb = d.v.nb) (hl : d'.v.pl = d.v.pl) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hA : rA (pos d') = false := by simp only [inR, decide_eq_false_iff_not]; omega
  have hS : rS (pos d') = false := by simp only [inR, decide_eq_false_iff_not]; omega
  refine fwd' (inv_out hA hS) h2 (by omega) (fun h => absurd h (by simp [hA]))
    (fun _ _ => hn) (fun _ _ => hl) (fun h => absurd h (by simp [hS]))

theorem sldw_pc (c : Fin 4) : 3207 < (Site.sldw c).pc ∧ (Site.sldw c).pc < 7677 ∧
    (Site.sldw c).pc < (if c.val = 3 then Site.stat true else .sld .plain (c + 1)).pc ∧
    (if c.val = 3 then Site.stat true else .sld .plain (c + 1)).pc < 7677 := by
  fin_cases c <;> decide

theorem step_sldw {d d' : D} {e : Event} {c : Fin 4}
    (hs : d.site = .sldw c) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  have hk := kk.isLt
  obtain ⟨p1, p2, p3, p4⟩ := sldw_pc c
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    refine mid ?_ ?_ ?_ rfl rfl <;> simp only [pos, kOf_zero] <;>
      (try simp only [kOf, isSub, ↓reduceIte]) <;> omega
  · cases hn

theorem bld_pc (b : Bool) (c : Fin 16) : 3207 < (Site.bld b c).pc ∧ (Site.bld b c).pc < 7677 ∧
    (Site.bld b c).pc < (if c.val = 15 then Site.fence b else .bld b (c + 1)).pc ∧
    (if c.val = 15 then Site.fence b else .bld b (c + 1)).pc < 7677 := by
  cases b <;> fin_cases c <;> decide

theorem step_bld {d d' : D} {e : Event} {b : Bool} {c : Fin 16}
    (hs : d.site = .bld b c) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  have hk := kk.isLt
  obtain ⟨p1, p2, p3, p4⟩ := bld_pc b c
  split at hn
  · split at hn
    · split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        rename_i h3
        have hk1 : (kk + 1).val = kk.val + 1 := Fin.val_add_one_of_lt (by simp; omega)
        refine mid ?_ ?_ ?_ rfl rfl <;> simp only [pos, kOf, isSub, hk1, ↓reduceIte] <;> omega
      · simp only [Option.some.injEq] at hn
        subst hn
        refine mid ?_ ?_ ?_ rfl rfl <;> simp only [pos, kOf_zero] <;>
      (try simp only [kOf, isSub, ↓reduceIte]) <;> omega
    · cases hn
  · cases hn

theorem pst_pc (r : Rd) (q : Fin 4) : 3207 < (Site.pst r q).pc ∧ (Site.pst r q).pc < 7677 ∧
    (Site.pst r q).pc < (pstNext r q).pc ∧ (pstNext r q).pc < 7677 ∧
    (Site.pst r 0).pc < (Site.pst r 1).pc ∧ (Site.pst r 1).pc < 7677 := by
  cases r <;> fin_cases q <;> decide

set_option hygiene false in
/-- Close a P-store step: a later site, or the delayed store's sub-step. -/
local macro "pst_close" : tactic => `(tactic| (
  repeat' (first | (simp only [Bool.false_eq_true, ↓reduceIte] at hn) | split at hn |
    (cases hn; done))
  all_goals (simp only [Option.some.injEq] at hn; subst hn)
  all_goals (refine mid ?_ ?_ ?_ rfl rfl <;> simp only [pos, kOf_zero] <;>
    (try simp only [kOf, isSub, ↓reduceIte]) <;> (try simp_all) <;> omega)))

theorem step_pst {d d' : D} {e : Event} {r : Rd} {q : Fin 4}
    (hs : d.site = .pst r q) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  have hk := kk.isLt
  have hq := pst_pc r q
  unfold succ at hn
  cases r <;> fin_cases q <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] at hn hq <;>
    pst_close

/-! ### The back edges -/

theorem ite_pos' {c : Prop} [Decidable c] {a b : Nat} (h : c) : ite c a b = a := by simp [h]
theorem ite_neg' {c : Prop} [Decidable c] {a b : Nat} (h : ¬ c) : ite c a b = b := by simp [h]

theorem back {d d' : D} {e : Event} (hI' : Inv p d') (h : tsum d' + 1 ≤ tsum d) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hc := counts_le' e
  refine ⟨hI', ?_⟩
  simp only [rank]
  omega

set_option hygiene false in
/-- Evaluate the loop regions' terms of two positions in one region. -/
local macro "terms" : tactic => `(tactic| (
  refine back hI' ?_
  simp only [inR, decide_eq_true_eq] at h1 h2
  simp only [tsum, term]
  simp (disch := omega) only [ite_pos', ite_neg']
  omega))

theorem backA {d d' : D} {e : Event} (hI' : Inv p d') (h1 : rA (pos d) = true)
    (h2 : rA (pos d') = true) (hm : room d'.v.sc.grp + 1 ≤ room d.v.sc.grp) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by terms

theorem backB {d d' : D} {e : Event} (hI' : Inv p d') (h1 : rB (pos d) = true)
    (h2 : rB (pos d') = true) (hm : mB d'.v.nb + 1 ≤ mB d.v.nb) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by terms

theorem backC {d d' : D} {e : Event} (hI' : Inv p d') (h1 : rC (pos d) = true)
    (h2 : rC (pos d') = true) (hm : mC d'.v.pl + 1 ≤ mC d.v.pl) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by terms

theorem backS {d d' : D} {e : Event} (hI' : Inv p d') (h1 : rS (pos d) = true)
    (h2 : rS (pos d') = true) (hm : room d'.v.sc.grp + 1 ≤ room d.v.sc.grp) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by terms

theorem inv_out' {d : D} {s : Site} (hs : d.site = s) (hk : d.k = 0)
    (hA : rA (4 * s.pc) = false) (hS : rS (4 * s.pc) = false) : Inv p d := by
  obtain ⟨s', v, k, a⟩ := d
  simp only at hs hk
  subst hs hk
  exact inv_out (by simpa [pos, kOf_zero] using hA) (by simpa [pos, kOf_zero] using hS)

set_option hygiene false in
/-- Decide a closed fact about the positions of `d` and `d'` (`hs'`, `hk'` name `d'`'s site and
sub-step). -/
local macro "cdec" : tactic => `(tactic| (
  first
    | decide
    | (simp +decide only [pos, kOf, hs', hk', ↓reduceIte] <;> decide)
    | (simp +decide only [pos, kOf, ↓reduceIte] <;> decide)))

set_option hygiene false in
/-- A region premise of `fwd'` between positions not both in the region. -/
local macro "soft_out" : tactic => `(tactic| (
  intro h1 h2
  first
    | (refine absurd h1 ?_; cdec)
    | (refine absurd h2 ?_; cdec)))

set_option hygiene false in
/-- Close a step to a state of known site and sub-step outside the scan loops. -/
local macro "ctl_out" : tactic => `(tactic| (
  refine fwd' (inv_out' hs' hk' (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ <;>
  first
    | cdec
    | soft_out))

/-! ### The scans' totals -/

theorem batchOf_v32 (hb : p.batch < 2 ^ 22) (late : Bool) : v32 (batchOf p late) = p.batch := by
  cases late <;> simp only [batchOf, Bool.false_eq_true, ↓reduceIte, paramW] <;>
    [exact v32_ofNat (by omega); (rw [v32_r32]; exact v32_ofNat (by omega))]

theorem scanExit_site (late : Bool) (d : D) (gx cur : BitVec 64) :
    ((scanExit p late d gx cur).site = .wend late ∨
      (scanExit p late d gx cur).site = .vote late) ∧ (scanExit p late d gx cur).k = 0 := by
  unfold scanExit D.ite; split_ifs <;> simp

theorem loopHead_spec (hb : p.batch < 2 ^ 22) {late : Bool} {d : D} {grp acc : BitVec 64}
    (hg : v32 grp < 2 ^ 22) :
    let d' := loopHead p L g late d grp acc
    (((d'.site = .word (loopOf late) ∨ d'.site = .down (loopOf late)) ∧
      v32 grp + 31 < p.batch ∧ d'.v.sc.grp = grp) ∨
      d'.site = .wend late ∨ d'.site = .vote late) ∧ d'.k = 0 := by
  intro d'
  have hB := batchOf_v32 hb late
  have h31 : v32 (addi grp 31) = v32 grp + 31 := v32_addi31 (by omega)
  have hs1 : toSigned 32 (r32 (addi grp 31)) = v32 grp + 31 := by
    rw [toSigned_small (by rw [v32_r32]; omega), v32_r32, h31]; push_cast; rfl
  have hs2 : toSigned 32 (r32 (batchOf p late)) = p.batch := by
    rw [toSigned_small (by rw [v32_r32]; omega), v32_r32, hB]
  have hc : scmp .ge .s (addi grp 31) (batchOf p late) = decide (p.batch ≤ v32 grp + 31) := by
    simp only [scmp, PTX.compare]
    rw [hs1, hs2]
    simp only [ge_iff_le, decide_eq_decide]
    omega
  simp only [d', loopHead, D.ite, hc]
  by_cases h1 : p.batch ≤ v32 grp + 31
  · simp only [h1, decide_true, ↓reduceIte]
    rcases scanExit_site (p := p) late d (min32 (addi grp 31) (batchOf p late))
      (addi (ctaOf L g late) 1) with ⟨h | h, hk⟩
    · exact ⟨.inr (.inl h), hk⟩
    · exact ⟨.inr (.inr h), hk⟩
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp <;> omega

theorem v32_min (hb : p.batch < 2 ^ 22) {late : Bool} {grp : BitVec 64}
    (hg : v32 grp + 31 < p.batch) : v32 (min32 (addi grp 31) (batchOf p late)) = v32 grp + 31 := by
  have hB := batchOf_v32 hb late
  have h31 : v32 (addi grp 31) = v32 grp + 31 := v32_addi31 (by omega)
  have hs1 : toSigned 32 (r32 (addi grp 31)) = v32 grp + 31 := by
    rw [toSigned_small (by rw [v32_r32]; omega), v32_r32, h31]; push_cast; rfl
  have hs2 : toSigned 32 (r32 (batchOf p late)) = p.batch := by
    rw [toSigned_small (by rw [v32_r32]; omega), v32_r32, hB]
  have hc : PTX.compare .lt .s 32 (r32 (addi grp 31)) (r32 (batchOf p late)) = true := by
    simp only [PTX.compare]; rw [hs1, hs2]; simp only [decide_eq_true_eq]; omega
  simp only [min32] at hc ⊢
  rw [ite_eq_left_iff.mpr (fun h => absurd hc h), v32_r32, h31]

/-- The successor of a scan's total: the loop's next round, or the scan's end. -/
theorem afterTotal_spec (hb : p.batch < 2 ^ 22) {k : Scan} {d : D} {x : BitVec 64}
    (hI : k = .loop ∨ k = .loop2 → v32 d.v.sc.grp + 31 < p.batch) :
    let d' := afterTotal p L g k d x
    (((d'.site = .word (loopOf (Softmax.Scan.late k)) ∨
        d'.site = .down (loopOf (Softmax.Scan.late k))) ∧
      v32 d'.v.sc.grp + 31 < p.batch ∧
      v32 d'.v.sc.grp = (if k = .loop ∨ k = .loop2 then v32 d.v.sc.grp + 31 else 0)) ∨
      d'.site = .wend (Softmax.Scan.late k) ∨ d'.site = .vote (Softmax.Scan.late k)) ∧
      d'.k = 0 := by
  intro d'
  have h0 : v32 (i32 0) = 0 := by decide
  cases k
  case first =>
    simp only [d', afterTotal, D.ite]
    split
    · rcases scanExit_site (p := p) false (scAt d d.site fun c => { c with tot := x })
        (i32 0) (mul32 x (headsW p)) with ⟨h | h, hk⟩
      · exact ⟨.inr (.inl h), hk⟩
      · exact ⟨.inr (.inr h), hk⟩
    · rcases loopHead_spec (L := L) (g := g) hb (late := false)
        (d := scAt d d.site fun c => { c with tot := x }) (acc := mul32 x (headsW p))
        (grp := i32 0) (by rw [h0]; omega) with ⟨⟨hs, hl, hg⟩ | h, hk⟩
      · exact ⟨.inl ⟨hs, by rw [hg]; exact hl, by rw [hg, h0]; simp⟩, hk⟩
      · exact ⟨.inr h, hk⟩
  case second =>
    simp only [d', afterTotal, D.ite]
    split
    · rcases scanExit_site (p := p) true (scAt d d.site fun c => { c with tot := x })
        (i32 0) (mul32 x (headsW p)) with ⟨h | h, hk⟩
      · exact ⟨.inr (.inl h), hk⟩
      · exact ⟨.inr (.inr h), hk⟩
    · rcases loopHead_spec (L := L) (g := g) hb (late := true)
        (d := scAt d d.site fun c => { c with tot := x }) (acc := mul32 x (headsW p))
        (grp := i32 0) (by rw [h0]; omega) with ⟨⟨hs, hl, hg⟩ | h, hk⟩
      · exact ⟨.inl ⟨hs, by rw [hg]; exact hl, by rw [hg, h0]; simp⟩, hk⟩
      · exact ⟨.inr h, hk⟩
  case loop =>
    have hI' := hI (by simp)
    have hm := v32_min hb (late := false) hI'
    simp only [d', afterTotal, D.ite]
    split
    · rcases loopHead_spec (L := L) (g := g) hb (late := false)
        (d := scAt d d.site fun c => { c with tot := x })
        (acc := mad32 x (headsW p) d.v.sc.acc)
        (grp := min32 (addi d.v.sc.grp 31) (batchOf p false))
        (by rw [hm]; omega) with ⟨⟨hs, hl, hg⟩ | h, hk⟩
      · exact ⟨.inl ⟨hs, by rw [hg]; exact hl, by rw [hg, hm]; simp⟩, hk⟩
      · exact ⟨.inr h, hk⟩
    · rcases scanExit_site (p := p) false (scAt d d.site fun c => { c with tot := x })
        (min32 (addi d.v.sc.grp 31) (batchOf p false))
        (mad32 x (headsW p) d.v.sc.acc) with ⟨h | h, hk⟩
      · exact ⟨.inr (.inl h), hk⟩
      · exact ⟨.inr (.inr h), hk⟩
  case loop2 =>
    have hI' := hI (by simp)
    have hm := v32_min hb (late := true) hI'
    simp only [d', afterTotal, D.ite]
    split
    · rcases loopHead_spec (L := L) (g := g) hb (late := true)
        (d := scAt d d.site fun c => { c with tot := x })
        (acc := mad32 x (headsW p) d.v.sc.acc)
        (grp := min32 (addi d.v.sc.grp 31) (batchOf p true))
        (by rw [hm]; omega) with ⟨⟨hs, hl, hg⟩ | h, hk⟩
      · exact ⟨.inl ⟨hs, by rw [hg]; exact hl, by rw [hg, hm]; simp⟩, hk⟩
      · exact ⟨.inr h, hk⟩
    · rcases scanExit_site (p := p) true (scAt d d.site fun c => { c with tot := x })
        (min32 (addi d.v.sc.grp 31) (batchOf p true))
        (mad32 x (headsW p) d.v.sc.acc) with ⟨h | h, hk⟩
      · exact ⟨.inr (.inl h), hk⟩
      · exact ⟨.inr (.inr h), hk⟩

theorem step_total (hb : p.batch < 2 ^ 22) {d d' : D} {e : Event} {c : Scan}
    (hI : Inv p d) (hs : d.site = .total c) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  split at hn
  · obtain ⟨x, rfl⟩ := word32_some hn
    clear hn
    have hI' : c = .loop ∨ c = .loop2 → v32 v.sc.grp + 31 < p.batch := by
      rintro (rfl | rfl)
      · exact hI.1 (by simp +decide only [pos, kOf, ↓reduceIte])
      · exact hI.2 (by simp +decide only [pos, kOf, ↓reduceIte])
    obtain ⟨hsp, hk'⟩ := afterTotal_spec (L := L) (g := g) (x := x) hb
      (d := ⟨.total c, v, kk, a⟩) hI'
    generalize afterTotal p L g c ⟨.total c, v, kk, a⟩ x = d' at hsp hk'
    rcases hsp with ⟨hs' | hs', hl, hg⟩ | hs' | hs'
    all_goals cases c
    all_goals simp only [Softmax.Scan.late, loopOf, Bool.false_eq_true, ↓reduceIte] at hs'
    all_goals (try simp only [reduceCtorEq, or_false, or_true, ↓reduceIte] at hg)
    -- the loop's next round: entered from the pass's first round, or its back edge
    case' inl.inl.first | inl.inr.first | inl.inl.second | inl.inr.second =>
      refine fwd' ⟨fun _ => hl, fun _ => hl⟩ ?_ ?_ ?_ ?_ ?_ ?_
    case' inl.inl.loop | inl.inr.loop =>
      refine backA ⟨fun _ => hl, fun _ => hl⟩ (by cdec) (by cdec) ?_
    case' inl.inl.loop2 | inl.inr.loop2 =>
      refine backS ⟨fun _ => hl, fun _ => hl⟩ (by cdec) (by cdec) ?_
    -- the scan's end
    case' inr.inl.first | inr.inr.first | inr.inl.second | inr.inr.second | inr.inl.loop |
        inr.inr.loop | inr.inl.loop2 | inr.inr.loop2 =>
      refine fwd' (inv_out' hs' hk' (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | cdec
      | (simp only [room]; omega)
      | soft_out
  · cases hn

theorem afterTiles_site {d d0 : D} {x : BitVec 64} (h : afterTiles p L g d x = some d0) :
    (d0.site = .q0 ∨ d0.site = .wend false) ∧ d0.k = 0 := by
  unfold afterTiles D.ite at h
  dsimp only at h
  split_ifs at h <;> cases h <;> simp

theorem step_tiles {d d' : D} {e : Event} {l : Bool} (hI : Inv p d) (hs : d.site = .tiles l)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  split at hn
  · split at hn
    · cases l
      · simp only [Bool.false_eq_true, ↓reduceIte] at hn
        rcases ho : afterTiles p L g _ _ with _ | d0
        · rw [ho] at hn; cases hn
        · rw [ho, Option.map_some, Option.some.injEq, Option.some.injEq] at hn
          subst hn
          obtain ⟨hs' | hs', hk'⟩ := afterTiles_site ho <;> ctl_out
      · simp only [↓reduceIte, Option.some.injEq] at hn
        subst hn
        refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ <;> pdec
    · cases hn
  · cases hn

/-! ### The rounds' ends -/

theorem v32_addi1' (x : BitVec 64) : v32 (addi x 1) = (v32 x + 1) % 2 ^ 32 := by
  simp only [v32, addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  norm_num

theorem plainEntry_site (v : V) :
    ((plainEntry p L g v).site = .fin 0 ∨ (plainEntry p L g v).site = .ws .plain) ∧
      (plainEntry p L g v).k = 0 := by
  unfold plainEntry D.ite; split <;> simp

theorem ite_t (a b : D) : D.ite true a b = a := rfl
theorem ite_f (a b : D) : D.ite false a b = b := rfl

theorem firstShape (c : Bool) (v1 v2 : V) :
    ((D.ite c (plainEntry p L g v1) (D.mk' (.ws .bias) v2)).site = .fin 0 ∨
      (D.ite c (plainEntry p L g v1) (D.mk' (.ws .bias) v2)).site = .ws .plain ∨
      (D.ite c (plainEntry p L g v1) (D.mk' (.ws .bias) v2)).site = .ws .bias) ∧
      (D.ite c (plainEntry p L g v1) (D.mk' (.ws .bias) v2)).k = 0 := by
  cases c
  · rw [ite_f]; exact ⟨.inr (.inr rfl), rfl⟩
  · rw [ite_t]
    exact (plainEntry_site v1).imp (fun h => h.elim .inl (fun h => .inr (.inl h))) id

theorem afterFirst_site (d : D) :
    ((afterFirst p L g d).site = .fin 0 ∨ (afterFirst p L g d).site = .ws .plain ∨
      (afterFirst p L g d).site = .ws .bias) ∧ (afterFirst p L g d).k = 0 := by
  unfold afterFirst
  exact firstShape _ _ _

theorem afterBias_spec (d : D) :
    (((afterBias p L g d).site = .ws .bias ∧ mB (afterBias p L g d).v.nb + 1 ≤ mB d.v.nb) ∨
      (afterBias p L g d).site = .fin 0 ∨ (afterBias p L g d).site = .ws .plain) ∧
      (afterBias p L g d).k = 0 := by
  unfold afterBias D.ite
  split
  · rename_i h
    refine ⟨.inl ⟨rfl, ?_⟩, rfl⟩
    simp only [scmpi, PTX.compare, ne_eq, decide_eq_true_eq] at h
    have hr : (r32 (addi d.v.nb 1)).toNat = v32 (addi d.v.nb 1) := r32_toNat _
    have hm : (i32 (-1)).toNat = 2 ^ 32 - 1 := by decide
    rw [hr, hm, v32_addi1'] at h
    have := v32_lt d.v.nb
    dsimp only
    unfold mB
    rw [v32_addi1']
    omega
  · exact (plainEntry_site _).imp .inr id

theorem afterPlain_spec (d : D) :
    (((afterPlain d).site = .ws .plain ∧ mC (afterPlain d).v.pl + 1 ≤ mC d.v.pl) ∨
      (afterPlain d).site = .fin 0) ∧ (afterPlain d).k = 0 := by
  unfold afterPlain D.ite
  split
  · rename_i h
    refine ⟨.inl ⟨rfl, ?_⟩, rfl⟩
    simp only [scmpi, PTX.compare, ne_eq, decide_eq_true_eq] at h
    have hr : (r32 (addi d.v.pl 1)).toNat = v32 (addi d.v.pl 1) := r32_toNat _
    have hm : (i32 0).toNat = 0 := by decide
    rw [hr, hm, v32_addi1'] at h
    have := v32_lt d.v.pl
    dsimp only
    unfold mC
    rw [v32_addi1']
    omega
  · exact ⟨.inr rfl, rfl⟩

theorem step_pwend {d d' : D} {e : Event} {r : Rd}
    (hI : Inv p d) (hs : d.site = .pwend r) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, kk, a⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  split at hn
  · rename_i hk
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      cases r
      · obtain ⟨hs' | hs' | hs', hk'⟩ := afterFirst_site (p := p) (L := L) (g := g)
          ⟨.pwend .first, v, kk, a⟩
        all_goals simp only [afterRound]
        all_goals generalize afterFirst p L g ⟨.pwend .first, v, kk, a⟩ = X at hs' hk' ⊢
        all_goals ctl_out
      · obtain ⟨⟨hs', hm⟩ | hs' | hs', hk'⟩ := afterBias_spec (p := p) (L := L) (g := g)
          ⟨.pwend .bias, v, kk, a⟩
        all_goals simp only [afterRound]
        · generalize afterBias p L g ⟨.pwend .bias, v, kk, a⟩ = X at hs' hk' hm ⊢
          exact backB (inv_out' hs' hk' (by decide) (by decide)) (by cdec) (by cdec) hm
        all_goals generalize afterBias p L g ⟨.pwend .bias, v, kk, a⟩ = X at hs' hk' ⊢
        all_goals ctl_out
      · obtain ⟨⟨hs', hm⟩ | hs', hk'⟩ := afterPlain_spec ⟨.pwend .plain, v, kk, a⟩
        all_goals simp only [afterRound]
        · generalize afterPlain ⟨.pwend .plain, v, kk, a⟩ = X at hs' hk' hm ⊢
          exact backC (inv_out' hs' hk' (by decide) (by decide)) (by cdec) (by cdec) hm
        all_goals generalize afterPlain ⟨.pwend .plain, v, kk, a⟩ = X at hs' hk' ⊢
        all_goals ctl_out
    · simp only [Option.some.injEq] at hn
      subst hn
      rename_i hok
      exact stay hI (by rw [counts_wait' hk]; simpa using hok)
  · cases hn

/-! ### The role rank -/

/-- **Every step of the softmax warps' control machine keeps the invariant and lowers the rank by
its count.** -/
theorem step (hb : p.batch < 2 ^ 22) {d d' : D} {e : Event} (hI : Inv p d)
    (hn : succ p L g d e = some (some d')) : Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  cases hs : d.site with
  | setmax => exact step_setmax hI hs hn
  | bar1 => exact step_bar1 hI hs hn
  | word k => exact step_word hI hs hn
  | down k => exact step_down hI hs hn
  | up k j => exact step_up hI hs hn
  | total k => exact step_total hb hI hs hn
  | vote l => exact step_vote hI hs hn
  | pre l => exact step_pre hI hs hn
  | tiles l => exact step_tiles hI hs hn
  | q0 => exact step_q0 hI hs hn
  | q1 => exact step_q1 hI hs hn
  | uk => exact step_uk hI hs hn
  | wq => exact step_wq hI hs hn
  | ws r => exact step_ws hI hs hn
  | sld r c => exact step_sld hI hs hn
  | sldw c => exact step_sldw hs hn
  | wb b => exact step_wb hI hs hn
  | bld b c => exact step_bld hs hn
  | fence b => exact step_fence hI hs hn
  | bsync b => exact step_bsync hI hs hn
  | barr b => exact step_barr hI hs hn
  | stat b => exact step_stat hI hs hn
  | narr r => exact step_narr hI hs hn
  | pst r q => exact step_pst hs hn
  | pwst r j => exact step_pwst hI hs hn
  | parr r => exact step_parr hI hs hn
  | pws r => exact step_pws hI hs hn
  | pel r => exact step_pel hI hs hn
  | parr2 r => exact step_parr2 hI hs hn
  | pwend r => exact step_pwend hI hs hn
  | fin j => exact step_fin hI hs hn
  | finarr => exact step_finarr hI hs hn
  | wend l => exact step_wend hI hs hn
  | barEnd l => exact step_barEnd hI hs hn
  | exit l => exact step_exit hI hs hn

theorem inv_init : Inv p (D.mk' .setmax {}) := inv_out (by decide) (by decide)

/-- **The softmax warps' role rank.** -/
theorem roleRank (hp : Pre p L m) (g : Nat) :
    RoleRank p L X g .softmax (40000 + 100000 * (4 * 2 ^ 32)) := by
  have hb : p.batch < 2 ^ 22 := by have := hp.shape; omega
  have hinv := lift (p := p) (X := X) (R := roleCtl p L) (g := g) (i := .softmax)
    (fun d _ => Inv p d) (fun _ _ _ _ _ _ => inv_init)
    (fun _ _ _ _ _ hI _ hn => (step hb hI hn).1)
  refine ⟨rank, rank_le _, fun k d e d' hσ _ he hn => ?_⟩
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  exact (step hb (hinv k d hk hσ) hn).2

end SoftRank

/-! ## The bound with the softmax rank discharged -/

/-- **`Contract.bound` from the loader ranks** (the output warp's, the MMA warp's, the correction
warps' and the softmax warps' are proved: `EpiRank`, `MmaRank`, `CorrRank`, `SoftRank`). -/
theorem bound_soft (hp : Pre p L m) {B : Nat}
    (htr : ∀ X, Consistent L kernel Assumptions.all m X → Frame.Tracked (ctl p L) X)
    (hld : ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads, ∀ b : Bool,
      warp L g = (if b then 15 else 14) → RoleRank p L X g (.loader b) B) :
    ∃ n, ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads,
      (X.tr g).countP Event.counts ≤ n :=
  bound_of_soft_ld hp (max B (40000 + 100000 * (4 * 2 ^ 32))) htr
    (fun _ _ g _ _ => (SoftRank.roleRank hp g).mono (le_max_right _ _))
    (fun X hX g hg b hw => (hld X hX g hg b hw).mono (le_max_left _ _))

/-- **The execution bound** (`Contract.bound`): every role has a rank, so under the tracking of
the control machine each thread's counted events are bounded uniformly. -/
theorem bound_all (hp : Pre p L m)
    (htr : ∀ X, Consistent L kernel Assumptions.all m X → Frame.Tracked (ctl p L) X) :
    ∃ n, ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads,
      (X.tr g).countP Event.counts ≤ n :=
  bound_soft hp htr (fun _ _ g _ b _ => LdRank.roleRank hp g b)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Thread

/-! # The loader warps' global reads (`Orders.GlobLd`)

Every generic global read of a loader warp (14 or 15) is an input word (`InWord`): a cu_q word
of the scheduler scan (`word`, the chosen request's `q0`/`q1`), the chosen request's used-K word
(`uk`), or a page-table word of the chosen request's used pages (`pgLd`).

The loader's control state carries the facts by an invariant (`Inv`, by `Thread.lift`): the
scan's group and chosen index are at most the batch; a `word` read's request is at most the
batch (the scan's gates); from the request words on, the chosen request is below the batch, and
in the block pipeline its used-K word is `kLength i` (the read's launch word, `Local.usedKWords`),
the setup words are the setup of the state, and the round counters of the warm and steady rounds
are in range. The page-table read's row is then nonnegative and below `2 ^ 31`, so the gate
`row < kLength i` makes its page index `row / 16 < (kLength i + 15) / 16`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.GlobLd
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX.Kernels.TmlFa4Fwd.Proof.Thread (v32)
open PTX.Kernels.TmlFa4Fwd.Proof.Math (toSigned32_spec toNat_r32_of_toSigned toSigned_add32
  toSigned_sub32 toSigned_addi toSigned_min32)

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution} {g w : Nat}

/-! ## The invariant -/

/-- The phase of a loader site. -/
inductive Cls where
  | other | wf | wl | q | prime | warm | post | steady
  deriving DecidableEq

/-- The phase of a period's sites. -/
@[expose] def perCls : Per → Cls
  | .prime => .prime
  | .warm => .warm
  | .steady => .steady

/-- The phase of a TMA group's sites: the first block's (0..3), the warm rounds' (4, 5), the
group after them (6). -/
@[expose] def tCls (t : Fin 7) : Cls :=
  if t.val < 4 then .prime else if t.val < 6 then .warm else .post

/-- **The phase of a site.** -/
@[expose] def cls : Site → Cls
  | .word .first | .word .second => .wf
  | .word .loop | .word .loop2 => .wl
  | .q0 | .q1 | .uk => .q
  | .pgLd per _ | .pgSt per _ | .rwSt per _ | .slot per _ | .ptP per _ _ | .ptR per _ _
  | .ptS per _ _ | .lw per _ _ | .xl per _ _ | .xh per _ _ | .cp per _ _ _ | .commit per _
  | .arrive per _ => perCls per
  | .tw t | .te t _ | .ta t | .tc t _ => tCls t
  | _ => .other

/-- The block pipeline's facts: the chosen request, its used-K word and the setup words. -/
@[expose] def Pipe (p : Params) (L : Launch) (g : Nat) (v : V) : Prop :=
  ∃ i < p.batch, v32 (chosen v.sc) = i ∧ v.ukw = W (p.kLength i) ∧ v.su = setup p L g v

/-- The later blocks' first block (`%r56 = %r28 - 2`), with at least two blocks. -/
@[expose] def Post (v : V) : Prop :=
  v.r56 = addi v.su.r28 (-2) ∧ 2 ≤ toSigned 32 v.su.r28

/-- The facts of a phase. -/
@[expose] def CI (p : Params) (L : Launch) (g : Nat) : Cls → V → Prop
  | .wf, _ => laneOf L g ≤ p.batch
  | .wl, v => v32 v.sc.grp + 31 + laneOf L g ≤ p.batch
  | .q, v => v32 (chosen v.sc) < p.batch
  | .prime, v => Pipe p L g v
  | .warm, v => Pipe p L g v ∧ Post v ∧ 0 ≤ toSigned 32 v.rnd ∧
      toSigned 32 v.rnd < toSigned 32 (warmRounds v)
  | .post, v => Pipe p L g v ∧ Post v
  | .steady, v => Pipe p L g v ∧ Post v ∧ 0 ≤ toSigned 32 v.rnd ∧
      toSigned 32 v.rnd < toSigned 32 v.su.r31
  | .other, _ => True

/-- A page-table load's row is below the used-K word (the round's condition failed). -/
@[expose] def PG (p : Params) (L : Launch) (g : Nat) (s : Site) (v : V) : Prop :=
  ∀ per it, s = .pgLd per it → rowCond p L g v per it = false

/-- **The loader's invariant.** -/
@[expose] def Inv (p : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  v32 d.v.sc.grp ≤ p.batch ∧ v32 d.v.sc.gx ≤ p.batch ∧ CI p L g (cls d.site) d.v ∧
    PG p L g d.site d.v

theorem pg_triv {s : Site} {v : V} (hs : ∀ per it, s ≠ .pgLd per it) : PG p L g s v :=
  fun per it h => absurd h (hs per it)

theorem setup_congr {v v' : V} (hsc : v'.sc = v.sc) (hco : v'.co = v.co) (hu : v'.ukw = v.ukw) :
    setup p L g v' = setup p L g v := by
  simp only [setup, hsc, hco, hu]

/-- **The frame**: a phase's facts only read the scan state, the coordinates, the used-K word,
the setup words, the round and the later blocks' first block. -/
theorem ci_frame {c : Cls} {v v' : V} (h : CI p L g c v) (hsc : v'.sc = v.sc)
    (hco : v'.co = v.co) (hu : v'.ukw = v.ukw) (hsu : v'.su = v.su) (hr : v'.rnd = v.rnd)
    (h56 : v'.r56 = v.r56) : CI p L g c v' := by
  have hP : Pipe p L g v → Pipe p L g v' := by
    rintro ⟨i, hi, hc, hk, hs⟩
    exact ⟨i, hi, by rw [hsc]; exact hc, by rw [hu]; exact hk,
      by rw [hsu, setup_congr hsc hco hu]; exact hs⟩
  have hQ : Post v → Post v' := by
    rintro ⟨h1, h2⟩
    exact ⟨by rw [h56, hsu]; exact h1, by rw [hsu]; exact h2⟩
  have hw : warmRounds v' = warmRounds v := by simp only [warmRounds, hsu]
  cases c with
  | other => trivial
  | wf => exact h
  | wl => simpa only [CI, hsc] using h
  | q => simpa only [CI, hsc] using h
  | prime => exact hP h
  | warm => exact ⟨hP h.1, hQ h.2.1, by rw [hr]; exact h.2.2.1, by rw [hr, hw]; exact h.2.2.2⟩
  | post => exact ⟨hP h.1, hQ h.2⟩
  | steady =>
    exact ⟨hP h.1, hQ h.2.1, by rw [hr]; exact h.2.2.1, by rw [hr, hsu]; exact h.2.2.2⟩

/-- **A step within a phase** that keeps the facts' fields. -/
theorem keep {s s' : Site} {v v' : V} {k k' : Fin 2} (hI : Inv p L g ⟨s, v, k⟩)
    (hc : cls s' = cls s) (hsc : v'.sc = v.sc) (hco : v'.co = v.co) (hu : v'.ukw = v.ukw)
    (hsu : v'.su = v.su) (hr : v'.rnd = v.rnd) (h56 : v'.r56 = v.r56)
    (hpg : PG p L g s' v') : Inv p L g ⟨s', v', k'⟩ := by
  obtain ⟨h1, h2, h3, -⟩ := hI
  refine ⟨by simpa only [hsc] using h1, by simpa only [hsc] using h2, ?_, hpg⟩
  simp only at h3 ⊢
  rw [hc]
  exact ci_frame h3 hsc hco hu hsu hr h56

/-- A step to a site without phase facts. -/
theorem to_other {s' : Site} {v' : V} {k' : Fin 2} (hc : cls s' = .other)
    (h1 : v32 v'.sc.grp ≤ p.batch) (h2 : v32 v'.sc.gx ≤ p.batch) :
    Inv p L g ⟨s', v', k'⟩ := by
  refine ⟨h1, h2, by simp only [hc, CI], fun per it h => ?_⟩
  subst h
  cases per <;> cases hc

/-! ## Words -/

theorem lane_lt (L : Launch) (g : Nat) : laneOf L g < 32 := Nat.mod_lt _ (by decide)

theorem laneW_eq : laneW L g = W (laneOf L g) := r32_W (by have := lane_lt L g; omega)

theorem batchOf_eq (hb : p.batch < 2 ^ 31) (late : Bool) : batchOf p late = W p.batch := by
  cases late
  · rfl
  · exact r32_W (by omega)

theorem paramW_eq {n : Nat} (hb : n < 2 ^ 32) : paramW n = W n := r32_W hb

theorem r32_eq (x : BitVec 64) : r32 x = W (v32 x) := by
  apply BitVec.eq_of_toNat_eq
  rw [Thread.r32_toNat, toNat_W (by have := Thread.v32_lt x; omega)]

theorem v32_W {n : Nat} (h : n < 2 ^ 32) : v32 (W n) = n := Thread.v32_ofNat h

theorem toSigned_v32 {x : BitVec 64} (h : v32 x < 2 ^ 31) : toSigned 32 x = v32 x :=
  Thread.toSigned_small h

/-- A word with a nonnegative signed value has that value below `2 ^ 32`. -/
theorem v32_of_toSigned {x : BitVec 64} (h : 0 ≤ toSigned 32 x) :
    (v32 x : Int) = toSigned 32 x := by
  have := toNat_r32_of_toSigned h
  rwa [Thread.r32_toNat] at this

theorem scmp_s (c : Cmp) (x y : BitVec 64) :
    scmp c .s x y = PTX.compare c .s 32 (r32 x) (r32 y) := rfl

theorem gt_false {x y : BitVec 64} (h : scmp .gt .s x y = false) :
    toSigned 32 x ≤ toSigned 32 y := by
  simp only [scmp, PTX.compare, Math.toSigned_r32, decide_eq_false_iff_not, not_lt] at h
  exact h

theorem ge_false {x y : BitVec 64} (h : scmp .ge .s x y = false) :
    toSigned 32 x < toSigned 32 y := by
  simp only [scmp, PTX.compare, Math.toSigned_r32, ge_iff_le, decide_eq_false_iff_not,
    not_le] at h
  exact h

theorem lt_true {x y : BitVec 64} (h : scmp .lt .s x y = true) :
    toSigned 32 x < toSigned 32 y := by
  simp only [scmp, PTX.compare, Math.toSigned_r32, decide_eq_true_eq] at h
  exact h

theorem lt_false {x y : BitVec 64} (h : scmp .lt .s x y = false) :
    toSigned 32 y ≤ toSigned 32 x := by
  simp only [scmp, PTX.compare, Math.toSigned_r32, decide_eq_false_iff_not, not_lt] at h
  exact h

theorem toSigned_i32 {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) : toSigned 32 (i32 n) = n := by
  simp only [toSigned, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  split <;> omega

theorem scmpi_s_lt {x : BitVec 64} {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) :
    scmpi .lt .s x n = decide (toSigned 32 x < n) := by
  simp only [scmpi, PTX.compare, Math.toSigned_r32, toSigned_i32 h0 h1]

theorem scmpi_s_gt {x : BitVec 64} {n : Int} (h0 : -2 ^ 31 ≤ n) (h1 : n < 2 ^ 31) :
    scmpi .gt .s x n = decide (n < toSigned 32 x) := by
  simp only [scmpi, PTX.compare, Math.toSigned_r32, toSigned_i32 h0 h1]

theorem toSigned_max32 (x y : BitVec 64) :
    toSigned 32 (max32 x y) = max (toSigned 32 x) (toSigned 32 y) := by
  simp only [max32, PTX.compare, Math.toSigned_r32, decide_eq_true_eq]
  split <;> rw [Math.toSigned_r32] <;> omega

/-- The warm rounds are between zero and nine. -/
theorem warm_bounds (v : V) :
    0 ≤ toSigned 32 (warmRounds v) ∧ toSigned 32 (warmRounds v) ≤ 9 ∧
      min (max (toSigned 32 v.su.r31) 0) 9 = toSigned 32 (warmRounds v) := by
  have h0 : toSigned 32 (i32 0) = 0 := by decide
  have h9 : toSigned 32 (i32 9) = 9 := by decide
  rw [show warmRounds v = min32 (max32 v.su.r31 (i32 0)) (i32 9) from rfl, toSigned_min32,
    toSigned_max32, h0, h9]
  exact ⟨by omega, by omega, rfl⟩

/-- The minimum of a small word and the batch is at most the batch. -/
theorem v32_min32_le (hb : p.batch < 2 ^ 31) {x : BitVec 64} (hx : v32 x < 2 ^ 31) :
    v32 (min32 x (W p.batch)) ≤ p.batch := by
  have h1 := toSigned_min32 x (W p.batch)
  rw [toSigned_v32 hx, toSigned_W hb] at h1
  have h2 : 0 ≤ toSigned 32 (min32 x (W p.batch)) := by rw [h1]; omega
  have h3 := v32_of_toSigned h2
  omega

theorem v32_add32 (x y : BitVec 64) : v32 (add32 x y) = (v32 x + v32 y) % 2 ^ 32 := by
  simp only [v32, add32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

/-- The chosen index of the scan: the ballot's count plus the group. -/
theorem v32_chosen (c : SchedD) (hg : v32 c.gx ≤ p.batch) (hb : p.batch < 2 ^ 22) :
    ∃ n ≤ 32, v32 (chosen c) = n + v32 c.gx := by
  obtain ⟨n, hn, he⟩ := popc_W c.bal
  refine ⟨n, hn, ?_⟩
  simp only [chosen, he, v32_add32, v32_W (show n < 2 ^ 32 by omega)]
  omega

theorem ite_spec (c : Bool) (a b : D) :
    (c = true ∧ D.ite c a b = a) ∨ (c = false ∧ D.ite c a b = b) := by
  cases c <;> simp [D.ite]

/-! ## The scheduler scan -/

theorem inv_of {s : Site} {v : V} {k : Fin 2} (h1 : v32 v.sc.grp ≤ p.batch)
    (h2 : v32 v.sc.gx ≤ p.batch) (h3 : CI p L g (cls s) v) (h4 : PG p L g s v) :
    Inv p L g ⟨s, v, k⟩ :=
  ⟨h1, h2, h3, h4⟩

theorem inv_k {d : D} (h : Inv p L g d) (k : Fin 2) : Inv p L g ⟨d.site, d.v, k⟩ := h

theorem inv_passStart (hb : p.batch < 2 ^ 22) (late : Bool) (d : D)
    (h1 : v32 d.v.sc.grp ≤ p.batch) (h2 : v32 d.v.sc.gx ≤ p.batch) :
    Inv p L g (passStart p L g late d) := by
  unfold passStart
  rcases ite_spec (scmp .gt .s (laneW L g) (if late then paramW p.batch
    else BitVec.ofNat 64 p.batch)) (scAt d (.down (if late then .second else .first))
      fun c => { c with w := i32 0 }) (D.mk' (.word (if late then .second else .first)) d.v)
    with ⟨-, h⟩ | ⟨hc, h⟩ <;> rw [h]
  · exact to_other (by cases late <;> rfl) h1 h2
  · refine inv_of h1 h2 ?_ (pg_triv (by intro _ _ h; cases h))
    have hl := lane_lt L g
    have hB : (if late then paramW p.batch else BitVec.ofNat 64 p.batch) = W p.batch := by
      cases late
      · rfl
      · exact paramW_eq (by omega)
    rw [hB, laneW_eq, scmp_gt_W (by omega) (by omega)] at hc
    simp only [decide_eq_false_iff_not, not_lt] at hc
    cases late <;> exact hc

theorem inv_scanExit (late : Bool) (d : D) {gx cur : BitVec 64}
    (h1 : v32 d.v.sc.grp ≤ p.batch) (h2 : v32 d.v.sc.gx ≤ p.batch) (hg : v32 gx ≤ p.batch) :
    Inv p L g (scanExit p late d gx cur) := by
  unfold scanExit
  rcases ite_spec (scmp .ge .s gx (batchOf p late)) (D.mk' (.dw 0)
    (if late then (if late then { d.v with qp := i32 0 } else d.v)
      else drain0 (if late then { d.v with qp := i32 0 } else d.v)))
    (D.mk' (.vote late) { (if late then { d.v with qp := i32 0 } else d.v) with
      sc := { (if late then { d.v with qp := i32 0 } else d.v).sc with gx := gx, cur := cur } })
    with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> refine to_other rfl ?_ ?_ <;> cases late <;> simp_all

theorem ite_inv {c : Bool} {a b : D} (ha : c = true → Inv p L g a) (hb : c = false → Inv p L g b) :
    Inv p L g (D.ite c a b) := by
  cases c
  · exact hb rfl
  · exact ha rfl

theorem iteS_inv {c : Bool} {a b : D} (ha : c = true → Inv p L g a)
    (hb : c = false → Inv p L g b) : Inv p L g (D.iteS c a b) := by
  cases c
  · exact inv_k (hb rfl) 0
  · exact inv_k (ha rfl) 0

theorem v32_lane_small (hb : p.batch < 2 ^ 22) {x : BitVec 64} (hx : v32 x ≤ p.batch) :
    v32 (reqOf L g x) = v32 x + 31 + laneOf L g := by
  have hl := lane_lt L g
  simp only [reqOf, v32_add32, Thread.v32_addi31 (show v32 x + 31 < 2 ^ 32 by omega), laneW_eq,
    v32_W (show laneOf L g < 2 ^ 32 by omega)]
  omega

theorem inv_loopHead (hb : p.batch < 2 ^ 22) (late : Bool) (d : D) {grp acc : BitVec 64}
    (h1 : v32 d.v.sc.grp ≤ p.batch) (h2 : v32 d.v.sc.gx ≤ p.batch) (hg : v32 grp ≤ p.batch) :
    Inv p L g (loopHead p L g late d grp acc) := by
  have h31 := Thread.v32_addi31 (x := grp) (by omega)
  unfold loopHead
  refine ite_inv (fun _ => ?_) (fun _ => ite_inv (fun _ => ?_) (fun hc => ?_))
  · refine inv_scanExit late d h1 h2 ?_
    rw [batchOf_eq (by omega)]
    exact v32_min32_le (by omega) (by omega)
  · exact to_other (by cases late <;> rfl) hg h2
  · refine inv_of hg h2 ?_ (pg_triv (by intro _ _ h; cases h))
    have hc' := gt_false hc
    rw [batchOf_eq (by omega), toSigned_W (by omega),
      toSigned_v32 (by rw [v32_lane_small hb hg]; have := lane_lt L g; omega),
      v32_lane_small hb hg] at hc'
    have : cls (.word (loopOf late)) = .wl := by cases late <;> rfl
    simp only [this, CI]
    omega

theorem inv_afterTotal (hb : p.batch < 2 ^ 22) (k : Epilogue.Scan) (d : D) {x : BitVec 64}
    (h1 : v32 d.v.sc.grp ≤ p.batch) (h2 : v32 d.v.sc.gx ≤ p.batch) :
    Inv p L g (afterTotal p L g k d x) := by
  have hm : ∀ late, v32 (min32 (addi d.v.sc.grp 31) (batchOf p late)) ≤ p.batch := by
    intro late
    rw [batchOf_eq (by omega)]
    exact v32_min32_le (by omega) (by rw [Thread.v32_addi31 (by omega)]; omega)
  have h0 : v32 (i32 0) ≤ p.batch := by
    rw [show v32 (i32 0) = 0 by decide]; omega
  generalize hd : scAt d d.site (fun c => { c with tot := x }) = d1
  have h1' : v32 d1.v.sc.grp ≤ p.batch := by rw [← hd]; exact h1
  have h2' : v32 d1.v.sc.gx ≤ p.batch := by rw [← hd]; exact h2
  have hg : d1.v.sc.grp = d.v.sc.grp := by rw [← hd]
  cases k
  all_goals
    unfold afterTotal
    rw [hd]
  · exact ite_inv (fun _ => inv_scanExit _ _ h1' h2' h0) (fun _ => inv_loopHead hb _ _ h1' h2' h0)
  · exact ite_inv (fun _ => inv_loopHead hb _ _ h1' h2' (hg ▸ hm _))
      (fun _ => inv_scanExit _ _ h1' h2' (hg ▸ hm _))
  · exact ite_inv (fun _ => inv_scanExit _ _ h1' h2' h0) (fun _ => inv_loopHead hb _ _ h1' h2' h0)
  · exact ite_inv (fun _ => inv_loopHead hb _ _ h1' h2' (hg ▸ hm _))
      (fun _ => inv_scanExit _ _ h1' h2' (hg ▸ hm _))

theorem inv_afterTiles (hb : p.batch < 2 ^ 22) {d d0 : D} {x : BitVec 64}
    (h1 : v32 d.v.sc.grp ≤ p.batch) (h2 : v32 d.v.sc.gx ≤ p.batch)
    (h : afterTiles p L g d x = some d0) : Inv p L g d0 := by
  unfold afterTiles at h
  dsimp only at h
  split_ifs at h
  cases h
  refine ite_inv (fun hc => inv_of h1 h2 ?_ (pg_triv (by intro _ _ h; cases h)))
    (fun _ => to_other rfl h1 h2)
  obtain ⟨n, hn, he⟩ := v32_chosen d.v.sc h2 (by omega)
  have hc' := lt_true hc
  simp only [CI, cls, chosen] at hc' he ⊢
  rw [toSigned_v32 (by omega), paramW_eq (by omega), toSigned_W (by omega)] at hc'
  omega

/-! ## The setup's blocks -/

theorem cdivS_eq (z : BitVec 64) :
    cdivS z = i32 (toSigned 32 (r32 (add32 z (shru (shrs z 31) 25))) / 2 ^ 7) := by
  show i32 (toSigned 32 (r32 (add32 z (shru (shrs z 31) 25))) / 2 ^ min (i32 7).toNat 32) = _
  rw [show (i32 7).toNat = 7 by decide]
  rfl

theorem toSigned_cdivS (z : BitVec 64) :
    toSigned 32 (cdivS z) = toSigned 32 (add32 z (shru (shrs z 31) 25)) / 2 ^ 7 := by
  have hs := toSigned32_spec (add32 z (shru (shrs z 31) 25))
  rw [cdivS_eq]
  refine (toSigned_i32 (by rw [Math.toSigned_r32]; omega) (by rw [Math.toSigned_r32]; omega)).trans
    ?_
  rw [Math.toSigned_r32]

theorem toSigned_sel01 (c : Bool) :
    0 ≤ toSigned 32 (sel c (i32 1) (i32 0)) ∧ toSigned 32 (sel c (i32 1) (i32 0)) ≤ 1 := by
  cases c <;> decide

theorem cdiv1_ge (z : BitVec 64) (c : Bool) :
    -2 ^ 24 ≤ toSigned 32 (add32 (cdivS z) (sel c (i32 1) (i32 0))) := by
  have h1 := toSigned_cdivS z
  have hs := toSigned32_spec (add32 z (shru (shrs z 31) 25))
  have h2 := toSigned_sel01 c
  rw [toSigned_add32 _ _ (by omega) (by omega)]
  omega

theorem r28_ge (v : V) : -2 ^ 24 ≤ toSigned 32 (setup p L g v).r28 := by
  have h1 := cdiv1_ge v.ukw (cdivP v.ukw)
  have h2 := cdiv1_ge (addi (add32 (add32 (shl v.co.row 8) v.ukw) (sub32 v.sc.c0 v.sc.c1)) 256)
    (cdivP (addi (add32 (add32 (shl v.co.row 8) v.ukw) (sub32 v.sc.c0 v.sc.c1)) 256))
  simp only [setup]
  rw [toSigned_min32]
  omega

theorem toSigned_cdivS_W {K : Nat} (hK : K < 2 ^ 31) : toSigned 32 (cdivS (W K)) = K / 128 := by
  have h0 : shrs (W K) 31 = i32 0 := by
    show i32 (toSigned 32 (r32 (W K)) / 2 ^ min (i32 31).toNat 32) = i32 0
    rw [show (i32 31).toNat = 31 by decide, r32_W (by omega), toSigned_W hK,
      show min 31 32 = 31 from rfl]
    congr 1
    omega
  have h1 : shru (i32 0) 25 = W 0 := by decide
  have h2 : add32 (W K) (W 0) = W K := by rw [add32_W (by omega), Nat.add_zero]
  rw [toSigned_cdivS, h0, h1, h2, toSigned_W hK]
  omega

theorem r28_le (v : V) {K : Nat} (hu : v.ukw = W K) (hK : K < 2 ^ 31 - 256) :
    toSigned 32 (setup p L g v).r28 ≤ K / 128 + 1 := by
  have h1 := toSigned_cdivS_W (show K < 2 ^ 31 by omega)
  have h2 := toSigned_sel01 (cdivP (W K))
  have h3 : toSigned 32 (add32 (cdivS (W K)) (sel (cdivP (W K)) (i32 1) (i32 0))) ≤
      K / 128 + 1 := by
    rw [toSigned_add32 _ _ (by omega) (by omega), h1]
    omega
  simp only [setup, hu]
  rw [toSigned_min32]
  omega

/-! ## The block pipeline -/

theorem pipe_su {v : V} (hP : Pipe p L g v) : v.su = setup p L g v := by
  obtain ⟨-, -, -, -, h⟩ := hP
  exact h

theorem pipe_r31 {v : V} (hP : Pipe p L g v) : v.su.r31 = addi v.su.r28 (-1) := by
  obtain ⟨-, -, -, -, hs⟩ := hP
  rw [hs]
  simp only [setup]

theorem pipe_r28 {v : V} (hP : Pipe p L g v) : -2 ^ 24 ≤ toSigned 32 v.su.r28 := by
  obtain ⟨-, -, -, -, hs⟩ := hP
  rw [hs]
  exact r28_ge v

theorem pipe_r31_eq {v : V} (hP : Pipe p L g v) :
    toSigned 32 v.su.r31 = toSigned 32 v.su.r28 - 1 := by
  have h := pipe_r28 hP
  have hs := toSigned32_spec v.su.r28
  rw [pipe_r31 hP, toSigned_addi _ _ (by omega) (by omega)]
  ring

theorem pipe_frame {v v' : V} (h : Pipe p L g v) (hsc : v'.sc = v.sc) (hco : v'.co = v.co)
    (hu : v'.ukw = v.ukw) (hsu : v'.su = v.su) : Pipe p L g v' := by
  obtain ⟨i, hi, hc, hk, hs⟩ := h
  exact ⟨i, hi, by rw [hsc]; exact hc, by rw [hu]; exact hk,
    by rw [hsu, setup_congr hsc hco hu]; exact hs⟩

theorem inv_pgEnter {s : Site} {v : V} {k : Fin 2} (per : Per) (it : Fin 2)
    (h1 : v32 v.sc.grp ≤ p.batch) (h2 : v32 v.sc.gx ≤ p.batch) (h3 : CI p L g (perCls per) v) :
    Inv p L g (pgEnter p L g ⟨s, v, k⟩ per it) := by
  unfold pgEnter
  refine iteS_inv (fun _ => ?_) (fun hc => ?_)
  · exact inv_of h1 h2 (ci_frame h3 rfl rfl rfl rfl rfl rfl) (pg_triv (by intro _ _ h; cases h))
  · refine inv_of h1 h2 h3 ?_
    intro per' it' h
    cases h
    exact hc

theorem inv_afterTail (hb : p.batch < 2 ^ 22) (d : D) (h1 : v32 d.v.sc.grp ≤ p.batch)
    (h2 : v32 d.v.sc.gx ≤ p.batch) (hP : Pipe p L g d.v)
    (h56 : d.v.r56 = addi d.v.su.r28 (-2)) : Inv p L g (afterTail p L g d) := by
  unfold afterTail
  refine iteS_inv (fun _ => inv_passStart hb true _ h1 h2) (fun hc => ?_)
  refine inv_pgEnter .steady 0 h1 h2 ?_
  have hlt := ge_false hc
  have hw := warm_bounds d.v
  have h31 := pipe_r31_eq hP
  have hP' : Pipe p L g { d.v with rnd := warmRounds d.v } := pipe_frame hP rfl rfl rfl rfl
  exact ⟨hP', ⟨h56, by simp only at hlt ⊢; omega⟩, hw.1, hlt⟩

theorem inv_afterWarm (hb : p.batch < 2 ^ 22) (d : D) (h1 : v32 d.v.sc.grp ≤ p.batch)
    (h2 : v32 d.v.sc.gx ≤ p.batch) (hP : Pipe p L g d.v)
    (h56 : d.v.r56 = addi d.v.su.r28 (-2)) : Inv p L g (afterWarm p L g w d) := by
  unfold afterWarm
  refine iteS_inv (fun _ => inv_afterTail hb d h1 h2 hP h56) (fun hc => ?_)
  refine inv_of h1 h2 ⟨hP, h56, ?_⟩ (pg_triv (by intro _ _ h; cases h))
  simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
    Bool.and_eq_true] at hc
  have := hc.2.1
  rw [scmpi_s_gt (by norm_num) (by norm_num)] at this
  simp only [blocks, decide_eq_true_eq] at this
  omega

theorem inv_afterPrime (hb : p.batch < 2 ^ 22) (d : D) (h1 : v32 d.v.sc.grp ≤ p.batch)
    (h2 : v32 d.v.sc.gx ≤ p.batch) (hP : Pipe p L g d.v) : Inv p L g (afterPrime p L g w d) := by
  have hP' : ∀ v' : V, v'.sc = d.v.sc → v'.co = d.v.co → v'.ukw = d.v.ukw → v'.su = d.v.su →
      Pipe p L g v' := fun _ a b c e => pipe_frame hP a b c e
  unfold afterPrime
  refine iteS_inv (fun _ => inv_afterWarm hb _ h1 h2 (hP' _ rfl rfl rfl rfl) rfl) (fun hc => ?_)
  refine inv_pgEnter .warm 0 h1 h2 ⟨hP' _ rfl rfl rfl rfl, ⟨rfl, ?_⟩, ?_, ?_⟩
  · rw [scmpi_s_lt (by norm_num) (by norm_num)] at hc
    simp only [blocks, decide_eq_false_iff_not, not_lt] at hc
    exact hc
  · show 0 ≤ toSigned 32 (i32 0)
    decide
  · rw [scmpi_s_lt (by norm_num) (by norm_num)] at hc
    simp only [blocks, decide_eq_false_iff_not, not_lt] at hc
    have hw := warm_bounds d.v
    have h31 := pipe_r31_eq hP
    show toSigned 32 (i32 0) < toSigned 32 (warmRounds d.v)
    rw [show toSigned 32 (i32 0) = 0 by decide]
    omega

theorem r32_eq_of_toSigned {x y : BitVec 64} (h : toSigned 32 x = toSigned 32 y) :
    r32 x = r32 y := by
  have hx := toSigned32_spec x
  have hy := toSigned32_spec y
  rw [r32_eq x, r32_eq y]
  congr 1
  simp only [v32]
  omega

theorem inv_warmEnd (hb : p.batch < 2 ^ 22) (d : D) (h1 : v32 d.v.sc.grp ≤ p.batch)
    (h2 : v32 d.v.sc.gx ≤ p.batch) (hW : CI p L g .warm d.v) :
    Inv p L g (warmEnd p L g w d) := by
  obtain ⟨hP, hQ, hr0, hrw⟩ := hW
  have hw := warm_bounds d.v
  unfold warmEnd
  refine iteS_inv (fun hc => ?_) (fun _ => ?_)
  · have ha : toSigned 32 (addi d.v.rnd 1) = toSigned 32 d.v.rnd + 1 :=
      toSigned_addi _ _ (by omega) (by omega)
    have hne : toSigned 32 (addi d.v.rnd 1) ≠ toSigned 32 (warmRounds d.v) := by
      intro h
      have := r32_eq_of_toSigned h
      simp only [scmp, PTX.compare, this, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true] at hc
    refine inv_pgEnter .warm 0 h1 h2 ⟨pipe_frame hP rfl rfl rfl rfl, hQ, ?_, ?_⟩
    · show 0 ≤ toSigned 32 (addi d.v.rnd 1)
      omega
    · show toSigned 32 (addi d.v.rnd 1) < toSigned 32 (warmRounds d.v)
      omega
  · exact inv_afterWarm hb _ h1 h2 (pipe_frame hP rfl rfl rfl rfl) hQ.1

theorem inv_steadyEnd (hb : p.batch < 2 ^ 22) (d : D) (h1 : v32 d.v.sc.grp ≤ p.batch)
    (h2 : v32 d.v.sc.gx ≤ p.batch) (hS : CI p L g .steady d.v) :
    Inv p L g (steadyEnd p L g d) := by
  obtain ⟨hP, hQ, hr0, hrs⟩ := hS
  have hs := toSigned32_spec d.v.su.r31
  unfold steadyEnd
  refine iteS_inv (fun hc => ?_) (fun _ => inv_passStart hb true _ h1 h2)
  have ha : toSigned 32 (addi d.v.rnd 1) = toSigned 32 d.v.rnd + 1 :=
    toSigned_addi _ _ (by omega) (by omega)
  have hlt := lt_true hc
  refine inv_pgEnter .steady 0 h1 h2 ⟨pipe_frame hP rfl rfl rfl rfl, hQ, ?_, hlt⟩
  show 0 ≤ toSigned 32 (addi d.v.rnd 1)
  omega

theorem inv_groupEnd (hb : p.batch < 2 ^ 22) {s : Site} {v : V} {k : Fin 2} (t : Fin 7)
    (hI : Inv p L g ⟨s, v, k⟩) (hc : cls s = tCls t) :
    Inv p L g (groupEnd p L g ⟨s, v, k⟩ t) := by
  have hpg : ∀ s' : Site, (∀ per it, s' ≠ .pgLd per it) → ∀ v' : V, PG p L g s' v' :=
    fun _ h _ => pg_triv h
  fin_cases t
  · exact keep hI (by rw [hc]; rfl) rfl rfl rfl rfl rfl rfl (hpg _ (by intro _ _ h; cases h) _)
  · exact keep hI (by rw [hc]; rfl) rfl rfl rfl rfl rfl rfl (hpg _ (by intro _ _ h; cases h) _)
  · exact keep hI (by rw [hc]; rfl) rfl rfl rfl rfl rfl rfl (hpg _ (by intro _ _ h; cases h) _)
  · exact keep hI (by rw [hc]; rfl) rfl rfl rfl rfl rfl rfl (hpg _ (by intro _ _ h; cases h) _)
  · exact keep hI (by rw [hc]; rfl) rfl rfl rfl rfl rfl rfl (hpg _ (by intro _ _ h; cases h) _)
  · exact keep hI (by rw [hc]; rfl) rfl rfl rfl rfl rfl rfl (hpg _ (by intro _ _ h; cases h) _)
  · obtain ⟨h1, h2, h3, -⟩ := hI
    simp only at h3
    rw [hc] at h3
    exact inv_afterTail hb ⟨s, v, k⟩ h1 h2 h3.1 h3.2.1

/-! ## The steps -/

set_option hygiene false in
/-- Close the steps of a site whose successors keep the phase and its fields, leave for a site
without phase facts, or stay. -/
local macro "kc" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨_, rfl⟩ := Thread.LdRank.word32_some hn; clear hn)
    | (simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, reduceCtorEq] at hn)
    | split at hn
    | (cases hn; done)
    | split);
  all_goals first
    | (cases hn; done)
    | (subst hn; exact keep hI rfl rfl rfl rfl rfl rfl rfl (pg_triv (by intro _ _ h; cases h)))
    | (subst hn; exact to_other rfl hI.1 hI.2.1)
    | (subst hn; exact hI)
    | exact keep hI rfl rfl rfl rfl rfl rfl rfl (pg_triv (by intro _ _ h; cases h))
    | exact to_other rfl hI.1 hI.2.1))

theorem step_word {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event} {c : Epilogue.Scan}
    (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .word c)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  subst hs; unfold succ at hn; dsimp only at hn; kc

theorem step_down {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event} {c : Epilogue.Scan}
    (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .down c)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  subst hs; unfold succ at hn; dsimp only at hn; kc

theorem step_up {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event} {c : Epilogue.Scan}
    {j : Fin 5} (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .up c j)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  subst hs; unfold succ at hn; dsimp only at hn
  fin_cases j <;> (dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hn; kc)

theorem step_vote {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event} {l : Bool}
    (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .vote l)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  subst hs; unfold succ at hn; dsimp only at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    exact ite_inv (fun _ => to_other rfl hI.1 hI.2.1) (fun _ => to_other rfl hI.1 hI.2.1)
  · cases hn

theorem step_pre {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event} {l : Bool}
    (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .pre l)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  subst hs; unfold succ at hn; dsimp only at hn; kc

theorem step_total (hb : p.batch < 2 ^ 22) {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event}
    {c : Epilogue.Scan} (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .total c)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  subst hs; unfold succ at hn; dsimp only at hn
  split at hn
  · obtain ⟨x, rfl⟩ := Thread.LdRank.word32_some hn
    exact inv_afterTotal hb c _ hI.1 hI.2.1
  · cases hn

theorem step_tiles (hb : p.batch < 2 ^ 22) {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event}
    {l : Bool} (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .tiles l)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  subst hs; unfold succ at hn; dsimp only at hn
  split at hn
  · split at hn
    · cases l
      · simp only [Bool.false_eq_true, ↓reduceIte] at hn
        rcases ho : afterTiles p L g _ _ with _ | d0
        · rw [ho] at hn; cases hn
        · rw [ho, Option.map_some, Option.some.injEq, Option.some.injEq] at hn
          subst hn
          exact inv_afterTiles hb hI.1 hI.2.1 ho
      · simp only [↓reduceIte, Option.some.injEq] at hn
        subst hn
        exact to_other rfl hI.1 hI.2.1
    · cases hn
  · cases hn

theorem step_q {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event}
    (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .q0 ∨ s = .q1)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  rcases hs with rfl | rfl <;> unfold succ at hn <;> dsimp only at hn <;>
  · split at hn
    · split at hn
      · obtain ⟨x, rfl⟩ := Thread.LdRank.word32_some hn
        exact inv_of hI.1 hI.2.1 hI.2.2.1 (pg_triv (by intro _ _ h; cases h))
      · cases hn
    · cases hn

theorem step_pipe {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event}
    (hI : Inv p L g ⟨s, v, k⟩)
    (hs : (∃ per it, s = .pgLd per it ∨ s = .pgSt per it) ∨
      (∃ per b, s = .slot per b ∨ s = .commit per b) ∨
      (∃ per b it, s = .ptP per b it ∨ s = .ptR per b it ∨ s = .ptS per b it) ∨
      (∃ per b h, s = .lw per b h) ∨ (∃ per b i, s = .xl per b i ∨ s = .xh per b i) ∨
      (∃ per b i c, s = .cp per b i c))
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  rcases hs with ⟨per, it, rfl | rfl⟩ | ⟨per, b, rfl | rfl⟩ | ⟨per, b, it, rfl | rfl | rfl⟩ |
    ⟨per, b, h, rfl⟩ | ⟨per, b, i, rfl | rfl⟩ | ⟨per, b, i, c, rfl⟩ <;>
    unfold succ at hn <;> dsimp only [pkStart] at hn <;> kc

theorem step_rwSt {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event} {per : Per} {it : Fin 2}
    (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .rwSt per it)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  subst hs; unfold succ at hn; dsimp only at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    exact inv_pgEnter per 1 hI.1 hI.2.1 hI.2.2.1
  · kc

theorem step_arrive (hb : p.batch < 2 ^ 22) {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event}
    {per : Per} {b : Bool} (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .arrive per b)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  subst hs; unfold succ at hn; dsimp only at hn
  simp only [Option.some.injEq] at hn
  subst hn
  obtain ⟨h1, h2, h3, -⟩ := hI
  have hpg : ∀ s' : Site, (∀ per it, s' ≠ .pgLd per it) → ∀ v' : V, PG p L g s' v' :=
    fun _ h _ => pg_triv h
  cases per <;> cases b <;> dsimp only [afterArrive]
  · exact ite_inv (fun _ => inv_of h1 h2 (ci_frame h3 rfl rfl rfl rfl rfl rfl)
      (hpg _ (by intro _ _ h; cases h) _))
      (fun _ => inv_of h1 h2 (ci_frame h3 rfl rfl rfl rfl rfl rfl)
      (hpg _ (by intro _ _ h; cases h) _))
  · exact inv_afterPrime hb _ h1 h2 h3
  · exact ite_inv (fun _ => inv_of h1 h2 h3 (hpg _ (by intro _ _ h; cases h) _))
      (fun _ => inv_of h1 h2 h3 (hpg _ (by intro _ _ h; cases h) _))
  · exact inv_warmEnd hb _ h1 h2 h3
  · exact inv_of h1 h2 h3 (hpg _ (by intro _ _ h; cases h) _)
  · exact inv_steadyEnd hb _ h1 h2 h3

theorem step_tma (hb : p.batch < 2 ^ 22) {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event}
    {t : Fin 7} (hI : Inv p L g ⟨s, v, k⟩)
    (hs : s = .tw t ∨ (∃ i, s = .te t i) ∨ s = .ta t ∨ ∃ c, s = .tc t c)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  have hpg : ∀ s' : Site, (∀ per it, s' ≠ .pgLd per it) → ∀ v' : V, PG p L g s' v' :=
    fun _ h _ => pg_triv h
  rcases hs with rfl | ⟨i, rfl⟩ | rfl | ⟨c, rfl⟩
  · unfold succ at hn; dsimp only at hn; kc
  · unfold succ at hn; dsimp only at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split
      · fin_cases i <;> dsimp only [teElected] <;>
          first
          | exact keep hI rfl rfl rfl rfl rfl rfl rfl (hpg _ (by intro _ _ h; cases h) _)
          | (split <;> exact keep hI rfl rfl rfl rfl rfl rfl rfl
              (hpg _ (by intro _ _ h; cases h) _))
      · fin_cases i <;> dsimp only [teNext]
        · exact keep hI rfl rfl rfl rfl rfl rfl rfl (hpg _ (by intro _ _ h; cases h) _)
        · exact keep hI rfl rfl rfl rfl rfl rfl rfl (hpg _ (by intro _ _ h; cases h) _)
        · split
          · exact inv_groupEnd hb t (keep hI rfl rfl rfl rfl rfl rfl rfl
              (hpg _ (by intro _ _ h; cases h) _)) rfl
          · exact inv_groupEnd hb t hI rfl
    · cases hn
  · unfold succ at hn; dsimp only at hn; kc
  · unfold succ at hn; dsimp only at hn
    split at hn
    · kc
    · simp only [Option.some.injEq] at hn
      subst hn
      exact inv_groupEnd hb t hI rfl

theorem step_drain {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event}
    (hI : Inv p L g ⟨s, v, k⟩)
    (hs : (∃ j, s = .dw j) ∨ s = .dq ∨ s = .de ∨ s = .da ∨ s = .exit)
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  rcases hs with ⟨j, rfl⟩ | rfl | rfl | rfl | rfl <;> unfold succ at hn <;>
    dsimp only [toExit, dwNext, D.ite] at hn <;> kc

theorem step_uk {s : Site} {v : V} {k : Fin 2} {d' : D} {e : Event}
    (hI : Inv p L g ⟨s, v, k⟩) (hs : s = .uk)
    (hU : ∀ a bs, e.kind = .rd a bs →
      rebuild 3 bs = .ok (.bits 32 (W (p.kLength (v32 (chosen v.sc))))))
    (hn : succ p L g w ⟨s, v, k⟩ e = some (some d')) : Inv p L g d' := by
  subst hs; unfold succ at hn; dsimp only at hn
  obtain ⟨h1, h2, h3, -⟩ := hI
  split at hn
  · rename_i a bs hk
    rw [hU a bs hk] at hn
    simp only [word32, Option.some.injEq] at hn
    subst hn
    exact inv_pgEnter .prime 0 h1 h2
      ⟨v32 (chosen v.sc), h3, rfl, rfl, (setup_congr rfl rfl rfl).symm⟩
  · cases hn

/-- **Every step of a loader warp keeps the invariant** (the used-K read returns the chosen
request's used-K length, `hU`). -/
theorem step (hb : p.batch < 2 ^ 22) {d d' : D} {e : Event} (hI : Inv p L g d)
    (hU : d.site = .uk → ∀ a bs, e.kind = .rd a bs →
      rebuild 3 bs = .ok (.bits 32 (W (p.kLength (v32 (chosen d.v.sc))))))
    (hn : succ p L g w d e = some (some d')) : Inv p L g d' := by
  obtain ⟨s, v, k⟩ := d
  cases s with
  | setmax =>
    unfold succ at hn
    simp only [Option.some.injEq] at hn
    subst hn
    exact inv_passStart hb false _ hI.1 hI.2.1
  | word c => exact step_word hI rfl hn
  | down c => exact step_down hI rfl hn
  | up c j => exact step_up hI rfl hn
  | total c => exact step_total hb hI rfl hn
  | vote l => exact step_vote hI rfl hn
  | pre l => exact step_pre hI rfl hn
  | tiles l => exact step_tiles hb hI rfl hn
  | q0 => exact step_q hI (.inl rfl) hn
  | q1 => exact step_q hI (.inr rfl) hn
  | uk => exact step_uk hI rfl (hU rfl) hn
  | pgLd per it => exact step_pipe hI (.inl ⟨per, it, .inl rfl⟩) hn
  | pgSt per it => exact step_pipe hI (.inl ⟨per, it, .inr rfl⟩) hn
  | rwSt per it => exact step_rwSt hI rfl hn
  | slot per b => exact step_pipe hI (.inr (.inl ⟨per, b, .inl rfl⟩)) hn
  | ptP per b it => exact step_pipe hI (.inr (.inr (.inl ⟨per, b, it, .inl rfl⟩))) hn
  | ptR per b it => exact step_pipe hI (.inr (.inr (.inl ⟨per, b, it, .inr (.inl rfl)⟩))) hn
  | ptS per b it => exact step_pipe hI (.inr (.inr (.inl ⟨per, b, it, .inr (.inr rfl)⟩))) hn
  | lw per b h => exact step_pipe hI (.inr (.inr (.inr (.inl ⟨per, b, h, rfl⟩)))) hn
  | xl per b i => exact step_pipe hI (.inr (.inr (.inr (.inr (.inl ⟨per, b, i, .inl rfl⟩))))) hn
  | xh per b i => exact step_pipe hI (.inr (.inr (.inr (.inr (.inl ⟨per, b, i, .inr rfl⟩))))) hn
  | cp per b i c => exact step_pipe hI (.inr (.inr (.inr (.inr (.inr ⟨per, b, i, c, rfl⟩))))) hn
  | commit per b => exact step_pipe hI (.inr (.inl ⟨per, b, .inr rfl⟩)) hn
  | arrive per b => exact step_arrive hb hI rfl hn
  | tw t => exact step_tma hb hI (.inl rfl) hn
  | te t i => exact step_tma hb hI (.inr (.inl ⟨i, rfl⟩)) hn
  | ta t => exact step_tma hb hI (.inr (.inr (.inl rfl))) hn
  | tc t c => exact step_tma hb hI (.inr (.inr (.inr ⟨c, rfl⟩))) hn
  | dw j => exact step_drain hI (.inl ⟨j, rfl⟩) hn
  | dq => exact step_drain hI (.inr (.inl rfl)) hn
  | de => exact step_drain hI (.inr (.inr (.inl rfl))) hn
  | da => exact step_drain hI (.inr (.inr (.inr (.inl rfl)))) hn
  | exit => exact step_drain hI (.inr (.inr (.inr (.inr rfl)))) hn

theorem inv_init : Inv p L g (D.mk' .setmax {} : D) :=
  to_other rfl (by show 0 % 2 ^ 32 ≤ p.batch; omega) (by show 0 % 2 ^ 32 ≤ p.batch; omega)

/-! ## The read addresses -/

theorem cuQ_room (hp : Pre p L m) : p.cuQBase + 4 * (p.batch + 1) ≤ 2 ^ 64 :=
  hp.ranges ⟨p.cuQBase, 4 * (p.batch + 1)⟩ (by simp [Params.inputRegions])

theorem usedK_room (hp : Pre p L m) : p.usedKBase + 4 * p.batch ≤ 2 ^ 64 :=
  hp.ranges ⟨p.usedKBase, 4 * p.batch⟩ (by simp [Params.inputRegions])

theorem page_room (hp : Pre p L m) :
    p.pageTableBase + 4 * p.batch * p.pageTableStride ≤ 2 ^ 64 :=
  hp.ranges ⟨p.pageTableBase, 4 * p.batch * p.pageTableStride⟩ (by simp [Params.inputRegions])

theorem batch_small (hp : Pre p L m) : p.batch < 2 ^ 22 := by
  have := hp.shape; omega

/-- The address of word `i` of an array (unsigned index). -/
theorem addrU_toNat {base i : Nat} (x : BitVec 64) (hx : v32 x = i) (h : base + 4 * i < 2 ^ 64) :
    (truncBits 64 (vbits (addrU base x))).toNat = base + 4 * i := by
  have h4 : (i32 4).toNat = 4 := by decide
  simp only [vbits, h4, Thread.r32_toNat, hx]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

/-- The address of word `i` of an array (signed index). -/
theorem addrS_toNat {base i : Nat} (x : BitVec 64) (hx : v32 x = i) (hi : i < 2 ^ 31)
    (h : base + 4 * i < 2 ^ 64) : (vbits (addrS base x)).toNat = base + 4 * i := by
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  have hs : toSigned 32 (r32 x) = i := by
    rw [Math.toSigned_r32, toSigned_v32 (by omega), hx]
  simp only [vbits, hs, h4]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-! ## The page-table rows -/

theorem toNat_add32_le (x y : BitVec 64) : (add32 x y).toNat ≤ v32 x + v32 y := by
  have h := v32_add32 x y
  have : (add32 x y).toNat < 2 ^ 32 := by
    simp only [add32, truncBits, BitVec.toNat_ofNat]; omega
  simp only [v32] at h ⊢
  omega

theorem toNat_add32_lt (x y : BitVec 64) : (add32 x y).toNat < 2 ^ 32 := by
  simp only [add32, truncBits, BitVec.toNat_ofNat]; omega

theorem toNat_or32_le (x y : BitVec 64) : (or32 x y).toNat ≤ v32 x + v32 y := by
  simp only [or32, BitVec.toNat_or, Thread.r32_toNat]
  have := nat_or_add_and (v32 x) (v32 y)
  omega

theorem toNat_andi_le (x : BitVec 64) (n : Int) : (andi x n).toNat ≤ (i32 n).toNat := by
  simp only [andi, BitVec.toNat_and]
  exact Nat.and_le_right

theorem v32_le_toNat (x : BitVec 64) : v32 x ≤ x.toNat := Nat.mod_le _ _

theorem toNat_shl7 (x : BitVec 64) : (shl x 7).toNat ≤ v32 x * 128 := by
  show (if (i32 7).toNat ≥ 32 then 0 else truncBits 32 (r32 x <<< (i32 7).toNat)).toNat ≤ _
  rw [show (i32 7).toNat = 7 by decide, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h2 : v32 x = x.toNat % 2 ^ 32 := rfl
  omega

theorem it_le (it : Fin 2) : v32 (shl (i32 (it.val : Int)) 6) ≤ 64 := by
  fin_cases it <;> decide

/-- The lane's row bits (`(tid >> 3) & 7` and `(tid << 3) & 56`). -/
theorem lane_bits (L : Launch) (g : Nat) :
    v32 (andi (shru (tidW L g) 3) 7) ≤ 7 ∧ v32 (andi (shl (tidW L g) 3) 56) ≤ 56 := by
  have h1 := toNat_andi_le (shru (tidW L g) 3) 7
  have h2 := toNat_andi_le (shl (tidW L g) 3) 56
  have h3 := v32_le_toNat (andi (shru (tidW L g) 3) 7)
  have h4 := v32_le_toNat (andi (shl (tidW L g) 3) 56)
  rw [show (i32 7).toNat = 7 by decide] at h1
  rw [show (i32 56).toNat = 56 by decide] at h2
  omega

theorem v32_toNat_of_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) : v32 x = x.toNat :=
  Nat.mod_eq_of_lt h

/-- **The first block's rows** are at most the used length plus a block. -/
theorem row_prime (v : V) {K : Nat} (hP : v.su = setup p L g v) (hu : v.ukw = W K)
    (hK : K + 256 < 2 ^ 31) (it : Fin 2) : (row0 p L g v .prime it).toNat ≤ K + 127 := by
  have hB := r28_le (p := p) (L := L) (g := g) v hu (by omega)
  rw [← hP] at hB
  have h35 : v.su.r35 = or32 (add32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (sel (scmpi .gt .s v.su.r28 0) (shl (addi v.su.r28 (-1)) 7) (i32 0)) := by
    rw [hP]; simp only [setup]
  have hr : v32 (sel (scmpi .gt .s v.su.r28 0) (shl (addi v.su.r28 (-1)) 7) (i32 0)) ≤
      128 * (K / 128) := by
    rw [scmpi_s_gt (by norm_num) (by norm_num)]
    by_cases hc : (0 : Int) < toSigned 32 v.su.r28
    · simp only [hc, decide_true, sel, ↓reduceIte]
      have h1 := toSigned_addi v.su.r28 (-1) (by omega) (by omega)
      have h2 := v32_of_toSigned (x := addi v.su.r28 (-1)) (by omega)
      have h3 := toNat_shl7 (addi v.su.r28 (-1))
      have h4 := v32_le_toNat (shl (addi v.su.r28 (-1)) 7)
      have : v32 (addi v.su.r28 (-1)) ≤ K / 128 := by omega
      omega
    · simp only [hc, decide_false, sel, Bool.false_eq_true, ↓reduceIte]
      rw [show v32 (i32 0) = 0 by decide]
      omega
  have hl := lane_bits L g
  have ha := toNat_add32_le (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56)
  have ha' := v32_le_toNat (add32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
  have ho := toNat_or32_le (add32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
    (sel (scmpi .gt .s v.su.r28 0) (shl (addi v.su.r28 (-1)) 7) (i32 0))
  have ho' := v32_le_toNat (or32 (add32 (andi (shru (tidW L g) 3) 7)
    (andi (shl (tidW L g) 3) 56)) (sel (scmpi .gt .s v.su.r28 0) (shl (addi v.su.r28 (-1)) 7)
      (i32 0)))
  have hit := it_le it
  have hf := toNat_add32_le v.su.r35 (shl (i32 (it.val : Int)) 6)
  have hf' := v32_le_toNat v.su.r35
  show (add32 v.su.r35 (shl (i32 (it.val : Int)) 6)).toNat ≤ K + 127
  rw [h35] at hf hf' ⊢
  omega

/-- The later blocks' block offset (`%r56 - rnd`): at most the used length's blocks less one. -/
theorem off_le {v : V} {K : Nat} (hB : toSigned 32 v.su.r28 ≤ K / 128 + 1)
    (hQ : Post v) (hr0 : 0 ≤ toSigned 32 v.rnd)
    (hr : toSigned 32 v.rnd ≤ toSigned 32 v.su.r28 - 2) :
    v32 (sub32 v.r56 v.rnd) * 128 + 128 ≤ K := by
  obtain ⟨h56, h2⟩ := hQ
  have hs := toSigned32_spec v.su.r28
  have h1 : toSigned 32 v.r56 = toSigned 32 v.su.r28 - 2 := by
    rw [h56]; exact toSigned_addi _ _ (by omega) (by omega)
  have h3 : toSigned 32 (sub32 v.r56 v.rnd) = toSigned 32 v.su.r28 - 2 - toSigned 32 v.rnd := by
    rw [toSigned_sub32 _ _ (by omega) (by omega), h1]
  have h4 := v32_of_toSigned (x := sub32 v.r56 v.rnd) (by omega)
  have : (K : Int) / 128 * 128 ≤ K := Int.ediv_mul_le _ (by norm_num)
  omega

/-- **A later block's rows** are below the used length. -/
theorem row_later (v : V) {K : Nat} (per : Per) (hper : per ≠ .prime) (it : Fin 2)
    (hoff : v32 (sub32 v.r56 v.rnd) * 128 + 128 ≤ K) : (row0 p L g v per it).toNat ≤ K + 63 := by
  have hl := lane_bits L g
  have hs := toNat_shl7 (sub32 v.r56 v.rnd)
  have hs' := v32_le_toNat (shl (sub32 v.r56 v.rnd) 7)
  have hit := it_le it
  have hA := toNat_or32_le (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56)
  have hA' := v32_le_toNat (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
  cases per
  · exact absurd rfl hper
  · show (add32 (add32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (shl (sub32 v.r56 v.rnd) 7)) (shl (i32 (it.val : Int)) 6)).toNat ≤ K + 63
    have h1 := toNat_add32_le (add32 (or32 (andi (shru (tidW L g) 3) 7)
      (andi (shl (tidW L g) 3) 56)) (shl (sub32 v.r56 v.rnd) 7)) (shl (i32 (it.val : Int)) 6)
    have h2 := toNat_add32_le (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (shl (sub32 v.r56 v.rnd) 7)
    have h2' := v32_le_toNat (add32 (or32 (andi (shru (tidW L g) 3) 7)
      (andi (shl (tidW L g) 3) 56)) (shl (sub32 v.r56 v.rnd) 7))
    omega
  · show (add32 (or32 (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (shl (sub32 v.r56 v.rnd) 7)) (shl (i32 (it.val : Int)) 6)).toNat ≤ K + 63
    have h1 := toNat_add32_le (or32 (or32 (andi (shru (tidW L g) 3) 7)
      (andi (shl (tidW L g) 3) 56)) (shl (sub32 v.r56 v.rnd) 7)) (shl (i32 (it.val : Int)) 6)
    have h2 := toNat_or32_le (or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56))
      (shl (sub32 v.r56 v.rnd) 7)
    have h2' := v32_le_toNat (or32 (or32 (andi (shru (tidW L g) 3) 7)
      (andi (shl (tidW L g) 3) 56)) (shl (sub32 v.r56 v.rnd) 7))
    omega

/-! ## The page-table word -/

theorem hiWord_zero {y : BitVec 64} (hy : y.toNat < 2 ^ 32) : hiWord y = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [hiWord, truncBits, BitVec.toNat_ofNat]
  rw [Nat.div_eq_of_lt (show y.toNat < 4294967296 by omega)]
  rfl

theorem shrur_i32 (x : BitVec 64) {n : Nat} (hn : (r32 (i32 (n : Int))).toNat = n) (h : n < 32) :
    (shrur x (i32 (n : Int))).toNat = (r32 x).toNat / 2 ^ n := by
  simp only [shrur]
  rw [hn, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

theorem r32_lt {x : BitVec 64} (h : x.toNat < 2 ^ 32) : r32 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [r32, truncBits, BitVec.toNat_ofNat]
  omega

theorem mul64_W {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a * b < 2 ^ 64) :
    mul64 (W a) (W b) = W (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [mul64, r64, truncBits, BitVec.toNat_ofNat, BitVec.toNat_mul, W,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

theorem truncBits64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

/-- **The page index of a row below `2 ^ 31` is the row divided by 16.** -/
theorem pgIdx_eq {x : BitVec 64} (h : x.toNat < 2 ^ 31) : pgIdx x = W (x.toNat / 16) := by
  have hxW : x = W x.toNat := eq_W x
  have hx : r32 x = x := r32_lt (by omega)
  have hz : zext x = W x.toNat := by
    show truncBits 64 (r32 x) = _
    rw [truncBits64, hx]
    exact hxW
  have hm : mul64 (BitVec.ofNat 64 1) (zext x) = W x.toNat := by
    rw [hz, show BitVec.ofNat 64 1 = W 1 from rfl, mul64_W (by decide) (by omega) (by omega),
      Nat.one_mul]
  have hm' : (mul64 (BitVec.ofNat 64 1) (zext x)).toNat < 2 ^ 32 := by
    rw [hm, toNat_W (by omega)]; omega
  rw [pgIdx]
  rw [hiWord_zero hm']
  have hs : sub32 x 0 = x := by
    rw [hxW, show (0 : BitVec 64) = W 0 from rfl, sub32_W (by omega) (by omega), Nat.sub_zero]
  rw [hs]
  have h1 := shrur_i32 x (n := 1) (by decide) (by decide)
  rw [show ((1 : Nat) : Int) = 1 from rfl, hx] at h1
  have h1' : (shrur x (i32 1)).toNat < 2 ^ 32 := by rw [h1]; omega
  have ha : add32 (shrur x (i32 1)) 0 = shrur x (i32 1) := by
    rw [eq_W (shrur x (i32 1)), show (0 : BitVec 64) = W 0 from rfl, add32_W (by omega),
      Nat.add_zero]
  rw [ha]
  apply BitVec.eq_of_toNat_eq
  have h3 := shrur_i32 (shrur x (i32 1)) (n := 3) (by decide) (by decide)
  rw [show ((3 : Nat) : Int) = 3 from rfl, r32_lt h1', h1] at h3
  rw [h3, W, BitVec.toNat_ofNat]
  omega

theorem wide4_W {q : Nat} (h : q < 2 ^ 29) : wide4 (W q) = W (4 * q) := by
  have h1 : toSigned 32 (r32 (W q)) = q := by rw [r32_W (by omega)]; exact toSigned_W (by omega)
  have h4 : toSigned 32 (i32 4) = 4 := by decide
  simp only [wide4, mulWide, h1, h4]
  apply BitVec.eq_of_toNat_eq
  simp only [beq_self_eq_true, ↓reduceIte, truncBits, BitVec.toNat_ofNat, W]
  rw [show (q : Int) * 4 = ((4 * q : Nat) : Int) by push_cast; ring, BitVec.ofInt_natCast]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The page-table word's address.** -/
theorem ptAddr_toNat {B S i q : Nat} (hi : i < 2 ^ 31) (hq : q < 2 ^ 29) (hS : S < 2 ^ 64)
    (hfit : B + 4 * (S * i + q) < 2 ^ 64) :
    (add64 (add64 (BitVec.ofNat 64 B) (shl64 (mul64 (BitVec.ofNat 64 S) (sext (W i))) 2))
      (wide4 (W q))).toNat = B + 4 * (S * i + q) := by
  have hSi : S * i < 2 ^ 64 := by omega
  rw [sext_W hi, wide4_W hq, show BitVec.ofNat 64 S = W S from rfl,
    mul64_W hS (by omega) hSi, shl64_2_W, show BitVec.ofNat 64 B = W B from rfl, add64_W,
    add64_W, toNat_W (by omega)]
  ring

/-! ## The reads -/

theorem sext_eq (x : BitVec 64) : sext x = sext (W (v32 x)) := by
  simp only [sext, r32_eq x, r32_W (Thread.v32_lt x)]

theorem toNat_add4 {x : BitVec 64} (h : x.toNat + 4 < 2 ^ 64) :
    (x + BitVec.ofInt 64 4).toNat = x.toNat + 4 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

/-- **A page-table read at a pipeline state is of a page-table word of the chosen request.** -/
theorem page_word (hp : Pre p L m) {v : V} {per : Per} {it : Fin 2} (hP : Pipe p L g v)
    (hrow : ∀ K, v.ukw = W K → K + 256 < 2 ^ 31 → (row0 p L g v per it).toNat ≤ K + 127)
    (hc : rowCond p L g v per it = false) :
    InWord p (wordAcc (add64 (if per = .prime then v.su.rd11 else ptRow p v)
      (wide4 (pgIdx (row0 p L g v per it)))).toNat) := by
  obtain ⟨i, hi, hch, hu, hsu⟩ := hP
  have hK : p.kLength i + 256 < 2 ^ 31 := (hp.lengths i hi).2.2
  have hr := hrow _ hu hK
  have hlt : (row0 p L g v per it).toNat < p.kLength i := by
    have h1 : toSigned 32 (row0 p L g v per it) < toSigned 32 v.ukw := by
      cases per
      · exact ge_false hc
      · simp only [rowCond, reduceCtorEq, ↓reduceIte, geW_eq] at hc; exact ge_false hc
      · simp only [rowCond, reduceCtorEq, ↓reduceIte, geW_eq] at hc; exact ge_false hc
    rw [hu, toSigned_W (by omega), toSigned_v32 (by rw [v32_toNat_of_lt (by omega)]; omega),
      v32_toNat_of_lt (by omega)] at h1
    omega
  have hst := (hp.pageTable i hi).1
  have hroom := page_room hp
  have hb1 : 1 ≤ p.batch := hp.shape.1
  have hbs := batch_small hp
  have h4b : 4 * p.batch * p.pageTableStride = 4 * (p.batch * p.pageTableStride) :=
    Nat.mul_assoc _ _ _
  have hS1 : p.pageTableStride ≤ p.batch * p.pageTableStride :=
    Nat.le_mul_of_pos_left _ hb1
  set S := p.pageTableStride
  set q := (row0 p L g v per it).toNat / 16
  have hq : q < (p.kLength i + 15) / 16 := by omega
  have hqS : q < S := by omega
  have hSb : S ≤ p.batch * S := Nat.le_mul_of_pos_left S hb1
  have hfit : S * i + q < p.batch * S := by
    have : S * (i + 1) ≤ S * p.batch := Nat.mul_le_mul_left S hi
    rw [Nat.mul_comm p.batch S]
    rw [Nat.mul_succ] at this
    omega
  have hbase : (if per = .prime then v.su.rd11 else ptRow p v) =
      add64 (BitVec.ofNat 64 p.pageTableBase)
        (shl64 (mul64 (BitVec.ofNat 64 S) (sext (W i))) 2) := by
    have h1 : v.su.rd11 = ptRow p v := by rw [hsu]; simp only [setup]
    rw [show ptRow p v = add64 (BitVec.ofNat 64 p.pageTableBase)
      (shl64 (mul64 (BitVec.ofNat 64 S) (sext (chosen v.sc))) 2) from rfl, sext_eq, hch] at h1
    split
    · exact h1
    · rw [show ptRow p v = add64 (BitVec.ofNat 64 p.pageTableBase)
        (shl64 (mul64 (BitVec.ofNat 64 S) (sext (chosen v.sc))) 2) from rfl, sext_eq, hch]
  have ha := ptAddr_toNat (B := p.pageTableBase) (S := S) (i := i) (q := q) (by omega) (by omega)
    (by omega) (by omega)
  rw [hbase, pgIdx_eq (by omega), ha]
  refine ⟨rfl, .inr (.inr ⟨i, hi, q, hq, ?_⟩)⟩
  simp only [wordAcc, globalLoc, Nat.mul_comm S i]
  rfl

/-- **A loader read of global memory at a state of the invariant is of an input word.** -/
theorem word_of_ev (hp : Pre p L m) {d : D} (hI : Inv p L g d) {pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (hev : Ev p L g w d ⟨pc, .rd a bs⟩)
    (hsp : a.loc.space = .global) : InWord p a := by
  have hb := batch_small hp
  have hcq := cuQ_room hp
  have huk := usedK_room hp
  obtain ⟨s, v, k⟩ := d
  obtain ⟨h1, h2, h3, h4⟩ := hI
  simp only at h1 h2 h3 h4
  have hl := lane_lt L g
  cases s with
  | word c =>
    simp only [Ev] at hev
    cases c <;> simp only at hev <;>
      rcases hev with ⟨bs', hk⟩ | ⟨f, hk⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk <;>
      obtain ⟨rfl, -⟩ := hk
    · have hc : laneOf L g ≤ p.batch := h3
      refine ⟨rfl, .inl ⟨laneOf L g, hc, ?_⟩⟩
      simp only [wordAcc, globalLoc]
      rw [addrU_toNat (laneW L g) (by rw [laneW_eq, v32_W (by omega)]) (by omega)]
    · have hc : v32 v.sc.grp + 31 + laneOf L g ≤ p.batch := h3
      refine ⟨rfl, .inl ⟨_, hc, ?_⟩⟩
      simp only [wordAcc, globalLoc]
      rw [truncBits64, addrS_toNat _ (v32_lane_small hb h1) (by omega) (by omega)]
    · have hc : laneOf L g ≤ p.batch := h3
      refine ⟨rfl, .inl ⟨laneOf L g, hc, ?_⟩⟩
      simp only [wordAcc, globalLoc]
      rw [addrU_toNat (laneW L g) (by rw [laneW_eq, v32_W (by omega)]) (by omega)]
    · have hc : v32 v.sc.grp + 31 + laneOf L g ≤ p.batch := h3
      refine ⟨rfl, .inl ⟨_, hc, ?_⟩⟩
      simp only [wordAcc, globalLoc]
      rw [truncBits64, addrS_toNat _ (v32_lane_small hb h1) (by omega) (by omega)]
  | q0 =>
    have hc : v32 (chosen v.sc) < p.batch := h3
    simp only [Ev] at hev
    rcases hev with ⟨bs', hk⟩ | ⟨f, hk⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk
    obtain ⟨rfl, -⟩ := hk
    refine ⟨rfl, .inl ⟨_, hc.le, ?_⟩⟩
    simp only [wordAcc, globalLoc]
    rw [addrS_toNat _ rfl (by omega) (by omega)]
  | q1 =>
    have hc : v32 (chosen v.sc) < p.batch := h3
    simp only [Ev] at hev
    rcases hev with ⟨bs', hk⟩ | ⟨f, hk⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk
    obtain ⟨rfl, -⟩ := hk
    refine ⟨rfl, .inl ⟨v32 (chosen v.sc) + 1, hc, ?_⟩⟩
    have ha := addrS_toNat (base := p.cuQBase) (chosen v.sc) rfl (by omega) (by omega)
    simp only [wordAcc, globalLoc]
    rw [toNat_add4 (by omega), ha]
    congr 1
  | uk =>
    have hc : v32 (chosen v.sc) < p.batch := h3
    simp only [Ev] at hev
    rcases hev with ⟨bs', hk⟩ | ⟨f, hk⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk
    obtain ⟨rfl, -⟩ := hk
    refine ⟨rfl, .inr (.inl ⟨_, hc, ?_⟩)⟩
    simp only [wordAcc, globalLoc]
    rw [addrS_toNat _ rfl (by omega) (by omega)]
  | pgLd per it =>
    simp only [Ev] at hev
    rcases hev with ⟨bs', hk⟩ | ⟨f, hk⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk
    obtain ⟨rfl, -⟩ := hk
    have hc := h4 per it rfl
    cases per
    · have hP : Pipe p L g v := h3
      exact page_word hp hP (fun K hu hK => row_prime v (pipe_su hP) hu hK it) hc
    · obtain ⟨hP, hQ, hr0, hrw⟩ : CI p L g .warm v := h3
      refine page_word hp hP (fun K hu hK => ?_) hc
      have hB := r28_le (p := p) (L := L) (g := g) v hu (by omega)
      rw [← (pipe_su hP)] at hB
      have hw := warm_bounds v
      have h31 := pipe_r31_eq hP
      have := row_later (p := p) (L := L) (g := g) v .warm (by decide) it
        (off_le hB hQ hr0 (by omega))
      omega
    · obtain ⟨hP, hQ, hr0, hrs⟩ : CI p L g .steady v := h3
      refine page_word hp hP (fun K hu hK => ?_) hc
      have hB := r28_le (p := p) (L := L) (g := g) v hu (by omega)
      rw [← (pipe_su hP)] at hB
      have h31 := pipe_r31_eq hP
      have := row_later (p := p) (L := L) (g := g) v .steady (by decide) it
        (off_le hB hQ hr0 (by omega))
      omega
  | ptP per b it =>
    simp only [Ev] at hev
    obtain ⟨bs', hk⟩ := hev
    simp only [Kind.rd.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    simp [lacc, Loc.at] at hsp
  | ptR per b it =>
    simp only [Ev] at hev
    obtain ⟨bs', hk⟩ := hev
    simp only [Kind.rd.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    simp [lacc, Loc.at] at hsp
  | lw per b h =>
    simp only [Ev] at hev
    obtain ⟨bs', hk⟩ := hev
    simp only [Kind.rd.injEq] at hk
    obtain ⟨rfl, -⟩ := hk
    simp [lacc, Loc.at] at hsp
  | _ => exfalso; simp [Ev] at hev

/-! ## The invariant along a trace -/

section Trace
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
include hp hX

/-- **The loader warps' states satisfy the invariant** (`Thread.lift`; the used-K read returns
the chosen request's launch word, `Local.usedKWords`). -/
theorem inv_at (b : Bool) : ∀ k d, k ≤ (X.tr g).length →
    Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.loader b, d⟩)) →
    Inv p L g d := by
  have hb := batch_small hp
  have huk := usedK_room hp
  refine Thread.lift (p := p) (X := X) (R := Thread.roleCtl p L) (g := g) (i := .loader b)
    (fun d _ => Inv p L g d) (fun _ _ _ _ _ _ => inv_init)
    (fun k d e d' hσ hI he hn => step hb hI ?_ hn)
  intro hs a bs hk
  have hub : ∀ f, e.kind ≠ .ub f := by rw [hk]; intro f h; cases h
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
  have hEv := Loader.shape hp hinv hat hc hf
  obtain ⟨s, v, kk⟩ := d
  simp only at hs
  subst hs
  have hq : v32 (chosen v.sc) < p.batch := hI.2.2.1
  simp only [Ev] at hEv
  obtain ⟨pc, kind⟩ := e
  simp only at hk
  subst hk
  rcases hEv with ⟨bs', hk'⟩ | ⟨f, hk'⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at hk'
  obtain ⟨rfl, -⟩ := hk'
  have ha := addrS_toNat (base := p.usedKBase) (chosen v.sc) rfl (by omega) (by omega)
  have he' : X.get (g, k) = some ⟨pc, .rd (wordAcc (p.usedKBase + 4 * v32 (chosen v.sc))) bs⟩ :=
    by rw [he, ← ha]
  exact Local.usedKWords hp hX g k pc _ bs hq he'

/-- **The loader warps' global reads are input words** (`Orders.Glob.LdWordReads`). -/
theorem ldWordReads (htr : Frame.Tracked (Thread.ctl p L) X) :
    ∀ {g k pc a bs}, g < L.threads → (Iface.warp L g = 14 ∨ Iface.warp L g = 15) →
      Iface.At X g k ⟨pc, .rd a bs⟩ → a.loc.space = .global → InWord p a := by
  intro g k pc a bs hg hw he hsp
  have hub : ∀ f, (⟨pc, .rd a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨b, hb⟩ : ∃ b, Iface.warp L g = wOf b := by
    rcases hw with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hq := TraceLoader.in_role hp hX htr hb he hub
    (TraceLoader.not_start rfl (by intros; simp) (by intros; simp) (by intros; simp) (by simp)
      (by simp))
  obtain ⟨-, d, hσ⟩ := hq
  have hk := (List.getElem?_eq_some_iff.mp he).1
  have hI := inv_at (g := g) hp hX b k d hk.le hσ
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := Thread.fires hp hX he hub hσ
  exact word_of_ev hp hI (Loader.shape hp hinv hat hc hf) hsp

end Trace

end
end PTX.Kernels.TmlFa4Fwd.Proof.Orders.GlobLd

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.Fence
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax (Site)

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A `fence.proxy` event. -/
@[expose] def isFP (e : Event) : Bool := match e.kind with | .fenceProxy .. => true | _ => false

theorem ev_bar {g : Nat} {d : Softmax.Control.D} {e : Event} (hw : warp L g < 8)
    (hev : Softmax.Control.Ev p L g d e)
    (h : Execution.isBarId (barSoft (softStage L g)) e = true) : ∃ b, d.site = .bsync b := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [Execution.isBarId, Bool.false_eq_true] at h
  rename_i id cnt md
  have hid : id = barSoft (softStage L g) := of_decide_eq_true h
  subst hid
  have hn := TraceSoft.nbW_eq hw
  have hs := TraceSoft.stg_eq hw
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; rw [hn] at hev; simp only [barSoft, statId, softStage] at hev; omega)
    | (exfalso; simp only [barSoft] at hev; omega)

theorem ev_poll {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e)
    (h : okPoll (Softmax.bl L g 320) e = true) : ∃ b, d.site = .wb b := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [okPoll, sourceWaitSuccess, Bool.false_eq_true] at h
  rename_i ml par ok acq sc
  cases ok <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at h
  subst h
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev
  all_goals first
    | exact ⟨_, rfl⟩
    | (exfalso; have := TraceSoft.bl_eq.mp hev.1; simp [Softmax.pollOff] at this)

theorem ev_fp {g : Nat} {d : Softmax.Control.D} {e : Event}
    (hev : Softmax.Control.Ev p L g d e) (h : isFP e = true) : ∃ b, d.site = .fence b := by
  obtain ⟨pc, kd⟩ := e
  cases kd <;> simp only [isFP, Bool.false_eq_true] at h
  rcases d with ⟨site, v, k, acc⟩
  cases site <;> simp [Softmax.Control.Ev, Softmax.rdOrUb, Softmax.tcLdOrUb] at hev
  all_goals exact ⟨_, rfl⟩

/-- The sites between a Bias poll and the stage barrier. -/
@[expose] def inB : Site → Bool
  | .bld _ _ | .fence _ | .bsync _ => true
  | _ => false

section Inv
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax

theorem scanExit_inB (late : Bool) (d : Control.D) (gx cur : BitVec 64) :
    inB (Control.scanExit p late d gx cur).site = false := by
  unfold Control.scanExit; split <;> (simp only [Control.D.ite]; split <;> simp [inB])

theorem passStart_inB {g : Nat} (late : Bool) (d : Control.D) :
    inB (Control.passStart p L g late d).site = false := by
  unfold Control.passStart; simp only [Control.D.ite]; cases late <;> split_ifs <;> rfl

theorem loopHead_inB {g : Nat} (late : Bool) (d : Control.D) (grp acc : BitVec 64) :
    inB (Control.loopHead p L g late d grp acc).site = false := by
  unfold Control.loopHead; simp only [Control.D.ite]; split_ifs <;>
    first | exact scanExit_inB _ _ _ _ | (cases late <;> rfl)

theorem afterTotal_inB {g : Nat} (k : Epilogue.Scan) (d : Control.D) (x : BitVec 64) :
    inB (Control.afterTotal p L g k d x).site = false := by
  unfold Control.afterTotal
  cases k <;> simp only [Control.D.ite] <;> split_ifs <;>
    first | exact scanExit_inB _ _ _ _ | exact loopHead_inB _ _ _ _

theorem afterTiles_inB {g : Nat} {d d0 : Control.D} {x : BitVec 64}
    (h : Control.afterTiles p L g d x = some d0) : inB d0.site = false := by
  unfold Control.afterTiles at h
  simp only [Control.D.ite] at h
  (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [inB]

theorem afterRound_inB {g : Nat} (d : Control.D) (r : Rd) :
    inB (Control.afterRound p L g d r).site = false := by
  cases r <;> simp only [Control.afterRound, Control.afterFirst, Control.afterBias,
    Control.afterPlain, Control.plainEntry, Control.D.ite] <;> (repeat' split) <;> simp [inB]

theorem afterLoads_inB (r : Rd) : inB (afterLoads r) = false := by cases r <;> rfl
theorem pstNext_inB (r : Rd) (q : Fin 4) : inB (pstNext r q) = false := by
  fin_cases q <;> rfl

theorem succ_inB {g : Nat} {d d' : Control.D} {e : Event}
    (h : Control.succ p L g d e = some (some d')) (hw : ∀ b, d.site ≠ .wb b)
    (hb : ∀ b c, d.site ≠ .bld b c) (hf : ∀ b, d.site ≠ .fence b) : inB d'.site = false := by
  rcases d with ⟨site, v, k, acc⟩
  simp only at hw hb hf
  cases site <;> simp only [Control.succ] at h
  case pst r q =>
    cases r <;> fin_cases q <;> simp at h <;> (try split_ifs at h) <;>
      (try simp only [Option.some.injEq] at h) <;> (try subst h) <;> rfl
  case fin j =>
    fin_cases j <;> simp at h <;> subst h <;> rfl
  all_goals first
    | exact absurd rfl (hw _)
    | exact absurd rfl (hb _ _)
    | exact absurd rfl (hf _)
    | ((try simp only [Control.word32] at h); (repeat' split at h) <;>
        (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at h) <;>
        (try obtain ⟨_, h1, h⟩ := h) <;>
        (try subst h) <;>
        first
          | rfl
          | exact passStart_inB _ _
          | exact afterTotal_inB _ _ _
          | exact afterRound_inB _ _
          | exact afterTiles_inB h1
          | (simp only [Control.D.ite]; split_ifs <;> rfl)
          | exact afterLoads_inB _)
end Inv

/-- The stage barrier's site. -/
@[expose] def isBs : Site → Bool
  | .bsync _ => true
  | _ => false

@[expose] def b2 (b : Bool) : Nat := if b then 1 else 0

/-- Stage-barrier events, fences and Bias-full polls of `g` before event `k`. -/
@[expose] def nB (L : Launch) (X : Execution) (g k : Nat) : Nat :=
  ((X.tr g).take k).countP (Execution.isBarId (barSoft (softStage L g)))
@[expose] def nF (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP isFP
@[expose] def nP (L : Launch) (X : Execution) (g k : Nat) : Nat :=
  ((X.tr g).take k).countP (okPoll (Softmax.bl L g 320))

/-- **The stage-barrier ledger of a softmax lane**: every Bias-full poll is followed by the
round's Bias loads, one fence and one stage barrier. -/
@[expose] def SJ (L : Launch) (X : Execution) (g : Nat) (d : Softmax.Control.D) (k : Nat) :
    Prop :=
  k < (X.tr g).length → nB L X g k + b2 (inB d.site) = nP L X g k ∧
    nF X g k = nB L X g k + b2 (isBs d.site)

theorem sj (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) {g : Nat}
    (hg : g < L.threads) (hr : Role.ofWarp (Thread.warp L g) = .softmax) :
    ∀ k (d : Softmax.Control.D), k ≤ (X.tr g).length →
      Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) →
      SJ L X g d k := by
  have hw : warp L g < 8 := by
    change Role.ofWarp (warp L g) = _ at hr
    unfold Role.ofWarp at hr; split_ifs at hr; omega
  refine Thread.lift (R := Thread.roleCtl p L) (i := .softmax) (fun d k => SJ L X g d k) ?_ ?_
  · intro k s e hσ he h1 _
    have hz : ∀ f : Event → Bool, (∀ j e, TraceStart.StartKind L X g j e → f e = false) →
        (∀ e x, e.kind = .ub x → f e = false) → ((X.tr g).take (k + 1)).countP f = 0 :=
      fun f h1 h2 => TraceStart.start_countP hp hX hg hσ f (fun j e _ hk => h1 j e hk) h2
    have hi : (Thread.roleCtl p L g .softmax).init.site = .setmax := rfl
    rw [hi]
    simp only [nB, nF, nP, b2, inB, isBs]
    refine ⟨?_, ?_⟩ <;>
      rw [hz _ (fun j e hk => ?_) (fun e x hx => ?_),
        hz _ (fun j e hk => ?_) (fun e x hx => ?_)] <;>
      first
        | (obtain ⟨pc, kd⟩ := e; simp only at hx; subst hx; rfl)
        | (rcases hk with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;>
            obtain ⟨pc, kd⟩ := e <;> simp only at h <;> subst h <;>
            simp [Execution.isBarId, barStart, barSoft, isFP, okPoll, sourceWaitSuccess,
              show ∀ x, ¬ 0 = 11 + x from fun x => by omega])
        | rfl
  · intro k d e d' hσ hP he hn hlt
    have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    obtain ⟨hJ1, hJ2⟩ := hP hk
    have hub := Thread.not_last hX he hlt
    obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hσ
    have hev := Softmax.Control.shape hp hg hat hin.1 hc hf
    change Softmax.Control.succ p L g d e = some (some d') at hn
    have cB := Thread.countP_succ (X := X) he (Execution.isBarId (barSoft (softStage L g)))
    have cF := Thread.countP_succ (X := X) he isFP
    have cP := Thread.countP_succ (X := X) he (okPoll (Softmax.bl L g 320))
    simp only [nB, nF, nP] at hJ1 hJ2 ⊢
    rw [cB, cF, cP]
    rcases d with ⟨site, v, kk, acc⟩
    by_cases hS : (∃ b, site = .wb b) ∨ (∃ b c, site = .bld b c) ∨ (∃ b, site = .fence b) ∨
        (∃ b, site = .bsync b)
    · obtain ⟨pc, kd⟩ := e
      rcases hS with ⟨b, rfl⟩ | ⟨b, c, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
      · simp only [Softmax.Control.Ev] at hev
        obtain ⟨ok, hk⟩ := hev
        subst hk
        simp only [Softmax.Control.succ] at hn
        cases ok <;>
          simp only [Option.some.injEq, ite_true, ite_false, Bool.false_eq_true] at hn <;>
          subst hn <;>
          simp [Execution.isBarId, isFP, okPoll, sourceWaitSuccess, Softmax.pollOff, b2, inB,
            isBs] at hJ1 hJ2 ⊢ <;> omega
      · simp only [Softmax.Control.Ev, Softmax.rdOrUb] at hev
        rcases hev with ⟨a, bs, hk⟩ | ⟨f, hk⟩
        · subst hk
          have hd2 : inB d'.site = true ∧ isBs d'.site = false := by
            simp only [Softmax.Control.succ] at hn
            split at hn
            · split at hn
              all_goals simp only [Option.some.injEq] at hn
              all_goals subst hn
              all_goals first | exact ⟨rfl, rfl⟩ |
                (split <;> exact ⟨rfl, rfl⟩)
            · cases hn
          simp only [hd2.1, hd2.2, b2] at hJ1 hJ2 ⊢
          simp [Execution.isBarId, isFP, okPoll, sourceWaitSuccess, inB, isBs] at hJ1 hJ2 ⊢
          omega
        · exact absurd hk (hub f)
      · simp only [Softmax.Control.Ev] at hev
        obtain ⟨fk, fsc, hk⟩ := hev
        subst hk
        simp only [Softmax.Control.succ, Option.some.injEq] at hn
        subst hn
        simp [Execution.isBarId, isFP, okPoll, sourceWaitSuccess, inB, isBs, b2] at hJ1 hJ2 ⊢
        omega
      · simp only [Softmax.Control.Ev] at hev
        subst hev
        have hd' := succ_inB hn (fun _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ h => by cases h)
        have hd'' : isBs d'.site = false := by
          revert hd'; cases d'.site <;> simp [inB, isBs]
        have hid : (if Softmax.stg L g = true then 12 else 11) = barSoft (softStage L g) := by
          rw [TraceSoft.stg_eq hw]; simp only [barSoft, softStage]; split <;> simp_all <;> omega
        simp only [hd', hd'', b2] at hJ1 hJ2 ⊢
        simp [Execution.isBarId, isFP, okPoll, sourceWaitSuccess, inB, isBs, hid] at hJ1 hJ2 ⊢
        omega
    · simp only [not_or, not_exists] at hS
      obtain ⟨hS1, hS2, hS3, hS4⟩ := hS
      have h1 : Execution.isBarId (barSoft (softStage L g)) e = false := by
        cases h : Execution.isBarId (barSoft (softStage L g)) e
        · rfl
        · obtain ⟨b, hb⟩ := ev_bar hw hev h; exact absurd hb (hS4 b)
      have h2 : okPoll (Softmax.bl L g 320) e = false := by
        cases h : okPoll (Softmax.bl L g 320) e
        · rfl
        · obtain ⟨b, hb⟩ := ev_poll hev h; exact absurd hb (hS1 b)
      have h3 : isFP e = false := by
        cases h : isFP e
        · rfl
        · obtain ⟨b, hb⟩ := ev_fp hev h; exact absurd hb (hS3 b)
      have hd' := succ_inB hn hS1 hS2 hS3
      have hd'' : isBs d'.site = false := by
        revert hd'; cases d'.site <;> simp [inB, isBs]
      have hd0 : inB site = false ∧ isBs site = false := by
        cases site <;> simp_all [inB, isBs]
      simp only [h1, h2, h3, hd', hd'', hd0.1, hd0.2, b2, Bool.false_eq_true, ↓reduceIte]
        at hJ1 hJ2 ⊢
      omega

private theorem fence_code (b : Bool) : kernel.code[(Site.fence b).pc]? =
    some ⟨none, .fence (.proxy (.async (some (.shared .cta))) none none)⟩ := by
  cases b <;> kernel_rfl

/-- The fence of a Bias round is `fence.proxy.async.shared::cta` without a scope. -/
theorem fence_kind {g : Nat} {b : Bool} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[(Site.fence b).pc]? = some ins)
    (hf : Fires (Site.fence b).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    e.kind = .fenceProxy (.async (some (.shared .cta))) none := by
  rw [fence_code b] at hc
  obtain rfl := Option.some.inj hc.symm
  simp only [eventTmpl, fenceTmpl] at hf
  obtain ⟨rfl, -⟩ := hf
  rfl

theorem role_soft {g : Nat} (hw : warp L g < 8) : Role.ofWarp (Thread.warp L g) = .softmax := by
  change Role.ofWarp (warp L g) = _
  unfold Role.ofWarp; simp [hw]

/-- A non-startup event of a softmax lane is at a softmax state, with its site's shape. -/
theorem soft_state (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (hw : warp L g < 8) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hns : ¬ TraceStart.StartKind L X g k e) :
    ∃ d, Frame.stateAt (Thread.ctl p L) X g k = some (some (.inr ⟨.softmax, d⟩)) ∧
      Softmax.Control.Ev p L g d e := by
  rcases Thread.role_at hp hX htr he hub (role_soft hw) with ⟨s, hs⟩ | ⟨d, hd⟩
  · exact (hns (TraceStart.start_kind hp hX hg he hub ⟨s, hs⟩)).elim
  · obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX he hub hd
    exact ⟨d, hd, Softmax.Control.shape hp hg hat hin.1 hc hf⟩

theorem exit_last (hX : Consistent L kernel Assumptions.all m X) {g k pc : Nat}
    (he : X.get (g, k) = some ⟨pc, .exit⟩) : k + 1 = (X.tr g).length := by
  obtain ⟨o, hr⟩ := hX.thr g (Frame.lt_of_get hX he)
  exact run_end_last hr he (.inr rfl)

theorem take_mono' (l : List Event) (f : Event → Bool) {j k : Nat} (h : j ≤ k) :
    (l.take j).countP f ≤ (l.take k).countP f :=
  (List.take_sublist_take_left h).countP_le

/-- An event at a softmax state whose kind is no startup kind. -/
theorem ns_rd {g k : Nat} {pc : Nat} {a : Acc} {bs : List (Option Byte)} :
    ¬ TraceStart.StartKind L X g k ⟨pc, .rd a bs⟩ := by
  intro h; rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h <;> cases h

theorem ns_kind {g k : Nat} {e : Event}
    (h1 : ∀ md a b c r o, e.kind ≠ .shfl md a b c r o)
    (h2 : ∀ inst ld, e.kind ≠ .elect 4294967295 inst ld)
    (h3 : ∀ m c, e.kind ≠ .mbInit m c) (h4 : e.kind ≠ .fenceMbarInit)
    (h5 : e.kind ≠ .bar barStart none .sync) : ¬ TraceStart.StartKind L X g k e := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h, -⟩ | h | h
  · exact h1 _ _ _ _ _ _ h
  · exact h2 _ _ h
  · exact h3 _ _ h
  · exact h4 h
  · exact h5 h

theorem bias_loc {g : Nat} (hw : warp L g < 8) {st : Fin 2} (hst : softStage L g = st.val) :
    (Mb.biasFull st).loc L (cta L g) = Softmax.bl L g 320 ∧
      (Mb.biasEmpty st).loc L (cta L g) = Softmax.bl L g 336 := by
  have h2 := st.isLt
  rw [TraceSoft.bl_tm hw, TraceSoft.bl_tm hw]
  simp only [Mb.loc, Mb.off]
  constructor <;> congr 1 <;> omega

/-- The read's site: a Bias load. -/
theorem read_bld (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (htr : Frame.Tracked (Thread.ctl p L) X) {h i pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (hh : h < L.threads) (hw : warp L h < 8)
    (hr : At X h i ⟨pc, .rd a bs⟩) (hsp : a.loc.space = .shared) :
    ∃ d, Frame.stateAt (Thread.ctl p L) X h i = some (some (.inr ⟨.softmax, d⟩)) ∧
      ∃ b c, d.site = .bld b c := by
  have hub : ∀ f, (⟨pc, .rd a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨d, hσ, hev⟩ := soft_state hp hX htr hh hw hr hub ns_rd
  refine ⟨d, hσ, ?_⟩
  obtain ⟨t, ins, o, hat, hin, hc, hf⟩ := Thread.fires hp hX hr hub hσ
  have hR := TraceSoft.rd_ev hat hin.1 hc hf
  rcases d with ⟨site, v, kk, acc⟩
  cases site
  case bld b c => exact ⟨b, c, rfl⟩
  case word k' =>
    have := hR.1 (.inl ⟨k', rfl⟩)
    simp [Epilogue.Ev, TraceSoft.toE, TraceSoft.siteE, Epilogue.wordAcc, globalLoc] at this
    obtain ⟨rfl, -⟩ := this; simp at hsp
  case q0 =>
    have := hR.1 (.inr (.inl rfl))
    simp [Epilogue.Ev, TraceSoft.toE, TraceSoft.siteE, Epilogue.wordAcc, globalLoc] at this
    obtain ⟨rfl, -⟩ := this; simp at hsp
  case q1 =>
    have := hR.1 (.inr (.inr rfl))
    simp [Epilogue.Ev, TraceSoft.toE, TraceSoft.siteE, Epilogue.wordAcc, globalLoc] at this
    obtain ⟨rfl, -⟩ := this; simp at hsp
  case uk =>
    rcases hR.2 rfl with ⟨bs', h⟩ | ⟨f, h⟩ <;> simp only [Kind.rd.injEq, reduceCtorEq] at h
    obtain ⟨rfl, -⟩ := h; simp [Epilogue.wordAcc, globalLoc] at hsp
  all_goals exfalso; simp [Softmax.Control.Ev, Softmax.tcLdOrUb] at hev

theorem barCount_soft (st : Fin 2) : barCount (barSoft st.val) = some 128 := by
  fin_cases st <;> decide

/-- **The stage barrier before a Bias-empty release**: lane 0's arrival with `n` earlier ones
follows its stage-barrier `bar.sync` with `n` earlier ones. -/
theorem release_bar (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X) {y x pcx tx c : Nat}
    {rel : Bool} {sc : MbarScope} {st : Fin 2} (hy : y < L.threads) (hwy : warp L y < 8)
    (hst : softStage L y = st.val)
    (hx : X.get (y, x) = some ⟨pcx, .arrive ((Mb.biasEmpty st).loc L (cta L y)) tx c rel sc⟩) :
    ∃ j0 pcj, j0 < x ∧ X.IsBarrier (y, j0) (barSoft st.val) (some 128) pcj ∧
      ((X.tr y).take j0).countP (Execution.isBarId (barSoft st.val)) =
        arrivals ((Mb.biasEmpty st).loc L (cta L y)) ((X.tr y).take x) := by
  obtain ⟨hF, hE⟩ := bias_loc hwy hst
  have hns : ¬ TraceStart.StartKind L X y x ⟨pcx, .arrive ((Mb.biasEmpty st).loc L (cta L y))
      tx c rel sc⟩ := ns_kind (by intros; nofun) (by intros; nofun) (by intros; nofun) nofun nofun
  obtain ⟨d, hσ, hev⟩ := soft_state hp hX htr hy hwy hx (fun f h => by cases h) hns
  have hxl := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨b, hs⟩ : ∃ b, d.site = .barr b := by
    rcases TraceSoft.arrive_site hev rfl with ⟨b, hb, -⟩ | ⟨r, -, hm⟩ | ⟨r, -, hm⟩
    · exact ⟨b, hb⟩
    · rw [hE] at hm; have := TraceSoft.bl_eq.mp hm; omega
    · rw [hE] at hm; have := TraceSoft.bl_eq.mp hm; omega
  have hled := TraceSoft.led_at hp hX hy hwy hσ hx
  simp only [TraceSoft.Led, hs] at hled
  obtain ⟨hz, u, hR, -⟩ := hled
  obtain ⟨-, -, -, -, -, -, -, hEB, -⟩ := hR
  rw [hz] at hEB
  simp only [ite_true, TraceSoft.ctOf, TraceSoft.ctL] at hEB
  obtain ⟨hJ1, -⟩ := sj hp hX hy (role_soft hwy) x d hxl.le hσ hxl
  have hb0 : inB d.site = false := by rw [hs]; rfl
  simp only [hb0, b2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, nB, nP] at hJ1
  rw [hst] at hJ1
  have hcnt : arrivals ((Mb.biasEmpty st).loc L (cta L y)) ((X.tr y).take x) + 1 ≤
      ((X.tr y).take x).countP (Execution.isBarId (barSoft st.val)) := by
    rw [hE]; unfold arrivals; omega
  obtain ⟨j0, ej, hj0, hej, hbj, hcj⟩ := V5.Core.exists_nthEv (X := X) (g := y) hcnt
  obtain ⟨pcj, cnt, md, rfl⟩ := NamedBar.isBarId_form hbj
  have hcntj := ht.sched.bar_count hy hej rfl
  rw [barCount_soft] at hcntj
  subst hcntj
  cases md with
  | sync => exact ⟨j0, pcj, hj0, hej, hcj⟩
  | arrive =>
    exfalso
    have := st.isLt
    rcases ht.sched.arrive_ids hy hej with h | ⟨st', hst', q, hq, h⟩
    · simp only [barSoft, barTmem] at h; omega
    · simp only [barSoft, statId] at h; omega

/-- The lane-0 Bias releaser of a softmax lane's warp. -/
theorem lane0_facts (hp : Pre p L m) {h : Nat} (hh : h < L.threads) (hw : warp L h < 8)
    {st : Fin 2} (hst : softStage L h = st.val) :
    Protocol.biasLane L (cta L h) st.val ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩ < L.threads ∧
      cta L (Protocol.biasLane L (cta L h) st.val ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩) =
        cta L h ∧
      warp L (Protocol.biasLane L (cta L h) st.val ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩) =
        warp L h := by
  have hb := hp.block
  have hst2 := st.isLt
  have hth : L.threads = L.grid * L.block := rfl
  simp only [softStage, warp, cta, Protocol.biasLane, hth, hb] at hst hw hh ⊢
  have hc : h / 512 < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hh)
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **A Bias read is fenced before lane 0's release of its use** (`BiasReaders.fence`). -/
theorem fence_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (htr : Frame.Tracked (Thread.ctl p L) X) {h i pc : Nat} {a : Acc}
    {bs : List (Option Byte)} {st : Fin 2} (hh : h < L.threads) (hs : IsSoft L h)
    (hst : softStage L h = st.val) (hr : At X h i ⟨pc, .rd a bs⟩) (hb : BiasRdAt L h a)
    (harr : polls L X h i (.biasFull st) - 1 < arrivals ((Mb.biasEmpty st).loc L (cta L h))
      (X.tr (Protocol.biasLane L (cta L h) st.val ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩))) :
    ∃ f, i < f ∧ X.IsProxyFence (h, f) (.async (some (.shared .cta))) none ∧
      baseCausality L X (h, f) (MbarRing.Unit.it X ((Mb.biasEmpty st).loc L (cta L h))
        (Protocol.biasLane L (cta L h) st.val) ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩
        (polls L X h i (.biasFull st) - 1)) := by
  have hw : warp L h < 8 := hs
  have hik : i < (X.tr h).length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨hFl, hEl⟩ := bias_loc hw hst
  -- the read: a Bias load, with `r - 1` stage barriers and fences before it
  obtain ⟨d, hσ, b0, c0, hsite⟩ := read_bld hp hX htr hh hw hr hb.2.1
  obtain ⟨hJ1, hJ2⟩ := sj hp hX hh (role_soft hw) i d hik.le hσ hik
  have hi1 : inB d.site = true := by rw [hsite]; rfl
  have hi2 : isBs d.site = false := by rw [hsite]; rfl
  simp only [hi1, hi2, b2, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hJ1 hJ2
  have hpoll : polls L X h i (.biasFull st) = nP L X h i := by
    unfold polls pre okPolls nP; rw [hFl]
  rw [hpoll] at harr ⊢
  set r := nP L X h i with hrdef
  -- lane 0's release and its stage barrier
  set y := Protocol.biasLane L (cta L h) st.val ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩
    with hydef
  obtain ⟨hy, hyc, hyw⟩ := lane0_facts hp hh hw hst
  have hwy : warp L y < 8 := by rw [hyw]; exact hw
  have hsty : softStage L y = st.val := by simp only [softStage]; rw [hyw]; exact hst
  unfold arrivals at harr
  obtain ⟨ex, hex, hpx, hcx⟩ := V5.Core.nthEv_spec (X := X) harr
  set x := V5.Core.nthEv X (arrivesOn ((Mb.biasEmpty st).loc L (cta L h))) y (r - 1) with hxdef
  have hxl : x < (X.tr y).length := (List.getElem?_eq_some_iff.mp hex).1
  obtain ⟨pcx, kdx⟩ := ex
  cases kdx <;> simp only [arrivesOn, sourceArrive, Bool.false_eq_true] at hpx
  rename_i ml tx c rel sc
  have hml : ml = (Mb.biasEmpty st).loc L (cta L y) := by rw [hyc]; exact of_decide_eq_true hpx
  subst hml
  obtain ⟨j0, pcj, hj0x, hj0, hcj⟩ := release_bar hp hX ht htr hy hwy hsty hex
  rw [hyc] at hcj
  unfold arrivals at hcj
  rw [hcx] at hcj
  -- the stage barrier's members: the lane's arrival of the same generation
  have hbS := ht.sched.bar_group hy hj0
  have hS0 := Progress.sources ht (barSoft st.val)
  have hG0 := Progress.shape hp (id := barSoft st.val) ⟨_, hbS⟩
  rw [barCount_soft] at hS0 hG0
  have hpassed : j0 + 1 < (X.tr y).length := by omega
  have hwm : (h % L.block) / 32 ∈ barGroup (barSoft st.val) := by
    change warp L h ∈ _; rw [← hyw]; exact hbS
  have hr1 : 1 ≤ r := by omega
  obtain ⟨i', pc', md', hi', hord⟩ := hS0.member_arrival_any hX hG0 (f := (y, j0)) hj0 hpassed
    hyc.symm hwm (fun ⟨jx, pcx', hxe⟩ => by
      have hjx := exit_last hX hxe
      obtain ⟨dx, hσx, hevx⟩ := soft_state hp hX htr hh hw hxe (fun f h => by cases h)
        (ns_kind (by intros; nofun) (by intros; nofun) (by intros; nofun) nofun nofun)
      have hbx : inB dx.site = false := by
        rcases dx with ⟨site, v, kk, acc⟩
        cases site <;> first | rfl | simp [Softmax.Control.Ev, Softmax.rdOrUb] at hevx
      obtain ⟨hK1, -⟩ := sj hp hX hh (role_soft hw) jx dx (by omega) hσx (by omega)
      simp only [hbx, b2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hK1
      have hmono := take_mono' (X.tr h) (okPoll (Softmax.bl L h 320)) (show i ≤ jx by omega)
      have hcnt : r - 1 + 1 ≤ ((X.tr h).take jx).countP (Execution.isBarId (barSoft st.val)) := by
        unfold nB nP at hK1; rw [hst] at hK1; unfold nP at hrdef; omega
      obtain ⟨i'', e'', -, he'', hb'', hc''⟩ := V5.Core.exists_nthEv (X := X) (g := h) hcnt
      obtain ⟨pc'', cnt'', md'', rfl⟩ := NamedBar.isBarId_form hb''
      have := ht.sched.bar_count hh he'' rfl
      rw [barCount_soft] at this
      subst this
      exact ⟨i'', pc'', md'', he'', hc''.trans hcj.symm⟩)
  have hBi : ((X.tr h).take i).countP (Execution.isBarId (barSoft st.val)) = r - 1 := by
    unfold nB at hJ1; rw [hst] at hJ1; omega
  have hFi : nF X h i = r - 1 := by unfold nB at hJ2; rw [hst] at hJ2; omega
  rw [hcj] at hord
  -- the lane's stage barrier comes after its read
  have hii : i < i' := by
    by_contra hle
    rcases Nat.lt_or_ge i' i with hlt | hge
    · have h1 := Thread.countP_succ (X := X) hi' (Execution.isBarId (barSoft st.val))
      have h2 := take_mono' (X.tr h) (Execution.isBarId (barSoft st.val))
        (show i' + 1 ≤ i by omega)
      simp [Execution.isBarId] at h1
      omega
    · have : i' = i := by omega
      subst this
      rw [hr] at hi'
      cases hi'
  have hmd : md' = .sync := by
    have := st.isLt
    cases md' with
    | sync => rfl
    | arrive =>
      rcases ht.sched.arrive_ids hh hi' with h | ⟨st', hst', q, hq, h⟩
      · simp only [barSoft, barTmem] at h; omega
      · simp only [barSoft, statId] at h; omega
  subst hmd
  have hil : i' < (X.tr h).length := (List.getElem?_eq_some_iff.mp hi').1
  -- its fence: the `r`-th of the lane
  obtain ⟨db, hσb, hevb⟩ := soft_state hp hX htr hh hw hi' (fun f h => by cases h)
    (ns_kind (by intros; nofun) (by intros; nofun) (by intros; nofun) nofun
      (fun h => by simp at h))
  obtain ⟨bb, hbs⟩ := ev_bar hw hevb (by rw [hst]; simp [Execution.isBarId])
  obtain ⟨-, hK2⟩ := sj hp hX hh (role_soft hw) i' db hil.le hσb hil
  have hbb : isBs db.site = true := by rw [hbs]; rfl
  simp only [hbb, b2, ↓reduceIte, nB] at hK2
  rw [hst, hord] at hK2
  have hfc : r - 1 + 1 ≤ ((X.tr h).take i').countP isFP := by unfold nF at hK2; omega
  obtain ⟨f, ef, hfi', hef, hpf, hcf⟩ := V5.Core.exists_nthEv (X := X) (g := h) hfc
  have hif : i < f := by
    by_contra hle
    rcases Nat.lt_or_ge f i with hlt | hge
    · have h1 := Thread.countP_succ (X := X) hef isFP
      have h2 := take_mono' (X.tr h) isFP (show f + 1 ≤ i by omega)
      rw [hpf] at h1
      unfold nF at hFi
      simp only [ite_true] at h1
      omega
    · have : f = i := by omega
      subst this
      rw [hr] at hef
      obtain rfl := Option.some.inj hef
      simp [isFP] at hpf
  -- the fence's kind
  obtain ⟨pcf, kdf⟩ := ef
  cases kdf <;> simp only [isFP, Bool.false_eq_true] at hpf
  rename_i fk fsc
  have hubf : ∀ x, (⟨pcf, .fenceProxy fk fsc⟩ : Event).kind ≠ .ub x := fun x h => by cases h
  obtain ⟨df, hσf, hevf⟩ := soft_state hp hX htr hh hw hef hubf
    (ns_kind (by intros; nofun) (by intros; nofun) (by intros; nofun) nofun nofun)
  obtain ⟨bf, hfs⟩ := ev_fp hevf rfl
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := Thread.fires hp hX hef hubf hσf
  have hpcf : (Thread.roleCtl p L h .softmax).pc df = (Site.fence bf).pc := by
    change df.site.pc = _; rw [hfs]
  rw [hpcf] at hc hf
  have hk := fence_kind hc hf
  simp only [Kind.fenceProxy.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  refine ⟨f, hif, ⟨pcf, hef⟩, ?_⟩
  -- the barrier orders the fence before lane 0's release
  exact NamedBar.Sources.arrive_sync_baseCausality hX hS0 hG0 ⟨hh, hy, hyc.symm⟩ hi' hj0
    hpassed (hord.trans hcj.symm) (by omega) hj0x hxl

end PTX.Kernels.TmlFa4Fwd.Proof.Orders.Fence

namespace PTX.Kernels.TmlFa4Fwd.Proof.Orders.Obs
open PTX PTX.V5 PTX.V5.Core PTX.MbarRing PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Orders.Fence

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A stage-barrier arrival is a witness of a passed `bar.sync` of the same generation. -/
theorem bar_witness (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) {h i y j0 pc pc' : Nat} {st : Fin 2} {cnt : Option Nat}
    {md : BarMode} (hh : h < L.threads) (hy : y < L.threads) (hc : cta L h = cta L y)
    (hi : X.get (h, i) = some ⟨pc, .bar (barSoft st.val) cnt md⟩)
    (hf : X.IsBarrier (y, j0) (barSoft st.val) (some 128) pc')
    (hpass : j0 + 1 < (X.tr y).length)
    (hord : ((X.tr h).take i).countP (Execution.isBarId (barSoft st.val)) =
      ((X.tr y).take j0).countP (Execution.isBarId (barSoft st.val))) :
    Witness L X (.thread (h, i)) (y, j0) := by
  have hS := Progress.sources ht (barSoft st.val)
  have hG := Progress.shape hp (id := barSoft st.val) ⟨_, ht.sched.bar_group hy hf⟩
  rw [barCount_soft] at hS hG
  have hke := hS.arrive_key_of_credit hX hG hi hh (show y / L.block = h / L.block from hc.symm)
    hf hpass hord.symm
  obtain ⟨key, hkf, hdone⟩ := ctaBarDone_of_returned hX hf hpass
  have hkey := hS.arrival_key hX hG hf (CtaBarK.arrival hkf)
  simp only at hkey hke
  rw [hkey, ← hord] at hkf hdone
  obtain ⟨ic, hcomp⟩ := hdone
  exact Witness.of_ctaBarCounted hkf hcomp hke hc

section
variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X) (ht : ThreadFacts L X)
  (htr : Frame.Tracked (Thread.ctl p L) X)
  (hspin : ∀ w pc l q ok acq sc, X.get w = some ⟨pc, .wait l q ok acq sc⟩ →
    ∃ exit, kernel.CanonicalSpin pc exit)
include hp hX ht htr hspin

/-- **The Bias ring's items follow every softmax lane's earlier Bias-full polls** in the
dependency order: the lane's poll, its stage barrier, lane 0's release, warp 14's Bias-empty
poll and the copy. -/
theorem obs_reach {h : Nat} {st : Fin 2} (hh : h < L.threads) (hs : IsSoft L h)
    (hst : softStage L h = st.val) {x : Fin 3 × Nat}
    (hx : x ∈ (Protocol.biasRing hp hX ht (Protocol.loadExtra ht) hspin st (cta L h)).SF)
    {j : Nat} (hj : j < x.2)
    (hjp : j < okPolls ((Mb.biasFull st).loc L (cta L h)) (X.tr h)) :
    Relation.TransGen (DepStep L kernel X)
      (.thread (h, Poll.nth X ((Mb.biasFull st).loc L (cta L h)) h j), true)
      ((Protocol.biasRing hp hX ht (Protocol.loadExtra ht) hspin st (cta L h)).itF x.1 x.2,
        false) := by
  have hw : warp L h < 8 := hs
  obtain ⟨hFl, hEl⟩ := bias_loc hw hst
  set R := Protocol.biasRing hp hX ht (Protocol.loadExtra ht) hspin st (cta L h) with hRdef
  have hspin' : ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit := fun w pc m q acq sc h => hspin w pc m q true acq sc h
  -- warp 14's Bias-empty poll of use `j + 1` guards the copy
  obtain ⟨i0, hop, hil, hpE⟩ := R.polF x hx
  have hwpres : X.RefPresent (.thread ((R.ring hX).wE 0 (j + 1))) := by
    refine Poll.nth_present.mpr ?_
    have hil' : i0 ≤ (X.tr (R.prod 0)).length := hil.le
    have := take_mono' (X.tr (R.prod 0)) (okPoll R.E) hil'
    rw [List.take_length] at this
    have hpE' : x.2 + 1 ≤ ((X.tr (R.prod 0)).take i0).countP (okPoll R.E) := hpE
    change j + 1 < (X.tr (R.prod 0)).countP (okPoll R.E)
    omega
  have hguard := (R.ring hX).guardP 0 x hx (j + 1) (by omega) (by omega)
  -- the release of use `j` by lane 0 of the lane's warp, observed by that poll
  let b : Fin 4 := ⟨warp L h % 4, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hSE, hph⟩ := ((R.ring hX).content_empty hX.depAcyclic (a := 0) hwpres).2 b
  have hwit := (R.ring hX).obsE 0 (j + 1) (by omega) hwpres (b, j) hSE hph
  obtain ⟨-, ⟨pcx, scx, hxe⟩, hcx⟩ := (Protocol.biasEmptyObj hp hX ht st (cta L h)).S_rec hSE
  obtain ⟨hy, hyc, hyw⟩ := lane0_facts hp hh hw hst
  set y := Protocol.biasLane L (cta L h) st.val b with hydef
  set xj := (Unit.it X ((Mb.biasEmpty st).loc L (cta L h)) (Protocol.biasLane L (cta L h) st.val)
    b j).2 with hxjdef
  simp only at hcx
  have hwy : warp L y < 8 := by rw [hyw]; exact hw
  have hsty : softStage L y = st.val := by simp only [softStage]; rw [hyw]; exact hst
  have hxe' : X.get (y, xj) =
      some ⟨pcx, .arrive ((Mb.biasEmpty st).loc L (cta L y)) 0 1 true scx⟩ := by
    rw [hyc]; exact hxe
  have hxl : xj < (X.tr y).length := (List.getElem?_eq_some_iff.mp hxe).1
  obtain ⟨j0, pcj, hj0x, hj0, hcj⟩ := release_bar hp hX ht htr hy hwy hsty hxe'
  rw [hyc, hcx] at hcj
  have hpassed : j0 + 1 < (X.tr y).length := by omega
  -- the lane's stage-barrier arrival of generation `j`
  have hbS := ht.sched.bar_group hy hj0
  have hS0 := Progress.sources ht (barSoft st.val)
  have hG0 := Progress.shape hp (id := barSoft st.val) ⟨_, hbS⟩
  rw [barCount_soft] at hS0 hG0
  have hwm : (h % L.block) / 32 ∈ barGroup (barSoft st.val) := by
    change warp L h ∈ _; rw [← hyw]; exact hbS
  have hjp' : j < ((X.tr h)).countP (okPoll (Softmax.bl L h 320)) := by
    rw [← hFl]; exact hjp
  obtain ⟨i', pc', md', hi', hord⟩ := hS0.member_arrival_any hX hG0 (f := (y, j0)) hj0 hpassed
    hyc.symm hwm (fun ⟨jx, pcx', hxe2⟩ => by
      have hjx := exit_last hX hxe2
      obtain ⟨dx, hσx, hevx⟩ := soft_state hp hX htr hh hw hxe2 (fun f h => by cases h)
        (ns_kind (by intros; nofun) (by intros; nofun) (by intros; nofun) nofun nofun)
      have hbx : inB dx.site = false := by
        rcases dx with ⟨site, v, kk, acc⟩
        cases site <;> first | rfl | simp [Softmax.Control.Ev, Softmax.rdOrUb] at hevx
      obtain ⟨hK1, -⟩ := sj hp hX hh (role_soft hw) jx dx (by omega) hσx (by omega)
      simp only [hbx, b2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hK1
      have hcs := Thread.countP_succ (X := X) hxe2 (okPoll (Softmax.bl L h 320))
      rw [hjx, List.take_length] at hcs
      simp only [okPoll, sourceWaitSuccess] at hcs
      have hcnt : j + 1 ≤ ((X.tr h).take jx).countP (Execution.isBarId (barSoft st.val)) := by
        unfold nB nP at hK1; rw [hst] at hK1; simp at hcs; omega
      obtain ⟨i'', e'', -, he'', hb'', hc''⟩ := V5.Core.exists_nthEv (X := X) (g := h) hcnt
      obtain ⟨pc'', cnt'', md'', rfl⟩ := NamedBar.isBarId_form hb''
      have := ht.sched.bar_count hh he'' rfl
      rw [barCount_soft] at this
      subst this
      exact ⟨i'', pc'', md'', he'', hc''.trans hcj.symm⟩)
  rw [hcj] at hord
  have hil : i' < (X.tr h).length := (List.getElem?_eq_some_iff.mp hi').1
  have hwit1 := bar_witness hp hX ht hh hy hyc.symm hi' hj0 hpassed (hord.trans hcj.symm)
  -- the lane's poll `j` precedes that arrival
  obtain ⟨db, hσb, hevb⟩ := soft_state hp hX htr hh hw hi' (fun f h => by cases h)
    (ns_kind (by intros; nofun) (by intros; nofun) (by intros; nofun) nofun (fun h => by simp at h))
  obtain ⟨bb, hbs⟩ := ev_bar hw hevb (by rw [hst]; simp [Execution.isBarId])
  obtain ⟨hK1, -⟩ := sj hp hX hh (role_soft hw) i' db hil.le hσb hil
  have hbb : inB db.site = true := by rw [hbs]; rfl
  simp only [hbb, b2, ↓reduceIte, nB, nP] at hK1
  rw [hst, hord] at hK1
  have hres1 : Resumes kernel X (h, Poll.nth X ((Mb.biasFull st).loc L (cta L h)) h j) (h, i') :=
    Poll.guard hspin' hil (by rw [hFl]; unfold okPolls; omega)
  have hres2 : Resumes kernel X (y, j0) (y, xj) :=
    Resumes.of_blocking hj0 rfl ⟨rfl, hj0x, hxl⟩
  have hres3 := hguard
  exact ((((Relation.TransGen.single (DepStep.of_resumes L hres1)).tail
    (DepStep.of_witness L hwit1)).tail (DepStep.of_resumes L hres2)).tail
    (DepStep.of_witness L hwit)).tail (DepStep.of_resumes L hres3) |>.trans_left
    ((R.ring hX).issueF 0 x hx)

/-- **A softmax lane's `n`-th Bias-full poll observes the copies of use `n`**
(`BiasReaders.obs`): its polls observe increasing phases, each holding the three items of a use
(`Items.content`), and an item of a later use follows the poll (`obs_reach`), so it cannot be in
the observed phase. -/
theorem obs_of {h n g j pcj al : Nat} {sp : TensorCopy.Spec} {st : Fin 2} (hh : h < L.threads)
    (hs : IsSoft L h) (hst : softStage L h = st.val)
    (hn : n < okPolls ((Mb.biasFull st).loc L (cta L h)) (X.tr h)) (hgc : cta L g = cta L h)
    (hget : At X g j ⟨pcj, .tensorIssue al sp⟩)
    (hm : sp.mbar = (Mb.biasFull st).loc L (cta L h))
    (hiss : issues L X g j (.biasFull st) / 2 = n) :
    MBarrier.UpdateBeforeWait (X.objects ((Mb.biasFull st).loc L (cta L h)))
      (.async (g, j) (.notify .load))
      (.thread (h, Poll.nth X ((Mb.biasFull st).loc L (cta L h)) h n)) := by
  set R := Protocol.biasRing hp hX ht (Protocol.loadExtra ht) hspin st (cta L h) with hRdef
  set F := (Mb.biasFull st).loc L (cta L h) with hFdef
  have hAlt : MBarrier.SelectedAlternates (objectThreadSelected h) (X.objects F) 0 :=
    R.cF.alt hX (fun hget' => (Protocol.wait_par hX ht hget').2.2)
  have hle : ∀ j' ≤ n, ∀ x ∈ R.SF, Counted.ph X F R.itF x = Unit.obsOf X F h j' → x.2 ≤ j' := by
    intro j' hj' x hx hph
    by_contra hgt
    have hjn : j' < okPolls F (X.tr h) := lt_of_le_of_lt hj' hn
    exact hX.depAcyclic _ ((obs_reach hp hX ht htr hspin hh hs hst hx (by omega) hjn).tail
      (DepStep.of_witness L (R.cF.observed hX (Nat.zero_le _) hAlt (Nat.zero_le _) hjn hx hph)))
  have hC := Items.content R.SF (Counted.ph X F R.itF) (Unit.obsOf X F h) n
    (fun j₁ j₂ h12 h2 => R.cF.lt hX (Nat.zero_le _) hAlt (Nat.zero_le _) h12
      (lt_of_le_of_lt h2 hn))
    (fun j' hj' => by
      have := (Protocol.tmaObj hp hX ht (Protocol.loadExtra ht) (Protocol.tmaFam_bias st)
        (cta L h)).card_phase hX (by decide) (by decide) (δ := 0) (Nat.zero_le _) hAlt
        (Nat.zero_le _) (lt_of_le_of_lt hj' hn)
      have h3 : Fintype.card (Fin 3) = 2 + 1 := by simp
      rw [h3]
      exact this)
    hle n le_rfl
  -- the copy is item `issues % 2 + 1` of use `n`
  have hg := Frame.lt_of_get hX hget
  have hm' : sp.mbar = (Mb.biasFull st).loc L (cta L g) := by rw [hgc]; exact hm
  have hgl : g = Protocol.elLane L X (cta L h) 14 := by
    have hgw := Protocol.elected_lane hX ht hg hget (congrArg some hm' : namedMbar
      (Kind.tensorIssue al sp) = _) rfl nofun
    obtain ⟨b', hb', hcp⟩ := ht.ring.issue hg hget rfl
    rw [hm'] at hb'
    obtain ⟨rfl, -⟩ := Protocol.Mb.loc_inj hb'
    have hw14 : warp L g = 14 := hcp
    rw [hw14, hgc] at hgw
    exact hgw
  set q := issues L X g j (.biasFull st) with hq
  have hq2 := Nat.mod_lt q (show 0 < 2 by decide)
  obtain ⟨hS, hph⟩ := hC.2 ⟨q % 2 + 1, by omega⟩
  have hU := R.cF.ubw hX (Nat.zero_le _) hAlt (Nat.zero_le _) hn hS hph
  have hop : TmaUnits.op X F (Protocol.elLane L X (cta L h) 14) 2 ⟨q % 2 + 1, by omega⟩ n =
      (g, j) := by
    simp only [TmaUnits.op, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rw [← hgl]
    have := nthEv_eq (p := issuesTo F) hget (by simp [issuesTo, hm, hFdef])
    rw [← this]
    congr 1
    rw [← hiss, show 2 * (q / 2) + q % 2 = q by omega, hq]
    simp only [issues, pre, hgc]
    rfl
  have hit : R.itF ⟨q % 2 + 1, by omega⟩ n = .async (g, j) (.notify .load) := by
    change TmaUnits.it X F (Protocol.elLane L X (cta L h) 14) 2 ⟨q % 2 + 1, by omega⟩ n = _
    simp [TmaUnits.it, hop]
  rw [hit] at hU
  exact hU

end
end PTX.Kernels.TmlFa4Fwd.Proof.Orders.Obs
