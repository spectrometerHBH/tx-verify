-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Bound

public section

/-! # The roles' ranks (`Ref/BoundSites.lean`)

The `RoleRank` premises of `Thread.bound` for the roles other than the output warp. A role's
rank is a forward measure on a static position of its site (`pos`: the pc, or the place in the
pipeline where the pipeline's program order is not the pc's) plus, per loop, a measure of the
rounds it still has room for, weighted above every position:

* the scheduler's loop scans (`room grp = 2 ^ 32 - grp`, `grp` advancing by 31 a round, below
  the batch by the loop's invariant);
* the MMA warp's K/V pipeline (`2 ^ 32 - trip`, the trip counter rising to `-1`);
* the loader warps' warm rounds (the distance of the round counter's successor to the warm count,
  modulo `2 ^ 32`) and steady rounds (the signed distance of the round counter to the last
  round, positive by the steady loop's invariant).

Every step is proved per site family from the role's successor function (`succ` on a state whose
site is a constructor), so no step unfolds the whole successor table. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Generic measures -/

/-- Whether `x` is in `[lo, hi]`. -/
@[expose] def inR (lo hi x : Nat) : Bool := decide (lo ≤ x ∧ x ≤ hi)

/-- A loop region's term: `M` before it, the loop measure `m` inside, `0` after. -/
@[expose] def term (lo hi x M m : Nat) : Nat := if x < lo then M else if x ≤ hi then m else 0

theorem term_le {lo hi x x' M m m' : Nat} (h : x < x') (hm' : m' ≤ M)
    (hmm : inR lo hi x' = true → inR lo hi x = true → m' ≤ m) :
    term lo hi x' M m' ≤ term lo hi x M m := by
  simp only [inR, decide_eq_true_eq] at hmm
  simp only [term]
  split_ifs <;> omega

theorem term_le_M (lo hi x M m : Nat) (hm : m ≤ M) : term lo hi x M m ≤ M := by
  simp only [term]; split_ifs <;> omega

/-- The count of an event. -/
@[expose] def cOf (e : Event) : Nat := if e.counts then 1 else 0

theorem counts_le' (e : Event) : cOf e ≤ 1 := by unfold cOf; split <;> omega

theorem counts_wait' {e : Event} {ml : Loc} {par : Nat} {ok acq : Bool} {sc : MbarScope}
    (h : e.kind = .wait ml par ok acq sc) : e.counts = ok := by
  obtain ⟨pc, k⟩ := e
  simp only at h
  subst h
  cases ok <;> rfl

/-! ## 32-bit words -/

theorem v32_lt (x : BitVec 64) : v32 x < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem v32_addi1 {x : BitVec 64} (h : v32 x + 1 < 2 ^ 32) : v32 (addi x 1) = v32 x + 1 := by
  simp only [v32] at h
  simp only [v32, addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  norm_num
  omega

theorem v32_neg32 {x : BitVec 64} (h0 : 0 < v32 x) : v32 (Mma.neg32 x) = 2 ^ 32 - v32 x := by
  simp only [v32] at h0
  simp only [v32, Mma.neg32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_sub]
  norm_num
  omega

theorem toSigned_ge {x : BitVec 64} {n : Int} (h : (n : Int) ≤ toSigned 32 x) (hn : 0 ≤ n) :
    n ≤ v32 x ∧ v32 x < 2 ^ 31 := by
  simp only [toSigned, v32] at h ⊢
  split_ifs at h <;> omega

/-! ## The MMA warp -/

namespace MmaRank
open _root_.PTX.Kernels.TmlFa4Fwd.Proof.Mma

/-- The index of an MMA within its block. -/
@[expose] def sub : Site → Nat
  | .qk _ j | .pv _ j => j.val
  | _ => 0

/-- The position of a site: the pc before the pipeline, `2200 + 16 place + sub` in the pipeline
(the pipeline's program order is its places', `Site.ord`, not its pcs'), the pc plus 1000 after
it. -/
@[expose] def pos (s : Site) : Nat :=
  if s.pipe then 2200 + 16 * s.ord + sub s else if s.pc < 2647 then s.pc else s.pc + 1000

/-- The weight of a loop round, above every position. -/
abbrev W : Nat := 10000

/-- The scan loop region (the first pass's loop rounds). -/
abbrev rA (x : Nat) : Bool := inR 1999 2037 x
/-- The pipeline's loop region (places 20 to 49). -/
abbrev rB (x : Nat) : Bool := inR 2520 2999 x
/-- The second pass's loop region. -/
abbrev rC (x : Nat) : Bool := inR 3707 3745 x

/-- The rounds a scan loop still has room for. -/
abbrev room (grp : BitVec 64) : Nat := 2 ^ 32 - v32 grp

/-- **The MMA warp's rank.** -/
@[expose] def rank (d : D) : Nat :=
  (20000 - pos d.site) + 10000 * term 1999 2037 (pos d.site) (2 ^ 32) (room d.v.sc.grp) +
    10000 * term 2520 2999 (pos d.site) (2 ^ 32) (2 ^ 32 - v32 d.v.trip) +
    10000 * term 3707 3745 (pos d.site) (2 ^ 32) (room d.v.sc.grp)

/-- The loops' invariants. -/
@[expose] def Inv (p : Params) (d : D) : Prop :=
  (rA (pos d.site) = true → v32 d.v.sc.grp + 31 < p.batch) ∧
  (rB (pos d.site) = true → v32 d.v.trip ≤ 2 ^ 32 - 2) ∧
  (rC (pos d.site) = true → v32 d.v.sc.grp + 31 < p.batch)

theorem rank_le (d : D) : rank d ≤ 20000 + 10000 * (3 * 2 ^ 32) := by
  have h1 := term_le_M 1999 2037 (pos d.site) (2 ^ 32) (room d.v.sc.grp) (Nat.sub_le _ _)
  have h2 := term_le_M 2520 2999 (pos d.site) (2 ^ 32) (2 ^ 32 - v32 d.v.trip) (Nat.sub_le _ _)
  have h3 := term_le_M 3707 3745 (pos d.site) (2 ^ 32) (room d.v.sc.grp) (Nat.sub_le _ _)
  simp only [rank]
  omega

/-- **A forward step**: a later position, the loop registers kept, entering no loop. -/
theorem fwd {d d' : D} {e : Event} (hI : Inv p d) (hpos : pos d.site < pos d'.site)
    (hle : pos d'.site ≤ 20000) (hg : d'.v.sc.grp = d.v.sc.grp) (ht : d'.v.trip = d.v.trip)
    (hA : rA (pos d'.site) = true → rA (pos d.site) = true)
    (hB : rB (pos d'.site) = true → rB (pos d.site) = true)
    (hC : rC (pos d'.site) = true → rC (pos d.site) = true) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hc := counts_le' e
  refine ⟨?_, ?_⟩
  · simp only [Inv, hg, ht] at hI ⊢
    exact ⟨fun h => hI.1 (hA h), fun h => hI.2.1 (hB h), fun h => hI.2.2 (hC h)⟩
  · have h1 := term_le (lo := 1999) (hi := 2037) (M := 2 ^ 32) (m := room d.v.sc.grp)
      (m' := room d'.v.sc.grp) hpos (Nat.sub_le _ _) (fun _ _ => by rw [hg])
    have h2 := term_le (lo := 2520) (hi := 2999) (M := 2 ^ 32) (m := 2 ^ 32 - v32 d.v.trip)
      (m' := 2 ^ 32 - v32 d'.v.trip) hpos (Nat.sub_le _ _) (fun _ _ => by rw [ht])
    have h3 := term_le (lo := 3707) (hi := 3745) (M := 2 ^ 32) (m := room d.v.sc.grp)
      (m' := room d'.v.sc.grp) hpos (Nat.sub_le _ _) (fun _ _ => by rw [hg])
    simp only [rank]
    omega

/-- **A forward step that may enter a loop**: a later position, the loop registers kept inside
a loop it does not enter, and the invariant at the new state. -/
theorem fwd' {d d' : D} {e : Event} (hI' : Inv p d') (hpos : pos d.site < pos d'.site)
    (hle : pos d'.site ≤ 20000)
    (hA : rA (pos d'.site) = true → rA (pos d.site) = true → d'.v.sc.grp = d.v.sc.grp)
    (hB : rB (pos d'.site) = true → rB (pos d.site) = true → d'.v.trip = d.v.trip)
    (hC : rC (pos d'.site) = true → rC (pos d.site) = true → d'.v.sc.grp = d.v.sc.grp) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hc := counts_le' e
  refine ⟨hI', ?_⟩
  have h1 := term_le (lo := 1999) (hi := 2037) (M := 2 ^ 32) (m := room d.v.sc.grp)
    (m' := room d'.v.sc.grp) hpos (Nat.sub_le _ _) (fun a b => by rw [hA a b])
  have h2 := term_le (lo := 2520) (hi := 2999) (M := 2 ^ 32) (m := 2 ^ 32 - v32 d.v.trip)
    (m' := 2 ^ 32 - v32 d'.v.trip) hpos (Nat.sub_le _ _) (fun a b => by rw [hB a b])
  have h3 := term_le (lo := 3707) (hi := 3745) (M := 2 ^ 32) (m := room d.v.sc.grp)
    (m' := room d'.v.sc.grp) hpos (Nat.sub_le _ _) (fun a b => by rw [hC a b])
  simp only [rank]
  omega

/-- **A loop's back edge**: both positions in one loop region, whose measure drops. -/
theorem back {d d' : D} {e : Event} (hI' : Inv p d')
    (hr : (rA (pos d.site) = true ∧ rA (pos d'.site) = true ∧
        room d'.v.sc.grp + 1 ≤ room d.v.sc.grp) ∨
      (rB (pos d.site) = true ∧ rB (pos d'.site) = true ∧
        2 ^ 32 - v32 d'.v.trip + 1 ≤ 2 ^ 32 - v32 d.v.trip) ∨
      (rC (pos d.site) = true ∧ rC (pos d'.site) = true ∧
        room d'.v.sc.grp + 1 ≤ room d.v.sc.grp)) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hc := counts_le' e
  refine ⟨hI', ?_⟩
  simp only [inR, decide_eq_true_eq] at hr
  unfold rank
  generalize pos d.site = x at hr ⊢
  generalize pos d'.site = x' at hr ⊢
  generalize room d.v.sc.grp = a at hr ⊢
  generalize room d'.v.sc.grp = a' at hr ⊢
  generalize 2 ^ 32 - v32 d.v.trip = b at hr ⊢
  generalize 2 ^ 32 - v32 d'.v.trip = b' at hr ⊢
  rcases hr with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hm⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hm⟩ |
      ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hm⟩
  · have e1 : term 1999 2037 x (2 ^ 32) a = a := by simp only [term]; split_ifs <;> omega
    have e2 : term 1999 2037 x' (2 ^ 32) a' = a' := by simp only [term]; split_ifs <;> omega
    have e3 : term 2520 2999 x (2 ^ 32) b = 2 ^ 32 := by simp only [term]; split_ifs <;> omega
    have e4 : term 2520 2999 x' (2 ^ 32) b' = 2 ^ 32 := by simp only [term]; split_ifs <;> omega
    have e5 : term 3707 3745 x (2 ^ 32) a = 2 ^ 32 := by simp only [term]; split_ifs <;> omega
    have e6 : term 3707 3745 x' (2 ^ 32) a' = 2 ^ 32 := by simp only [term]; split_ifs <;> omega
    rw [e1, e2, e3, e4, e5, e6]
    omega
  · have e1 : term 1999 2037 x (2 ^ 32) a = 0 := by simp only [term]; split_ifs <;> omega
    have e2 : term 1999 2037 x' (2 ^ 32) a' = 0 := by simp only [term]; split_ifs <;> omega
    have e3 : term 2520 2999 x (2 ^ 32) b = b := by simp only [term]; split_ifs <;> omega
    have e4 : term 2520 2999 x' (2 ^ 32) b' = b' := by simp only [term]; split_ifs <;> omega
    have e5 : term 3707 3745 x (2 ^ 32) a = 2 ^ 32 := by simp only [term]; split_ifs <;> omega
    have e6 : term 3707 3745 x' (2 ^ 32) a' = 2 ^ 32 := by simp only [term]; split_ifs <;> omega
    rw [e1, e2, e3, e4, e5, e6]
    omega
  · have e1 : term 1999 2037 x (2 ^ 32) a = 0 := by simp only [term]; split_ifs <;> omega
    have e2 : term 1999 2037 x' (2 ^ 32) a' = 0 := by simp only [term]; split_ifs <;> omega
    have e3 : term 2520 2999 x (2 ^ 32) b = 0 := by simp only [term]; split_ifs <;> omega
    have e4 : term 2520 2999 x' (2 ^ 32) b' = 0 := by simp only [term]; split_ifs <;> omega
    have e5 : term 3707 3745 x (2 ^ 32) a = a := by simp only [term]; split_ifs <;> omega
    have e6 : term 3707 3745 x' (2 ^ 32) a' = a' := by simp only [term]; split_ifs <;> omega
    rw [e1, e2, e3, e4, e5, e6]
    omega

/-- A failed poll keeps the state. -/
theorem stay {d : D} {e : Event} (hI : Inv p d) (he : e.counts = false) :
    Inv p d ∧ rank d + cOf e ≤ rank d := by
  simp [cOf, hI, he]

theorem word32_some {v : Value} {f : BitVec 64 → D} {d' : D}
    (h : word32 v f = some (some d')) : ∃ x, d' = f x := by
  unfold word32 at h
  split at h
  · simp only [Option.some.injEq] at h; exact ⟨_, h.symm⟩
  · cases h

set_option hygiene false in
/-- Close the steps of a site family whose successors are later sites with the loop registers
kept, or the same state after a failed poll. -/
local macro "mma_close" : tactic => `(tactic| (
  repeat' (first | (obtain ⟨_, rfl⟩ := word32_some hn; clear hn) | split at hn |
    (cases hn; done) | (split <;> skip));
  all_goals (try simp only [Bool.false_eq_true, ↓reduceIte] at *)
  all_goals first
    | (cases hn; done)
    | (exfalso; rename_i hx; simp at hx; done)
    | (exact fwd hI (by dsimp only; decide) (by dsimp only; decide) rfl rfl
        (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide))
    | (cases hn; exact fwd hI (by dsimp only; decide) (by dsimp only; decide) rfl rfl
        (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide))
    | (cases hn; exact stay hI (by rename_i hk hok; rw [counts_wait' hk]; simpa using hok))))

theorem step_simple {d d' : D} {e : Event} (hI : Inv p d)
    (hs : d.site = .bar1 ∨ d.site = .ldAlloc ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk ∨
      (∃ l, d.site = .relinq l ∨ d.site = .bar2 l ∨ d.site = .dealloc l ∨ d.site = .exit l))
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | ⟨l, rfl | rfl | rfl | rfl⟩ <;>
    unfold succ at hn <;> dsimp only at hn <;> (try cases l) <;> mma_close

theorem step_wt {d d' : D} {e : Event} {k : Fin 10} (hI : Inv p d) (hs : d.site = .wt k)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases k <;> mma_close

theorem step_sh {d d' : D} {e : Event} {k : Fin 14} (hI : Inv p d) (hs : d.site = .sh k)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases k <;> mma_close

theorem step_eq {d d' : D} {e : Event} {b : Fin 4} (hI : Inv p d) (hs : d.site = .eq b)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases b <;> mma_close

theorem step_qk {d d' : D} {e : Event} {b : Fin 4} {j : Fin 8}
    (hI : Inv p d) (hs : d.site = .qk b j)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases b <;> fin_cases j <;> mma_close

theorem step_ep {d d' : D} {e : Event} {b : Fin 4} (hI : Inv p d) (hs : d.site = .ep b)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases b <;> mma_close

theorem step_pv {d d' : D} {e : Event} {b : Fin 4} {j : Fin 8}
    (hI : Inv p d) (hs : d.site = .pv b j)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases b <;> fin_cases j <;> mma_close

theorem step_mw {d d' : D} {e : Event} {b : Fin 4} {ld : Bool}
    (hI : Inv p d) (hs : d.site = .mw b ld)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases b <;> cases ld <;> mma_close

theorem step_word {d d' : D} {e : Event} {k : Epilogue.Scan} (hI : Inv p d) (hs : d.site = .word k)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases k <;> mma_close

theorem step_down {d d' : D} {e : Event} {k : Epilogue.Scan} (hI : Inv p d) (hs : d.site = .down k)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases k <;> mma_close

theorem step_up {d d' : D} {e : Event} {k : Epilogue.Scan} {i : Fin 5}
    (hI : Inv p d) (hs : d.site = .up k i)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases k <;> fin_cases i <;> mma_close

theorem step_vote {d d' : D} {e : Event} {l : Bool} (hI : Inv p d) (hs : d.site = .vote l)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases l <;> mma_close

theorem step_pre {d d' : D} {e : Event} {l : Bool} (hI : Inv p d) (hs : d.site = .pre l)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases l <;> mma_close

theorem step_bcast {d d' : D} {e : Event} (hI : Inv p d) (hs : d.site = .bcast)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart] at hn
  mma_close

theorem step_ce {d d' : D} {e : Event} {c : Fin 12} (hI : Inv p d) (hs : d.site = .ce c)
    (hc : c.val ≠ 2 ∧ c.val ≠ 6) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases c <;> simp at hc <;> simp only [ceNext, passStart] at hn <;> mma_close

theorem step_cm {d d' : D} {e : Event} {c : Fin 12} (hI : Inv p d) (hs : d.site = .cm c)
    (hc : c.val ≠ 2 ∧ c.val ≠ 6) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases c <;> simp at hc <;> simp only [ceNext, passStart] at hn <;> mma_close

/-! ### The scan's totals -/

theorem batchOf_v32 (hb : p.batch < 2 ^ 22) (late : Bool) : v32 (batchOf p late) = p.batch := by
  cases late <;> simp only [batchOf, Bool.false_eq_true, ↓reduceIte, paramW] <;>
    [exact v32_ofNat (by omega); (rw [v32_r32]; exact v32_ofNat (by omega))]

theorem scanExit_site (late : Bool) (d : D) (gx cur : BitVec 64) :
    ((scanExit p late d gx cur).site = .relinq late ∨
      (scanExit p late d gx cur).site = .vote late) ∧
      (scanExit p late d gx cur).v.trip = d.v.trip := by
  unfold scanExit; split_ifs <;> simp

theorem loopHead_spec (hb : p.batch < 2 ^ 22) {late : Bool} {d : D} {grp acc : BitVec 64}
    (hg : v32 grp < 2 ^ 22) :
    let d' := loopHead p L g late d grp acc
    (((d'.site = .word (loopOf late) ∨ d'.site = .down (loopOf late)) ∧
      v32 grp + 31 < p.batch ∧ d'.v.sc.grp = grp) ∨
      d'.site = .relinq late ∨ d'.site = .vote late) ∧ d'.v.trip = d.v.trip := by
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
  simp only [d', loopHead, hc]
  by_cases h1 : p.batch ≤ v32 grp + 31
  · simp only [h1, decide_true, ↓reduceIte]
    rcases scanExit_site (p := p) late d (min32 (addi grp 31) (batchOf p late))
      (addi (ctaW L g) 1) with ⟨h | h, ht⟩
    · exact ⟨.inr (.inl h), ht⟩
    · exact ⟨.inr (.inr h), ht⟩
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

/-- **After a round's total**: the loop's next round (the group advanced by 31, from 0 after a
pass's first round), or the scan's end. -/
theorem afterTotal_spec (hb : p.batch < 2 ^ 22) {k : Epilogue.Scan} {d : D} {x : BitVec 64}
    (hI : k = .loop ∨ k = .loop2 → v32 d.v.sc.grp + 31 < p.batch) :
    let d' := afterTotal p L g k d x
    (((d'.site = .word (loopOf (scanLate k)) ∨ d'.site = .down (loopOf (scanLate k))) ∧
      v32 d'.v.sc.grp + 31 < p.batch ∧
      v32 d'.v.sc.grp = (if k = .loop ∨ k = .loop2 then v32 d.v.sc.grp + 31 else 0)) ∨
      d'.site = .relinq (scanLate k) ∨ d'.site = .vote (scanLate k)) ∧ d'.v.trip = d.v.trip := by
  intro d'
  have h0 : v32 (i32 0) = 0 := by decide
  cases k with
  | first | second =>
    simp only [d', afterTotal]
    by_cases hc : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
    · simp only [hc, ↓reduceIte]
      rcases scanExit_site (p := p) (scanLate _) (scAt d d.site fun c => { c with tot := x })
        (i32 0) (mul32 x (headsW p)) with ⟨h | h, ht⟩
      · exact ⟨.inr (.inl h), ht⟩
      · exact ⟨.inr (.inr h), ht⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases loopHead_spec (L := L) (g := g) hb (late := scanLate _)
        (d := scAt d d.site fun c => { c with tot := x }) (acc := mul32 x (headsW p))
        (grp := i32 0) (by rw [h0]; omega) with ⟨⟨hs, hl, hg⟩ | h, ht⟩
      · exact ⟨.inl ⟨hs, by rw [hg]; exact hl, by rw [hg, h0]; simp⟩, ht⟩
      · exact ⟨.inr h, ht⟩
  | loop | loop2 =>
    have hI' := hI (by simp)
    have hm := fun late => v32_min hb (late := late) hI'
    simp only [d', afterTotal]
    by_cases hc : scmp .le .s (mad32 x (headsW p) d.v.sc.acc) (ctaW L g) = true
    · simp only [hc, ↓reduceIte]
      rcases loopHead_spec (L := L) (g := g) hb (late := scanLate _)
        (d := scAt d d.site fun c => { c with tot := x })
        (acc := mad32 x (headsW p) d.v.sc.acc)
        (grp := min32 (addi d.v.sc.grp 31) (batchOf p (scanLate _))) (by rw [hm]; omega) with
        ⟨⟨hs, hl, hg⟩ | h, ht⟩
      · exact ⟨.inl ⟨hs, by rw [hg]; exact hl, by rw [hg, hm]; simp⟩, ht⟩
      · exact ⟨.inr h, ht⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases scanExit_site (p := p) (scanLate _) (scAt d d.site fun c => { c with tot := x })
        (min32 (addi d.v.sc.grp 31) (batchOf p (scanLate _))) (mad32 x (headsW p) d.v.sc.acc)
        with ⟨h | h, ht⟩
      · exact ⟨.inr (.inl h), ht⟩
      · exact ⟨.inr (.inr h), ht⟩

theorem inv_out {d : D} (hA : rA (pos d.site) = false) (hB : rB (pos d.site) = false)
    (hC : rC (pos d.site) = false) : Inv p d := by
  simp only [Inv, hA, hB, hC]; simp

set_option hygiene false in
/-- Decide a closed fact about the sites of `d` and `d'` (`hs'` names `d'`'s site). -/
local macro "mdec" : tactic => `(tactic| (
  first
    | decide
    | (dsimp only <;> decide)
    | (rw [hs'] <;> decide)
    | (dsimp only; rw [hs']; decide)
    | (rw [hs']; dsimp only; decide)))

set_option hygiene false in
/-- A region premise of `fwd'` between positions not both in the region. -/
local macro "mma_out" : tactic => `(tactic| (
  intro h1 h2
  first
    | exact absurd h1 (by mdec)
    | exact absurd h2 (by mdec)))

theorem step_total (hb : p.batch < 2 ^ 22) {d d' : D} {e : Event} {k : Epilogue.Scan}
    (hI : Inv p d) (hs : d.site = .total k) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  split at hn
  · obtain ⟨x, rfl⟩ := word32_some hn
    clear hn
    have hI' : k = .loop ∨ k = .loop2 → v32 v.sc.grp + 31 < p.batch := by
      rintro (rfl | rfl)
      · exact hI.1 (by dsimp only; decide)
      · exact hI.2.2 (by dsimp only; decide)
    obtain ⟨hsp, ht⟩ := afterTotal_spec (L := L) (g := g) (x := x) hb (d := ⟨.total k, v⟩) hI'
    generalize afterTotal p L g k ⟨.total k, v⟩ x = d' at hsp ht
    rcases hsp with ⟨hs' | hs', hl, hg⟩ | hs' | hs'
    all_goals cases k
    all_goals simp only [scanLate, loopOf, Bool.false_eq_true, ↓reduceIte] at hs'
    all_goals (try simp only [reduceCtorEq, or_false, or_true, ↓reduceIte] at hg)
    -- entering a loop from a pass's first round, leaving the scan, or a loop's back edge
    all_goals first
      | (refine fwd' ⟨fun _ => hl, fun h => absurd h (by mdec), fun _ => hl⟩
          (by mdec) (by mdec) (by mma_out) (by mma_out) (by mma_out))
      | (refine fwd' (inv_out (by mdec) (by mdec) (by mdec))
          (by mdec) (by mdec) (by mma_out) (by mma_out) (by mma_out))
      | (refine back ⟨fun _ => hl, fun h => absurd h (by mdec), fun _ => hl⟩
          (.inl ⟨by mdec, by mdec, ?_⟩)
         simp only [room]; omega)
      | (refine back ⟨fun _ => hl, fun h => absurd h (by mdec), fun _ => hl⟩
          (.inr (.inr ⟨by mdec, by mdec, ?_⟩))
         simp only [room]; omega)
  · cases hn

theorem afterTiles_site {d d0 : D} {x : BitVec 64} (h : afterTiles p L g d x = some d0) :
    (d0.site = .q0 ∨ d0.site = .relinq false) ∧ d0.v.trip = d.v.trip ∧
      d0.v.sc.grp = d.v.sc.grp := by
  unfold afterTiles at h
  dsimp only at h
  split_ifs at h <;> cases h <;> simp

theorem step_tiles {d d' : D} {e : Event} {l : Bool} (hI : Inv p d) (hs : d.site = .tiles l)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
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
          obtain ⟨hs', -, -⟩ := afterTiles_site ho
          rcases hs' with hs' | hs' <;>
          · refine fwd' (inv_out (by rw [hs']; decide) (by rw [hs']; decide)
              (by rw [hs']; decide)) ?_ ?_ ?_ ?_ ?_
            · rw [hs']; dsimp only; decide
            · rw [hs']; decide
            · intro h; rw [hs'] at h; exact absurd h (by decide)
            · intro h; rw [hs'] at h; exact absurd h (by decide)
            · intro h; rw [hs'] at h; exact absurd h (by decide)
      · simp only [↓reduceIte, Option.some.injEq] at hn
        subst hn
        exact fwd hI (by dsimp only; decide) (by dsimp only; decide) rfl rfl
          (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
    · cases hn
  · cases hn

/-! ### The pipeline loop -/

theorem enterLoop_spec (d : D) :
    let d' := enterLoop p L g d
    ((d'.site = .ce 7) ∨ (d'.site = .wt 3 ∧ v32 d'.v.trip ≤ 2 ^ 32 - 2)) ∧
      d'.v.sc.grp = d.v.sc.grp := by
  intro d'
  simp only [d', enterLoop]
  split_ifs with h
  · simp
  · refine ⟨.inr ⟨rfl, ?_⟩, rfl⟩
    simp only [scmpi, PTX.compare, decide_eq_true_eq, not_lt] at h
    have h2 : toSigned 32 (i32 2) = 2 := by decide
    rw [h2] at h
    obtain ⟨h3, -⟩ := toSigned_ge h (by omega)
    rw [v32_r32] at h3
    rw [v32_neg32 (by omega)]
    omega

theorem loopEnd_spec {d : D} (ht : v32 d.v.trip ≤ 2 ^ 32 - 2) :
    let d' := loopEnd d
    ((d'.site = .ce 7) ∨
      (d'.site = .wt 3 ∧ v32 d'.v.trip = v32 d.v.trip + 1 ∧ v32 d'.v.trip ≤ 2 ^ 32 - 2)) ∧
      d'.v.sc.grp = d.v.sc.grp := by
  intro d'
  have h1 : v32 (addi d.v.trip 1) = v32 d.v.trip + 1 := v32_addi1 (by omega)
  simp only [d', loopEnd]
  split_ifs with h
  · refine ⟨.inr ⟨rfl, h1, ?_⟩, rfl⟩
    simp only [scmpi, PTX.compare, decide_eq_true_eq] at h
    have hr : (r32 (addi d.v.trip 1)).toNat = v32 (addi d.v.trip 1) := r32_toNat _
    have hm : (i32 (-1)).toNat = 2 ^ 32 - 1 := by decide
    rw [hr, hm, h1] at h
    rw [h1]
    omega
  · exact ⟨.inl rfl, rfl⟩

set_option hygiene false in
/-- Close an `enterLoop` / `loopEnd` step. -/
local macro "mma_loop" : tactic => `(tactic| (
  first
    | (obtain ⟨hs' | ⟨hs', hb'⟩, hg⟩ := enterLoop_spec (p := p) (L := L) (g := g) _
       · refine fwd' (inv_out (by rw [hs']; decide) (by rw [hs']; decide)
           (by rw [hs']; decide)) (by rw [hs']; dsimp only; decide) (by rw [hs']; decide)
           (fun h => absurd h (by rw [hs']; decide)) (fun h => absurd h (by rw [hs']; decide))
           (fun h => absurd h (by rw [hs']; decide))
       · refine fwd' ⟨fun h => absurd h (by rw [hs']; decide), fun _ => hb',
           fun h => absurd h (by rw [hs']; decide)⟩ (by rw [hs']; dsimp only; decide)
           (by rw [hs']; decide) (fun h => absurd h (by rw [hs']; decide))
           (fun _ h => absurd h (by dsimp only; decide))
           (fun h => absurd h (by rw [hs']; decide)))
    | (have htr : v32 _ ≤ 2 ^ 32 - 2 := hI.2.1 (by dsimp only; decide)
       obtain ⟨hs' | ⟨hs', ht1, hb'⟩, hg⟩ := loopEnd_spec htr
       · refine fwd' (inv_out (by rw [hs']; decide) (by rw [hs']; decide)
           (by rw [hs']; decide)) (by rw [hs']; dsimp only; decide) (by rw [hs']; decide)
           (fun h => absurd h (by rw [hs']; decide)) (fun h => absurd h (by rw [hs']; decide))
           (fun h => absurd h (by rw [hs']; decide))
       · refine back ⟨fun h => absurd h (by rw [hs']; decide), fun _ => hb',
           fun h => absurd h (by rw [hs']; decide)⟩
           (.inr (.inl ⟨by dsimp only; decide, by rw [hs']; decide, ?_⟩))
         dsimp only at ht1 hb' ⊢
         omega)))

theorem step_ce2 {d d' : D} {e : Event} {c : Fin 12} (hI : Inv p d) (hs : d.site = .ce c)
    (hc : c.val = 2 ∨ c.val = 6) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases c <;> simp at hc <;> split at hn
  all_goals try (cases hn; done)
  all_goals split at hn
  all_goals simp only [Option.some.injEq] at hn
  all_goals subst hn
  all_goals first
    | exact fwd hI (by dsimp only; decide) (by dsimp only; decide) rfl rfl
        (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
    | (simp only [ceNext]; mma_loop)

theorem step_cm2 {d d' : D} {e : Event} {c : Fin 12} (hI : Inv p d) (hs : d.site = .cm c)
    (hc : c.val = 2 ∨ c.val = 6) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  simp only [Option.some.injEq] at hn
  subst hn
  fin_cases c <;> simp at hc <;> simp only [ceNext] <;> mma_loop

/-! ### Every step -/

/-- **Every step of the MMA warp's site machine keeps the invariant and lowers the rank by its
count.** -/
theorem step (hb : p.batch < 2 ^ 22) {d d' : D} {e : Event} (hI : Inv p d)
    (hn : succ p L g d e = some (some d')) : Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  cases hs : d.site with
  | bar1 => exact step_simple hI (.inl hs) hn
  | ldAlloc => exact step_simple hI (.inr (.inl hs)) hn
  | q0 => exact step_simple hI (.inr (.inr (.inl hs))) hn
  | q1 => exact step_simple hI (.inr (.inr (.inr (.inl hs)))) hn
  | uk => exact step_simple hI (.inr (.inr (.inr (.inr (.inl hs))))) hn
  | relinq l => exact step_simple hI (.inr (.inr (.inr (.inr (.inr ⟨l, .inl hs⟩))))) hn
  | bar2 l => exact step_simple hI (.inr (.inr (.inr (.inr (.inr ⟨l, .inr (.inl hs)⟩))))) hn
  | dealloc l =>
    exact step_simple hI (.inr (.inr (.inr (.inr (.inr ⟨l, .inr (.inr (.inl hs))⟩))))) hn
  | exit l =>
    exact step_simple hI (.inr (.inr (.inr (.inr (.inr ⟨l, .inr (.inr (.inr hs))⟩))))) hn
  | bcast => exact step_bcast hI hs hn
  | word k => exact step_word hI hs hn
  | down k => exact step_down hI hs hn
  | up k i => exact step_up hI hs hn
  | total k => exact step_total hb hI hs hn
  | vote l => exact step_vote hI hs hn
  | pre l => exact step_pre hI hs hn
  | tiles l => exact step_tiles hI hs hn
  | wt k => exact step_wt hI hs hn
  | sh k => exact step_sh hI hs hn
  | eq b => exact step_eq hI hs hn
  | qk b j => exact step_qk hI hs hn
  | ep b => exact step_ep hI hs hn
  | pv b j => exact step_pv hI hs hn
  | mw b ld => exact step_mw hI hs hn
  | ce c =>
    by_cases hc : c.val = 2 ∨ c.val = 6
    · exact step_ce2 hI hs hc hn
    · exact step_ce hI hs (by omega) hn
  | cm c =>
    by_cases hc : c.val = 2 ∨ c.val = 6
    · exact step_cm2 hI hs hc hn
    · exact step_cm hI hs (by omega) hn

/-! ### The allocation prefix and the role -/

/-- A rank above every pipeline state. -/
abbrev Big : Nat := 20000 + 10000 * (3 * 2 ^ 32) + 1

/-- The rank of a state of the MMA warp's role machine (`Mma.M`). -/
@[expose] def rankM : (Mma.M p L g).D → Nat
  | .inl s => Big + match s with | .set => 3 | .alloc => 2 | .wr => 1 | .enter => 0
  | .inr ⟨_, d⟩ => rank d

/-- The invariant of a state of the role machine. -/
@[expose] def InvM (p : Params) : (Mma.M p L g).D → Prop
  | .inl _ => True
  | .inr ⟨_, d⟩ => Inv p d

theorem inv_init : Inv p (⟨.bar1, {}⟩ : D) :=
  inv_out (by decide) (by decide) (by decide)

theorem stepM (hb : p.batch < 2 ^ 22) {x x' : (Mma.M p L g).D} {e : Event}
    (hI : InvM (L := L) (g := g) p x)
    (hn : (Mma.M p L g).next x e = some (some x')) :
    InvM (L := L) (g := g) p x' ∧ rankM x' + cOf e ≤ rankM x := by
  have hc := counts_le' e
  rcases x with s | ⟨_, d⟩
  · change ((Mma.S p L g).next s e).map (Option.map (SiteMachine.enter _ _ Start.exit)) = _ at hn
    have hinit := rank_le (⟨.bar1, {}⟩ : D)
    have hB : Big = 20000 + 10000 * (3 * 2 ^ 32) + 1 := rfl
    cases s <;> simp only [S] at hn
    · simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      simp [SiteMachine.enter, Start.exit, InvM, rankM]; omega
    · split_ifs at hn <;>
        simp only [Option.map_some, Option.some.injEq] at hn <;>
        subst hn
      · simp [SiteMachine.enter, Start.exit, InvM, rankM]; omega
      · exact ⟨inv_init, by simp only [SiteMachine.enter, Start.exit, rankM]; omega⟩
    · simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      refine ⟨inv_init, ?_⟩
      simp only [SiteMachine.enter, Start.exit, rankM]
      omega
    · cases hn
  · change ((Mma.code p L g).next d e).map
      (Option.map fun d' => (Sum.inr ⟨(), d'⟩ : (Mma.M p L g).D)) = _ at hn
    rcases hd : (Mma.code p L g).next d e with _ | _ | d'
    · rw [hd] at hn; cases hn
    · rw [hd] at hn; cases hn
    · rw [hd] at hn
      simp only [Option.map_some, Option.some.injEq] at hn
      subst hn
      exact step hb hI hd

/-- **The MMA warp's role rank.** -/
theorem roleRank (hp : Pre p L m) (g : Nat) : RoleRank p L X g .mma (Big + 3) := by
  have hb : p.batch < 2 ^ 22 := by have := hp.shape; omega
  have hinv := lift (p := p) (X := X) (R := roleCtl p L) (g := g) (i := .mma)
    (fun x _ => InvM (L := L) (g := g) p x) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ hI _ hn => (stepM hb hI hn).1)
  refine ⟨rankM, le_refl _, fun k d e d' hσ _ he hn => ?_⟩
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  exact (stepM hb (hinv k d hk hσ) hn).2

end MmaRank

/-! ## The correction warps -/

theorem v32_neg32a {x : BitVec 64} (h0 : 0 < v32 x) : v32 (neg32 x) = 2 ^ 32 - v32 x := by
  simp only [v32] at h0
  simp only [v32, neg32, r32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_neg]
  norm_num
  omega

namespace CorrRank
open _root_.PTX.Kernels.TmlFa4Fwd.Proof.Correction

/-- The sub-step that counts in a position: a vector store's elements and a load's wait. -/
@[expose] def isSub : Site → Bool
  | .fst _ _ _ | .rldw _ _ => true
  | _ => false

/-- The sub-step that counts in a position. -/
@[expose] def kOf (s : Site) (k : Fin 4) : Nat := if isSub s then k.val else 0

/-- The position of a state: four per pc, plus its sub-step. -/
@[expose] def pos (d : D) : Nat := 4 * d.site.pc + kOf d.site d.k

theorem pos_of' {d : D} {s : Site} (hs : d.site = s) (h : isSub s = false) :
    pos d = 4 * s.pc := by
  simp [pos, kOf, hs, h]

abbrev rA (x : Nat) : Bool := inR 31284 31439 x
abbrev rB (x : Nat) : Bool := inR 32024 33775 x
abbrev rC (x : Nat) : Bool := inR 36576 36731 x

abbrev room (grp : BitVec 64) : Nat := 2 ^ 32 - v32 grp

/-- **The correction warps' rank** (on the data state; the control state's is its image). -/
@[expose] def rank (d : D) : Nat :=
  (200000 - pos d) + 1000000 * term 31284 31439 (pos d) (2 ^ 32) (room d.v.sc.grp) +
    1000000 * term 32024 33775 (pos d) (2 ^ 32) (2 ^ 32 - v32 d.v.trip) +
    1000000 * term 36576 36731 (pos d) (2 ^ 32) (room d.v.sc.grp)

@[expose] def Inv (p : Params) (d : D) : Prop :=
  (rA (pos d) = true → v32 d.v.sc.grp + 31 < p.batch) ∧
  (rB (pos d) = true → v32 d.v.trip ≤ 2 ^ 32 - 2) ∧
  (rC (pos d) = true → v32 d.v.sc.grp + 31 < p.batch)

theorem rank_le (d : D) : rank d ≤ 200000 + 1000000 * (3 * 2 ^ 32) := by
  have h1 := term_le_M 31284 31439 (pos d) (2 ^ 32) (room d.v.sc.grp) (Nat.sub_le _ _)
  have h2 := term_le_M 32024 33775 (pos d) (2 ^ 32) (2 ^ 32 - v32 d.v.trip) (Nat.sub_le _ _)
  have h3 := term_le_M 36576 36731 (pos d) (2 ^ 32) (room d.v.sc.grp) (Nat.sub_le _ _)
  simp only [rank]
  omega

theorem inv_out {d : D} (hA : rA (pos d) = false) (hB : rB (pos d) = false)
    (hC : rC (pos d) = false) : Inv p d := by
  simp only [Inv, hA, hB, hC]; simp

theorem fwd' {d d' : D} {e : Event} (hI' : Inv p d') (hpos : pos d < pos d')
    (hle : pos d' ≤ 200000)
    (hA : rA (pos d') = true → rA (pos d) = true → d'.v.sc.grp = d.v.sc.grp)
    (hB : rB (pos d') = true → rB (pos d) = true → d'.v.trip = d.v.trip)
    (hC : rC (pos d') = true → rC (pos d) = true → d'.v.sc.grp = d.v.sc.grp) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hc := counts_le' e
  refine ⟨hI', ?_⟩
  have h1 := term_le (lo := 31284) (hi := 31439) (M := 2 ^ 32) (m := room d.v.sc.grp)
    (m' := room d'.v.sc.grp) hpos (Nat.sub_le _ _) (fun a b => by rw [hA a b])
  have h2 := term_le (lo := 32024) (hi := 33775) (M := 2 ^ 32) (m := 2 ^ 32 - v32 d.v.trip)
    (m' := 2 ^ 32 - v32 d'.v.trip) hpos (Nat.sub_le _ _) (fun a b => by rw [hB a b])
  have h3 := term_le (lo := 36576) (hi := 36731) (M := 2 ^ 32) (m := room d.v.sc.grp)
    (m' := room d'.v.sc.grp) hpos (Nat.sub_le _ _) (fun a b => by rw [hC a b])
  simp only [rank]
  omega

theorem fwd {d d' : D} {e : Event} (hI : Inv p d) (hpos : pos d < pos d')
    (hle : pos d' ≤ 200000) (hg : d'.v.sc.grp = d.v.sc.grp) (ht : d'.v.trip = d.v.trip)
    (hA : rA (pos d') = true → rA (pos d) = true)
    (hB : rB (pos d') = true → rB (pos d) = true)
    (hC : rC (pos d') = true → rC (pos d) = true) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  refine fwd' ?_ hpos hle (fun _ _ => hg) (fun _ _ => ht) (fun _ _ => hg)
  simp only [Inv, hg, ht] at hI ⊢
  exact ⟨fun h => hI.1 (hA h), fun h => hI.2.1 (hB h), fun h => hI.2.2 (hC h)⟩

theorem back {d d' : D} {e : Event} (hI' : Inv p d')
    (hr : (rA (pos d) = true ∧ rA (pos d') = true ∧
        room d'.v.sc.grp + 1 ≤ room d.v.sc.grp) ∨
      (rB (pos d) = true ∧ rB (pos d') = true ∧
        2 ^ 32 - v32 d'.v.trip + 1 ≤ 2 ^ 32 - v32 d.v.trip) ∨
      (rC (pos d) = true ∧ rC (pos d') = true ∧
        room d'.v.sc.grp + 1 ≤ room d.v.sc.grp)) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hc := counts_le' e
  refine ⟨hI', ?_⟩
  simp only [inR, decide_eq_true_eq] at hr
  unfold rank
  generalize pos d = x at hr ⊢
  generalize pos d' = x' at hr ⊢
  generalize room d.v.sc.grp = a at hr ⊢
  generalize room d'.v.sc.grp = a' at hr ⊢
  generalize 2 ^ 32 - v32 d.v.trip = b at hr ⊢
  generalize 2 ^ 32 - v32 d'.v.trip = b' at hr ⊢
  rcases hr with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hm⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hm⟩ |
      ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hm⟩ <;>
  · simp only [term]
    split_ifs <;> omega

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
/-- Close the steps of a correction site family whose successors are later sites with the loop
registers kept, or the same state after a failed poll. -/
local macro "corr_close" : tactic => `(tactic| (
  repeat' (first | (obtain ⟨_, rfl⟩ := word32_some hn; clear hn) |
    (simp only [Bool.false_eq_true, ↓reduceIte] at hn) | split at hn |
    (cases hn; done) | (split <;> skip));
  all_goals (try simp only [Bool.false_eq_true, ↓reduceIte] at *)
  all_goals first
    | (cases hn; done)
    | (exfalso; rename_i hx; simp at hx; done)
    | (refine fwd hI ?_ ?_ rfl rfl ?_ ?_ ?_ <;> pdec)
    | (cases hn; refine fwd hI ?_ ?_ rfl rfl ?_ ?_ ?_ <;> pdec)
    | (cases hn; exact stay hI (by rename_i hk hok; rw [counts_wait' hk]; simpa using hok))))

theorem step_setmax {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .setmax) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  corr_close

theorem step_bar1 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .bar1) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  corr_close

theorem step_arr {d d' : D} {e : Event} {a : Fin 2}
    (hI : Inv p d) (hs : d.site = .arr a) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases a <;> corr_close

theorem step_word {d d' : D} {e : Event} {c : Epilogue.Scan}
    (hI : Inv p d) (hs : d.site = .word c) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  cases c <;> corr_close

theorem step_down {d d' : D} {e : Event} {c : Epilogue.Scan}
    (hI : Inv p d) (hs : d.site = .down c) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  cases c <;> corr_close

theorem step_up {d d' : D} {e : Event} {c : Epilogue.Scan} {i : Fin 5}
    (hI : Inv p d) (hs : d.site = .up c i) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  cases c <;> fin_cases i <;> corr_close

theorem step_vote {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .vote l) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  cases l <;> corr_close

theorem step_pre {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .pre l) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  cases l <;> corr_close

theorem step_q0 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .q0) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  corr_close

theorem step_q1 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .q1) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  corr_close

theorem step_uk {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .uk) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  corr_close

theorem step_nb0 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .nb 0) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  corr_close

theorem step_free {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .free) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  corr_close

theorem step_rbar {d d' : D} {e : Event} {st : Fin 2}
    (hI : Inv p d) (hs : d.site = .rbar st) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> corr_close

theorem step_rvote {d d' : D} {e : Event} {st : Fin 2}
    (hI : Inv p d) (hs : d.site = .rvote st) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> corr_close

theorem step_rldw {d d' : D} {e : Event} {st : Fin 2} {c : Fin 8}
    (hI : Inv p d) (hs : d.site = .rldw st c) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> fin_cases c <;> fin_cases k <;> corr_close

theorem step_rst {d d' : D} {e : Event} {st : Fin 2} {c : Fin 8}
    (hI : Inv p d) (hs : d.site = .rst st c) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> fin_cases c <;> corr_close

theorem step_rwait {d d' : D} {e : Event} {st : Fin 2}
    (hI : Inv p d) (hs : d.site = .rwait st) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> corr_close

theorem step_farr0 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .farr0) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  corr_close

theorem step_fbar {d d' : D} {e : Event} {st : Fin 2}
    (hI : Inv p d) (hs : d.site = .fbar st) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> corr_close

theorem step_farr {d d' : D} {e : Event} {st : Fin 2}
    (hI : Inv p d) (hs : d.site = .farr st) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> corr_close

theorem step_fw {d d' : D} {e : Event} {st : Fin 2} {a : Fin 2}
    (hI : Inv p d) (hs : d.site = .fw st a) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> fin_cases a <;> corr_close

theorem step_fwl {d d' : D} {e : Event} {st : Fin 2} {j : Fin 16}
    (hI : Inv p d) (hs : d.site = .fwl st j) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> fin_cases j <;> corr_close

/-- **A forward step between the rounds and the second pass** (no loop region). -/
theorem mid {d d' : D} {e : Event} (h1 : 33776 ≤ pos d) (h2 : pos d < pos d')
    (h3 : pos d' ≤ 36575) : Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hc := counts_le' e
  refine ⟨?_, ?_⟩
  · simp only [Inv, inR, decide_eq_true_eq]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega
  · simp only [rank, term]
    split_ifs <;> omega

theorem fst_pc (st : Fin 2) (j : Fin 16) (h : Fin 2) :
    8464 < (Site.fst st j h).pc ∧ (Site.fst st j h).pc + 4 ≤ (Site.fst st j 1).pc + 4 ∧
      (h.val = 0 → (Site.fst st j 0).pc < (Site.fst st j 1).pc) ∧
      (Site.fst st j h).pc < (Site.fence st).pc ∧
      (j.val < 15 → (Site.fst st j h).pc < (Site.fld st (j + 1)).pc) := by
  fin_cases st <;> fin_cases j <;> fin_cases h <;> decide

set_option linter.unusedSimpArgs false in
theorem step_fst {d d' : D} {e : Event} {st : Fin 2} {j : Fin 16} {h : Fin 2}
    (hs : d.site = .fst st j h) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  obtain ⟨p1, -, p3, p4, p5⟩ := fst_pc st j h
  have hst := st.isLt
  have hfence : (Site.fence st).pc ≤ 9055 := by fin_cases st <;> decide
  have hk := k.isLt
  split_ifs at hn with h1 h2 h3
  · simp only [Option.some.injEq] at hn
    subst hn
    have hk1 : (k + 1).val = k.val + 1 := Fin.val_add_one_of_lt (by simp; omega)
    refine mid ?_ ?_ ?_ <;> simp only [pos, kOf, isSub, hk1, ↓reduceIte] <;> omega
  · simp only [Option.some.injEq] at hn
    subst hn
    obtain rfl : h = 0 := Fin.ext h2
    have := p3 rfl
    have := (fst_pc st j 1).2.2.2.1
    refine mid ?_ ?_ ?_ <;> simp only [pos, kOf, isSub, ↓reduceIte, Bool.false_eq_true] <;> omega
  · simp only [Option.some.injEq] at hn
    subst hn
    refine mid ?_ ?_ ?_ <;> simp only [pos, kOf, isSub, ↓reduceIte, Bool.false_eq_true] <;> omega
  · simp only [Option.some.injEq] at hn
    subst hn
    have := p5 (by omega)
    have hfl : (Site.fld st (j + 1)).pc ≤ 9055 := by
      fin_cases st <;> fin_cases j <;> simp at h3 ⊢ <;> decide
    refine mid ?_ ?_ ?_ <;> simp only [pos, kOf, isSub, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem step_fence {d d' : D} {e : Event} {st : Fin 2}
    (hI : Inv p d) (hs : d.site = .fence st) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> corr_close

theorem step_fdone {d d' : D} {e : Event} {st : Fin 2} {a : Fin 2}
    (hI : Inv p d) (hs : d.site = .fdone st a) (hc : ¬ (st.val = 1 ∧ a.val = 1))
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> fin_cases a <;> simp at hc <;> corr_close

theorem step_lse1 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .lse 1) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  corr_close

theorem step_wend {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .wend l) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  cases l <;> corr_close

theorem step_barEnd {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .barEnd l) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  cases l <;> corr_close

theorem step_exit {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .exit l) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  cases l <;> corr_close

theorem step_rarr {d d' : D} {e : Event} {st : Fin 2} {a : Fin 2}
    (hI : Inv p d) (hs : d.site = .rarr st a) (hc : ¬ (st.val = 1 ∧ a.val = 1))
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, afterVote, afterLse, D.ite] at hn
  fin_cases st <;> fin_cases a <;> simp at hc <;> corr_close

/-! ### The scan's totals, the rounds -/

theorem batchOf_v32 (hb : p.batch < 2 ^ 22) (late : Bool) : v32 (batchOf p late) = p.batch := by
  cases late <;> simp only [batchOf, Bool.false_eq_true, ↓reduceIte, paramW] <;>
    [exact v32_ofNat (by omega); (rw [v32_r32]; exact v32_ofNat (by omega))]

theorem scanExit_site (late : Bool) (d : D) (gx cur : BitVec 64) :
    ((scanExit p late d gx cur).site = .wend late ∨
      (scanExit p late d gx cur).site = .vote late) ∧
      (scanExit p late d gx cur).v.trip = d.v.trip ∧ (scanExit p late d gx cur).k = 0 := by
  unfold scanExit D.ite; split_ifs <;> simp

theorem loopHead_spec (hb : p.batch < 2 ^ 22) {late : Bool} {d : D} {grp acc : BitVec 64}
    (hg : v32 grp < 2 ^ 22) :
    let d' := loopHead p L g late d grp acc
    (((d'.site = .word (loopOf late) ∨ d'.site = .down (loopOf late)) ∧
      v32 grp + 31 < p.batch ∧ d'.v.sc.grp = grp) ∨
      d'.site = .wend late ∨ d'.site = .vote late) ∧ d'.v.trip = d.v.trip ∧ d'.k = 0 := by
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
      (addi (ctaW L g) 1) with ⟨h | h, ht, hk⟩
    · exact ⟨.inr (.inl h), ht, hk⟩
    · exact ⟨.inr (.inr h), ht, hk⟩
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

theorem afterTotal_spec (hb : p.batch < 2 ^ 22) {k : Epilogue.Scan} {d : D} {x : BitVec 64}
    (hI : k = .loop ∨ k = .loop2 → v32 d.v.sc.grp + 31 < p.batch) :
    let d' := afterTotal p L g k d x
    (((d'.site = .word (loopOf (scanLate k)) ∨ d'.site = .down (loopOf (scanLate k))) ∧
      v32 d'.v.sc.grp + 31 < p.batch ∧
      v32 d'.v.sc.grp = (if k = .loop ∨ k = .loop2 then v32 d.v.sc.grp + 31 else 0)) ∨
      d'.site = .wend (scanLate k) ∨ d'.site = .vote (scanLate k)) ∧ d'.v.trip = d.v.trip ∧
      d'.k = 0 := by
  intro d'
  have h0 : v32 (i32 0) = 0 := by decide
  cases k with
  | first | second =>
    simp only [d', afterTotal, D.ite]
    by_cases hc : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
    · simp only [hc, ↓reduceIte]
      rcases scanExit_site (p := p) (scanLate _) (scAt d d.site fun c => { c with tot := x })
        (i32 0) (mul32 x (headsW p)) with ⟨h | h, ht, hk⟩
      · exact ⟨.inr (.inl h), ht, hk⟩
      · exact ⟨.inr (.inr h), ht, hk⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases loopHead_spec (L := L) (g := g) hb (late := scanLate _)
        (d := scAt d d.site fun c => { c with tot := x }) (acc := mul32 x (headsW p))
        (grp := i32 0) (by rw [h0]; omega) with ⟨⟨hs, hl, hg⟩ | h, ht, hk⟩
      · exact ⟨.inl ⟨hs, by rw [hg]; exact hl, by rw [hg, h0]; simp⟩, ht, hk⟩
      · exact ⟨.inr h, ht, hk⟩
  | loop | loop2 =>
    have hI' := hI (by simp)
    have hm := fun late => v32_min hb (late := late) hI'
    simp only [d', afterTotal, D.ite]
    by_cases hc : scmp .le .s (mad32 x (headsW p) d.v.sc.acc) (ctaW L g) = true
    · simp only [hc, ↓reduceIte]
      rcases loopHead_spec (L := L) (g := g) hb (late := scanLate _)
        (d := scAt d d.site fun c => { c with tot := x })
        (acc := mad32 x (headsW p) d.v.sc.acc)
        (grp := min32 (addi d.v.sc.grp 31) (batchOf p (scanLate _))) (by rw [hm]; omega) with
        ⟨⟨hs, hl, hg⟩ | h, ht, hk⟩
      · exact ⟨.inl ⟨hs, by rw [hg]; exact hl, by rw [hg, hm]; simp⟩, ht, hk⟩
      · exact ⟨.inr h, ht, hk⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases scanExit_site (p := p) (scanLate _) (scAt d d.site fun c => { c with tot := x })
        (min32 (addi d.v.sc.grp 31) (batchOf p (scanLate _))) (mad32 x (headsW p) d.v.sc.acc)
        with ⟨h | h, ht, hk⟩
      · exact ⟨.inr (.inl h), ht, hk⟩
      · exact ⟨.inr (.inr h), ht, hk⟩

theorem enterRounds_spec (d : D) :
    let d' := enterRounds p L g d
    ((d'.site = .farr0) ∨ (d'.site = .rbar 0 ∧ v32 d'.v.trip ≤ 2 ^ 32 - 2)) ∧
      d'.v.sc.grp = d.v.sc.grp ∧ d'.k = 0 := by
  intro d'
  simp only [d', enterRounds, D.ite]
  split_ifs with h
  · simp
  · refine ⟨.inr ⟨rfl, ?_⟩, rfl, rfl⟩
    simp only [scmpi, PTX.compare, decide_eq_true_eq, not_lt] at h
    have h2 : toSigned 32 (i32 2) = 2 := by decide
    rw [h2] at h
    obtain ⟨h3, -⟩ := toSigned_ge h (by omega)
    rw [v32_r32] at h3
    dsimp only
    rw [v32_neg32a (by omega)]
    omega

theorem roundEnd_spec {d : D} (ht : v32 d.v.trip ≤ 2 ^ 32 - 2) :
    let d' := roundEnd d
    ((d'.site = .farr0) ∨
      (d'.site = .rbar 0 ∧ v32 d'.v.trip = v32 d.v.trip + 1 ∧ v32 d'.v.trip ≤ 2 ^ 32 - 2)) ∧
      d'.v.sc.grp = d.v.sc.grp ∧ d'.k = 0 := by
  intro d'
  have h1 : v32 (addi d.v.trip 1) = v32 d.v.trip + 1 := v32_addi1 (by omega)
  simp only [d', roundEnd, D.ite]
  split_ifs with h
  · refine ⟨.inr ⟨rfl, h1, ?_⟩, rfl, rfl⟩
    simp only [scmpi, PTX.compare, decide_eq_true_eq] at h
    have hr : (r32 (addi d.v.trip 1)).toNat = v32 (addi d.v.trip 1) := r32_toNat _
    have hm : (i32 (-1)).toNat = 2 ^ 32 - 1 := by decide
    rw [hr, hm, h1] at h
    dsimp only
    rw [h1]
    omega
  · exact ⟨.inl rfl, rfl, rfl⟩

set_option hygiene false in
/-- Decide a closed fact about the positions of `d` and `d'` (`hs'`, `hk'` name `d'`'s site and
sub-step). -/
local macro "cdec" : tactic => `(tactic| (
  first
    | decide
    | (simp +decide only [pos, kOf, hs', hk', ↓reduceIte] <;> decide)
    | (simp +decide only [pos, kOf, ↓reduceIte] <;> decide)
    | (simp +decide only [pos, kOf, Control.D.scheduler, Control.erase, hs', hk', ↓reduceIte] <;>
        decide)))

set_option hygiene false in
/-- A region premise of `fwd'` between positions not both in the region. -/
local macro "corr_out" : tactic => `(tactic| (
  intro h1 h2
  first
    | (refine absurd h1 ?_; cdec)
    | (refine absurd h2 ?_; cdec)))

theorem inv_out' {d : D} {s : Site} (hs : d.site = s) (hk : d.k = 0)
    (hA : rA (4 * s.pc + kOf s 0) = false) (hB : rB (4 * s.pc + kOf s 0) = false)
    (hC : rC (4 * s.pc + kOf s 0) = false) : Inv p d := by
  obtain ⟨s', v, k⟩ := d
  simp only at hs hk
  subst hs hk
  exact inv_out hA hB hC

theorem step_total (hb : p.batch < 2 ^ 22) {d d' : D} {e : Event} {c : Epilogue.Scan}
    (hI : Inv p d) (hs : d.site = .total c) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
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
      · exact hI.2.2 (by simp +decide only [pos, kOf, ↓reduceIte])
    obtain ⟨hsp, ht, hk'⟩ := afterTotal_spec (L := L) (g := g) (x := x) hb (d := ⟨.total c, v, k⟩)
      hI'
    generalize afterTotal p L g c ⟨.total c, v, k⟩ x = d' at hsp ht hk'
    rcases hsp with ⟨hs' | hs', hl, hg⟩ | hs' | hs'
    all_goals cases c
    all_goals simp only [scanLate, loopOf, Bool.false_eq_true, ↓reduceIte] at hs'
    all_goals (try simp only [reduceCtorEq, or_false, or_true, ↓reduceIte] at hg)
    -- the loop's next round: entered from the pass's first round, or its back edge
    case' inl.inl.first | inl.inr.first | inl.inl.second | inl.inr.second =>
      refine fwd' ⟨fun _ => hl, fun h => absurd h (by cdec), fun _ => hl⟩ ?_ ?_ ?_ ?_ ?_
    case' inl.inl.loop | inl.inr.loop =>
      refine back ⟨fun _ => hl, fun h => absurd h (by cdec), fun _ => hl⟩
        (.inl ⟨by cdec, by cdec, ?_⟩)
    case' inl.inl.loop2 | inl.inr.loop2 =>
      refine back ⟨fun _ => hl, fun h => absurd h (by cdec), fun _ => hl⟩
        (.inr (.inr ⟨by cdec, by cdec, ?_⟩))
    -- the scan's end
    case' inr.inl.first | inr.inr.first | inr.inl.second | inr.inr.second | inr.inl.loop |
        inr.inr.loop | inr.inl.loop2 | inr.inr.loop2 =>
      refine fwd' (inv_out' hs' hk' (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_
    all_goals first
      | cdec
      | (simp only [room]; omega)
      | corr_out
  · cases hn

theorem afterTiles_site {d d0 : D} {x : BitVec 64} (h : afterTiles p L g d x = some d0) :
    (d0.site = .q0 ∨ d0.site = .wend false) ∧ d0.k = 0 := by
  unfold afterTiles D.ite at h
  dsimp only at h
  split_ifs at h <;> cases h <;> simp

theorem step_tiles {d d' : D} {e : Event} {l : Bool} (hI : Inv p d) (hs : d.site = .tiles l)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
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
          obtain ⟨hs' | hs', hk'⟩ := afterTiles_site ho <;>
          · refine fwd' (inv_out' hs' hk' (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_
            all_goals first
              | cdec
              | corr_out
      · simp only [↓reduceIte, Option.some.injEq] at hn
        subst hn
        refine fwd hI ?_ ?_ rfl rfl ?_ ?_ ?_ <;> pdec
    · cases hn
  · cases hn

theorem step_nb1 {d d' : D} {e : Event} (hs : d.site = .nb 1)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  simp only [Option.some.injEq] at hn
  subst hn
  obtain ⟨hs' | ⟨hs', hb'⟩, hg, hk'⟩ := enterRounds_spec (p := p) (L := L) (g := g)
    (⟨.nb 1, v, k⟩ : D)
  · refine fwd' (inv_out' hs' hk' (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_
    all_goals first
      | cdec
      | corr_out
  · refine fwd' ⟨fun h => absurd h ?_, fun _ => hb', fun h => absurd h ?_⟩ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | cdec
      | corr_out

theorem step_rarr11 {d d' : D} {e : Event} (hI : Inv p d) (hs : d.site = .rarr 1 1)
    (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  simp only [Option.some.injEq] at hn
  subst hn
  have htr : v32 v.trip ≤ 2 ^ 32 - 2 := hI.2.1 (by simp +decide only [pos, kOf, ↓reduceIte])
  obtain ⟨hs' | ⟨hs', ht1, hb'⟩, hg, hk'⟩ := roundEnd_spec (d := ⟨.rarr 1 1, v, k⟩) htr
  · refine fwd' (inv_out' hs' hk' (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_
    all_goals first
      | cdec
      | corr_out
  · refine back ⟨fun h => absurd h ?_, fun _ => hb', fun h => absurd h ?_⟩
      (.inr (.inl ⟨?_, ?_, ?_⟩))
    all_goals first
      | cdec
      | (dsimp only at ht1 ⊢; omega)

/-- The sites the control machine steps itself (not through the data machine). -/
@[expose] def special : Site → Bool
  | .rscale _ | .fsum _ | .fmax _ | .rld _ _ | .fld _ _ | .lse 0 => true
  | .fdone st k => st.val == 1 && k.val == 1
  | _ => false

/-- **Every data step from a site the control machine delegates keeps the invariant and lowers
the rank by its count.** -/
theorem stepD (hb : p.batch < 2 ^ 22) {d d' : D} {e : Event} (hI : Inv p d)
    (hsp : special d.site = false) (hn : succ p L g d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  cases hs : d.site with
  | setmax => exact step_setmax hI hs hn
  | bar1 => exact step_bar1 hI hs hn
  | arr a => exact step_arr hI hs hn
  | word c => exact step_word hI hs hn
  | down c => exact step_down hI hs hn
  | up c i => exact step_up hI hs hn
  | total c => exact step_total hb hI hs hn
  | vote l => exact step_vote hI hs hn
  | pre l => exact step_pre hI hs hn
  | tiles l => exact step_tiles hI hs hn
  | q0 => exact step_q0 hI hs hn
  | q1 => exact step_q1 hI hs hn
  | uk => exact step_uk hI hs hn
  | nb a =>
    rcases a with ⟨_ | _ | _, ha⟩
    · exact step_nb0 hI hs hn
    · exact step_nb1 hs hn
    · omega
  | free => exact step_free hI hs hn
  | rbar st => exact step_rbar hI hs hn
  | rscale st => rw [hs] at hsp; cases hsp
  | rvote st => exact step_rvote hI hs hn
  | rld st c => rw [hs] at hsp; cases hsp
  | rldw st c => exact step_rldw hI hs hn
  | rst st c => exact step_rst hI hs hn
  | rwait st => exact step_rwait hI hs hn
  | rarr st a =>
    by_cases h : st.val = 1 ∧ a.val = 1
    · obtain ⟨h1, h2⟩ := h
      obtain rfl : st = 1 := Fin.ext h1
      obtain rfl : a = 1 := Fin.ext h2
      exact step_rarr11 hI hs hn
    · exact step_rarr hI hs h hn
  | farr0 => exact step_farr0 hI hs hn
  | fbar st => exact step_fbar hI hs hn
  | fsum st => rw [hs] at hsp; cases hsp
  | fmax st => rw [hs] at hsp; cases hsp
  | farr st => exact step_farr hI hs hn
  | fw st a => exact step_fw hI hs hn
  | fld st j => rw [hs] at hsp; cases hsp
  | fwl st j => exact step_fwl hI hs hn
  | fst st j h => exact step_fst hs hn
  | fence st => exact step_fence hI hs hn
  | fdone st a =>
    refine step_fdone hI hs ?_ hn
    rw [hs] at hsp
    simp only [special, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hsp
    omega
  | lse h =>
    rcases h with ⟨_ | _ | _, hh⟩
    · rw [hs] at hsp; cases hsp
    · exact step_lse1 hI hs hn
    · omega
  | wend l => exact step_wend hI hs hn
  | barEnd l => exact step_barEnd hI hs hn
  | exit l => exact step_exit hI hs hn

/-! ### The control machine -/

/-- The rank of a control state: its data image's. -/
@[expose] def rankC (d : Control.D) : Nat := rank d.scheduler

/-- The invariant of a control state. -/
@[expose] def InvC (p : Params) (d : Control.D) : Prop := Inv p d.scheduler

theorem stepC_def (hb : p.batch < 2 ^ 22) {d d' : Control.D} {e : Event}
    (hI : InvC p d) (hsp : special d.site = false)
    (hn : (succ p L g d.scheduler e).map (Option.map Control.erase) = some (some d')) :
    InvC p d' ∧ rankC d' + cOf e ≤ rankC d := by
  rcases hx : succ p L g d.scheduler e with _ | _ | x
  · rw [hx] at hn; cases hn
  · rw [hx] at hn; cases hn
  · rw [hx, Option.map_some, Option.map_some, Option.some.injEq, Option.some.injEq] at hn
    subst hn
    have h := stepD hb hI hsp hx
    exact ⟨h.1, h.2⟩

theorem afterFinal_site (d : D) :
    let d' := afterFinal p L g d
    (d'.site = .word .second ∨ d'.site = .down .second ∨ d'.site = .lse 1 ∨
      d'.site = .lse 0) ∧ d'.k = 0 := by
  intro d'
  simp only [d', afterFinal, passStart, D.ite]
  split_ifs <;> simp

theorem afterLse0_site (d : D) :
    let d' := afterLse p L g d 0
    (d'.site = .word .second ∨ d'.site = .down .second ∨ d'.site = .lse 1) ∧ d'.k = 0 := by
  intro d'
  simp only [d', afterLse, passStart, D.ite]
  split_ifs <;> simp

set_option hygiene false in
/-- Close a control step to a state of known site and sub-step outside the loop regions. -/
local macro "ctl_out" : tactic => `(tactic| (
  refine fwd' (inv_out' hs' hk' (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_ <;>
  first
    | cdec
    | corr_out))

set_option hygiene false in
/-- Close a step the control machine takes itself on a read or a Tensor Memory load. -/
local macro "ctl_sp" : tactic => `(tactic| (
  dsimp only at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    first
      | (refine mid ?_ ?_ ?_ <;>
          (simp +decide only [pos, kOf, ↓reduceIte, Control.D.scheduler]; done))
      | (refine fwd hI ?_ ?_ rfl rfl ?_ ?_ ?_ <;>
          (simp +decide only [pos, kOf, ↓reduceIte, Control.D.scheduler]; done))
  · cases hn))

/-- **Every step of the correction warps' control machine keeps the invariant and lowers the
rank by its count.** -/
theorem stepC (hb : p.batch < 2 ^ 22) {d d' : Control.D} {e : Event} (hI : InvC p d)
    (hn : Control.succ p L g d e = some (some d')) :
    InvC p d' ∧ rankC d' + cOf e ≤ rankC d := by
  by_cases hsp : special d.site = false
  · refine stepC_def (L := L) (g := g) hb hI hsp ?_
    obtain ⟨s, v, k⟩ := d
    unfold Control.succ at hn
    cases s <;> simp only [special] at hsp
    case fdone st a =>
      fin_cases st <;> fin_cases a <;> simp at hsp <;> exact hn
    case lse h =>
      fin_cases h
      · simp at hsp
      · exact hn
    all_goals first
      | exact hn
      | cases hsp
  · obtain ⟨s, v, k⟩ := d
    simp only [Bool.not_eq_false] at hsp
    unfold Control.succ at hn
    cases s <;> simp only [special] at hsp
    all_goals try (cases hsp; done)
    case fdone st a =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hsp
      obtain rfl : st = 1 := Fin.ext hsp.1
      obtain rfl : a = 1 := Fin.ext hsp.2
      dsimp only at hn
      simp only [Option.some.injEq] at hn
      subst hn
      obtain ⟨hs' | hs' | hs' | hs', hk'⟩ := afterFinal_site (p := p) (L := L) (g := g)
        (⟨.fdone 1 1, v, k⟩ : Control.D).scheduler
      all_goals generalize afterFinal p L g (⟨.fdone 1 1, v, k⟩ : Control.D).scheduler = X
        at hs' hk' ⊢
      all_goals
        refine fwd' (inv_out' hs' hk' (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_ <;>
        first
          | cdec
          | corr_out
    case lse h =>
      by_cases h0 : h = 0
      swap
      · exfalso; revert hsp; fin_cases h <;> simp_all
      subst h0
      dsimp only at hn
      simp only [Option.some.injEq] at hn
      subst hn
      obtain ⟨hs' | hs' | hs', hk'⟩ := afterLse0_site (p := p) (L := L) (g := g)
        (⟨.lse 0, v, k⟩ : Control.D).scheduler
      all_goals generalize afterLse p L g (⟨.lse 0, v, k⟩ : Control.D).scheduler 0 = X
        at hs' hk' ⊢
      all_goals
        refine fwd' (inv_out' hs' hk' (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_ <;>
        first
          | cdec
          | corr_out
    case rscale st => fin_cases st <;> ctl_sp
    case fsum st => fin_cases st <;> ctl_sp
    case fmax st => fin_cases st <;> ctl_sp
    case rld st c => fin_cases st <;> fin_cases c <;> ctl_sp
    case fld st j => fin_cases st <;> fin_cases j <;> ctl_sp

theorem inv_init : InvC p (⟨.setmax, {}, 0⟩ : Control.D) :=
  inv_out (by decide) (by decide) (by decide)

/-- **The correction warps' role rank.** -/
theorem roleRank (hp : Pre p L m) (g : Nat) :
    RoleRank p L X g .correction (200000 + 1000000 * (3 * 2 ^ 32)) := by
  have hb : p.batch < 2 ^ 22 := by have := hp.shape; omega
  have hinv := lift (p := p) (X := X) (R := roleCtl p L) (g := g) (i := .correction)
    (fun d _ => InvC p d) (fun _ _ _ _ _ _ => inv_init)
    (fun _ _ _ _ _ hI _ hn => (stepC hb hI hn).1)
  refine ⟨rankC, rank_le _, fun k d e d' hσ _ he hn => ?_⟩
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  exact (stepC hb (hinv k d hk hσ) hn).2

end CorrRank

/-! ## The bound with the MMA and correction ranks discharged -/

/-- **`Contract.bound` from the softmax and loader ranks** (the output warp's, the MMA warp's
and the correction warps' are proved: `EpiRank`, `MmaRank`, `CorrRank`). -/
theorem bound_of_soft_ld (hp : Pre p L m) (B : Nat)
    (ht : ∀ X, Consistent L kernel Assumptions.all m X → Frame.Tracked (ctl p L) X)
    (hsoft : ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads, warp L g < 8 →
      RoleRank p L X g .softmax B)
    (hld : ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads, ∀ b : Bool,
      warp L g = (if b then 15 else 14) → RoleRank p L X g (.loader b) B) :
    ∃ n, ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads,
      (X.tr g).countP Event.counts ≤ n := by
  let B' := max B (max (MmaRank.Big + 3) (200000 + 1000000 * (3 * 2 ^ 32)))
  have h1 : B ≤ B' := le_max_left _ _
  have h2 : MmaRank.Big + 3 ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 200000 + 1000000 * (3 * 2 ^ 32) ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
  exact bound hp B' ht (fun X hX g hg hw => (hsoft X hX g hg hw).mono h1)
    (fun X _ g _ _ _ => (CorrRank.roleRank hp g).mono h3)
    (fun X _ g _ _ => (MmaRank.roleRank hp g).mono h2)
    (fun X hX g hg b hw => (hld X hX g hg b hw).mono h1)

/-! ## The loader warps -/

namespace LdRank
open _root_.PTX.Kernels.TmlFa4Fwd.Proof.Loader

variable {g w : Nat}

/-- Whether a site is an address load (whose sub-step counts in its position). -/
@[expose] def isLw : Site → Bool
  | .lw _ _ _ => true
  | _ => false

/-- The sub-step that counts in a position. -/
@[expose] def kOf (s : Site) (k : Fin 2) : Nat := if isLw s then k.val else 0

/-- The position of a site: eight per pc, the page-table and pointer loops' rounds placed in
program order (their two rounds share the pcs). -/
@[expose] def base : Site → Nat
  | .pgLd per it => 8 * (Site.pgLd per it).pc + 3 * it.val
  | .pgSt per it => 8 * (Site.pgLd per it).pc + 3 * it.val + 1
  | .rwSt per it => 8 * (Site.pgLd per it).pc + 3 * it.val + 2
  | .ptP per v it => 8 * ptPPc (pk per v) + 3 * it.val
  | .ptR per v it => 8 * ptPPc (pk per v) + 3 * it.val + 1
  | .ptS per v it => 8 * ptPPc (pk per v) + 3 * it.val + 2
  | s => 8 * s.pc

/-- The position of a state. -/
@[expose] def pos (d : D) : Nat := base d.site + kOf d.site d.k

/-- The first scan loop's region. -/
abbrev rA (x : Nat) : Bool := inR 1960 2264 x
/-- The warm rounds' region. -/
abbrev rW (x : Nat) : Bool := inR 7568 10736 x
/-- The steady rounds' region. -/
abbrev rS (x : Nat) : Bool := inR 11328 13880 x
/-- The second scan loop's region. -/
abbrev rC (x : Nat) : Bool := inR 14440 14744 x

/-- The rounds a scan loop still has room for. -/
abbrev room (grp : BitVec 64) : Nat := 2 ^ 32 - v32 grp

/-- The warm rounds left: the distance of the round counter's successor to the warm count. -/
@[expose] def mW (v : V) : Nat := (v32 (warmRounds v) + (2 ^ 32 - 1) - v32 v.rnd) % 2 ^ 32

/-- The steady rounds left. -/
@[expose] def mS (v : V) : Nat := (toSigned 32 v.su.r31 - toSigned 32 v.rnd).toNat

/-- **The loader warps' rank.** -/
@[expose] def rank (d : D) : Nat :=
  (100000 - pos d) + 100000 * term 1960 2264 (pos d) (2 ^ 32) (room d.v.sc.grp) +
    100000 * term 7568 10736 (pos d) (2 ^ 32) (mW d.v) +
    100000 * term 11328 13880 (pos d) (2 ^ 32) (mS d.v) +
    100000 * term 14440 14744 (pos d) (2 ^ 32) (room d.v.sc.grp)

/-- The loops' invariants. -/
@[expose] def Inv (p : Params) (d : D) : Prop :=
  (rA (pos d) = true → v32 d.v.sc.grp + 31 < p.batch) ∧
  (rS (pos d) = true → toSigned 32 d.v.rnd < toSigned 32 d.v.su.r31) ∧
  (rC (pos d) = true → v32 d.v.sc.grp + 31 < p.batch)

theorem toSigned_bd (x : BitVec 64) : -2 ^ 31 ≤ toSigned 32 x ∧ toSigned 32 x < 2 ^ 31 := by
  simp only [toSigned]
  have := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  split_ifs <;> omega

theorem toSigned_r32 (x : BitVec 64) : toSigned 32 (r32 x) = toSigned 32 x := by
  simp only [toSigned, r32_toNat, v32, Nat.mod_mod]

theorem v32_addi1' (x : BitVec 64) : v32 (addi x 1) = (v32 x + 1) % 2 ^ 32 := by
  simp only [v32, addi, r32, i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt]
  norm_num

theorem toSigned_addi1 {x y : BitVec 64} (h : toSigned 32 x < toSigned 32 y) :
    toSigned 32 (addi x 1) = toSigned 32 x + 1 := by
  have hy := (toSigned_bd y).2
  have h1 := v32_addi1' x
  simp only [v32] at h1
  simp only [toSigned] at h hy ⊢
  rw [h1]
  have := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  split_ifs at h ⊢ <;> omega

theorem mS_le (v : V) : mS v ≤ 2 ^ 32 := by
  have h1 := toSigned_bd v.su.r31
  have h2 := toSigned_bd v.rnd
  simp only [mS]
  omega

theorem mW_le (v : V) : mW v ≤ 2 ^ 32 := by
  simp only [mW]
  have := Nat.mod_lt (v32 (warmRounds v) + (2 ^ 32 - 1) - v32 v.rnd) (show 0 < 2 ^ 32 by decide)
  omega

theorem rank_le (d : D) : rank d ≤ 100000 + 100000 * (4 * 2 ^ 32) := by
  have h1 := term_le_M 1960 2264 (pos d) (2 ^ 32) (room d.v.sc.grp) (Nat.sub_le _ _)
  have h2 := term_le_M 7568 10736 (pos d) (2 ^ 32) (mW d.v) (mW_le _)
  have h3 := term_le_M 11328 13880 (pos d) (2 ^ 32) (mS d.v) (mS_le _)
  have h4 := term_le_M 14440 14744 (pos d) (2 ^ 32) (room d.v.sc.grp) (Nat.sub_le _ _)
  simp only [rank]
  omega

theorem inv_out {d : D} (hA : rA (pos d) = false) (hS : rS (pos d) = false)
    (hC : rC (pos d) = false) : Inv p d := by
  simp only [Inv, hA, hS, hC]; simp

/-- **A forward step that may enter a loop.** -/
theorem fwd' {d d' : D} {e : Event} (hI' : Inv p d') (hpos : pos d < pos d')
    (hle : pos d' ≤ 100000)
    (hA : rA (pos d') = true → rA (pos d) = true → d'.v.sc.grp = d.v.sc.grp)
    (hW : rW (pos d') = true → rW (pos d) = true → mW d'.v = mW d.v)
    (hS : rS (pos d') = true → rS (pos d) = true → mS d'.v = mS d.v)
    (hC : rC (pos d') = true → rC (pos d) = true → d'.v.sc.grp = d.v.sc.grp) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hc := counts_le' e
  refine ⟨hI', ?_⟩
  have h1 := term_le (lo := 1960) (hi := 2264) (M := 2 ^ 32) (m := room d.v.sc.grp)
    (m' := room d'.v.sc.grp) hpos (Nat.sub_le _ _) (fun a b => by rw [hA a b])
  have h2 := term_le (lo := 7568) (hi := 10736) (M := 2 ^ 32) (m := mW d.v)
    (m' := mW d'.v) hpos (mW_le _) (fun a b => by rw [hW a b])
  have h3 := term_le (lo := 11328) (hi := 13880) (M := 2 ^ 32) (m := mS d.v)
    (m' := mS d'.v) hpos (mS_le _) (fun a b => by rw [hS a b])
  have h4 := term_le (lo := 14440) (hi := 14744) (M := 2 ^ 32) (m := room d.v.sc.grp)
    (m' := room d'.v.sc.grp) hpos (Nat.sub_le _ _) (fun a b => by rw [hC a b])
  simp only [rank]
  omega

/-- **A forward step** keeping the loop registers, entering no loop with an invariant. -/
theorem fwd {d d' : D} {e : Event} (hI : Inv p d) (hpos : pos d < pos d')
    (hle : pos d' ≤ 100000) (hg : d'.v.sc.grp = d.v.sc.grp) (hr : d'.v.rnd = d.v.rnd)
    (hsu : d'.v.su = d.v.su)
    (hA : rA (pos d') = true → rA (pos d) = true)
    (hS : rS (pos d') = true → rS (pos d) = true)
    (hC : rC (pos d') = true → rC (pos d) = true) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  refine fwd' ?_ hpos hle (fun _ _ => hg) (fun _ _ => by simp only [mW, warmRounds, hr, hsu])
    (fun _ _ => by simp only [mS, hr, hsu]) (fun _ _ => hg)
  simp only [Inv, hg, hr, hsu] at hI ⊢
  exact ⟨fun h => hI.1 (hA h), fun h => hI.2.1 (hS h), fun h => hI.2.2 (hC h)⟩

theorem term_in' {lo hi x M m : Nat} (h1 : lo ≤ x) (h2 : x ≤ hi) : term lo hi x M m = m := by
  simp only [term]; split_ifs <;> omega

theorem term_out' {lo hi x x' M m m' : Nat}
    (h : (x < lo ∧ x' < lo) ∨ (hi < x ∧ hi < x' ∧ lo ≤ hi)) :
    term lo hi x M m = term lo hi x' M m' := by
  simp only [term]; split_ifs <;> omega

/-- **A loop's back edge**: both positions in one loop region, whose measure drops. -/
theorem back {d d' : D} {e : Event} (hI' : Inv p d')
    (hr : (rA (pos d) = true ∧ rA (pos d') = true ∧
        room d'.v.sc.grp + 1 ≤ room d.v.sc.grp) ∨
      (rW (pos d) = true ∧ rW (pos d') = true ∧ mW d'.v + 1 ≤ mW d.v) ∨
      (rS (pos d) = true ∧ rS (pos d') = true ∧ mS d'.v + 1 ≤ mS d.v) ∨
      (rC (pos d) = true ∧ rC (pos d') = true ∧
        room d'.v.sc.grp + 1 ≤ room d.v.sc.grp)) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hc := counts_le' e
  refine ⟨hI', ?_⟩
  simp only [inR, decide_eq_true_eq] at hr
  unfold rank
  generalize pos d = x at hr ⊢
  generalize pos d' = x' at hr ⊢
  generalize room d.v.sc.grp = a at hr ⊢
  generalize room d'.v.sc.grp = a' at hr ⊢
  generalize mW d.v = b at hr ⊢
  generalize mW d'.v = b' at hr ⊢
  generalize mS d.v = c at hr ⊢
  generalize mS d'.v = c' at hr ⊢
  rcases hr with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hm⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hm⟩ |
      ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hm⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hm⟩
  · rw [term_in' h1 h2, term_in' h3 h4, term_out' (lo := 7568) (hi := 10736) (x := x) (x' := x')
      (m := b) (m' := b') (by omega), term_out' (lo := 11328) (hi := 13880) (x := x) (x' := x')
      (m := c) (m' := c') (by omega), term_out' (lo := 14440) (hi := 14744) (x := x) (x' := x')
      (m := a) (m' := a') (by omega)]
    omega
  · rw [term_in' h1 h2, term_in' h3 h4, term_out' (lo := 1960) (hi := 2264) (x := x) (x' := x')
      (m := a) (m' := a') (by omega), term_out' (lo := 11328) (hi := 13880) (x := x) (x' := x')
      (m := c) (m' := c') (by omega), term_out' (lo := 14440) (hi := 14744) (x := x) (x' := x')
      (m := a) (m' := a') (by omega)]
    omega
  · rw [term_in' h1 h2, term_in' h3 h4, term_out' (lo := 1960) (hi := 2264) (x := x) (x' := x')
      (m := a) (m' := a') (by omega), term_out' (lo := 7568) (hi := 10736) (x := x) (x' := x')
      (m := b) (m' := b') (by omega), term_out' (lo := 14440) (hi := 14744) (x := x) (x' := x')
      (m := a) (m' := a') (by omega)]
    omega
  · rw [term_in' h1 h2, term_in' h3 h4, term_out' (lo := 1960) (hi := 2264) (x := x) (x' := x')
      (m := a) (m' := a') (by omega), term_out' (lo := 7568) (hi := 10736) (x := x) (x' := x')
      (m := b) (m' := b') (by omega), term_out' (lo := 11328) (hi := 13880) (x := x) (x' := x')
      (m := c) (m' := c') (by omega)]
    omega

/-- A failed poll keeps the state. -/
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
local macro "ldec" : tactic => `(tactic| (
  first
    | decide
    | (simp +decide only [pos, kOf, scAt, D.mk', ↓reduceIte] <;> decide)))

set_option hygiene false in
/-- Close the steps of a loader site family whose successors are later sites with the loop
registers kept, or the same state after a failed poll. -/
local macro "ld_close" : tactic => `(tactic| (
  repeat' (first | (obtain ⟨_, rfl⟩ := word32_some hn; clear hn) |
    (simp only [Bool.false_eq_true, ↓reduceIte] at hn) | split at hn |
    (cases hn; done) | (split <;> skip));
  all_goals (try simp only [Bool.false_eq_true, ↓reduceIte] at *)
  all_goals first
    | (cases hn; done)
    | (exfalso; rename_i hx; simp at hx; done)
    | (refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ ?_ <;> ldec)
    | (cases hn; refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ ?_ <;> ldec)
    | (cases hn; exact stay hI (by rw [counts_wait' ‹e.kind = _›]; simp_all))))

theorem step_word {d d' : D} {e : Event} {c : Epilogue.Scan}
    (hI : Inv p d) (hs : d.site = .word c) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases c <;> ld_close

theorem step_cp_prime {d d' : D} {e : Event} {b : Bool} {i : Fin 16} {c : Fin 2}
    (hI : Inv p d) (hs : d.site = .cp .prime b i c) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases b <;> fin_cases i <;> fin_cases c <;> ld_close

theorem step_cp_warm {d d' : D} {e : Event} {b : Bool} {i : Fin 16} {c : Fin 2}
    (hI : Inv p d) (hs : d.site = .cp .warm b i c) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases b <;> fin_cases i <;> fin_cases c <;> ld_close

theorem step_cp_steady {d d' : D} {e : Event} {b : Bool} {i : Fin 16} {c : Fin 2}
    (hI : Inv p d) (hs : d.site = .cp .steady b i c) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases b <;> fin_cases i <;> fin_cases c <;> ld_close

theorem step_cp {d d' : D} {e : Event} {per : Per} {b : Bool} {i : Fin 16} {c : Fin 2}
    (hI : Inv p d) (hs : d.site = .cp per b i c) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  cases per
  · exact step_cp_prime hI hs hn
  · exact step_cp_warm hI hs hn
  · exact step_cp_steady hI hs hn

theorem step_setmax {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .setmax) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [passStart, D.ite] at hn
  ld_close
theorem step_down {d d' : D} {e : Event} {c : Epilogue.Scan}
    (hI : Inv p d) (hs : d.site = .down c) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases c <;> ld_close
theorem step_up {d d' : D} {e : Event} {c : Epilogue.Scan} {j : Fin 5}
    (hI : Inv p d) (hs : d.site = .up c j) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases c <;> fin_cases j <;> ld_close
theorem step_vote {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .vote l) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [D.ite] at hn
  cases l <;> ld_close
theorem step_pre {d d' : D} {e : Event} {l : Bool}
    (hI : Inv p d) (hs : d.site = .pre l) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases l <;> ld_close
theorem step_q0 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .q0) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  ld_close
theorem step_q1 {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .q1) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  ld_close
theorem step_pgLd {d d' : D} {e : Event} {per : Per} {it : Fin 2}
    (hI : Inv p d) (hs : d.site = .pgLd per it) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases per <;> fin_cases it <;> ld_close
theorem step_pgSt {d d' : D} {e : Event} {per : Per} {it : Fin 2}
    (hI : Inv p d) (hs : d.site = .pgSt per it) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases per <;> fin_cases it <;> ld_close
theorem step_slot {d d' : D} {e : Event} {per : Per} {b : Bool}
    (hI : Inv p d) (hs : d.site = .slot per b) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases per <;> cases b <;> ld_close
theorem step_ptP {d d' : D} {e : Event} {per : Per} {b : Bool} {it : Fin 2}
    (hI : Inv p d) (hs : d.site = .ptP per b it) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases per <;> cases b <;> fin_cases it <;> ld_close
theorem step_ptR {d d' : D} {e : Event} {per : Per} {b : Bool} {it : Fin 2}
    (hI : Inv p d) (hs : d.site = .ptR per b it) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases per <;> cases b <;> fin_cases it <;> ld_close
theorem step_ptS {d d' : D} {e : Event} {per : Per} {b : Bool} {it : Fin 2}
    (hI : Inv p d) (hs : d.site = .ptS per b it) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases per <;> cases b <;> fin_cases it <;> simp +decide only [pkStart] at hn <;> ld_close
theorem step_xl {d d' : D} {e : Event} {per : Per} {b : Bool} {i : Fin 16}
    (hI : Inv p d) (hs : d.site = .xl per b i) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases per <;> cases b <;> fin_cases i <;> ld_close
theorem step_xh {d d' : D} {e : Event} {per : Per} {b : Bool} {i : Fin 16}
    (hI : Inv p d) (hs : d.site = .xh per b i) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases per <;> cases b <;> fin_cases i <;> ld_close
theorem step_commit {d d' : D} {e : Event} {per : Per} {b : Bool}
    (hI : Inv p d) (hs : d.site = .commit per b) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases per <;> cases b <;> ld_close
theorem step_tw {d d' : D} {e : Event} {t : Fin 7}
    (hI : Inv p d) (hs : d.site = .tw t) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases t <;> ld_close
theorem step_ta {d d' : D} {e : Event} {t : Fin 7}
    (hI : Inv p d) (hs : d.site = .ta t) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  fin_cases t <;> ld_close
theorem step_dw {d d' : D} {e : Event} {j : Fin 3}
    (hI : Inv p d) (hs : d.site = .dw j) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [toExit, dwNext, D.ite] at hn
  fin_cases j <;> ld_close
theorem step_dq {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .dq) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  ld_close
theorem step_de {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .de) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [toExit] at hn
  ld_close
theorem step_da {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .da) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only [toExit] at hn
  ld_close
theorem step_exit {d d' : D} {e : Event}
    (hI : Inv p d) (hs : d.site = .exit) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  ld_close


/-! ### Composite successors -/

set_option hygiene false in
/-- Decide a closed fact about the positions of `d` and `d'` (`hs'`, `hk'` name `d'`'s site and
sub-step). -/
local macro "lcdec" : tactic => `(tactic| (
  first
    | decide
    | (simp +decide only [pos, kOf, hs', hk', ↓reduceIte] <;> decide)
    | (simp +decide only [pos, kOf, scAt, D.mk', ↓reduceIte] <;> decide)))

set_option hygiene false in
/-- A region premise of `fwd'` between positions not both in the region. -/
local macro "ld_out" : tactic => `(tactic| (
  intro h1 h2
  first
    | (refine absurd h1 ?_; lcdec)
    | (refine absurd h2 ?_; lcdec)))

theorem inv_out' {d : D} {s : Site} (hs : d.site = s) (hk : d.k = 0)
    (hA : rA (base s + kOf s 0) = false) (hS : rS (base s + kOf s 0) = false)
    (hC : rC (base s + kOf s 0) = false) : Inv p d := by
  obtain ⟨s', v, k⟩ := d
  simp only at hs hk
  subst hs hk
  exact inv_out hA hS hC

theorem iteS_spec (c : Bool) (a b : D) :
    (c = true ∧ D.iteS c a b = ⟨a.site, a.v, 0⟩) ∨
      (c = false ∧ D.iteS c a b = ⟨b.site, b.v, 0⟩) := by
  cases c <;> simp [D.iteS]

theorem pgEnter_cases (d : D) (per : Per) (it : Fin 2) :
    pgEnter p L g d per it = D.mk' (.pgSt per it) { d.v with pw := i32 0 } ∨
      pgEnter p L g d per it = D.mk' (.pgLd per it) d.v := by
  unfold pgEnter
  rcases iteS_spec (rowCond p L g d.v per it) (D.mk' (.pgSt per it) { d.v with pw := i32 0 })
    (D.mk' (.pgLd per it) d.v) with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp

theorem passStart_cases (late : Bool) (d : D) :
    passStart p L g late d =
        scAt d (.down (if late then .second else .first)) (fun c => { c with w := i32 0 }) ∨
      passStart p L g late d = D.mk' (.word (if late then .second else .first)) d.v := by
  unfold passStart D.ite
  split <;> simp

theorem pgEnter_site (d : D) (per : Per) (it : Fin 2) :
    ((pgEnter p L g d per it).site = .pgSt per it ∨
      (pgEnter p L g d per it).site = .pgLd per it) ∧
      (pgEnter p L g d per it).k = 0 ∧ (pgEnter p L g d per it).v.rnd = d.v.rnd ∧
      (pgEnter p L g d per it).v.su = d.v.su ∧ (pgEnter p L g d per it).v.sc = d.v.sc := by
  rcases pgEnter_cases (p := p) (L := L) (g := g) d per it with h | h <;> rw [h] <;> simp

/-- The states the warm rounds' and the prime block's tails lead to: the second scheduler pass,
or the steady rounds (with their invariant). -/
@[expose] def TailOut (d : D) : Prop :=
  d.k = 0 ∧ (d.site = .word .second ∨ d.site = .down .second ∨
    ((d.site = .pgSt .steady 0 ∨ d.site = .pgLd .steady 0) ∧
      toSigned 32 d.v.rnd < toSigned 32 d.v.su.r31))

theorem tailOut_k0 {d : D} (h : TailOut d) : TailOut ⟨d.site, d.v, 0⟩ := ⟨rfl, h.2⟩

theorem afterTail_spec (d : D) : TailOut (afterTail p L g d) := by
  unfold afterTail
  rcases iteS_spec (scmp .ge .s (warmRounds d.v) d.v.su.r31) _ _ with ⟨hc, h⟩ | ⟨hc, h⟩ <;>
    rw [h]
  · rcases passStart_cases (p := p) (L := L) (g := g) true
      (D.mk' d.site { d.v with rnd := warmRounds d.v }) with h' | h' <;>
      rw [h'] <;> simp [TailOut]
  · have hlt : toSigned 32 (warmRounds d.v) < toSigned 32 d.v.su.r31 := by
      simp only [scmp, PTX.compare, toSigned_r32, ge_iff_le, decide_eq_false_iff_not,
        not_le] at hc
      exact hc
    rcases pgEnter_cases (p := p) (L := L) (g := g)
      (D.mk' d.site { d.v with rnd := warmRounds d.v }) .steady 0 with h' | h' <;>
      rw [h'] <;> simp [TailOut, hlt]

theorem afterWarm_spec (d : D) :
    TailOut (afterWarm p L g w d) ∨
      ((afterWarm p L g w d).site = .tw 6 ∧ (afterWarm p L g w d).k = 0) := by
  unfold afterWarm
  rcases iteS_spec (not14 w || !(scmpi .gt .s (blocks p L g d.v) 10 &&
      scmpi .lt .s d.v.su.r29 0)) _ _ with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact .inl (tailOut_k0 (afterTail_spec d))
  · exact .inr ⟨rfl, rfl⟩

theorem afterPrime_spec (d : D) :
    TailOut (afterPrime p L g w d) ∨
      ((afterPrime p L g w d).site = .tw 6 ∧ (afterPrime p L g w d).k = 0) ∨
      (((afterPrime p L g w d).site = .pgSt .warm 0 ∨
        (afterPrime p L g w d).site = .pgLd .warm 0) ∧ (afterPrime p L g w d).k = 0) := by
  unfold afterPrime
  rcases iteS_spec (scmpi .lt .s (blocks p L g d.v) 2) _ _ with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · rcases afterWarm_spec (p := p) (L := L) (g := g) (w := w) (D.mk' d.site
      { d.v with slot := i32 2, par := i32 1, r56 := addi (blocks p L g d.v) (-2) }) with
      h' | ⟨h', -⟩
    · exact .inl (tailOut_k0 h')
    · exact .inr (.inl ⟨h', rfl⟩)
  · exact .inr (.inr ⟨(pgEnter_site (p := p) (L := L) (g := g) _ _ _).1, rfl⟩)

theorem mW_round {v v' : V} (hsu : v'.su = v.su) (hr : v'.rnd = addi v.rnd 1)
    (hc : scmp .ne .b (addi v.rnd 1) (warmRounds v) = true) : mW v' + 1 ≤ mW v := by
  have h1 := v32_addi1' v.rnd
  have h2 := v32_lt v.rnd
  have h3 := v32_lt (warmRounds v)
  simp only [scmp, PTX.compare, r32_toNat, ne_eq, decide_eq_true_eq] at hc
  have hw : warmRounds v' = warmRounds v := by simp only [warmRounds, hsu]
  simp only [mW, hw, hr]
  generalize v32 (warmRounds v) = a at *
  generalize v32 v.rnd = x at *
  rw [h1] at hc ⊢
  have hc' : (x + 1) % 2 ^ 32 ≠ a := fun h => hc (by rw [h])
  omega

theorem warmEnd_spec (d : D) :
    (TailOut (warmEnd p L g w d) ∨
      ((warmEnd p L g w d).site = .tw 6 ∧ (warmEnd p L g w d).k = 0)) ∨
      (((warmEnd p L g w d).site = .pgSt .warm 0 ∨ (warmEnd p L g w d).site = .pgLd .warm 0) ∧
        (warmEnd p L g w d).k = 0 ∧ mW (warmEnd p L g w d).v + 1 ≤ mW d.v) := by
  unfold warmEnd
  rcases iteS_spec (scmp .ne .b (addi d.v.rnd 1) (warmRounds d.v)) _ _ with
    ⟨hc, h⟩ | ⟨-, h⟩ <;>
    rw [h]
  · right
    rcases pgEnter_cases (p := p) (L := L) (g := g) (D.mk' d.site (roundV d.v)) .warm 0 with
      h' | h' <;> rw [h'] <;>
      exact ⟨by simp, rfl, mW_round rfl rfl hc⟩
  · left
    rcases afterWarm_spec (p := p) (L := L) (g := g) (w := w) (D.mk' d.site (roundV d.v)) with
      h' | ⟨h', -⟩
    · exact .inl (tailOut_k0 h')
    · exact .inr ⟨h', rfl⟩

theorem steadyEnd_spec (d : D) (hI : toSigned 32 d.v.rnd < toSigned 32 d.v.su.r31) :
    (((steadyEnd p L g d).site = .word .second ∨ (steadyEnd p L g d).site = .down .second) ∧
      (steadyEnd p L g d).k = 0) ∨
      (((steadyEnd p L g d).site = .pgSt .steady 0 ∨
        (steadyEnd p L g d).site = .pgLd .steady 0) ∧ (steadyEnd p L g d).k = 0 ∧
        toSigned 32 (steadyEnd p L g d).v.rnd < toSigned 32 (steadyEnd p L g d).v.su.r31 ∧
        mS (steadyEnd p L g d).v + 1 ≤ mS d.v) := by
  unfold steadyEnd
  rcases iteS_spec (scmp .lt .s (addi d.v.rnd 1) d.v.su.r31) _ _ with ⟨hc, h⟩ | ⟨-, h⟩ <;>
    rw [h]
  · right
    have hlt : toSigned 32 (addi d.v.rnd 1) < toSigned 32 d.v.su.r31 := by
      simp only [scmp, PTX.compare, decide_eq_true_eq] at hc
      rwa [toSigned_r32 (addi d.v.rnd 1), toSigned_r32 d.v.su.r31] at hc
    have h1 := toSigned_addi1 hI
    rcases pgEnter_cases (p := p) (L := L) (g := g) (D.mk' d.site (roundV d.v)) .steady 0 with
      h' | h' <;> rw [h'] <;>
      refine ⟨by simp, rfl, hlt, ?_⟩ <;>
      simp only [mS] <;> omega
  · left
    rcases passStart_cases (p := p) (L := L) (g := g) true (D.mk' d.site (roundV d.v)) with
      h' | h' <;> rw [h'] <;> simp


/-- **A step to a known later position**, entering at most the warm rounds (from outside) or the
steady rounds (from outside, with their invariant). -/
theorem land {d d' : D} {e : Event} (x' : Nat) (hx : pos d' = x') (hlt : pos d < x')
    (hle : x' ≤ 100000) (hA : rA x' = false) (hC : rC x' = false)
    (hW : rW x' = true → rW (pos d) = false)
    (hS : rS x' = true → rS (pos d) = false ∧ toSigned 32 d'.v.rnd < toSigned 32 d'.v.su.r31) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  subst hx
  refine fwd' ⟨fun h => by simp [hA] at h, fun h => (hS h).2, fun h => by simp [hC] at h⟩
    hlt hle (fun h => by simp [hA] at h) (fun h h' => by simp [hW h] at h')
    (fun h h' => by simp [(hS h).1] at h') (fun h => by simp [hC] at h)

theorem tail_step {d d' : D} {e : Event} (hd : pos d < 11328) (ht : TailOut d') :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  have hS : rS (pos d) = false := by simp only [inR, decide_eq_false_iff_not]; omega
  obtain ⟨hk', hs' | hs' | ⟨hs' | hs', hinv⟩⟩ := ht
  · exact land 14000 (by simp only [pos, hs', hk']; decide) (by omega) (by decide) (by decide)
      (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  · exact land 14008 (by simp only [pos, hs', hk']; decide) (by omega) (by decide) (by decide)
      (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  · exact land 11329 (by simp only [pos, hs', hk']; decide) (by omega) (by decide) (by decide)
      (by decide) (fun h => absurd h (by decide)) (fun _ => ⟨hS, hinv⟩)
  · exact land 11328 (by simp only [pos, hs', hk']; decide) (by omega) (by decide) (by decide)
      (by decide) (fun h => absurd h (by decide)) (fun _ => ⟨hS, hinv⟩)


theorem step_lw {d d' : D} {e : Event} {per : Per} {b : Bool} {h : Fin 2}
    (hI : Inv p d) (hs : d.site = .lw per b h) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  cases per <;> cases b <;> fin_cases h <;> fin_cases k <;> ld_close

theorem step_uk {d d' : D} {e : Event} (hs : d.site = .uk)
    (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  split at hn
  · split at hn
    · obtain ⟨x, rfl⟩ := word32_some hn
      obtain ⟨hs' | hs', hk', -⟩ := pgEnter_site (p := p) (L := L) (g := g)
        (D.mk' .uk (withSetup p L g { v with ukw := x })) .prime 0
      · exact land 4025 (by simp only [pos, hs', hk']; decide) (by ldec) (by decide) (by decide)
          (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      · exact land 4024 (by simp only [pos, hs', hk']; decide) (by ldec) (by decide) (by decide)
          (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · cases hn
  · cases hn

theorem step_rwSt {d d' : D} {e : Event} {per : Per} {it : Fin 2}
    (hI : Inv p d) (hs : d.site = .rwSt per it) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  split at hn
  · rename_i hit
    obtain rfl : it = 0 := Fin.ext hit
    simp only [Option.some.injEq] at hn
    subst hn
    obtain ⟨hs' | hs', hk', hr, hsu, hsc⟩ := pgEnter_site (p := p) (L := L) (g := g)
      ⟨.rwSt per 0, v, k⟩ per 1
    all_goals
      generalize pgEnter p L g ⟨.rwSt per 0, v, k⟩ per 1 = d' at *
      cases per <;> refine fwd hI ?_ ?_ (by rw [hsc]) hr hsu ?_ ?_ ?_ <;> lcdec
  · cases per <;> fin_cases it <;> ld_close

theorem step_tc {d d' : D} {e : Event} {t : Fin 7} {c : Fin 2}
    (hI : Inv p d) (hs : d.site = .tc t c) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  split at hn
  · rename_i hc
    obtain rfl : c = 0 := Fin.ext hc
    fin_cases t <;> ld_close
  · rename_i hc
    obtain rfl : c = 1 := Fin.ext (by have := c.isLt; omega)
    simp only [Option.some.injEq] at hn
    subst hn
    by_cases h6 : t = 6
    · subst h6
      exact tail_step (by ldec) (afterTail_spec _)
    · fin_cases t <;> (try exact absurd rfl h6) <;> dsimp only [groupEnd, groupEnd.xori] <;>
        refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ ?_ <;> ldec

theorem step_te {d d' : D} {e : Event} {t : Fin 7} {i : Fin 3}
    (hI : Inv p d) (hs : d.site = .te t i) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    split
    · fin_cases t <;> fin_cases i <;> dsimp only [teElected] <;>
        refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ ?_ <;> ldec
    · by_cases h6 : t = 6 ∧ i = 2
      · obtain ⟨rfl, rfl⟩ := h6
        exact tail_step (by ldec) (afterTail_spec _)
      · fin_cases t <;> fin_cases i <;> (try exact absurd ⟨rfl, rfl⟩ h6) <;>
          dsimp only [teNext, groupEnd, groupEnd.xori] <;>
          refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ ?_ <;> ldec
  · cases hn


theorem step_arrive {d d' : D} {e : Event} {per : Per} {b : Bool}
    (hI : Inv p d) (hs : d.site = .arrive per b) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
  simp only at hs
  subst hs
  unfold succ at hn
  dsimp only at hn
  simp only [Option.some.injEq] at hn
  subst hn
  cases per <;> cases b
  · dsimp only [afterArrive, D.ite]
    split <;> refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ ?_ <;> ldec
  · dsimp only [afterArrive]
    rcases afterPrime_spec (p := p) (L := L) (g := g) (w := w) ⟨.arrive .prime true, v, k⟩ with
      ht | ⟨hs', hk'⟩ | ⟨hs' | hs', hk'⟩
    · exact tail_step (by ldec) ht
    · exact land 10888 (by simp only [pos, hs', hk']; decide) (by ldec) (by decide) (by decide)
        (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact land 7569 (by simp only [pos, hs', hk']; decide) (by ldec) (by decide) (by decide)
        (by decide) (fun _ => by ldec) (fun h => absurd h (by decide))
    · exact land 7568 (by simp only [pos, hs', hk']; decide) (by ldec) (by decide) (by decide)
        (by decide) (fun _ => by ldec) (fun h => absurd h (by decide))
  · dsimp only [afterArrive, D.ite]
    split <;> refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ ?_ <;> ldec
  · dsimp only [afterArrive]
    rcases warmEnd_spec (p := p) (L := L) (g := g) (w := w) ⟨.arrive .warm true, v, k⟩ with
      (ht | ⟨hs', hk'⟩) | ⟨hs' | hs', hk', hm⟩
    · exact tail_step (by ldec) ht
    · exact land 10888 (by simp only [pos, hs', hk']; decide) (by ldec) (by decide) (by decide)
        (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact back (inv_out' hs' hk' (by decide) (by decide) (by decide))
        (.inr (.inl ⟨by ldec, by lcdec, hm⟩))
    · exact back (inv_out' hs' hk' (by decide) (by decide) (by decide))
        (.inr (.inl ⟨by ldec, by lcdec, hm⟩))
  · dsimp only [afterArrive]
    refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ ?_ <;> ldec
  · dsimp only [afterArrive]
    have hS := hI.2.1 (by ldec)
    rcases steadyEnd_spec (p := p) (L := L) (g := g) ⟨.arrive .steady true, v, k⟩ hS with
      ⟨hs' | hs', hk'⟩ | ⟨hs' | hs', hk', hinv, hm⟩
    · exact land 14000 (by simp only [pos, hs', hk']; decide) (by ldec) (by decide) (by decide)
        (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact land 14008 (by simp only [pos, hs', hk']; decide) (by ldec) (by decide) (by decide)
        (by decide) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · exact back ⟨fun h => absurd h (by lcdec), fun _ => hinv, fun h => absurd h (by lcdec)⟩
        (.inr (.inr (.inl ⟨by ldec, by lcdec, hm⟩)))
    · exact back ⟨fun h => absurd h (by lcdec), fun _ => hinv, fun h => absurd h (by lcdec)⟩
        (.inr (.inr (.inl ⟨by ldec, by lcdec, hm⟩)))

/-! ### The scan's totals and the tile count -/

theorem batchOf_v32 (hb : p.batch < 2 ^ 22) (late : Bool) : v32 (batchOf p late) = p.batch := by
  cases late <;> simp only [batchOf, Bool.false_eq_true, ↓reduceIte, paramW] <;>
    [exact v32_ofNat (by omega); (rw [v32_r32]; exact v32_ofNat (by omega))]

theorem scanExit_site (late : Bool) (d : D) (gx cur : BitVec 64) :
    ((scanExit p late d gx cur).site = .dw 0 ∨
      (scanExit p late d gx cur).site = .vote late) ∧ (scanExit p late d gx cur).k = 0 := by
  unfold scanExit D.ite; split_ifs <;> simp

theorem loopHead_spec (hb : p.batch < 2 ^ 22) {late : Bool} {d : D} {grp acc : BitVec 64}
    (hg : v32 grp < 2 ^ 22) :
    let d' := loopHead p L g late d grp acc
    (((d'.site = .word (loopOf late) ∨ d'.site = .down (loopOf late)) ∧
      v32 grp + 31 < p.batch ∧ d'.v.sc.grp = grp) ∨
      d'.site = .dw 0 ∨ d'.site = .vote late) ∧ d'.k = 0 := by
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
      (addi (ctaW L g) 1) with ⟨h | h, hk⟩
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

theorem afterTotal_spec (hb : p.batch < 2 ^ 22) {k : Epilogue.Scan} {d : D} {x : BitVec 64}
    (hI : k = .loop ∨ k = .loop2 → v32 d.v.sc.grp + 31 < p.batch) :
    let d' := afterTotal p L g k d x
    (((d'.site = .word (loopOf (scanLate k)) ∨ d'.site = .down (loopOf (scanLate k))) ∧
      v32 d'.v.sc.grp + 31 < p.batch ∧
      v32 d'.v.sc.grp = (if k = .loop ∨ k = .loop2 then v32 d.v.sc.grp + 31 else 0)) ∨
      d'.site = .dw 0 ∨ d'.site = .vote (scanLate k)) ∧ d'.k = 0 := by
  intro d'
  have h0 : v32 (i32 0) = 0 := by decide
  cases k with
  | first | second =>
    simp only [d', afterTotal, D.ite]
    by_cases hc : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
    · simp only [hc, ↓reduceIte]
      rcases scanExit_site (p := p) (scanLate _) (scAt d d.site fun c => { c with tot := x })
        (i32 0) (mul32 x (headsW p)) with ⟨h | h, hk⟩
      · exact ⟨.inr (.inl h), hk⟩
      · exact ⟨.inr (.inr h), hk⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases loopHead_spec (L := L) (g := g) hb (late := scanLate _)
        (d := scAt d d.site fun c => { c with tot := x }) (acc := mul32 x (headsW p))
        (grp := i32 0) (by rw [h0]; omega) with ⟨⟨hs, hl, hg⟩ | h, hk⟩
      · exact ⟨.inl ⟨hs, by rw [hg]; exact hl, by rw [hg, h0]; simp⟩, hk⟩
      · exact ⟨.inr h, hk⟩
  | loop | loop2 =>
    have hI' := hI (by simp)
    have hm := fun late => v32_min hb (late := late) hI'
    simp only [d', afterTotal, D.ite]
    by_cases hc : scmp .le .s (mad32 x (headsW p) d.v.sc.acc) (ctaW L g) = true
    · simp only [hc, ↓reduceIte]
      rcases loopHead_spec (L := L) (g := g) hb (late := scanLate _)
        (d := scAt d d.site fun c => { c with tot := x })
        (acc := mad32 x (headsW p) d.v.sc.acc)
        (grp := min32 (addi d.v.sc.grp 31) (batchOf p (scanLate _))) (by rw [hm]; omega) with
        ⟨⟨hs, hl, hg⟩ | h, hk⟩
      · exact ⟨.inl ⟨hs, by rw [hg]; exact hl, by rw [hg, hm]; simp⟩, hk⟩
      · exact ⟨.inr h, hk⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases scanExit_site (p := p) (scanLate _) (scAt d d.site fun c => { c with tot := x })
        (min32 (addi d.v.sc.grp 31) (batchOf p (scanLate _))) (mad32 x (headsW p) d.v.sc.acc)
        with ⟨h | h, hk⟩
      · exact ⟨.inr (.inl h), hk⟩
      · exact ⟨.inr (.inr h), hk⟩

theorem step_total (hb : p.batch < 2 ^ 22) {d d' : D} {e : Event} {c : Epilogue.Scan}
    (hI : Inv p d) (hs : d.site = .total c) (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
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
      · exact hI.2.2 (by simp +decide only [pos, kOf, ↓reduceIte])
    obtain ⟨hsp, hk'⟩ := afterTotal_spec (L := L) (g := g) (x := x) hb
      (d := ⟨.total c, v, k⟩) hI'
    generalize afterTotal p L g c ⟨.total c, v, k⟩ x = d' at hsp hk'
    rcases hsp with ⟨hs' | hs', hl, hg⟩ | hs' | hs'
    all_goals cases c
    all_goals (try simp only [scanLate, loopOf, Bool.false_eq_true, ↓reduceIte] at hs')
    all_goals (try simp only [reduceCtorEq, or_false, or_true, ↓reduceIte] at hg)
    -- the loop's next round: entered from the pass's first round, or its back edge
    case' inl.inl.first | inl.inr.first | inl.inl.second | inl.inr.second =>
      refine fwd' ⟨fun _ => hl, fun h => absurd h (by lcdec), fun _ => hl⟩ ?_ ?_ ?_ ?_ ?_ ?_
    case' inl.inl.loop | inl.inr.loop =>
      refine back ⟨fun _ => hl, fun h => absurd h (by lcdec), fun _ => hl⟩
        (.inl ⟨by lcdec, by lcdec, ?_⟩)
    case' inl.inl.loop2 | inl.inr.loop2 =>
      refine back ⟨fun _ => hl, fun h => absurd h (by lcdec), fun _ => hl⟩
        (.inr (.inr (.inr ⟨by lcdec, by lcdec, ?_⟩)))
    -- the scan's end
    case' inr.inl.first | inr.inr.first | inr.inl.second | inr.inr.second | inr.inl.loop |
        inr.inr.loop | inr.inl.loop2 | inr.inr.loop2 =>
      refine fwd' (inv_out' hs' hk' (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | lcdec
      | (simp only [room]; omega)
      | ld_out
  · cases hn

theorem afterTiles_site {d d0 : D} {x : BitVec 64} (h : afterTiles p L g d x = some d0) :
    (d0.site = .q0 ∨ d0.site = .dw 0) ∧ d0.k = 0 := by
  unfold afterTiles D.ite at h
  dsimp only at h
  split_ifs at h <;> cases h <;> simp

theorem step_tiles {d d' : D} {e : Event} {l : Bool} (hI : Inv p d) (hs : d.site = .tiles l)
    (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  obtain ⟨s, v, k⟩ := d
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
          obtain ⟨hs' | hs', hk'⟩ := afterTiles_site ho <;>
          · refine fwd' (inv_out' hs' hk' (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_ ?_
            all_goals first
              | lcdec
              | ld_out
      · simp only [↓reduceIte, Option.some.injEq] at hn
        subst hn
        refine fwd hI ?_ ?_ rfl rfl rfl ?_ ?_ ?_ <;> ldec
    · cases hn
  · cases hn

/-- **Every step of the loader warps keeps the invariant and lowers the rank by its count.** -/
theorem step (hb : p.batch < 2 ^ 22) {d d' : D} {e : Event} (hI : Inv p d)
    (hn : succ p L g w d e = some (some d')) :
    Inv p d' ∧ rank d' + cOf e ≤ rank d := by
  cases hs : d.site with
  | setmax => exact step_setmax hI hs hn
  | word c => exact step_word hI hs hn
  | down c => exact step_down hI hs hn
  | up c j => exact step_up hI hs hn
  | total c => exact step_total hb hI hs hn
  | vote l => exact step_vote hI hs hn
  | pre l => exact step_pre hI hs hn
  | tiles l => exact step_tiles hI hs hn
  | q0 => exact step_q0 hI hs hn
  | q1 => exact step_q1 hI hs hn
  | uk => exact step_uk hs hn
  | pgLd per it => exact step_pgLd hI hs hn
  | pgSt per it => exact step_pgSt hI hs hn
  | rwSt per it => exact step_rwSt hI hs hn
  | slot per b => exact step_slot hI hs hn
  | ptP per b it => exact step_ptP hI hs hn
  | ptR per b it => exact step_ptR hI hs hn
  | ptS per b it => exact step_ptS hI hs hn
  | lw per b h => exact step_lw hI hs hn
  | xl per b i => exact step_xl hI hs hn
  | xh per b i => exact step_xh hI hs hn
  | cp per b i c => exact step_cp hI hs hn
  | commit per b => exact step_commit hI hs hn
  | arrive per b => exact step_arrive hI hs hn
  | tw t => exact step_tw hI hs hn
  | te t i => exact step_te hI hs hn
  | ta t => exact step_ta hI hs hn
  | tc t c => exact step_tc hI hs hn
  | dw j => exact step_dw hI hs hn
  | dq => exact step_dq hI hs hn
  | de => exact step_de hI hs hn
  | da => exact step_da hI hs hn
  | exit => exact step_exit hI hs hn

/-- The bound of the loader warps' rank. -/
abbrev Big : Nat := 100000 + 100000 * (4 * 2 ^ 32)

theorem inv_init : Inv p (D.mk' .setmax {} : D) :=
  inv_out (by decide) (by decide) (by decide)

/-- **The loader warps' role rank.** -/
theorem roleRank (hp : Pre p L m) (g : Nat) (b : Bool) : RoleRank p L X g (.loader b) Big := by
  have hb : p.batch < 2 ^ 22 := by have := hp.shape; omega
  have hinv := lift (p := p) (X := X) (R := roleCtl p L) (g := g) (i := .loader b)
    (fun d _ => Inv p d) (fun _ _ _ _ _ _ => inv_init)
    (fun _ _ _ _ _ hI _ hn => (step hb hI hn).1)
  refine ⟨rank, rank_le _, fun k d e d' hσ _ he hn => ?_⟩
  have hk : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  exact (step hb (hinv k d hk hσ) hn).2

end LdRank

/-- **`Contract.bound` from the softmax ranks** (the loader warps' are `LdRank.roleRank`). -/
theorem bound_of_soft (hp : Pre p L m) (B : Nat)
    (ht : ∀ X, Consistent L kernel Assumptions.all m X → Frame.Tracked (ctl p L) X)
    (hsoft : ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads, warp L g < 8 →
      RoleRank p L X g .softmax B) :
    ∃ n, ∀ X, Consistent L kernel Assumptions.all m X → ∀ g < L.threads,
      (X.tr g).countP Event.counts ≤ n :=
  bound_of_soft_ld hp (max B LdRank.Big) ht
    (fun X hX g hg hw => (hsoft X hX g hg hw).mono (le_max_left _ _))
    (fun _ _ g _ b _ => (LdRank.roleRank hp g b).mono (le_max_right _ _))

end
end PTX.Kernels.TmlFa4Fwd.Proof.Thread
