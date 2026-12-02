-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Cluster.Unit
public import Kernels.InklingRelDecode.Proof.Common.MmaHistory
public import Kernels.InklingRelDecode.Proof.Mma.CoverHist

/-! ## Mma.FinCount -/

section

public section

/-! # The counter at the final sites

The loop's counter is the number of blocks plus one at the final sites: they are reached from the
iteration step of the last block (`iterNext`), or at zero from the start. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX PTX.V5.Frame PTX.Kernels.InklingRelDecode.Proof.Frame5

/-- The counter at a final site. -/
@[expose] def FinCount (d : D) : Prop := finS d.site = true → d.i = d.limit + 1 ∨ d.i = 0

private theorem issue_qk (j : Fin 8) : finS (issueNext Site.qk Site.qkCommit j) = false := by
  unfold issueNext; split_ifs <;> rfl

private theorem issue_pv_FinCount (j : Fin 8)
    : finS (issueNext Site.pv Site.pvCommit1 j) = false := by
  unfold issueNext; split_ifs <;> rfl

local macro "fin_goal" : tactic =>
  `(tactic| first | (simp [finS]; done) | (intro h; simp [issue_qk, issue_pv_FinCount] at h))

/-- The steps of the machine: the next state keeps the counter, or is one of the loop's two
advances, or reads the loop bound at the start. -/
private theorem next_shape {L g d d' e} (move : next L g d e = some (some d')) :
    (∃ s, d' = { d with site := s } ∧ (finS s = true → finS d.site = true ∨ d.site = .bar0)) ∨
      d' = iterNext d ∨ d' = afterQk d ∨
      ∃ v, d' = { d with site := .bar0, word := v } := by
  obtain ⟨s, i, v⟩ := d
  cases s <;> simp only [next] at move <;>
    try (obtain rfl := Option.some.inj (Option.some.inj move);
         first | exact Or.inl ⟨_, rfl, by fin_goal⟩ | simp)
  all_goals
    obtain ⟨pc, k⟩ := e
    cases k <;> (try simp only at move) <;> (try split at move) <;>
      try first
        | (obtain rfl := Option.some.inj (Option.some.inj move);
           first | exact Or.inl ⟨_, rfl, by fin_goal⟩ | simp)
        | (simp at move; done)
  all_goals
    rename_i bs
    cases hh : Except.toOption (rebuild 3 bs) <;> simp [hh] at move
    obtain rfl := move
    simp

private theorem finCount_next {L g d d' e} (inv : Inv d) (ih : FinCount d)
    (move : next L g d e = some (some d')) : FinCount d' := by
  have iter (x : D) : FinCount (iterNext x) := by
    unfold FinCount iterNext D.limit
    by_cases h : x.i = low x.word
    · simp [h, finS]
    · intro hf
      by_cases h2 : x.i + 1 < low x.word <;> simp [h, h2, finS] at hf
  rcases next_shape move with ⟨s, rfl, hfin⟩ | rfl | rfl | ⟨w, rfl⟩
  · intro hs
    rcases hfin hs with h | h
    · exact ih h
    · have h0 : d.i = 0 := by simpa only [Inv, h] using inv
      simp [h0]
  · exact iter d
  · unfold afterQk
    split_ifs
    · exact iter d
    · intro h
      simp [finS] at h
  · intro h
    simp [finS] at h

/-- **The counter of the lane at a final site**, from the history of its steps. -/
theorem mma_fin_count {Q L m X g k w x round d n} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (hk : k ≤ (X.tr g).length)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some (workerState w x (.mma round) d n)))
    (zero : n .ub = 0) : FinCount d :=
  mma_history_at hp hX hf words (fun d _ => FinCount d) (fun _ _ => by simp [FinCount, finS])
    (fun _ _ _ _ _ _ _ _ _ inv _ _ _ ih move => finCount_next inv ih move) hk hs zero

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.PvBalance -/

section

set_option linter.unusedSimpArgs false

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- The PV steps the current iteration still owes: step `j` is pending at the sites between the
iteration's poll and its issue. -/
@[expose] def ppend (d : D) (j : Fin 8) : Nat :=
  match d.site with
  | .pvShfl | .pvBar2 | .pvElect => 1
  | .pv j' => if j'.val ≤ j.val then 1 else 0
  | _ => 0

/-- **The count of PV issues by step**: the issues of step `j` before the state, plus the one the
iteration still owes, are the ready polls of the PV loop. -/
@[expose] def PvCnt (d : D) (n : Cls → Nat) : Prop :=
  d.site ≠ .pvSkip ∧ ∀ j : Fin 8, n (.atPc (pvPc j)) + ppend d j = (polls d).2

theorem pvCnt_start {n : Cls → Nat} (h : QkZero n) : PvCnt {} n := by
  refine ⟨by decide, fun j => ?_⟩
  simp [ppend, polls, (h j).2]

private theorem pv_site (j : Fin 8) : ∀ s : Site, pvPc j = s.pc → s = .pv j := by
  fin_cases j <;> intro s <;> cases s <;>
    repeat' first | decide +kernel | (rename_i j'; revert j')

private theorem site_pc (s : Site) (j : Fin 8) : (s.pc == pvPc j) = decide (s = .pv j) := by
  by_cases h : s = .pv j
  · subst h; simp [Site.pc]
  · have : s.pc ≠ pvPc j := fun e => h (pv_site j s e.symm)
    simp [h, this]

private theorem seven_low_PvBalance : low (b32 7) = 7 := by decide

private theorem ppend_after (d : D) (j : Fin 8) : ppend (afterQk d) j = 0 := by
  unfold afterQk iterNext
  split_ifs <;> simp [ppend]

private theorem ne_after (d : D) : (afterQk d).site ≠ .pvSkip := by
  unfold afterQk iterNext
  split_ifs <;> simp

private theorem ppend_iter (d : D) (j : Fin 8) : ppend (iterNext d) j = 0 := by
  unfold iterNext
  split_ifs <;> simp [ppend]

private theorem ne_iter (d : D) : (iterNext d).site ≠ .pvSkip := by
  unfold iterNext
  split_ifs <;> simp

private theorem ppend_start (n i : Nat) (v : Value) (j : Fin 8) :
    ppend ⟨startSite n, i, v⟩ j = 0 := by
  unfold startSite
  split_ifs <;> simp [ppend]

private theorem ne_start (n : Nat) : startSite n ≠ .pvSkip := by
  unfold startSite
  split_ifs <;> simp

private theorem issue_pv_PvBalance (f : Fin 8 → Site) (c : Site) (j : Fin 8)
    (hf : ∀ j', f j' ≠ .pvSkip)
    (hc : c ≠ .pvSkip) : issueNext f c j ≠ .pvSkip := by
  unfold issueNext
  split_ifs
  · exact hf _
  · exact hc

set_option hygiene false in
local macro "mv" : tactic => `(tactic| obtain rfl := Option.some.inj (Option.some.inj move))

set_option hygiene false in
local macro "quiet" : tactic => `(tactic| (
  mv
  refine ⟨by first | exact ne_after _ | exact ne_iter _ | exact ne_start _ | simp,
    fun j => ?_⟩
  (try simp only [ppend_after, ppend_iter, ppend_start])
  simp [ppend, receipt]))

/-- **The pending PV steps move with the sites**: a step adds the issue it makes to the pending
steps of the next site, and the poll it takes to the count. -/
private theorem ppend_step {L : Launch} {g k : Nat} {X : Execution} {d d' : D} {e : Event}
    (hlead : ElectLead L g (X.tr g))
    (seven : ∀ k pc md a b c recv ok, X.get (g,k) = some ⟨pc,.shfl md a b c recv ok⟩ →
      (pc = 2464 ∨ pc = 2512) → recv = b32 7)
    (get : X.get (g,k) = some e) (pc : e.pc = d.site.pc) (hs : d.site ≠ .pvSkip)
    (move : next L g d e = some (some d')) :
    d'.site ≠ .pvSkip ∧ ∀ j : Fin 8,
      ppend d' j + (if d.site = .pv j then 1 else 0) = ppend d j + (receipt d.site e).2 := by
  obtain ⟨s,i,v⟩ := d
  cases s with
  | ldNum =>
    simp only [next] at move
    split at move
    · rename_i bs _
      cases hw : Except.toOption (rebuild 3 bs) with
      | none => simp only [hw] at move; exact absurd move (by simp)
      | some v' =>
        simp only [hw] at move
        mv
        simp [ppend, receipt]
    · exact absurd move (by simp)
  | kvWait =>
    simp only [next] at move
    split at move
    · rename_i x m pr ok ac sc heq
      split at move <;> (mv; simp [ppend, receipt, heq, *])
    · exact absurd move (by simp)
  | qkShfl =>
    simp only [next] at move
    split at move
    · split at move <;> quiet
    · exact absurd move (by simp)
  | qkElect =>
    simp only [next] at move
    split at move
    · split at move <;> quiet
    · exact absurd move (by simp)
  | qk j' =>
    simp only [next] at move
    mv
    refine ⟨issue_pv_PvBalance _ _ _ (fun _ => by simp) (by simp), fun j => ?_⟩
    unfold issueNext
    split_ifs <;> first | contradiction | simp [ppend, receipt]
  | pWait =>
    simp only [next] at move
    split at move
    · rename_i x m pr ok ac sc heq
      split at move <;> (mv; simp [ppend, receipt, heq, *])
    · exact absurd move (by simp)
  | pvShfl =>
    simp only [next] at move
    split at move
    · rename_i md a b c recv ok heq
      obtain ⟨p, kd⟩ := e
      simp only at heq pc
      subst heq
      have h7 := seven k p md a b c recv ok get (.inr (pc.trans rfl))
      simp only [h7, seven_low_PvBalance, ↓reduceIte] at move
      quiet
    · exact absurd move (by simp)
  | pvElect =>
    simp only [next] at move
    split at move
    · rename_i mask inst lead heq
      have win := hlead _ (List.mem_of_getElem? get) mask inst lead heq
      split at move
      · quiet
      · rename_i no
        exact absurd win.symm no
    · exact absurd move (by simp)
  | pv j' =>
    simp only [next] at move
    mv
    refine ⟨issue_pv_PvBalance _ _ _ (fun _ => by simp) (by simp), fun j => ?_⟩
    unfold issueNext
    rcases eq_or_ne j' j with rfl | hne
    · split_ifs <;> simp_all [ppend, receipt]
    · have h1 : ¬ (({ site := .pv j', i := i, word := v } : D).site = .pv j) := by
        simpa using hne
      have h2 := Fin.val_ne_of_ne hne
      simp only [h1, ite_false, Nat.add_zero, receipt]
      split_ifs <;> simp only [ppend, Fin.val_mk] <;> split_ifs <;> omega
  | finElect =>
    simp only [next] at move
    split at move
    · split at move <;> quiet
    · exact absurd move (by simp)
  | dispatch => simp [next] at move
  | pvSkip => exact absurd rfl hs
  | _ =>
    simp only [next] at move
    quiet

/-- **One step keeps the PV count**: the broadcast of the PV loop is a 7 and the elected lane is
the leader, so no iteration skips its issues. -/
theorem pvCnt_step {L : Launch} {g k : Nat} {X : Execution} {d d' : D} {e : Event} {n : Cls → Nat}
    (hlead : ElectLead L g (X.tr g))
    (seven : ∀ k pc md a b c recv ok, X.get (g,k) = some ⟨pc,.shfl md a b c recv ok⟩ →
      (pc = 2464 ∨ pc = 2512) → recv = b32 7)
    (get : X.get (g,k) = some e) (pc : e.pc = d.site.pc) (inv : Inv d) (h : PvCnt d n)
    (move : next L g d e = some (some d')) : PvCnt d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨hs, hc⟩ := h
  obtain ⟨hs', hq⟩ := ppend_step hlead seven get pc hs move
  have hp : (polls d').2 = (polls d).2 + (receipt d.site e).2 := by rw [polls_next inv move]; rfl
  refine ⟨hs', fun j => ?_⟩
  have bump : V5.SiteMachine.bump cls n e (.atPc (pvPc j)) =
      n (.atPc (pvPc j)) + if d.site = .pv j then 1 else 0 := by
    have := site_pc d.site j
    simp [V5.SiteMachine.bump, cls, pc, this]
  have h1 := hc j
  have h2 := hq j
  rw [bump, hp]
  omega

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end

/-! ## Mma.QkBalance -/

section

set_option linter.unusedSimpArgs false

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Mma
open PTX.V5.Core (b32)
open PTX PTX.Proof

/-- The QK steps the current round still owes: step `j` is pending at the sites between the
round's poll and its issue. -/
@[expose] def qpend (d : D) (j : Fin 8) : Nat :=
  match d.site with
  | .qkShfl | .qkBar2 | .qkElect => 1
  | .qk j' => if j'.val ≤ j.val then 1 else 0
  | _ => 0

/-- **The count of QK issues by step**: the issues of step `j` before the state, plus the one the
round still owes, are the ready polls of the QK loop. -/
@[expose] def QkCnt (d : D) (n : Cls → Nat) : Prop :=
  d.site ≠ .qkSkip ∧ ∀ j : Fin 8, n (.atPc (qkPc j)) + qpend d j = (polls d).1

theorem qkCnt_start {n : Cls → Nat} (h : QkZero n) : QkCnt {} n := by
  refine ⟨by decide, fun j => ?_⟩
  simp [qpend, polls, h j]

private theorem seven_low_QkBalance : low (b32 7) = 7 := by decide

private theorem shfl_seven {X : Execution} {g k : Nat} {e : Event} {md a b c recv ok}
    (seven : ∀ k pc md a b c recv ok, X.get (g,k) = some ⟨pc,.shfl md a b c recv ok⟩ →
      (pc = 2464 ∨ pc = 2512) → recv = b32 7)
    (get : X.get (g,k) = some e) (heq : e.kind = .shfl md a b c recv ok)
    (site : e.pc = 2464 ∨ e.pc = 2512) : recv = b32 7 := by
  obtain ⟨pc, kd⟩ := e
  simp only at heq site
  subst heq
  exact seven k pc md a b c recv ok get site

private theorem pv_ne (a b : Fin 8) : pvPc a ≠ qkPc b := by revert a b; decide

private theorem bump_at (n : Cls → Nat) (e : Event) (p : Nat) :
    V5.SiteMachine.bump cls n e (.atPc p) = n (.atPc p) + (if e.pc == p then 1 else 0) := by
  simp [V5.SiteMachine.bump, cls]

set_option hygiene false in
local macro "quiet" : tactic => `(tactic| (
  have nq : ∀ j : Fin 8, (e.pc == qkPc j) = false := fun j => by
    rw [pc]; simp only [Site.pc]
    first | exact beq_false_of_ne (pv_ne _ j) | (fin_cases j <;> decide)
  refine ⟨by simp, fun j => ?_⟩
  have h1 := hc j
  simp only [bump_at, nq j, qpend, polls, D.limit] at h1 ⊢
  simpa using h1))

set_option hygiene false in
local macro "iterstep" : tactic => `(tactic| (
  have nq : ∀ j : Fin 8, (e.pc == qkPc j) = false := fun j => by
    rw [pc]; simp only [Site.pc]; fin_cases j <;> decide
  have inv' : 0 < i ∧ i ≤ low v ∧ low v ≤ 2147483646 := inv
  refine ⟨by simp [iterNext]; split_ifs <;> simp, fun j => ?_⟩
  have h1 := hc j
  simp only [bump_at, nq j, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
  by_cases h2 : i = low v <;> by_cases h3 : i + 1 < low v <;>
    simp [iterNext, h2, h3, qpend, polls, D.limit, runCount, inv'.2.2] at h1 ⊢ <;> omega))

/-- **One step keeps the QK count**: the broadcast of the QK loop is a 7 and the elected lane is
the leader, so no round skips its issues. -/
theorem qkCnt_step {L : Launch} {g k : Nat} {X : Execution} {d d' : D} {e : Event} {n : Cls → Nat}
    (hlead : ElectLead L g (X.tr g))
    (seven : ∀ k pc md a b c recv ok, X.get (g,k) = some ⟨pc,.shfl md a b c recv ok⟩ →
      (pc = 2464 ∨ pc = 2512) → recv = b32 7)
    (get : X.get (g,k) = some e) (pc : e.pc = d.site.pc) (inv : Inv d) (h : QkCnt d n)
    (move : next L g d e = some (some d')) : QkCnt d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨hs, hc⟩ := h
  obtain ⟨s,i,v⟩ := d
  cases s with
  | qkSkip => exact absurd rfl hs
  | setMaxReg =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | ldNum =>
    simp only [next] at move
    split at move
    · rename_i bs _
      cases hw : Except.toOption (rebuild 3 bs) with
      | none => simp only [hw] at move; exact absurd move (by simp)
      | some v' =>
        simp only [hw] at move
        obtain rfl := Option.some.inj (Option.some.inj move)
        quiet
    · exact absurd move (by simp)
  | bar0 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    have nq : ∀ j : Fin 8, (e.pc == qkPc j) = false := fun j => by
      rw [pc]; simp only [Site.pc]; fin_cases j <;> decide
    have i0 : i = 0 := inv
    subst i0
    refine ⟨by simp [startSite]; split <;> simp, fun j => ?_⟩
    have h1 := hc j
    simp only [bump_at, nq j, qpend, polls, D.limit] at h1 ⊢
    by_cases hz : low v = 0 ∨ 2147483646 < low v
    · simp [startSite, hz, qpend, polls, D.limit, runCount] at h1 ⊢
      split_ifs <;> omega
    · simp [startSite, hz, qpend, polls, D.limit] at h1 ⊢
      omega
  | qkBar =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | kvWait =>
    simp only [next] at move
    split at move
    · split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        have nq : ∀ j : Fin 8, (e.pc == qkPc j) = false := fun j => by
          rw [pc]; simp only [Site.pc]; fin_cases j <;> decide
        refine ⟨by simp, fun j => ?_⟩
        have h1 := hc j
        simp only [bump_at, nq j, qpend, polls, D.limit, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero] at h1 ⊢
        omega
      · obtain rfl := Option.some.inj (Option.some.inj move)
        exact ⟨hs, fun j => by
          have h1 := hc j
          have nq : (e.pc == qkPc j) = false := by
            rw [pc]; simp only [Site.pc]; fin_cases j <;> decide
          simpa [bump_at, nq] using h1⟩
    · exact absurd move (by simp)
  | qkShfl =>
    simp only [next] at move
    split at move
    · rename_i md a b c recv ok heq
      obtain rfl := shfl_seven seven get heq (.inl (pc.trans rfl))
      obtain rfl := Option.some.inj (Option.some.inj move)
      simp only [seven_low_QkBalance, ↓reduceIte]
      quiet
    · exact absurd move (by simp)
  | qkBar2 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | qkElect =>
    simp only [next] at move
    split at move
    · rename_i mask inst lead heq
      have win := hlead _ (List.mem_of_getElem? get) mask inst lead heq
      split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        quiet
      · rename_i no
        exact absurd win.symm no
    · exact absurd move (by simp)
  | qk j' =>
    simp only [next, issueNext] at move
    have same : ∀ a b : Fin 8, qkPc a = qkPc b → a = b := by decide
    have eq : ∀ j : Fin 8, (e.pc == qkPc j) = decide (j = j') := fun j => by
      rw [pc]; simp only [Site.pc]
      by_cases hj : j = j'
      · subst hj; simp
      · simp only [hj, decide_false, beq_eq_false_iff_ne]
        exact fun h => hj (same _ _ h.symm)
    split at move
    all_goals
      obtain rfl := Option.some.inj (Option.some.inj move)
      refine ⟨by simp, fun j => ?_⟩
      have h1 := hc j
      simp only [bump_at, eq j, qpend, polls, D.limit, Fin.val_mk] at h1 ⊢
      split_ifs at h1 ⊢ <;> simp_all <;> omega
  | qkCommit =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    have inv' : i < low v ∧ low v ≤ 2147483646 := inv
    have nq : ∀ j : Fin 8, (e.pc == qkPc j) = false := fun j => by
      rw [pc]; simp only [Site.pc]; fin_cases j <;> decide
    refine ⟨by simp [afterQk, iterNext]; split_ifs <;> simp, fun j => ?_⟩
    have h1 := hc j
    have hlt : i ≠ low v := by omega
    simp only [bump_at, nq j, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1 ⊢
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have hlt0 : 0 ≠ low v := hlt
      by_cases h3 : 1 < low v <;>
        simp [afterQk, iterNext, hlt0, h3, qpend, polls, D.limit] at h1 ⊢ <;> omega
    · have h0' : i ≠ 0 := by omega
      by_cases h3 : i + 1 < low v <;>
        simp [afterQk, iterNext, hlt, h0', h3, qpend, polls, D.limit] at h1 ⊢ <;> omega
  | pvBar =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | pWait =>
    simp only [next] at move
    split at move
    · split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        quiet
      · obtain rfl := Option.some.inj (Option.some.inj move)
        quiet
    · exact absurd move (by simp)
  | pvShfl =>
    simp only [next] at move
    split at move
    · rename_i md a b c recv ok heq
      obtain rfl := shfl_seven seven get heq (.inr (pc.trans rfl))
      obtain rfl := Option.some.inj (Option.some.inj move)
      simp only [seven_low_QkBalance, ↓reduceIte]
      quiet
    · exact absurd move (by simp)
  | pvBar2 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | pvSkip =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    iterstep
  | pvElect =>
    simp only [next] at move
    split at move
    · rename_i mask inst lead heq
      split at move
      · obtain rfl := Option.some.inj (Option.some.inj move)
        quiet
      · obtain rfl := Option.some.inj (Option.some.inj move)
        iterstep
    · exact absurd move (by simp)
  | pv j' =>
    simp only [next, issueNext] at move
    split at move <;> (obtain rfl := Option.some.inj (Option.some.inj move); quiet)
  | pvCommit1 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | pvCommit2 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    iterstep
  | finBar =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | finElect =>
    simp only [next] at move
    split at move
    · rename_i mask inst lead heq
      split at move <;> (obtain rfl := Option.some.inj (Option.some.inj move); quiet)
    · exact absurd move (by simp)
  | finCommit =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | bar1 =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | setMaxRegInc =>
    simp only [next] at move
    obtain rfl := Option.some.inj (Option.some.inj move)
    quiet
  | dispatch => simp [next] at move

end PTX.Kernels.InklingRelDecode.Proof.Mma

end
end
