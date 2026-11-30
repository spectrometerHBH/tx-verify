-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Lemmas.V5.Kernel.Bound

public section

/-! ## Ranks -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.Bound
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain
/-- The rank a successful response poll may add: above the work of any task. -/
abbrev resetBudget : Nat := 1000

/-- The order of the prologue's sites along every run. -/
@[expose] def prologueOrd : Prologue.Site → Nat
  | .shfl => 0 | .elect => 1 | .init i => 2 + i.val | .alloc => 20 | .allocWrite => 21
  | .warpBar => 22 | .fence => 23 | .fenceInit => 24 | .arrive => 25 | .wait => 26
  | .setMaxReg => 27 | .roleElect => 28

/-- The loader's counted events left before its next response poll or its exit: the rest of the
current block and trip and the trips after it, or after its response the next task. -/
@[expose] def loaderRank (d : Loader.D) : Nat :=
  match d.site with
  | .wait b => 5 * (8 - b.val) + 40 * ((120 - d.q) / 8) + 1
  | .load b j => 4 - j.val + 5 * (7 - b.val) + 40 * ((120 - d.q) / 8) + 1
  | .arrive b => 1 + 5 * (7 - b.val) + 40 * ((120 - d.q) / 8) + 1
  | .clcWait => 0 | .clcLoad => 646 | .clcStatus => 645 | .clcFirst => 644 | .clcFence => 643
  | .ack => 642 | .drain i => 7 - i.val | .exitArrive => 3 | .exitWait => 2 | .exit => 1

/-- The MMA thread's counted events left before its next response poll or its exit. -/
@[expose] def mmaRank (d : Mma.D) : Nat :=
  match d.site with
  | .elect => 780 | .clcWait => 4 | .clcLoad => 779 | .clcStatus => 778 | .clcFirst => 777
  | .clcFence => 776 | .ack => 775 | .accWait => 774
  | .full s => 6 * (4 - s.val) + 24 * ((124 - d.q) / 4) + 5
  | .mma s j => 6 * (3 - s.val) + 5 - j.val + 24 * ((124 - d.q) / 4) + 5
  | .commit s => 6 * (3 - s.val) + 1 + 24 * ((124 - d.q) / 4) + 5
  | .accCommit => 5 | .exitArrive => 3 | .exitWait => 2 | .exit => 1

/-- The scheduler's counted events left before its next response poll or its exit. -/
@[expose] def schedRank (d : Scheduler.D) : Nat :=
  match d.site with
  | .elect => 8 | .ackWait => 7 | .tryCancel => 6 | .arriveTx => 5 | .clcWait => 4
  | .clcLoad => 12 | .clcStatus => 11 | .clcFirst => 10 | .clcFence => 9 | .ack => 8
  | .exitArrive => 3 | .exitWait => 2 | .exit => 1

/-- A consumer's counted events left before its next response poll or its exit. -/
@[expose] def consRank (d : Consumer.D) : Nat :=
  match d.site with
  | .setMaxReg => 9 | .clcWait => 8 | .clcLoad => 224 | .clcStatus => 223 | .clcFirst => 222
  | .clcFence => 221 | .clcBar => 220 | .ack => 219 | .accWait => 218
  | .load j => 187 + 2 * (15 - j.val) | .loadWait j => 186 + 2 * (15 - j.val)
  | .accArrive => 185
  | .drain k => 22 * (7 - k.val) + 30 | .barA k => 22 * (7 - k.val) + 29
  | .store k i el => 22 * (7 - k.val) + 12 + 4 * (3 - i.val) + (4 - el.val)
  | .barB k => 22 * (7 - k.val) + 12 | .fence k => 22 * (7 - k.val) + 11
  | .tma k => 22 * (7 - k.val) + 10 | .commit k => 22 * (7 - k.val) + 9
  | .finalDrain => 7 | .exitArrive => 6 | .exitWait => 5 | .relinquish => 4 | .ldBase => 3
  | .dealloc => 2 | .exit => 1

/-- The rank of a thread's abstract state. -/
@[expose] def rank : Option ThreadD → Nat
  | none => 0
  | some (.inl p) => 2000 - prologueOrd p.site
  | some (.inr (.loader l)) => loaderRank l
  | some (.inr (.mma m)) => mmaRank m
  | some (.inr (.sched s)) => schedRank s
  | some (.inr (.cons c)) => consRank c

/-- A poll counts exactly when it succeeds. -/
theorem counts_of_wait {e : Event} {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait m p ok acq sc) : e.counts = ok := by
  obtain ⟨pc, kind⟩ := e
  simp only at hk
  subst hk
  cases ok <;> rfl
end PTX.Kernels.Fp16Gemm8192.Proof.Bound

/-! ## Loader -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.Bound
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain
/-- A loader event lowers the loader's rank, except a successful poll at its response wait. -/
theorem loader_step {L : Launch} {g : Nat} {l l' : Loader.D} {e : Event} {r : Bool}
    (hi : Loader.Inv l) (hn : Loader.next L g l e = some (some l'))
    (hr : l.site = .clcWait → e.counts = true → r = true) :
    loaderRank l' + (if e.counts then 1 else 0) ≤ loaderRank l + (if r then resetBudget else 0) :=
      by
  obtain ⟨site, m, n, q, cp, rs, x⟩ := l
  have hq := hi.q
  have hq8 := hi.q8
  simp only at hq hq8 hr
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  have hz : 0 ≤ (if r then resetBudget else 0) := Nat.zero_le _
  cases site with
  | wait b =>
    simp only [Loader.next] at hn
    split at hn
    · rename_i _ _ ok _ _ hk
      simp only [Option.some.injEq] at hn
      subst hn
      rw [counts_of_wait hk]
      cases ok
      · simp [loaderRank]
      · simp [loaderRank]
        omega
    · cases hn
  | load b j =>
    simp only [Loader.next] at hn
    have := b.isLt
    have := j.isLt
    split_ifs at hn with h1 h2 h3 <;> simp only [Option.some.injEq] at hn <;> subst hn
    all_goals (try (unfold Loader.endOfTrip; split_ifs))
    all_goals (simp only [loaderRank]; (try split_ifs) <;> (try dsimp only at *) <;> omega)
  | arrive b =>
    simp only [Loader.next] at hn
    have := b.isLt
    split_ifs at hn with h1 <;> simp only [Option.some.injEq] at hn <;> subst hn
    all_goals (try (unfold Loader.endOfTrip; split_ifs))
    all_goals (simp only [loaderRank]; (try split_ifs) <;> (try dsimp only at *) <;> omega)
  | clcWait =>
    simp only [Loader.next] at hn
    split at hn
    · rename_i _ _ ok _ _ hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hok := counts_of_wait hk
      cases ok
      · simp [loaderRank, hok]
      · simp [loaderRank, hok, hr rfl hok, resetBudget]
    · cases hn
  | drain i =>
    simp only [Loader.next] at hn
    have := i.isLt
    split at hn
    · rename_i _ _ ok _ _ hk
      rw [counts_of_wait hk]
      cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
      · subst hn
        simp [loaderRank]
      · split_ifs at hn with h1 <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
          simp only [loaderRank] <;> split_ifs <;> omega
    · cases hn
  | ack =>
    simp only [Loader.next] at hn
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
      simp only [loaderRank] <;> split_ifs <;> omega
  | clcLoad =>
    simp only [Loader.next] at hn
    split at hn
    · simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
      obtain ⟨_, -, rfl⟩ := hn
      simp only [loaderRank]
      split_ifs <;> omega
    · cases hn
  | clcStatus =>
    simp only [Loader.next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      (try split_ifs) <;> simp only [loaderRank] <;> omega
    · cases hn
  | clcFirst =>
    simp only [Loader.next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      simp only [loaderRank]
      split_ifs <;> omega
    · cases hn
  | clcFence =>
    simp only [Loader.next, Option.some.injEq] at hn
    subst hn
    simp only [loaderRank]
    split_ifs <;> omega
  | exitArrive =>
    simp only [Loader.next, Option.some.injEq] at hn
    subst hn
    simp only [loaderRank]
    split_ifs <;> omega
  | exitWait =>
    simp only [Loader.next, Option.some.injEq] at hn
    subst hn
    simp only [loaderRank]
    split_ifs <;> omega
  | exit => simp [Loader.next] at hn
end PTX.Kernels.Fp16Gemm8192.Proof.Bound

/-! ## Mma -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.Bound
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain
/-- An MMA event lowers the MMA thread's rank, except a successful poll at its response wait. -/
theorem mma_step {L : Launch} {g : Nat} {d d' : Mma.D} {e : Event} {r : Bool}
    (hi : Mma.Inv d) (hn : Mma.next L g d e = some (some d'))
    (hr : d.site = .clcWait → e.counts = true → r = true) :
    mmaRank d' + (if e.counts then 1 else 0) ≤ mmaRank d + (if r then resetBudget else 0) := by
  obtain ⟨site, w, q, fp, ap, cp, rs, x⟩ := d
  have hq := hi.q
  have hq4 := hi.q4
  simp only at hq hq4 hr
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  have hz : 0 ≤ (if r then resetBudget else 0) := Nat.zero_le _
  cases site with
  | full s =>
    simp only [Mma.next] at hn
    split at hn
    · rename_i _ _ ok _ _ hk
      simp only [Option.some.injEq] at hn
      subst hn
      rw [counts_of_wait hk]
      cases ok
      · simp [mmaRank]
      · simp [mmaRank]
        omega
    · cases hn
  | accWait =>
    simp only [Mma.next] at hn
    split at hn
    · rename_i _ _ ok _ _ hk
      simp only [Option.some.injEq] at hn
      subst hn
      rw [counts_of_wait hk]
      cases ok
      · simp [mmaRank]
      · simp [mmaRank]
        omega
    · cases hn
  | clcWait =>
    simp only [Mma.next] at hn
    split at hn
    · rename_i _ _ ok _ _ hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hok := counts_of_wait hk
      cases ok
      · simp [mmaRank, hok]
      · simp [mmaRank, hok, hr rfl hok, resetBudget]
    · cases hn
  | mma s j =>
    simp only [Mma.next] at hn
    have := s.isLt
    have := j.isLt
    split_ifs at hn with h1 <;> simp only [Option.some.injEq] at hn <;> subst hn
    all_goals (simp only [mmaRank]; omega)
  | commit s =>
    simp only [Mma.next] at hn
    have := s.isLt
    split_ifs at hn with h1 <;> simp only [Option.some.injEq] at hn <;> subst hn
    all_goals (try (unfold Mma.endOfTrip; split_ifs))
    all_goals (simp only [mmaRank]; (try dsimp only at *); omega)
  | elect =>
    simp only [Mma.next] at hn
    split at hn
    · split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
        simp only [mmaRank] <;> omega
    · cases hn
  | clcLoad =>
    simp only [Mma.next] at hn
    split at hn
    · simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
      obtain ⟨_, -, rfl⟩ := hn
      simp only [mmaRank]
      omega
    · cases hn
  | clcStatus =>
    simp only [Mma.next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      (try split_ifs) <;> simp only [mmaRank] <;> omega
    · cases hn
  | clcFirst =>
    simp only [Mma.next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      simp only [mmaRank]
      omega
    · cases hn
  | accCommit =>
    simp only [Mma.next] at hn
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
      simp only [mmaRank] <;> omega
  | clcFence | ack | exitArrive | exitWait =>
    simp only [Mma.next, Option.some.injEq] at hn
    subst hn
    simp only [mmaRank]
    omega
  | exit => simp [Mma.next] at hn
end PTX.Kernels.Fp16Gemm8192.Proof.Bound

/-! ## Scheduler -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.Bound
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain
/-- A scheduler event lowers the scheduler's rank, except a successful poll at its response
wait. -/
theorem sched_step {L : Launch} {g : Nat} {d d' : Scheduler.D} {e : Event} {r : Bool}
    (hn : Scheduler.next L g d e = some (some d'))
    (hr : d.site = .clcWait → e.counts = true → r = true) :
    schedRank d' + (if e.counts then 1 else 0) ≤ schedRank d + (if r then resetBudget else 0) := by
  obtain ⟨site, ap, cp, rs, x⟩ := d
  simp only at hr
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  have hz : 0 ≤ (if r then resetBudget else 0) := Nat.zero_le _
  cases site with
  | ackWait =>
    simp only [Scheduler.next] at hn
    split at hn
    · rename_i _ _ ok _ _ hk
      rw [counts_of_wait hk]
      cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn <;>
        subst hn <;> simp [schedRank]
    · cases hn
  | clcWait =>
    simp only [Scheduler.next] at hn
    split at hn
    · rename_i _ _ ok _ _ hk
      have hok := counts_of_wait hk
      cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn <;>
        subst hn
      · simp [schedRank, hok]
      · simp [schedRank, hok, hr rfl hok, resetBudget]
    · cases hn
  | elect =>
    simp only [Scheduler.next] at hn
    split at hn
    · split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn
      all_goals (try simp only [Scheduler.loopHead])
      all_goals (try split_ifs)
      all_goals simp only [schedRank]
      all_goals omega
    · cases hn
  | ack =>
    simp only [Scheduler.next] at hn
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn
    all_goals (try simp only [Scheduler.loopHead])
    all_goals (try split_ifs)
    all_goals simp only [schedRank]
    all_goals omega
  | clcLoad =>
    simp only [Scheduler.next] at hn
    split at hn
    · simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
      obtain ⟨_, -, rfl⟩ := hn
      simp only [schedRank]
      omega
    · cases hn
  | clcStatus =>
    simp only [Scheduler.next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      (try split_ifs) <;> simp only [schedRank] <;> omega
    · cases hn
  | clcFirst =>
    simp only [Scheduler.next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      simp only [schedRank]
      omega
    · cases hn
  | tryCancel | arriveTx | clcFence | exitArrive | exitWait =>
    simp only [Scheduler.next, Option.some.injEq] at hn
    subst hn
    simp only [schedRank]
    omega
  | exit => simp [Scheduler.next] at hn
end PTX.Kernels.Fp16Gemm8192.Proof.Bound

/-! ## Consumer -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.Bound
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain
set_option linter.unusedSectionVars false
variable [CodeParams]
/-- A consumer event lowers the consumer's rank, except a successful poll at its response wait. -/
theorem cons_step {L : Launch} {g : Nat} {d d' : Consumer.D} {e : Event} {r : Bool}
    (hn : Consumer.next L g d e = some (some d'))
    (hr : d.site = .clcWait → e.counts = true → r = true) :
    consRank d' + (if e.counts then 1 else 0) ≤ consRank d + (if r then resetBudget else 0) := by
  obtain ⟨site, m, n, m', n', cp, ap, rs, x, acc, base⟩ := d
  simp only at hr
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  have hz : 0 ≤ (if r then resetBudget else 0) := Nat.zero_le _
  cases site with
  | clcWait =>
    simp only [Consumer.next] at hn
    split at hn
    · rename_i _ _ ok _ _ hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hok := counts_of_wait hk
      cases ok
      · simp [consRank, hok]
      · simp [consRank, hok, hr rfl hok, resetBudget]
    · cases hn
  | accWait =>
    simp only [Consumer.next] at hn
    split at hn
    · rename_i _ _ ok _ _ hk
      simp only [Option.some.injEq] at hn
      subst hn
      rw [counts_of_wait hk]
      cases ok <;> simp [consRank]
    · cases hn
  | load j =>
    simp only [Consumer.next] at hn
    have := j.isLt
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      simp only [consRank]
      omega
    · cases hn
  | store k i el =>
    simp only [Consumer.next] at hn
    have := k.isLt
    have := i.isLt
    have := el.isLt
    split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
      simp only [consRank] <;> omega
  | clcLoad =>
    simp only [Consumer.next] at hn
    split at hn
    · simp only [Option.map_eq_some_iff, Option.some.injEq] at hn
      obtain ⟨_, -, rfl⟩ := hn
      simp only [consRank]
      omega
    · cases hn
  | clcStatus | clcFirst =>
    simp only [Consumer.next] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      (try split_ifs) <;> simp only [consRank] <;> omega
    · cases hn
  | ldBase =>
    simp only [Consumer.next] at hn
    repeat' (first | split at hn)
    all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
    all_goals (try subst hn)
    all_goals (try simp only [consRank])
    all_goals omega
  | exit => simp [Consumer.next] at hn
  | _ =>
    simp only [Consumer.next] at hn
    repeat' (first | split_ifs at hn)
    all_goals (simp only [Option.some.injEq] at hn)
    all_goals (subst hn)
    all_goals (simp only [consRank])
    all_goals omega
end PTX.Kernels.Fp16Gemm8192.Proof.Bound

/-! ## Work -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.Bound
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain
set_option linter.unusedSectionVars false
variable [CodeParams]
set_option linter.unusedSimpArgs false in
/-- A prologue event lowers the rank: the next prologue site comes later, and a role starts below
the prologue. -/
theorem prologue_step {L : Launch} {g : Nat} {p : Prologue.D} {σ' : ThreadD} {e : Event}
    (hn : Prologue.next L g p e = some (some σ')) :
    rank (some σ') + (if e.counts then 1 else 0) ≤ rank (some (.inl p)) := by
  have hc : (if e.counts then 1 else 0) ≤ 1 := by split <;> omega
  suffices h : rank (some σ') + 1 ≤ rank (some (.inl p)) by omega
  obtain ⟨site, w⟩ := p
  cases site
  all_goals simp only [Prologue.next] at hn
  all_goals (repeat' (first | split_ifs at hn | split at hn))
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp only [rank, prologueOrd, loaderRank, mmaRank, schedRank, consRank,
    Prologue.afterElect, Prologue.afterInits, Prologue.loaderStart, Prologue.loaderIdle,
    Prologue.mmaStart, Prologue.consStart, Prologue.schedStart]
  all_goals (try split_ifs)
  all_goals (try simp only [prologueOrd])
  all_goals omega

/-- A counted event of a thread lowers the rank of its abstract state, except a successful poll at
a role's response wait (`r`). -/
theorem rank_step {L : Launch} {g : Nat} {d d' : ThreadD} {e : Event} {r : Bool}
    (hinv : (code L g).inv d) (hn : (code L g).next d e = some (some d'))
    (hr : d.AtClcWait → e.counts = true → r = true) :
    rank (some d') + (if e.counts then 1 else 0) ≤
      rank (some d) + (if r then resetBudget else 0) := by
  rcases d with p | (l | m | s | c)
  · have h := prologue_step (L := L) (g := g) (p := p) (e := e) hn
    omega
  · change (Loader.next L g l e).map (Option.map (.inr ∘ .loader)) = some (some d') at hn
    cases hl : Loader.next L g l e with
    | none => rw [hl] at hn; cases hn
    | some o =>
      rw [hl] at hn
      cases o with
      | none => cases hn
      | some l' =>
        simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hn
        subst hn
        exact loader_step (CodeParams.inv_loader hinv) hl hr
  · change (Mma.next L g m e).map (Option.map (.inr ∘ .mma)) = some (some d') at hn
    cases hm : Mma.next L g m e with
    | none => rw [hm] at hn; cases hn
    | some o =>
      rw [hm] at hn
      cases o with
      | none => cases hn
      | some m' =>
        simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hn
        subst hn
        exact mma_step (CodeParams.inv_mma hinv) hm hr
  · change (Scheduler.next L g s e).map (Option.map (.inr ∘ .sched)) = some (some d') at hn
    cases hs : Scheduler.next L g s e with
    | none => rw [hs] at hn; cases hn
    | some o =>
      rw [hs] at hn
      cases o with
      | none => cases hn
      | some s' =>
        simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hn
        subst hn
        exact sched_step hs hr
  · change (Consumer.next L g c e).map (Option.map (.inr ∘ .cons)) = some (some d') at hn
    cases hc' : Consumer.next L g c e with
    | none => rw [hc'] at hn; cases hn
    | some o =>
      rw [hc'] at hn
      cases o with
      | none => cases hn
      | some c' =>
        simp only [Option.map_some, Option.some.injEq, Function.comp_apply] at hn
        subst hn
        exact cons_step hc' hr

/-- **The work of a thread.** A thread has at most `2002 + resetBudget` counted events per
successful poll of its CTA's response barrier. -/
theorem counted_work {L : Launch} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {g : Nat} (hg : g < L.threads) :
    (X.tr g).countP Event.counts ≤
      2002 + resetBudget * okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  refine (Frame.count_le ht.sound hX hg ht.tracked (fun d => rank (some d))
    (okPoll (clcResp L g)) resetBudget fun k d d' e hk hσ hinv hn =>
      rank_step hinv hn fun hd hc => ?_).trans (by simp [rank, prologueOrd, okPolls])
  obtain ⟨p, ok, acq, sc, hke⟩ := ht.clc_wait_event hg hk hσ hd
  have hok : ok = true := (counts_of_wait hke).symm.trans hc
  subst hok
  obtain ⟨pc, kind⟩ := e
  simp only at hke
  subst hke
  simp [okPoll_wait (m := clcResp L g) rfl]
end PTX.Kernels.Fp16Gemm8192.Proof.Bound
