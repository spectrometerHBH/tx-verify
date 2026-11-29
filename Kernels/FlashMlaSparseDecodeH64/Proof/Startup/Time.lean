-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Ref
public import Lemmas.Tmem.PairProtocol
public import Lemmas.Kernel.FullVote

public section
-- Merged from Time.lean
/-! # The startup's local time

A startup state is at the pc of its site, two above it (`time`): the code runs forward from the
first shuffle (pc 6) to the CTA barrier (pc 97), so a lane at the barrier is after every lane
before it, and every startup time is at least `2` (the wait-step's lower bound) and below `100`,
under the warpgroups' times (`Common/Time.lean`). The allocation is one below: its address store
(`allocSt`, the same pc) is a later state of lane 0, so a collective's lane is later after it.
An exit state is never a state of the glued machine. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup

/-- **The startup's time.** -/
@[expose]
def time (d : D) : Nat :=
  match d.site with
  | .alloc => 92
  | s => s.pc + 2

theorem time_ge (d : D) : 2 ≤ time d := by
  unfold time; split <;> omega

/-- Off the allocation a state is two above its pc. -/
theorem time_of_ne {d : D} (h : d.site ≠ .alloc) : time d = d.site.pc + 2 := by
  unfold time; split <;> simp_all

theorem time_le (d : D) : time d ≤ d.site.pc + 2 := by
  unfold time; split <;> simp_all [Site.pc]

/-- Every site but an exit is at or before the CTA barrier. -/
theorem Site.pc_le (s : Site) (hs : ∀ r, s ≠ .enter r) : s.pc ≤ 97 := by
  cases s with
  | enter r => exact absurd rfl (hs r)
  | init n => fin_cases n <;> decide
  | sh j => fin_cases j <;> decide
  | elect j => fin_cases j <;> decide
  | _ => decide

/-- The only site at pc 97 is the barrier. -/
theorem Site.eq_bar {s : Site} (hs : ∀ r, s ≠ .enter r) (h : s.pc = 97) : s = .bar := by
  cases s with
  | enter r => exact absurd rfl (hs r)
  | init n => revert h; fin_cases n <;> decide
  | sh j => revert h; fin_cases j <;> decide
  | elect j => revert h; fin_cases j <;> decide
  | bar => rfl
  | _ => revert h; decide

/-- Every startup state before its exit is before time `100`. -/
theorem time_lt {d : D} (hx : exitOf d = none) : time d < 100 := by
  have := Site.pc_le d.site fun r hr => by simp [exitOf, hr] at hx
  have := time_le d
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
end

public section
-- Merged from Measure.lean
/-! # The startup's termination measure

The startup's sites in program order (`measure`, `0` to `34`): every transition raises it
(`measure_step`), so a thread makes at most `35` startup events. The glued measure
(`Common/Measure.lean`) puts the warpgroups' states above it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX

/-- The rank of a site in program order. -/
@[expose]
def Site.rank : Site → Nat
  | .sh j => j.val
  | .elect j => 2 + j.val
  | .init n => 4 + n.val
  | .fence => 27
  | .alloc => 28
  | .allocSt => 29
  | .ld => 30
  | .trap => 31
  | .relinq => 32
  | .bar => 33
  | .enter _ => 34

/-- **The startup's measure.** -/
@[expose]
def measure (d : D) : Nat := d.site.rank

theorem measure_le (d : D) : measure d ≤ 34 := by
  obtain ⟨site, x1, x2⟩ := d
  cases site <;> simp only [measure, Site.rank] <;> omega

/-- **Every startup transition raises the measure.** -/
theorem measure_step {L : Launch} {g : Nat} {d d' : D} {e : Event}
    (h : succ L g d e = some (some d')) : measure d < measure d' := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j =>
    simp only [succ] at h
    split at h
    · simp only [word32] at h
      split at h
      · rcases j with ⟨_ | _ | _, hj⟩
        · simp only [Option.some.injEq] at h
          subst h
          simp [measure, Site.rank]
        · simp only [Option.some.injEq] at h
          split_ifs at h <;> subst h <;> simp [measure, Site.rank]
        · omega
      · cases h
    · cases h
  | elect j =>
    simp only [succ] at h
    split at h
    · rcases j with ⟨_ | _ | _, hj⟩
      · simp only [Option.some.injEq] at h
        subst h
        simp [measure, Site.rank]
      · simp only [Option.some.injEq] at h
        split_ifs at h <;> subst h <;> simp [measure, Site.rank]
      · omega
    · cases h
  | init n =>
    simp only [succ, Option.some.injEq] at h
    subst h
    simp only [measure, initSucc]
    split
    · simp [Site.rank]
    · simp only [Site.rank]
      omega
  | ld =>
    simp only [succ] at h
    split at h <;> try cases h
    split at h <;> try cases h
    simp only [afterLd] at h
    split at h <;> try cases h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      simp [measure, Site.rank]
  | alloc =>
    simp only [succ, Option.some.injEq] at h
    split_ifs at h <;> subst h <;> simp [measure, Site.rank]
  | bar =>
    simp only [succ, Option.some.injEq] at h
    subst h
    simp only [measure, enterOf]
    split_ifs <;> simp [Site.rank]
  | trap => simp [succ] at h
  | enter r => simp [succ] at h
  | fence => simp only [succ, Option.some.injEq] at h; subst h; simp [measure, Site.rank]
  | allocSt => simp only [succ, Option.some.injEq] at h; subst h; simp [measure, Site.rank]
  | relinq => simp only [succ, Option.some.injEq] at h; subst h; simp [measure, Site.rank]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
end

public section
-- Merged from TcOrd.lean
/-! # The startup's warp-collective `tcgen05` events

The startup's collective events are its paired Tensor Memory operations (warp 0's allocation and
relinquishment), so the ledger's count of those (`RefT`) counts its collectives (`ev_tc`); they
are fired at the allocation and relinquishment sites (`ev_tmem`, times 92 and 98), and a state
with fewer of them is no later (`time_refT`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Flow.Arith32

/-- **A startup event is collective exactly when it is a paired Tensor Memory operation**, and
it is no vote. -/
theorem ev_tc {L : Launch} {g : Nat} {d : D} {e : Event} (hx : ∀ r, d.site ≠ .enter r)
    (hev : Ev L g d e) :
    isTcColl e = Tmem.Pair.isTmemOp e ∧ Flow.voteWith (2 ^ 32 - 1) e = false := by
  obtain ⟨site, x1, x2⟩ := d
  obtain ⟨pc, kd⟩ := e
  cases site
  case enter r => exact absurd rfl (hx r)
  case sh j =>
    fin_cases j <;> obtain ⟨_, _, h⟩ := hev <;> simp only at h <;> subst h <;> exact ⟨rfl, rfl⟩
  case elect j => obtain ⟨_, _, -, h⟩ := hev; simp only at h; subst h; exact ⟨rfl, rfl⟩
  case ld =>
    rcases hev with ⟨_, _, h, -⟩ | ⟨f, h⟩ <;> simp only at h <;> subst h <;> exact ⟨rfl, rfl⟩
  case allocSt => obtain ⟨_, -, h⟩ := hev; simp only at h; subst h; exact ⟨rfl, rfl⟩
  all_goals simp only [Ev] at hev; subst hev
  all_goals exact ⟨rfl, rfl⟩

/-- **The paired operations are fired at the allocation and the relinquishment.** -/
theorem ev_tmem {L : Launch} {g : Nat} {d : D} {e : Event} (hx : ∀ r, d.site ≠ .enter r)
    (hev : Ev L g d e) :
    Tmem.Pair.isTmemOp e = (decide (d.site = .alloc) || decide (d.site = .relinq)) := by
  obtain ⟨site, x1, x2⟩ := d
  obtain ⟨pc, kd⟩ := e
  cases site
  case enter r => exact absurd rfl (hx r)
  case sh j => fin_cases j <;> obtain ⟨_, _, h⟩ := hev <;> simp only at h <;> subst h <;> rfl
  case elect j => obtain ⟨_, _, -, h⟩ := hev; simp only at h; subst h; rfl
  case ld => rcases hev with ⟨_, _, h, -⟩ | ⟨f, h⟩ <;> simp only at h <;> subst h <;> rfl
  case allocSt => obtain ⟨_, -, h⟩ := hev; simp only at h; subst h; rfl
  all_goals simp only [Ev] at hev; subst hev
  all_goals rfl

/-- **A startup state with no paired operation is no later than the allocation**, strictly off
it; with at most one, no later than the relinquishment, strictly off it. -/
theorem time_refT {d : D} {t : Nat} (hT : RefT d t) (hx : ∀ r, d.site ≠ .enter r)
    (hw : d.site = .bar → scmpi .ne .b d.x2 0 = false) :
    (t = 0 → time d + (if d.site = .alloc then 0 else 1) ≤ 92) ∧
      (t ≤ 1 → time d + (if d.site = .relinq then 0 else 1) ≤ 98) := by
  obtain ⟨site, x1, x2⟩ := d
  cases site
  case enter r => exact absurd rfl (hx r)
  case init n =>
    simp only [RefT] at hT
    fin_cases n <;> simp [time, Site.pc, initPc, hT.1]
  all_goals simp_all [RefT, time, Site.pc]
  all_goals (rename_i j; fin_cases j <;> simp)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
end
