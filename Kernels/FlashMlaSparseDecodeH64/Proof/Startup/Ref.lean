-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Shape
public import Lemmas.Hw.Tmem.PairProtocol
public import Lemmas.Kernel.FullVote
public import Lemmas.V5.Progress.Warp
import Lemmas.V5.Arith
import Lemmas.V5.Core.Values

section

public section
-- Merged from Ref.lean
/-! # The startup's reference invariant

`Ref d mi b0`: at state `d`, with `mi` mbarrier initializations and `b0` events on CTA barrier 0
among the thread's events before it. Before the initializations none; before initialization `n`
exactly `n`; at the fence all 23; after the fence path or the path of a lane that lost the
election, `0` or `23`. Barrier 0 has not been passed before the hand-off, once at it. The `trap`
(a nonzero allocation word) has the counts of the read-back; that it is not reached is the
row `AllocRead` (`Iface/MemRows.lean`), proved from the following theorem. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX

/-- **The startup's reference invariant.** -/
@[expose]
def Ref (d : D) (mi b0 : Nat) : Prop :=
  match d.site with
  | .sh _ | .elect _ => mi = 0 ∧ b0 = 0
  | .init n => mi = n.val ∧ b0 = 0
  | .fence => mi = 23 ∧ b0 = 0
  | .alloc | .allocSt | .ld | .trap | .relinq | .bar => (mi = 0 ∨ mi = 23) ∧ b0 = 0
  | .enter _ => (mi = 0 ∨ mi = 23) ∧ b0 = 1

/-- **The startup's words**: at state `d`, with `sh` shuffles among the thread's events before
it. At shuffle `j` the thread made `j` shuffles, and the first returned the launch's warpgroup
word (`wgW`); after the second both recorded words are the launch's (`wgW`, `warpW`), and on the
path of the elections (`x2 = 0`) the thread is in warp 0. The words are what the shuffles' source
lane sent (`Common/Recv.lean`), which the following premise owes. -/
@[expose]
def RefW (L : Launch) (g : Nat) (d : D) (sh : Nat) : Prop :=
  match d.site with
  | .sh j => sh = j.val ∧ (j.val = 1 → d.x1 = wgW L g)
  | .bar | .enter _ => sh = 2 ∧ d.x1 = wgW L g ∧ d.x2 = warpW L g
  | _ => sh = 2 ∧ d.x1 = wgW L g ∧ d.x2 = warpW L g ∧ warpOf L g = 0

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
end

public section
-- Merged from RefT.lean
/-! # The startup's paired Tensor Memory operations

`RefT d t`: at state `d`, with `t` paired Tensor Memory operations (`Tmem.Pair.isTmemOp`) among
the thread's events before it. On the path of the elections (the warp word `x2` is `0`) none
before the allocation, one from it to the relinquishment; at the barrier and after it two in
warp 0 (`x2 = 0`) and none in the other warps. `refT_next`: a step keeps it at the count bumped
by its event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

/-- **The startup's count of paired Tensor Memory operations.** -/
@[expose]
def RefT (d : D) (t : Nat) : Prop :=
  match d.site with
  | .sh _ => t = 0
  | .elect _ | .init _ | .fence | .alloc => t = 0 ∧ scmpi .ne .b d.x2 0 = false
  | .allocSt | .ld | .trap | .relinq => t = 1 ∧ scmpi .ne .b d.x2 0 = false
  | .bar | .enter _ => t = if scmpi .ne .b d.x2 0 then 0 else 2

variable {L : Launch} {g : Nat}

/-- The first state has made no operation. -/
theorem refT_init : RefT (siteMachine L g).init 0 := rfl

/-- **The count is kept by every startup step.** -/
theorem refT_next {d d' : D} {e : Event} {t : Nat} (hT : RefT d t) (hev : Ev L g d e)
    (hs : succ L g d e = some (some d')) :
    RefT d' (t + if Tmem.Pair.isTmemOp e then 1 else 0) := by
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j =>
    simp only [RefT] at hT
    subst hT
    fin_cases j <;> obtain ⟨r, ok, hk⟩ := hev <;> simp only at hk <;> subst hk <;>
      simp only [succ] at hs
    · obtain ⟨x, rfl⟩ : ∃ x, d' = { site := .sh 1, x1 := x, x2 := x2 } := by
        unfold word32 at hs
        split at hs
        · exact ⟨_, (Option.some.inj (Option.some.inj hs)).symm⟩
        · cases hs
      simp [RefT, Tmem.Pair.isTmemOp]
    · unfold word32 at hs
      split at hs
      · rename_i x
        by_cases hx : scmpi .ne .b x 0 = true <;>
          simp only [hx, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at hs <;> subst hs <;>
          simp [RefT, Tmem.Pair.isTmemOp, hx]
      · cases hs
  | elect j =>
    obtain ⟨inst, ld, -, hk⟩ := hev
    simp only at hk
    subst hk
    obtain ⟨rfl, h2⟩ := hT
    simp only [succ] at hs
    fin_cases j <;> simp only [Option.some.injEq] at hs
    · subst hs; simp [RefT, Tmem.Pair.isTmemOp, h2]
    · split_ifs at hs <;> subst hs <;> simp [RefT, Tmem.Pair.isTmemOp, h2]
  | init n =>
    simp only [Ev] at hev
    subst hev
    obtain ⟨rfl, h2⟩ := hT
    simp only [succ, Option.some.injEq] at hs
    subst hs
    simp only [initSucc]
    split <;> simp [RefT, Tmem.Pair.isTmemOp, h2]
  | fence =>
    simp only [Ev] at hev
    subst hev
    obtain ⟨rfl, h2⟩ := hT
    simp only [succ, Option.some.injEq] at hs
    subst hs
    simp [RefT, Tmem.Pair.isTmemOp, h2]
  | alloc =>
    simp only [Ev] at hev
    subst hev
    obtain ⟨rfl, h2⟩ := hT
    simp only [succ, Option.some.injEq] at hs
    split_ifs at hs <;> subst hs <;> simp [RefT, Tmem.Pair.isTmemOp, h2]
  | allocSt =>
    obtain ⟨col, -, hk⟩ := hev
    simp only at hk
    subst hk
    obtain ⟨rfl, h2⟩ := hT
    simp only [succ, Option.some.injEq] at hs
    subst hs
    simp [RefT, Tmem.Pair.isTmemOp, h2]
  | ld =>
    obtain ⟨rfl, h2⟩ := hT
    simp only [succ] at hs
    split at hs
    · split at hs
      · rename_i v _
        unfold afterLd at hs
        split at hs
        · split_ifs at hs <;> obtain rfl := Option.some.inj (Option.some.inj hs) <;>
            simp [RefT, Tmem.Pair.isTmemOp, h2]
        · cases hs
      · cases hs
    · cases hs
  | trap => simp [succ] at hs
  | relinq =>
    simp only [Ev] at hev
    subst hev
    obtain ⟨rfl, h2⟩ := hT
    simp only [succ, Option.some.injEq] at hs
    subst hs
    simp [RefT, Tmem.Pair.isTmemOp, h2]
  | bar =>
    simp only [Ev] at hev
    subst hev
    simp only [succ, Option.some.injEq] at hs
    subst hs
    simp only [RefT] at hT
    simp only [Tmem.Pair.isTmemOp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    unfold enterOf
    split_ifs <;> simp [RefT, hT]
  | enter r => simp [succ] at hs

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
end

public section
-- Merged from RefNext.lean
/-! # The startup's reference invariant is kept by every step

`refNext`: from a state with `Ref` and `RefW` (with `mi` initializations, `b0` barrier-0 events
and `sh` shuffles before it), an event of its shape leads to a state with both, at the counts
bumped by the event (the ledger `up`). One fact comes from other lanes, as a premise: `hrecv`,
the shuffle's word: what the source lane sent, the launch's warpgroup word at the first shuffle
and its warp word at the second (`Common/Recv.lean`, `startup_recv`). The read-back at pc 92
may read any word: a zero word goes on to the relinquishment, any other to the `trap`, which
keeps the read-back's counts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

/-- The count of a class after event `e`. -/
abbrev up (p : Event → Bool) (n : Nat) (e : Event) : Nat := n + if p e then 1 else 0

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The warp word is `0` only in warp 0. -/
theorem warpW_ne (hp : Pre P L m) :
    scmpi .ne .b (warpW L g) 0 = decide (warpOf L g ≠ 0) := by
  have hw := warpOf_lt (g := g) hp
  change compare .ne .b 32 (truncBits 32 (BitVec.ofNat 64 (warpOf L g))) 0 = _
  rw [V5.Core.truncBits_ofNat (by omega : warpOf L g < 2 ^ 32) (by decide),
    V5.Arith.compare_b, V5.Arith.toNat_ofNat_of_lt (by omega)]
  rfl

/-- **The first state has the reference invariant** (no event before it). -/
theorem ref_init : Ref (siteMachine L g).init 0 0 ∧ RefW L g (siteMachine L g).init 0 := by
  simp [Ref, RefW]

/-- **The reference invariant is kept by every startup step.** -/
theorem refNext (hp : Pre P L m) {d d' : D} {e : Event} {mi b0 sh : Nat}
    (hR : Ref d mi b0) (hW : RefW L g d sh) (hev : Ev L g d e)
    (hs : succ L g d e = some (some d'))
    (hrecv : ∀ a r ok, e.kind = .shfl .idx a 0 31 r ok →
      r = w32 (if sh = 0 then wgW L g else warpW L g)) :
    Ref d' (up isMbInit mi e) (up isBar0 b0 e) ∧ RefW L g d' (up Execution.isShfl sh e) := by
  obtain ⟨pc, kd⟩ := e
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j =>
    rcases j with ⟨_ | _ | _, hj⟩
    · obtain ⟨r, ok, hk⟩ := hev
      simp only at hk
      subst hk
      obtain ⟨hsh, -⟩ := hW
      have hr := hrecv _ r ok rfl
      simp only at hsh
      subst hsh
      simp only [↓reduceIte] at hr
      subst hr
      simp only [succ, word32, Option.some.injEq] at hs
      subst hs
      obtain ⟨h1, h2⟩ := hR
      simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2]
    · obtain ⟨r, ok, hk⟩ := hev
      simp only at hk
      subst hk
      obtain ⟨hsh, hx1⟩ := hW
      have hr := hrecv _ r ok rfl
      dsimp only at hx1
      simp only [Nat.zero_add] at hsh
      subst hsh
      simp only [one_ne_zero, ↓reduceIte] at hr
      subst hr
      have hx1' := hx1 rfl
      obtain ⟨h1, h2⟩ := hR
      simp only [succ, word32, warpW_ne hp] at hs
      by_cases hw : warpOf L g = 0
      · simp only [hw, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hs
        subst hs
        simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hx1', hw]
      · simp only [hw, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hx1']
    · omega
  | elect j =>
    obtain ⟨inst, ld, -, hk⟩ := hev
    simp only at hk
    subst hk
    obtain ⟨h1, h2⟩ := hR
    obtain ⟨hsh, hx1, hx2, hw⟩ := hW
    dsimp only at hx1 hx2
    rcases j with ⟨_ | _ | _, hj⟩
    · simp only [succ, Option.some.injEq] at hs
      subst hs
      simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hsh, hx1, hx2, hw]
    · simp only [succ, Option.some.injEq] at hs
      split_ifs at hs <;> subst hs <;>
        simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hsh, hx1, hx2, hw]
    · omega
  | init n =>
    simp only [Ev] at hev
    subst hev
    obtain ⟨h1, h2⟩ := hR
    obtain ⟨hsh, hx1, hx2, hw⟩ := hW
    dsimp only at hx1 hx2
    simp only [succ, Option.some.injEq] at hs
    subst hs
    simp only [initSucc]
    split
    · simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hsh, hx1, hx2, hw]
    · rename_i hlt
      have hn : n.val = 22 := by have := n.isLt; omega
      simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hsh, hx1, hx2, hw, hn]
  | fence =>
    simp only [Ev] at hev
    subst hev
    obtain ⟨h1, h2⟩ := hR
    obtain ⟨hsh, hx1, hx2, hw⟩ := hW
    dsimp only at hx1 hx2
    simp only [succ, Option.some.injEq] at hs
    subst hs
    simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hsh, hx1, hx2, hw]
  | alloc =>
    simp only [Ev] at hev
    subst hev
    obtain ⟨h1, h2⟩ := hR
    obtain ⟨hsh, hx1, hx2, hw⟩ := hW
    dsimp only at hx1 hx2
    simp only [succ, Option.some.injEq] at hs
    split_ifs at hs <;> subst hs <;>
      simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hsh, hx1, hx2, hw]
  | allocSt =>
    obtain ⟨col, -, hk⟩ := hev
    simp only at hk
    subst hk
    obtain ⟨h1, h2⟩ := hR
    obtain ⟨hsh, hx1, hx2, hw⟩ := hW
    dsimp only at hx1 hx2
    simp only [succ, Option.some.injEq] at hs
    subst hs
    simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hsh, hx1, hx2, hw]
  | ld =>
    obtain ⟨h1, h2⟩ := hR
    obtain ⟨hsh, hx1, hx2, hw⟩ := hW
    dsimp only at hx1 hx2
    simp only [succ] at hs
    split at hs
    · split at hs
      · simp only [afterLd] at hs
        split at hs
        · split_ifs at hs <;> simp only [Option.some.injEq] at hs <;> subst hs <;>
            simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hsh, hx1, hx2, hw]
        · cases hs
      · cases hs
    · cases hs
  | trap => simp [succ] at hs
  | relinq =>
    simp only [Ev] at hev
    subst hev
    obtain ⟨h1, h2⟩ := hR
    obtain ⟨hsh, hx1, hx2, hw⟩ := hW
    dsimp only at hx1 hx2
    simp only [succ, Option.some.injEq] at hs
    subst hs
    simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hsh, hx1, hx2]
  | bar =>
    simp only [Ev] at hev
    subst hev
    obtain ⟨h1, h2⟩ := hR
    obtain ⟨hsh, hx1, hx2⟩ := hW
    dsimp only at hx1 hx2
    simp only [succ, Option.some.injEq] at hs
    subst hs
    simp only [enterOf]
    split_ifs <;>
      simp [Ref, RefW, up, isMbInit, isBar0, Execution.isShfl, h1, h2, hsh, hx1, hx2]
  | enter r => simp [succ] at hs

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
end

end

section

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
open PTX
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

/-- **A startup event is collective exactly when it is a paired Tensor Memory operation**, and
it is no vote. -/
theorem ev_tc {L : Launch} {g : Nat} {d : D} {e : Event} (hx : ∀ r, d.site ≠ .enter r)
    (hev : Ev L g d e) :
    isTcColl e = Tmem.Pair.isTmemOp e ∧ PCC.voteWith (2 ^ 32 - 1) e = false := by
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

end

section

public section

/-! # The startup's warp collectives

A startup state has made `ncS` warp collectives: the shuffles at pcs 6 and 9, then, on warp 0 (the
recorded warp word `x2` is zero), the elections at pcs 16 and 31. A step adds one exactly when its
event is a collective (`ncS_step`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- Whether the recorded warp word is nonzero, as the code's comparison at pc 12 reads it. -/
@[expose]
def notWarp0 (x2 : BitVec 64) : Bool := scmpi .ne .b x2 0

/-- **The collectives a startup state has made.** -/
@[expose]
def ncS (d : D) : Nat :=
  match d.site with
  | .sh j => j.val
  | .elect j => 2 + j.val
  | _ => if notWarp0 d.x2 then 2 else 4

/-- Off the shuffles and elections the count is the warp's. -/
theorem ncS_other {d : D} (hs : ∀ j, d.site ≠ .sh j) (he : ∀ j, d.site ≠ .elect j) :
    ncS d = if notWarp0 d.x2 then 2 else 4 := by
  obtain ⟨site, x1, x2⟩ := d
  cases site <;> simp_all [ncS]

theorem enterOf_x2 (d : D) : (enterOf d).x2 = d.x2 := by
  unfold enterOf; split_ifs <;> rfl

theorem enterOf_sh (d : D) : ∀ j, (enterOf d).site ≠ .sh j := by
  unfold enterOf; split_ifs <;> simp

theorem enterOf_elect (d : D) : ∀ j, (enterOf d).site ≠ .elect j := by
  unfold enterOf; split_ifs <;> simp

variable {L : Launch} {g : Nat}

/-- **A startup step adds one collective exactly when its event is one.** -/
theorem ncS_step {d d' : D} {e : Event} (hev : Ev L g d e) (hu : ∀ f, e.kind ≠ .ub f)
    (hw : ∀ j, d.site = .elect j → notWarp0 d.x2 = false)
    (hs : succ L g d e = some (some d')) :
    ncS d' = ncS d + if V5.Progress.isWarpColl e = true then 1 else 0 := by
  obtain ⟨site, x1, x2⟩ := d
  obtain ⟨pc, kind⟩ := e
  cases site with
  | sh j =>
    fin_cases j
    · simp only [Ev] at hev
      obtain ⟨r, ok, rfl⟩ := hev
      simp only [succ, word32] at hs
      split at hs
      · cases hs; simp [ncS, V5.Progress.isWarpColl]
      · simp at hs
    · simp only [Ev] at hev
      obtain ⟨r, ok, rfl⟩ := hev
      simp only [succ, word32] at hs
      split at hs
      · split at hs <;> cases hs <;> simp_all [ncS, V5.Progress.isWarpColl, notWarp0]
      · simp at hs
  | elect j =>
    simp only [Ev] at hev
    obtain ⟨inst, ld, -, rfl⟩ := hev
    fin_cases j
    · simp only [succ] at hs; cases hs; simp [ncS, V5.Progress.isWarpColl]
    · have h0 := hw 1 rfl
      simp only [notWarp0] at h0
      simp only [succ] at hs
      split at hs <;> cases hs <;> simp [ncS, V5.Progress.isWarpColl, notWarp0, h0]
  | trap => simp only [succ] at hs; cases hs
  | enter r => simp only [succ] at hs; cases hs
  | init n =>
    simp only [Ev] at hev
    subst hev
    simp only [succ] at hs
    cases hs
    rw [ncS_other (by simp [initSucc]; split <;> simp) (by simp [initSucc]; split <;> simp),
      ncS_other (by simp) (by simp)]
    simp [V5.Progress.isWarpColl]
  | fence =>
    simp only [Ev] at hev; subst hev; simp only [succ] at hs; cases hs
    rw [ncS_other (by simp) (by simp), ncS_other (by simp) (by simp)]; simp [V5.Progress.isWarpColl]
  | alloc =>
    simp only [Ev] at hev; subst hev; simp only [succ] at hs
    split at hs <;> cases hs <;>
      (rw [ncS_other (by simp) (by simp), ncS_other (by simp) (by simp)]
       simp [V5.Progress.isWarpColl])
  | allocSt =>
    simp only [Ev] at hev
    obtain ⟨col, -, rfl⟩ := hev
    simp only [succ] at hs; cases hs
    rw [ncS_other (by simp) (by simp), ncS_other (by simp) (by simp)]; simp [V5.Progress.isWarpColl]
  | ld =>
    simp only [Ev] at hev
    rcases hev with ⟨a, bs, rfl, -⟩ | ⟨f, hf⟩
    · simp only [succ] at hs
      split at hs
      · simp only [afterLd] at hs
        split at hs
        · split at hs <;> cases hs <;>
            (rw [ncS_other (by simp) (by simp), ncS_other (by simp) (by simp)];
             simp [V5.Progress.isWarpColl])
        · cases hs
      · cases hs
    · exact absurd hf (hu f)
  | relinq =>
    simp only [Ev] at hev; subst hev; simp only [succ] at hs; cases hs
    rw [ncS_other (by simp) (by simp), ncS_other (by simp) (by simp)]; simp [V5.Progress.isWarpColl]
  | bar =>
    simp only [Ev] at hev; subst hev; simp only [succ] at hs; cases hs
    rw [ncS_other (enterOf_sh _) (enterOf_elect _), ncS_other (by simp) (by simp), enterOf_x2]
    simp [V5.Progress.isWarpColl]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup

end
