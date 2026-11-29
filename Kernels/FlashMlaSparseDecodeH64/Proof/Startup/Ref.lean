-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Shape
public import Lemmas.Tmem.PairProtocol
import Lemmas.Flow.AllocTmpl

@[expose] public section
-- Merged from Ref.lean
/-! # The startup's reference invariant

`Ref d mi b0`: at state `d`, with `mi` mbarrier initializations and `b0` events on CTA barrier 0
among the thread's events before it. Before the initializations none; before initialization `n`
exactly `n`; at the fence all 23; after the fence path or the path of a lane that lost the
election, `0` or `23`. Barrier 0 has not been passed before the hand-off, once at it. The `trap`
(a nonzero allocation word) has the counts of the read-back; that it is not reached is the
row `AllocRead` (`Iface/AllocRead.lean`), proved from the following theorem. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX

/-- **The startup's reference invariant.** -/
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
def RefW (L : Launch) (g : Nat) (d : D) (sh : Nat) : Prop :=
  match d.site with
  | .sh j => sh = j.val ∧ (j.val = 1 → d.x1 = wgW L g)
  | .bar | .enter _ => sh = 2 ∧ d.x1 = wgW L g ∧ d.x2 = warpW L g
  | _ => sh = 2 ∧ d.x1 = wgW L g ∧ d.x2 = warpW L g ∧ warpOf L g = 0

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
end

@[expose] public section
-- Merged from RefT.lean
/-! # The startup's paired Tensor Memory operations

`RefT d t`: at state `d`, with `t` paired Tensor Memory operations (`Tmem.Pair.isTmemOp`) among
the thread's events before it. On the path of the elections (the warp word `x2` is `0`) none
before the allocation, one from it to the relinquishment; at the barrier and after it two in
warp 0 (`x2 = 0`) and none in the other warps. `refT_next`: a step keeps it at the count bumped
by its event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Startup
open PTX PTX.Flow.Arith32

/-- **The startup's count of paired Tensor Memory operations.** -/
def RefT (d : D) (t : Nat) : Prop :=
  match d.site with
  | .sh _ => t = 0
  | .elect _ | .init _ | .fence | .alloc => t = 0 ∧ scmpi .ne .b d.x2 0 = false
  | .allocSt | .ld | .trap | .relinq => t = 1 ∧ scmpi .ne .b d.x2 0 = false
  | .bar | .enter _ => t = if scmpi .ne .b d.x2 0 then 0 else 2

variable {L : Launch} {g : Nat}

/-- The first state has made no operation. -/
theorem refT_init : RefT (code L g).init 0 := rfl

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

@[expose] public section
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
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

/-- The count of a class after event `e`. -/
abbrev up (p : Event → Bool) (n : Nat) (e : Event) : Nat := n + if p e then 1 else 0

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The warp word is `0` only in warp 0. -/
theorem warpW_ne (hp : Pre P L m) :
    scmpi .ne .b (warpW L g) 0 = decide (warpOf L g ≠ 0) := by
  have := warpOf_lt (g := g) hp
  exact scmpi_ne_b_W (by omega) (by decide) (by decide)

/-- **The first state has the reference invariant** (no event before it). -/
theorem ref_init : Ref (code L g).init 0 0 ∧ RefW L g (code L g).init 0 := by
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
