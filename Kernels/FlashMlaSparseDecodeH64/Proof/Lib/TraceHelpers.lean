-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Data.Events
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.RoundsPos
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Result.Run
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Idle
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.IdxStore
public import Lemmas.Kit.CountAt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.DqValue
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.WfStep
public import Lemmas.Quiet.StoreDrainAppend
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code5
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code7

public section
-- Merged from AccessRef.lean
/-! # The two kinds of access reference

A reference to an access of the trace: a thread's own access, or the part of an asynchronous
operation (`AsyncCopy.Ref`). Named once here for the statements above the roles. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- An access of a thread, or a part of an asynchronous operation of one. -/
abbrev AccessRef : Type := PTX.AsyncCopy.Ref

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from BlocksOf.lean
/-! # The block count of a CTA is the reference's

The code's 32-bit block count of a CTA (`blocksOf`, `roundsOf` of the two length words) is the
reference's `Result.blocks` of the CTA's row (`rowOf`): the row's two lengths are inside the padded
range (`len_words`), where the bitvector arithmetic is the data's (`rounds_val`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0}

/-- **The block count of CTA `c` is `Result.blocks` of its row.** -/
theorem blocksOf_eq (hp : Pre P L m) (c : Nat) :
    blocksOf P L c = Result.blocks P (rowOf L c) := by
  obtain ⟨hwa, hwb, hr, -, -⟩ := len_words hp c
  rw [blocksOf, hwa, hwb]
  exact rounds_val hr

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from IdleEvent.lean
/-! # The idle code's events are unguarded event instructions

A role that hands a lane back to warpgroup 1 stops at an event of the idle code
(`IdleSite`); `idle_event` gives the site obligation there. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow

/-- **An event of the idle code** is an unguarded event instruction. -/
theorem idle_event (s : IdleSite) : ∃ ins, kernel.code[s.pc]? = some ins ∧
    ins.op.isLocal = false ∧ ∀ F, Code.GuardTrue F ins.guard := by
  cases s
  · exact ⟨_, Flow.code_2596, rfl, fun _ => trivial⟩
  · exact ⟨_, Flow.code_2601, rfl, fun _ => trivial⟩
  · exact ⟨_, Flow.code_2604, rfl, fun _ => trivial⟩
  · exact ⟨_, Flow.code_3611, rfl, fun _ => trivial⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from IdxEvent.lean
/-! # The index lane's stores by their count

The `m`-th store (counting from 0) of an index lane before its event `ia` is an event of the
lane before `ia`, a write at a pc of the index code, with `m` stores before it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Kit

variable {X : Execution}

/-- **The `m`-th store before an event.** -/
theorem idxWr_event_before {gl ia m : Nat} (h : m < ((X.tr gl).take ia).countP idxWr) :
    ∃ kw pcw aw bsw, kw < ia ∧ X.get (gl, kw) = some ⟨pcw, .wr aw bsw⟩ ∧
      (2332 ≤ pcw ∧ pcw ≤ 2586) ∧ ((X.tr gl).take kw).countP idxWr = m := by
  obtain ⟨kw, ev, hev, hev', hcnt⟩ := exists_countP_eq idxWr ((X.tr gl).take ia) m h
  have hlt : kw < ia := by
    rcases Nat.lt_or_ge kw ia with hk | hk
    · exact hk
    · simp [Nat.not_lt.mpr hk] at hev
  have hx : (X.tr gl)[kw]? = some ev := by
    simpa [List.getElem?_take, hlt] using hev
  obtain ⟨pcw, kd⟩ := ev
  obtain ⟨aw, bsw, rfl⟩ : ∃ aw bsw, kd = .wr aw bsw := by
    cases kd <;> first | (simp [idxWr] at hev'; done) | exact ⟨_, _, rfl⟩
  refine ⟨kw, pcw, aw, bsw, hlt, hx, by simpa [idxWr] using hev', ?_⟩
  rw [List.take_take, Nat.min_eq_left hlt.le] at hcnt
  exact hcnt

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from LastAt.lean
/-! # A thread's last events at a pc, one event on

`lastAt_succ_eq`, `lastAt_succ_ne`: appending event `f` to the prefix adds it to the last events at
its own pc and leaves the others'. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {X : Execution} {g i p : Nat} {f : Event}

private theorem filter_succ (hg : (X.tr g)[i]? = some f) :
    ((X.tr g).take (i + 1)).filter (fun e => decide (e.pc = p)) =
      ((X.tr g).take i).filter (fun e => decide (e.pc = p)) ++
        (if f.pc = p then [f] else []) := by
  rw [List.take_add_one, hg, List.filter_append]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

/-- **An event at `p` joins the last events at `p`.** -/
theorem lastAt_succ_eq (hg : (X.tr g)[i]? = some f) (h : f.pc = p) (n : Nat) :
    lastAt X g (i + 1) p (n + 1) = lastAt X g i p n ++ [f] := by
  unfold lastAt lastN
  rw [filter_succ hg]
  simp only [h, ↓reduceIte, List.length_append, List.length_singleton]
  rw [List.drop_append_of_le_length (by omega)]
  congr 2
  omega

/-- **An event at another pc leaves the last events at `p`.** -/
theorem lastAt_succ_ne (hg : (X.tr g)[i]? = some f) (h : f.pc ≠ p) (n : Nat) :
    lastAt X g (i + 1) p n = lastAt X g i p n := by
  unfold lastAt
  rw [filter_succ hg]
  simp [h]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from WfAppend.lean
/-! # The assumptions' constraints survive a collective's events on several lanes

The library's warp-collective step appends one event to every lane of a warp (`appendLanes`) and
asks the constraints of the result for events that read no memory, an exit included. Every lane of
a maximal execution has drained its selected stores (`Prog.drained`), so an appended exit is
harmless (`wf_appendLanes`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Appending events that read no memory to several lanes keeps the constraints** when every
lane has drained its selected stores. -/
theorem wf_appendLanes (hX : Consistent L kernel Assumptions.all mem0 X)
    (hd : ∀ g, TensorStore.Drained drainSel X g) (ds : List Nat) (ev : Nat → Event)
    (hev : ∀ x, (ev x).kind.readsMem = false) :
    ∀ a ∈ Assumptions.all, a.wf L mem0 (X.appendLanes ds ev) := by
  intro a ha
  have hold := hX.asm a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hold
    | exact hold.appendLanes fun g _ _ => hd g
    | exact Assumption.commitPerformedAt_extend (fun _ _ => rfl) hold hX.tcCommit
        le_appendLanes (Execution.notifiedInOrder_of_eq (sel := fun _ => true) rfl)
    | (intro f pc' acc bs he hs
       rcases appendLanes_get_cases he with ⟨-, he'⟩ | ⟨-, -, hq⟩
       · exact hold f pc' acc bs he' hs
       · exfalso
         have := hev f.1
         rw [← hq] at this
         simp [Kind.readsMem] at this)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
