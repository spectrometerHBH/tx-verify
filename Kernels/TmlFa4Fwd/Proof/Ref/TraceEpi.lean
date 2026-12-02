-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.Trace
public import Kernels.TmlFa4Fwd.Proof.Ref.TraceScanEpi
public import Kernels.TmlFa4Fwd.Proof.Lib.Geom
import Kernels.TmlFa4Fwd.Proof.Ref.TraceStart
import Kernels.TmlFa4Fwd.Proof.Ref.EpilogueV5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard2
import Kernels.TmlFa4Fwd.Proof.Cert.Shard3
import Lemmas.V5.SiteStep.Sync
import Lemmas.V5.Core.Tmpl
import Lemmas.V5.Domain.Ops
import Lemmas.Hw.Async.BulkCommitted
import Lemmas.Hw.Tensor.TensorSwizzle
import Tactics.KernelRfl

public section

/-! # The output warp's trace facts (`Ref/TraceEpi.lean`)

Warp 13 (`Epilogue.code`, one tile per CTA): its `Thread.RoleRows` (`rows`), its
`Iface.EpiFacts` (`epiFacts`), and its `Iface.EpiValues` fields (`map`, and, given the shuffle
schedule of `Ref/TraceScanEpi.lean`, `store_spec`, `boxes`, `boxes_all`). The scan's own facts
(`keepsAtR`, `shflOperand`, `pollRow`, the role ledger) are in `Ref/TraceScanEpi.lean`.

* `pos`: the position of a site in the writeback; `pos_step` the position along a step and what
  the event does there; `led` the **ledger** (successful ready polls and free arrivals by position,
  the bulk-group state of the tensor stores, a read wait before each free arrival, the
  `setmaxnreg` first) and `ledS` the **store ledger** (`nTS` stores, each fired at its site);
  `ledger` and `pollAt` restate them for `Ref/Time` and `Ref/Next`.
* `store_at`, `store_read`, `store_spec_at`: a tensor store of stage `st`, subbox `b` uses the O
  map, reads the subbox's 16 KiB staging slot, and is `Epilogue.writebackStoreSpec` of the chosen
  request; `write_tile` reads the CTA's tile off the scan's reference values. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceEpi
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Thread PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Site Scan)
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32 PTX.V5.Core

noncomputable section

/-- The position of an epilogue site in the writeback: `0` before the stage-0 ready poll
succeeds, then the stage-0 stores, commit, the stage-1 ready poll, stores, commit, the two drains
and free arrivals, and `10` for the second pass. -/
@[expose] def pos : Site → Nat
  | .store 0 _ => 1
  | .commit 0 => 2
  | .ready 1 => 3
  | .store 1 _ => 4
  | .commit 1 => 5
  | .drain 0 => 6
  | .free 0 => 7
  | .drain 1 => 8
  | .free 1 => 9
  | .word k | .down k | .up k _ | .total k => if k.late then 10 else 0
  | .vote l | .pre l | .tiles l | .exit l => if l then 10 else 0
  | _ => 0

theorem pos_scanExit (p : Params) (late : Bool) (d : Epilogue.D) (gx cur : BitVec 64) :
    pos (Epilogue.scanExit p late d gx cur).site = if late then 10 else 0 := by
  unfold Epilogue.scanExit; split <;> simp [pos]

theorem pos_loopHead (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : Epilogue.D)
    (grp acc : BitVec 64) :
    pos (Epilogue.loopHead p L g late d grp acc).site = if late then 10 else 0 := by
  unfold Epilogue.loopHead
  split
  · exact pos_scanExit ..
  · split <;> cases late <;> simp [pos, Epilogue.loopOf, Epilogue.Scan.late]

theorem pos_afterTotal (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : Epilogue.D)
    (x : BitVec 64) :
    pos (Epilogue.afterTotal p L g k d x).site = if k.late then 10 else 0 := by
  unfold Epilogue.afterTotal
  cases k <;> simp only <;> split <;> first | exact pos_scanExit .. | exact pos_loopHead ..

/-- Whether an event is a tensor store. -/
@[expose] def isTS (e : Event) : Bool := match e.kind with | .tensorStore .. => true | _ => false

/-- An event that is neither a successful poll nor an arrival on any object. -/
@[expose] def Quiet (e : Event) : Prop := (∀ m, okPoll m e = false) ∧ ∀ m, arrivesOn m e = false

theorem quiet_of {e : Event} (hw : ∀ l q ok acq sc, e.kind ≠ .wait l q ok acq sc)
    (ha : ∀ l tx c rel sc, e.kind ≠ .arrive l tx c rel sc) : Quiet e :=
  ⟨fun _ => okPoll_notWait hw, fun _ => arrivesOn_notArrive ha⟩

theorem quiet_kind {e : Event} {K : Kind} (hk : e.kind = K)
    (hw : ∀ l q ok acq sc, K ≠ .wait l q ok acq sc)
    (ha : ∀ l tx c rel sc, K ≠ .arrive l tx c rel sc) : Quiet e :=
  quiet_of (fun l q ok acq sc h => hw l q ok acq sc (hk ▸ h))
    (fun l tx c rel sc h => ha l tx c rel sc (hk ▸ h))

macro "qk" h:term : tactic =>
  `(tactic| (refine quiet_kind $h ?_ ?_ <;> intros <;> intro hh <;> cases hh))

variable {p : Params} {L : Launch} {g : Nat}

/-- **The position along a step** with what the event does there. -/
theorem pos_step {d d' : Epilogue.D} {e : Event} (hev : Epilogue.Ev p L g d e)
    (hn : Epilogue.succ p L g d e = some (some d')) :
    (pos d'.site = pos d.site ∧ Quiet e ∧ (pos d.site = 1 ∨ pos d.site = 4 ∨ isTS e = false)) ∨
    (∃ st : Fin 2, d.site = .ready st ∧ pos d.site = 3 * st.val ∧
      pos d'.site = 3 * st.val + 1 ∧
      e.kind = .wait (Epilogue.readyLoc L g st) 0 true true .cta) ∨
    ((pos d.site = 1 ∨ pos d.site = 4) ∧ pos d'.site = pos d.site + 1 ∧ Quiet e) ∨
    ((pos d.site = 2 ∨ pos d.site = 5) ∧ pos d'.site = pos d.site + 1 ∧
      e.kind = .bulkCommit) ∨
    (∃ st : Fin 2, d.site = .drain st ∧ pos d.site = 6 + 2 * st.val ∧
      pos d'.site = pos d.site + 1 ∧ e.kind = .bulkWait .read (if st = 0 then 1 else 0)) ∨
    (∃ st : Fin 2, d.site = .free st ∧ pos d.site = 7 + 2 * st.val ∧
      pos d'.site = pos d.site + 1 ∧
      e.kind = .arrive (Epilogue.freeLoc L g st) 0 1 true .cta) := by
  have hS : ∀ k : Scan, pos (.word k) = pos (.down k) ∧ pos (.down k) = pos (.up k 0) ∧
      (∀ j, pos (.up k j) = pos (.total k)) := by
    intro k; cases k <;> simp [pos, Epilogue.Scan.late]
  cases hs : d.site with
  | start =>
    simp only [Epilogue.Ev, hs] at hev
    obtain ⟨inc, n, inst, hk⟩ := hev
    simp only [Epilogue.succ, hs] at hn
    refine .inl ⟨?_, by qk hk, .inr (.inr (by simp [isTS, hk]))⟩
    split at hn <;> cases hn <;> simp [pos, Epilogue.Scan.late]
  | word k =>
    simp only [Epilogue.Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩
    · simp only [Epilogue.succ, hs, hk] at hn
      refine .inl ⟨?_, by qk hk, .inr (.inr (by simp [isTS, hk]))⟩
      split at hn
      · simp only [Epilogue.word32] at hn; split at hn <;> cases hn; exact (hS k).1.symm
      · cases hn
    · simp [Epilogue.succ, hs, hk] at hn
  | down k =>
    simp only [Epilogue.Ev, hs] at hev
    obtain ⟨r, ok, hk⟩ := hev
    simp only [Epilogue.succ, hs, hk, Epilogue.word32] at hn
    refine .inl ⟨?_, by qk hk, .inr (.inr (by simp [isTS, hk]))⟩
    split at hn <;> cases hn; exact (hS k).2.1.symm
  | up k j =>
    simp only [Epilogue.Ev, hs] at hev
    obtain ⟨r, ok, hk⟩ := hev
    simp only [Epilogue.succ, hs, hk, Epilogue.word32] at hn
    refine .inl ⟨?_, by qk hk, .inr (.inr (by simp [isTS, hk]))⟩
    split at hn
    · cases hn
      fin_cases j <;> simp [(hS k).2.2]
    · cases hn
  | total k =>
    simp only [Epilogue.Ev, hs] at hev
    obtain ⟨r, ok, hk⟩ := hev
    simp only [Epilogue.succ, hs, hk, Epilogue.word32] at hn
    refine .inl ⟨?_, by qk hk, .inr (.inr (by simp [isTS, hk]))⟩
    split at hn
    · cases hn; rw [pos_afterTotal]; cases k <;> simp [pos, Epilogue.Scan.late]
    · cases hn
  | vote l =>
    simp only [Epilogue.Ev, hs] at hev
    obtain ⟨b, hk⟩ := hev
    simp only [Epilogue.succ, hs, hk] at hn
    refine .inl ⟨?_, by qk hk, .inr (.inr (by simp [isTS, hk]))⟩
    split at hn <;> cases hn <;> simp [pos]
  | pre l =>
    simp only [Epilogue.Ev, hs] at hev
    obtain ⟨r, ok, hk⟩ := hev
    simp only [Epilogue.succ, hs, hk, Epilogue.word32] at hn
    refine .inl ⟨?_, by qk hk, .inr (.inr (by simp [isTS, hk]))⟩
    split at hn
    · cases hn; cases l <;> simp [pos]
    · cases hn
  | tiles l =>
    simp only [Epilogue.Ev, hs] at hev
    obtain ⟨r, ok, hk⟩ := hev
    simp only [Epilogue.succ, hs, hk] at hn
    refine .inl ⟨?_, by qk hk, .inr (.inr (by simp [isTS, hk]))⟩
    split at hn
    · cases l
      · simp only [Bool.false_eq_true, ↓reduceIte, Epilogue.afterTiles] at hn
        split at hn
        · split at hn
          · simp only [Option.map_some, Option.some.injEq] at hn
            subst hn; split <;> simp [pos]
          · cases hn
        · cases hn
      · simp only [↓reduceIte, Option.some.injEq] at hn; subst hn; simp [pos]
    · cases hn
  | q0 | q1 =>
    simp only [Epilogue.Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩
    · simp only [Epilogue.succ, hs, hk] at hn
      refine .inl ⟨?_, by qk hk, .inr (.inr (by simp [isTS, hk]))⟩
      split at hn
      · simp only [Epilogue.word32] at hn; split at hn <;> cases hn; simp [pos]
      · cases hn
    · simp [Epilogue.succ, hs, hk] at hn
  | ready st =>
    simp only [Epilogue.Ev, hs] at hev
    obtain ⟨ok, hk⟩ := hev
    simp only [Epilogue.succ, hs, hk] at hn
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
      subst hn
      refine .inl ⟨by rw [hs],
        ⟨fun m => ?_, fun m => arrivesOn_notArrive (by intros; rw [hk]; simp)⟩,
        .inr (.inr (by simp [isTS, hk]))⟩
      rw [okPoll_wait (show e = ⟨e.pc, _⟩ from by rw [← hk])]; rfl
    · simp only [↓reduceIte, Option.some.injEq] at hn
      subst hn
      refine .inr (.inl ⟨st, rfl, ?_, ?_, hk⟩) <;> fin_cases st <;> rfl
  | store st b =>
    simp only [Epilogue.Ev, hs, Epilogue.isStore] at hev
    simp only [Epilogue.succ, hs, Option.some.injEq] at hn
    subst hn
    have hq : Quiet e := quiet_of (fun l q ok acq sc h => by rw [h] at hev; cases hev)
      (fun l tx c rel sc h => by rw [h] at hev; cases hev)
    fin_cases st <;> fin_cases b
    all_goals first
      | exact .inl ⟨rfl, hq, by simp [pos]⟩
      | exact .inr (.inr (.inl ⟨by simp [pos], rfl, hq⟩))
  | commit st =>
    simp only [Epilogue.Ev, hs] at hev
    fin_cases st <;> simp [Epilogue.succ, hs] at hn <;> subst hn <;>
      exact .inr (.inr (.inr (.inl ⟨by simp [pos], rfl, hev⟩)))
  | drain st =>
    simp only [Epilogue.Ev, hs] at hev
    simp only [Epilogue.succ, hs, Option.some.injEq] at hn
    subst hn
    refine .inr (.inr (.inr (.inr (.inl ⟨st, rfl, ?_, ?_, hev⟩)))) <;> fin_cases st <;> rfl
  | free st =>
    simp only [Epilogue.Ev, hs] at hev
    refine .inr (.inr (.inr (.inr (.inr ⟨st, rfl, ?_, ?_, hev⟩))))
    · fin_cases st <;> rfl
    · fin_cases st
      · simp [Epilogue.succ, hs] at hn; subst hn; rfl
      · simp only [Epilogue.succ, hs] at hn
        split at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;> rfl
  | exit l => simp [Epilogue.succ, hs] at hn

theorem ne_start_scanExit (p : Params) (late : Bool) (d : Epilogue.D) (gx cur : BitVec 64) :
    (Epilogue.scanExit p late d gx cur).site ≠ .start := by
  unfold Epilogue.scanExit; split <;> simp

theorem ne_start_loopHead (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : Epilogue.D)
    (grp acc : BitVec 64) : (Epilogue.loopHead p L g late d grp acc).site ≠ .start := by
  unfold Epilogue.loopHead
  split
  · exact ne_start_scanExit _ _ _ _ _
  · split <;> simp

theorem ne_start_afterTotal (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : Epilogue.D)
    (x : BitVec 64) : (Epilogue.afterTotal p L g k d x).site ≠ .start := by
  unfold Epilogue.afterTotal
  cases k <;> simp only <;> split <;>
    first | exact ne_start_scanExit _ _ _ _ _ | exact ne_start_loopHead _ _ _ _ _ _ _

/-- The epilogue machine never returns to its first site. -/
theorem succ_ne_start {p : Params} {L : Launch} {g : Nat} {d d' : Epilogue.D} {e : Event}
    (hn : Epilogue.succ p L g d e = some (some d')) : d'.site ≠ .start := by
  intro h0
  cases hs : d.site <;> simp only [Epilogue.succ, hs] at hn <;>
    (repeat' split at hn) <;>
    (try simp only [Epilogue.word32, Option.some.injEq] at hn) <;>
    (repeat' split at hn) <;>
    (try simp only [Option.some.injEq] at hn) <;>
    (try subst hn) <;> (try simp at h0) <;> (try cases hn) <;>
    first
      | exact ne_start_afterTotal _ _ _ _ _ _ h0
      | (rw [hs] at h0; cases h0)
      | (rename_i h; simp at h; done)
      | (rename_i b; fin_cases b <;> simp [Epilogue.storeNext] at h0)
      | (simp only [Epilogue.afterTiles] at hn; split at hn
         · split at hn
           · simp only [Option.map_some, Option.some.injEq] at hn; subst hn
             split at h0 <;> simp at h0
           · cases hn
         · cases hn)

/-- The tensor stores before a site: subbox `b` of stage `st` is store `4 st + b`. -/
@[expose] def nTS : Site → Nat
  | .store st b => 4 * st.val + b.val
  | s => if pos s = 0 then 0 else if pos s ≤ 3 then 4 else 8

theorem pos_store {s : Site} (h : pos s = 1 ∨ pos s = 4) : ∃ st b, s = .store st b := by
  cases s with
  | store st b => exact ⟨st, b, rfl⟩
  | ready st | commit st | drain st | free st => fin_cases st <;> simp [pos] at h
  | word k | down k | total k | up k _ => cases k <;> simp [pos, Epilogue.Scan.late] at h
  | vote l | pre l | tiles l | exit l => cases l <;> simp [pos] at h
  | _ => simp [pos] at h

theorem nTS_of {s : Site} (h : ∀ st b, s ≠ .store st b) :
    nTS s = if pos s = 0 then 0 else if pos s ≤ 3 then 4 else 8 := by
  cases s <;> first | rfl | exact absurd rfl (h _ _)

/-- **The store count along a step.** -/
theorem nTS_step {d d' : Epilogue.D} {e : Event} (hev : Epilogue.Ev p L g d e)
    (hub : ∀ f, e.kind ≠ .ub f) (hn : Epilogue.succ p L g d e = some (some d')) :
    nTS d'.site = nTS d.site + if isTS e then 1 else 0 := by
  by_cases hst : ∃ st b, d.site = .store st b
  · obtain ⟨st, b, hs⟩ := hst
    simp only [Epilogue.Ev, hs, Epilogue.isStore] at hev
    simp only [Epilogue.succ, hs, Option.some.injEq] at hn
    subst hn
    have hts : isTS e = true := by
      revert hev hub; unfold isTS; split <;> simp_all
    rw [hts, hs]
    fin_cases st <;> fin_cases b <;> rfl
  · have hns : ∀ st b, d.site ≠ .store st b := fun st b h => hst ⟨st, b, h⟩
    have hns' : ∀ {s : Site}, pos s ≠ 1 → pos s ≠ 4 → ∀ st b, s ≠ .store st b := by
      intro s h1 h4 st b h; subst h; fin_cases st <;> simp [pos] at h1 h4
    have h14 : pos d.site ≠ 1 ∧ pos d.site ≠ 4 := by
      constructor <;> intro h
      · obtain ⟨st, b, h'⟩ := pos_store (s := d.site) (.inl h); exact hns _ _ h'
      · obtain ⟨st, b, h'⟩ := pos_store (s := d.site) (.inr h); exact hns _ _ h'
    rcases pos_step hev hn with ⟨hpos, -, hts⟩ | ⟨st, hs, h1, h2, hk⟩ |
      ⟨h1, -, -⟩ | ⟨h1, h2, hk⟩ | ⟨st, hs, h1, h2, hk⟩ | ⟨st, hs, h1, h2, hk⟩
    · have hts : isTS e = false := by
        rcases hts with h | h | h
        · exact absurd h h14.1
        · exact absurd h h14.2
        · exact h
      rw [nTS_of hns, nTS_of (hns' (hpos ▸ h14.1) (hpos ▸ h14.2)), hpos, hts]; rfl
    · simp only [Epilogue.succ, hs, hk, ↓reduceIte, Option.some.injEq] at hn
      subst hn
      rw [hs]; fin_cases st <;> simp [nTS, isTS, hk, pos]
    · omega
    · have hts : isTS e = false := by simp [isTS, hk]
      rw [nTS_of hns, nTS_of (hns' (by omega) (by omega)), h2, hts]
      rcases h1 with h1 | h1 <;> simp [h1]
    all_goals
      have hts : isTS e = false := by simp [isTS, hk]
      rw [nTS_of hns, nTS_of (hns' (by fin_cases st <;> simp_all) (by fin_cases st <;> simp_all)),
        h2, hts]
      fin_cases st <;> simp_all
/-! ## The ledger -/

private theorem Mb.off_inj {b b' : Mb} (h : b.off = b'.off) : b = b' := by
  cases b <;> cases b' <;> rename_i x y <;> simp only [Mb.off, Mb.qFull.injEq, Mb.qEmpty.injEq,
    Mb.kvFull.injEq, Mb.kvEmpty.injEq, Mb.sFull.injEq, Mb.pFull.injEq, Mb.p2Full.injEq,
    Mb.oFull.injEq, Mb.credit.injEq, Mb.ready.injEq, Mb.free.injEq, Mb.biasFull.injEq,
    Mb.biasEmpty.injEq, Mb.unused.injEq, reduceCtorEq] at h ⊢ <;>
    have := x.isLt <;> have := y.isLt <;> (try split_ifs at h) <;> omega

private theorem Mb.loc_inj {b b' : Mb} {c c' : Nat} (h : b.loc L c = b'.loc L c') :
    b = b' ∧ c = c' := by
  simp only [Mb.loc, Tm.bar, Loc.mk.injEq] at h
  exact ⟨Mb.off_inj (by omega), h.2.1⟩

/-- Successful ready polls by position. -/
@[expose] def pollF (s : Site) : Mb → Nat
  | .ready st => if 3 * st.val + 1 ≤ pos s then 1 else 0
  | _ => 0

/-- Free arrivals by position. -/
@[expose] def arrF (s : Site) : Mb → Nat
  | .free st => if 8 + 2 * st.val ≤ pos s then 1 else 0
  | _ => 0

/-- Every tensor store before `k` is committed before `k`. -/
@[expose] def Committed (X : Execution) (g k : Nat) : Prop :=
  ∀ i < k, ∀ e, At X g i e → isTS e = true → ∃ c, i < c ∧ c < k ∧ ∃ pc, At X g c ⟨pc, .bulkCommit⟩

/-- Every tensor store before `k` is committed and then waited for (`bulkWait .read 0`). -/
@[expose] def Waited (X : Execution) (g k : Nat) : Prop :=
  ∀ i < k, ∀ e, At X g i e → isTS e = true → ∃ c w, i < c ∧ c < w ∧ w < k ∧
    (∃ pc, At X g c ⟨pc, .bulkCommit⟩) ∧ ∃ pc, At X g w ⟨pc, .bulkWait .read 0⟩

/-- The bulk-group state by position. -/
@[expose] def SC (X : Execution) (g n k : Nat) : Prop :=
  if n = 0 then (pre X g k).countP isTS = 0
  else if n = 3 ∨ n = 6 ∨ n = 7 ∨ n = 8 then Committed X g k
  else if n = 9 ∨ n = 10 then Waited X g k else True

/-- No event of lane `g` before its event `k` is undefined behaviour. -/
@[expose] def NoUb (X : Execution) (g k : Nat) : Prop :=
  ∀ j < k, ∀ e, X.get (g, j) = some e → ∀ f, e.kind ≠ .ub f

/-- **The epilogue ledger** at state `d` before event `k`. -/
@[expose] def Led (p : Params) (L : Launch) (X : Execution) (g : Nat) (d : Epilogue.D)
    (k : Nat) : Prop :=
  (∀ b, polls L X g k b = pollF d.site b) ∧ (∀ b, arrs L X g k b = arrF d.site b) ∧
  SC X g (pos d.site) k ∧
  (7 ≤ pos d.site → ∃ j < k, ∃ pc r, At X g j ⟨pc, .bulkWait .read r⟩) ∧
  (d.site = .start → ∀ j < k, ¬ InRole p L X g j .epilogue)

variable {X : Execution}

theorem polls_succ {k : Nat} {e : Event} (he : X.get (g, k) = some e) (b : Mb) :
    polls L X g (k + 1) b = polls L X g k b + if okPoll (b.loc L (cta L g)) e then 1 else 0 := by
  unfold polls pre; rw [take_succ he, okPolls_snoc]

theorem arrs_succ {k : Nat} {e : Event} (he : X.get (g, k) = some e) (b : Mb) :
    arrs L X g (k + 1) b = arrs L X g k b + if arrivesOn (b.loc L (cta L g)) e then 1 else 0 := by
  unfold arrs pre; rw [take_succ he, arrivals_snoc]

theorem countTS_succ {k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    (pre X g (k + 1)).countP isTS = (pre X g k).countP isTS + if isTS e then 1 else 0 := by
  unfold pre; exact countP_succ he isTS

theorem committed_succ {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hts : isTS e = false)
    (h : Committed X g k) : Committed X g (k + 1) := by
  intro i hi f hf hfs
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · obtain ⟨c, h1, h2, h3⟩ := h i hi f hf hfs; exact ⟨c, h1, by omega, h3⟩
  · rw [hf] at he; cases he; rw [hts] at hfs; cases hfs

theorem waited_succ {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hts : isTS e = false)
    (h : Waited X g k) : Waited X g (k + 1) := by
  intro i hi f hf hfs
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · obtain ⟨c, w, h1, h2, h3, h4⟩ := h i hi f hf hfs; exact ⟨c, w, h1, h2, by omega, h4⟩
  · rw [hf] at he; cases he; rw [hts] at hfs; cases hfs

theorem committed_commit {k pc : Nat} (he : X.get (g, k) = some ⟨pc, .bulkCommit⟩) :
    Committed X g (k + 1) := by
  intro i hi f hf hfs
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · exact ⟨k, hi, by omega, pc, he⟩
  · rw [hf] at he; cases he; simp [isTS] at hfs

theorem waited_wait {k pc : Nat} (he : X.get (g, k) = some ⟨pc, .bulkWait .read 0⟩)
    (h : Committed X g k) : Waited X g (k + 1) := by
  intro i hi f hf hfs
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · obtain ⟨c, h1, h2, h3⟩ := h i hi f hf hfs; exact ⟨c, k, h1, h2, by omega, h3, pc, he⟩
  · rw [hf] at he; cases he; simp [isTS] at hfs


theorem ready_loc_iff {st : Fin 2} {b : Mb} :
    Epilogue.readyLoc L g st = b.loc L (cta L g) ↔ b = .ready st := by
  constructor
  · intro h; exact ((Mb.loc_inj (L := L) h.symm).1).trans rfl
  · rintro rfl; rfl

theorem free_loc_iff {st : Fin 2} {b : Mb} :
    Epilogue.freeLoc L g st = b.loc L (cta L g) ↔ b = .free st := by
  constructor
  · intro h; exact ((Mb.loc_inj (L := L) h.symm).1).trans rfl
  · rintro rfl; rfl

theorem pollF_eq {s s' : Site} (h : pos s' = pos s) (b : Mb) : pollF s' b = pollF s b := by
  cases b <;> simp [pollF, h]

theorem arrF_eq {s s' : Site} (h : pos s' = pos s) (b : Mb) : arrF s' b = arrF s b := by
  cases b <;> simp [arrF, h]

/-- Positions where the bulk state is unconstrained. -/
theorem sc_free {n : Nat} (h : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5) (k : Nat) : SC X g n k := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [SC]

/-- The bulk state survives an event that is not a tensor store. -/
theorem sc_succ {n k : Nat} {e : Event} (he : X.get (g, k) = some e) (hts : isTS e = false)
    (h : SC X g n k) : SC X g n (k + 1) := by
  unfold SC at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · rw [countTS_succ he, h, hts]; rfl
  · exact committed_succ he hts h
  · exact waited_succ he hts h

/-- **The kinds of the epilogue's events**, with their sites. -/
@[expose] def EpiKind (L : Launch) (g : Nat) (d : Epilogue.D) (K : Kind) : Prop :=
  (d.site = .start ∧ ∃ inc n i, K = .setMaxReg inc n i) ∨
  (∃ a bs, K = .rd a bs) ∨ (∃ md a b c r o, K = .shfl md a b c r o) ∨
  (∃ msk pr b, K = .vote msk pr b) ∨
  (∃ st ok, d.site = .ready st ∧ K = .wait (Epilogue.readyLoc L g st) 0 ok true .cta) ∨
  (∃ st b a sp, d.site = .store st b ∧ K = .tensorStore a sp) ∨ (∃ f, K = .ub f) ∨
  (∃ st, d.site = .commit st ∧ K = .bulkCommit) ∨
  (∃ st, d.site = .drain st ∧ K = .bulkWait .read (if st = 0 then 1 else 0)) ∨
  (∃ st, d.site = .free st ∧ K = .arrive (Epilogue.freeLoc L g st) 0 1 true .cta) ∨
  (∃ l, d.site = .exit l ∧ K = .exit)

theorem epiKind {d : Epilogue.D} {e : Event} (hev : Epilogue.Ev p L g d e) :
    EpiKind L g d e.kind := by
  unfold EpiKind
  cases hs : d.site <;> simp only [Epilogue.Ev, Epilogue.isStore, hs] at hev
  · obtain ⟨inc, n, i, h⟩ := hev; exact .inl ⟨rfl, inc, n, i, h⟩
  · rcases hev with ⟨bs, h⟩ | ⟨f, h⟩
    · exact .inr (.inl ⟨_, _, h⟩)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨f, h⟩))))))
  all_goals first
    | (obtain ⟨r, ok, h⟩ := hev; exact .inr (.inr (.inl ⟨_, _, _, _, _, _, h⟩)))
    | (obtain ⟨b, h⟩ := hev; exact .inr (.inr (.inr (.inl ⟨_, _, _, h⟩))))
    | (rcases hev with ⟨bs, h⟩ | ⟨f, h⟩
       · exact .inr (.inl ⟨_, _, h⟩)
       · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨f, h⟩)))))))
    | (obtain ⟨ok, h⟩ := hev; exact .inr (.inr (.inr (.inr (.inl ⟨_, ok, rfl, h⟩)))))
    | (exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, hev⟩))))))))
    | (exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, hev⟩)))))))))
    | (exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl, hev⟩))))))))))
    | (exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨_, rfl, hev⟩)))))))))))
    | (revert hev; generalize e.kind = K; intro hev; cases K <;> simp at hev
       · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl⟩)))))
       · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))

section Lift

variable {m : Mem0} (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
include hp hX

/-- An event at an epilogue state has the epilogue's event shape. -/
theorem ev {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    {d : Epilogue.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩))) :
    Epilogue.Ev p L g d e := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
  exact Epilogue.shape hp hat hc hf

/-- The epilogue's `setmaxnreg` releases registers down to 80. -/
theorem start_reg {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    {d : Epilogue.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)))
    (hs : d.site = .start) : ∃ i, e.kind = .setMaxReg false 80 i := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := fires hp hX he hub hσ
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc _ e o at hf
  rw [hs] at hc hf
  obtain ⟨inst, h, -⟩ := V5.site_set_max_reg hc Cert.Shard2.code_setMaxReg_2 (by decide) hf
  exact ⟨inst, by rw [h]⟩

omit hp hX in
private theorem start_quiet {j : Nat} {e : Event} (h : TraceStart.StartKind L X g j e) :
    Quiet e ∧ isTS e = false := by
  rcases h with ⟨md, a, b, c, r, o, hk⟩ | ⟨inst, ld, hk⟩ | ⟨n, hk, -⟩ | hk | hk <;>
    exact ⟨by qk hk, by simp [isTS, hk]⟩

omit hp in
/-- Events before a lane's event are not undefined behaviour. -/
theorem noUb_lt {k : Nat} (hk : k < (X.tr g).length) : NoUb X g k :=
  fun j hj e he => not_last hX he (by omega)

/-- **The epilogue ledger holds at every followed epilogue state.** -/
theorem led (hg : g < L.threads) {k : Nat} {d : Epilogue.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)))
    (hk : k ≤ (X.tr g).length) (hno : NoUb X g k) : Led p L X g d k := by
  refine lift (R := roleCtl p L) (i := .epilogue) (fun d k => NoUb X g k → Led p L X g d k)
    ?_ ?_ k d hk hσ hno
  · intro k s e hs he _ _
    have hz : ∀ f : Event → Bool, (∀ e, Quiet e ∧ isTS e = false → f e = false) →
        (∀ e x, e.kind = .ub x → f e = false) → ((X.tr g).take (k + 1)).countP f = 0 :=
      fun f hf hu => TraceStart.start_countP hp hX hg hs f
        (fun j e _ hk => hf e (start_quiet hk)) hu
    refine ⟨fun b => ?_, fun b => ?_, ?_, fun h => by simp [pos] at h, fun _ j hj hr => ?_⟩
    · cases b <;> (simp only [pollF]; try simp [pos]) <;>
        exact hz _ (fun e h => h.1.1 _) (fun e x h => okPoll_notWait (by intros; rw [h]; simp))
    · cases b <;> (simp only [arrF]; try simp [pos]) <;>
        exact hz _ (fun e h => h.1.2 _)
          (fun e x h => arrivesOn_notArrive (by intros; rw [h]; simp))
    · simp only [SC, pos, ↓reduceIte]
      exact hz _ (fun e h => h.2) (fun e x h => by simp [isTS, h])
    · obtain ⟨s', hs'⟩ := inl_le (R := roleCtl p L) hs (Nat.le_of_lt_succ hj)
      obtain ⟨-, d0, h0⟩ := hr
      rw [hs'] at h0; cases h0
  · intro k d e d' hσ ih he hn hno
    have hub : ∀ f, e.kind ≠ .ub f := hno k (by omega) e he
    have hev := ev hp hX he hub hσ
    obtain ⟨hP, hA, hS, hW, -⟩ := ih fun j hj => hno j (by omega)
    have hn' : Epilogue.succ p L g d e = some (some d') := hn
    have hR : d'.site = .start → ∀ j < k + 1, ¬ InRole p L X g j .epilogue :=
      fun h => absurd h (succ_ne_start hn')
    have hWk : ∀ (h7 : 7 ≤ pos d.site), ∃ j < k + 1, ∃ pc r, At X g j ⟨pc, .bulkWait .read r⟩ :=
      fun h7 => by obtain ⟨j, hj, h⟩ := hW h7; exact ⟨j, by omega, h⟩
    rcases pos_step hev hn' with ⟨hpos, ⟨hq1, hq2⟩, hts⟩ | ⟨st, hs, h1, h2, hk⟩ |
      ⟨h1, h2, ⟨hq1, hq2⟩⟩ | ⟨h1, h2, hk⟩ | ⟨st, hs, h1, h2, hk⟩ | ⟨st, hs, h1, h2, hk⟩
    · refine ⟨fun b => ?_, fun b => ?_, ?_, fun h7 => hWk (hpos ▸ h7), hR⟩
      · rw [polls_succ he, hP, hq1, pollF_eq hpos]; rfl
      · rw [arrs_succ he, hA, hq2, arrF_eq hpos]; rfl
      · rw [hpos]
        rcases hts with h | h | h
        · exact sc_free (by omega) _
        · exact sc_free (by omega) _
        · exact sc_succ he h hS
    · obtain ⟨pc, kd⟩ := e; simp only at hk; subst hk
      refine ⟨fun b => ?_, fun b => ?_, sc_free (by fin_cases st <;> simp_all) _,
        fun h7 => by fin_cases st <;> simp_all, hR⟩
      · rw [polls_succ he, hP]
        have hok : okPoll (b.loc L (cta L g))
            ⟨pc, .wait (Epilogue.readyLoc L g st) 0 true true .cta⟩
            = decide (b = .ready st) := by
          rw [okPoll_wait rfl]; simp [ready_loc_iff]
        rw [hok]
        cases b <;> simp only [pollF, h1, h2, reduceCtorEq, decide_false] <;> try rfl
        rename_i st'
        fin_cases st <;> fin_cases st' <;> simp
      · rw [arrs_succ he, hA, arrivesOn_notArrive (by intros; simp)]
        cases b <;> simp only [arrF, h1, h2] <;> try rfl
        rename_i st'
        fin_cases st <;> fin_cases st' <;> simp
    · refine ⟨fun b => ?_, fun b => ?_, sc_free (by omega) _, fun h7 => by omega, hR⟩
      · rw [polls_succ he, hP, hq1]
        cases b <;> simp only [pollF, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split_ifs <;> omega
      · rw [arrs_succ he, hA, hq2]
        cases b <;> simp only [arrF, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split_ifs <;> omega
    · obtain ⟨pc, kd⟩ := e; simp only at hk; subst hk
      refine ⟨fun b => ?_, fun b => ?_, ?_, fun h7 => by omega, hR⟩
      · rw [polls_succ he, hP, okPoll_notWait (by intros; simp)]
        cases b <;> simp only [pollF, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split_ifs <;> omega
      · rw [arrs_succ he, hA, arrivesOn_notArrive (by intros; simp)]
        cases b <;> simp only [arrF, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split_ifs <;> omega
      · have hc := committed_commit (g := g) he
        rcases h1 with h1 | h1 <;> simp [SC, h2, h1, hc]
    · obtain ⟨pc, kd⟩ := e; simp only at hk; subst hk
      refine ⟨fun b => ?_, fun b => ?_, ?_, fun _ => ⟨k, by omega, pc, _, he⟩, hR⟩
      · rw [polls_succ he, hP, okPoll_notWait (by intros; simp)]
        cases b <;> simp only [pollF, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split_ifs <;> omega
      · rw [arrs_succ he, hA, arrivesOn_notArrive (by intros; simp)]
        cases b <;> simp only [arrF, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split_ifs <;> omega
      · fin_cases st
        · simp only [SC, h2, h1] at hS ⊢
          simpa using committed_succ he (by simp [isTS]) hS
        · simp only [SC, h2, h1] at hS ⊢
          simpa using waited_wait he (by simpa using hS)
    · obtain ⟨pc, kd⟩ := e; simp only at hk; subst hk
      refine ⟨fun b => ?_, fun b => ?_, ?_, fun _ => hWk (by omega), hR⟩
      · rw [polls_succ he, hP, okPoll_notWait (by intros; simp)]
        cases b <;> simp only [pollF, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split_ifs <;> omega
      · rw [arrs_succ he, hA]
        have hok : arrivesOn (b.loc L (cta L g))
            ⟨pc, .arrive (Epilogue.freeLoc L g st) 0 1 true .cta⟩ = decide (b = .free st) := by
          rw [arrivesOn_arrive rfl]; simp [free_loc_iff]
        rw [hok]
        cases b <;> simp only [arrF, h1, h2, reduceCtorEq, decide_false] <;> try rfl
        rename_i st'
        fin_cases st <;> fin_cases st' <;> simp
      · rw [h2, h1]; rw [h1] at hS
        exact sc_succ he (by simp [isTS]) (by fin_cases st <;> simpa [SC] using hS)

/-- The stores of the lane before `k`: store `4 st + b` was fired at a state of site
`.store st b`. -/
@[expose] def Sto (p : Params) (L : Launch) (X : Execution) (g : Nat) (d : Epilogue.D)
    (k : Nat) : Prop :=
  ∀ st : Fin 2, ∀ b : Fin 4, 4 * st.val + b.val < nTS d.site → ∃ j < k, ∃ d0 : Epilogue.D,
    Frame.stateAt (ctl p L) X g j = some (some (.inr ⟨.epilogue, d0⟩)) ∧ d0.site = .store st b ∧
    ∃ pc a sp, At X g j ⟨pc, .tensorStore a sp⟩

/-- **The store ledger**: the tensor stores before a state, and where they were fired. -/
theorem ledS (hg : g < L.threads) {k : Nat} {d : Epilogue.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)))
    (hk : k ≤ (X.tr g).length) (hno : NoUb X g k) :
    (pre X g k).countP isTS = nTS d.site ∧ Sto p L X g d k := by
  refine lift (R := roleCtl p L) (i := .epilogue)
    (fun d k => NoUb X g k → (pre X g k).countP isTS = nTS d.site ∧ Sto p L X g d k)
    ?_ ?_ k d hk hσ hno
  · intro k s e hs he _ _
    refine ⟨?_, fun st b h => by simp [nTS, pos] at h⟩
    simp only [pre, nTS, pos, ↓reduceIte]
    exact TraceStart.start_countP hp hX hg hs _ (fun j e _ hk => (start_quiet hk).2)
      (fun e x h => by simp [isTS, h])
  · intro k d e d' hσ ih he hn hno
    have hub : ∀ f, e.kind ≠ .ub f := hno k (by omega) e he
    have hev := ev hp hX he hub hσ
    obtain ⟨hc, hS⟩ := ih fun j hj => hno j (by omega)
    have hn' : Epilogue.succ p L g d e = some (some d') := hn
    have hN := nTS_step hev hub hn'
    refine ⟨by rw [countTS_succ he, hc, hN], fun st b hlt => ?_⟩
    by_cases h0 : 4 * st.val + b.val < nTS d.site
    · obtain ⟨j, hj, h⟩ := hS st b h0; exact ⟨j, by omega, h⟩
    · cases hts : isTS e
      · rw [hN, hts] at hlt; simp at hlt; omega
      · rw [hN, hts] at hlt
        have hE := epiKind hev
        unfold EpiKind at hE
        rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
          ⟨_, _, _, h⟩ | ⟨st', b', a, sp, hs, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
          ⟨_, -, h⟩ <;> simp [isTS, h] at hts
        rw [hs] at h0 hlt
        simp only [nTS, ↓reduceIte] at h0 hlt
        have hst : st = st' := Fin.ext (by omega)
        have hb : b = b' := Fin.ext (by omega)
        subst hst hb
        obtain ⟨pc, kd⟩ := e
        simp only at h; subst h
        exact ⟨k, by omega, d, hσ, hs, pc, a, sp, he⟩

omit hp hX in
theorem warp_of {k : Nat} (hq : InRole p L X g k .epilogue) : Iface.warp L g = 13 := by
  have h := hq.1
  unfold Role.ofWarp at h
  change Role.ofWarp (Iface.warp L g) = _ at h
  unfold Role.ofWarp at h
  split_ifs at h with h1 h2 h3 h4
  omega

/-- What an epilogue event satisfies. -/
theorem at_epi {k : Nat} {e : Event} (hq : InRole p L X g k .epilogue) (he : At X g k e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d : Epilogue.D, Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)) ∧
      EpiKind L g d e.kind ∧ Led p L X g d k := by
  obtain ⟨-, d, hσ⟩ := hq
  have hk := (List.getElem?_eq_some_iff.mp he).1
  exact ⟨d, hσ, epiKind (ev hp hX he hub hσ),
    led hp hX (Frame.lt_of_get hX he) hσ hk.le (noUb_lt hX hk)⟩

/-- No epilogue event has kind `K` when `K` is none of the epilogue's kinds. -/
theorem not_kind {k : Nat} {e : Event} {K : Kind} (hq : InRole p L X g k .epilogue)
    (he : At X g k e) (hk : e.kind = K)
    (hK : ∀ d, EpiKind L g d K → (∃ f, K = .ub f)) (hub : ∀ f, K ≠ .ub f) : False := by
  obtain ⟨d, -, hE, -⟩ := at_epi hp hX hq he (hk ▸ hub)
  obtain ⟨f, hf⟩ := hK d (hk ▸ hE)
  exact hub f hf


/-- Excludes a kind that no epilogue event has. -/
macro "epik" : tactic => `(tactic| (
  intro d h; unfold EpiKind at h
  rcases h with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨_, _, -, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
    ⟨_, -, h⟩ <;> first | exact ⟨_, h⟩ | cases h))

/-- **The epilogue's rows.** -/
theorem rows (_ht : Frame.Tracked (ctl p L) X) :
    RoleRows L X (fun g k => InRole p L X g k .epilogue) where
  own := by
    intro g k e m hg hq he hm
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hm; cases hm
    obtain ⟨d, -, hE, -⟩ := at_epi hp hX hq he hub
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨st, _, -, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨st, -, h⟩ |
      ⟨_, -, h⟩ <;> rw [h] at hm <;> simp only [namedMbar, reduceCtorEq, Option.some.injEq] at hm
    · exact ⟨.ready st, hm.symm⟩
    · exact ⟨.free st, hm.symm⟩
  wait := by
    intro g k e b par ok acq sc hg hq he hk
    obtain ⟨d, -, hE, hL⟩ := at_epi hp hX hq he (by rw [hk]; intros; simp)
    rw [hk] at hE
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨st, ok', hs, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
      ⟨_, -, h⟩ <;> try cases h
    simp only [Kind.wait.injEq] at h
    obtain ⟨hl, rfl, -, rfl, -⟩ := h
    obtain rfl := ready_loc_iff.mp hl.symm
    refine ⟨warp_of hq, rfl, ?_⟩
    rw [hL.1, hs]
    fin_cases st <;> rfl
  arrive := by
    intro g k e b tx c rel sc hg hq he hk
    obtain ⟨d, -, hE, -⟩ := at_epi hp hX hq he (by rw [hk]; intros; simp)
    rw [hk] at hE
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨st, -, h⟩ |
      ⟨_, -, h⟩ <;> try cases h
    simp only [Kind.arrive.injEq] at h
    obtain ⟨hl, rfl, rfl, rfl, -⟩ := h
    obtain rfl := free_loc_iff.mp hl.symm
    exact ⟨warp_of hq, rfl, rfl, rfl⟩
  commit := by
    intro g k e sp hg hq he hk
    exact (not_kind hp hX hq he hk (by epik) (by intros; simp)).elim
  issue := by
    intro g k e a sp hg hq he hk
    exact (not_kind hp hX hq he hk (by epik) (by intros; simp)).elim
  arriveOn := by
    intro g k e m noinc hg hq he hk
    exact (not_kind hp hX hq he hk (by epik) (by intros; simp)).elim
  no_init := fun hg hq he hk => not_kind hp hX hq he hk (by epik) (by intros; simp)
  no_inval := fun hg hq he hk => not_kind hp hX hq he hk (by epik) (by intros; simp)
  elected := by
    intro g k e m b hg hq he hm hb hel hnw
    have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [h] at hm; cases hm
    obtain ⟨d, -, hE, -⟩ := at_epi hp hX hq he hub
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨st, ok, -, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨st, -, h⟩ |
      ⟨_, -, h⟩ <;> rw [h] at hm <;> simp only [namedMbar, reduceCtorEq, Option.some.injEq] at hm
    · subst hm; exact (hnw _ _ _ _ h).elim
    · subst hm
      obtain rfl := free_loc_iff.mp hb
      cases hel
  no_cp := fun c hg hq he hk => not_kind hp hX hq he hk (by epik) (by intros; simp)
  no_shift := fun s hg hq he hk => not_kind hp hX hq he hk (by epik) (by intros; simp)
  tmem_ops := fun hg hq he hk => (not_kind hp hX hq he hk (by epik) (by intros; simp)).elim
  bar_count := fun hg hq he hk => (not_kind hp hX hq he hk (by epik) (by intros; simp)).elim
  no_bar0 := fun hg hq he hk => not_kind hp hX hq he hk (by epik) (by intros; simp)
  no_clc := fun hg hq he hk => not_kind hp hX hq he hk (by epik) (by intros; simp)
  copy_group := fun hg hq he hk => (not_kind hp hX hq he hk (by epik) (by intros; simp)).elim
  reg := by
    intro g k e inc n t hg hq he hk
    obtain ⟨d, hσ, hE, hL⟩ := at_epi hp hX hq he (by rw [hk]; intros; simp)
    rw [hk] at hE
    unfold EpiKind at hE
    rcases hE with ⟨hs, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
      ⟨_, -, h⟩ <;> try cases h
    obtain ⟨i, hi⟩ := start_reg hp hX he (by rw [hk]; intros; simp) hσ hs
    rw [hk] at hi
    simp only [Kind.setMaxReg.injEq] at hi
    obtain ⟨rfl, rfl, -⟩ := hi
    have hw := warp_of hq
    refine ⟨hL.2.2.2.2 hs, ?_, ?_⟩ <;>
      simp [regInc, regN, show Thread.warp L g = 13 from hw]
  commit_self := fun hg hq he hk => (not_kind hp hX hq he hk (by epik) (by intros; simp)).elim
  bar_group := fun hg hq he => (not_kind hp hX hq he rfl (by epik) (by intros; simp)).elim
  arrive_ids := fun hg hq he => (not_kind hp hX hq he rfl (by epik) (by intros; simp)).elim
  bar2_last := fun hg hq he _ _ => (not_kind hp hX hq he rfl (by epik) (by intros; simp)).elim
  stat_mode := fun hg hq _ _ he => (not_kind hp hX hq he rfl (by epik) (by intros; simp)).elim
  bar_warp := fun hg hq he => (not_kind hp hX hq he rfl (by epik) (by intros; simp)).elim
  bar_sync := fun hg hq he _ => (not_kind hp hX hq he rfl (by epik) (by intros; simp)).elim
  bar_exit := fun hg hq hw _ => by
    have := warp_of hq; unfold Thread.warp at hw; unfold Iface.warp at this; omega
  ldst := by
    intro g k e hg hq he hl
    have : ∀ f, e.kind ≠ .ub f := fun f h => by simp [isLdSt, h] at hl
    obtain ⟨d, -, hE, -⟩ := at_epi hp hX hq he this
    unfold isLdSt at hl
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
      ⟨_, -, h⟩ <;> simp [h] at hl
  commit_rank := fun hg hq he hk _ =>
    (not_kind hp hX hq he hk (by epik) (by intros; simp)).elim
  elect_full := fun hg hq he => (not_kind hp hX hq he rfl (by epik) (by intros; simp)).elim
  no_mma := by
    intro g k e hg hq he hl
    have : ∀ f, e.kind ≠ .ub f := fun f h => by simp [isMmaEv, h] at hl
    obtain ⟨d, -, hE, -⟩ := at_epi hp hX hq he this
    unfold isMmaEv at hl
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
      ⟨_, -, h⟩ <;> simp [h] at hl
  ldst_shape := by
    intro g k pc a vals sh hg hq he
    rcases he with he | he <;>
      exact (not_kind hp hX hq he rfl (by epik) (by intros; simp)).elim


omit hp in
/-- An exit is a thread's last event. -/
theorem exit_last {j pc : Nat} (he : X.get (g, j) = some ⟨pc, .exit⟩) :
    j + 1 = (X.tr g).length := by
  obtain ⟨o, hr⟩ := hX.thr g (Frame.lt_of_get hX he)
  exact run_end_last hr he (.inr rfl)

/-- An event of an output lane that the startup never makes fires at an epilogue state. -/
private theorem epi_role (ht : Frame.Tracked (ctl p L) X) {k : Nat} {e : Event} (hw : IsEpi L g)
    (he : At X g k e) (hub : ∀ f, e.kind ≠ .ub f)
    (hns : ¬ TraceStart.StartKind L X g k e) : InRole p L X g k .epilogue := by
  have hg := Frame.lt_of_get hX he
  rcases start_or_role hp hX ht he hub with hs | hq
  · exact (hns (TraceStart.start_kind hp hX hg he hub hs)).elim
  · have h13 : Role.ofWarp (Thread.warp L g) = .epilogue := by
      have : Thread.warp L g = 13 := hw
      simp [Role.ofWarp, this]
    rw [h13] at hq; exact hq

omit hp hX in
private theorem nsk {k : Nat} {e : Event} {K : Kind} (hk : e.kind = K)
    (h1 : ∀ md a b c r o, K ≠ .shfl md a b c r o) (h2 : ∀ inst ld, K ≠ .elect 4294967295 inst ld)
    (h3 : ∀ ml c, K ≠ .mbInit ml c) (h4 : K ≠ .fenceMbarInit) (h5 : K ≠ .bar barStart none .sync) :
    ¬ TraceStart.StartKind L X g k e := by
  rintro (⟨md, a, b, c, r, o, h⟩ | ⟨inst, ld, h⟩ | ⟨n, h, -⟩ | h | h) <;> rw [hk] at h
  · exact h1 _ _ _ _ _ _ h
  · exact h2 _ _ h
  · exact h3 _ _ h
  · exact h4 h
  · exact h5 h

macro "nsk" h:term : tactic =>
  `(tactic| exact nsk $h (by intros; simp) (by intros; simp) (by intros; simp) (by simp) (by simp))

omit hX in
private theorem store_core {t : TState} {cs : List Opnd} {src base off : Nat}
    {pol : Option Opnd} {pc0 a : Nat} {sp : TensorStore.Spec} {e : Event} {o : Option TState}
    (hf : Fires pc0 (eventTmpl Assumptions.all L g t
      (.cpTensorStore (.reg 7868) cs src (off : Int) pol .tile none)) e o)
    (hk : e.kind = .tensorStore a sp)
    (hmap : t.regs 7868 = some (.ptr 64 true (.param (param 10)) 0))
    (hsrc : t.regs src = some (b32 base)) (hb : base + off < 2 ^ 32) :
    a = p.oMapAddress ∧ (∃ dsc, L.tensorMaps a = some ⟨sp.outer, dsc⟩ ∧ sp.descriptor = dsc) ∧
      sp.sharedBase = ⟨.shared, g / L.block, base + off⟩ := by
  obtain ⟨hm1, hm2, hm3, -⟩ := hp.maps 10 p.oMapAddress ⟨3, p.oMap⟩ (by simp)
  obtain ⟨hma, ⟨dsc, hd, hdesc⟩, hsh⟩ := Domain.fires_cpTensorStore_spec hf a sp hk
  have ha : tensorMapAddress L g t (.reg 7868) = .ok p.oMapAddress :=
    tensorMapAddress_param_reg hmap hm1 (by simp [mapParam, ParamObjectDecl.bytes]; omega)
  rw [ha] at hma
  obtain rfl := (Except.ok.inj hma).symm
  refine ⟨rfl, ⟨dsc, hd, hdesc⟩, ?_⟩
  rw [sharedEffAddr_b32_off hsrc hb] at hsh
  exact (Except.ok.inj hsh).symm

omit hX in
/-- **The bytes a tensor store of stage `st` reads lie in the stage's staging buffer.** -/
theorem store_read {sp : TensorStore.Spec} {dsc : TensorDescriptor.Descriptor sp.outer}
    {st : Fin 2} {b : Fin 4}
    (hd : L.tensorMaps p.oMapAddress = some ⟨sp.outer, dsc⟩) (hdesc : sp.descriptor = dsc)
    (hsh : sp.sharedBase = TmlFa4Fwd.Epilogue.sharedSlot L g st b) :
    ∀ x y kk l, TensorStore.readLoc sp x y kk = some l →
      Sh.Contains L (cta L g) (.staging st) l := by
  obtain ⟨-, -, -, hm3, -⟩ := hp.maps 10 p.oMapAddress ⟨3, p.oMap⟩ (by simp)
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, red⟩ := sp
  simp only at hd hdesc hsh
  rw [hm3, Option.some.injEq, Sigma.mk.inj_iff] at hd
  obtain ⟨rfl, hd⟩ := hd
  subst hdesc hsh
  obtain rfl := eq_of_heq hd
  intro x y kk l h
  unfold TensorStore.readLoc at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨x', y', k'⟩, -, rfl⟩ := h
  have hc0 : TensorTile.count p.oMap.box 0 = 32 := by
    simp [Params.oMap, TensorTile.count, TensorTile.step]
  have hc1 : TensorTile.rows p.oMap.box = 128 := by
    simp [Params.oMap, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step]
  have hx' : x'.val < 32 := lt_of_lt_of_eq x'.isLt hc0
  have hy' : y'.val < 128 := lt_of_lt_of_eq y'.isLt hc1
  have hk' : k'.val < 4 := k'.isLt
  have hlin : TensorTile.linearByte p.oMap.box p.oMap.format.bytes p.oMap.swizzle x'.val y'.val
      k'.val = y'.val * 128 + x'.val * 4 + k'.val := by
    have hf : p.oMap.format.bytes = 4 := rfl
    have hs : p.oMap.swizzle = .b128 := rfl
    simp only [TensorTile.linearByte, TensorTile.rowBytes, hc0, hf, hs, TensorTile.swizzleWidth]
    norm_num
  have hr := TensorSwizzle.offset_row p.oMap.swizzle
    (L.sharedBase + (3072 + 65536 * st.val + 16384 * b.val))
    (y'.val * 128 + x'.val * 4 + k'.val)
  have hb4 := b.isLt
  have hst := st.isLt
  refine ⟨rfl, rfl, .inl ?_⟩
  simp only [TensorBox.sharedLoc, TensorTile.sharedByte, TmlFa4Fwd.Epilogue.sharedSlot, Sh.base,
    Sh.size]
  rw [hlin]
  omega

omit hp hX in
/-- **A tile-mode tensor store's origin is its coordinate words**, it has no row coordinates and
no reduction. -/
theorem store_origin {t : TState} {map : Opnd} {cs : List Opnd} {src : Nat} {off : Int}
    {pol : Option Opnd} {pc0 : Nat} {e : Event} {o : Option TState} {vs : List (BitVec 64)}
    (hf : Fires pc0 (eventTmpl Assumptions.all L g t (.cpTensorStore map cs src off pol .tile none))
      e o)
    (hvs : cs.mapM (readBits L g t 32) = .ok vs) {a : Nat} {sp : TensorStore.Spec}
    (hk : e.kind = .tensorStore a sp) :
    (∀ axis : Fin (sp.outer + 1),
      sp.origin axis = (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt) ∧
      sp.rows = none ∧ sp.reduce = none := by
  simp only [eventTmpl, tensorStoreTmpl] at hf
  cases hs : tensorStoreSpec L g t map cs src off pol .tile none with
  | error f => simp only [hs, bind, Except.bind, ofExec, Fires] at hf; rw [hf.1] at hk; cases hk
  | ok r =>
    obtain ⟨a', s'⟩ := r
    simp only [hs, bind, Except.bind, pure, Except.pure, ofExec, Fires] at hf
    rw [hf.1] at hk; cases hk
    unfold tensorStoreSpec at hs
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hs
    rcases hm : tensorMap L g t map cs .tile with f | ⟨a'', outer, d⟩ <;> rw [hm] at hs
    · cases hs
    rcases hsrc : sharedEffAddr L g t false src off with f | sl <;> simp only [hsrc] at hs
    all_goals repeat' (split at hs <;> (try (cases hs; done)))
    all_goals
      have hv := hvs.symm.trans ‹List.mapM (readBits L g t 32) cs = Except.ok _›
      cases hv
      cases hs
      exact ⟨fun _ => rfl, rfl, rfl⟩

omit hp hX in
private theorem rStore_eq : Epilogue.dstRegAt 25 = 2535 ∧ Epilogue.dstRegAt 1901 = 1178 ∧
    Epilogue.dstRegAt 2961 = 7868 := by
  (repeat' apply And.intro) <;> kernel_rfl

/-- **A tensor store of stage `st`, subbox `b`**: through the O map, from the subbox's 16 KiB
staging slot. -/
theorem store_at {k pc a : Nat} {sp : TensorStore.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorStore a sp⟩) {d : Epilogue.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩))) {st : Fin 2}
    {b : Fin 4} (hs : d.site = .store st b) :
    a = p.oMapAddress ∧ (∃ dsc, L.tensorMaps a = some ⟨sp.outer, dsc⟩ ∧ sp.descriptor = dsc) ∧
      sp.sharedBase = TmlFa4Fwd.Epilogue.sharedSlot L g st b := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he (by intros; simp) hσ
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc _ _ o at hf
  obtain ⟨-, -, -, -, hsr⟩ := hat
  change Epilogue.SiteRegs p L g d t at hsr
  have hsb := hp.shared.2.1
  obtain ⟨r25, r1901, r2961⟩ := rStore_eq
  have hreg : t.regs 7868 = some (.ptr 64 true (.param (param 10)) 0) ∧
      t.regs 2535 = some (b32 L.sharedBase) ∧ t.regs 1178 = some (b32 (L.sharedBase + 68608)) := by
    obtain ⟨r25, r1901, r2961⟩ := rStore_eq
    fin_cases st <;> fin_cases b <;>
    · simp only [Epilogue.SiteRegs, hs, Epilogue.WriteBaseRegs, Epilogue.BaseRegs,
        Epilogue.StoreRegs, r25, r1901, r2961] at hsr
      exact ⟨hsr.2.1.2.2.2.2.1, hsr.1.1.2.2.2.2.1, hsr.1.1.2.2.1⟩
  obtain ⟨hm, h25, h1178⟩ := hreg
  fin_cases st <;> fin_cases b <;> rw [hs] at hc hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_218)
    obtain ⟨h1, h2, h3⟩ := store_core hp hf rfl hm h25 (off := 3072) (by omega)
    refine ⟨h1, h2, ?_⟩
    rw [h3]; simp [TmlFa4Fwd.Epilogue.sharedSlot]
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_219)
    obtain ⟨h1, h2, h3⟩ := store_core hp hf rfl hm h25 (off := 19456) (by omega)
    refine ⟨h1, h2, ?_⟩
    rw [h3]; simp [TmlFa4Fwd.Epilogue.sharedSlot]
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_220)
    obtain ⟨h1, h2, h3⟩ := store_core hp hf rfl hm h25 (off := 35840) (by omega)
    refine ⟨h1, h2, ?_⟩
    rw [h3]; simp [TmlFa4Fwd.Epilogue.sharedSlot]
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_221)
    obtain ⟨h1, h2, h3⟩ := store_core hp hf rfl hm h25 (off := 52224) (by omega)
    refine ⟨h1, h2, ?_⟩
    rw [h3]; simp [TmlFa4Fwd.Epilogue.sharedSlot]
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_223)
    obtain ⟨h1, h2, h3⟩ := store_core hp hf rfl hm h1178 (off := 0) (by omega)
    refine ⟨h1, h2, ?_⟩
    rw [h3]; simp [TmlFa4Fwd.Epilogue.sharedSlot]
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_224)
    obtain ⟨h1, h2, h3⟩ := store_core hp hf rfl hm h25 (off := 84992) (by omega)
    refine ⟨h1, h2, ?_⟩
    rw [h3]; simp [TmlFa4Fwd.Epilogue.sharedSlot]
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_225)
    obtain ⟨h1, h2, h3⟩ := store_core hp hf rfl hm h25 (off := 101376) (by omega)
    refine ⟨h1, h2, ?_⟩
    rw [h3]; simp [TmlFa4Fwd.Epilogue.sharedSlot]
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_226)
    obtain ⟨h1, h2, h3⟩ := store_core hp hf rfl hm h25 (off := 117760) (by omega)
    refine ⟨h1, h2, ?_⟩
    rw [h3]; simp [TmlFa4Fwd.Epilogue.sharedSlot]



omit hp hX in
private theorem rCoord_eq : Epilogue.dstRegAt 2941 = 7227 ∧ Epilogue.dstRegAt 2954 = 2393 ∧
    Epilogue.dstRegAt 2956 = 2395 ∧ Epilogue.dstRegAt 2957 = 7229 ∧
    Epilogue.dstRegAt 2964 = 2396 ∧ Epilogue.dstRegAt 2966 = 2397 ∧
    Epilogue.dstRegAt 2968 = 2398 ∧ Epilogue.dstRegAt 2975 = 2399 := by
  (repeat' apply And.intro) <;> kernel_rfl

omit hp hX in
private theorem toInt_W {n : Nat} (h : n < 2 ^ 31) : (BitVec.ofNat 32 (W n).toNat).toInt = n := by
  simp only [W, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by simp; omega)]
  simp; omega

omit hp hX in
private theorem mapM4 {t : TState} {a b c d va vb vc vd : Nat}
    (ha : t.regs a = some (b32 va)) (hb : t.regs b = some (b32 vb))
    (hc : t.regs c = some (b32 vc)) (hd : t.regs d = some (b32 vd)) (h1 : va < 2 ^ 32)
    (h2 : vb < 2 ^ 32) (h3 : vc < 2 ^ 32) (h4 : vd < 2 ^ 32) :
    [Opnd.reg a, .reg b, .reg c, .reg d].mapM (readBits L g t 32) =
      .ok [W va, W vb, W vc, W vd] := by
  simp [List.mapM_cons, readBits_b32 ha h1, readBits_b32 hb h2, readBits_b32 hc h3,
    readBits_b32 hd h4]
  rfl

omit hp hX in
private theorem addi128_W {a : Nat} (h : a + 128 < 2 ^ 32) : addi (W a) 128 = W (a + 128) :=
  addi_W (n := 128) (by decide) h

omit hX in
/-- The specification of a store from its map, slot and coordinate words. -/
private theorem spec_eq {a : Nat} {sp : TensorStore.Spec}
    {dsc : TensorDescriptor.Descriptor sp.outer}
    {st : Fin 2} {b : Fin 4} {batch head tile rowv : Nat} {vs : List (BitVec 64)}
    (h1 : a = p.oMapAddress) (hd : L.tensorMaps a = some ⟨sp.outer, dsc⟩)
    (hdesc : sp.descriptor = dsc) (hsh : sp.sharedBase = TmlFa4Fwd.Epilogue.sharedSlot L g st b)
    (ho : ∀ axis : Fin (sp.outer + 1),
      sp.origin axis = (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt)
    (hr : sp.rows = none) (hred : sp.reduce = none)
    (hvs : vs = [W (32 * b.val), W rowv, W head, W (p.qOffset (batch + 1))])
    (hrow : rowv = (2 ^ 30 - p.qLength batch) + TmlFa4Fwd.Epilogue.stageRow tile st)
    (hbr : rowv < 2 ^ 31) (hhd : head < 2 ^ 31) (hq : p.qOffset (batch + 1) < 2 ^ 31) :
    sp = TmlFa4Fwd.Epilogue.writebackStoreSpec p L g batch head tile st b := by
  obtain ⟨-, -, -, hm3, -⟩ := hp.maps 10 p.oMapAddress ⟨3, p.oMap⟩ (by simp)
  subst h1 hvs
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, red⟩ := sp
  simp only at hd hdesc hsh ho hr hred
  rw [hm3, Option.some.injEq, Sigma.mk.inj_iff] at hd
  obtain ⟨rfl, hd⟩ := hd
  subst hdesc hsh hr hred
  obtain rfl := eq_of_heq hd
  simp only [TmlFa4Fwd.Epilogue.writebackStoreSpec, TmlFa4Fwd.oCoordinate]
  congr 2
  funext axis
  rw [ho axis]
  have hb := b.isLt
  fin_cases axis <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;>
    first
    | (rw [toInt_W hbr, hrow]; push_cast; rfl)
    | (rw [toInt_W hhd]; simp)
    | (rw [toInt_W hq]; simp)
    | (rw [toInt_W (by omega)]; simp)


/-- **The specification of a tensor store** from the state's chosen request: subbox `b` of
stage `st` of the request's tile through the O map. -/
theorem store_spec_at {k pc a : Nat} {sp : TensorStore.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorStore a sp⟩) {d : Epilogue.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩))) {st : Fin 2}
    {b : Fin 4} (hs : d.site = .store st b) {batch head tile : Nat}
    (hrow : (Epilogue.coords p L g d).row = W (2 ^ 30 + 256 * tile))
    (hhead : (Epilogue.coords p L g d).head = W head)
    (hc0 : d.c0 = W (p.qOffset batch)) (hc1 : d.c1 = W (p.qOffset (batch + 1)))
    (hb : batch < p.batch) (htile : 256 * tile < p.qLength batch) (hhd : head < 2 ^ 31) :
    sp = TmlFa4Fwd.Epilogue.writebackStoreSpec p L g batch head tile st b := by
  have hq1 := hp.qOffset_le_total (b := batch + 1) (by omega)
  have hq0 := (hp.lengths batch hb).1
  have htot := hp.shape.2.2.2.2.2
  have hql : p.qLength batch = p.qOffset (batch + 1) - p.qOffset batch := rfl
  obtain ⟨h1, ⟨dsc, hd, hdesc⟩, hsh⟩ := store_at hp hX he hσ hs
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he (by intros; simp) hσ
  change kernel.code[d.site.pc]? = some ins at hc
  change Fires d.site.pc _ _ o at hf
  obtain ⟨-, -, -, -, hsr⟩ := hat
  change Epilogue.SiteRegs p L g d t at hsr
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := rCoord_eq
  have hrv : sub32 (add32 (Epilogue.coords p L g d).row d.c0) d.c1 =
      W (2 ^ 30 + 256 * tile + p.qOffset batch - p.qOffset (batch + 1)) := by
    rw [hrow, hc0, hc1, add32_W (by omega), sub32_W (by omega) (by omega)]
  have hSR : Epilogue.StoreRegs p L g d t := by
    fin_cases st <;> fin_cases b <;> simp only [Epilogue.SiteRegs, hs] at hsr <;> exact hsr.2.1
  obtain ⟨h2941, h2954, h2956, h2957, -, -⟩ := hSR
  simp only [r1, r2, r3, r4, hhead, hrv] at h2941 h2954 h2956 h2957
  rw [hc1] at h2954
  have hhr : t.regs 7227 = some (b32 head) := h2941
  have hcr : t.regs 2393 = some (b32 (p.qOffset (batch + 1))) := h2954
  have hrw0 : t.regs 2395 =
      some (b32 (2 ^ 30 + 256 * tile + p.qOffset batch - p.qOffset (batch + 1))) := h2956
  have hx0 : t.regs 7229 = some (b32 (32 * 0)) := by rw [h2957]; decide
  fin_cases st <;> fin_cases b <;> rw [hs] at hc hf
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_218)
    obtain ⟨ho, hr, hred⟩ := store_origin hf (mapM4 hx0 hrw0 hhr hcr (by omega) (by omega)
      (by omega) (by omega)) rfl
    exact spec_eq hp h1 hd hdesc hsh ho hr hred rfl
      (by simp [TmlFa4Fwd.Epilogue.stageRow]; omega) (by omega) hhd
      (by omega)
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_219)
    have hx1 : t.regs 2396 = some (b32 (32 * 1)) := by
      simp only [Epilogue.SiteRegs, hs, r5, r6, r7] at hsr
      have := hsr.2.2.1 (by decide)
      rw [this]; decide
    obtain ⟨ho, hr, hred⟩ := store_origin hf (mapM4 hx1 hrw0 hhr hcr (by omega) (by omega)
      (by omega) (by omega)) rfl
    exact spec_eq hp h1 hd hdesc hsh ho hr hred rfl
      (by simp [TmlFa4Fwd.Epilogue.stageRow]; omega) (by omega) hhd
      (by omega)
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_220)
    have hx2 : t.regs 2397 = some (b32 (32 * 2)) := by
      simp only [Epilogue.SiteRegs, hs, r5, r6, r7] at hsr
      have := hsr.2.2.2.1 (by decide)
      rw [this]; decide
    obtain ⟨ho, hr, hred⟩ := store_origin hf (mapM4 hx2 hrw0 hhr hcr (by omega) (by omega)
      (by omega) (by omega)) rfl
    exact spec_eq hp h1 hd hdesc hsh ho hr hred rfl
      (by simp [TmlFa4Fwd.Epilogue.stageRow]; omega) (by omega) hhd
      (by omega)
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_221)
    have hx3 : t.regs 2398 = some (b32 (32 * 3)) := by
      simp only [Epilogue.SiteRegs, hs, r5, r6, r7] at hsr
      have := hsr.2.2.2.2 (by decide)
      rw [this]; decide
    obtain ⟨ho, hr, hred⟩ := store_origin hf (mapM4 hx3 hrw0 hhr hcr (by omega) (by omega)
      (by omega) (by omega)) rfl
    exact spec_eq hp h1 hd hdesc hsh ho hr hred rfl
      (by simp [TmlFa4Fwd.Epilogue.stageRow]; omega) (by omega) hhd
      (by omega)
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_223)
    have hrw1 : t.regs 2399 = some (b32 (2 ^ 30 + 256 * tile + p.qOffset batch -
        p.qOffset (batch + 1) + 128)) := by
      simp only [Epilogue.SiteRegs, hs, r8, hrv] at hsr
      rw [hsr.2.2.2.2.2, addi128_W (by omega)]; rfl
    obtain ⟨ho, hr, hred⟩ := store_origin hf (mapM4 hx0 hrw1 hhr hcr (by omega) (by omega)
      (by omega) (by omega)) rfl
    exact spec_eq hp h1 hd hdesc hsh ho hr hred rfl
      (by simp [TmlFa4Fwd.Epilogue.stageRow]; omega) (by omega) hhd
      (by omega)
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_224)
    have hx1 : t.regs 2396 = some (b32 (32 * 1)) := by
      simp only [Epilogue.SiteRegs, hs, r5, r6, r7] at hsr
      have := hsr.2.2.1
      rw [this]; decide
    have hrw1 : t.regs 2399 = some (b32 (2 ^ 30 + 256 * tile + p.qOffset batch -
        p.qOffset (batch + 1) + 128)) := by
      simp only [Epilogue.SiteRegs, hs, r8, hrv] at hsr
      rw [hsr.2.2.2.2.2, addi128_W (by omega)]; rfl
    obtain ⟨ho, hr, hred⟩ := store_origin hf (mapM4 hx1 hrw1 hhr hcr (by omega) (by omega)
      (by omega) (by omega)) rfl
    exact spec_eq hp h1 hd hdesc hsh ho hr hred rfl
      (by simp [TmlFa4Fwd.Epilogue.stageRow]; omega) (by omega) hhd
      (by omega)
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_225)
    have hx2 : t.regs 2397 = some (b32 (32 * 2)) := by
      simp only [Epilogue.SiteRegs, hs, r5, r6, r7] at hsr
      have := hsr.2.2.2.1
      rw [this]; decide
    have hrw1 : t.regs 2399 = some (b32 (2 ^ 30 + 256 * tile + p.qOffset batch -
        p.qOffset (batch + 1) + 128)) := by
      simp only [Epilogue.SiteRegs, hs, r8, hrv] at hsr
      rw [hsr.2.2.2.2.2, addi128_W (by omega)]; rfl
    obtain ⟨ho, hr, hred⟩ := store_origin hf (mapM4 hx2 hrw1 hhr hcr (by omega) (by omega)
      (by omega) (by omega)) rfl
    exact spec_eq hp h1 hd hdesc hsh ho hr hred rfl
      (by simp [TmlFa4Fwd.Epilogue.stageRow]; omega) (by omega) hhd
      (by omega)
  · obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_bulkCopy_226)
    have hx3 : t.regs 2398 = some (b32 (32 * 3)) := by
      simp only [Epilogue.SiteRegs, hs, r5, r6, r7] at hsr
      have := hsr.2.2.2.2.1
      rw [this]; decide
    have hrw1 : t.regs 2399 = some (b32 (2 ^ 30 + 256 * tile + p.qOffset batch -
        p.qOffset (batch + 1) + 128)) := by
      simp only [Epilogue.SiteRegs, hs, r8, hrv] at hsr
      rw [hsr.2.2.2.2.2, addi128_W (by omega)]; rfl
    obtain ⟨ho, hr, hred⟩ := store_origin hf (mapM4 hx3 hrw1 hhr hcr (by omega) (by omega)
      (by omega) (by omega)) rfl
    exact spec_eq hp h1 hd hdesc hsh ho hr hred rfl
      (by simp [TmlFa4Fwd.Epilogue.stageRow]; omega) (by omega) hhd
      (by omega)

/-- **The output warp's facts.** -/
theorem epiFacts (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X)
    (hst : ∀ {g k pc al sp}, g < L.threads → At X g k ⟨pc, .tensorStore al sp⟩ → IsEpi L g) :
    EpiFacts L X where
  free_gate := by
    intro g k e st tx c rel sc hg he hk
    have hw : IsEpi L g := (hring.arrive hg he hk).1
    have hq := epi_role hp hX ht hw he (by rw [hk]; intros; simp) (by nsk hk)
    obtain ⟨d, -, hE, hL⟩ := at_epi hp hX hq he (by rw [hk]; intros; simp)
    rw [hk] at hE
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨st', hs, h⟩ |
      ⟨_, -, h⟩ <;> try cases h
    simp only [Kind.arrive.injEq] at h
    obtain ⟨hl, -⟩ := h
    obtain h1 := free_loc_iff.mp hl.symm
    simp only [Mb.free.injEq] at h1; subst h1
    rw [hL.1, hL.2.1, hs]
    fin_cases st <;> simp [pollF, arrF, pos]
  store := by
    intro g k e a sp hg hw he hk
    have hq := epi_role hp hX ht hw he (by rw [hk]; intros; simp) (by nsk hk)
    obtain ⟨d, hσ, hE, hL⟩ := at_epi hp hX hq he (by rw [hk]; intros; simp)
    rw [hk] at hE
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨st, b, _, _, hs, -⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
      ⟨_, -, h⟩ <;> try cases h
    obtain ⟨pc, kd⟩ := e
    simp only at hk; subst hk
    obtain ⟨h1, ⟨dsc, hd, hdesc⟩, hsh⟩ := store_at hp hX he hσ hs
    subst h1
    refine ⟨st, store_read hp hd hdesc hsh, ?_⟩
    rw [hL.1, hL.2.1, hs]
    fin_cases st <;> fin_cases b <;> simp [pollF, arrF, pos]
  drain := by
    intro g k e st tx c rel sc hg hw he hk
    have hq := epi_role hp hX ht hw he (by rw [hk]; intros; simp) (by nsk hk)
    obtain ⟨d, -, hE, hL⟩ := at_epi hp hX hq he (by rw [hk]; intros; simp)
    rw [hk] at hE
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨st', hs, h⟩ |
      ⟨_, -, h⟩ <;> try cases h
    exact hL.2.2.2.1 (by rw [hs]; fin_cases st' <;> simp [pos])
  no_rdwr := by
    intro g k e a bs hg hw he hk
    have hq := epi_role hp hX ht hw he (by rw [hk]; intros; simp) (by nsk hk)
    exact (not_kind hp hX hq he hk (by epik) (by intros; simp)).elim
  store_wait := by
    intro g k j pc pcx a s hg he hx
    have hw := hst hg he
    have hlast := exit_last hX hx
    have hkj : k < j := by
      have hk' : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp
        (show (X.tr g)[k]? = some _ from he)).1
      rcases Nat.lt_or_ge k j with h | h
      · exact h
      · have : k = j := by omega
        subst this
        have h2 : (some (Event.mk pc (.tensorStore a s)) : Option Event) = some ⟨pcx, .exit⟩ :=
          he.symm.trans hx
        cases h2
    have hq := epi_role hp hX ht hw hx (by intros; simp) (by nsk rfl)
    obtain ⟨d, -, hE, hL⟩ := at_epi hp hX hq hx (by intros; simp)
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
      ⟨l, hs, -⟩ <;> try cases h
    have hS := hL.2.2.1
    rw [hs] at hS
    cases l
    · simp only [SC, pos, Bool.false_eq_true, ↓reduceIte] at hS
      have h1 : 1 ≤ (pre X g (k + 1)).countP isTS := by
        rw [countTS_succ he]; simp [isTS]
      have h2 := countP_mono (X := X) (g := g) isTS (show k + 1 ≤ j by omega)
      unfold pre at h1 hS; omega
    · simp only [SC, pos, ↓reduceIte] at hS
      obtain ⟨c, w, h1, h2, h3, ⟨pcc, hc⟩, ⟨pcw, hw'⟩⟩ := hS k hkj _ he (by simp [isTS])
      exact ⟨w, by omega, h3, bulkWaitsFor_of_commit he hc hw' h1 h2⟩
  free_once := by
    intro g k e st tx c rel sc hg he hk
    have hw : IsEpi L g := (hring.arrive hg he hk).1
    have hq := epi_role hp hX ht hw he (by rw [hk]; intros; simp) (by nsk hk)
    obtain ⟨d, -, hE, hL⟩ := at_epi hp hX hq he (by rw [hk]; intros; simp)
    rw [hk] at hE
    unfold EpiKind at hE
    rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
      ⟨_, _, _, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨st', hs, h⟩ |
      ⟨_, -, h⟩ <;> try cases h
    simp only [Kind.arrive.injEq] at h
    obtain ⟨hl, -⟩ := h
    obtain h1 := free_loc_iff.mp hl.symm
    simp only [Mb.free.injEq] at h1; subst h1
    rw [hL.2.1, hs]
    fin_cases st <;> simp [arrF, pos]


/-- **The output warp's tensor stores use the O map** (`Iface.EpiValues.map`). -/
theorem map (ht : Frame.Tracked (ctl p L) X) : ∀ {g k e a} {sp : TensorStore.Spec},
    g < L.threads → IsEpi L g → At X g k e → e.kind = .tensorStore a sp → a = p.oMapAddress := by
  intro g k e a sp hg hw he hk
  have hq := epi_role hp hX ht hw he (by rw [hk]; intros; simp) (by nsk hk)
  obtain ⟨d, hσ, hE, -⟩ := at_epi hp hX hq he (by rw [hk]; intros; simp)
  rw [hk] at hE
  unfold EpiKind at hE
  rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨_, _, _, h⟩ | ⟨st, b, _, _, hs, -⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
    ⟨_, -, h⟩ <;> try cases h
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  exact (store_at hp hX he hσ hs).1

/-- **The writeback state holds the CTA's tile**: at a state of the writeback (after the chosen
request's two words), the request is the tile's batch, and the coordinates, words and bounds that
`store_spec_at` needs hold. -/
theorem write_tile {S : TraceSched.CollSched L} (hI : TraceScan.InputWords p X)
    (hS : TraceScan.EpiSched p L S) (hg : g < L.threads) (hw : IsEpi L g) {k : Nat}
    {d : Epilogue.D} (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)))
    (hk : k < (X.tr g).length) (hrb : TraceSched.RecvBefore L X S g k)
    (hws : ∃ st b, d.site = .store st b) {t : Iface.Tile}
    (hT : Thread.tileMap p L (cta L g) = some t) :
    (Epilogue.coords p L g d).row = W (2 ^ 30 + 256 * (t.row / 256)) ∧
      (Epilogue.coords p L g d).head = W t.head ∧ d.c0 = W (p.qOffset t.batch) ∧
      d.c1 = W (p.qOffset (t.batch + 1)) ∧ t.batch < p.batch ∧
      256 * (t.row / 256) < p.qLength t.batch ∧ t.head < 2 ^ 31 := by
  obtain ⟨st, b, hs⟩ := hws
  have hepi : Role.ofWarp (Thread.warp L g) = .epilogue := by
    have : Thread.warp L g = 13 := hw
    simp [Role.ofWarp, this]
  have hF := TraceScan.inv hp hX hI hS hg hepi k d hk.le hσ hk hrb
  unfold TraceScan.Fits at hF
  rw [hs] at hF
  simp only at hF
  obtain ⟨R, bal, ⟨hC, -, -⟩, hc0, hc1⟩ := hF
  obtain ⟨hc, b', hW', rfl⟩ := Thread.tileMap_some hT
  obtain ⟨b0, hW, hch, hrow, hhead, -, -⟩ := TraceScan.chosen_spec hp hc rfl hC
  obtain rfl := hW.unique hW'
  obtain ⟨hv1, hv2⟩ := TmlFa4Fwd.Epilogue.assignedCoordinates_valid hp hW.2.1 hW.2.2
  have hb := hW.1
  have hbl := hp.shape.2.1
  have hqv : ∀ n, n < 2 ^ 32 → TraceScan.qv p (W n) = W (p.qOffset n) := fun n hn => by
    simp only [TraceScan.qv, r32_W hn, W, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_, hb, ?_, ?_⟩
  · simp only [Thread.workTile]; rw [hrow]; congr 2; omega
  · exact hhead
  · rw [hc0, hch, hqv _ (by omega)]; rfl
  · rw [hc1, hch, addi1_W (by omega), hqv _ (by omega)]; rfl
  · simp only [Thread.workTile]; omega
  · have := TraceScan.heads_lt hp; simp only [Thread.workTile]; omega


/-- An exit of an output lane of a CTA with a tile is the second pass's. -/
theorem exit_late {S : TraceSched.CollSched L} (hI : TraceScan.InputWords p X)
    (hS : TraceScan.EpiSched p L S) (hg : g < L.threads) (hw : IsEpi L g) {k : Nat}
    {d : Epilogue.D} (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)))
    (hk : k < (X.tr g).length) (hrb : TraceSched.RecvBefore L X S g k) {l : Bool}
    (hs : d.site = .exit l) {t : Iface.Tile} (hT : Thread.tileMap p L (cta L g) = some t) :
    l = true := by
  have hepi : Role.ofWarp (Thread.warp L g) = .epilogue := by
    have : Thread.warp L g = 13 := hw
    simp [Role.ofWarp, this]
  have hF := TraceScan.inv hp hX hI hS hg hepi k d hk.le hσ hk hrb
  unfold TraceScan.Fits at hF
  rw [hs] at hF
  simp only at hF
  cases l
  · exfalso
    obtain ⟨hc, -⟩ := Thread.tileMap_some hT
    obtain ⟨hPk, -⟩ := (TraceScan.scan_tile hp hc).1 t hT
    unfold TraceScan.Fits.ExitAt at hF
    obtain ⟨n0, v0, -, R, hE, h⟩ := hF
    obtain rfl := hE.unique hPk.1
    rcases h with ⟨hge, -⟩ | ⟨bal, hbal, -, -, -, hnp⟩
    · have h3 := hPk.2.2.1
      change _ = false at h3
      exact absurd (hge.symm.trans h3) (by decide)
    · obtain rfl := hbal.unique hPk.2.1
      exact hnp rfl hPk
  · rfl

/-- **The output warp's stores are its tile's subboxes** (`Iface.EpiValues.store_spec`). -/
theorem store_spec (ht : Frame.Tracked (ctl p L) X) {S : TraceSched.CollSched L}
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hS : TraceScan.EpiSched p L S) (hI : TraceScan.InputWords p X) :
    ∀ {g k e a} {sp : TensorStore.Spec}, g < L.threads → IsEpi L g → At X g k e →
      e.kind = .tensorStore a sp → ∀ t, Thread.tileMap p L (cta L g) = some t →
      ∃ (st : Fin 2) (sub : Fin 4),
        sp = TmlFa4Fwd.Epilogue.writebackStoreSpec p L g t.batch t.head (t.row / 256) st sub := by
  intro g k e a sp hg hw he hk t hT
  have hq := epi_role hp hX ht hw he (by rw [hk]; intros; simp) (by nsk hk)
  obtain ⟨d, hσ, hE, -⟩ := at_epi hp hX hq he (by rw [hk]; intros; simp)
  rw [hk] at hE
  unfold EpiKind at hE
  rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨_, _, _, h⟩ | ⟨st, b, _, _, hs, -⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
    ⟨_, -, h⟩ <;> try cases h
  obtain ⟨pc, kd⟩ := e
  simp only at hk; subst hk
  have hlen := (List.getElem?_eq_some_iff.mp (show (X.tr g)[k]? = _ from he)).1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    write_tile hp hX hI hS hg hw hσ hlen (hrb g hg k) ⟨st, b, hs⟩ hT
  exact ⟨st, b, store_spec_at hp hX he hσ hs h1 h2 h3 h4 h5 h6 h7⟩

/-- **A tensor store's CTA has a tile** (`Iface.TileFacts.store_tile`; `hst` is
`Iface.MemEvents.store_epi`). -/
theorem store_tile (ht : Frame.Tracked (ctl p L) X) {S : TraceSched.CollSched L}
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hS : TraceScan.EpiSched p L S) (hI : TraceScan.InputWords p X)
    (hst : ∀ {g k pc al sp}, g < L.threads → At X g k ⟨pc, .tensorStore al sp⟩ → IsEpi L g) :
    ∀ {g k pc al sp}, g < L.threads → At X g k ⟨pc, .tensorStore al sp⟩ →
      ∃ t, Thread.tileMap p L (cta L g) = some t := by
  intro g k pc a sp hg he
  have hw := hst hg he
  have hq := epi_role hp hX ht hw he (by intros; simp) (by nsk rfl)
  obtain ⟨d, hσ, hE, -⟩ := at_epi hp hX hq he (by intros; simp)
  unfold EpiKind at hE
  rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨_, _, _, h⟩ | ⟨st, b, _, _, hs, -⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
    ⟨_, -, h⟩ <;> try cases h
  have hlen := (List.getElem?_eq_some_iff.mp (show (X.tr g)[k]? = _ from he)).1
  have hepi : Role.ofWarp (Thread.warp L g) = .epilogue := by
    have : Thread.warp L g = 13 := hw
    simp [Role.ofWarp, this]
  have hF := TraceScan.inv hp hX hI hS hg hepi k d hlen.le hσ hlen (hrb g hg k)
  unfold TraceScan.Fits at hF
  rw [hs] at hF
  simp only at hF
  obtain ⟨R, bal, ⟨hC, -, -⟩, -, -⟩ := hF
  have hb : 0 < L.block := by rw [hp.block]; decide
  have hc : g / L.block < L.grid :=
    (Nat.div_lt_iff_lt_mul hb).mpr (by unfold Launch.threads at hg; exact hg)
  obtain ⟨b0, hW, -⟩ := TraceScan.chosen_spec hp hc rfl hC
  exact ⟨_, Thread.tileMap_eq hc hW⟩

/-- The exit of an output lane of a CTA with a tile is at the second pass, after its eight
stores. -/
private theorem exit_stores (ht : Frame.Tracked (ctl p L) X) {S : TraceSched.CollSched L}
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hS : TraceScan.EpiSched p L S) (hI : TraceScan.InputWords p X) {k pc : Nat}
    (hg : g < L.threads) (hw : IsEpi L g) (he : At X g k ⟨pc, .exit⟩) {t : Iface.Tile}
    (hT : Thread.tileMap p L (cta L g) = some t) :
    ∃ d : Epilogue.D, Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)) ∧
      nTS d.site = 8 ∧ (pre X g k).countP isTS = 8 ∧ Sto p L X g d k := by
  have hq := epi_role hp hX ht hw he (by intros; simp) (by nsk rfl)
  obtain ⟨d, hσ, hE, -⟩ := at_epi hp hX hq he (by intros; simp)
  unfold EpiKind at hE
  rcases hE with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨_, _, _, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
    ⟨l, hs, -⟩ <;> try cases h
  have hlen := (List.getElem?_eq_some_iff.mp (show (X.tr g)[k]? = _ from he)).1
  obtain rfl := exit_late hp hX hI hS hg hw hσ hlen (hrb g hg k) hs hT
  have h8 : nTS d.site = 8 := by rw [hs]; rfl
  obtain ⟨hc, hst⟩ := ledS hp hX hg hσ hlen.le (noUb_lt hX hlen)
  exact ⟨d, hσ, h8, hc.trans h8, hst⟩

/-- **An exiting output lane has issued its tile's eight boxes** (`Iface.EpiValues.boxes`). -/
theorem boxes (ht : Frame.Tracked (ctl p L) X) {S : TraceSched.CollSched L}
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hS : TraceScan.EpiSched p L S) (hI : TraceScan.InputWords p X) :
    ∀ {g k pc}, g < L.threads → IsEpi L g → At X g k ⟨pc, .exit⟩ → ∀ t,
      Thread.tileMap p L (cta L g) = some t → lane L g = 0 →
      (pre X g k).countP (fun e => match e.kind with | .tensorStore .. => true | _ => false) =
        8 := by
  intro g k pc hg hw he t hT _
  obtain ⟨d, -, -, h, -⟩ := exit_stores hp hX ht hrb hS hI hg hw he hT
  exact h

/-- **An exiting output lane has issued every subbox of both stages**
(`Iface.EpiValues.boxes_all`). -/
theorem boxes_all (ht : Frame.Tracked (ctl p L) X) {S : TraceSched.CollSched L}
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hS : TraceScan.EpiSched p L S) (hI : TraceScan.InputWords p X) :
    ∀ {g k pc}, g < L.threads → IsEpi L g → At X g k ⟨pc, .exit⟩ → ∀ t,
      Thread.tileMap p L (cta L g) = some t → ∀ (st : Fin 2) (sub : Fin 4), ∃ j < k, ∃ pc' a,
        At X g j ⟨pc', .tensorStore a (TmlFa4Fwd.Epilogue.writebackStoreSpec p L g t.batch t.head
          (t.row / 256) st sub)⟩ := by
  intro g k pc hg hw he t hT st sub
  obtain ⟨d, -, h8, -, hst⟩ := exit_stores hp hX ht hrb hS hI hg hw he hT
  obtain ⟨j, hj, d0, hσ0, hs0, pc', a, sp, he0⟩ := hst st sub (by rw [h8]; omega)
  have hlen := (List.getElem?_eq_some_iff.mp (show (X.tr g)[j]? = _ from he0)).1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    write_tile hp hX hI hS hg hw hσ0 hlen (hrb g hg j) ⟨st, sub, hs0⟩ hT
  refine ⟨j, hj, pc', a, ?_⟩
  rw [← store_spec_at hp hX he0 hσ0 hs0 h1 h2 h3 h4 h5 h6 h7]
  exact he0

/-- The output warp's value contract for the tile map computed by the scheduler. -/
theorem epiValues (ht : Frame.Tracked (ctl p L) X) {S : TraceSched.CollSched L}
    (hrb : ∀ g < L.threads, ∀ k, TraceSched.RecvBefore L X S g k)
    (hS : TraceScan.EpiSched p L S) (hI : TraceScan.InputWords p X) :
    EpiValues p L X (Thread.tileMap p L) where
  map := map hp hX ht
  boxes := boxes hp hX ht hrb hS hI
  store_spec := store_spec hp hX ht hrb hS hI
  boxes_all := boxes_all hp hX ht hrb hS hI

/-- The counts of the epilogue ledger (`Ref/Time`'s form): successful polls, arrivals and tensor
stores as closed functions of the site. -/
@[expose] def EpiLedger (L : Launch) (g : Nat) (d : Epilogue.D) (cnt : (Event → Bool) → Nat) :
    Prop :=
  (∀ b : Mb, cnt (okPoll (b.loc L (cta L g))) = pollF d.site b) ∧
    (∀ b : Mb, cnt (arrivesOn (b.loc L (cta L g))) = arrF d.site b) ∧ cnt isTS = nTS d.site

/-- **The epilogue ledger along the trace.** -/
theorem ledger {k : Nat} {d : Epilogue.D} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)))
    (hno : NoUb X g k) : EpiLedger L g d (fun f => ((X.tr g).take k).countP f) := by
  obtain ⟨hP, hA, -⟩ := led hp hX hg hσ hk hno
  exact ⟨fun b => hP b, fun b => hA b, (ledS hp hX hg hσ hk hno).1⟩

/-- **The epilogue's poll row on a hypothetical event** (for `Ref/Next`'s poll table). -/
theorem pollAt {k : Nat} {d : Epilogue.D} (hg : g < L.threads) (hk : k ≤ (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.epilogue, d⟩)))
    (hno : NoUb X g k) {e : Event} (hE : Epilogue.Ev p L g d e) {mm : Loc} {par : Nat}
    {ok acq : Bool} {sc : MbarScope} (hw : e.kind = .wait mm par ok acq sc) :
    ∃ b : Mb, b.Poller L g ∧ mm = b.loc L (cta L g) ∧
      par % 2 = (polls L X g k b + b.pollOffset) % 2 := by
  have hK := epiKind hE
  rw [hw] at hK
  unfold EpiKind at hK
  rcases hK with ⟨-, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨st, ok', hs, h⟩ | ⟨_, _, _, _, -, h⟩ | ⟨_, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ |
    ⟨_, -, h⟩ <;> try cases h
  have hq : InRole p L X g k .epilogue := ⟨(no_stub hp hX hg hσ).symm, d, hσ⟩
  refine ⟨.ready st, warp_of hq, rfl, ?_⟩
  rw [(led hp hX hg hσ hk hno).1, hs]
  fin_cases st <;> rfl

end Lift

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceEpi
