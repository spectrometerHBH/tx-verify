-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Ref.TraceMma
import Kernels.TmlFa4Fwd.Proof.Ref.MmaV5
import Kernels.TmlFa4Fwd.Proof.Cert.Shard1
import Lemmas.V5.SiteStep.Tc
import Tactics.KernelRfl
public section

/-! # The MMA warp's facts (`Ref/TraceMmaFacts.lean`)

The remaining fields of `Iface.MmaFacts` and their assembly `TraceMma.mmaFacts`:

* predecessor inversions of the MMA machine (`succ_to_qk`, `succ_to_pv`, `succ_to_mw`,
  `succ_to_ce`) and their trace form (`prev_pipe`);
* uniqueness of the `Tm.Qk` / `Tm.Pv` reading of an MMA (`qk_uniq`, `pv_uniq`, `qk_pv`);
* the QK block before an S-full commit (`s_commit`, `qk_commit`), `qk_prev`, `qk_acc`;
* the PV block (`pv_prev`, `pv_next`, `pv_before`, `pv_order`, `pv_acc`);
* the warp's elections in step (`elect_sync`): `s_route`, `o_route`, `lock_q`, `lock_kv`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.TraceMma
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain PTX.Kernels.TmlFa4Fwd.Proof.Thread
open PTX.Kernels.TmlFa4Fwd.Proof.Arith32

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-! ## Predecessor inversions -/

/-- Sites of the MMA and commit blocks that no helper of the machine produces. -/
@[expose] def Blk (s : Mma.Site) : Prop :=
  (∃ b j, s = .qk b j) ∨ (∃ b j, s = .pv b j) ∨ (∃ b l, s = .mw b l) ∨ s = .ce 0 ∨ s = .ce 1 ∨
    s = .ce 3 ∨ s = .ce 5

private theorem nb_scanExit (late : Bool) (d : Mma.D) (gx cur : BitVec 64) :
    ¬ Blk (Mma.scanExit p late d gx cur).site := by
  unfold Mma.scanExit; split <;> simp [Blk]

private theorem nb_loopHead (late : Bool) (d : Mma.D) (grp acc : BitVec 64) {g : Nat} :
    ¬ Blk (Mma.loopHead p L g late d grp acc).site := by
  unfold Mma.loopHead; split
  · exact nb_scanExit _ _ _ _
  · split <;> simp [Blk]

private theorem nb_afterTotal (sk : Epilogue.Scan) (d : Mma.D) (x : BitVec 64) {g : Nat} :
    ¬ Blk (Mma.afterTotal p L g sk d x).site := by
  unfold Mma.afterTotal; cases sk <;> simp only <;> split <;>
    first | exact nb_scanExit _ _ _ _ | exact nb_loopHead _ _ _ _

private theorem nb_passStart (late : Bool) (d : Mma.D) {g : Nat} :
    ¬ Blk (Mma.passStart p L g late d).site := by
  unfold Mma.passStart; split <;> split <;> simp [Blk]

private theorem nb_ceNext (d : Mma.D) (c : Fin 12) {g : Nat} :
    ¬ Blk (Mma.ceNext p L g d c).site := by
  fin_cases c <;> simp only [Mma.ceNext, Mma.enterLoop, Mma.loopEnd] <;> (try split) <;>
    first | exact nb_passStart _ _ | simp [Blk]

private theorem nb_afterTiles {g : Nat} {d a : Mma.D} {x : BitVec 64}
    (h : Mma.afterTiles p L g d x = some a) : ¬ Blk a.site := by
  simp only [Mma.afterTiles] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; split <;> simp [Blk]
    · cases h
  · cases h

private theorem nb_wtNext (k : Fin 10) : ¬ Blk (Mma.wtNext k) := by
  fin_cases k <;> simp [Mma.wtNext, Blk]

private theorem nb_shNext (k : Fin 14) : ¬ Blk (Mma.shNext k) := by
  fin_cases k <;> simp [Mma.shNext, Blk]

private theorem nb_pvDone (b : Fin 4) : ¬ Blk (Mma.pvDone b) := by
  fin_cases b <;> simp [Mma.pvDone, Blk]

private def sgrp : Mma.Site → Nat
  | .word _ | .down _ | .up _ _ | .total _ | .vote _ | .pre _ | .tiles _ => 0
  | .wt _ | .sh _ => 1
  | .ce _ | .cm _ => 2
  | .eq _ | .qk _ _ | .ep _ | .pv _ _ | .mw _ _ => 4
  | .bcast => 5
  | .q0 | .q1 | .uk => 6
  | _ => 3

set_option hygiene false in
macro "nb_tac" : tactic => `(tactic| (
  obtain ⟨site, v⟩ := d
  obtain ⟨pc, k⟩ := e
  cases site <;> simp only [sgrp] at hgr <;> (try omega) <;> simp only [Mma.succ] at hn <;>
    (repeat' split at hn) <;>
    (try simp only [Mma.word32, Option.some.injEq, reduceCtorEq] at hn) <;>
    (repeat' split at hn) <;>
    (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals first
    | (obtain ⟨a, ha, rfl⟩ := hn; exact nb_afterTiles ha)
    | skip
  all_goals (try subst hn)
  all_goals first
    | (simp [Blk, Mma.scAt]; done)
    | apply nb_scanExit | apply nb_loopHead | apply nb_afterTotal
    | apply nb_passStart | apply nb_ceNext | apply nb_wtNext | apply nb_shNext))

private theorem nb0 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : sgrp d.site = 0) : ¬ Blk d'.site := by
  nb_tac

private theorem nb1 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : sgrp d.site = 1) : ¬ Blk d'.site := by
  nb_tac

private theorem nb2 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : sgrp d.site = 2) : ¬ Blk d'.site := by
  nb_tac

private theorem nb3 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : sgrp d.site = 3) : ¬ Blk d'.site := by
  nb_tac

private theorem nb5 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : sgrp d.site = 5) : ¬ Blk d'.site := by
  obtain ⟨site, v⟩ := d
  cases site <;> simp only [sgrp] at hgr <;> (try omega)
  simp only [Mma.succ] at hn
  split at hn
  · simp only [Mma.word32] at hn
    split at hn
    · simp only [Option.some.injEq] at hn; subst hn; exact nb_passStart _ _
    · cases hn
  · cases hn

private theorem nb6 {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hgr : sgrp d.site = 6) : ¬ Blk d'.site := by
  nb_tac

/-- **The successor relation into a block site**, as a list of its possible predecessors. -/
theorem succ_blk {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.succ p L g d e = some (some d')) (hb : Blk d'.site) :
    (∃ b, d.site = .eq b ∧ ∃ mk inst ld, e.kind = .elect mk inst ld ∧
      d'.site = if laneOf L g = ld then .qk b 0 else Mma.qkDone b) ∨
    (∃ b j, d.site = .qk b j ∧ d'.site = if j.val = 7 then Mma.qkDone b else .qk b (j + 1)) ∨
    (∃ b, d.site = .ep b ∧ ∃ mk inst ld, e.kind = .elect mk inst ld ∧
      d'.site = if laneOf L g = ld then .pv b 0 else .mw b false) ∨
    (∃ b j, d.site = .pv b j ∧ d'.site =
      if j.val = 5 then .mw b true else if j.val = 7 then Mma.pvDone b else .pv b (j + 1)) ∨
    (∃ b ld, d.site = .mw b ld ∧ ∃ l q ok acq sc, e.kind = .wait l q ok acq sc ∧
      d'.site = if ok then (if ld then .pv b 6 else Mma.pvDone b) else .mw b ld) := by
  have : sgrp d.site < 7 := by unfold sgrp; split <;> omega
  rcases (by omega : sgrp d.site = 0 ∨ sgrp d.site = 1 ∨ sgrp d.site = 2 ∨ sgrp d.site = 3 ∨
    sgrp d.site = 4 ∨ sgrp d.site = 5 ∨ sgrp d.site = 6) with h | h | h | h | h | h | h
  · exact absurd hb (nb0 hn h)
  · exact absurd hb (nb1 hn h)
  · exact absurd hb (nb2 hn h)
  · exact absurd hb (nb3 hn h)
  rotate_left
  · exact absurd hb (nb5 hn h)
  · exact absurd hb (nb6 hn h)
  obtain ⟨site, v⟩ := d
  obtain ⟨pc, k⟩ := e
  cases site <;> simp only [sgrp] at h <;> (try omega) <;> simp only [Mma.succ] at hn
  · split at hn
    · simp only [Option.some.injEq] at hn; subst hn
      exact .inl ⟨_, rfl, _, _, _, rfl, rfl⟩
    · cases hn
  · simp only [Option.some.injEq] at hn; subst hn
    exact .inr (.inl ⟨_, _, rfl, rfl⟩)
  · split at hn
    · simp only [Option.some.injEq] at hn; subst hn
      exact .inr (.inr (.inl ⟨_, rfl, _, _, _, rfl, rfl⟩))
    · cases hn
  · simp only [Option.some.injEq] at hn; subst hn
    exact .inr (.inr (.inr (.inl ⟨_, _, rfl, rfl⟩)))
  · split at hn
    · simp only [Option.some.injEq] at hn; subst hn
      refine .inr (.inr (.inr (.inr ⟨_, _, rfl, _, _, _, _, _, rfl, ?_⟩)))
      split <;> rfl
    · cases hn

/-- **The state before a block state** is a pipeline state whose successor along the event is
the block state. -/
theorem prev_pipe {g k : Nat} (hk : k < (X.tr g).length) {d' : Mma.D}
    (hσ : Frame.stateAt (ctl p L) X g (k + 1) = some (some (.inr ⟨.mma, .inr ⟨(), d'⟩⟩)))
    (hb : Blk d'.site) :
    ∃ d e, Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧
      X.get (g, k) = some e ∧ Mma.succ p L g d e = some (some d') := by
  rcases step_of hσ with ⟨hl, -⟩ | ⟨σ, e, hσ0, he, hn⟩
  · omega
  rcases σ with s | ⟨i, d0⟩
  · obtain ⟨s', -, -, hd⟩ := br_next_inl_inr hn
    cases hd
  · obtain ⟨rfl, hn'⟩ := br_next_inr_some hn
    rcases d0 with s0 | ⟨u, d0⟩
    · exfalso
      change ((Mma.S p L g).next s0 e).map _ = _ at hn'
      cases s0 <;> simp only [Mma.S, Option.map_some, Option.map_none, reduceCtorEq,
          Option.some.injEq] at hn' <;> (try split at hn') <;>
        simp [SiteMachine.enter, Mma.Start.exit] at hn' <;> subst hn' <;> simp [Blk] at hb
    · change (Mma.succ p L g d0 e).map _ = _ at hn'
      rcases hx : Mma.succ p L g d0 e with _ | _ | d1 <;> rw [hx] at hn' <;>
        simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at hn'
      cases hn'
      exact ⟨d0, e, hσ0, he, hx⟩

/-! ## The readings `Tm.Qk` / `Tm.Pv` of an MMA are unique -/

section Uniq

open Iface

theorem kDesc_inj {a a' : Nat} (h : Tm.kDesc a = Tm.kDesc a') : a = a' := by
  simp only [Tm.kDesc, TcShared.Descriptor.mk.injEq] at h
  exact h.1

theorem qk_uniq {g k st u st' u' : Nat} {j j' : Fin 8} (h : Tm.Qk L X g k st u j)
    (h' : Tm.Qk L X g k st' u' j') : st = st' ∧ u = u' ∧ j = j' := by
  obtain ⟨pc, da, db, he⟩ := h.issue
  obtain ⟨pc', da', db', he'⟩ := h'.issue
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
  obtain ⟨-, hst, hs, -⟩ := he'
  have hst' : st = st' := by omega
  subst hst'
  have h1 := (h.descs ⟨pc, he⟩).1
  have h2 := (h'.descs ⟨pc, he⟩).1
  rw [h1] at h2
  have h3 := kDesc_inj h2
  have hj : j.val = j'.val := by omega
  exact ⟨rfl, h.com.symm.trans h'.com, Fin.ext hj⟩

theorem pv_uniq {g k st u st' u' : Nat} {j j' : Fin 8} (h : Tm.Pv L X g k st u j)
    (h' : Tm.Pv L X g k st' u' j') : st = st' ∧ u = u' ∧ j = j' := by
  obtain ⟨pc, db, he⟩ := h.issue
  obtain ⟨pc', db', he'⟩ := h'.issue
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq,
    TcMma.OperandSpec.mk.injEq] at he'
  obtain ⟨-, hst, ⟨-, -, -, -, -, ha, -⟩, -⟩ := he'
  have hst' : st = st' := by omega
  subst hst'
  have hj : j.val = j'.val := by omega
  have hc := h.com.symm.trans h'.com
  exact ⟨rfl, by omega, Fin.ext hj⟩

theorem qk_pv {g k st u st' u' : Nat} {j j' : Fin 8} (h : Tm.Qk L X g k st u j)
    (h' : Tm.Pv L X g k st' u' j') : False := by
  obtain ⟨pc, da, db, he⟩ := h.issue
  obtain ⟨pc', db', he'⟩ := h'.issue
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq,
    TcMma.OperandSpec.mk.injEq] at he'
  exact absurd he'.2.2.1.1 (by decide)

end Uniq

/-! ## States and events along a lane -/

section Lane

open Iface

variable (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
include hp hX

/-- The event at a pipeline state, not undefined behaviour, has its site's shape. -/
theorem ev_of {g k : Nat} {d : Mma.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    {e : Event} (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) : Mma.Ev p L g d e := by
  obtain ⟨t, ins, o, hat, -, hc, hf⟩ := fires hp hX he hub hσ
  exact Mma.shape hp hat hc hf

omit hp hX in
/-- No pipeline state is the thread's first. -/
theorem pipe_pos {g k : Nat} {d : Mma.D}
    (hσ : Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩))) : 0 < k := by
  rcases k with _ | k
  · rw [stateAt_zero_br] at hσ; simp at hσ
  · omega

omit hp hX in
/-- **A QK block backwards**: before QK step `j` of block `b` come its steps `j - n`. -/
theorem qk_chain {g i : Nat} {b : Fin 4} {j : Fin 8} {d : Mma.D}
    (hi : i < (X.tr g).length)
    (hσ : Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hs : d.site = .qk b j) :
    ∀ n (hn : n ≤ j.val), n ≤ i ∧ ∃ d0 : Mma.D,
      Frame.stateAt (ctl p L) X g (i - n) = some (some (.inr ⟨.mma, .inr ⟨(), d0⟩⟩)) ∧
      d0.site = .qk b ⟨j.val - n, by omega⟩ := by
  intro n
  induction n with
  | zero => intro _; exact ⟨Nat.zero_le _, d, hσ, by rw [hs]; rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨-, d0, hσ0, hs0⟩ := ih (by omega)
    have hpos := pipe_pos hσ0
    obtain ⟨i', hi'⟩ : ∃ i', i - n = i' + 1 := ⟨i - n - 1, by omega⟩
    rw [hi'] at hσ0
    obtain ⟨d1, e1, hσ1, -, hn1⟩ := prev_pipe (by omega) hσ0 (by rw [hs0]; simp [Blk])
    refine ⟨by omega, d1, by rw [show i - (n + 1) = i' by omega]; exact hσ1, ?_⟩
    have hb : Blk d0.site := by rw [hs0]; simp [Blk]
    rcases succ_blk hn1 hb with ⟨b', h1, mk, inst, ld, -, h2⟩ | ⟨b', j', h1, h2⟩ |
        ⟨b', h1, mk, inst, ld, -, h2⟩ | ⟨b', j', h1, h2⟩ | ⟨b', ld, h1, l, q, ok, acq, sc, -, h2⟩
    · rw [hs0] at h2
      split at h2
      · simp only [Mma.Site.qk.injEq] at h2
        obtain ⟨-, h3⟩ := h2
        have := congrArg Fin.val h3
        simp at this; omega
      · fin_cases b' <;> simp [Mma.qkDone] at h2
    · rw [hs0] at h2
      split at h2
      · fin_cases b' <;> simp [Mma.qkDone] at h2
      · simp only [Mma.Site.qk.injEq] at h2
        obtain ⟨rfl, h3⟩ := h2
        have := congrArg Fin.val h3
        rw [h1]
        congr 1
        apply Fin.ext
        simp [Fin.val_add] at this ⊢
        omega
    · rw [hs0] at h2; split at h2 <;> simp at h2
    · rw [hs0] at h2; split at h2
      · simp at h2
      · split at h2
        · fin_cases b' <;> simp [Mma.pvDone] at h2
        · simp at h2
    · rw [hs0] at h2; split at h2
      · split at h2
        · simp at h2
        · fin_cases b' <;> simp [Mma.pvDone] at h2
      · simp at h2

omit hp hX in
theorem commitsTo_false {l : Loc} {e : Event} (h : ∀ s, e.kind ≠ .tc (.commit s)) :
    commitsTo l e = false := by
  obtain ⟨pc, kd⟩ := e
  unfold commitsTo
  split
  · rename_i s hs; exact absurd hs (h s)
  · rfl

omit hp hX in
/-- Not a commit: an MMA. -/
theorem qk_ev_nc {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e) {b : Fin 4}
    {j : Fin 8} (hs : d.site = .qk b j) (hub : ∀ f, e.kind ≠ .ub f) :
    ∀ sp, e.kind ≠ .tc (.commit sp) := by
  intro sp h
  simp only [Mma.Ev, hs] at hev
  rcases hev with ⟨a, s, acc, ms, h'⟩ | ⟨f, h'⟩
  · rw [h] at h'; cases h'
  · exact hub f h'

/-- **The QK block before an S-full commit**: the commit at `k` follows the election at `k - 1`
and the eight QK steps of a block of its stage at `k - 9 … k - 2`; no commit is among them. -/
theorem sfull_block (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k st : Nat}
    {e : Event} {sp : TcCommit.Spec} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hk : e.kind = .tc (.commit sp)) (hst2 : st < 2)
    (hmb : sp.mbar = Tm.sFull L (g / L.block) st) :
    IsMma L g ∧ 9 ≤ k ∧ (∃ pc mk inst ld, X.get (g, k - 1) = some ⟨pc, .elect mk inst ld⟩) ∧
      (∃ b : Fin 4, b.val % 2 = st ∧ ∀ n (hn : n ≤ 7), ∃ d0 : Mma.D,
        Frame.stateAt (ctl p L) X g (k - 2 - n) = some (some (.inr ⟨.mma, .inr ⟨(), d0⟩⟩)) ∧
        d0.site = .qk b ⟨7 - n, by omega⟩) ∧
      ∀ i e', k - 9 ≤ i → i < k → X.get (g, i) = some e' → ∀ s, e'.kind ≠ .tc (.commit s) := by
  obtain ⟨hm, d, c, r, hσ, hs, -, hloc⟩ := commit_full hp hX ht hring hg he hk
  have hko : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have ho : Mma.cmO r c = 80 + 8 * st := by
    rw [hloc] at hmb; exact TraceMma.bl_inj.mp hmb
  have hc : c = 0 ∨ c = 1 ∨ c = 3 ∨ c = 5 := by
    fin_cases c <;> simp [Mma.cmO] at ho ⊢ <;> omega
  obtain ⟨j, rfl, d0, hs0, hσ0, pcw, mkw, instw, hew⟩ := prev_cm hko hσ hs
  have hno := noUb_of_get hX he
  have hpos := pipe_pos hσ0
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hb0 : Blk d0.site := by rw [hs0]; rcases hc with rfl | rfl | rfl | rfl <;> simp [Blk]
  obtain ⟨d1, e1, hσ1, he1, hn1⟩ := prev_pipe (by omega) hσ0 hb0
  have hev0 := ev_of hp hX hσ0 hew (hno _ (by omega) _ hew)
  have hmk0 := ev_elect_mask hev0 rfl
  subst hmk0
  have hq : ∃ b : Fin 4, d1.site = .qk b 7 ∧ Mma.qkDone b = .ce c := by
    rcases succ_blk hn1 hb0 with ⟨b', h1, mk, inst, ld, hk1, h2⟩ | ⟨b', j'', h1, h2⟩ |
        ⟨b', h1, mk, inst, ld, -, h2⟩ | ⟨b', j'', h1, h2⟩ | ⟨b', ld, h1, l, q, ok, acq, sc, -, h2⟩
    · exfalso
      rw [hs0] at h2
      split at h2
      · simp at h2
      · rename_i hne
        have hev1 := ev_of hp hX hσ1 he1 (hno _ (by omega) _ he1)
        have hmk := ev_elect_mask hev1 hk1
        subst hmk
        obtain ⟨pc1, kd1⟩ := e1
        simp only at hk1
        subst hk1
        exact hne (elect_same hX hg hew he1)
    · rw [hs0] at h2
      split at h2
      · rename_i h7
        refine ⟨b', ?_, h2.symm⟩
        rw [h1]; congr; exact Fin.ext h7
      · simp at h2
    · rw [hs0] at h2; split at h2 <;> simp at h2
    · rw [hs0] at h2; split at h2
      · simp at h2
      · split at h2
        · exfalso; rcases hc with rfl | rfl | rfl | rfl <;> fin_cases b' <;>
            simp [Mma.pvDone] at h2
        · simp at h2
    · rw [hs0] at h2; split at h2
      · split at h2
        · simp at h2
        · exfalso; rcases hc with rfl | rfl | rfl | rfl <;> fin_cases b' <;>
            simp [Mma.pvDone] at h2
      · simp at h2
  obtain ⟨b, hb7, hqd⟩ := hq
  have hst : b.val % 2 = st := by
    rcases hc with rfl | rfl | rfl | rfl <;> fin_cases b <;>
      simp [Mma.qkDone, Mma.cmO] at hqd ho ⊢ <;> omega
  have hch := qk_chain (by omega) hσ1 hb7
  have h9 := (hch 7 (by decide)).1
  refine ⟨hm, by omega, ⟨pcw, _, instw, _,
    by simpa using hew⟩, ⟨b, hst, fun n hn => ?_⟩, ?_⟩
  · obtain ⟨-, d2, hσ2, hs2⟩ := hch n hn
    exact ⟨d2, by simpa using hσ2, hs2⟩
  · intro i e' hi1 hi2 hi s hs'
    rcases Nat.lt_or_ge i (j' + 1) with hlt | hge
    · obtain ⟨-, d2, hσ2, hs2⟩ := hch (j' - i) (by omega)
      rw [show j' - (j' - i) = i by omega] at hσ2
      have hev := ev_of hp hX hσ2 hi (hno _ (by omega) _ hi)
      exact qk_ev_nc hev hs2 (hno _ (by omega) _ hi) s hs'
    · obtain rfl : i = j' + 1 := by omega
      rw [hew] at hi
      obtain rfl := Option.some.inj hi
      cases hs'

/-- The QK step `j` of the block before an S-full commit, with the commit's count. -/
theorem sfull_qk (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) (hrecv : MmaRecv L X)
    {g k st : Nat} {e : Event} {sp : TcCommit.Spec} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hk : e.kind = .tc (.commit sp)) (hst2 : st < 2)
    (hmb : sp.mbar = Tm.sFull L (g / L.block) st) (j : Fin 8) :
    9 ≤ k ∧ Tm.Qk L X g (k - 9 + j.val) st (Tm.sCommits L X g st k) j := by
  obtain ⟨hm, h9, -, ⟨b, hb, hch⟩, hnc⟩ := sfull_block hp hX ht hring hg he hk hst2 hmb
  refine ⟨h9, ?_⟩
  obtain ⟨d0, hσ0, hs0⟩ := hch (7 - j.val) (by omega)
  have hi : k - 2 - (7 - j.val) = k - 9 + j.val := by omega
  rw [hi] at hσ0
  have hko : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨e0, he0⟩ := get_of_lt (X := X) (show k - 9 + j.val < (X.tr g).length by omega)
  have hub := noUb_of_get hX he _ (by omega) _ he0
  have hj : (⟨7 - (7 - j.val), by omega⟩ : Fin 8) = j := Fin.ext (by simp; omega)
  rw [hj] at hs0
  obtain ⟨r, -, hQ⟩ := qk_at hp hX ht hrecv hg hm hσ0 he0 hub hs0
  rw [hb] at hQ
  have hc : Tm.sCommits L X g st k = Tm.sCommits L X g st (k - 9 + j.val) := by
    unfold Tm.sCommits
    exact Tm.countP_take_eq (by omega) hko.le fun i e' h1 h2 hi' =>
      commitsTo_false fun s' => hnc i _ (by omega) h2 hi' s'
  rw [hc, hQ.com]
  exact hQ

/-- **`MmaFacts.s_commit`.** -/
theorem mma_s_commit (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X)
    (hrecv : MmaRecv L X) :
    ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
      e.kind = .tc (.commit sp) → sp.mbar = (Mb.sFull st).loc L (cta L g) →
      ∀ j : Fin 8, ∃ i < k, Tm.Qk L X g i st.val (commits L X g k (.sFull st)) j := by
  intro g k e sp st hg he hk hmb j
  obtain ⟨h9, hQ⟩ := sfull_qk hp hX ht hring hrecv hg he hk st.isLt hmb j
  exact ⟨_, by omega, hQ⟩

/-- **`MmaFacts.qk_commit`.** -/
theorem mma_qk_commit (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X)
    (hrecv : MmaRecv L X) :
    ∀ {g k st : Nat} {s : TcCommit.Spec}, st < 2 → X.Commit (g, k) s →
      s.mbar = Tm.sFull L (g / L.block) st →
      ∃ i, k = i + 2 ∧ Tm.Qk L X g i st (Tm.sCommits L X g st k) 7 ∧
        ∃ pc mk inst ld, X.get (g, i + 1) = some ⟨pc, .elect mk inst ld⟩ := by
  intro g k st s hst ⟨pc, he⟩ hmb
  have hg := Frame.lt_of_get hX he
  obtain ⟨h9, hQ⟩ := sfull_qk hp hX ht hring hrecv hg he rfl hst hmb 7
  obtain ⟨-, -, ⟨pc', mk, inst, ld, hel⟩, -⟩ := sfull_block hp hX ht hring hg he rfl hst hmb
  refine ⟨k - 2, by omega, by simpa [show k - 9 + 7 = k - 2 by omega] using hQ, pc', mk, inst,
    ld, by rw [show k - 2 + 1 = k - 1 by omega]; exact hel⟩

/-- **The state of an MMA**: a QK or PV state. -/
theorem mma_state (ht : Frame.Tracked (ctl p L) X) {g k : Nat} (hg : g < L.threads)
    (hm : IsMma L g) {e : Event} (he : X.get (g, k) = some e) (hk : isMmaEv e = true) :
    ∃ d : Mma.D, Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧
      ((∃ b j, d.site = .qk b j) ∨ ∃ b j, d.site = .pv b j) := by
  obtain ⟨hst, hk', hub⟩ := mmaEv_kind hk
  have hq := in_mma hp hX ht hg hm he hub hk'
  obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hq he hub hst
  exact ⟨d, hσ, ev_mma_site hev hk⟩

/-- **The state of a QK MMA** is the QK state of its step, in a block of its stage. -/
theorem qk_site (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X) {g k st u : Nat}
    {j : Fin 8} (hm : IsMma L g) (h : Tm.Qk L X g k st u j) :
    ∃ d : Mma.D, ∃ b : Fin 4,
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧
      d.site = .qk b j ∧ b.val % 2 = st := by
  obtain ⟨pc, da, db, he⟩ := h.issue
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ, ⟨b, j', hs⟩ | ⟨b, j', hs⟩⟩ := mma_state hp hX ht hg hm he rfl
  · obtain ⟨r, -, hQ⟩ := qk_at hp hX ht hrecv hg hm hσ he (fun f h => by cases h) hs
    obtain ⟨rfl, -, rfl⟩ := qk_uniq h hQ
    exact ⟨d, b, hσ, hs, rfl⟩
  · obtain ⟨r, -, hP⟩ := pv_at hp hX ht hrecv hg hm hσ he (fun f h => by cases h) hs
    exact (qk_pv h hP).elim

/-- **The state of a PV MMA** is the PV state of its step, in a block of its stage, with its
tile as the round. -/
theorem pv_site (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X) {g k st u : Nat}
    {j : Fin 8} (hm : IsMma L g) (h : Tm.Pv L X g k st u j) :
    ∃ d : Mma.D, ∃ b : Fin 4,
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧
      d.site = .pv b j ∧ b.val % 2 = st ∧
      TraceMma.RQ p L g d.site d.v (fun c => ((X.tr g).take k).countP (Mma.cls L g c)) u
        true := by
  obtain ⟨pc, db, he⟩ := h.issue
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ, ⟨b, j', hs⟩ | ⟨b, j', hs⟩⟩ := mma_state hp hX ht hg hm he rfl
  · obtain ⟨r, -, hQ⟩ := qk_at hp hX ht hrecv hg hm hσ he (fun f h => by cases h) hs
    exact (qk_pv hQ h).elim
  · obtain ⟨r, hR, hP⟩ := pv_at hp hX ht hrecv hg hm hσ he (fun f h => by cases h) hs
    obtain ⟨rfl, rfl, rfl⟩ := pv_uniq h hP
    exact ⟨d, b, hσ, hs, rfl, hR⟩

omit hp hX in
theorem sCommits_mma {g k st : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hk : ∀ s, e.kind ≠ .tc (.commit s)) :
    Tm.sCommits L X g st (k + 1) = Tm.sCommits L X g st k := by
  unfold Tm.sCommits
  rw [countP_succ he, commitsTo_false hk]
  rfl

/-- **`MmaFacts.qk_prev`.** -/
theorem mma_qk_prev (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X)
    (hrole : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) :
    ∀ {g k st u : Nat} {j : Fin 8}, Tm.Qk L X g k st u j → j ≠ 0 →
      ∃ i, k = i + 1 ∧ ∃ j' : Fin 8, j'.val + 1 = j.val ∧ Tm.Qk L X g i st u j' := by
  intro g k st u j h hj
  obtain ⟨pc, da, db, he⟩ := h.issue
  have hg := Frame.lt_of_get hX he
  have hm := hrole hg he rfl
  obtain ⟨d, b, hσ, hs, hb⟩ := qk_site hp hX ht hrecv hm h
  have hko : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hj1 : 1 ≤ j.val := by
    rcases Nat.eq_zero_or_pos j.val with h0 | h0
    · exact absurd (Fin.ext h0) hj
    · exact h0
  obtain ⟨hk1, d1, hσ1, hs1⟩ := qk_chain hko hσ hs 1 hj1
  obtain ⟨e1, he1⟩ := get_of_lt (X := X) (show k - 1 < (X.tr g).length by omega)
  have hub := noUb_of_get hX he _ (by omega) _ he1
  obtain ⟨r, -, hQ⟩ := qk_at hp hX ht hrecv hg hm hσ1 he1 hub hs1
  have hev := ev_of hp hX hσ1 he1 hub
  have hc := sCommits_mma (L := L) (st := st) he1 (qk_ev_nc hev hs1 hub)
  rw [show k - 1 + 1 = k by omega] at hc
  rw [hb] at hQ
  refine ⟨k - 1, by omega, ⟨j.val - 1, by omega⟩, show j.val - 1 + 1 = j.val by omega, ?_⟩
  have hu : (if b.val < 2 then 0 else r + 1) = u := by
    rw [← hQ.com, ← hc, h.com]
  rw [← hu]
  exact hQ

omit hp hX in
theorem writeCell_congr {s s' : TcMma.OperandSpec} (h1 : s.descriptor = s'.descriptor)
    (h2 : s.lowCta = s'.lowCta) (h3 : s.highCta = s'.highCta) (d : Nat) (mask : List Nat)
    (row col : Nat) : TcMma.writeCell s d mask row col = TcMma.writeCell s' d mask row col := by
  obtain ⟨D, a, b, lc, hc, at', co⟩ := s
  obtain ⟨D', a', b', lc', hc', at'', co'⟩ := s'
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

omit hp hX in
/-- The cells of an MMA of the MMA lane, at its stage's result columns. -/
theorem cell_col {g i d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {cell : TcMma.Cell} (he : X.MmaIssue (g, i) d s acc mask) (hc : X.MmaCell (g, i) cell)
    (hs : Tm.Spec128 s (g / L.block)) (hm : mask = [0, 0, 0, 0]) (hd : d + 128 ≤ 512) :
    d ≤ cell.column ∧ cell.column < d + 128 := by
  obtain ⟨d', s', acc', mask', row, col, ⟨pc', he'⟩, hw⟩ := hc
  obtain ⟨pc, he⟩ := he
  rw [he] at he'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := he'
  rw [hm, Tm.writeCell_zero hs hd] at hw
  obtain ⟨-, hcol, rfl⟩ := Tm.resultCell_128_iff hs hd hw
  simp only
  omega

/-- **`MmaFacts.qk_acc`.** -/
theorem mma_qk_acc (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X)
    (hrole : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) :
    ∀ {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {mask : List Nat}
      {cell : TcMma.Cell} {st : Nat}, st < 2 → X.MmaIssue i d s true mask → X.MmaCell i cell →
      Tm.InS st cell →
      ∃ k < i.2, X.MmaCell (i.1, k) cell ∧
        Tm.sCommits L X i.1 st k = Tm.sCommits L X i.1 st i.2 := by
  intro ⟨g, i⟩ d s mask cell st hst hI hc hS
  obtain ⟨pc, he⟩ := hI
  have hg := Frame.lt_of_get hX he
  have hm := hrole hg he rfl
  obtain ⟨dd, hσ, ⟨b, j, hs⟩ | ⟨b, j, hs⟩⟩ := mma_state hp hX ht hg hm he rfl
  · obtain ⟨r, -, hQ⟩ := qk_at hp hX ht hrecv hg hm hσ he (fun f h => by cases h) hs
    obtain ⟨pc0, da, db, he0⟩ := hQ.issue
    rw [he] at he0
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he0
    obtain ⟨-, rfl, rfl, hacc, rfl⟩ := he0
    have hj : j ≠ 0 := by
      rintro rfl
      simp at hacc
    obtain ⟨i', rfl, j', -, hQ'⟩ := mma_qk_prev hp hX ht hrecv hrole hQ hj
    obtain ⟨pc1, da', db', he1⟩ := hQ'.issue
    refine ⟨i', by simp, ?_, (sCommits_mma he1 (fun s h => by cases h)).symm⟩
    obtain ⟨d', s', acc', mask', row, col, ⟨pc', he'⟩, hw⟩ := hc
    rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    obtain ⟨-, rfl, rfl, -, rfl⟩ := he'
    exact ⟨_, _, _, _, row, col, ⟨pc1, he1⟩, (writeCell_congr rfl rfl rfl _ _ _ _).trans hw⟩
  · exfalso
    obtain ⟨r, -, hP⟩ := pv_at hp hX ht hrecv hg hm hσ he (fun f h => by cases h) hs
    obtain ⟨pc0, db, he0⟩ := hP.issue
    rw [he] at he0
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he0
    obtain ⟨-, rfl, rfl, -, rfl⟩ := he0
    have hb2 : b.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have hcol := cell_col ⟨pc, he⟩ hc ⟨.inr rfl, rfl, rfl⟩ rfl (by omega)
    unfold Tm.InS at hS
    omega

/-! ### The PV blocks -/

omit hp hX in
private theorem pvDone_ne_mw (b b' : Fin 4) (l : Bool) : Mma.pvDone b ≠ .mw b' l := by
  fin_cases b <;> simp [Mma.pvDone]

omit hp hX in
private theorem pvDone_ne_pv (b b' : Fin 4) (j : Fin 8) : Mma.pvDone b ≠ .pv b' j := by
  fin_cases b <;> simp [Mma.pvDone]

omit hp hX in
private theorem qkDone_ne_mw (b b' : Fin 4) (l : Bool) : Mma.qkDone b ≠ .mw b' l := by
  fin_cases b <;> simp [Mma.qkDone]

omit hp hX in
private theorem qkDone_ne_pv (b b' : Fin 4) (j : Fin 8) : Mma.qkDone b ≠ .pv b' j := by
  fin_cases b <;> simp [Mma.qkDone]

omit hp hX in
/-- **The predecessors of a PV state**: the won election `ep b` (step 0), the poll `mw b true`
(step 6), or the step before. -/
theorem pred_pv {g : Nat} {d d' : Mma.D} {e : Event} (hn : Mma.succ p L g d e = some (some d'))
    {b : Fin 4} {j : Fin 8} (hs : d'.site = .pv b j) :
    (j.val = 0 ∧ d.site = .ep b ∧ ∃ mk inst, e.kind = .elect mk inst (laneOf L g)) ∨
    (j.val = 6 ∧ d.site = .mw b true ∧ ∃ l q acq sc, e.kind = .wait l q true acq sc) ∨
    (j.val ≠ 0 ∧ j.val ≠ 6 ∧ ∃ j0 : Fin 8, j0.val + 1 = j.val ∧ d.site = .pv b j0) := by
  have hb : Blk d'.site := by rw [hs]; simp [Blk]
  rcases succ_blk hn hb with ⟨b', h1, mk, inst, ld, hk1, h2⟩ | ⟨b', j', h1, h2⟩ |
      ⟨b', h1, mk, inst, ld, hk1, h2⟩ | ⟨b', j', h1, h2⟩ | ⟨b', ld, h1, l, q, ok, acq, sc, hk1, h2⟩
  · rw [hs] at h2; split at h2
    · simp at h2
    · exact absurd h2.symm (qkDone_ne_pv _ _ _)
  · rw [hs] at h2; split at h2
    · exact absurd h2.symm (qkDone_ne_pv _ _ _)
    · simp at h2
  · rw [hs] at h2; split at h2
    · rename_i hl
      simp only [Mma.Site.pv.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact .inl ⟨rfl, h1, mk, inst, by rw [hk1, hl]⟩
    · simp at h2
  · rw [hs] at h2; split at h2
    · simp at h2
    · split at h2
      · exact absurd h2.symm (pvDone_ne_pv _ _ _)
      · rename_i h5 h7
        simp only [Mma.Site.pv.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        have : (j' + 1).val = j'.val + 1 := by
          have := j'.isLt
          simp only [Fin.val_add, Fin.val_one]
          omega
        refine .inr (.inr ⟨by omega, by omega, j', this.symm, h1⟩)
  · rw [hs] at h2; split at h2
    · rename_i hok
      subst hok
      split at h2
      · rename_i hld
        subst hld
        simp only [Mma.Site.pv.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact .inr (.inl ⟨rfl, h1, l, q, acq, sc, hk1⟩)
      · exact absurd h2.symm (pvDone_ne_pv _ _ _)
    · simp at h2

omit hp hX in
/-- **The poll `mw b true` backwards**: it is entered from PV step 5 of its block, then only
re-entered. -/
theorem mw_back {g : Nat} {b : Fin 4} :
    ∀ n (d : Mma.D), n ≤ (X.tr g).length →
      Frame.stateAt (ctl p L) X g n = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) →
      d.site = .mw b true →
      ∃ i < n, (∃ d0 : Mma.D,
        Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨.mma, .inr ⟨(), d0⟩⟩)) ∧
        d0.site = .pv b 5) ∧
        ∀ i', i < i' → i' ≤ n → ∃ d1 : Mma.D,
          Frame.stateAt (ctl p L) X g i' = some (some (.inr ⟨.mma, .inr ⟨(), d1⟩⟩)) ∧
          d1.site = .mw b true := by
  intro n
  induction n with
  | zero => intro d _ hσ _; exact absurd (pipe_pos hσ) (by omega)
  | succ n ih =>
    intro d hn hσ hs
    have hb : Blk d.site := by rw [hs]; simp [Blk]
    obtain ⟨d1, e1, hσ1, -, hn1⟩ := prev_pipe (by omega) hσ hb
    rcases succ_blk hn1 hb with ⟨b', h1, mk, inst, ld, -, h2⟩ | ⟨b', j', h1, h2⟩ |
        ⟨b', h1, mk, inst, ld, -, h2⟩ | ⟨b', j', h1, h2⟩ |
        ⟨b', ld, h1, l, q, ok, acq, sc, -, h2⟩
    · rw [hs] at h2; split at h2
      · simp at h2
      · exact absurd h2.symm (qkDone_ne_mw _ _ _)
    · rw [hs] at h2; split at h2
      · exact absurd h2.symm (qkDone_ne_mw _ _ _)
      · simp at h2
    · rw [hs] at h2; split at h2 <;> simp at h2
    · rw [hs] at h2; split at h2
      · rename_i h5
        simp only [Mma.Site.mw.injEq, and_true] at h2
        subst h2
        refine ⟨n, by omega, ⟨d1, hσ1, by rw [h1]; congr; exact Fin.ext h5⟩, fun i' h1' h2' => ?_⟩
        obtain rfl : i' = n + 1 := by omega
        exact ⟨d, hσ, hs⟩
      · split at h2
        · exact absurd h2.symm (pvDone_ne_mw _ _ _)
        · simp at h2
    · rw [hs] at h2; split at h2
      · split at h2
        · simp at h2
        · exact absurd h2.symm (pvDone_ne_mw _ _ _)
      · simp only [Mma.Site.mw.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨i, hi, h0, hmid⟩ := ih d1 (by omega) hσ1 h1
        refine ⟨i, by omega, h0, fun i' h1' h2' => ?_⟩
        rcases Nat.lt_or_ge i' (n + 1) with hlt | hge
        · exact hmid i' h1' (by omega)
        · obtain rfl : i' = n + 1 := by omega
          exact ⟨d, hσ, hs⟩

omit hp hX in
/-- The event at a non-commit site is no commit. -/
theorem ev_nc {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e)
    (hs : ∀ c, d.site ≠ .cm c) : ∀ sp, e.kind ≠ .tc (.commit sp) := by
  intro sp h
  obtain ⟨c, hc⟩ := ev_commit hev h
  exact hs c hc

/-- No commit between two events whose states (and events) are at non-commit sites. -/
theorem sCommits_eq {g a b st : Nat} (hab : a ≤ b) (hb : b ≤ (X.tr g).length)
    (hno : NoUb X g b)
    (hS : ∀ i, a ≤ i → i < b → ∃ d : Mma.D,
      Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧
      ∀ c, d.site ≠ .cm c) :
    Tm.sCommits L X g st b = Tm.sCommits L X g st a := by
  unfold Tm.sCommits
  refine Tm.countP_take_eq hab hb fun i e h1 h2 he => commitsTo_false ?_
  obtain ⟨d, hσ, hs⟩ := hS i h1 h2
  exact ev_nc (ev_of hp hX hσ he (hno i h2 e he)) hs

/-- **`MmaFacts.pv_prev`.** -/
theorem mma_pv_prev (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X)
    (hrole : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) :
    ∀ {g k st u : Nat} {j : Fin 8}, Tm.Pv L X g k st u j →
      (j = 0 ∧ ∃ i pc mk inst ld, k = i + 1 ∧ X.get (g, i) = some ⟨pc, .elect mk inst ld⟩) ∨
        ∃ i j', i < k ∧ j'.val + 1 = j.val ∧ Tm.Pv L X g i st u j' ∧
          ∀ i', i < i' → i' < k →
            ∃ pc l q ok acq sc, X.get (g, i') = some ⟨pc, .wait l q ok acq sc⟩ := by
  intro g k st u j h
  obtain ⟨pc, db, he⟩ := h.issue
  have hg := Frame.lt_of_get hX he
  have hm := hrole hg he rfl
  obtain ⟨d, b, hσ, hs, hb, -⟩ := pv_site hp hX ht hrecv hm h
  have hko : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hpos := pipe_pos hσ
  have hno := noUb_of_get hX he
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbk : Blk d.site := by rw [hs]; simp [Blk]
  obtain ⟨d1, e1, hσ1, he1, hn1⟩ := prev_pipe (by omega) hσ hbk
  have nc_pv : ∀ (b' : Fin 4) (j' : Fin 8) (c : Fin 12), Mma.Site.pv b' j' ≠ .cm c := by
    intro b' j' c h'; cases h'
  rcases pred_pv hn1 hs with ⟨hj0, -, mk, inst, hk1⟩ | ⟨hj6, h1, -⟩ | ⟨-, -, j0, hj0, h1⟩
  · left
    refine ⟨Fin.ext hj0, k', e1.pc, mk, inst, laneOf L g, rfl, ?_⟩
    rw [he1]; obtain ⟨pc1, kd⟩ := e1; simp only at hk1; rw [hk1]
  · right
    obtain ⟨i, hi, ⟨d0, hσ0, hs0⟩, hmid⟩ := mw_back k' d1 (by omega) hσ1 h1
    obtain ⟨e0, he0⟩ := get_of_lt (X := X) (show i < (X.tr g).length by omega)
    obtain ⟨r, -, hP⟩ := pv_at hp hX ht hrecv hg hm hσ0 he0 (hno i (by omega) e0 he0) hs0
    have hc := sCommits_eq hp hX (st := b.val % 2) (show i ≤ k' + 1 by omega) hko.le hno
      fun i' h1' h2' => by
        rcases Nat.eq_or_lt_of_le h1' with rfl | hlt
        · exact ⟨d0, hσ0, by rw [hs0]; exact nc_pv _ _⟩
        · obtain ⟨d2, hσ2, hs2⟩ := hmid i' hlt (by omega)
          exact ⟨d2, hσ2, by rw [hs2]; intro c h'; cases h'⟩
    have hu : r = u := by
      have h1' := hP.com
      have h2' := h.com
      rw [← hb] at h2'
      omega
    subst hu
    refine ⟨i, ⟨5, by decide⟩, by omega, by simp; omega, by rw [← hb]; exact hP,
      fun i' h1' h2' => ?_⟩
    obtain ⟨d2, hσ2, hs2⟩ := hmid i' h1' (by omega)
    obtain ⟨e2, he2⟩ := get_of_lt (X := X) (show i' < (X.tr g).length by omega)
    have hub := hno i' h2' e2 he2
    have hev := ev_of hp hX hσ2 he2 hub
    simp only [Mma.Ev, hs2] at hev
    rcases hev with ⟨ok, hw⟩ | ⟨f, hf⟩
    · obtain ⟨pc2, kd⟩ := e2
      simp only at hw
      subst hw
      exact ⟨pc2, _, _, ok, true, .cta, he2⟩
    · exact absurd hf (hub f)
  · right
    obtain ⟨r, -, hP⟩ := pv_at hp hX ht hrecv hg hm hσ1 he1 (hno k' (by omega) e1 he1) h1
    have hev := ev_of hp hX hσ1 he1 (hno k' (by omega) e1 he1)
    have hc := sCommits_mma (L := L) (st := b.val % 2) he1 (ev_nc hev (by rw [h1]; exact nc_pv _ _))
    have hu : r = u := by
      have h1' := hP.com
      have h2' := h.com
      rw [← hb] at h2'
      omega
    subst hu
    exact ⟨k', j0, by omega, hj0, by rw [← hb]; exact hP, fun i' h1' h2' => by omega⟩

omit hp hX in
/-- The state after an event at a pipeline state is its successor. -/
theorem advance {g i : Nat} {d d' : Mma.D} {e : Event}
    (hσ : Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)))
    (hi : X.get (g, i) = some e) (hn : Mma.succ p L g d e = some (some d')) :
    Frame.stateAt (ctl p L) X g (i + 1) = some (some (.inr ⟨.mma, .inr ⟨(), d'⟩⟩)) := by
  rw [Frame.stateAt_succ hi, hσ]
  simp [SiteMachine.toMachine, ctl, SiteMachine.branch, roleCtl, Mma.M, Mma.code, hn]

/-- An MMA or a commit. -/
@[expose] def McEv (e : Event) : Prop :=
  (∃ d s acc mask, e.kind = .tc (.mma d s acc mask)) ∨ ∃ s, e.kind = .tc (.commit s)

/-- **The poll `mw b true` forwards**: before a later MMA or commit, the lane leaves it to PV
step 6 of its block. -/
theorem mw_fwd {g K : Nat} {eK : Event} (hK : X.get (g, K) = some eK) (hmc : McEv eK)
    {b : Fin 4} :
    ∀ c n (d : Mma.D), K = n + c →
      Frame.stateAt (ctl p L) X g n = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) →
      d.site = .mw b true →
      ∃ n', n < n' ∧ n' ≤ K ∧ (∃ d6 : Mma.D,
        Frame.stateAt (ctl p L) X g n' = some (some (.inr ⟨.mma, .inr ⟨(), d6⟩⟩)) ∧
        d6.site = .pv b 6) ∧
        ∀ i, n ≤ i → i < n' → ∃ d1 : Mma.D,
          Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨.mma, .inr ⟨(), d1⟩⟩)) ∧
          d1.site = .mw b true := by
  have hno := noUb_of_get hX hK
  have hKl : K < (X.tr g).length := (List.getElem?_eq_some_iff.mp hK).1
  intro c
  induction c with
  | zero =>
    intro n d hc hσ hs
    exfalso
    subst hc
    have hev := ev_of hp hX hσ hK (by
      intro f hf; rcases hmc with ⟨_, _, _, _, h⟩ | ⟨_, h⟩ <;> rw [h] at hf <;> cases hf)
    simp only [Mma.Ev, hs] at hev
    rcases hev with ⟨ok, hw⟩ | ⟨f, hf⟩ <;>
      rcases hmc with ⟨_, _, _, _, h⟩ | ⟨_, h⟩ <;> simp_all
  | succ c ih =>
    intro n d hc hσ hs
    obtain ⟨e, he⟩ := get_of_lt (X := X) (show n < (X.tr g).length by omega)
    have hub := hno n (by omega) e he
    have hev := ev_of hp hX hσ he hub
    simp only [Mma.Ev, hs] at hev
    rcases hev with ⟨ok, hw⟩ | ⟨f, hf⟩
    · have hn : Mma.succ p L g d e =
          some (some (if ok then { d with site := .pv b 6 } else d)) := by
        simp only [Mma.succ, hs, hw]
        cases ok <;> rfl
      have hσ' := advance hσ he hn
      cases ok
      · obtain ⟨n', h1, h2, h6, hmid⟩ := ih (n + 1) _ (by omega) hσ' hs
        refine ⟨n', by omega, h2, h6, fun i hi1 hi2 => ?_⟩
        rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
        · exact ⟨d, hσ, hs⟩
        · exact hmid i hlt hi2
      · refine ⟨n + 1, by omega, by omega, ⟨_, hσ', rfl⟩, fun i hi1 hi2 => ?_⟩
        obtain rfl : i = n := by omega
        exact ⟨d, hσ, hs⟩
    · exact absurd hf (hub f)

omit hp in
/-- An event up to an MMA or commit is no undefined behaviour. -/
theorem nub_le {g K x : Nat} {eK e : Event} (hK : X.get (g, K) = some eK) (hmc : McEv eK)
    (hx : x ≤ K) (he : X.get (g, x) = some e) : ∀ f, e.kind ≠ .ub f := by
  rcases Nat.lt_or_ge x K with hlt | hge
  · exact noUb_of_get hX hK x hlt e he
  · obtain rfl : x = K := by omega
    rw [hK] at he
    obtain rfl := Option.some.inj he
    intro f hf
    rcases hmc with ⟨_, _, _, _, h⟩ | ⟨_, h⟩ <;> rw [h] at hf <;> cases hf

/-- **`MmaFacts.pv_next`.** -/
theorem mma_pv_next (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X)
    (hrole : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) :
    ∀ {g i K pcK st u : Nat} {kK : TcKind} {j j' : Fin 8}, Tm.Pv L X g i st u j →
      j.val + 1 = j'.val → i < K → X.get (g, K) = some ⟨pcK, .tc kK⟩ →
      ((∃ d s acc mask, kK = .mma d s acc mask) ∨ ∃ s, kK = .commit s) →
      ∃ i', i < i' ∧ i' ≤ K ∧ Tm.Pv L X g i' st u j' := by
  intro g i K pcK st u kK j j' h hjj hiK hK hkK
  have hmc : McEv ⟨pcK, .tc kK⟩ := by
    rcases hkK with ⟨d, s, acc, mask, rfl⟩ | ⟨s, rfl⟩
    · exact .inl ⟨d, s, acc, mask, rfl⟩
    · exact .inr ⟨s, rfl⟩
  have hKl : K < (X.tr g).length := (List.getElem?_eq_some_iff.mp hK).1
  have hno := noUb_of_get hX hK
  obtain ⟨pc, db, he⟩ := h.issue
  have hg := Frame.lt_of_get hX he
  have hm := hrole hg he rfl
  obtain ⟨d, b, hσ, hs, hb, -⟩ := pv_site hp hX ht hrecv hm h
  have hj7 : j.val ≠ 7 := by have := j'.isLt; omega
  have hn : ∀ e', Mma.succ p L g d e' = some (some
      { d with
        site := if j.val = 5 then .mw b true else if j.val = 7 then Mma.pvDone b
          else .pv b (j + 1) }) := by
    intro e'; simp only [Mma.succ, hs]
  have hσ1 := advance hσ he (hn _)
  have nc_pv : ∀ (b' : Fin 4) (j' : Fin 8) (c : Fin 12), Mma.Site.pv b' j' ≠ .cm c := by
    intro b' j' c h'; cases h'
  by_cases h5 : j.val = 5
  · simp only [h5, ↓reduceIte] at hσ1
    obtain ⟨n', h1, h2, ⟨d6, hσ6, hs6⟩, hmid⟩ :=
      mw_fwd hp hX hK hmc (K - (i + 1)) (i + 1) _ (by omega) hσ1 rfl
    obtain ⟨e6, he6⟩ := get_of_lt (X := X) (show n' < (X.tr g).length by omega)
    have hub6 := nub_le hX hK hmc h2 he6
    obtain ⟨r, -, hP⟩ := pv_at hp hX ht hrecv hg hm hσ6 he6 hub6 hs6
    have hno' : NoUb X g n' := fun x hx e' he' => nub_le hX hK hmc (by omega) he'
    have hc := sCommits_eq hp hX (st := b.val % 2) (show i ≤ n' by omega) (by omega) hno'
      fun x h1' h2' => by
        rcases Nat.eq_or_lt_of_le h1' with rfl | hlt
        · exact ⟨d, hσ, by rw [hs]; exact nc_pv _ _⟩
        · obtain ⟨d2, hσ2, hs2⟩ := hmid x hlt h2'
          exact ⟨d2, hσ2, by rw [hs2]; intro c h'; cases h'⟩
    have hu : r = u := by
      have h1' := hP.com
      have h2' := h.com
      rw [← hb] at h2'
      omega
    subst hu
    have hj' : j' = 6 := Fin.ext (by simp; omega)
    subst hj'
    exact ⟨n', by omega, h2, by rw [← hb]; exact hP⟩
  · simp only [h5, hj7, ↓reduceIte] at hσ1
    obtain ⟨e1, he1⟩ := get_of_lt (X := X) (show i + 1 < (X.tr g).length by omega)
    have hub1 := nub_le hX hK hmc (show i + 1 ≤ K by omega) he1
    obtain ⟨r, -, hP⟩ := pv_at hp hX ht hrecv hg hm hσ1 he1 hub1 rfl
    have hc := sCommits_mma (L := L) (st := b.val % 2) he (fun s h' => by cases h')
    have hu : r = u := by
      have h1' := hP.com
      have h2' := h.com
      rw [← hb] at h2'
      omega
    subst hu
    have hj' : j + 1 = j' := Fin.ext (by
      have := j.isLt
      simp only [Fin.val_add, Fin.val_one]
      omega)
    subst hj'
    exact ⟨i + 1, by omega, by omega, by rw [← hb]; exact hP⟩

omit hp hX in
/-- The closed forms of the MMA count and the stage-0 Q-empty commits at a PV place. -/
private theorem pv_forms (b : Fin 4) (j : Fin 8) (r : Nat) :
    TraceMma.mmaAt (.pv b j) r = 8 * ([2, 4, 2, 3].getD b.val 0 + 4 * r) + j.val ∧
      Mma.commitAt (Mma.Site.pv b j).ord r 16 = (if b.val < 2 then 0 else 1) := by
  by_cases h5 : 5 < j.val <;> fin_cases b <;>
    simp [TraceMma.mmaAt, TraceMma.mmPl, TraceMma.jOff, Mma.Site.ord, Mma.commitAt, Mma.pq,
      h5] <;> omega

/-- **`MmaFacts.pv_order`.** -/
theorem mma_pv_order (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X)
    (hrole : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) :
    ∀ {g k k' st u : Nat} {j j' : Fin 8}, Tm.Pv L X g k st u j →
      Tm.Pv L X g k' st u j' → k < k' → j.val < j'.val := by
  intro g k k' st u j j' h h' hkk
  obtain ⟨pc, db, he⟩ := h.issue
  have hg := Frame.lt_of_get hX he
  have hm := hrole hg he rfl
  obtain ⟨d, b, -, hs, hb, hR⟩ := pv_site hp hX ht hrecv hm h
  obtain ⟨d', b', -, hs', hb', hR'⟩ := pv_site hp hX ht hrecv hm h'
  have hN := hR.2.2.2
  have hN' := hR'.2.2.2
  simp only [↓reduceIte, hs, hs'] at hN hN'
  have hC := hR.1.com 16
  have hC' := hR'.1.com 16
  simp only [↓reduceIte, hs, hs'] at hC hC'
  have hmono := countP_mono (X := X) (g := g) (Mma.cls L g .mma) (show k + 1 ≤ k' by omega)
  rw [countP_succ he] at hmono
  have hcm := countP_mono (X := X) (g := g) (Mma.cls L g (.commit (Mma.bl L g 16)))
    hkk.le
  have hone : Mma.cls L g .mma ⟨pc, .tc (.mma (256 + 128 * st) ⟨Tm.pvDsc, db, db, g / L.block,
      g / L.block, some (128 * st + 64 + 8 * j.val), {}⟩ (j.val != 0 || u != 0)
      [0, 0, 0, 0])⟩ = true := rfl
  rw [hone] at hmono
  obtain ⟨f1, c1⟩ := pv_forms b j u
  obtain ⟨f2, c2⟩ := pv_forms b' j' u
  rw [hN, f1] at hmono
  rw [hN', f2] at hmono
  rw [hC, c1, hC', c2] at hcm
  subst hb
  fin_cases b <;> fin_cases b' <;> simp at hb' hmono hcm ⊢ <;> omega

/-! ### The window between a P-full poll and its tile's first PV MMA -/

/-- The sites after the poll of tile `v`'s P-full object of stage `st` up to its first PV MMA. -/
@[expose] def winB (st : Nat) : Mma.Site → Bool
  | .sh k => if st = 0 then decide (k.val ∈ [3, 4, 5, 9, 10, 11])
      else decide (k.val ∈ [7, 8, 12, 13])
  | .ep b => decide (b.val % 2 = st)
  | .pv b j => decide (b.val % 2 = st ∧ j.val = 0)
  | _ => false

omit hp hX in
/-- **The window is left only through its first PV MMA or a lost election.** -/
theorem win_step {g st : Nat} {d d1 : Mma.D} {e : Event} (hst : st < 2)
    (hw : winB st d.site = true)
    (hn : Mma.succ p L g d e = some (some d1)) :
    winB st d1.site = true ∨ (∃ b : Fin 4, d.site = .pv b 0 ∧ b.val % 2 = st) ∨
      ∃ b mk inst ld, d.site = .ep b ∧ e.kind = .elect mk inst ld ∧ ld ≠ laneOf L g := by
  obtain ⟨site, v⟩ := d
  obtain ⟨pc, kd⟩ := e
  cases site <;> simp only [winB, Bool.false_eq_true] at hw
  case sh k =>
    left
    simp only [Mma.succ] at hn
    split at hn
    · simp only [Mma.word32] at hn
      split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        obtain rfl | rfl : st = 0 ∨ st = 1 := (by omega)
        all_goals (fin_cases k <;> simp_all [winB, Mma.shNext])
      · cases hn
    · cases hn
  case ep b =>
    cases kd <;> simp only [Mma.succ, reduceCtorEq] at hn
    rename_i mk inst ld
    simp only [Option.some.injEq] at hn
    subst hn
    by_cases hl : laneOf L g = ld
    · left; simpa [hl, winB] using hw
    · right; right; exact ⟨b, mk, inst, ld, rfl, rfl, fun h => hl h.symm⟩
  case pv b j =>
    right; left
    simp only [decide_eq_true_eq] at hw
    exact ⟨b, by rw [show j = 0 from Fin.ext hw.2], hw.1⟩

omit hp hX in
/-- A poll of stage `st`'s P-full object is at a poll site outside the window, into it. -/
theorem poll_win (hp : Pre p L m) {g st : Nat} {d d1 : Mma.D} {n : Mma.Cnt → Nat}
    (hst : st < 2) (hJ : TraceMma.RC p L g d.site d.v n) {e : Event}
    (hev : Mma.Ev p L g d e) {par : Nat} {acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait (Tm.pFull L (g / L.block) st) par true acq sc)
    (hn : Mma.succ p L g d e = some (some d1)) :
    winB st d.site = false ∧ winB st d1.site = true := by
  have hs := ev_wait hev hk
  obtain ⟨r, hloc, -⟩ := poll_atC hp hJ hs
  rcases TraceMma.ev_poll hs hev with ⟨ok', h⟩ | ⟨f, h⟩ <;> rw [hk] at h
  · simp only [Kind.wait.injEq] at h
    have hO : Mma.pollO r d.site = 96 + 8 * st :=
      TraceMma.bl_inj.mp (hloc.symm.trans h.1.symm)
    obtain ⟨site, v⟩ := d
    obtain ⟨pc, kd⟩ := e
    simp only at hk hO hs
    subst hk
    cases site <;> simp [Mma.isPoll] at hs
    case wt k =>
      simp only [Mma.succ, ↓reduceIte, Option.some.injEq] at hn
      subst hn
      clear h hloc hev hJ hs
      obtain rfl | rfl : st = 0 ∨ st = 1 := (by omega)
      all_goals (fin_cases k <;> simp [Mma.pollO] at hO <;> (try omega) <;>
        simp [winB, Mma.wtNext])
    case mw b ld =>
      fin_cases b <;> simp [Mma.pollO] at hO <;> omega
  · cases h

/-- The invariant of `pv_before`: each tile whose P-full object the lane has polled has had its
first PV MMA, but the last one, whose window the lane may still be in; or the lane loses its
elections. -/
@[expose] def PB (L : Launch) (X : Execution) (g st : Nat) (d : Mma.D) (n : Nat) : Prop :=
  NoUb X g n → ∀ v, v + 1 ≤ Tm.pPolls L X g st n →
    (∃ i < n, Tm.Pv L X g i st v 0) ∨ (v + 1 = Tm.pPolls L X g st n ∧ winB st d.site = true) ∨
      0 < ((X.tr g).take n).countP (Mma.cls L g .lost)

omit hp hX in
theorem pPolls_succ {g st k : Nat} {e : Event} (he : X.get (g, k) = some e) :
    Tm.pPolls L X g st (k + 1) =
      Tm.pPolls L X g st k + if okPoll (Tm.pFull L (g / L.block) st) e then 1 else 0 := by
  unfold Tm.pPolls okPolls
  exact countP_succ he _

/-- **The invariant `PB` along the MMA lane.** -/
theorem pb_inv (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X) {g st : Nat}
    (hg : g < L.threads) (hm : IsMma L g) (hst : st < 2) :
    ∀ k (d : (roleCtl p L g .mma).D), k ≤ (X.tr g).length →
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, d⟩)) →
      ∀ d' : Mma.D, d = .inr ⟨(), d'⟩ → PB L X g st d' k := by
  refine lift (R := roleCtl p L) (i := .mma)
    (fun d n => ∀ d' : Mma.D, d = .inr ⟨(), d'⟩ → PB L X g st d' n) ?_ ?_
  · intro k s e _ _ _ d' h
    exact absurd h (by simp [roleCtl, Mma.M, SiteMachine.branch, SiteMachine.enter,
      Mma.Start.exit])
  · intro k d e d1 hstate hP he hn d1' hd1
    subst hd1
    intro hno1 v hv
    have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
    have hno : NoUb X g k := fun j hj e' he' => hno1 j (by omega) e' he'
    have hub : ∀ f, e.kind ≠ .ub f := hno1 k (by omega) e he
    have hlost := countP_mono (X := X) (g := g) (Mma.cls L g .lost) (show k ≤ k + 1 by omega)
    rw [pPolls_succ he] at hv ⊢
    rcases d with s | ⟨u, d0⟩
    · exfalso
      have h0 := ledger_start hp hX hg hkl.le hstate hno
        (.acquire (Tm.pFull L (g / L.block) st)) (by simp)
      have hnw : okPoll (Tm.pFull L (g / L.block) st) e = false := by
        apply okPoll_notWait
        intro l q ok acq sc hk
        rcases start_kind' hp hX hstate he hub with
          ⟨-, _, _, _, h⟩ | ⟨-, ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;>
          rw [hk] at h <;> cases h
      rw [cls_acquire] at h0
      unfold Tm.pPolls okPolls at hv
      rw [h0, hnw] at hv
      simp at hv
    · have hn' : Mma.succ p L g d0 e = some (some d1') := by
        change (Mma.succ p L g d0 e).map _ = _ at hn
        rcases hx : Mma.succ p L g d0 e with _ | _ | d2 <;> rw [hx] at hn <;>
          simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq,
            Option.map_none] at hn
        simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hn
        rw [hn]
      have hQ := hP d0 rfl hno
      have hev := ev_of hp hX hstate he hub
      by_cases hpoll : okPoll (Tm.pFull L (g / L.block) st) e = true
      · obtain ⟨pc, kd⟩ := e
        obtain ⟨par, acq, sc, hk⟩ : ∃ par acq sc,
            kd = .wait (Tm.pFull L (g / L.block) st) par true acq sc := by
          cases kd <;> simp [okPoll, sourceWaitSuccess] at hpoll
          rename_i l par ok acq sc
          cases ok <;> simp at hpoll
          exact ⟨par, acq, sc, by rw [hpoll]⟩
        have hJ := ledger hp hX hg hkl.le hstate hno
        obtain ⟨hw0, hw1⟩ := poll_win hp hst hJ hev hk hn'
        simp only [hpoll, ↓reduceIte] at hv ⊢
        rcases Nat.lt_or_ge v (Tm.pPolls L X g st k) with hlt | hge
        · rcases hQ v (by omega) with ⟨i, hi, hPi⟩ | ⟨-, h⟩ | h
          · exact .inl ⟨i, by omega, hPi⟩
          · rw [hw0] at h; cases h
          · exact .inr (.inr (by omega))
        · exact .inr (.inl ⟨by omega, hw1⟩)
      · simp only [hpoll, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hv ⊢
        rcases hQ v hv with ⟨i, hi, hPi⟩ | ⟨hv1, hw⟩ | h
        · exact .inl ⟨i, by omega, hPi⟩
        · rcases win_step hst hw hn' with h1 | ⟨b, hs, hb⟩ | ⟨b, mk, inst, ld, hs, hk, hne⟩
          · exact .inr (.inl ⟨hv1, h1⟩)
          · left
            refine ⟨k, by omega, ?_⟩
            obtain ⟨r, -, hPk⟩ := pv_at hp hX ht hrecv hg hm hstate he hub hs
            rw [hb] at hPk
            have h1 := hPk.p
            obtain rfl : r = v := by omega
            exact hPk
          · right; right
            have hmk := ev_elect_mask hev hk
            subst hmk
            rw [countP_succ he]
            obtain ⟨pc, kd⟩ := e
            simp only at hk
            subst hk
            simp [Mma.cls, hne]
        · exact .inr (.inr (by omega))

/-- **`MmaFacts.pv_before`.** -/
theorem mma_pv_before (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X) :
    ∀ {g K pc st v : Nat} {k : TcKind}, st < 2 → Iface.warp L g = 12 →
      X.get (g, K) = some ⟨pc, .tc k⟩ →
      ((∃ d s acc mask, k = .mma d s acc mask) ∨ ∃ s, k = .commit s) →
      v + 1 ≤ Tm.pPolls L X g st K → ∃ i, i ≤ K ∧ Tm.Pv L X g i st v 0 := by
  intro g K pc st v k hst hw hK hk hv
  have hg := Frame.lt_of_get hX hK
  have hm : IsMma L g := hw
  have hub : ∀ f, Kind.tc k ≠ .ub f := fun f h => by cases h
  have hsk : startupK (Kind.tc k) = false := rfl
  have hq := in_mma hp hX ht hg hm hK hub hsk
  have hstk : startK (Kind.tc k) = false := by
    rcases hk with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hq hK hub hstk
  have hKl : K < (X.tr g).length := (List.getElem?_eq_some_iff.mp hK).1
  rcases pb_inv hp hX ht hrecv hg hm hst K _ hKl.le hσ d rfl (noUb_of_get hX hK) v hv with
    ⟨i, hi, hPi⟩ | ⟨hv1, hwin⟩ | hl
  · exact ⟨i, hi.le, hPi⟩
  · refine ⟨K, le_rfl, ?_⟩
    obtain ⟨site, dv⟩ := d
    cases site <;> simp only [winB, Bool.false_eq_true] at hwin
    · simp only [Mma.Ev] at hev
      obtain ⟨_, _, h⟩ := hev
      rcases hk with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases h
    · simp only [Mma.Ev] at hev
      rcases hev with ⟨_, _, -, h⟩ | ⟨_, h⟩ <;>
        rcases hk with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases h
    · rename_i b j
      simp only [decide_eq_true_eq] at hwin
      obtain ⟨hb, hj⟩ := hwin
      obtain rfl : j = 0 := Fin.ext hj
      obtain ⟨r, -, hPK⟩ := pv_at hp hX ht hrecv hg hm hσ hK hub rfl
      rw [hb] at hPK
      have h1 := hPK.p
      obtain rfl : r = v := by omega
      exact hPK
  · exfalso
    obtain ⟨j, -, pcw, instw, hwj⟩ := won_before hp hX ht hg hm hK (by
      rcases hk with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩)
    obtain ⟨j', -, e', hj', hc⟩ := exists_of_countP_pos hl
    obtain ⟨pc', kd⟩ := e'
    cases kd <;> simp [Mma.cls] at hc
    obtain ⟨rfl, hne⟩ := hc
    exact hne (elect_same hX hg hj' hwj)

/-- **`MmaFacts.pv_acc`.** -/
theorem mma_pv_acc (ht : Frame.Tracked (ctl p L) X) (hrecv : MmaRecv L X)
    (hrole : ∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) :
    ∀ {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {mask : List Nat}
      {cell : TcMma.Cell} {st : Nat}, X.MmaIssue i d s true mask → X.MmaCell i cell →
      Tm.InO st cell →
      ∃ k < i.2, X.MmaCell (i.1, k) cell ∧
        Tm.pPolls L X i.1 st i.2 ≤ Tm.pPolls L X i.1 st k + 1 := by
  intro ⟨g, i⟩ d s mask cell st hI hc hO
  obtain ⟨pc, he⟩ := hI
  have hg := Frame.lt_of_get hX he
  have hm := hrole hg he rfl
  unfold Tm.InO at hO
  obtain ⟨dd, hσ, ⟨b, j, hs⟩ | ⟨b, j, hs⟩⟩ := mma_state hp hX ht hg hm he rfl
  · exfalso
    obtain ⟨r, -, hQ⟩ := qk_at hp hX ht hrecv hg hm hσ he (fun f h => by cases h) hs
    obtain ⟨pc0, da, db, he0⟩ := hQ.issue
    rw [he] at he0
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he0
    obtain ⟨-, rfl, rfl, -, rfl⟩ := he0
    have hb2 : b.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have hcol := cell_col ⟨pc, he⟩ hc ⟨.inl rfl, rfl, rfl⟩ rfl (by omega)
    omega
  · obtain ⟨r, -, hP⟩ := pv_at hp hX ht hrecv hg hm hσ he (fun f h => by cases h) hs
    obtain ⟨pc0, db, he0⟩ := hP.issue
    rw [he] at he0
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he0
    obtain ⟨-, rfl, rfl, hacc, rfl⟩ := he0
    have hb2 : b.val % 2 < 2 := Nat.mod_lt _ (by decide)
    have hcol := cell_col ⟨pc, he⟩ hc ⟨.inr rfl, rfl, rfl⟩ rfl (by omega)
    obtain rfl : st = b.val % 2 := by omega
    -- the cell of a PV MMA `i'` of the stage
    have hcell : ∀ {i' u' : Nat} {j' : Fin 8}, Tm.Pv L X g i' (b.val % 2) u' j' →
        X.MmaCell (g, i') cell := by
      intro i' u' j' h'
      obtain ⟨pc1, db1, he1⟩ := h'.issue
      obtain ⟨d', s', acc', mask', row, col, ⟨pc', he'⟩, hw⟩ := hc
      rw [he] at he'
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
      obtain ⟨-, rfl, rfl, -, rfl⟩ := he'
      exact ⟨_, _, _, _, row, col, ⟨pc1, he1⟩, (writeCell_congr rfl rfl rfl _ _ _ _).trans hw⟩
    by_cases hj : j = 0
    · subst hj
      have hr : r ≠ 0 := by
        intro h0; subst h0; simp at hacc
      obtain ⟨i0, hi0, hP0⟩ := mma_pv_before hp hX ht hrecv (v := r - 1) hb2 hm he (.inl ⟨_, _, _,
        _, rfl⟩) (by have := hP.p; omega)
      have hlt : ∀ {i' : Nat} {j' : Fin 8}, i' ≤ i → Tm.Pv L X g i' (b.val % 2) (r - 1) j' →
          i' < i := by
        intro i' j' hle h'
        rcases Nat.lt_or_ge i' i with h | h
        · exact h
        · obtain rfl : i' = i := by omega
          have := (pv_uniq h' hP).2.1
          omega
      have chain : ∀ n (hn : n < 8), ∃ i', i' < i ∧
          Tm.Pv L X g i' (b.val % 2) (r - 1) ⟨n, hn⟩ := by
        intro n
        induction n with
        | zero => intro _; exact ⟨i0, hlt hi0 hP0, hP0⟩
        | succ n ih =>
          intro hn
          obtain ⟨i', hi', hP'⟩ := ih (by omega)
          obtain ⟨i'', h1, h2, hP''⟩ := mma_pv_next hp hX ht hrecv hrole hP'
            (j' := ⟨n + 1, hn⟩) rfl hi' he (.inl ⟨_, _, _, _, rfl⟩)
          exact ⟨i'', hlt h2 hP'', hP''⟩
      obtain ⟨i7, hi7, hP7⟩ := chain 7 (by decide)
      refine ⟨i7, hi7, hcell hP7, ?_⟩
      have h1 := hP.p
      have h2 := hP7.p
      simp only
      omega
    · rcases mma_pv_prev hp hX ht hrecv hrole hP with ⟨h0, -⟩ | ⟨i', j', hi', -, hP', -⟩
      · exact absurd h0 hj
      · refine ⟨i', hi', hcell hP', ?_⟩
        have h1 := hP.p
        have h2 := hP'.p
        simp only
        omega

/-! ### The warp's elections in step -/

/-- **An election of an MMA lane** is at a pipeline state, with the full mask. -/
theorem mma_elect (ht : Frame.Tracked (ctl p L) X) {g i pc mk inst ld : Nat}
    (hg : g < L.threads) (hm : IsMma L g)
    (hi : X.get (g, i) = some ⟨pc, .elect mk inst ld⟩) :
    InRole p L X g i .mma ∧ mk = 4294967295 := by
  have hub : ∀ f, Kind.elect mk inst ld ≠ .ub f := fun f h => by cases h
  rcases start_or_role hp hX ht hi hub with ⟨s, hσ⟩ | h
  · have h0 := start_elect_warp0 hp hX hg hσ hi rfl
    have h12 : Iface.warp L g = 12 := hm
    exact absurd (h12.symm.trans h0) (by decide)
  · have hw : Thread.warp L g = 12 := hm
    rw [hw] at h
    exact ⟨h, elect_at hp hX h hi⟩

omit hp hX in
theorem full_member (g : Nat) : electMember 4294967295 (laneOf L g) := by
  have hl : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  revert hl
  generalize laneOf L g = lane
  revert lane
  decide

omit hp hX in
/-- The election sites. -/
theorem ev_elect {g : Nat} {d : Mma.D} {e : Event} (hev : Mma.Ev p L g d e) {mk inst ld : Nat}
    (hk : e.kind = .elect mk inst ld) :
    e.pc = d.site.pc ∧ ((∃ b, d.site = .eq b) ∨ (∃ b, d.site = .ep b) ∨ ∃ c, d.site = .ce c) := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases hs : d.site <;> simp [Mma.Ev, hs] at hev ⊢ <;> exact hev.1

omit hp hX in
theorem elect_pc_inj {s s' : Mma.Site}
    (hs : (∃ b, s = .eq b) ∨ (∃ b, s = .ep b) ∨ ∃ c, s = .ce c)
    (hs' : (∃ b, s' = .eq b) ∨ (∃ b, s' = .ep b) ∨ ∃ c, s' = .ce c) (h : s.pc = s'.pc) :
    s = s' := by
  rcases hs with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases hs' with ⟨b', rfl⟩ | ⟨b', rfl⟩ | ⟨b', rfl⟩ <;>
    fin_cases b <;> fin_cases b' <;> simp [Mma.Site.pc] at h ⊢

omit hp hX in
private theorem pq_r (x q r : Nat) :
    Mma.pq x q r = (if 20 ≤ x ∧ x < 60 then r else 0) + Mma.pq x q 0 := by
  unfold Mma.pq; split_ifs <;> omega

omit hp hX in
theorem electAll_r (q r : Nat) : Mma.electAll q r = 8 * r + Mma.electAll q 0 := by
  simp only [Mma.electAll, pq_r _ q r]
  norm_num
  omega

omit hp hX in
theorem elect_count_inj {h x x' pc pc' mk mk' inst inst' ld ld' : Nat}
    (hx : X.get (h, x) = some ⟨pc, .elect mk inst ld⟩)
    (hx' : X.get (h, x') = some ⟨pc', .elect mk' inst' ld'⟩)
    (hn : elections X h x = elections X h x') : x = x' := by
  have key : ∀ {a b pca pcb mka mkb ia ib la lb},
      X.get (h, a) = some ⟨pca, .elect mka ia la⟩ →
      X.get (h, b) = some ⟨pcb, .elect mkb ib lb⟩ → a < b → elections X h a < elections X h b := by
    intro a b pca pcb mka mkb ia ib la lb ha _ hab
    have h1 := ElectOrd.elections_succ (X := X) (g := h) (i := a) ha
    have h2 := countP_mono (X := X) (g := h) isElectEv (show a + 1 ≤ b by omega)
    simp only [elections] at h1 ⊢
    omega
  rcases Nat.lt_trichotomy x x' with hlt | heq | hgt
  · exact absurd hn (Nat.ne_of_lt (key hx hx' hlt))
  · exact heq
  · exact absurd hn.symm (Nat.ne_of_lt (key hx' hx hgt))

/-- **The elections of two MMA lanes of a CTA with one ordinal are in step**: at one site, with
the same successful polls of every object before them. -/
theorem elect_sync (ht : Frame.Tracked (ctl p L) X) {g h i x : Nat} (hg : g < L.threads)
    (hh : h < L.threads) (hmg : IsMma L g) (hmh : IsMma L h) (hc : g / L.block = h / L.block)
    {pc mk inst ld pc' mk' inst' ld' : Nat}
    (hi : X.get (g, i) = some ⟨pc, .elect mk inst ld⟩)
    (hx : X.get (h, x) = some ⟨pc', .elect mk' inst' ld'⟩)
    (hn : elections X g i = elections X h x) :
    ∃ d d' : Mma.D,
      Frame.stateAt (ctl p L) X g i = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧
      Frame.stateAt (ctl p L) X h x = some (some (.inr ⟨.mma, .inr ⟨(), d'⟩⟩)) ∧
      d.site = d'.site ∧ ∀ b : Mb, polls L X g i b = polls L X h x b := by
  obtain ⟨hqg, rfl⟩ := mma_elect hp hX ht hg hmg hi
  obtain ⟨hqh, rfl⟩ := mma_elect hp hX ht hh hmh hx
  have hw : g % L.block / 32 = h % L.block / 32 := by
    have h1 : Iface.warp L g = 12 := hmg
    have h2 : Iface.warp L h = 12 := hmh
    exact h1.trans h2.symm
  have hs : SameWarp L g h := ⟨⟨hg, hh, hc⟩, hw⟩
  have hfull : ∀ {y : Nat}, IsMma L y → y < L.threads → ∀ z j pc mask inst l,
      X.Elect (y, j) pc mask inst l → electMember mask (laneOf L z) := by
    intro y hy hyl z j pc mask inst l he
    obtain ⟨-, rfl⟩ := mma_elect hp hX ht hyl hy he
    exact full_member z
  obtain ⟨x', hP⟩ := ElectOrd.partner hX hs (y := i) hi (full_member h)
  have hord := ElectOrd.ordinal_eq hX hs (fun j pc mask inst l he => hfull hmg hg h j pc mask
    inst l he) (fun j pc mask inst l he => hfull hmh hh g j pc mask inst l he) hP
  obtain ⟨pc1, pc2, mask1, mask2, inst0, l1, l2, E1, E2⟩ := hP
  obtain rfl : x' = x := elect_count_inj E2 hx (hord.symm.trans hn)
  have hpc := (hX.elect.2.1 _ _ _ _ _ _ _ _ _ E1 E2 hs).1
  change X.get (g, i) = _ at E1
  change X.get (h, x') = _ at E2
  rw [hi] at E1
  rw [hx] at E2
  simp only [Option.some.injEq, Event.mk.injEq] at E1 E2
  obtain ⟨rfl, -⟩ := E1
  obtain ⟨rfl, -⟩ := E2
  obtain ⟨d, hσ, hev, -⟩ := pipe_at hp hX hqg hi (fun f h => by cases h) rfl
  obtain ⟨d', hσ', hev', -⟩ := pipe_at hp hX hqh hx (fun f h => by cases h) rfl
  obtain ⟨hp1, hs1⟩ := ev_elect hev rfl
  obtain ⟨hp2, hs2⟩ := ev_elect hev' rfl
  have hsite := elect_pc_inj hs1 hs2 (hp1.symm.trans (hpc.trans hp2))
  refine ⟨d, d', hσ, hσ', hsite, fun b => ?_⟩
  have hil : i ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp hi).1.le
  have hxl : x' ≤ (X.tr h).length := (List.getElem?_eq_some_iff.mp hx).1.le
  obtain ⟨r, w, hQ⟩ := ledger hp hX hg hil hσ (noUb_of_get hX hi)
  obtain ⟨r', w', hQ'⟩ := ledger hp hX hh hxl hσ' (noUb_of_get hX hx)
  have he1 := elections_eq hp hX ht hg hmg i
  have he2 := elections_eq hp hX ht hh hmh x'
  rw [hQ.1.won, hQ.1.lost] at he1
  rw [hQ'.1.won, hQ'.1.lost] at he2
  have hr : r = r' := by
    rw [hsite] at he1
    have a1 := electAll_r d'.site.ord r
    have a2 := electAll_r d'.site.ord r'
    cases w <;> cases w' <;> simp at he1 he2 <;> omega
  subst hr
  rw [polls_cnt, polls_cnt, hQ.1.acq, hQ'.1.acq, hsite]

/-- **An election of an MMA lane has a partner in every MMA lane of its CTA**, with one
ordinal. -/
theorem partner_mma (ht : Frame.Tracked (ctl p L) X) {g h i : Nat} (hg : g < L.threads)
    (hh : h < L.threads) (hmg : IsMma L g) (hmh : IsMma L h) (hc : g / L.block = h / L.block)
    {pc mk inst ld : Nat} (hi : X.get (g, i) = some ⟨pc, .elect mk inst ld⟩) :
    ∃ x pc' inst' ld', X.get (h, x) = some ⟨pc', .elect 4294967295 inst' ld'⟩ ∧
      elections X g i = elections X h x := by
  obtain ⟨-, rfl⟩ := mma_elect hp hX ht hg hmg hi
  have hw : g % L.block / 32 = h % L.block / 32 := by
    have h1 : Iface.warp L g = 12 := hmg
    have h2 : Iface.warp L h = 12 := hmh
    exact h1.trans h2.symm
  have hs : SameWarp L g h := ⟨⟨hg, hh, hc⟩, hw⟩
  have hfull : ∀ {y : Nat}, IsMma L y → y < L.threads → ∀ z j pc mask inst l,
      X.Elect (y, j) pc mask inst l → electMember mask (laneOf L z) := by
    intro y hy hyl z j pc mask inst l he
    obtain ⟨-, rfl⟩ := mma_elect hp hX ht hyl hy he
    exact full_member z
  obtain ⟨x, hP⟩ := ElectOrd.partner hX hs (y := i) hi (full_member h)
  have hord := ElectOrd.ordinal_eq hX hs (fun j pc mask inst l he => hfull hmg hg h j pc mask
    inst l he) (fun j pc mask inst l he => hfull hmh hh g j pc mask inst l he) hP
  obtain ⟨pc1, pc2, mask1, mask2, inst0, l1, l2, E1, E2⟩ := hP
  obtain ⟨-, rfl⟩ := mma_elect hp hX ht hh hmh E2
  exact ⟨x, pc2, inst0, l2, E2, hord⟩

omit hp hX in
theorem polls_elect {g j pc mk inst ld : Nat} (he : X.get (g, j) = some ⟨pc, .elect mk inst ld⟩)
    (b : Mb) : polls L X g (j + 1) b = polls L X g j b := by
  unfold polls pre okPolls
  rw [countP_succ he, okPoll_notWait (fun _ _ _ _ _ h => by cases h)]
  rfl

omit hp hX in
theorem cnt_isElect (g i : Nat) : (pre X g i).countP isElect = elections X g i := by
  unfold pre elections
  congr 1

/-- The commit at `k` of an MMA lane, after its election at `k - 1`. -/
theorem commit_elect (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {g k : Nat}
    (hg : g < L.threads) {e : Event} (he : X.get (g, k) = some e) {sp : TcCommit.Spec}
    (hk : e.kind = .tc (.commit sp)) :
    IsMma L g ∧ ∃ d : Mma.D, ∃ c r,
      Frame.stateAt (ctl p L) X g k = some (some (.inr ⟨.mma, .inr ⟨(), d⟩⟩)) ∧ d.site = .cm c ∧
      TraceMma.RQ p L g d.site d.v (fun c => ((X.tr g).take k).countP (Mma.cls L g c)) r true ∧
      sp.mbar = Mma.bl L g (Mma.cmO r c) ∧ ∃ j, j + 1 = k ∧ ∃ d0 : Mma.D, d0.site = .ce c ∧
      Frame.stateAt (ctl p L) X g j = some (some (.inr ⟨.mma, .inr ⟨(), d0⟩⟩)) ∧
      ∃ pc inst, X.get (g, j) = some ⟨pc, .elect 4294967295 inst (laneOf L g)⟩ := by
  obtain ⟨hm, d, c, r, hσ, hs, hQ, hloc⟩ := commit_full hp hX ht hring hg he hk
  have hko : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨j, hj, d0, hs0, hσ0, pcw, mkw, instw, hew⟩ := prev_cm hko hσ hs
  have hev0 := ev_of hp hX hσ0 hew (noUb_of_get hX he _ (by omega) _ hew)
  obtain rfl := ev_elect_mask hev0 rfl
  exact ⟨hm, d, c, r, hσ, hs, hQ, hloc, j, hj, d0, hs0, hσ0, pcw, instw, hew⟩

/-- **`MmaFacts.s_route`.** -/
theorem mma_s_route (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) :
    ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
      e.kind = .tc (.commit sp) → sp.mbar = (Mb.sFull st).loc L (cta L g) →
      ∃ j < k, ∃ pc inst ld, At X g j ⟨pc, .elect 4294967295 inst ld⟩ ∧
        ∀ y e' pc' inst' ld', y < L.threads → cta L y = cta L g → IsMma L y →
          At X y e' ⟨pc', .elect 4294967295 inst' ld'⟩ →
          (pre X y e').countP isElect = (pre X g j).countP isElect →
          commits L X g k (.sFull st) ≤ polls L X y e' (.pFull st) ∧
          commits L X g k (.sFull st) ≤ polls L X y e' (.p2Full st) := by
  intro g k e sp st hg he hk hmb
  obtain ⟨hm, d, c, r, -, hs, hQ, hloc, j, rfl, -, -, -, pcw, instw, hew⟩ :=
    commit_elect hp hX ht hring hg he hk
  have ho : Mma.cmO r c = 80 + 8 * st.val := by
    rw [hloc, loc_bl] at hmb; exact (TraceMma.bl_inj.mp hmb).trans rfl
  refine ⟨j, by omega, pcw, instw, laneOf L g, hew, fun y e' pc' inst' ld' hy hcy hmy hye hcnt =>
    ?_⟩
  rw [cnt_isElect, cnt_isElect] at hcnt
  obtain ⟨-, -, -, -, -, hpl⟩ := elect_sync hp hX ht hg hy hm hmy hcy.symm hew hye hcnt.symm
  rw [← hpl, ← hpl, ← polls_elect hew, ← polls_elect hew]
  have hpre : (Mma.Site.cm c).ord < 20 → r = 0 := by rw [← hs]; exact hQ.1.pre
  rw [commits_cnt, polls_cnt, polls_cnt, hQ.1.com, hQ.1.acq, hQ.1.acq, hs]
  simp only [↓reduceIte, Mb.off]
  fin_cases c <;> fin_cases st <;>
    simp [Mma.cmO, Mma.commitAt, Mma.acqAt, Mma.pq, Mma.Site.ord] at ho hpre ⊢ <;> omega

/-- **`MmaFacts.o_route`.** -/
theorem mma_o_route (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) :
    ∀ {g k e} {sp : TcCommit.Spec} {st : Fin 2}, g < L.threads → At X g k e →
      e.kind = .tc (.commit sp) → sp.mbar = (Mb.oFull st).loc L (cta L g) →
      ∃ j < k, ∃ pc inst ld, At X g j ⟨pc, .elect 4294967295 inst ld⟩ ∧
        ∀ y e' pc' inst' ld', y < L.threads → cta L y = cta L g → IsMma L y →
          At X y e' ⟨pc', .elect 4294967295 inst' ld'⟩ →
          (pre X y e').countP isElect = (pre X g j).countP isElect →
          polls L X y e' (.pFull st) = polls L X y (X.tr y).length (.pFull st) := by
  intro g k e sp st hg he hk hmb
  obtain ⟨hm, d, c, r, -, hs, -, hloc, j, rfl, d0, hs0, hσ0, pcw, instw, hew⟩ :=
    commit_elect hp hX ht hring hg he hk
  have ho : Mma.cmO r c = 144 + 8 * st.val := by
    rw [hloc, loc_bl] at hmb; exact (TraceMma.bl_inj.mp hmb).trans rfl
  have hL0 : Late d0.site := by
    rw [hs0]; unfold Late
    fin_cases c <;> fin_cases st <;> simp [Mma.cmO] at ho ⊢ <;> omega
  refine ⟨j, by omega, pcw, instw, laneOf L g, hew, fun y e' pc' inst' ld' hy hcy hmy hye hcnt =>
    ?_⟩
  rw [cnt_isElect, cnt_isElect] at hcnt
  obtain ⟨dg, dy, hσg, hσy, hsite, -⟩ :=
    elect_sync hp hX ht hg hy hm hmy hcy.symm hew hye hcnt.symm
  have hdg : dg = d0 := by
    have h := hσg.symm.trans hσ0
    simpa only [Option.some.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] using h
  subst hdg
  have hLy : Late dy.site := hsite ▸ hL0
  have hyl : e' ≤ (X.tr y).length := (List.getElem?_eq_some_iff.mp hye).1.le
  unfold polls pre okPolls
  refine (Tm.countP_take_eq hyl le_rfl fun i ev h1 h2 hev => ?_).symm
  by_contra hpoll
  rw [Bool.not_eq_false] at hpoll
  obtain ⟨pcv, kv⟩ := ev
  obtain ⟨l, par, acq, sc, rfl⟩ : ∃ l par acq sc, kv = .wait l par true acq sc := by
    cases kv <;> simp [okPoll, sourceWaitSuccess] at hpoll
    rename_i l par ok acq sc
    cases ok <;> simp at hpoll
    exact ⟨l, par, acq, sc, rfl⟩
  have hub : ∀ f, Kind.wait l par true acq sc ≠ .ub f := fun f h => by cases h
  obtain ⟨-, dd, hσi⟩ := in_mma hp hX ht hy hmy hev hub rfl
  obtain ⟨n, rfl⟩ : ∃ n, i = e' + n := ⟨i - e', by omega⟩
  obtain ⟨d2, rfl, hl2⟩ := late_after hσy hLy n dd hσi
  have hw := ev_wait (ev_of hp hX hσi hev hub) rfl
  obtain ⟨site, v⟩ := d2
  unfold Late at hl2
  cases site <;> simp_all [Mma.isPoll, Mma.Site.late]

/-- A lane's whole-trace commits of `bE` are bounded by every MMA lane's whole-trace polls of
`bF`, when each commit of `bE` follows fewer commits than polls of `bF`. -/
theorem lock_of (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) {bE bF : Mb}
    (hrel : ∀ {g k e} {sp : TcCommit.Spec}, g < L.threads → At X g k e →
      e.kind = .tc (.commit sp) → sp.mbar = bE.loc L (cta L g) →
      commits L X g k bE < polls L X g k bF) :
    ∀ {g h}, g < L.threads → h < L.threads → cta L g = cta L h → IsMma L h →
      commits L X g (X.tr g).length bE ≤ polls L X h (X.tr h).length bF := by
  intro g h hg hh hc hmh
  by_cases h0 : commits L X g (X.tr g).length bE = 0
  · omega
  obtain ⟨k, hk, hcnt, e, he, hf⟩ := exists_nth (X := X) (g := g)
    (k := (X.tr g).length) (t := commits L X g (X.tr g).length bE - 1)
    (f := commitsTo (bE.loc L (cta L g))) (by unfold Iface.commits pre at h0 ⊢; omega)
  obtain ⟨pc, kd⟩ := e
  obtain ⟨sp, rfl, hmb⟩ : ∃ sp, kd = .tc (.commit sp) ∧ sp.mbar = bE.loc L (cta L g) := by
    unfold commitsTo at hf
    split at hf
    · rename_i sp hsp
      simp only at hsp
      exact ⟨sp, hsp, by simpa using hf⟩
    · cases hf
  have hlt := hrel hg he rfl hmb
  obtain ⟨hmg, -, -, -, -, -, -, -, j, rfl, -, -, -, pcw, instw, hew⟩ :=
    commit_elect hp hX ht hring hg he rfl
  obtain ⟨x, pc', inst', ld', hx, hn⟩ := partner_mma hp hX ht hg hh hmg hmh hc hew
  obtain ⟨-, -, -, -, -, hpl⟩ := elect_sync hp hX ht hg hh hmg hmh hc hew hx hn
  rw [polls_elect hew, hpl] at hlt
  have hmono : polls L X h x bF ≤ polls L X h (X.tr h).length bF := by
    unfold polls pre okPolls
    exact countP_mono _ (List.getElem?_eq_some_iff.mp hx).1.le
  have hc' : Iface.commits L X g (j + 1) bE = Iface.commits L X g (X.tr g).length bE - 1 :=
    hcnt
  omega

/-- **`MmaFacts.lock_q`.** -/
theorem mma_lock_q (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) :
    ∀ {g h} {st : Fin 2}, g < L.threads → h < L.threads → cta L g = cta L h → IsMma L h →
      commits L X g (X.tr g).length (.qEmpty st) ≤ polls L X h (X.tr h).length (.qFull st) :=
  fun hg hh hc hm => lock_of hp hX ht hring (mma_q_release hp hX ht hring) hg hh hc hm

/-- **`MmaFacts.lock_kv`.** -/
theorem mma_lock_kv (ht : Frame.Tracked (ctl p L) X) (hring : RingFacts L X) :
    ∀ {g h} {j : Fin 3}, g < L.threads → h < L.threads → cta L g = cta L h →
      IsMma L h →
      commits L X g (X.tr g).length (.kvEmpty j) ≤ polls L X h (X.tr h).length (.kvFull j) :=
  fun hg hh hc hm => lock_of hp hX ht hring (mma_kv_release hp hX ht hring) hg hh hc hm

/-! ### The allocation's result store -/

set_option maxRecDepth 65536 in
omit hX in
/-- **The allocation step is strict**: from a concrete allocation state the machine reaches a
concrete state of its successor (not the deferred undefined-behaviour alternative). -/
theorem alloc_stepFor {g : Nat} (e : Event) : (Mma.S p L g).StepFor .alloc e := by
  have hblk32 : L.block % 32 = 0 := by rw [hp.block]
  have hsh := hp.shared
  intro t u ins hat _ hc hf
  obtain ⟨hpc, hflt, hsub, hacc, hst, hbat, h512⟩ := hat
  have hS : t.regs 2535 = some (b32 L.sharedBase) := by
    have h4 := hst.2.2.2.1
    rw [show Mma.dstRegAt 25 = 2535 by kernel_rfl] at h4
    exact h4
  have hd : effAddr L g t .shared 2535 312 = .ok ⟨.shared, g / L.block, L.sharedBase + 312⟩ := by
    simp only [effAddr, sharedEffAddr, readBits, readReg, hS, b32, bind, Except.bind,
      pure, Except.pure, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt]
    congr 2; omega
  have hn : readBits L g t 32 (.reg 2451) = .ok (i32 512) := by
    have h2 := h512 (.inl rfl)
    rw [show Mma.dstRegAt 1908 = 2451 by kernel_rfl] at h2
    simp [readBits, readReg, h2, i32, truncBits, bind, Except.bind, pure, Except.pure]
  obtain ⟨_, hu⟩ := site_tc_alloc hc Cert.Shard1.code_tc_0 hblk32 hd hn (by dsimp; omega)
    (by decide) hsub hf
  obtain rfl := Option.some.inj hu.symm
  by_cases hl0 : laneOf L g = 0
  · refine .inl (.inr ⟨.wr, _, by simp [Mma.S, hl0], .refl, ?_, trivial⟩)
    simp only [hl0, ↓reduceIte]
    exact ⟨hpc, hflt, rfl, hacc, hst, hbat, fun _ => h512 (.inl rfl)⟩
  · refine .inl (.inr ⟨.enter, _, by simp [Mma.S, hl0], .refl, ?_, trivial⟩)
    simp only [hl0, ↓reduceIte]
    exact ⟨by simp [PTX.next, hpc, Mma.Start.pc], hflt, hsub, hacc, hst, hbat,
      fun h => by cases h <;> contradiction⟩

/-- **`MmaFacts.alloc_store`.** -/
theorem mma_alloc_store' (ht : Frame.Tracked (ctl p L) X)
    (htm : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → At X g k e →
      e.kind = .tc (.resource grp dst r) → IsMma L g) :
    ∀ {g j pc grp dst n}, g < L.threads → lane L g = 0 →
      At X g j ⟨pc, .tc (.resource grp (some dst) (.alloc n))⟩ → j + 1 < (X.tr g).length →
      ∃ bs, At X g (j + 1) ⟨pc, .wr { loc := dst, size := 4 } bs⟩ := by
  intro g j pc grp dst n hg hl0 he hlen
  have hm := htm hg he rfl
  obtain ⟨-, -, ⟨-, hd, -, rfl, hσ⟩ | h | ⟨a', ta, h, -⟩⟩ := res_at hp hX ht hg hm he
  · obtain rfl := Option.some.inj hd
    obtain ⟨e', he'⟩ := get_of_lt (X := X) hlen
    have hl' : laneOf L g = 0 := hl0
    have hσ' : Frame.stateAt (ctl p L) X g (j + 1) =
        some (some (.inr ⟨.mma, .inl .wr⟩)) := by
      rw [step_role (R := roleCtl p L) hσ he]
      simp [roleCtl, Mma.S, hl', SiteMachine.enter, Mma.Start.exit]
    obtain ⟨t, o, ins, hat, -, hc, hf⟩ := Frame.strict_site (ctlSound hp) hX he' hσ'
      (fun h => absurd h (by omega)) (fun j' dj ej hj hej hdj hn => by
        obtain rfl : j' = j := by omega
        rw [hσ] at hdj
        obtain rfl := Option.some.inj (Option.some.inj hdj)
        exact SiteMachine.branch_inr_stepFor (P := Startup.code p L g) (R := roleCtl p L g)
          (exit := Thread.exit L g) (i := .mma) (d := .inl .alloc)
          (SiteMachine.branch_inl_stepFor (P := Mma.S p L g) (R := fun _ => Mma.code p L g)
            (exit := Mma.Start.exit) (fun _ => alloc_stepFor hp ej) Mma.handoff))
    obtain ⟨bs, h⟩ := TraceMma.wr_event hp hat hc hf rfl
    subst h
    exact ⟨bs, he'⟩
  · cases h
  · cases h

/-! ## Assembly -/

/-- **The MMA warp's facts** (`Iface.MmaFacts`), from the thread facts before them (the `hmma`
premise of `Facts.threadFacts_of_roles`) and the lane-0 broadcast of the MMA operands
(`MmaRecv`, from `TraceScanMma.mmaRecv`). -/
theorem mmaFacts (hrecv : MmaRecv L X) :
    Frame.Tracked (ctl p L) X → RingFacts L X →
    (∀ {g k e} (c : TcCopy.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.cp c)) →
    (∀ {g k e} (s : TcShift.Spec), g < L.threads → At X g k e → e.kind ≠ .tc (.shift s)) →
    (∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → At X g k e →
       e.kind = .tc (.resource grp dst r) → IsMma L g) →
    (∀ {g k e}, g < L.threads → At X g k e → isMmaEv e = true → IsMma L g) → MmaFacts L X := by
  intro ht hring hcp hsh htm hrole
  have htm' : ∀ {g k e grp dst} {r : Tmem.Request}, g < L.threads → ¬ IsMma L g →
      At X g k e → e.kind ≠ .tc (.resource grp dst r) :=
    fun hg hm he hk => hm (htm hg he hk)
  have hmr : ∀ {g k e}, g < L.threads → ¬ IsMma L g → At X g k e → isMmaEv e = false := by
    intro g k e hg hm he
    cases h : isMmaEv e
    · rfl
    · exact absurd (hrole hg he h) hm
  exact {
    q_release := mma_q_release hp hX ht hring
    kv_release := mma_kv_release hp hX ht hring
    mma := mma_mma hp hX ht hrecv
    s_commit := mma_s_commit hp hX ht hring hrecv
    o_commit := mma_o_commit hp hX ht hring
    one_lane := mma_one_lane hp hX ht
    no_cp := hcp
    no_shift := hsh
    tmem_ops := htm
    tmem1 := mma_tmem1 hp hX ht htm'
    tmem_exit := mma_tmem_exit hp hX ht
    o0_last := mma_o0_last hp hX ht hring hmr
    lock_q := mma_lock_q hp hX ht hring
    lock_kv := mma_lock_kv hp hX ht hring
    mma_elected := mma_mma_elected hp hX ht hmr
    o_last := mma_o_last hp hX ht hring hmr
    qk_prev := mma_qk_prev hp hX ht hrecv hrole
    qk_commit := mma_qk_commit hp hX ht hring hrecv
    pv_prev := mma_pv_prev hp hX ht hrecv hrole
    pv_before := mma_pv_before hp hX ht hrecv
    pv_next := mma_pv_next hp hX ht hrecv hrole
    pv_order := mma_pv_order hp hX ht hrecv hrole
    mma_role := hrole
    tc_one := mma_tc_one hp hX ht hring hmr
    qk_acc := mma_qk_acc hp hX ht hrecv hrole
    pv_acc := mma_pv_acc hp hX ht hrecv hrole
    s_route := mma_s_route hp hX ht hring
    o_route := mma_o_route hp hX ht hring
    alloc_dst := mma_alloc_dst hp hX ht htm'
    alloc_store := mma_alloc_store' hp hX ht htm
    dealloc_word := mma_dealloc_word hp hX ht htm'
    alloc_bar := mma_alloc_bar hp hX ht
    dealloc_bar := mma_dealloc_bar hp hX ht htm'
    mma_bar := mma_mma_bar hp hX ht hmr }

end Lane

end
end PTX.Kernels.TmlFa4Fwd.Proof.TraceMma
