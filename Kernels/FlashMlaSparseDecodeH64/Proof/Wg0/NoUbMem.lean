-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Mathlib.Tactic.IntervalCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Sites
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Loop.StepAt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Epi.StepAt
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.StrictSmr
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Events
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.TcOrd
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg0V5
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
public import Lemmas.Kernel.FailCounts
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.RefNext
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Lemmas.Kernel.FullVote
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.NumBlockFull
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.OutputChunk
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.SharedAccess
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.BarrierAddr
import Lemmas.V5.Domain.Trace
import Lemmas.V5.SiteStep.Sync
import Lemmas.Hw.Tcgen05.TcGroup
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Lemmas.V5.Cert.ShardLookup
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

-- domain: consistent
public section

/-! # The site of a score load's pc -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

/-- The site at the pc of a score load is one of the four loads. -/
theorem site_sld_of_pc (s : Site)
    (h : s.pc = 278 ∨ s.pc = 280 ∨ s.pc = 283 ∨ s.pc = 285) :
    s = .sld false 0 ∨ s = .sld false 1 ∨ s = .sld true 0 ∨ s = .sld true 1 := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's step obligations

`Wg0.Control.stepAt`: every state of warpgroup 0's control machine steps (UB-tolerant), under
`Pre` only: the Loop half (`Wg0.Loop.stepAt`) and the epilogue (`Wg0.Epi.stepAt`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- **Warpgroup 0's step obligations.** -/
theorem siteSteps (hp : Pre P L m) (d : D) : (sites P L g w).StepAt d := by
  cases hl : d.site.inLoop
  · exact Epi.stepAt hp d hl
  · refine Loop.stepAt hp d hl fun hs => ?_
    exact el0 (by rw [hs]; rfl)
      ((stepAt_lenAS hp { d with el := 0 } hs rfl).toDeferred)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

end

section

-- domain: consistent
public section

/-! # The site of a peer store's pc -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

/-- The site at the pc of a peer store is that store's. -/
theorem site_pc_pst {s : Wg0.Site} {k : Nat} (hk : k < 8) (h : s.pc = 403 + 10 * k) :
    s = .pst ⟨k, hk⟩ := by
  by_cases hs : ∃ j, s = .pst j
  · obtain ⟨j, rfl⟩ := hs
    have := j.isLt
    simp only [Wg0.Site.pc] at h
    exact congrArg Wg0.Site.pst (Fin.ext (by simp only; omega))
  · exfalso
    cases s
    all_goals first
      | exact absurd ⟨_, rfl⟩ hs
      | (simp only [Wg0.Site.pc] at h; omega)
      | (rename_i j; fin_cases j <;> (simp [Wg0.Site.pc] at h; omega))
      | (rename_i a j; fin_cases a <;> fin_cases j <;>
          (simp [Wg0.Site.pc, Wg0.ost2Base] at h; omega))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A loop site's barrier ordinal

At a site of the loop that has both lengths the role's barrier ordinal is `3 r + bidx` of a block
`r` below the CTA's block count (`barOrd_loop`), with the ledger's counts at the site's place. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch}

/-- The ordinal of a loop site that has both lengths is `3 r + bidx` of a block `r`. -/
theorem barOrd_loop {g : Nat} {d : Wg0.Control.D} {n : Wg0.Cnt → Nat}
    (hJ : Wg0.RefCore L g d n) (hL : Wg0.LaunchOk P L g d)
    (hk : d.site.reg = Wg0.Reg.loop) (h2 : 2 ≤ d.site.lens) :
    ∃ r < blocksOf P L (g / L.block), Wg0.barOrd d = 3 * r + d.site.bidx ∧
      Wg0.Counts (Wg0.objs L g) n true r d.site.idx none := by
  have hJ' := hJ
  unfold Wg0.RefCore at hJ'
  rw [hk] at hJ'
  obtain ⟨r, ⟨-, h26, hr, hbi, -⟩, hcnt⟩ := hJ'
  simp only [Wg0.Control.D.words] at hbi hr h26
  have hr1 : d.bi.toNat - 1 = r := by rw [hbi, toNat_W (by omega)]; rfl
  rw [Wg0.rounds_blocks hL h2] at hr
  exact ⟨r, hr, by simp only [Wg0.barOrd, hk, hr1], hcnt⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # A loop site's vote ordinal

At a site of the loop that has both lengths the votes made are `r` (`r + 1` past the vote) of a
block `r` below the CTA's block count (`vOrd_loop`), with the ledger's counts at the site's
place. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch}

/-- The votes before a loop site that has both lengths: block `r` below the block count. -/
theorem vOrd_loop {g : Nat} {d : Wg0.Control.D} {n : Wg0.Cnt → Nat}
    (hJ : Wg0.RefCore L g d n) (hL : Wg0.LaunchOk P L g d)
    (hk : d.site.reg = Wg0.Reg.loop) (h2 : 2 ≤ d.site.lens) :
    ∃ r < blocksOf P L (g / L.block),
      Wg0.vOrd d = r + (if 38 < d.site.ord then 1 else 0) ∧
      Wg0.Counts (Wg0.objs L g) n true r d.site.idx none := by
  have hJ' := hJ
  unfold Wg0.RefCore at hJ'
  rw [hk] at hJ'
  obtain ⟨r, ⟨-, h26, hr, hbi, -⟩, hcnt⟩ := hJ'
  simp only [Wg0.Control.D.words] at hbi hr h26
  have hr1 : d.bi.toNat - 1 = r := by rw [hbi, toNat_W (by omega)]; rfl
  rw [Wg0.rounds_blocks hL h2] at hr
  exact ⟨r, hr, by simp only [Wg0.vOrd, hk, hr1], hcnt⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The state before the softmax-ready arrival is the proxy fence

Warpgroup 0's block ends with the proxy fence (`fpx`, pc 1120) and the arrival on the
softmax-ready barrier (`arrS`, pc 1122): the machine reaches `arrS` only from `fpx`
(`pred_arrS`; the successor of `fpx` is `arrS`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- A list lookup that is `arrS` is the default or a member. -/
private theorem getD_arrS (l : List Site) (n : Nat) (x : Site) (h : l.getD n x = .arrS) :
    x = .arrS ∨ Site.arrS ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  rcases hx : l[n]? with _ | y
  · rw [hx] at h; exact .inl h
  · rw [hx] at h
    exact .inr (h ▸ List.mem_of_getElem? hx)

set_option linter.unusedSimpArgs false in
/-- **Only `fpx` leads to `arrS`.** -/
theorem pred_arrS {d d' : D} {e : Event} (hn : succ P L g w d e = some (some d'))
    (h' : d'.site = .arrS) : d.site = .fpx := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp only [succ, dataRd, ncWord, poll, tcLoad, afterSmr, afterSink, afterA,
    afterEld, elemNext, loopEntry, advance, afterOst, finish, nextChunk, afterObar] at hn ⊢
  all_goals (repeat' split at hn)
  all_goals try
    first
    | (simp at hn; done)
    | (simp at hn; subst hn; simp at h'; done)
    | (simp_all; done)
    | (simp only [Option.some.injEq] at hn; subst hn
       rcases getD_arrS _ _ _ h' with h | h <;> simp at h)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: consistent
public section

/-! # The chain of the output chunks

The site before a staging store `ost2 c j` on the block's chain is the store itself (the next
element), the store `j - 1` or, for `j = 0`, the chunk's wait (`succOk_ost2`); the site before the
wait is the chunk's load (`succOk_oldw`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Wg0.Data

noncomputable section

theorem succOk_ost2 {c c' : Control.D} {k : Fin 4} {j : Fin 8} (h : succOk c c' = true)
    (hs : c'.site = .ost2 k j) : c.site = .ost2 k j ∨ (∃ j' : Fin 8, j'.val + 1 = j.val ∧
      c.site = .ost2 k j') ∨ (j.val = 0 ∧ c.site = .oldw k) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  case sld a k' => fin_cases k' <;> simp at h
  case pst k' => fin_cases k' <;> simp at h
  case pld k' => fin_cases k' <;> simp at h
  case ost k' => fin_cases k' <;> simp at h
  case rstw k' => fin_cases k' <;> simp at h
  case oldw => exact ⟨h.2, h.1.symm⟩
  case ost2 c1 k1 => fin_cases k1 <;> fin_cases j <;> simp_all

theorem succOk_oldw {c c' : Control.D} {k : Fin 4} (h : succOk c c' = true)
    (hs : c'.site = .oldw k) : c.site = .old k := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  case sld a k' => fin_cases k' <;> simp at h
  case pst k' => fin_cases k' <;> simp at h
  case pld k' => fin_cases k' <;> simp at h
  case ost k' => fin_cases k' <;> simp at h
  case rstw k' => fin_cases k' <;> simp at h
  case old => exact h.symm
  case ost2 c1 k1 => fin_cases k1 <;> simp at h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's polls by state

A state's event is a poll only at the three wait sites (`evK_wait_site`: `wv`, `wq`, `wsv`), two
polls of one state name the same object with the same parity (`evK_wait_det`), and only the exit
site fires the exit (`evK_exit`): the progress rows of the role (`Common/Export.lean`) read the
blocker of a waiting lane from its next event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- **A poll is fired only at a wait site.** -/
theorem evK_wait_site {d : D} {e : Event} {l : Loc} {q : Nat} {ok a : Bool} {sc : MbarScope}
    (h : EvK P L g w d e) (hk : e.kind = .wait l q ok a sc) :
    d.site = .wv ∨ d.site = .wq ∨ d.site = .wsv := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases site <;> simp [EvK, PollEv, ArrEv, GWrAt, RdAt, WrAt, GenWrAt, NcEv, TcLdEv, TcStEv] at h ⊢

/-- **Two polls of one state name one object with one parity.** -/
theorem evK_wait_det {d : D} {e e' : Event} {l l' : Loc} {q q' : Nat} {ok ok' a a' : Bool}
    {sc sc' : MbarScope} (h : EvK P L g w d e) (h' : EvK P L g w d e')
    (hk : e.kind = .wait l q ok a sc) (hk' : e'.kind = .wait l' q' ok' a' sc') :
    l' = l ∧ q' = q := by
  have hs := evK_wait_site h hk
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  obtain ⟨pc', kd'⟩ := e'
  simp only at hk hk' hs
  subst hk hk'
  rcases hs with rfl | rfl | rfl <;> simp [EvK, PollEv] at h h' ⊢ <;>
    exact ⟨h'.1.trans h.1.symm, h'.2.1.trans h.2.1.symm⟩

/-- **Only the exit site fires the exit.** -/
theorem evK_exit {d : D} {e : Event} (h : EvK P L g w d e) (hk : e.kind = .exit) :
    d.site = .exit := by
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases site <;> simp [EvK, PollEv, ArrEv, GWrAt, RdAt, WrAt, GenWrAt, NcEv, TcLdEv, TcStEv] at h ⊢

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: consistent
public section

/-! # The chain of the rescale arm

A site is determined by its pc (`site_pc_inj`: the sites' pcs are a list without repetition), and
the sites before a rescale chunk's store on the block's chain are its wait for the load and its
load (`succOk_rst`, `succOk_rldw`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Wg0.Data

noncomputable section

theorem mem_allSites (s : Site) : s ∈ allSites := by
  cases s <;> first | decide +kernel | (rename_i a; revert a; decide +kernel) |
    (rename_i a b; revert a b; decide +kernel)

theorem site_pc_inj {s t : Site} (h : s.pc = t.pc) : s = t :=
  List.inj_on_of_nodup_map sites_nodup (mem_allSites s) (mem_allSites t) h

theorem succOk_rst {c c' : Control.D} {k : Fin 4} (h : succOk c c' = true)
    (hs : c'.site = .rst k) : c.site = .rldw k := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  case sld a k' => fin_cases k' <;> simp at h
  case pst k' => fin_cases k' <;> simp at h
  case pld k' => fin_cases k' <;> simp at h
  case rstw k' => fin_cases k' <;> simp at h
  case ost k' => fin_cases k' <;> simp at h
  case ost2 c' k' => fin_cases k' <;> simp at h
  case rldw => exact h.symm

theorem succOk_rldw {c c' : Control.D} {k : Fin 4} (h : succOk c c' = true)
    (hs : c'.site = .rldw k) : c.site = .rld k := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := c
  obtain ⟨s', el', a0', l0', l1', cnt', bi', vs', pv', sl', ps', vt'⟩ := c'
  dsimp only at h hs ⊢
  subst hs
  cases s <;> simp [succOk] at h ⊢
  case sld a k' => fin_cases k' <;> simp at h
  case pst k' => fin_cases k' <;> simp at h
  case pld k' => fin_cases k' <;> simp at h
  case rstw k' => fin_cases k' <;> simp at h
  case ost k' => fin_cases k' <;> simp at h
  case ost2 c' k' => fin_cases k' <;> simp at h
  case rld => exact h.symm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # The stage of warpgroup 0's score loads

The two score loads of a block are one of two sites (`sld arm k`, pcs 278 and 280 or 283 and 285):
`arm` is the machine's warp word's comparison with `1`, fixed when the block's fence is passed
(`tcfa`), and carried to the second load. So a step into a score-load site keeps the invariant
"every score-load site's `arm` is that comparison" (`sld_succ`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The `arm` of a score-load site is the warp word's comparison. -/
@[expose]
def SldOk (w : BitVec 64) (d : D) : Prop :=
  ∀ a k, d.site = .sld a k → a = scmpi .gt .s w 1

private theorem getD_not_sld {l : List Site} {n : Nat} {dflt : Site}
    (hl : ∀ x ∈ l, ∀ a k, x ≠ .sld a k) (hd : ∀ a k, dflt ≠ .sld a k) :
    ∀ a k, l.getD n dflt ≠ .sld a k := by
  rw [List.getD_eq_getElem?_getD, List.getD_getElem?]
  split
  · exact hl _ (List.getElem_mem _)
  · exact hd

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **A step keeps the score loads' arm.** -/
theorem sld_succ {d d' : D} {e : Event} (hn : succ P L g w d e = some (some d'))
    (hd : SldOk w d) : SldOk w d' := by
  intro a k hk
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s
  case tcfa =>
    simp only [succ, Option.some.injEq] at hn
    subst hn
    simp only [Site.sld.injEq] at hk
    exact hk.1.symm
  case sld arm k0 =>
    have h0 := hd arm k0 rfl
    have hk0 : k0 = 0 ∨ k0 = 1 := by omega
    rcases hk0 with rfl | rfl <;> simp only [succ, tcLoad] at hn <;> split at hn <;>
      simp only [Option.some.injEq, reduceCtorEq] at hn <;> (try subst hn) <;>
      (try (cases hk; done)) <;> (try simp only [Site.sld.injEq] at hk) <;>
      (try simp only [hk.1] at h0) <;> try exact h0
  all_goals
    simp only [succ, afterSmr, afterSink, afterA, finish, loopEntry, afterObar, nextChunk,
      afterEld, elemNext, afterOst, dataRd, ncWord, poll, tcLoad, advance] at hn
    (try split at hn) <;> (try split at hn) <;> (try split at hn) <;> (try split at hn) <;>
    simp only [Option.some.injEq, reduceCtorEq] at hn <;>
    (try split_ifs at hn) <;> (try subst hn) <;> (try simp only at hk) <;>
      (try (cases hk; done)) <;>
      (try exact absurd hk (getD_not_sld (by simp) (by simp) _ _))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's events by state: the set-up and the block loop

One declaration per site family (`w0_shape`, then the inversion lemma of its instruction). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- The warpgroup's control site predicate and event successor. -/
abbrev controlSites := Control.sites

/-- An event property checked at the site's instruction. -/
@[expose]
def SiteFires (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D)
    (Q : Event → Prop) : Prop :=
  ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
    (controlSites P L g w).AtD d t → (controlSites P L g w).inv d →
    kernel.code[d.site.pc]? = some ins →
    Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o → Q e

/-- Every firing of the site's instruction satisfies the site's event contract. -/
abbrev SiteShape (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) : Prop :=
  SiteFires P L g w d (EvK P L g w d)

theorem shapeAt_smr (d : D) (hs : d.site = .smr) : SiteShape P L g w d := by
  intro t ins e o _ _ hc hf
  have hpc : d.site.pc = 103 := by rw [hs]; rfl
  rw [hpc] at hc hf
  obtain ⟨inst, rfl, _⟩ := Wg0V5.acquire hc hf
  simp only [EvK, hs]
  exact ⟨inst, rfl⟩

theorem shapeAt_nc (d : D) (hs : d.site = .sink ∨ d.site = .lenA ∨ d.site = .lenB) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  rcases hs with hs | hs | hs <;> cases hs <;> w0_shape <;> exact ncLoad_event hf

theorem shapeAt_bwait (d : D) (hs : d.site = .bwait) : SiteShape P L g w d := by
  intro t ins e o _ _ hc hf
  have hpc : d.site.pc = 198 := by rw [hs]; rfl
  rw [hpc] at hc hf
  obtain ⟨rfl, _⟩ := Wg0V5.waitLastStore hc hf
  simp only [EvK, hs]

theorem shapeAt_arrL (d : D) (hs : d.site = .arrL) : SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  exact fires_arrive_reg (by rw [hpc]; decide) (rg 938) hf

theorem shapeAt_arrV (d : D) (hs : d.site = .arrV) : SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  exact fires_arrive_reg (by rw [hpc]; decide) (rg 1000) hf

theorem shapeAt_arrS (d : D) (hs : d.site = .arrS) : SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  exact fires_arrive_reg (by rw [hpc]; decide) (rg 1717) hf

theorem shapeAt_wv (d : D) (hs : d.site = .wv) : SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  exact (pollAtWord (by rw [hpc]; decide) (rg 974) (rg 975) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

theorem shapeAt_wq (d : D) (hs : d.site = .wq) : SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  exact (pollAtWord (by rw [hpc]; decide) (rg 977) (rg 978) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

/-- The barrier-9 sites of the loop (the head and the row exchange). -/
theorem shapeAt_bar9 (hp : Pre P L m) (d : D) (hs : d.site = .bar0 ∨ d.site = .bar2) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  rcases hs with hs | hs <;> cases hs
  · w0_bar9 256 972 973
  · w0_bar9 569 998 999

theorem shapeAt_bar1 (hp : Pre P L m) (d : D) (hs : d.site = .bar1) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  have h := V5.site_bar_sync_n (mla_code% 475) (mla_code% 475)
    (readWord32 (rg 996)) (barW_lt w) (readWord32 (rg 997)) (by decide) hf
  have hcount : (truncBits 32 (Word.i32 64)).toNat = 64 := by decide
  simpa only [hcount, hp.block, Nat.reduceEqDiff, false_or, ↓reduceIte]
    using congrArg Event.kind h.1

/-- The `tcgen05` fences of the loop. -/
theorem shapeAt_tcFence (d : D)
    (hs : d.site = .tcfa ∨ d.site = .rsf ∨ d.site = .tcfb ∨ d.site = .rsfb ∨ d.site = .fpx) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  rcases hs with hs | hs | hs | hs | hs <;> cases hs <;> w0_shape <;>
    (simp only [eventTmpl, Fires] at hf; exact congrArg Event.kind hf.1)

theorem shapeAt_sld (d : D) (hs : ∃ a k, d.site = .sld a k) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨a, k, hs⟩ := hs
  cases hs
  cases a <;> fin_cases k
  · w0_tcld 400 986
  · w0_tcld 432 987
  · w0_tcld 400 984
  · w0_tcld 432 985

theorem shapeAt_rld (d : D) (hs : ∃ c, d.site = .rld c) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c
  · w0_tcld 0 1263
  · w0_tcld 64 1392
  · w0_tcld 128 1521
  · w0_tcld 192 1650

theorem shapeAt_rst (d : D) (hs : ∃ c, d.site = .rst c) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c
  · w0_tcst 0 1263
  · w0_tcst 64 1392
  · w0_tcst 128 1521
  · w0_tcst 192 1650

/-- The Tensor Memory load waits of the loop. -/
theorem shapeAt_ldWait (hp : Pre P L m) (d : D) (hs : d.site = .sldw ∨ ∃ c, d.site = .rldw c) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  rcases hs with hs | ⟨c, hs⟩ <;> cases hs
  · w0_shape
    exact congrArg Event.kind (V5.Domain.fires_tcWaitLd (by rw [hp.block]) hf)
  · fin_cases c <;> w0_shape <;>
      exact congrArg Event.kind (V5.Domain.fires_tcWaitLd (by rw [hp.block]) hf)

theorem shapeAt_rstw (d : D) (hs : ∃ c, d.site = .rstw c) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c <;> w0_shape
  all_goals
    simp only [eventTmpl, tcTmpl] at hf
    split_ifs at hf
    · exact .inl (congrArg Event.kind hf.1)
    · exact .inr ⟨_, congrArg Event.kind hf.1⟩

/-- The shared reads of the loop at their exact words: the valid-mask word (`%r543`), the peer
reads (`%r17` plus the read's offset, two 8-byte elements), the row maxima (`%r14`). -/
theorem shapeAt_rd (d : D) (hs : d.site = .vm ∨ (∃ k, d.site = .pld k) ∨ d.site = .mld) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  rcases hs with hs | ⟨k, hs⟩ | hs <;> cases hs
  · w0_shapeS
    change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact fires_rd_at (rg 1001) rfl rfl (hsub.trans (by change el < 1 at hi; show el = 0; omega)) hf
  · fin_cases k <;> w0_shapeS <;>
    · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
      exact ⟨hi, fires_rd_at (rg 475) (by decide) rfl hsub hf⟩
  · w0_shapeS
    change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact fires_rd_at (rg 472) rfl rfl (hsub.trans (by change el < 1 at hi; show el = 0; omega)) hf

/-- The shared writes of the loop at their exact words: the peer stores (`pstW`, 16 bytes), the
row maximum (`%r13`), the P stores (`%r16` plus the store's offset, four 4-byte elements). -/
theorem shapeAt_wr (d : D) (hs : (∃ k, d.site = .pst k) ∨ d.site = .mst ∨ ∃ k, d.site = .ost k) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  rcases hs with ⟨k, hs⟩ | hs | ⟨k, hs⟩ <;> cases hs
  · fin_cases k <;> w0_shapeS <;>
    · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
      exact fires_wr_at (holds_mem hF (mem_factsFrom (by decide +kernel))) rfl rfl
        (hsub.trans (by change el < 1 at hi; show el = 0; omega)) hf
  · w0_shapeS
    change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    exact fires_wr_at (rg 471) rfl rfl (hsub.trans (by change el < 1 at hi; show el = 0; omega)) hf
  · fin_cases k <;> w0_shapeS <;>
    · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
      exact ⟨hi, fires_wr_at (rg 474) (by decide) rfl hsub hf⟩

theorem shapeAt_vote (d : D) (hs : d.site = .vote) : SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  exact Wg0V5.vote hc (readWord32 (rg 1112)) hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's events by state: the epilogue

One declaration per site family (`w0_shape`, then the inversion lemma of its instruction). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

theorem shapeAt_ebar9 (hp : Pre P L m) (d : D) (hs : d.site = .ebar0 ∨ d.site = .ebar1) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  rcases hs with hs | hs <;> cases hs
  · w0_bar9 1154 1725 1726
  · w0_bar9 1156 1725 1726

theorem shapeAt_obar (hp : Pre P L m) (d : D) (hs : ∃ c, d.site = .obar c) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c
  · w0_bar9 1342 1906 1907
  · w0_bar9 1502 2077 2078
  · w0_bar9 1659 2247 2150
  · w0_bar9 1817 2416 2417

theorem shapeAt_ebar (hp : Pre P L m) (d : D) (hs : d.site = .ebar) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  have h := V5.site_bar_sync_n (mla_code% 1835) (mla_code% 1835)
    (readWord32 (rg 2425)) (by decide) (readWord32 (rg 2426)) (by decide) hf
  have hid : (truncBits 32 (Word.i32 12)).toNat = 12 := by decide
  have hcount : (truncBits 32 (Word.i32 384)).toNat = 384 := by decide
  simpa only [hid, hcount, hp.block, or_true, ↓reduceIte] using congrArg Event.kind h.1

theorem shapeAt_wsv (d : D) (hs : d.site = .wsv) : SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  exact (pollAtWord (by rw [hpc]; decide) (rg 1736) (rg 2954) hf).imp id
    fun ⟨f, he, _⟩ => ⟨f, he⟩

/-- The fences of the epilogue. -/
theorem shapeAt_eFence (d : D) (hs : d.site = .efa ∨ ∃ c, d.site = .ofpx c) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  rcases hs with hs | ⟨c, hs⟩ <;> cases hs
  · w0_shape
    simp only [eventTmpl, Fires] at hf
    exact congrArg Event.kind hf.1
  · fin_cases c <;> w0_shape <;>
      (simp only [eventTmpl, Fires] at hf; exact congrArg Event.kind hf.1)

theorem shapeAt_old (d : D) (hs : ∃ c, d.site = .old c) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c
  · w0_tcld 0 1809
  · w0_tcld 64 1980
  · w0_tcld 128 2150
  · w0_tcld 192 2319

theorem shapeAt_oldw (hp : Pre P L m) (d : D) (hs : ∃ c, d.site = .oldw c) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c <;> w0_shape <;>
    exact congrArg Event.kind (V5.Domain.fires_tcWaitLd (by rw [hp.block]) hf)

/-- The reads of the epilogue (the partner's row sum). -/
theorem shapeAt_eld (d : D) (hs : d.site = .eld) : SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shapeS
  change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
  exact fires_rd_at (rg 472) rfl rfl (hsub.trans (by change el < 1 at hi; show el = 0; omega)) hf

/-- The epilogue's row-sum store at its exact word (`%r13`) and the LSE's global write. -/
theorem shapeAt_ewr (d : D) (hs : d.site = .est ∨ d.site = .lse) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  rcases hs with hs | hs <;> cases hs
  · w0_shapeS
    change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    exact fires_wr_at (rg 471) rfl rfl (hsub.trans (by change el < 1 at hi; show el = 0; omega)) hf
  · w0_shapeS
    change Fires _ (storeTmpl L g t .global _ _ _ _) e o at hf
    exact fires_gwr_at (rg 3574) rfl (hsub.trans (by change el < 1 at hi; show el = 0; omega)) hf

/-- The staging stores of chunk `c` through the staging pointers. -/
theorem shapeAt_ost2 (hp : Pre P L m) (c : Fin 4) (d : D) (hs : ∃ k, d.site = .ost2 c k) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨k, hs⟩ := hs
  cases hs
  fin_cases c <;> fin_cases k <;> w0_shapeS <;>
  · exact ⟨hi, fires_gen_wr_at rfl rfl rfl rfl rfl rfl
      (holds_mem hF (mem_factsFrom (by decide +kernel)))
      (stW_lt hp g (by decide)) rfl hsub (by decide) (by decide) hf⟩

theorem shapeAt_oel (d : D) (hs : ∃ c, d.site = .oel c) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c
  · w0_elect 1350 1912
  · w0_elect 1507 2081
  · w0_elect 1664 2250
  · w0_elect 1822 2420

/-- **An output store's event**: the row of `fires_tensorStore_map`, and for a warp word below `2`
no gather rows and the origin `(128 w + col, 0, %ctaid.x, %ctaid.y)`. -/
private theorem otma_ev (hp : Pre P L m) {t : TState} {rx ry src col : Nat} {X sx y : BitVec 64}
    {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensorStore (.reg 3832) [.reg rx, .reg ry, .reg 459, .reg 460] src 0 none .tile none)) e
      o)
    (hs : t.regs src = some (.bits 32 sx)) (hm : t.regs 3832 = some (.bits 64 y))
    (hx : t.regs rx = some (w32 X)) (hy : t.regs ry = some (w32 (Word.i32 0))) (hcol : col ≤ 320)
    (h2 : t.regs 459 = some (b32 (ctaidX L g))) (h3 : t.regs 460 = some (b32 (ctaidY L g)))
    (hX : w.toNat < 2 → X = BitVec.ofNat 64 (128 * w.toNat + col)) :
    (∃ a s, e.kind = .tensorStore a s ∧ s.sharedBase = smLoc L g sx 0 ∧ a = y.toNat ∧
      ∃ d, L.tensorMaps a = some ⟨s.outer, d⟩ ∧ s.descriptor = d ∧ (w.toNat < 2 → s.rows = none ∧
        BoxOrigin s.origin [128 * w.toNat + col, 0, ctaidX L g, ctaidY L g])) ∨
      ∃ f, e.kind = .ub f := by
  rcases fires_tensorStore_map hs hm hf with ⟨a, s, hk, hss, ha, d, hd, hdd⟩ | h
  · refine .inl ⟨a, s, hk, hss, ha, d, hd, hdd, fun hw => ?_⟩
    have hlt := ctaid_lt hp g
    have hsq := hp.sqLt
    have hb4 := hp.bLt
    have hx' : t.regs rx = some (b32 (128 * w.toNat + col)) := by rw [hx, hX hw]; rfl
    have hy' : t.regs ry = some (b32 0) := by rw [hy]; rfl
    exact tensorStore_origin hf hx' hy' h2 h3 (by omega) (by omega) (by omega) (by omega) hk
  · exact .inr h

open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word in
/-- The coordinate registers of the output stores for a warp word below `2`. -/
private theorem otma_colRegs {w : BitVec 64} (hw : w.toNat < 2) :
    shl w 7 = BitVec.ofNat 64 (128 * w.toNat + 0) ∧
      addi (shl (shl w 1) 6) 64 = BitVec.ofNat 64 (128 * w.toNat + 64) ∧
      addi (shl (shl w 1) 6) 256 = BitVec.ofNat 64 (128 * w.toNat + 256) ∧
      addi (shl (shl w 1) 6) 320 = BitVec.ofNat 64 (128 * w.toNat + 320) := by
  obtain h | h : w.toNat = 0 ∨ w.toNat = 1 := by omega
  · obtain rfl : w = 0 := BitVec.eq_of_toNat_eq (by simpa using h)
    decide
  · obtain rfl : w = 1 := BitVec.eq_of_toNat_eq (by simpa using h)
    decide

theorem shapeAt_otma (hp : Pre P L m) (d : D) (hs : ∃ c, d.site = .otma c) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c <;> w0_shape
  · exact otma_ev hp hf (rg 1913) (rg 3832) (rg 1914) (rg 1915) (by decide) (rg 459) (rg 460)
      fun hw => by obtain ⟨h, -, -, -⟩ := otma_colRegs hw; exact h
  · exact otma_ev hp hf (rg 2082) (rg 3832) (rg 2083) (rg 2084) (by decide) (rg 459) (rg 460)
      fun hw => by obtain ⟨-, h, -, -⟩ := otma_colRegs hw; exact h
  · exact otma_ev hp hf (rg 2251) (rg 3832) (rg 2252) (rg 2253) (by decide) (rg 459) (rg 460)
      fun hw => by obtain ⟨-, -, h, -⟩ := otma_colRegs hw; exact h
  · exact otma_ev hp hf (rg 2421) (rg 3832) (rg 2422) (rg 2423) (by decide) (rg 459) (rg 460)
      fun hw => by obtain ⟨-, -, -, h⟩ := otma_colRegs hw; exact h

theorem shapeAt_commit (d : D) (hs : d.site = .commit) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  exact congrArg Event.kind hf.1

theorem shapeAt_dealloc (d : D) (hs : d.site = .dealloc) :
    SiteShape P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  have ha := readWord32 (L := L) (g := g) (rg 2427)
  have hn := readWord32 (L := L) (g := g) (rg 2428)
  simp only [eventTmpl, tcTmpl, ha, hn, bind, Except.bind, pure, Except.pure] at hf
  have h0 : (truncBits 32 (Word.i32 0)).toNat = 0 := by decide
  have h5 : (truncBits 32 (Word.i32 512)).toNat = 512 := by decide
  simp only [h0, h5] at hf
  split_ifs at hf <;> simp_all [ofExec, Fires, Tmem.validColumns, throw, throwThe,
    MonadExceptOf.throw]

theorem shapeAt_exit (d : D) (hs : d.site = .exit) : SiteShape P L g w d := by
  intro t ins e o _ _ hc hf
  have hp : (Control.sites P L g w).pc d = 3611 := by
    change d.site.pc = 3611
    rw [hs]
    rfl
  simpa only [EvK, hs] using congrArg Event.kind (ReturnV5.fired hp hc hf).1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's events by state

Every event a state of warpgroup 0's control machine fires has the shape of its site (`Ev.lean`):
the site files' obligations, one per site family (`shape`), and the same for the counted machine
with the certified site facts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- The event kind a state of warpgroup 0 fires is its site's. -/
theorem shapeK (hp : Pre P L m) : ∀ {d : D}, SiteFires P L g w d (EvK P L g w d) := by
  intro d
  change SiteShape P L g w d
  cases hs : d.site with
  | smr => exact shapeAt_smr d hs
  | sink => exact shapeAt_nc d (.inl hs)
  | lenA => exact shapeAt_nc d (.inr (.inl hs))
  | lenB => exact shapeAt_nc d (.inr (.inr hs))
  | bwait => exact shapeAt_bwait d hs
  | arrL => exact shapeAt_arrL d hs
  | bar0 => exact shapeAt_bar9 hp d (.inl hs)
  | wv => exact shapeAt_wv d hs
  | wq => exact shapeAt_wq d hs
  | tcfa => exact shapeAt_tcFence d (.inl hs)
  | sld a k => exact shapeAt_sld d ⟨a, k, hs⟩
  | sldw => exact shapeAt_ldWait hp d (.inl hs)
  | tcfb => exact shapeAt_tcFence d (.inr (.inr (.inl hs)))
  | vm => exact shapeAt_rd d (.inl hs)
  | pst k => exact shapeAt_wr d (.inl ⟨k, hs⟩)
  | bar1 => exact shapeAt_bar1 hp d hs
  | pld k => exact shapeAt_rd d (.inr (.inl ⟨k, hs⟩))
  | mst => exact shapeAt_wr d (.inr (.inl hs))
  | bar2 => exact shapeAt_bar9 hp d (.inr hs)
  | arrV => exact shapeAt_arrV d hs
  | mld => exact shapeAt_rd d (.inr (.inr hs))
  | vote => exact shapeAt_vote d hs
  | ost k => exact shapeAt_wr d (.inr (.inr ⟨k, hs⟩))
  | rsf => exact shapeAt_tcFence d (.inr (.inl hs))
  | rld c => exact shapeAt_rld d ⟨c, hs⟩
  | rldw c => exact shapeAt_ldWait hp d (.inr ⟨c, hs⟩)
  | rst c => exact shapeAt_rst d ⟨c, hs⟩
  | rstw c => exact shapeAt_rstw d ⟨c, hs⟩
  | rsfb => exact shapeAt_tcFence d (.inr (.inr (.inr (.inl hs))))
  | fpx => exact shapeAt_tcFence d (.inr (.inr (.inr (.inr hs))))
  | arrS => exact shapeAt_arrS d hs
  | ebar0 => exact shapeAt_ebar9 hp d (.inl hs)
  | est => exact shapeAt_ewr d (.inl hs)
  | ebar1 => exact shapeAt_ebar9 hp d (.inr hs)
  | eld => exact shapeAt_eld d hs
  | lse => exact shapeAt_ewr d (.inr hs)
  | wsv => exact shapeAt_wsv d hs
  | efa => exact shapeAt_eFence d (.inl hs)
  | old c => exact shapeAt_old d ⟨c, hs⟩
  | oldw c => exact shapeAt_oldw hp d ⟨c, hs⟩
  | ost2 c k => exact shapeAt_ost2 hp c d ⟨k, hs⟩
  | ofpx c => exact shapeAt_eFence d (.inr ⟨c, hs⟩)
  | obar c => exact shapeAt_obar hp d ⟨c, hs⟩
  | oel c => exact shapeAt_oel d ⟨c, hs⟩
  | otma c => exact shapeAt_otma hp d ⟨c, hs⟩
  | commit => exact shapeAt_commit d hs
  | ebar => exact shapeAt_ebar hp d hs
  | dealloc => exact shapeAt_dealloc d hs
  | exit => exact shapeAt_exit d hs

/-- **The event a state of warpgroup 0 fires is the event of its site, at its pc.** -/
theorem shape (hp : Pre P L m) : ∀ {d : D}, SiteFires P L g w d (Ev P L g w d) :=
  fun hat hi hc hf => ⟨PTX.Proof.fires_event_pc hf, shapeK hp hat hi hc hf⟩


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's termination measure

The measure of a state is its place capped at `top` (`measure`, at most `top`). Every step the
machine follows from a state with the reference invariant stays (a failed poll) or moves to a
later place (`place_next`): inside a region the site order or the element grows; the set-up
enters block 0 or the epilogue; a block's end (`arrS`) enters the next block or the epilogue
(`place_arrS`, from the block words); the epilogue ends at barrier 12. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- **Warpgroup 0's measure.** -/
@[expose]
def measure (d : D) : Nat := min (place d) top

theorem measure_le (d : D) : measure d ≤ top := Nat.min_le_right _ _

theorem i32_one : (i32 1).toNat = 1 := by decide

/-- **A block's end** moves to the next block's first place or the epilogue. -/
theorem place_arrS {d d' : D} {n : Cnt → Nat} {e : Event} (hJ : RefCore L g d n)
    (hs : d.site = .arrS) (hn : succ P L g w d e = some (some d')) : place d < place d' := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at hs
  subst hs
  unfold RefCore at hJ
  obtain ⟨r, ⟨-, hR, hr, hbi, -⟩, -⟩ := hJ
  simp only [Control.D.words] at hbi hR hr
  subst hbi
  have hb := bi_next (r := r) (by omega)
  simp only [succ, advance] at hn
  have h1 : (W (r + 1)).toNat = r + 1 := toNat_W (by omega)
  have h2 : (W (r + 1 + 1)).toNat = r + 1 + 1 := toNat_W (by omega)
  split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
    simp only [place, regPlace, Site.reg, Site.ord, elOff, h1, hb, h2, wg0Blk0, wg0EpiBlk0,
      loopBase, wg0Off, w0Epi, wg0Org, stride, w0ArrS] <;> omega

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
/-- **Every step the machine follows** stays at a failed poll or moves to a later place. -/
theorem place_next {d d' : D} {n : Cnt → Nat} {e : Event} (hJ : RefCore L g d n)
    (hn : succ P L g w d e = some (some d')) :
    (d' = d ∧ e.counts = false) ∨ place d < place d' := by
  by_cases ha : d.site = .arrS
  · exact .inr (place_arrS hJ ha hn)
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at ha
  have hR := rounds_lt l0 l1
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals first
    | exact absurd rfl ha
    | skip
  all_goals
    simp only [succ, dataRd, tcLoad, ncWord, poll, elemNext, afterSmr, afterSink, afterA,
      finish, afterOst, nextChunk, afterObar, afterEld, loopEntry, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
      Fin.zero_eta, Fin.mk_one] at hn
    repeat' split at hn
    all_goals (simp only [Option.some.injEq, reduceCtorEq] at hn) <;> subst hn <;>
      first
      | (refine .inl ⟨rfl, ?_⟩; exact Event.counts_of_fail (by assumption) (by assumption))
      | (right
         simp only [place, regPlace, Site.reg, Site.ord, elOff, chunkBase, i32_one, endPlace,
           endSlot, wg0Blk0, wg0EpiBlk0, loopBase, wg0Off, w0Epi, wg0Org, stride, blockCap,
           w0ArrL, w0Wv, w0Wq, w0ArrV, w0ArrS, w0Wsv, Fin.isValue, Fin.val_zero, Fin.val_one,
           Fin.val_two]
         omega)

/-- **The measure along a step** between states with the reference invariant: it never falls and
a counted event raises it. -/
theorem measure_step {d d' : D} {n n' : Cnt → Nat} {e : Event} (hJ : RefCore L g d n)
    (hJ' : RefCore L g d' n') (hn : succ P L g w d e = some (some d')) :
    measure d ≤ measure d' ∧ (e.counts = true → measure d < measure d') := by
  have hle := place_le hJ'
  rcases place_next hJ hn with ⟨rfl, hc⟩ | hlt
  · exact ⟨Nat.le_refl _, fun h => by rw [hc] at h; cases h⟩
  · unfold measure
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's P-store sequence

The P stores of a block (`ost k`, element `el`) are consecutive in the machine (positions
`4 k + el`, `0` to `15`), followed by the rest of the block up to its arrival on `soReady`: the
rescale arm's sites, which fire no arrival (position `16`), then the arrival's site `arrS`
(position `17`). A state at a position above `0` follows a state at the position before it, or at
position `16` when it is at `16` (`ppos_pred`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- **The position of a state in its block's P-store sequence**. -/
@[expose]
def ppos (d : D) : Option Nat :=
  match d.site with
  | .ost k => some (4 * k.val + min d.el 3)
  | .rsf | .rld _ | .rldw _ | .rst _ | .rstw _ | .rsfb | .fpx => some 16
  | .arrS => some 17
  | _ => none

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

set_option linter.unusedSimpArgs false in
/-- **The state before a position above `0`** is at the position before it, or at `16` when it is
at `16`. -/
theorem ppos_pred {d d' : D} {e : Event} {q : Nat}
    (hn : succ P L g w d e = some (some d')) (ho : ppos d' = some q) (hq : 0 < q) :
    ∃ p, ppos d = some p ∧ (p + 1 = q ∨ (p = 16 ∧ q = 16)) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals simp only [succ, dataRd, ncWord, poll, tcLoad, afterSmr, afterSink, afterA,
    afterEld, elemNext, loopEntry, advance, afterOst, finish, nextChunk, afterObar] at hn ⊢
  all_goals (repeat' split at hn)
  all_goals simp only [Option.some.injEq, reduceCtorEq] at hn
  all_goals try subst hn
  all_goals try (simp_all [ppos]; done)
  all_goals (simp only [ppos, Option.some.injEq] at ho ⊢; exact ⟨_, rfl, .inl (by omega)⟩)

/-- **The sites of the positions below `16`** are the P stores. -/
theorem ppos_ost {d : D} {p : Nat} (h : ppos d = some p) (hp : p < 16) :
    ∃ k : Fin 4, d.site = .ost k ∧ p = 4 * k.val + min d.el 3 := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp only [ppos, reduceCtorEq, Option.some.injEq] at h
  all_goals first | omega | exact ⟨_, rfl, h.symm⟩

/-- The sequence's sites are at pcs of the role. -/
theorem ppos_pc {d : D} {p : Nat} (h : ppos d = some p) :
    103 ≤ d.site.pc ∧ d.site.pc < 1842 := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp only [ppos, reduceCtorEq] at h
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals simp [Site.pc]

/-- Positions are at most `17`. -/
theorem ppos_le {d : D} {p : Nat} (h : ppos d = some p) : p ≤ 17 := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp only [ppos, reduceCtorEq, Option.some.injEq] at h
  all_goals omega

/-- **No site of the sequence below `17` fires an arrival.** -/
theorem ppos_noArr {d : D} {e : Event} {p : Nat} (h : ppos d = some p) (hp : p ≠ 17)
    (hev : EvK P L g w d e) (l : Loc) (tx n : Nat) (rel : Bool)
    (sc : MbarScope) : e.kind ≠ .arrive l tx n rel sc := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  intro hk
  cases s <;> simp only [ppos, reduceCtorEq, Option.some.injEq] at h
  all_goals try omega
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals simp [EvK, TcLdEv, TcStEv, WrAt] at hev
  all_goals first | (rcases hev with h1 | ⟨f, hf⟩ <;> simp_all) | simp_all

/-- **A P store writes its four bytes** (element `el` of store `k` of thread `t`), or faults. -/
theorem ost_acc {m : Mem0} (hp : Pre P L m) (ht : tidOf L g < 128) {d : D} {k : Fin 4}
    {e : Event} (hs : d.site = .ost k) (hev : EvK P L g (warpW L g) d e)
    (hub : ∀ f, e.kind ≠ .ub f) :
    d.el < 4 ∧ ∃ a bs, e.kind = .wr a bs ∧ a.size = 4 ∧ a.loc = wsLoc L (g / L.block)
      (204800 + 4096 * (tidOf L g / 32 / 2) + 512 * (tidOf L g / 32 % 2) +
        16 * (tidOf L g % 32) + 1024 * k.val + 4 * d.el) := by
  unfold EvK at hev
  rw [hs] at hev
  obtain ⟨hel, hE⟩ := hev
  rcases hE with ⟨a, bs, hk, hl, hz⟩ | ⟨f, hf⟩
  · refine ⟨hel, a, bs, hk, hz, ?_⟩
    change a.loc = (smLoc L g (r16W L g (warpW L g))
      (204800 + 1024 * (k.val : Int))).at (4 * d.el) at hl
    rw [hl, r16_loc hp ht k.isLt]
    simp only [Loc.at, wsLoc, Loc.mk.injEq, true_and]
    omega
  · exact absurd hf (hub f)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's reference invariant: the block's end, and every step

`next_arrS`: the arrival on the softmax-ready slot ends block `r`: the words become block
`r + 1`'s (`cnt_next`, `words_next`, `bi_next`), or, after the last block, the epilogue's with the
last block's score ring. `core_step` joins the sites; `ref_step` is the invariant's step. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

theorem next_arrS : StepRef P L g w .arrS := by
  w0_arr_step
  simp only [Site.reg, Site.idx, Control.D.words, RefAt] at hJ
  obtain ⟨r, hl, ha, hr⟩ := hJ
  obtain ⟨h64, hR, hrR, hbi, hcnt, hvs, hpv, hsl, hps⟩ := hl
  dsimp only at h64 hR hrR hbi hcnt hvs hpv hsl hps
  subst hbi hcnt hvs hpv hsl hps
  obtain ⟨he, hc, hn1⟩ := cnt_next hrR hR
  obtain ⟨hv, hp, hs, hq⟩ := words_next r
  have hacq : ∀ l, V5.SiteMachine.bump cls n e (.acq l) =
      acqCnt (objs L g) (r + 1) 0 none l := fun l => by
    rw [(hb l).1, ha l, acq_next]
  have harr : ∀ l, V5.SiteMachine.bump cls n e (.arrive l) = arrCnt (objs L g) true (r + 1) 0 l :=
    fun l => by
      rw [(hb l).2, hr l, arr_next, so_eq]
  by_cases hlast : r + 1 = rounds l0 l1
  · simp only [advance, he, decide_eq_true hlast, ↓reduceIte, hc, hn1] at hn
    simp only [hlast, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte] at hn
    obtain rfl := some_some_eq hn
    simp only [Site.reg, Site.idx, Control.D.words, RefAt, EpiOk, ← hlast, Nat.add_sub_cancel]
    refine ⟨?_, hacq, harr⟩
    constructor <;> trivial
  · simp only [advance, he, hlast, decide_false, Bool.false_eq_true, ↓reduceIte, hc, hn1, ne_eq,
      not_false_eq_true, decide_true, hv, hp, hs, hq, bi_next (by omega : r < 2 ^ 26)] at hn
    obtain rfl := some_some_eq hn
    simp only [Site.reg, Site.idx, Control.D.words, RefAt]
    exact ⟨r + 1, ⟨h64, hR, by dsimp only; omega, rfl, rfl, rfl, rfl, rfl, rfl⟩, hacq, harr⟩

/-- **`RefCore` is kept by every step** on an event of the state's kind that is not undefined
behaviour. -/
theorem core_step (hb : scmp .ge .s (r2W L g) (pw P.b) = false) {d d' : D} {n : Cnt → Nat}
    {e : Event} (hpc : inRole e = true)
    (hu : ∀ f, e.kind ≠ .ub f) (hJ : RefCore L g d n) (hev : EvK P L g w d e)
    (hn : succ P L g w d e = some (some d')) : RefCore L g d' (V5.SiteMachine.bump cls n e) := by
  have h : StepRef P L g w d.site := by
    cases hs : d.site.mb
    · exact next_plain hb hs
    · revert hs
      cases d.site <;> intro hs <;> simp only [Site.mb, Bool.false_eq_true] at hs
      · exact next_arrL
      · exact next_wv
      · exact next_wq
      · exact next_arrV
      · exact next_arrS
      · exact next_wsv
  exact h d n e d' rfl hpc hu hJ hev hn

/-- Every site but the return is in the role's code. -/
theorem Site.pc_lt (s : Site) (hs : s ≠ .exit) : 103 ≤ s.pc ∧ s.pc < 1842 := by
  cases s with
  | sld a k => revert a k; decide
  | pst k | pld k => revert k; decide
  | ost c | rld c | rldw c | rst c | rstw c | old c | oldw c | ofpx c | obar c | oel c
    | otma c => revert c; decide
  | ost2 c k => revert c k; decide
  | exit => exact absurd rfl hs
  | _ => exact ⟨by decide, by decide⟩

/-- An event the machine follows is at a pc of the role. -/
theorem inRole_of_next {d d' : D} {e : Event} (hpc : e.pc = d.site.pc)
    (hn : succ P L g w d e = some (some d')) : inRole e = true := by
  have hx : d.site ≠ .exit := by
    intro h
    simp [succ, h] at hn
  have := Site.pc_lt _ hx
  simp only [inRole, hpc, decide_eq_true_eq]
  omega

/-- **The reference invariant is kept by every step** the machine follows. -/
theorem ref_step {m : Mem0} (hp : Pre P L m) {d d' : D} {n : Cnt → Nat} {e : Event}
    (hJ : Ref P L g d n) (hev : Ev P L g w d e) (hok : LenOk P L g d e)
    (hn : succ P L g w d e = some (some d')) :
    Ref P L g d' (V5.SiteMachine.bump cls n e) := by
  intro h0
  have hn0 : n .ub = 0 := by
    simp only [V5.SiteMachine.bump] at h0
    omega
  have hpc := inRole_of_next hev.1 hn
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    simp [V5.SiteMachine.bump, cls, hpc, kindOf, hf] at h0
  · obtain ⟨hc, hl, hB⟩ := hJ hn0
    have hb := batch_in hp g
    exact ⟨core_step hb hpc (fun f h => hu ⟨f, h⟩) hc hev.2 hn, launch_step hp hl hok hn,
      bar_step hb hpc (fun f h => hu ⟨f, h⟩) hc hB hev.2 hn⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Comparing warpgroup 0's collective counts by place

For `d` at a collective site and `s` at a place no earlier, both of one CTA (the same blocks):

* `vOrd_le_of`: `s` has made at least `d`'s votes;
* `tcOrd_le_of`: with `H` the arms of the blocks by the vote results `V` (`hH`) and both vote
  words `V`'s (`VtOk`), `s` has made more collectives than `d`, or as many when it is at `d`'s
  place, itself at a collective site.

The proof reads both states as a region, a block and an order (`form`), and the collective sites
by their order (`tc_sites`, `tc_of_ord`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {L : Launch} {g g' : Nat}

/-- The order of a state in its region. -/
abbrev oo (d : D) : Nat := d.site.ord + elOff d

/-- The base of the epilogue's counts. -/
abbrev eb (d : D) (H : Nat → Nat) : Nat := 3 * rounds d.l0 d.l1 + 16 * H (rounds d.l0 d.l1)

/-- **A state as a region, block and order.** -/
private theorem form {d : D} {n : Cnt → Nat} (hJ : RefCore L g d n) :
    (d.site.reg = .setup ∧ place d ≤ 5) ∨
    (∃ r, d.site.reg = .loop ∧ r < rounds d.l0 d.l1 ∧ d.bi.toNat = r + 1 ∧
      scmpi .eq .b d.bi 1 = decide (r = 0) ∧
      place d = wg0Blk0 + stride * r + oo d ∧ oo d ≤ 77 ∧ vOrd d = r +
        (if 38 < d.site.ord then 1 else 0) ∧
      ∀ w H, tcOrd w d H = 3 * r + 16 * H r + locL (oo d) (armV d)) ∨
    (d.site.reg = .epi ∧ d.site ≠ .ebar ∧ place d = wg0EpiBlk0 + stride * rounds d.l0 d.l1 + oo d ∧
      oo d ≤ 162 ∧ vOrd d = rounds d.l0 d.l1 ∧ ∀ w H, tcOrd w d H = eb d H + locE (oo d)) ∨
    (d.site.reg ≠ .setup ∧ vOrd d = rounds d.l0 d.l1 ∧ ∀ w H,
      (d.site = .ebar ∧ place d = endPlace ∧ tcOrd w d H = eb d H + 8) ∨
      (d.site = .dealloc ∧ place d = endPlace + 1 ∧
        tcOrd w d H = eb d H + 8 - (if scmpi .ne .b w 0 then 1 else 0)) ∨
      (d.site = .exit ∧ place d = endPlace + 2 ∧
        tcOrd w d H = eb d H + 8 + (if scmpi .ne .b w 0 then 0 else 1))) := by
  have he := elOff_le d
  have ho := ord_epi_le d.site
  by_cases hx : d.site = .ebar ∨ d.site = .dealloc ∨ d.site = .exit
  · refine .inr (.inr (.inr ⟨?_, ?_, fun w H => ?_⟩))
    · rcases hx with h | h | h <;> simp [h, Site.reg]
    · rcases hx with h | h | h <;> simp [vOrd, h, Site.reg]
    · rcases hx with h | h | h <;> simp [tcOrd, place, h]
  push Not at hx
  have hp := place_reg hx
  obtain ⟨h1, h2, h3⟩ := hx
  cases hk : d.site.reg with
  | setup => exact .inl ⟨rfl, by rw [hp, hk]; exact (setup_tab _ hk).1⟩
  | loop =>
    simp only [RefCore, hk, RefAt, Control.D.words] at hJ
    obtain ⟨r, hl, -⟩ := hJ
    obtain ⟨-, hR, hr, hbi, -⟩ := hl
    dsimp only at hR hr hbi
    have hb : d.bi.toNat = r + 1 := by rw [hbi]; exact toNat_W (by omega)
    refine .inr (.inl ⟨r, rfl, hr, hb, ?_, ?_, ?_, ?_, fun w H => ?_⟩)
    · rw [hbi, scmpi_eq_b_W (by omega) (by omega) (by omega)]; simp
    · rw [hp, hk, regPlace, hb]; simp only [oo, Nat.add_sub_cancel]; omega
    · have := ord_loop_le _ hk; simp only [oo]; omega
    · simp [vOrd, hk, hb]
    · clear hbi; unfold tcOrd; rw [hb]; split <;> simp_all [oo]
  | epi =>
    refine .inr (.inr (.inl ⟨rfl, h1, by rw [hp, hk, regPlace]; simp only [oo]; omega,
      by simp only [oo]; omega, by simp [vOrd, hk],
      fun w H => by unfold tcOrd; split <;> simp_all [oo, eb]⟩))
  | fin => rcases fin_tab _ hk with h | h <;> contradiction

/-- **The collective sites by their order**: the block's score loads and wait and its arm, the
epilogue's chunk loads and waits, the deallocation. -/
private theorem tc_sites {d : D} (h : d.site.isTc = true) :
    (d.site.reg = .loop ∧ elOff d = 0 ∧ (d.site.isArm = false ∧ 4 ≤ d.site.ord ∧ d.site.ord ≤ 6 ∨
      d.site.isArm = true ∧ 56 ≤ d.site.ord ∧ d.site.ord ≤ 71)) ∨
    (d.site.reg = .epi ∧ d.site ≠ .ebar ∧ elOff d = 0 ∧
      ∃ c < 4, d.site.ord = 7 + 38 * c ∨ d.site.ord = 8 + 38 * c) ∨ d.site = .dealloc := by
  obtain ⟨s, el⟩ := d
  cases s <;> simp only [Site.isTc, Bool.false_eq_true] at h <;>
    simp only [Site.reg, Site.ord, Site.isArm, elOff, chunkBase, reduceCtorEq, true_and,
      false_and, or_false, false_or, Bool.true_eq_false, ne_eq, not_false_eq_true]
  all_goals first
    | (rename_i k; have := k.isLt; omega)
    | (rename_i c; exact ⟨c.val, c.isLt, by omega⟩)
    | omega

set_option linter.unusedTactic false in
/-- **A site at a collective order is collective.** -/
private theorem tc_of_ord {d : D} :
    (d.site.reg = .loop → (4 ≤ oo d ∧ oo d ≤ 6 ∨ 56 ≤ oo d ∧ oo d ≤ 71) →
      d.site.isTc = true ∧ (56 ≤ oo d → d.site.isArm = true)) ∧
    (d.site.reg = .epi → d.site ≠ .ebar → (∃ c < 4, oo d = 7 + 38 * c ∨ oo d = 8 + 38 * c) →
      d.site.isTc = true) := by
  obtain ⟨s, el⟩ := d
  cases s <;> simp only [Site.reg, Site.ord, Site.isArm, Site.isTc, elOff, chunkBase, oo,
    reduceCtorEq, false_implies, and_true, true_and, implies_true, forall_const,
    w0Wv, w0Wq, w0ArrV, w0ArrS, w0ArrL, w0Wsv, ne_eq, not_true_eq_false, not_false_eq_true]
  all_goals first
    | (intro h; omega)
    | (rintro ⟨c', hc, h | h⟩ <;> omega)
    | (rename_i k; have := k.isLt; intro h; omega)

/-- **A collective state as a region, block and order.** -/
private theorem dform {d : D} {n : Cnt → Nat} (hJ : RefCore L g d n) (htc : d.site.isTc = true) :
    (∃ r, d.site.reg = .loop ∧ r < rounds d.l0 d.l1 ∧ d.bi.toNat = r + 1 ∧
      scmpi .eq .b d.bi 1 = decide (r = 0) ∧ place d = wg0Blk0 + stride * r + d.site.ord ∧
      vOrd d = r + (if 38 < d.site.ord then 1 else 0) ∧ oo d = d.site.ord ∧
      (∀ w H, tcOrd w d H = 3 * r + 16 * H r + locL d.site.ord (armV d)) ∧
      (d.site.isArm = false ∧ 4 ≤ d.site.ord ∧ d.site.ord ≤ 6 ∨
        d.site.isArm = true ∧ 56 ≤ d.site.ord ∧ d.site.ord ≤ 71)) ∨
    (place d = wg0EpiBlk0 + stride * rounds d.l0 d.l1 + d.site.ord ∧ vOrd d = rounds d.l0 d.l1 ∧
      (∀ w H, tcOrd w d H = eb d H + locE d.site.ord) ∧
      ∃ c < 4, d.site.ord = 7 + 38 * c ∨ d.site.ord = 8 + 38 * c) ∨
    (d.site = .dealloc ∧ place d = endPlace + 1 ∧ vOrd d = rounds d.l0 d.l1 ∧
      ∀ w H, tcOrd w d H = eb d H + 8 - (if scmpi .ne .b w 0 then 1 else 0)) := by
  rcases tc_sites htc with ⟨hk, he, hc⟩ | ⟨hk, hb, he, hc⟩ | hd
  · rcases form hJ with ⟨h, -⟩ | ⟨r, -, hr, hb, hq, hp, -, hv, ht⟩ | ⟨h, -⟩ | ⟨-, -, hE⟩
    · simp [hk] at h
    · simp only [oo, he, Nat.add_zero] at hp ht
      exact .inl ⟨r, hk, hr, hb, hq, hp, hv, by simp [oo, he], fun w H => by rw [ht], hc⟩
    · simp [hk] at h
    · rcases hE 0 (fun _ => 0) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, Site.reg] at hk
  · rcases form hJ with ⟨h, -⟩ | ⟨r, h, -⟩ | ⟨-, -, hp, -, hv, ht⟩ | ⟨-, hv, hE⟩
    · simp [hk] at h
    · simp [hk] at h
    · simp only [oo, he, Nat.add_zero] at hp ht
      exact .inr (.inl ⟨hp, hv, fun w H => by rw [ht], hc⟩)
    · rcases hE 0 (fun _ => 0) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp_all [Site.reg]
  · rcases form hJ with ⟨h, -⟩ | ⟨r, h, -⟩ | ⟨h, -⟩ | ⟨-, hv, hE⟩
    all_goals try simp [hd, Site.reg] at h
    refine .inr (.inr ⟨hd, ?_, hv, fun w H => ?_⟩)
    · rcases hE 0 (fun _ => 0) with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ <;> simp_all
    · rcases hE w H with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ <;> simp_all

/-- A collective site is off the set-up. -/
theorem tc_reg {d : D} (h : d.site.isTc = true) : d.site.reg ≠ .setup := by
  rcases tc_sites h with ⟨hk, -⟩ | ⟨hk, -⟩ | hk <;> rw [hk] <;> simp [Site.reg]

/-- Off the set-up both lengths are loaded. -/
theorem lens_two {s : Site} (h : s.reg ≠ .setup) : 2 ≤ s.lens := by
  cases s <;> simp_all [Site.reg, Site.lens]

/-- **The collectives before a state read the arms only up to its votes.** -/
theorem tcOrd_congr {w : BitVec 64} {d : D} {H H' : Nat → Nat} (h : ∀ r ≤ vOrd d, H r = H' r) :
    tcOrd w d H = tcOrd w d H' := by
  have hR : d.site.reg ≠ .setup → d.site.reg ≠ .loop →
      H (rounds d.l0 d.l1) = H' (rounds d.l0 d.l1) := fun h1 h2 => by
    apply h; unfold vOrd; split <;> simp_all
  have hL : d.site.reg = .loop → H (d.bi.toNat - 1) = H' (d.bi.toNat - 1) := fun h1 => by
    apply h; simp only [vOrd, h1]; omega
  unfold tcOrd
  split
  all_goals first
    | (split
       · rfl
       · rename_i hk; rw [hL hk]
       · rename_i hk1 hk2; rw [hR (by simp_all) (by simp_all)])
    | (rename_i hs; rw [hR (by simp [hs, Site.reg]) (by simp [hs, Site.reg])])

section
variable {d s : D} {n n' : Cnt → Nat} (hJd : RefCore L g d n) (hJs : RefCore L g' s n')
  (hR : s.site.reg ≠ .setup → rounds s.l0 s.l1 = rounds d.l0 d.l1) (htc : d.site.isTc = true)
  (hle : place d ≤ place s)
include hJd hJs hR htc hle

/-- **A lane no earlier than a collective state has made at least its votes.** -/
theorem vOrd_le_of : vOrd d ≤ vOrd s := by
  have h26 := rounds_lt d.l0 d.l1
  have he := elOff_le s
  rcases form hJs with ⟨hs, hp'⟩ | ⟨r', hs, hr', -, -, hp', ho', hv', -⟩ |
      ⟨hs, -, hp', -, hv', -⟩ | ⟨hs, hv', hE⟩ <;>
    rcases dform hJd htc with ⟨r, -, hr, -, -, hp, hv, -, -, hc⟩ | ⟨hp, hv, -, c, hc, ho⟩ |
      ⟨-, hp, hv, -⟩ <;>
    simp only [wg0Blk0, wg0EpiBlk0, stride, loopBase, wg0Off, w0Epi, wg0Org, endPlace, endSlot,
      blockCap, oo] at *
  all_goals have hRR := hR
  all_goals simp only [hs, ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hRR
  all_goals (try split_ifs at hv hv')
  all_goals omega

set_option linter.unusedSimpArgs false in
/-- **A lane no earlier than a collective state has made more collectives**, or as many at the
state's place, itself at a collective site; `H` counts the arms by the vote results `V`. -/
theorem tcOrd_le_of {w : BitVec 64} {H : Nat → Nat} {V : Nat → Bool}
    (hH : ∀ r, H (r + 1) = H r + if r ≠ 0 ∧ V r = true then 1 else 0)
    (hVd : VtOk d V) (hVs : VtOk s V) (had : ArmOk d)
    (hD : s.site = .dealloc → scmpi .ne .b w 0 = false) :
    place d < place s ∧ tcOrd w d H + 1 ≤ tcOrd w s H ∨
      place s = place d ∧ s.site.isTc = true ∧ tcOrd w d H ≤ tcOrd w s H := by
  have hmono : ∀ a b, a ≤ b → H a ≤ H b := fun a b hab => by
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (by rw [Nat.succ_eq_add_one, hH]; omega)
  have h26 := rounds_lt d.l0 d.l1
  have he := elOff_le s
  have hT := tc_of_ord (d := s)
  have hRR := hR
  rcases form hJs with ⟨hs, hp'⟩ | ⟨r', hs, hr', hb', hq', hp', ho', -, ht'⟩ |
      ⟨hs, hb', hp', ho', -, ht'⟩ | ⟨hs, -, hE⟩ <;>
    simp only [hs, ne_eq, reduceCtorEq, not_false_eq_true, forall_const] at hRR
  all_goals rcases dform hJd htc with ⟨r, hk, hr, hb, hq, hp, -, -, ht, hc⟩ |
    ⟨hp, -, ht, c, hc, ho⟩ | ⟨hd, hp, -, ht⟩
  all_goals simp only [wg0Blk0, wg0EpiBlk0, stride, loopBase, wg0Off, w0Epi, wg0Org, endPlace,
    endSlot, blockCap, oo, eb] at *
  all_goals try (exfalso; omega)
  -- the arm of `d`'s block runs when `d` is in it, and `d`'s block adds at most its arm
  all_goals try (
    have hA : d.site.isArm = true → armV d = true ∧ r ≠ 0 ∧ V r = true := fun h => by
      have hv := had h
      have hvt := hVd hk (by
        rcases hc with ⟨h', -⟩ | ⟨-, h', -⟩
        · simp_all
        · omega)
      simp only [hb, Nat.add_sub_cancel] at hvt
      simp only [armV, hq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
        Bool.not_eq_false] at hv
      exact ⟨had h, hv.1, by rw [← hvt]; simpa using hv.2⟩
    have hstep :
        3 * r + 16 * H r + locL d.site.ord (armV d) + 1 ≤ 3 * (r + 1) + 16 * H (r + 1) := by
      have h1 := hH r
      rcases hc with ⟨h0, h4, h6⟩ | ⟨h0, h56, h71⟩
      · have := hmono r (r + 1) (by omega)
        cases armV d <;> simp only [locL, Bool.false_eq_true, ↓reduceIte] <;> omega
      · obtain ⟨h2, h3, h4⟩ := hA h0
        simp only [h2, locL, h3, h4, ne_eq, not_false_eq_true, and_self, ite_true] at h1 ⊢
        omega)
  · -- `s` in the loop
    by_cases hrr : r < r'
    · have := hmono (r + 1) r' (by omega)
      left; rw [ht, ht']; omega
    obtain rfl : r = r' := by omega
    have hvs : 38 < s.site.ord → s.vt = V r := fun h => by
      have := hVs hs h; rwa [hb', Nat.add_sub_cancel] at this
    rcases hc with ⟨h0, h4, h6⟩ | ⟨h0, h56, h71⟩
    · by_cases ho : d.site.ord < s.site.ord + elOff s
      · left; rw [ht, ht']
        refine ⟨by omega, ?_⟩
        cases armV d <;> cases armV s <;> simp only [locL, Bool.false_eq_true, ↓reduceIte] <;>
          omega
      · right; refine ⟨by omega, (hT.1 hs (by omega)).1, ?_⟩
        rw [ht, ht']
        cases armV d <;> cases armV s <;> simp only [locL, Bool.false_eq_true, ↓reduceIte] <;>
          omega
    · obtain ⟨h2, h3, h4⟩ := hA h0
      have h5 : armV s = true := by
        simp only [armV, hq', hvs (by omega), h3, h4, decide_false, Bool.not_true,
          Bool.or_false, Bool.not_false]
      by_cases ho : d.site.ord < s.site.ord + elOff s
      · left; rw [ht, ht', h2, h5]; simp only [locL, ↓reduceIte]; omega
      · right; refine ⟨by omega, (hT.1 hs (by omega)).1, ?_⟩
        rw [ht, ht', h2, h5]; simp only [locL, ↓reduceIte]; omega
  · -- `s` in the epilogue, `d` in the loop
    have := hmono (r + 1) (rounds s.l0 s.l1) (by omega)
    left; rw [ht, ht']; omega
  · -- both in the epilogue
    rw [hRR] at hp'
    by_cases hlt : d.site.ord < s.site.ord + elOff s
    · left; rw [ht, ht', hRR]; refine ⟨by omega, ?_⟩
      simp only [locE]; omega
    · right; refine ⟨by omega, hT.2 hs hb' ⟨c, hc, by omega⟩, ?_⟩
      rw [ht, ht', hRR]; simp only [locE]; omega
  all_goals rcases hE w H with ⟨hx, hpx, htx⟩ | ⟨hx, hpx, htx⟩ | ⟨hx, hpx, htx⟩
  all_goals simp only [endPlace, endSlot, loopBase, stride, blockCap, wg0Org, hRR] at hpx htx
  all_goals try simp only [hD hx, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at htx
  all_goals try (exfalso; omega)
  all_goals first
    | (have := hmono (r + 1) (rounds d.l0 d.l1) (by omega); left; rw [ht, htx]; omega)
    | (left; rw [ht, htx]; refine ⟨by omega, ?_⟩; simp only [locE]; omega)
    | (right; refine ⟨by omega, by rw [hx]; rfl, ?_⟩; rw [ht, htx]; omega)
    | (left; rw [ht, htx]; refine ⟨by omega, ?_⟩; split_ifs <;> omega)


end

/-- **A collective site is determined by its order**, up to the score loads' arm. -/
theorem tc_ord_inj {s s' : Site} (h : s.isTc = true) (h' : s'.isTc = true)
    (ho : s.ord = s'.ord) : s = s' ∨ ∃ a a' k, s = .sld a k ∧ s' = .sld a' k := by
  cases s <;> simp only [Site.isTc, Bool.false_eq_true] at h <;>
    cases s' <;> simp only [Site.isTc, Bool.false_eq_true] at h' <;>
    simp only [Site.ord, chunkBase] at ho
  all_goals first
    | omega
    | exact .inl rfl
    | exact .inr ⟨_, _, _, rfl, by congr 1; ext; omega⟩
    | exact .inl (by congr 1; ext; omega)

/-- **Two collective states of one CTA at one place are at one site**, up to the score loads'
arm (equal in a warp, `sld_succ`). -/
theorem tc_place_inj {d s : D} {n n' : Cnt → Nat} (hJd : RefCore L g d n)
    (hJs : RefCore L g' s n') (hR : rounds s.l0 s.l1 = rounds d.l0 d.l1)
    (htc : d.site.isTc = true) (hts : s.site.isTc = true) (hp : place d = place s) :
    d.site = s.site ∨ ∃ a a' k, d.site = .sld a k ∧ s.site = .sld a' k := by
  have h26 := rounds_lt d.l0 d.l1
  rcases dform hJd htc with ⟨r, -, hr, -, -, hp1, -, -, -, hc⟩ | ⟨hp1, -, -, c, hc, ho⟩ |
      ⟨hd, hp1, -, -⟩ <;>
    rcases dform hJs hts with ⟨r', -, hr', -, -, hp2, -, -, -, hc'⟩ | ⟨hp2, -, -, c', hc', ho'⟩ |
      ⟨hd', hp2, -, -⟩ <;>
    rw [hp1, hp2] at hp <;>
    simp only [wg0Blk0, wg0EpiBlk0, stride, loopBase, wg0Off, w0Epi, wg0Org, endPlace,
      endSlot, blockCap, hR] at *
  all_goals first
    | (exfalso; omega)
    | exact tc_ord_inj htc hts (by omega)
    | exact .inl (hd.trans hd'.symm)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Comparing warpgroup 0's places with a state at the vote

For `d` at the vote site and `s` a state of a lane of the same CTA that has made at most `d`'s
votes and is not at the vote with as many, `s` is at an earlier place (`vote_place_lt`): before
the vote in the same block (the sites of order below 38), or in an earlier block, or in the
set-up. A state at the vote has made fewer votes than the CTA's blocks (`vote_lt_rounds`), a state
at the exit exactly as many (`vOrd_exit`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {L : Launch} {g g' : Nat}

/-- A state of the loop is block `r`'s, `r` below the block count. -/
theorem loop_form {d : D} {n : Cnt → Nat} (hJ : RefCore L g d n) (hk : d.site.reg = .loop) :
    ∃ r, r < rounds d.l0 d.l1 ∧ d.bi.toNat = r + 1 := by
  simp only [RefCore, hk, RefAt, Control.D.words] at hJ
  obtain ⟨r, hl, -⟩ := hJ
  obtain ⟨-, hR, hr, hbi, -⟩ := hl
  dsimp only at hR hr hbi
  exact ⟨r, hr, by rw [hbi]; exact toNat_W (by omega)⟩

/-- **A state at the vote has made fewer votes than there are blocks.** -/
theorem vote_lt_rounds {d : D} {n : Cnt → Nat} (hJ : RefCore L g d n) (hd : d.site = .vote) :
    vOrd d < rounds d.l0 d.l1 := by
  obtain ⟨r, hr, hb⟩ := loop_form hJ (by rw [hd]; rfl)
  simp only [vOrd, hd, Site.reg, Site.ord, hb, Nat.lt_irrefl, ite_false]
  omega

/-- **A state at the exit has made one vote per block.** -/
theorem vOrd_exit {d : D} (hd : d.site = .exit) : vOrd d = rounds d.l0 d.l1 := by
  simp [vOrd, hd, Site.reg]

/-- A site of the loop before the vote, at an order up to the vote's, is at an order below it. -/
theorem oo_pre_vote {d : D} (hk : d.site.reg = .loop) (ho : d.site.ord ≤ 38)
    (hv : d.site ≠ .vote) : d.site.ord + elOff d < 38 := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp only [Site.reg, Site.ord, elOff, reduceCtorEq, ne_eq, not_true_eq_false,
    w0Wv, w0Wq, w0ArrV, w0ArrS] at hk ho hv ⊢ <;>
    (try have := ‹Fin _›.isLt) <;> omega

/-- **A lane no later than a vote state with as many votes is earlier**: the state `s` has made at
most `d`'s votes, and it is not at a vote with as many. -/
theorem vote_place_lt {d s : D} {n : Cnt → Nat} {n' : Cnt → Nat} (hJd : RefCore L g d n)
    (hJs : RefCore L g' s n') (hd : d.site = .vote)
    (hR : s.site.reg ≠ .setup → rounds s.l0 s.l1 = rounds d.l0 d.l1)
    (hv : vOrd s ≤ vOrd d) (hne : ¬ (vOrd s = vOrd d ∧ s.site = .vote)) :
    place s < place d := by
  obtain ⟨r, hr, hb⟩ := loop_form hJd (by rw [hd]; rfl)
  have hpd : place d = wg0Blk0 + stride * r + 38 := by
    have hx : d.site ≠ .ebar ∧ d.site ≠ .dealloc ∧ d.site ≠ .exit := by
      rw [hd]; simp
    rw [place_reg hx]
    simp only [regPlace, hd, Site.reg, Site.ord, elOff, hb, Nat.add_sub_cancel]
  have hvd : vOrd d = r := by
    simp only [vOrd, hd, Site.reg, Site.ord, hb, Nat.lt_irrefl, ite_false]; omega
  have he := elOff_le s
  have hx : s.site.reg ≠ .loop → s.site.reg ≠ .setup → False := by
    intro h1 h2
    have := hR h2
    have h3 : vOrd s = rounds s.l0 s.l1 := by
      unfold vOrd; split <;> simp_all
    omega
  by_cases hs0 : s.site.reg = .setup
  · have hxs : s.site ≠ .ebar ∧ s.site ≠ .dealloc ∧ s.site ≠ .exit := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [h, Site.reg] at hs0
    rw [place_reg hxs, hs0, regPlace, hpd]
    have := (setup_tab _ hs0).1
    simp only [wg0Blk0, loopBase, wg0Off, wg0Org, stride]
    omega
  by_cases hs1 : s.site.reg = .loop
  · obtain ⟨r', hr', hb'⟩ := loop_form hJs hs1
    have hxs : s.site ≠ .ebar ∧ s.site ≠ .dealloc ∧ s.site ≠ .exit := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp [h, Site.reg] at hs1
    rw [place_reg hxs, hs1, regPlace, hpd]
    have hvs : vOrd s = r' + (if 38 < s.site.ord then 1 else 0) := by
      simp only [vOrd, hs1, hb']; omega
    have hlt := ord_loop_le s.site hs1
    simp only [hb', Nat.add_sub_cancel]
    by_cases hc : r' < r
    · have : stride * r' + stride ≤ stride * r := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
      simp only [stride] at this ⊢
      omega
    · have hrr : r' = r := by
        split_ifs at hvs <;> omega
      subst hrr
      have ho : s.site.ord ≤ 38 := by split_ifs at hvs <;> omega
      have hsv : s.site ≠ .vote := fun h => hne ⟨by omega, h⟩
      have := oo_pre_vote hs1 ho hsv
      omega
  · exact (hx hs1 hs0).elim

set_option maxRecDepth 100000 in
/-- **The only site at pc 578 is the vote.** -/
theorem site_vote_of_pc {s : Site} (h : s.pc = 578) : s = .vote := by
  revert h
  cases s <;> first
    | decide
    | (rename_i a; revert a; decide)
    | (rename_i a b; revert a b; decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's mbarrier words as the named objects

The shared words of the role's mbarrier registers (`Ev.lean`) and the reference invariant's
objects (`Ref.lean`) are the mbarriers of the families of `Iface/Sync.lean` in the thread's CTA
(`MbarRow.loc`): `arrW` the last-store barrier, the valid-mask ring's slot `j` (`vReadyW`,
`vFreeW`) `coordReady j` and `coordFree j`, the score ring's slot `b` (`qkW`, `soW`, `svW`)
`qkDone b`, `soReady b` and `svDone b`. A site that is none of the six mbarrier sites fires no
event that names an mbarrier (`evK_noMbarOf`); the parity words read as their parity (`parW_W`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A word `c` bytes above the shared base names the object at offset `c`. -/
theorem smLoc_base (hp : Pre P L m) {c : Nat} (hc : c ≤ 222944) :
    smLoc L g (addi (sbw L) c) 0 = ⟨.shared, g / L.block, L.sharedBase + c⟩ := by
  have hb := sharedBase_lt hp
  simp only [smLoc, addi, r32, i32, sbw, truncBits, BitVec.toNat_ofNat, BitVec.toNat_add,
    BitVec.toNat_ofInt, Loc.mk.injEq, true_and]
  omega

/-- Slot `j`'s word `c` bytes above the shared base names the object at offset `c + 8 j`. -/
theorem smLoc_slotW (hp : Pre P L m) {j c : Nat} (hj : j < 4) (hc : c + 8 * j ≤ 222944) :
    smLoc L g (slotW L (W j) c) 0 = ⟨.shared, g / L.block, L.sharedBase + (c + 8 * j)⟩ := by
  have hb := sharedBase_lt hp
  interval_cases j <;>
  simp only [smLoc, slotW, addi, add32, shl, r32, i32, sbw, W, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_shiftLeft, Loc.mk.injEq, true_and] <;>
  simp <;> omega

theorem arr_loc (hp : Pre P L m) : smLoc L g (arrW L) 0 = loc L g .lastStoreDone :=
  smLoc_base hp (by decide)

theorem vReady_loc (hp : Pre P L m) (j : Fin 4) :
    smLoc L g (slotW L (W j.val) 222840) 0 = loc L g (.coordReady j) :=
  smLoc_slotW (c := 222840) hp j.isLt (by omega)

theorem vFree_loc (hp : Pre P L m) (j : Fin 4) :
    smLoc L g (slotW L (W j.val) 222872) 0 = loc L g (.coordFree j) :=
  smLoc_slotW (c := 222872) hp j.isLt (by omega)

theorem qk_loc (hp : Pre P L m) (b : Fin 2) :
    smLoc L g (slotW L (W b.val) 222904) 0 = loc L g (.qkDone b) :=
  smLoc_slotW (c := 222904) hp (by omega) (by omega)

theorem so_loc (hp : Pre P L m) (b : Fin 2) :
    smLoc L g (slotW L (W b.val) 222920) 0 = loc L g (.soReady b) :=
  smLoc_slotW (c := 222920) hp (by omega) (by omega)

theorem sv_loc (hp : Pre P L m) (b : Fin 2) :
    smLoc L g (slotW L (W b.val) 222936) 0 = loc L g (.svDone b) :=
  smLoc_slotW (c := 222936) hp (by omega) (by omega)

/-! ### The reference invariant's objects -/

theorem o_last (hp : Pre P L m) : (objs L g).last = loc L g .lastStoreDone :=
  last_eq.trans (arr_loc hp)
theorem o_vReady (hp : Pre P L m) {j : Nat} (hj : j < 4) :
    (objs L g).vReady j = loc L g (.coordReady ⟨j, hj⟩) :=
  (vReady_eq j).trans (vReady_loc hp ⟨j, hj⟩)
theorem o_vFree (hp : Pre P L m) {j : Nat} (hj : j < 4) :
    (objs L g).vFree j = loc L g (.coordFree ⟨j, hj⟩) :=
  (vFree_eq j).trans (vFree_loc hp ⟨j, hj⟩)
theorem o_qk (hp : Pre P L m) {b : Nat} (hb : b < 2) :
    (objs L g).qk b = loc L g (.qkDone ⟨b, hb⟩) :=
  (qk_eq b).trans (qk_loc hp ⟨b, hb⟩)
theorem o_so (hp : Pre P L m) {b : Nat} (hb : b < 2) :
    (objs L g).so b = loc L g (.soReady ⟨b, hb⟩) :=
  (so_eq b).trans (so_loc hp ⟨b, hb⟩)
theorem o_sv (hp : Pre P L m) {b : Nat} (hb : b < 2) :
    (objs L g).sv b = loc L g (.svDone ⟨b, hb⟩) :=
  (sv_eq b).trans (sv_loc hp ⟨b, hb⟩)

/-! ### Sites and parities -/

/-- The objects of two families are equal only for the same family. -/
theorem loc_inj {f f' : MbarFam} : loc L g f = loc L g f' ↔ f = f' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  simp only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
  exact MbarFam.off_inj h

/-- **A site that is none of the six mbarrier sites fires no event naming an mbarrier.** -/
theorem evK_noMbarOf {w : BitVec 64} {d : D} {e : Event} {l : Loc} (hs : d.site.mb = false)
    (hu : ∀ f, e.kind ≠ .ub f) (hev : EvK P L g w d e) : ¬ MbarRow.Names e l := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, k⟩ := e
  simp only at hu
  cases s <;> simp only [Site.mb, Bool.true_eq_false] at hs <;>
    simp only [EvK, GWrAt, RdAt, WrAt, GenWrAt, NcEv, TcLdEv, TcStEv] at hev <;>
    (try casesm* _ ∨ _, _ ∧ _, Exists _) <;> subst_vars <;> simp_all [MbarRow.Names]

/-- The parity word of parity `q` reads as `q`. -/
theorem parW_W {q : Nat} (hq : q < 2) : (truncBits 32 (parW (W q))).toNat % 2 = q := by
  interval_cases q <;> decide

section
variable (hp : Pre P L m)
include hp

/-! ### The counts of a place on the ring objects -/

theorem acq_ready (r i : Nat) (j : Fin 4) :
    acqCnt (objs L g) r i none (loc L g (.coordReady j)) = use 4 j r i 1 := by
  fin_cases j <;>
    simp [acqCnt, o_vReady hp, o_qk hp, loc_inj, ind]

theorem acq_qk (r i : Nat) (b : Fin 2) :
    acqCnt (objs L g) r i none (loc L g (.qkDone b)) = use 2 b r i 2 := by
  fin_cases b <;>
    simp [acqCnt, o_vReady hp, o_qk hp, loc_inj, ind]

theorem arr_free (a : Bool) (r i : Nat) (j : Fin 4) :
    arrCnt (objs L g) a r i (loc L g (.coordFree j)) = use 4 j r i 3 := by
  fin_cases j <;> cases a <;>
    simp [arrCnt, o_last hp, o_vFree hp, o_so hp, loc_inj, ind]

theorem arr_so (a : Bool) (r i : Nat) (b : Fin 2) :
    arrCnt (objs L g) a r i (loc L g (.soReady b)) = ringUses 2 b r := by
  fin_cases b <;> cases a <;>
    simp [arrCnt, o_last hp, o_vFree hp, o_so hp, loc_inj, ind]
end


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's events by pc class

An event of a state of the role (no undefined behaviour, at a pc of the role's code, so not the
exit), the lane's successful polls before it being `es`, is a poll at one of the three wait sites
on its named object (`Objs.lean`) with its parity: at pc 264 the valid-mask slot
`coordReady (slot4 (polls4 … coordReady es))`, at pc 272 the score slot
`qkDone (slot2 (polls2 … qkDone es))`, each with the parity of its own successful polls; at pc
1184 the last block's `svDone (slot2 (b - 1))` with parity `(b - 1) / 2 % 2`, `b` the blocks
(`polls2 … qkDone es`); or neither a poll nor an exit (`ev_class`). The counts come from the
reference invariant (`ready_cnt`, `qk_cnt`). The code at a wait site is an acquiring poll
(`wait_op`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {e : Event}

/-- The pc classes of the role's events, `es` the lane's events before. -/
@[expose]
def PcClass (L : Launch) (g : Nat) (es : List Event) (e : Event) : Prop :=
  (e.pc = 264 ∧ Wait e (loc L g (.coordReady (slot4 (polls4 L g .coordReady es))))
      (okPolls (loc L g (.coordReady (slot4 (polls4 L g .coordReady es)))) es % 2)) ∨
    (e.pc = 272 ∧ Wait e (loc L g (.qkDone (slot2 (polls2 L g .qkDone es))))
      (okPolls (loc L g (.qkDone (slot2 (polls2 L g .qkDone es)))) es % 2)) ∨
    (e.pc = 1184 ∧ Wait e (loc L g (.svDone (slot2 (polls2 L g .qkDone es - 1))))
      ((polls2 L g .qkDone es - 1) / 2 % 2)) ∨
    ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit)

/-- A slot's use at a later place is not counted yet. -/
theorem use_lt {S j r i k : Nat} (h : i < k) : use S j r i k = ringUses S j r := by
  simp [use, ind, Nat.not_le.2 h]

/-- An event that neither polls nor exits is in the last class. -/
theorem pcClass_other {es : List Event} {pc : Nat} {kd k' : Kind} (h : kd = k')
    (h1 : ∀ l q ok a sc, k' ≠ .wait l q ok a sc := by simp) (h2 : k' ≠ .exit := by simp) :
    PcClass L g es ⟨pc, kd⟩ :=
  .inr (.inr (.inr ⟨h ▸ h1, h ▸ h2⟩))

section
variable (hp : Pre P L m)
include hp

/-- **The valid-mask ring's counts at its poll** in block `r`. -/
theorem ready_cnt {es : List Event} {r : Nat}
    (h : ∀ l, okPolls l es = acqCnt (objs L g) r 0 none l) :
    polls4 L g .coordReady es = r ∧ okPolls (loc L g (.coordReady (slot4 r))) es = r / 4 := by
  refine ⟨?_, ?_⟩
  · unfold polls4
    rw [h, h, h, h, acq_ready hp _ _ 0, acq_ready hp _ _ 1, acq_ready hp _ _ 2,
      acq_ready hp _ _ 3]
    simp [use, ind, ringUses]
    omega
  · rw [h, acq_ready hp]
    simp [use, ind, ringUses, slot4]
    omega

/-- **The score ring's counts before its poll** in block `r` (or after the loop, `r` blocks). -/
theorem qk_cnt {es : List Event} {r i : Nat} (hi : i < 2)
    (h : ∀ l, okPolls l es = acqCnt (objs L g) r i none l) :
    polls2 L g .qkDone es = r ∧ okPolls (loc L g (.qkDone (slot2 r))) es = r / 2 := by
  refine ⟨?_, ?_⟩
  · unfold polls2
    rw [h, h, acq_qk hp _ _ 0, acq_qk hp _ _ 1, use_lt hi, use_lt hi]
    simp [ringUses]
    omega
  · rw [h, acq_qk hp, use_lt hi]
    simp [ringUses, slot2]
    omega

/-- **The event of a warpgroup-0 state by its pc class**, `es` the lane's events before, whose
successful polls are the state's counts. -/
theorem ev_class {w : BitVec 64} {d : D} {n : Cnt → Nat} {es : List Event} (hR : Ref P L g d n)
    (hu : n .ub = 0) (hP : ∀ l, okPolls l es = n (.acq l)) (hev : Ev P L g w d e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc0 : e.pc < 1842) : PcClass L g es e := by
  obtain ⟨hpc, hk⟩ := hev
  obtain ⟨hc, -⟩ := hR hu
  cases hs : d.site.mb
  · refine .inr (.inr (.inr ⟨fun l q ok a sc h => evK_noMbarOf hs hub hk (l := l) ?_,
      fun h => ?_⟩))
    · obtain ⟨pc, kd⟩ := e
      simp only at h
      subst h
      rfl
    · rw [hpc, evK_exit hk h] at hpc0
      exact absurd hpc0 (by decide)
  obtain ⟨site, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub hs ⊢
  subst hpc
  cases site <;> simp only [Site.mb, Bool.false_eq_true] at hs <;>
    simp only [EvK, ArrEv, PollEv] at hk <;>
    simp only [RefCore, RefAt, Site.reg, Site.idx, Control.D.words] at hc
  case arrL | arrV | arrS =>
    rcases hk with hk | ⟨f, hk⟩
    · exact pcClass_other hk
    · exact absurd hk (hub f)
  case wv =>
    obtain ⟨r, ⟨-, -, -, -, -, hvs, hpv, -⟩, hn, -⟩ := hc
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · simp only at hvs hpv hn
      subst hvs hpv
      obtain ⟨h4, h1⟩ := ready_cnt hp fun l => (hP l).trans (hn l)
      refine .inl ⟨rfl, ok, hk.trans ?_⟩
      rw [h4, h1, parW_W (Nat.mod_lt _ (by decide)), ← vReady_loc hp (slot4 r)]
      rfl
    · exact absurd hk (hub f)
  case wq =>
    obtain ⟨r, ⟨-, -, -, -, -, -, -, hsl, hps⟩, hn, -⟩ := hc
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · simp only at hsl hps hn
      subst hsl hps
      obtain ⟨h2, h1⟩ := qk_cnt hp (by decide) fun l => (hP l).trans (hn l)
      refine .inr (.inl ⟨rfl, ok, hk.trans ?_⟩)
      rw [h2, h1, parW_W (Nat.mod_lt _ (by decide)), ← qk_loc hp (slot2 r)]
      rfl
    · exact absurd hk (hub f)
  case wsv =>
    obtain ⟨⟨hsl, hps⟩, hn, -⟩ := hc
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · simp only [Nat.reduceEqDiff, ↓reduceIte] at hsl hps hn
      subst hsl hps
      obtain ⟨h2, -⟩ := qk_cnt hp (by decide) fun l => (hP l).trans (hn l)
      refine .inr (.inr (.inl ⟨rfl, ok, hk.trans ?_⟩))
      rw [h2, parW_W (Nat.mod_lt _ (by decide)), ← sv_loc hp (slot2 _)]
      rfl
    · exact absurd hk (hub f)
end

/-- **The code at a wait site is an acquiring poll.** -/
theorem wait_op {d : D} (hw : d.site = .wv ∨ d.site = .wq ∨ d.site = .wsv) :
    ∀ ins, kernel.code[d.site.pc]? = some ins → VProgress.waitOp ins.op = true := by
  intro ins hc
  rcases hw with h | h | h <;> rw [h] at hc
  · obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarWait_0)
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_mbarWait_1)
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_mbarWait_2)
    rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: consistent
public section

/-! # The states before the rescale arm

The machine reaches the block's proxy fence (`fpx`) from the arm's last site (`rsfb`) or, when the
arm is skipped (`afterOst`: the block is the first or its vote is false), from the last
probability store; the arm's sites follow each other (`rsf`, then the loads, waits and stores of
the four chunks, `rsfb`); `rsf` is reached from the last probability store when the arm runs. A
step off these sites keeps the block index and the vote word. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- A list lookup that is a site is the default or a member. -/
theorem getD_site (l : List Site) (n : Nat) (x s : Site) (h : l.getD n x = s) :
    x = s ∨ s ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  rcases hx : l[n]? with _ | y
  · rw [hx] at h; exact .inl h
  · rw [hx] at h
    exact .inr (h ▸ List.mem_of_getElem? hx)

/-- The block index and the vote word of two states agree. -/
@[expose]
def ArmSame (d d' : D) : Prop := d.vt = d'.vt ∧ d.bi = d'.bi

theorem ArmSame.trans {a b c : D} (h1 : ArmSame a b) (h2 : ArmSame b c) : ArmSame a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

-- The step tactic: split the machine's step off the site and close the goal.
set_option hygiene false in
local macro "pred_tac" : tactic => `(tactic|
  (obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d'
   cases s
   all_goals repeat' (rename_i x; fin_cases x)
   all_goals simp only [succ, dataRd, ncWord, poll, tcLoad, afterSmr, afterSink, afterA,
     afterEld, elemNext, loopEntry, advance, afterOst, finish, nextChunk, afterObar] at hn ⊢
   all_goals (repeat' split at hn)
   all_goals try
     first
     | (simp at hn; done)
     | (simp only [Option.some.injEq] at hn; subst hn; simp_all; done)
     | (simp only [Option.some.injEq] at hn; subst hn
        rcases getD_site _ _ _ _ h with h1 | h1 <;> simp at h1)))

set_option linter.unusedSimpArgs false in
/-- **The state before `arrS`** is `fpx`, with the block index and the vote word kept. -/
theorem pred_arrS_same {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .arrS) : d'.site = .fpx ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before `fpx`** is the arm's last site or the last probability store with the arm
skipped; the block index and the vote word are kept. -/
theorem pred_fpx {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .fpx) :
    (d'.site = .rsfb ∨ (d'.site = .ost 3 ∧ 3 ≤ d'.el ∧
      (scmpi .eq .b d'.bi 1 || !d'.vt) = true)) ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before `rsfb`** is the last chunk's store wait. -/
theorem pred_rsfb {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .rsfb) : d'.site = .rstw 3 ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before `rstw c`** is the chunk's store. -/
theorem pred_rstw {d d' : D} {e : Event} {c : Fin 4} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .rstw c) : d'.site = .rst c ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before `rst c`** is the chunk's load wait. -/
theorem pred_rst {d d' : D} {e : Event} {c : Fin 4} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .rst c) : d'.site = .rldw c ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before `rldw c`** is the chunk's load. -/
theorem pred_rldw {d d' : D} {e : Event} {c : Fin 4} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .rldw c) : d'.site = .rld c ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before `rld 0`**. -/
theorem pred_rld0 {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .rld 0) : d'.site = .rsf ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before `rld 1`**. -/
theorem pred_rld1 {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .rld 1) : d'.site = .rstw 0 ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before `rld 2`**. -/
theorem pred_rld2 {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .rld 2) : d'.site = .rstw 1 ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before `rld 3`**. -/
theorem pred_rld3 {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .rld 3) : d'.site = .rstw 2 ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before `rsf`** is the last probability store, with the arm running. -/
theorem pred_rsf {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .rsf) : d'.site = .ost 3 ∧ 3 ≤ d'.el ∧
      (scmpi .eq .b d'.bi 1 || !d'.vt) = false ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before the first element of `ost 0`** is the vote; its result is the vote word. -/
theorem pred_ost0 {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .ost 0) (hel : d.el = 0) :
    d'.site = .vote ∧ (∀ q mm a r, e.kind = .voteMode q mm a r → d.vt = r) ∧ d.bi = d'.bi := by
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before the first element of `ost 1`** is the last element of `ost 0`. -/
theorem pred_ost1 {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .ost 1) (hel : d.el = 0) :
    d'.site = .ost 0 ∧ 3 ≤ d'.el ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before the first element of `ost 2`** is the last element of `ost 1`. -/
theorem pred_ost2 {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .ost 2) (hel : d.el = 0) :
    d'.site = .ost 1 ∧ 3 ≤ d'.el ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before the first element of `ost 3`** is the last element of `ost 2`. -/
theorem pred_ost3 {d d' : D} {e : Event} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .ost 3) (hel : d.el = 0) :
    d'.site = .ost 2 ∧ 3 ≤ d'.el ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

set_option linter.unusedSimpArgs false in
/-- **The state before a later element of `ost k`** is the previous element. -/
theorem pred_ostEl {d d' : D} {e : Event} {k : Fin 4} (hn : succ P L g w d' e = some (some d))
    (h : d.site = .ost k) (hel : 0 < d.el) :
    d'.site = .ost k ∧ d.el = d'.el + 1 ∧ ArmSame d d' := by
  unfold ArmSame
  pred_tac

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's LSE store site

The LSE store (`lse`, pc 1178) is entered only from the row-sum read (`eld`), and only when the
thread index word is below 64 (`afterEld`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

private theorem tcLoad_eq {e : Event} {d d' : D} {s : Site}
    (h : tcLoad e d s = some (some d')) : d' = { d with site := s } := by
  unfold tcLoad at h; split at h
  · exact (Option.some.inj (Option.some.inj h)).symm
  · cases h

set_option linter.unusedSimpArgs false in
/-- **The state before the LSE store's** is the row-sum read, with the word below 64. -/
theorem lse_pred {d d' : D} {e : Event} (hn : succ P L g w d e = some (some d'))
    (hs : d'.site = .lse) : d.site = .eld ∧ scmp .ge .s (r5W L g) (pw 64) = false := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  have nn : ∀ {x : Option (Option D)}, x = some (some d') →
      (∀ y, x = some (some y) → y.site ≠ Site.lse) → False := fun hx hy => by
    exact hy _ hx hs
  cases s
  case eld =>
    refine ⟨rfl, ?_⟩
    simp only [succ, dataRd] at hn; split at hn <;>
      simp only [Option.some.injEq, reduceCtorEq] at hn
    all_goals subst hn; revert hs; unfold afterEld; split_ifs with h <;> simp [h]
  case exit => simp [succ] at hn
  case sink =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ, dataRd] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    all_goals subst hy; unfold afterSink afterA finish; split_ifs <;> simp
  case vm | mld =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ, dataRd] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    all_goals subst hy; simp
  case lenA | lenB =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ, ncWord] at hy; split at hy
    · split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
      subst hy
      (try unfold afterA); (try split_ifs) <;> simp
    · cases hy
  case wv | wq | wsv =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ, poll] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    subst hy; split_ifs <;> simp
  case sld a k =>
    exfalso; refine nn hn fun y hy => ?_
    fin_cases k <;> simp only [succ] at hy <;> rw [tcLoad_eq hy] <;> simp
  case rld k | old k =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ] at hy; rw [tcLoad_eq hy]; simp
  case pld k =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ] at hy; split at hy
    · split at hy <;> simp only [Option.some.injEq] at hy <;> subst hy
      · simp
      · fin_cases k <;> simp
    · cases hy
  case vote =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    subst hy; simp
  case arrS =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ] at hy; split at hy <;> simp only [Option.some.injEq] at hy <;> subst hy <;>
      simp
  case oel k =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ] at hy; split at hy
    · cases hy; split_ifs <;> (try fin_cases k) <;> simp [nextChunk]
    · cases hy
  all_goals simp only [succ, Option.some.injEq] at hn
  all_goals subst hn
  case smr => exfalso; revert hs; unfold afterSmr afterSink afterA finish; split_ifs <;> simp
  case arrL => exfalso; revert hs; unfold loopEntry; split_ifs <;> simp
  case pst k => exfalso; revert hs; fin_cases k <;> simp
  case ost k =>
    exfalso; revert hs; unfold elemNext afterOst; fin_cases k <;> split_ifs <;> simp
  case rstw k => exfalso; revert hs; fin_cases k <;> simp
  case ost2 cc k =>
    exfalso; revert hs; unfold elemNext; fin_cases k <;> split_ifs <;> simp
  case obar k =>
    exfalso; revert hs; unfold afterObar nextChunk; split_ifs <;> fin_cases k <;> simp
  case otma k => exfalso; revert hs; unfold nextChunk; fin_cases k <;> simp
  case ebar => exfalso; revert hs; unfold finish; split_ifs <;> simp
  all_goals exfalso; simp at hs


set_option linter.unusedSimpArgs false in
/-- **The state before the sink's** is the first state, with the pointer set and the head
below 64. -/
theorem sink_pred {d d' : D} {e : Event} (hn : succ P L g w d e = some (some d'))
    (hs : d'.site = .sink) : d.site = .smr ∧ eqz64 (pw8 (P.sinkBase.getD 0)) = false ∧
      scmp .ge .s (r10W L g) (pw 64) = false := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  have nn : ∀ {x : Option (Option D)}, x = some (some d') →
      (∀ y, x = some (some y) → y.site ≠ Site.sink) → False := fun hx hy => by
    exact hy _ hx hs
  cases s
  case smr =>
    refine ⟨rfl, ?_⟩
    simp only [succ, Option.some.injEq] at hn
    subst hn
    revert hs
    unfold afterSmr
    split_ifs with h
    · unfold afterSink afterA finish; split_ifs <;> simp
    · intro _
      simpa [Bool.or_eq_true] using h
  case exit => simp [succ] at hn
  case sink =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ, dataRd] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    all_goals subst hy; unfold afterSink afterA finish; split_ifs <;> simp
  case eld =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ, dataRd] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    all_goals subst hy; unfold afterEld; split_ifs <;> simp
  case vm | mld =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ, dataRd] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    all_goals subst hy; simp
  case lenA | lenB =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ, ncWord] at hy; split at hy
    · split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
      subst hy
      (try unfold afterA); (try split_ifs) <;> simp
    · cases hy
  case wv | wq | wsv =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ, poll] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    subst hy; split_ifs <;> simp
  case sld a k =>
    exfalso; refine nn hn fun y hy => ?_
    fin_cases k <;> simp only [succ] at hy <;> rw [tcLoad_eq hy] <;> simp
  case rld k | old k =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ] at hy; rw [tcLoad_eq hy]; simp
  case pld k =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ] at hy; split at hy
    · split at hy <;> simp only [Option.some.injEq] at hy <;> subst hy
      · simp
      · fin_cases k <;> simp
    · cases hy
  case vote =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ] at hy; split at hy <;>
      simp only [Option.some.injEq, reduceCtorEq] at hy
    subst hy; simp
  case arrS =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ] at hy; split at hy <;> simp only [Option.some.injEq] at hy <;> subst hy <;>
      simp
  case oel k =>
    exfalso; refine nn hn fun y hy => ?_
    simp only [succ] at hy; split at hy
    · cases hy; split_ifs <;> (try fin_cases k) <;> simp [nextChunk]
    · cases hy
  all_goals simp only [succ, Option.some.injEq] at hn
  all_goals subst hn
  case arrL => exfalso; revert hs; unfold loopEntry; split_ifs <;> simp
  case pst k => exfalso; revert hs; fin_cases k <;> simp
  case ost k =>
    exfalso; revert hs; unfold elemNext afterOst; fin_cases k <;> split_ifs <;> simp
  case rstw k => exfalso; revert hs; fin_cases k <;> simp
  case ost2 cc k =>
    exfalso; revert hs; unfold elemNext; fin_cases k <;> split_ifs <;> simp
  case obar k =>
    exfalso; revert hs; unfold afterObar nextChunk; split_ifs <;> fin_cases k <;> simp
  case otma k => exfalso; revert hs; unfold nextChunk; fin_cases k <;> simp
  case ebar => exfalso; revert hs; unfold finish; split_ifs <;> simp
  all_goals exfalso; simp at hs

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

public section

/-! # Warpgroup 0's collectives and votes along a step

`succ_tc`: every step off the block's end (`succ_tcOrd_*`, `succ_vote_*` by region and order);
`evK_vote`: the role's only vote is the vote site's, of the full mask. -/

/-! # Warpgroup 0's collectives and votes along a step of the epilogue

`succ_tcOrd_epi*`, `succ_vote_epi*`: the steps of `TcOrd.lean`'s statement from the
epilogue's sites, split by order (the file is split from `TcOrd.lean` for its check time). -/

/-! # Warpgroup 0's collectives and votes along a step of the block loop

`succ_tcOrd_loop*`, `succ_vote_loop*`: the steps of `TcOrd.lean`'s statement from the block
loop's sites, split by order (the file is split from `TcOrd.lean` for its check time). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

section
variable {d d' : D} {e : Event} (hb : scmp .ge .s (r2W L g) (pw P.b) = false)
  (hs : d.site ≠ .arrS) (hn : succ P L g w d e = some (some d')) {H : Nat → Nat}
  (ha : ArmOk d)
include hb hs hn ha

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_tcOrd_loopA
    (hr : d.site.reg = .loop ∧ d.site.ord < 18)
    {H : Nat → Nat} (_hH : H 0 = 0) :
    tcOrd w d' H = tcOrd w d H + if d.site.isTc then 1 else 0 := by
  w0_succ
  w0_num

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_vote_loopA
    (hr : d.site.reg = .loop ∧ d.site.ord < 18) (V : Nat → Bool) :
    VoteStep V d d' e := by
  w0_succ
  w0_vote

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_tcOrd_loopB
    (hr : d.site.reg = .loop ∧ 18 ≤ d.site.ord ∧ d.site.ord < 39)
    {H : Nat → Nat} (_hH : H 0 = 0) :
    tcOrd w d' H = tcOrd w d H + if d.site.isTc then 1 else 0 := by
  w0_succ
  w0_num

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_vote_loopB
    (hr : d.site.reg = .loop ∧ 18 ≤ d.site.ord ∧ d.site.ord < 39) (V : Nat → Bool) :
    VoteStep V d d' e := by
  w0_succ
  w0_vote

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_tcOrd_loopC
    (hr : d.site.reg = .loop ∧ 39 ≤ d.site.ord)
    {H : Nat → Nat} (_hH : H 0 = 0) :
    tcOrd w d' H = tcOrd w d H + if d.site.isTc then 1 else 0 := by
  w0_succ
  w0_num

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_vote_loopC
    (hr : d.site.reg = .loop ∧ 39 ≤ d.site.ord) (V : Nat → Bool) :
    VoteStep V d d' e := by
  w0_succ
  w0_vote

end
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

section
variable {d d' : D} {e : Event} (hb : scmp .ge .s (r2W L g) (pw P.b) = false)
  (hs : d.site ≠ .arrS) (hn : succ P L g w d e = some (some d')) {H : Nat → Nat}
  (ha : ArmOk d)
include hb hs hn ha

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_tcOrd_epiA
    (hr : d.site.reg = .epi ∧ d.site.ord < 45)
    {H : Nat → Nat} (_hH : H 0 = 0) :
    tcOrd w d' H = tcOrd w d H + if d.site.isTc then 1 else 0 := by
  w0_succ
  w0_num

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_vote_epiA
    (hr : d.site.reg = .epi ∧ d.site.ord < 45) (V : Nat → Bool) :
    VoteStep V d d' e := by
  w0_succ
  w0_vote

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_tcOrd_epiB
    (hr : d.site.reg = .epi ∧ 45 ≤ d.site.ord ∧ d.site.ord < 121)
    {H : Nat → Nat} (_hH : H 0 = 0) :
    tcOrd w d' H = tcOrd w d H + if d.site.isTc then 1 else 0 := by
  w0_succ
  w0_num

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_vote_epiB
    (hr : d.site.reg = .epi ∧ 45 ≤ d.site.ord ∧ d.site.ord < 121) (V : Nat → Bool) :
    VoteStep V d d' e := by
  w0_succ
  w0_vote

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_tcOrd_epiC
    (hr : d.site.reg = .epi ∧ 121 ≤ d.site.ord)
    {H : Nat → Nat} (_hH : H 0 = 0) :
    tcOrd w d' H = tcOrd w d H + if d.site.isTc then 1 else 0 := by
  w0_succ
  w0_num

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem succ_vote_epiC
    (hr : d.site.reg = .epi ∧ 121 ≤ d.site.ord) (V : Nat → Bool) :
    VoteStep V d d' e := by
  w0_succ
  w0_vote

end
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- **A vote of the full mask is fired exactly at the vote site.** -/
theorem evK_vote {d : D} {e : Event} (hu : ∀ f, e.kind ≠ .ub f) (hev : EvK P L g w d e) :
    PTX.PCC.voteWith (2 ^ 32 - 1) e = decide (d.site = .vote) := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨pc, kd⟩ := e
  have hu' : ∀ f, kd ≠ .ub f := hu
  cases hc : PTX.PCC.voteWith (2 ^ 32 - 1) ⟨pc, kd⟩
  · cases s <;> simp only [decide_true] <;> try rfl
    simp only [EvK] at hev
    rcases hev with ⟨_, _, rfl⟩ | ⟨f, rfl⟩
    · simp at hc
    · exact absurd rfl (hu' _)
  · have hk : ∃ m q a b, kd = .voteMode q m a b ∨ ∃ c, kd = .vote m a c := by
      cases kd <;> simp [PTX.PCC.voteWith, voteClass] at hc ⊢
      exact ⟨.any⟩
    obtain ⟨m, q, a, b, hk | ⟨c, hk⟩⟩ := hk <;> subst hk <;>
      cases s <;>
      simp [EvK, TcLdEv, TcStEv, NcEv, ArrEv, PollEv, RdAt, WrAt, GWrAt, GenWrAt] at hev ⊢

/-- **A step off the block's end**: the collectives and the votes. -/
theorem succ_tc {d d' : D} {e : Event} (hb : scmp .ge .s (r2W L g) (pw P.b) = false)
    (hs : d.site ≠ .arrS) (hn : succ P L g w d e = some (some d')) (ha : ArmOk d)
    {H : Nat → Nat} (hH : H 0 = 0) (V : Nat → Bool) :
    (tcOrd w d' H = tcOrd w d H + if d.site.isTc then 1 else 0) ∧ VoteStep V d d' e := by
  rcases hr : d.site.reg
  · exact ⟨succ_tcOrd_setup hb hs hn ha hr hH, succ_vote_setup hb hs hn ha hr V⟩
  · rcases Nat.lt_or_ge d.site.ord 18 with h1 | h1
    · exact ⟨succ_tcOrd_loopA hb hs hn ha ⟨hr, h1⟩ hH, succ_vote_loopA hb hs hn ha ⟨hr, h1⟩ V⟩
    rcases Nat.lt_or_ge d.site.ord 39 with h2 | h2
    · exact ⟨succ_tcOrd_loopB hb hs hn ha ⟨hr, h1, h2⟩ hH,
        succ_vote_loopB hb hs hn ha ⟨hr, h1, h2⟩ V⟩
    · exact ⟨succ_tcOrd_loopC hb hs hn ha ⟨hr, h2⟩ hH, succ_vote_loopC hb hs hn ha ⟨hr, h2⟩ V⟩
  · rcases Nat.lt_or_ge d.site.ord 45 with h1 | h1
    · exact ⟨succ_tcOrd_epiA hb hs hn ha ⟨hr, h1⟩ hH, succ_vote_epiA hb hs hn ha ⟨hr, h1⟩ V⟩
    rcases Nat.lt_or_ge d.site.ord 121 with h2 | h2
    · exact ⟨succ_tcOrd_epiB hb hs hn ha ⟨hr, h1, h2⟩ hH,
        succ_vote_epiB hb hs hn ha ⟨hr, h1, h2⟩ V⟩
    · exact ⟨succ_tcOrd_epiC hb hs hn ha ⟨hr, h2⟩ hH, succ_vote_epiC hb hs hn ha ⟨hr, h2⟩ V⟩
  · exact ⟨succ_tcOrd_fin hb hs hn ha hr hH, succ_vote_fin hb hs hn ha hr V⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end

section

-- domain: valid-rows
public section

/-! # The facts of a rescale store's site

At chunk `c`'s store the data machine's facts are the products `x j * s` of the loaded words and
the block's factor `s` (`rst_facts`, from `rs0_vals` to `rs3_vals`). The factor (register 2951)
is `1` without a vote, else `2 ^ (m - m')` for the carried and the new maximum, numbers by
`w0_block` (`blk_alpha`); the register of the pair (3312) holds it twice (`alpha_pair`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section


/-- The scale factor of block `b`'s facts: register 2951. -/
@[expose]
def blkA (x : BitVec 64) (b : Blk) : Value :=
  lookupD (f_fin x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4)
    (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt) 2951

/-- The scale factor of a block is a number, `2 ^ (m - m')` for the carried maximum `m` and the
block's new maximum `m'` (`1` without a vote, where the maximum stays). -/
theorem blk_alpha_val {sc : ℝ} {w : W0Words} {x : BitVec 64} (hx : Rd (.bits 32 x) (sc : EReal))
    {b : Blk} (hb : BlkIs b w) (hvt : b.vt = true → W0Ok sc w) {mR lR : ℝ}
    (hm : Rd b.m (mR : EReal)) (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0) :
    ∃ s : ℝ, ((∃ y, blkA x b = .bits 32 y) ∨ ∃ r, blkA x b = .float .f32 r) ∧
      OkF (blkA x b) s ∧ s = (2 : ℝ) ^ (mR - w0Max sc mR w) := by
  have e1 : lookupD (f_fin x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
      (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt) 2951 = blkOst x b 2951 := by
    unfold f_fin blkOst
    exact lookupD_factsFrom (by decide)
  unfold blkA
  rw [e1]
  unfold blkOst f_ost
  rw [lk_frame (K := w0KeepOst) (r := 2951) (by decide)
    (by simp only [pw_facts4, List.map_cons, List.map_nil]; decide) (by decide)]
  have e2951 : lookupD (f_join x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
      (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt) 2951 =
      if b.vt then vt_v584 (lookupD (f_vh x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1)
        (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm)) else
        lookupD (f_vh x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
          (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm) 2951 := by
    dsimp only [f_join]
    exact lk_head (by simp [List.lookup])
  rw [e2951]
  cases hv : b.vt
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : lookupD (f_vh x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm) 2951 =
        .bits 32 (BitVec.ofNat 64 1065353216) := by
      unfold f_vh
      simp [lookupD, List.lookup]
    rw [this]
    have hw : w.vt = false := hb.vt ▸ hv
    refine ⟨1, Or.inl ⟨_, rfl⟩, ⟨⟨rfl, fun _ _ _ h => (by cases h), fun _ _ h => by
      simp only [Value.bits.injEq] at h; obtain ⟨-, rfl⟩ := h; simp [BitVec.toNat_ofNat]⟩,
      valFloat_oneWord⟩, ?_⟩
    simp [w0Max, hw]
  · simp only [↓reduceIte]
    have hw0 := hvt hv
    have h2950 := (w0_block hw0 hx hb hm hl hmx).1
    have e2950 : blkOst x b 2950 = vt_v582 (lookupD (f_vh x b.m b.l b.mx b.sk b.lo b.hi b.mw
        (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm)) := by
      unfold blkOst f_ost
      rw [lk_frame (K := w0KeepOst) (r := 2950) (by decide)
        (by simp only [pw_facts4, List.map_cons, List.map_nil]; decide) (by decide)]
      have e2950 : lookupD (f_join x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
          (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt) 2950 =
          if b.vt then vt_v585 (lookupD (f_vh x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0)
            (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm)) else
            lookupD (f_vh x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
              (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm) 2950 := by
        dsimp only [f_join]
        exact lk_head (by simp [List.lookup])
      rw [e2950, hv]
      simp only [↓reduceIte]
      rfl
    rw [e2950] at h2950
    have hmR : Rd (lookupD (f_vh x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
        (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm) 2950) (mR : EReal) := by
      rw [w0c_sc_vh 2950 (by decide), w0c_vm_car x b.m b.l b.mx b.sk b.lo b.hi b.mw 2950
        (by decide), w0c_car_2950]
      exact hm
    have e3 : vt_v583 (lookupD (f_vh x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1)
        (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm)) =
        .float .f32 (mR - w0Max sc mR w) :=
      okVal_ok (w0v_sub (rd_read hmR) (rd_read h2950))
    have e4 : vt_v584 (lookupD (f_vh x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1)
        (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm)) =
        .float .f32 (Real.rpow 2 (mR - w0Max sc mR w)) :=
      okVal_ok (by rw [e3]; exact ex2E_real (readEReal_float _))
    refine ⟨Real.rpow 2 (mR - w0Max sc mR w), ?_, ?_, rfl⟩
    · rw [e4]; exact Or.inr ⟨_, rfl⟩
    · rw [e4]; exact okF_float _

/-- The scale factor of a block is a number: `1` without a vote, else `2 ^ (m - m')`. -/
theorem blk_alpha {sc : ℝ} {w : W0Words} {x : BitVec 64} (hx : Rd (.bits 32 x) (sc : EReal))
    {b : Blk} (hb : BlkIs b w) (hvt : b.vt = true → W0Ok sc w) {mR lR : ℝ}
    (hm : Rd b.m (mR : EReal)) (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0) :
    ∃ s : ℝ, ((∃ y, blkA x b = .bits 32 y) ∨ ∃ r, blkA x b = .float .f32 r) ∧
      OkF (blkA x b) s := by
  obtain ⟨s, h1, h2, -⟩ := blk_alpha_val hx hb hvt hm hl hmx
  exact ⟨s, h1, h2⟩


theorem alpha_pair {A : Value} {s : ℝ} (hA : OkF A s)
    (hf : (∃ y, A = .bits 32 y) ∨ ∃ r, A = .float .f32 r) (V : Nat → Value)
    (hV : V 3565 = joinValue A (.bits 32 0)) :
    valFloat .f32 (splitValue 64 (alpha_v714 V)).1 = .ok s ∧
      valFloat .f32 (splitValue 64 (alpha_v714 V)).2 = .ok s := by
  have hz : Clean (.bits 32 0) := ⟨rfl, fun _ _ _ h => (by cases h), fun _ _ h => by
    simp only [Value.bits.injEq] at h; obtain ⟨-, rfl⟩ := h; simp⟩
  have hj := split_join_clean hA.1 hz
  have hb8 : (joinValue A (.bits 32 0)).bytes = 8 := by
    rcases hf with ⟨y, rfl⟩ | ⟨r, rfl⟩
    · simp [joinValue, Value.bytes]
    · simp [joinValue, Value.bytes]; rfl
  have hA4 := hA.1.1
  have e : alpha_v713 V = A := by
    unfold alpha_v713
    have hl : lk [3565] [V 3565] 3565 = joinValue A (.bits 32 0) := by
      rw [hV]; simp [lk]
    simp only [hl, sinkW, hb8, hj, hA4]
    simp [okVal, Value.bytes]
  have e2 : splitValue 64 (alpha_v714 V) = (A, A) := by
    unfold alpha_v714
    rw [e]
    exact split_join_clean hA.1 hA.1
  rw [e2]
  exact ⟨hA.2, hA.2⟩

/-- Chunk `c`'s product facts of the generated run. -/
@[expose]
def rsF (c : Fin 4) (V : Nat → Value) : List (Nat × Value) :=
  match c with
  | 0 => rs0_facts3 V
  | 1 => rs1_facts3 V
  | 2 => rs2_facts3 V
  | 3 => rs3_facts3 V

theorem rsF_vals (c : Fin 4) {V : Nat → Value} {x : Nat → ℝ} {s : ℝ}
    (hX : ∀ j < 64, OkF (V (1199 + 129 * c.val + j)) (x j))
    (hs0 : valFloat .f32 (splitValue 64 (V 3312)).1 = .ok s)
    (hs1 : valFloat .f32 (splitValue 64 (V 3312)).2 = .ok s) :
    rsF c V = mulFacts (1264 + 129 * c.val) x s 64 := by
  fin_cases c
  · exact (rs0_vals (V := V) hX hs0 hs1).2
  · exact (rs1_vals (V := V) hX hs0 hs1).2
  · exact (rs2_vals (V := V) hX hs0 hs1).2
  · exact (rs3_vals (V := V) hX hs0 hs1).2

theorem wF_rst0 (x : BitVec 64) (b : Blk) :
    wF x (.rst 0) b = rsF 0 (lookupD (wF x (.rldw 0) b)) ++ wF x (.rld 0) b := rfl
theorem wF_rst1 (x : BitVec 64) (b : Blk) :
    wF x (.rst 1) b = rsF 1 (lookupD (wF x (.rldw 1) b)) ++ wF x (.rld 1) b := rfl
theorem wF_rst2 (x : BitVec 64) (b : Blk) :
    wF x (.rst 2) b = rsF 2 (lookupD (wF x (.rldw 2) b)) ++ wF x (.rld 2) b := rfl
theorem wF_rst3 (x : BitVec 64) (b : Blk) :
    wF x (.rst 3) b = rsF 3 (lookupD (wF x (.rldw 3) b)) ++ wF x (.rld 3) b := rfl

theorem wF_rst (c : Fin 4) (x : BitVec 64) (b : Blk) :
    wF x (.rst c) b = rsF c (lookupD (wF x (.rldw c) b)) ++ wF x (.rld c) b := by
  fin_cases c
  exacts [wF_rst0 x b, wF_rst1 x b, wF_rst2 x b, wF_rst3 x b]

theorem wF_rldw0 (x : BitVec 64) (b : Blk) : wF x (.rldw 0) b = wF x (.rld 0) b ++
    factsFrom (oRegs 0) (lookupD ((oRegs 0).zip b.o)) := rfl
theorem wF_rldw1 (x : BitVec 64) (b : Blk) : wF x (.rldw 1) b = wF x (.rld 1) b ++
    factsFrom (oRegs 1) (lookupD ((oRegs 1).zip b.o)) := rfl
theorem wF_rldw2 (x : BitVec 64) (b : Blk) : wF x (.rldw 2) b = wF x (.rld 2) b ++
    factsFrom (oRegs 2) (lookupD ((oRegs 2).zip b.o)) := rfl
theorem wF_rldw3 (x : BitVec 64) (b : Blk) : wF x (.rldw 3) b = wF x (.rld 3) b ++
    factsFrom (oRegs 3) (lookupD ((oRegs 3).zip b.o)) := rfl

theorem wF_rldw (c : Fin 4) (x : BitVec 64) (b : Blk) :
    wF x (.rldw c) b = wF x (.rld c) b ++ factsFrom (oRegs c) (lookupD ((oRegs c).zip b.o)) := by
  fin_cases c
  exacts [wF_rldw0 x b, wF_rldw1 x b, wF_rldw2 x b, wF_rldw3 x b]

theorem wF_rld_keys (c : Fin 4) (x : BitVec 64) (b : Blk) :
    (wF x (.rld c) b).map Prod.fst = [3312, 2951, 467, 3243, 2950, 2955, 2885, 2880] := by
  simp [wF, wcls, wFc, f_blk, f_fin, alpha_facts1, factsFrom]

/-- The registers of the loaded chunk, in the facts after the load's wait. -/
theorem rldw_word (c : Fin 4) (x : BitVec 64) (b : Blk) (ho : b.o.length = 64) {j : Nat}
    (hj : j < 64) :
    lookupD (wF x (.rldw c) b) (1199 + 129 * c.val + j) = b.o.getD j (.pred false) := by
  have hn : 1199 + 129 * c.val + j ∉ (wF x (.rld c) b).map Prod.fst := by
    rw [wF_rld_keys]
    have := c.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega
  rw [wF_rldw, lk_skip hn]
  have hmem : 1199 + 129 * c.val + j ∈ oRegs c := by
    simp only [oRegs, List.mem_range'_1]
    omega
  rw [lookupD_factsFrom hmem]
  have h := lookup_range_zip (1199 + 129 * c.val) b.o j (by omega)
  have hr : oRegs c = List.range' (1199 + 129 * c.val) b.o.length := by rw [ho]; rfl
  unfold lookupD
  rw [hr, h]
  simp [List.getElem?_eq_getElem (show j < b.o.length by omega)]

/-- **The inputs of chunk `c`'s product run**: the loaded words are numbers `y` and the factor
pair is `(s, s)`. -/
theorem rs_inputs_val {sc : ℝ} {w : W0Words} {x : BitVec 64} (hx : Rd (.bits 32 x) (sc : EReal))
    {b : Blk} (hb : BlkIs b w) (hvt : b.vt = true → W0Ok sc w) {mR lR : ℝ}
    (hm : Rd b.m (mR : EReal)) (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0)
    (c : Fin 4) (ho : b.o.length = 64) (hO : ∀ v ∈ b.o, ∃ r : ℝ, OkF v r) :
    ∃ (y : Nat → ℝ) (s : ℝ), (∀ j < 64, OkF (lookupD (wF x (.rldw c) b)
        (1199 + 129 * c.val + j)) (y j)) ∧
      valFloat .f32 (splitValue 64 (lookupD (wF x (.rldw c) b) 3312)).1 = .ok s ∧
      valFloat .f32 (splitValue 64 (lookupD (wF x (.rldw c) b) 3312)).2 = .ok s ∧
      s = (2 : ℝ) ^ (mR - w0Max sc mR w) := by
  obtain ⟨s, hform, hA, hsv⟩ := blk_alpha_val hx hb hvt hm hl hmx
  choose! y hy using fun j : Nat => (fun (hj : j < 64) => hO (b.o.getD j (.pred false))
    (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _))
  refine ⟨y, s, fun j hj => by rw [rldw_word c x b ho hj]; exact hy j hj, ?_⟩
  have hV3565 : (lookupD (f_a0 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
      (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt)) 3565 =
      joinValue (blkA x b) (.bits 32 0) := by
    simp [f_a0, blkA, lookupD]
  obtain ⟨h0, h1⟩ := alpha_pair hA hform _ hV3565
  have e3312 : lookupD (wF x (.rldw c) b) 3312 = alpha_v714 (lookupD (f_a0 x b.m b.l b.mx b.sk
      b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7)
      b.pm b.vt)) := by
    rw [wF_rldw, lk_head_mem (by rw [wF_rld_keys]; decide)]
    fin_cases c <;> exact lk_head (by simp [alpha_facts1])
  rw [e3312]
  exact ⟨h0, h1, hsv⟩

/-- **The inputs of chunk `c`'s product run**: the loaded words are numbers `y` and the factor
pair is `(s, s)`. -/
theorem rs_inputs {sc : ℝ} {w : W0Words} {x : BitVec 64} (hx : Rd (.bits 32 x) (sc : EReal))
    {b : Blk} (hb : BlkIs b w) (hvt : b.vt = true → W0Ok sc w) {mR lR : ℝ}
    (hm : Rd b.m (mR : EReal)) (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0)
    (c : Fin 4) (ho : b.o.length = 64) (hO : ∀ v ∈ b.o, ∃ r : ℝ, OkF v r) :
    ∃ (y : Nat → ℝ) (s : ℝ), (∀ j < 64, OkF (lookupD (wF x (.rldw c) b)
        (1199 + 129 * c.val + j)) (y j)) ∧
      valFloat .f32 (splitValue 64 (lookupD (wF x (.rldw c) b) 3312)).1 = .ok s ∧
      valFloat .f32 (splitValue 64 (lookupD (wF x (.rldw c) b) 3312)).2 = .ok s := by
  obtain ⟨y, s, h1, h2, h3, -⟩ := rs_inputs_val hx hb hvt hm hl hmx c ho hO
  exact ⟨y, s, h1, h2, h3⟩

/-- **The products of chunk `c`** are numbers when the loaded words are: the facts of the store's
site hold the products `x j * s` of the loaded words and the block's factor. -/
theorem rst_facts {sc : ℝ} {w : W0Words} {x : BitVec 64} (hx : Rd (.bits 32 x) (sc : EReal))
    {b : Blk} (hb : BlkIs b w) (hvt : b.vt = true → W0Ok sc w) {mR lR : ℝ}
    (hm : Rd b.m (mR : EReal)) (hl : Rd b.l (lR : EReal)) {r0 : EReal} (hmx : Rd b.mx r0)
    (c : Fin 4) (ho : b.o.length = 64) (hO : ∀ v ∈ b.o, ∃ r : ℝ, OkF v r) :
    ∃ (y : Nat → ℝ) (s : ℝ), wF x (.rst c) b = mulFacts (1264 + 129 * c.val) y s 64 ++
      wF x (.rld c) b ∧ (∀ j < 64, OkF (b.o.getD j (.pred false)) (y j)) ∧
      s = (2 : ℝ) ^ (mR - w0Max sc mR w) := by
  obtain ⟨y, s, hX, h0, h1, hsv⟩ := rs_inputs_val hx hb hvt hm hl hmx c ho hO
  exact ⟨y, s, by rw [wF_rst, rsF_vals c hX h0 h1], fun j hj => by
    rw [← rldw_word c x b ho hj]; exact hX j hj, hsv⟩

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # Warpgroup 0's states fire no undefined behaviour: the shared reads and writes

The words of the row's address registers name workspace offsets (`Wg0/Addr.lean`) that are
multiples of the access, so an access of the table (`RdAt`, `WrAt`) is no fault; a store also
needs its payload registers to hold values of the element's width (`PayMem`). -/

/-! # Warpgroup 0's states fire no undefined behaviour: the control sites

`W0NoUbAt P L g w d`: the event fired from a state of the control machine at the site of `d` is no
fault. The sites whose row of the shape table (`EvK`) has no fault alternative are no fault by the
table (`noUbAt_pure`); the others need the address or the pointer the state's words fix. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- The obligation of one site: the event is no fault. -/
abbrev W0NoUbAt (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) : Prop :=
  SiteFires P L g w d (fun e => ∀ f, e.kind ≠ .ub f)

/-- The sites whose row of the shape table has no fault alternative. -/
@[expose]
def Site.pure : Site → Bool
  | .smr | .bwait | .bar0 | .bar2 | .ebar0 | .ebar1 | .obar _ | .bar1 | .ebar | .tcfa | .rsf
  | .efa | .tcfb | .rsfb | .fpx | .ofpx _ | .sldw | .rldw _ | .oldw _ | .commit | .exit => true
  | _ => false

theorem noUbAt_pure (hp : Pre P L m) (d : D) (hs : d.site.pure = true) : W0NoUbAt P L g w d := by
  intro t ins e o hat hi hc hf f hk
  have h := shapeK hp hat hi hc hf
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases s <;> simp_all [Site.pure, EvK]

/-! ### The mbarrier sites -/

/-- A release arrival through a register holding an 8-aligned word is no fault. -/
theorem arrive_nonub {A : List Assumption} {t : TState} {base pc : Nat} {e : Event}
    {o : Option TState} {x : BitVec 64}
    (hb : t.regs base = some (.bits 32 x))
    (hal : (smLoc L g x 0).addr % 8 = 0)
    (hf : Fires pc (eventTmpl A L g t
      (.mbarArrive base 0 (.imm 0) (.imm 1) false true .cta none)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  have hm := mbarLoc_word (L := L) (g := g) (t := t) (off := 0) hb hal
  have h0 : readBits L g t 32 (.imm 0) = .ok (truncBits 32 (BitVec.ofInt 64 0)) := rfl
  have h1 : readBits L g t 32 (.imm 1) = .ok (truncBits 32 (BitVec.ofInt 64 1)) := rfl
  obtain ⟨_, _, rfl, _⟩ := V5.Domain.fires_arrive_next (cluster := false) hm h0 h1 hf
  intro _ hk
  cases hk

/-- The word of a ring slot, `c` bytes above the slot `j`'s place, is 8-byte aligned. -/
theorem slot_al (hp : Pre P L m) {j c : Nat} (hj : j < 4) (hc : c + 8 * j ≤ 222944)
    (h8 : c % 8 = 0) : (smLoc L g (slotW L (W j) c) 0).addr % 8 = 0 := by
  rw [smLoc_slotW hp hj hc]
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  simp only
  omega

/-- The words of the ring sites are 8-byte aligned (`SlotOk` for the slot-indexed ones). -/
theorem arrW_al (hp : Pre P L m) : (smLoc L g (arrW L) 0).addr % 8 = 0 := by
  have h := smLoc_base (g := g) hp (c := 222768) (by decide)
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  simp only [Nat.cast_ofNat] at h
  change (smLoc L g (addi (sbw L) 222768) 0).addr % 8 = 0
  rw [h]
  show (L.sharedBase + 222768) % 8 = 0
  omega

theorem noUbAt_arrL (hp : Pre P L m) (d : D) (hs : d.site = .arrL) : W0NoUbAt P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shape
  exact arrive_nonub (rg 938) (arrW_al hp) hf

theorem noUbAt_ringV (hp : Pre P L m) (d : D) (hs : d.site = .wv ∨ d.site = .arrV)
    (hv : ∃ v < 4, d.vs = W v) : W0NoUbAt P L g w d := by
  obtain ⟨v, hv4, hvs⟩ := hv
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain rfl : vs = W v := hvs
  rcases hs with hs | hs <;> cases hs <;> w0_shape
  · exact poll_nonub (by rw [hpc]; decide) (rg 974) (rg 975)
      (slot_al hp (c := 222840) hv4 (by omega) (by omega)) hf
  · exact arrive_nonub (rg 1000) (slot_al hp (c := 222872) hv4 (by omega) (by omega)) hf

theorem noUbAt_ringS (hp : Pre P L m) (d : D)
    (hs : d.site = .wq ∨ d.site = .arrS ∨ d.site = .wsv) (hb : ∃ b < 2, d.sl = W b) :
    W0NoUbAt P L g w d := by
  obtain ⟨b, hb2, hsl⟩ := hb
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain rfl : sl = W b := hsl
  rcases hs with hs | hs | hs <;> cases hs <;> w0_shape
  · exact poll_nonub (by rw [hpc]; decide) (rg 977) (rg 978)
      (slot_al hp (c := 222904) (by omega) (by omega) (by omega)) hf
  · exact arrive_nonub (rg 1717) (slot_al hp (c := 222920) (by omega) (by omega) (by omega)) hf
  · exact poll_nonub (by rw [hpc]; decide) (rg 1736) (rg 2954)
      (slot_al hp (c := 222936) (by omega) (by omega) (by omega)) hf

/-! ### The loads through the launch's pointers -/

/-- The pointers the state's site loads through are set. -/
@[expose]
def PtrOk (P : Params) (d : D) : Prop :=
  (d.site = .sink → eqz64 (pw8 (P.sinkBase.getD 0)) = false) ∧
    (d.site = .lenA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
    (d.site = .lenB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false)

theorem noUbAt_nc (hp : Pre P L m) (d : D) (hl : PtrOk P d)
    (hs : d.site = .sink ∨ d.site = .lenA ∨ d.site = .lenB) : W0NoUbAt P L g w d := by
  intro t ins e o hat hi hc hf
  obtain ⟨h0, h1, h2⟩ := hl
  rcases hs with hs | hs | hs
  · obtain ⟨x, hx⟩ := len_ptr (h0 hs)
    obtain ⟨bs, hk, -⟩ := sink_read hp hx hs hat hi hc hf
    rw [hk]; intro f h; cases h
  · obtain ⟨x, hx⟩ := len_ptr (h1 hs)
    obtain ⟨bs, hk, -⟩ := topk_read hp hx hs hat hi hc hf
    rw [hk]; intro f h; cases h
  · obtain ⟨x, hx⟩ := len_ptr (h2 hs)
    obtain ⟨bs, hk, -⟩ := extra_read hp hx hs hat hi hc hf
    rw [hk]; intro f h; cases h

/-! ### The Tensor Memory sites -/

/-- A `32x32b` Tensor Memory load at a column below `2 ^ 16` (lane field zero) is no fault. -/
theorem tcld_nonub {A : List Assumption} {t : TState} {ds : List Nat} {ta a pc : Nat} {e : Event}
    {o : Option TState} (hb : L.block % 32 = 0) (hn : TcShape.s32x32b.countOk ds.length = true)
    (hr : t.regs ta = some (b32 a)) (ha : a < 2 ^ 16) (hs : TcShape.s32x32b.splitOk a = true)
    (hf : Fires pc (eventTmpl A L g t (.tcLd ds ta .s32x32b none)) e o) :
    ∀ f, e.kind ≠ .ub f := by
  have hc := V5.Core.tc_ld_supported (g := g) (ds := ds) (sh := .s32x32b) (fun _ h => by cases h)
    hb hr (by omega) hn (tcDataAddressOk_of_row_zero hs (Nat.div_eq_of_lt ha))
  intro f he
  have hu := V5.Core.fires_ub hf he
  by_cases hw : A.any (·.tcLdWait t.pc) = true
  · by_cases hsub : t.sub = 0
    · rw [V5.Core.tc_ld_load_tmpl hw hsub, hc] at hu
      cases hu
    · rw [V5.Core.tc_ld_wait_tmpl hw hsub] at hu
      cases hu
  · rw [eventTmpl_tcLd_noWait (Bool.eq_false_iff.mpr hw), hc] at hu
    cases hu

theorem noUbAt_tcld (hp : Pre P L m) (d : D)
    (hs : (∃ a k, d.site = .sld a k) ∨ (∃ c, d.site = .rld c) ∨ ∃ c, d.site = .old c) :
    W0NoUbAt P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  have hb : L.block % 32 = 0 := by rw [hp.block]
  rcases hs with ⟨a, k, hs⟩ | ⟨c, hs⟩ | ⟨c, hs⟩ <;> cases hs
  · cases a <;> fin_cases k <;> w0_shape
    · exact tcld_nonub hb (by decide) (rg 986) (by decide) (by decide) hf
    · exact tcld_nonub hb (by decide) (rg 987) (by decide) (by decide) hf
    · exact tcld_nonub hb (by decide) (rg 984) (by decide) (by decide) hf
    · exact tcld_nonub hb (by decide) (rg 985) (by decide) (by decide) hf
  · fin_cases c <;> w0_shape
    · exact tcld_nonub hb (by decide) (rg 1263) (by decide) (by decide) hf
    · exact tcld_nonub hb (by decide) (rg 1392) (by decide) (by decide) hf
    · exact tcld_nonub hb (by decide) (rg 1521) (by decide) (by decide) hf
    · exact tcld_nonub hb (by decide) (rg 1650) (by decide) (by decide) hf
  · fin_cases c <;> w0_shape
    · exact tcld_nonub hb (by decide) (rg 1809) (by decide) (by decide) hf
    · exact tcld_nonub hb (by decide) (rg 1980) (by decide) (by decide) hf
    · exact tcld_nonub hb (by decide) (rg 2150) (by decide) (by decide) hf
    · exact tcld_nonub hb (by decide) (rg 2319) (by decide) (by decide) hf

theorem noUbAt_rstw (hp : Pre P L m) (d : D) (hs : ∃ c, d.site = .rstw c) : W0NoUbAt P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  obtain ⟨c, hs⟩ := hs
  cases hs
  fin_cases c <;> w0_shape <;>
    exact fun f hk => V5.Core.plainOk_tmpl (by rw [hp.block]) rfl f (V5.Core.fires_ub hf hk)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {w : BitVec 64}

/-- A word naming a workspace offset that is a multiple of `n` is `n`-byte aligned. -/
theorem wsLoc_al (hp : Pre P L m) {x : BitVec 64} {off : Int} {c o n : Nat}
    (h : smLoc L g x off = wsLoc L c o) (hn : n ∣ 1024) (ho : n ∣ o) :
    (smLoc L g x off).addr % n = 0 := by
  rw [h]
  have h1 := hp.sharedAlignment
  have h2 := hp.sharedBase
  show (L.sharedBase + o) % n = 0
  rw [h2]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans hn (Nat.dvd_of_mod_eq_zero h1)) ho)

/-- `sharedLoad_noFault` with the access size named. -/
theorem rd_nonub' {t : TState} {w base pc n : Nat} {ds : List Nat} {off : Int} {x : BitVec 64}
    {e : Event} {o : Option TState} (hr : t.regs base = some (.bits 32 x)) (hw : w / 8 ≠ 0)
    (hn : w / 8 * ds.length = n) (hal : (smLoc L g x off).addr % n = 0)
    (hf : Fires pc (loadTmpl Assumptions.all L g t .shared false w ds base off) e o) :
    ∀ f, e.kind ≠ .ub f := by
  subst hn
  exact sharedLoad_noFault hr hw hal hf

theorem noUbAt_vm (hp : Pre P L m) (d : D) (hs : d.site = .vm) (hw : w = warpW L g)
    (ht : tidOf L g < 128) (hv : ∃ v < 4, d.vs = W v) : W0NoUbAt P L g w d := by
  obtain ⟨v, hv4, hvs⟩ := hv
  have hal := wsLoc_al hp (vm_loc hp ht hvs hv4) (n := 4) (by decide) (by omega)
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  subst hw
  cases hs
  w0_shapeS
  change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
  exact rd_nonub' (rg 1001) (by decide) (by decide) hal hf

theorem xor4 (a : Nat) : (4 * a ^^^ 256) % 4 = 0 := by
  have h := Nat.xor_mod_two_pow (n := 2) (a := 4 * a) (b := 256)
  rw [h, Nat.mul_mod_right]
  norm_num

theorem noUbAt_row (hp : Pre P L m) (d : D) (hs : d.site = .mld ∨ d.site = .eld)
    (hw : w = warpW L g) (ht : tidOf L g < 128) : W0NoUbAt P L g w d := by
  have hal := wsLoc_al hp (r14_loc (g := g) hp ht) (n := 4) (by decide)
    (by have := xor4 (tidOf L g); omega)
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  subst hw
  rcases hs with hs | hs <;> cases hs <;> w0_shapeS <;>
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact rd_nonub' (rg 472) (by decide) (by decide) hal hf

theorem noUbAt_pld (hp : Pre P L m) (d : D) (hs : ∃ k, d.site = .pld k)
    (hw : w = warpW L g) (ht : tidOf L g < 128) : W0NoUbAt P L g w d := by
  obtain ⟨k, hs⟩ := hs
  have hal : ∀ j : Nat, j < 8 →
      (smLoc L g (r17W L g (warpW L g)) (204800 + 512 * (j : Int))).addr % 16 = 0 :=
    fun j hj => wsLoc_al hp (r17_loc (g := g) hp ht hj) (n := 16) (by decide) (by omega)
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  subst hw
  cases hs
  fin_cases k <;> w0_shapeS
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact rd_nonub' (rg 475) (by decide) (by decide) (hal 0 (by decide)) hf
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact rd_nonub' (rg 475) (by decide) (by decide) (hal 1 (by decide)) hf
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact rd_nonub' (rg 475) (by decide) (by decide) (hal 2 (by decide)) hf
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact rd_nonub' (rg 475) (by decide) (by decide) (hal 3 (by decide)) hf
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact rd_nonub' (rg 475) (by decide) (by decide) (hal 4 (by decide)) hf
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact rd_nonub' (rg 475) (by decide) (by decide) (hal 5 (by decide)) hf
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact rd_nonub' (rg 475) (by decide) (by decide) (hal 6 (by decide)) hf
  · change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
    exact rd_nonub' (rg 475) (by decide) (by decide) (hal 7 (by decide)) hf

/-! ### The stores -/

/-- What a store's payload needs: its source registers hold values of the element's width. -/
@[expose]
def PayMem (t : TState) (ins : Instr) : Prop :=
  ∀ a, ins.op = .mem a → ∀ r, Opnd.reg r ∈ a.srcs →
    ∃ v, t.regs r = some v ∧ v.bytes = a.elem.width / 8

/-- The obligation of a store site: no fault when the payload registers hold their values. -/
abbrev W0NoUbPay (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) (d : D) : Prop :=
  ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
    (Control.sites P L g w).AtD d t → (Control.sites P L g w).inv d →
    kernel.code[(Control.sites P L g w).pc d]? = some ins →
    Fires ((Control.sites P L g w).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
    PayMem t ins → ∀ f, e.kind ≠ .ub f

/-- **A weak shared store at an aligned address of a payload of the element's width is no
fault.** -/
theorem store_nonub {t : TState} {w base pc n : Nat} {off : Int} {srcs : List Opnd}
    {x : BitVec 64} {e : Event} {o : Option TState}
    (hr : t.regs base = some (.bits 32 x)) (hw : w / 8 ≠ 0) (hn : w / 8 * srcs.length = n)
    (hal : (smLoc L g x off).addr % n = 0) (hsub : t.sub < srcs.length)
    (hall : ∀ o ∈ srcs, ∃ r, o = .reg r)
    (hpay : ∀ r, Opnd.reg r ∈ srcs → ∃ v, t.regs r = some v ∧ v.bytes = w / 8)
    (hf : Fires pc (storeTmpl L g t .shared w base off srcs) e o) :
    ∀ f, e.kind ≠ .ub f := by
  subst hn
  intro f he
  have h := V5.Core.fires_ub hf he
  obtain ⟨r, hr'⟩ := hall _ (List.getElem_mem hsub)
  have hs : srcs[t.sub]? = some (.reg r) := by rw [List.getElem?_eq_getElem hsub, hr']
  obtain ⟨v, hv, hb⟩ := hpay r (hr' ▸ List.getElem_mem hsub)
  have hal' : ¬ (w / 8 = 0 ∨ (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat %
      (w / 8 * srcs.length) ≠ 0) := by
    intro hh
    rcases hh with hh | hh
    · exact hw hh
    · exact hh hal
  simp only [storeTmpl, sharedWordAddr hr, wrapAddr, elemAcc, bind, Except.bind, hal', ↓reduceIte,
    pure, Except.pure, hs, readValue, readReg, hv, storeValue_of_bytes hb] at h
  cases h

theorem noUbAt_mst (hp : Pre P L m) (d : D) (hs : d.site = .mst ∨ d.site = .est)
    (hw : w = warpW L g) (ht : tidOf L g < 128) : W0NoUbPay P L g w d := by
  have hal := wsLoc_al hp (r13_loc (g := g) hp ht) (n := 4) (by decide) (by omega)
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  subst hw
  rcases hs with hs | hs <;> cases hs <;> w0_shapeS <;>
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 471) (by decide) (by decide) hal
      (by have h1 : el < 1 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf

theorem noUbAt_pst (hp : Pre P L m) (d : D) (hs : ∃ k, d.site = .pst k)
    (hw : w = warpW L g) (ht : tidOf L g < 128) : W0NoUbPay P L g w d := by
  obtain ⟨k, hs⟩ := hs
  have hal : ∀ j : Fin 8, (smLoc L g (pstW L g (warpW L g) j) 0).addr % 16 = 0 :=
    fun j => wsLoc_al hp (pst_loc (g := g) hp ht j) (n := 16) (by decide) (by omega)
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  subst hw
  cases hs
  fin_cases k <;> w0_shapeS
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 988) (by decide) (by decide) (hal ⟨0, by decide⟩)
      (by have h1 : el < 1 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 989) (by decide) (by decide) (hal ⟨1, by decide⟩)
      (by have h1 : el < 1 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 990) (by decide) (by decide) (hal ⟨2, by decide⟩)
      (by have h1 : el < 1 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 991) (by decide) (by decide) (hal ⟨3, by decide⟩)
      (by have h1 : el < 1 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 992) (by decide) (by decide) (hal ⟨4, by decide⟩)
      (by have h1 : el < 1 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 993) (by decide) (by decide) (hal ⟨5, by decide⟩)
      (by have h1 : el < 1 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 994) (by decide) (by decide) (hal ⟨6, by decide⟩)
      (by have h1 : el < 1 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 995) (by decide) (by decide) (hal ⟨7, by decide⟩)
      (by have h1 : el < 1 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf

theorem noUbAt_ost (hp : Pre P L m) (d : D) (hs : ∃ k, d.site = .ost k)
    (hw : w = warpW L g) (ht : tidOf L g < 128) : W0NoUbPay P L g w d := by
  obtain ⟨k, hs⟩ := hs
  have hal : ∀ j : Nat, j < 4 →
      (smLoc L g (r16W L g (warpW L g)) (204800 + 1024 * (j : Int))).addr % 16 = 0 :=
    fun j hj => wsLoc_al hp (r16_loc (g := g) hp ht hj) (n := 16) (by decide) (by omega)
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  subst hw
  cases hs
  fin_cases k <;> w0_shapeS
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 474) (by decide) (by decide) (hal 0 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 474) (by decide) (by decide) (hal 1 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 474) (by decide) (by decide) (hal 2 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf
  · change Fires _ (storeTmpl L g t .shared _ _ _ _) e o at hf
    intro hpay
    exact store_nonub (rg 474) (by decide) (by decide) (hal 3 (by decide))
      (by have h1 : el < 4 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
      (fun r hr => hpay _ rfl r hr) hf

/-- **A weak global store of one element at an aligned address, of a payload of the element's
width, is no fault.** -/
theorem gstore_nonub {t : TState} {w base pc n : Nat} {srcs : List Opnd} {x : BitVec 64}
    {e : Event} {o : Option TState} (hr : t.regs base = some (.bits 64 x)) (hw : w / 8 ≠ 0)
    (hn : w / 8 * srcs.length = n) (hal : (truncBits 64 x + BitVec.ofInt 64 0).toNat % n = 0)
    (hsub : t.sub < srcs.length) (hall : ∀ o ∈ srcs, ∃ r, o = .reg r)
    (hpay : ∀ r, Opnd.reg r ∈ srcs → ∃ v, t.regs r = some v ∧ v.bytes = w / 8)
    (hf : Fires pc (storeTmpl L g t .global w base 0 srcs) e o) : ∀ f, e.kind ≠ .ub f := by
  subst hn
  intro f he
  have h := V5.Core.fires_ub hf he
  obtain ⟨r, hr'⟩ := hall _ (List.getElem_mem hsub)
  have hs : srcs[t.sub]? = some (.reg r) := by rw [List.getElem?_eq_getElem hsub, hr']
  obtain ⟨v, hv, hb⟩ := hpay r (hr' ▸ List.getElem_mem hsub)
  have hal' : ¬ (w / 8 = 0 ∨ (truncBits 64 x + BitVec.ofInt 64 0).toNat %
      (w / 8 * srcs.length) ≠ 0) := by
    intro hh
    rcases hh with hh | hh
    · exact hw hh
    · exact hh hal
  have hal'' : ¬ (w / 8 = 0 ∨ x.toNat % (w / 8 * srcs.length) ≠ 0) := by
    simpa only [V5.Core.truncBits_64, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero] using hal'
  simp only [storeTmpl, globalWordAddr hr, elemAcc, bind, Except.bind, hal'', ↓reduceIte,
    pure, Except.pure, hs, readValue, readReg, hv, storeValue_of_bytes hb] at h
  cases h

/-- The LSE word is 4-byte aligned. -/
theorem lse_al (hp : Pre P L m) :
    (truncBits 64 (lseAddr P L g) + BitVec.ofInt 64 0).toNat % 4 = 0 := by
  rw [lseAddr_eq hp]
  have h := hp.lseAlign
  have e0 : BitVec.ofInt 64 0 = 0 := rfl
  simp only [truncBits, W, e0, add_zero, BitVec.toNat_ofNat, Nat.mod_mod]
  omega

theorem noUbAt_lse (hp : Pre P L m) (d : D) (hs : d.site = .lse) : W0NoUbPay P L g w d := by
  obtain ⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  cases hs
  w0_shapeS
  change Fires _ (storeTmpl L g t .global _ _ _ _) e o at hf
  intro hpay
  exact gstore_nonub (rg 3574) (by decide) (by decide) (lse_al hp)
    (by have h1 : el < 1 := hi; have h2 : t.sub = el := hsub; simp; omega) (by simp)
    (fun r hr => hpay _ rfl r hr) hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

end
