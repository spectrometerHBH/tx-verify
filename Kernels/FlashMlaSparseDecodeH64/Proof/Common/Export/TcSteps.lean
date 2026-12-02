-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Export.All
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Export.Rows
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Export
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Export.Nc
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexRecvVal
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Roles
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Measure
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.DequantV5
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg0V5
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.StrictWalkC
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Table
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.RefNext
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.NoUbGather
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Trace
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Ref

section

public section

/-! # The memory rows of every role, and what they give

`MemRows P L X` bundles the rows of `Iface/MemRows.lean`; `mem_rows` proves them all from the roles'
exports (`memRow_<role>`, `memRow_place`). `mem_use` is what they give without addresses: a
memory event of a launched lane is a read, a non-coherent read or a write, never a
read-modify-write (the kernel issues no atomic). `mem_noMbar` combines the roles' footprint
lemmas (`<role>_mem_noMbar`): every memory event of a launched lane is a non-coherent read, a
global write, or a shared read or write of the lane's CTA ending below the mbarriers. The
regions of the shared accesses are the rows' (see each row's note). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

/-- **The memory rows of every role.** -/
structure MemRows (P : Params) (L : Launch) (X : Execution) : Prop where
  startup : MemRow.Startup P L X
  wg0 : MemRow.Wg0 P L X
  wg1 : MemRow.Wg1 P L X
  mma : MemRow.Mma P L X
  tma : MemRow.Tma P L X
  index : MemRow.Index P L X
  dequant : MemRow.Dequant P L X
  place : MemRow.Place P L X

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The rows hold** under `Follow`. -/
theorem mem_rows (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRows P L X :=
  ⟨memRow_startup hp hX hFw, memRow_wg0 hp hX hFw, memRow_wg1 hp hX hFw, memRow_mma hp hX hFw,
    memRow_tma hp hX hFw, memRow_index hp hX hFw, memRow_dequant hp hX hFw,
    memRow_place hp hX hFw⟩

/-- **No read-modify-write**: a memory event of a launched lane is never a `rmw`. -/
theorem mem_use (hR : MemRows P L X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) {a : Acc} {o : List (Option Byte)}
    {n : Option (List Byte)} :
    e.kind ≠ .rmw a o n := by
  intro hk
  have hm : MemRow.MemEvent e := .inr (.inr (.inr ⟨a, o, n, hk⟩))
  rcases hR.place hg he hm with h | h | h | h | h | h | h
  · obtain ⟨-, ⟨_, _, h1, -⟩ | ⟨-, _, _, h1, -⟩⟩ := hR.startup hg he h hm <;> rw [hk] at h1 <;>
      cases h1
  · rcases hR.wg0 hg he h hm with ⟨_, _, h1⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, h1, -⟩ | ⟨_, _, h1, -⟩ <;>
      rw [hk] at h1 <;> cases h1
  · obtain ⟨_, _, h1⟩ := hR.wg1 hg he h hm; rw [hk] at h1; cases h1
  · obtain ⟨_, _, h1⟩ := hR.mma hg he h hm; rw [hk] at h1; cases h1
  · rcases hR.tma hg he h hm with ⟨_, _, h1⟩ | ⟨_, _, h1, -⟩ <;> rw [hk] at h1 <;> cases h1
  · rcases hR.index hg he h hm with ⟨_, _, h1⟩ | ⟨_, _, h1, -⟩ <;> rw [hk] at h1 <;> cases h1
  · rcases hR.dequant hg he h hm with ⟨_, _, h1⟩ | ⟨_, _, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ <;>
      rw [hk] at h1 <;> cases h1

/-- **No memory access of a launched lane reaches the mbarriers**: a memory event is a
non-coherent read, a global write, or a shared read or write of the lane's CTA ending below the
mbarriers. -/
theorem mem_noMbar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hm : MemRow.MemEvent e) :
    (∃ a bs, e.kind = .nc a bs) ∨ (∃ a bs, e.kind = .wr a bs ∧ a.loc.space = .global) ∨
      ∃ a : Acc, ((∃ bs, e.kind = .rd a bs) ∨ ∃ bs, e.kind = .wr a bs) ∧ a.loc.space = .shared ∧
        a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
          a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo := by
  have hR := mem_rows hp hX hFw
  rcases hR.place hg he hm with h | h | h | h | h | h | h
  · exact .inr (.inr (startup_mem_noMbar hp hX hFw hg he h hm))
  · exact wg0_mem_noMbar hp hX hFw hg he h hm
  · exact .inl (hR.wg1 hg he h hm)
  · exact .inl (hR.mma hg he h hm)
  · rcases tma_mem_noMbar hp hX hFw hg he h hm with h1 | ⟨a, hk, h2⟩
    · exact .inl h1
    · exact .inr (.inr ⟨a, .inl hk, h2⟩)
  · rcases ix_mem_noMbar hp hX hFw hg he h hm with h1 | ⟨a, hk, h2⟩
    · exact .inl h1
    · exact .inr (.inr ⟨a, .inr hk, h2⟩)
  · rcases dq_mem_noMbar hp hX hFw hg he h hm with h1 | h2
    · exact .inl h1
    · exact .inr (.inr h2)

/-- **The event of a thread access**: a read, a write or a read-modify-write of the access, a
memory event. -/
theorem access_event {g k : Nat} {a : Acc} {w : Bool} (hI : X.Access (g, k) a w) :
    ∃ ev, X.get (g, k) = some ev ∧ ((∃ bs, ev.kind = .rd a bs) ∨ (∃ bs, ev.kind = .wr a bs) ∨
      ∃ o n, ev.kind = .rmw a o n) ∧ MemRow.MemEvent ev := by
  rcases hI with ⟨bs, ⟨pc, h⟩, -⟩ | ⟨bs, ⟨pc, h⟩, -⟩ | ⟨o, n, pc, h⟩
  · exact ⟨_, h, .inl ⟨bs, rfl⟩, .inl ⟨a, bs, rfl⟩⟩
  · exact ⟨_, h, .inr (.inl ⟨bs, rfl⟩), .inr (.inr (.inl ⟨a, bs, rfl⟩))⟩
  · exact ⟨_, h, .inr (.inr ⟨o, n, rfl⟩), .inr (.inr (.inr ⟨a, o, n, rfl⟩))⟩

/-- **A thread access's place**: a global access, or a shared access of the lane's CTA between the
shared base and the first mbarrier (`mem_noMbar`; an access is no non-coherent read). -/
theorem access_place (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {a : Acc} {w : Bool} (hI : X.Access (g, k) a w) :
    a.loc.space = .global ∨ (a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧
      L.sharedBase ≤ a.loc.addr ∧ a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo) := by
  obtain ⟨ev, hget, hk, hm⟩ := access_event hI
  have hsz : ∀ a', ((∃ bs, ev.kind = .rd a' bs) ∨ ∃ bs, ev.kind = .wr a' bs) → a' = a := by
    rintro a' (⟨_, h⟩ | ⟨_, h⟩) <;> rcases hk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;>
      rw [h'] at h <;> cases h <;> rfl
  rcases mem_noMbar hp hX hFw (V5.Frame.lt_of_get hX hget) hget hm with ⟨a', bs', h⟩ |
    ⟨a', bs', h, hgl⟩ | ⟨a', h, hb⟩
  · rcases hk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
  · obtain rfl := hsz a' (.inr ⟨bs', h⟩)
    exact .inl hgl
  · obtain rfl := hsz a' h
    exact .inr hb

/-- **A thread's shared access is in its CTA's workspace below the mbarriers**: a shared byte a
memory access of a thread covers is a byte of the thread's CTA between the shared base and the
first mbarrier (the thread half of `async_below`, from `access_place`). -/
theorem access_below (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {a : Acc} {w : Bool} (h : X.Access (g, k) a w) {b : Loc}
    (hc : a.Covers b) (hs : b.space = .shared) :
    b.cta = g / L.block ∧ L.sharedBase ≤ b.addr ∧ b.addr < L.sharedBase + Region.mbars.lo := by
  obtain ⟨hbs, hbc, hlo, hhi⟩ := hc
  have hbs' : b.space = a.loc.space := hbs
  rcases access_place hp hX hFw h with hg | ⟨-, hc', hb0, hb1⟩
  · rw [hs, hg] at hbs'
    cases hbs'
  · have hbc' : b.cta = a.loc.cta := hbc
    have hlo' : a.loc.addr ≤ b.addr := hlo
    have hhi' : b.addr < a.loc.addr + a.size := hhi
    exact ⟨hbc'.trans hc', by omega, by omega⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The non-coherent reads of the kernel are allocated

A `.nc` read of a launched lane is its role's: warpgroup 0's (`wg0_ncAlloc`), the MMA warp's
(`mma_ncAlloc`), the TMA warp's (`tma_ncAlloc`), the index warp's (`index_ncAlloc`) or warpgroup
2's (`dequant_ncAlloc`) or the idle code's (`wg1_ncAlloc`); the startup makes none. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every `.nc` read covers allocated input bytes**. -/
theorem nc_alloc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X)
    {g k : Nat} {e : Event} (he : X.get (g, k) = some e) {a : Acc} {bs : List (Option Byte)}
    (hk : e.kind = .nc a bs) (l : Loc) (hc : a.Covers l) : NcRead P m l := by
  have hg := V5.Frame.lt_of_get hX he
  have hm : MemRow.MemEvent e := .inr (.inl ⟨a, bs, hk⟩)
  rcases (mem_rows hp hX hFw).place hg he hm with h | h | h | h | h | h | h
  · obtain ⟨a', hk', -⟩ := startup_mem_noMbar hp hX hFw hg he h hm
    rcases hk' with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [hk] at h' <;> cases h'
  · exact wg0_ncAlloc hp hX hFw hnu he h hk l hc
  · exact wg1_ncAlloc hp hX hFw he h hk l hc
  · exact mma_ncAlloc hp hX hFw he h hk l hc
  · exact tma_ncAlloc hp hX hFw he h hk l hc
  · exact index_ncAlloc hp hX hFw he h hk l hc
  · exact dequant_ncAlloc hp hX hFw he h hk l hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The stage of a lane's score loads

At every state of a lane of warps 0–3 in warpgroup 0's machine, a score-load site's `arm` is the
comparison of the lane's warp word with `1` (`w0_sldArm`, by induction along the trace with
`Wg0.sld_succ`): the lanes of a warp are at one of the two pc orders. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {X : Execution}

/-- **The score loads' arm at a state of warpgroup 0.** -/
theorem w0_sldArm (hFw : Follow P L X) (hnu : ¬ HasUb X) {y : Nat} (hw : warp L y < 4)
    (hy : y < L.threads) :
    ∀ {t : Nat}, t ≤ (X.tr y).length → ∀ {d : Wg0.Control.D} {n : Cls → Nat},
      threadStateAt P L X y t = some (some (.inr ⟨.inl .wg0, d⟩, n)) →
      Wg0.SldOk (warpW L y) d := by
  intro t
  induction t with
  | zero =>
    intro _ d n hσ
    rcases wg0_pred hFw hnu hw hy (Nat.zero_le _) hσ with ⟨t', ht', -⟩ | hs
    · omega
    · intro a k hk
      rw [hs] at hk
      cases hk
  | succ t ih =>
    intro ht d n hσ
    rcases wg0_pred hFw hnu hw hy ht hσ with ⟨t', ht', d', n', e, -, hs', hS⟩ | hs
    · obtain rfl : t' = t := by omega
      exact Wg0.sld_succ hS (ih (by omega) hs')
    · intro a k hk
      rw [hs] at hk
      cases hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The Tensor Memory rows of every role, and what they give

`TmemRows P L X` bundles the rows of `Iface/TmemRows.lean`; `tmem_rows` proves them all from the
roles' exports (`tmemRow_<role>`, `tmemRow_place`). `tmem_res` is what the classes use of them: a
paired Tensor Memory operation (`.resource`) of a launched lane is the startup's allocation of 512
columns or its relinquishment, in warp 0, or warpgroup 0's deallocation at pc 1840; all of CTA
group 1. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

/-- **The Tensor Memory rows of every role.** -/
structure TmemRows (P : Params) (L : Launch) (X : Execution) : Prop where
  startup : TmemRow.Startup P L X
  wg0 : TmemRow.Wg0 P L X
  wg1 : TmemRow.Wg1 P L X
  mma : TmemRow.Mma P L X
  tma : TmemRow.Tma P L X
  index : TmemRow.Index P L X
  dequant : TmemRow.Dequant P L X
  place : TmemRow.Place P L X

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The rows hold** under `Follow`. -/
theorem tmem_rows (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRows P L X :=
  ⟨tmemRow_startup hp hX hFw, tmemRow_wg0 hp hX hFw, tmemRow_wg1 hp hX hFw,
    tmemRow_mma hp hX hFw, tmemRow_tma hp hX hFw, tmemRow_index hp hX hFw,
    tmemRow_dequant hp hX hFw, tmemRow_place hp hX hFw⟩

/-- **The paired Tensor Memory operations**: the startup's allocation of 512 columns or its
relinquishment, in warp 0, or warpgroup 0's deallocation at pc 1840; of CTA group 1. -/
theorem tmem_res (hR : TmemRows P L X) {g k : Nat} {e : Event} {grp : CtaGroup}
    {dst : Option Loc} {act : Tmem.Request} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hk : e.kind = .tc (.resource grp dst act)) :
    grp = .one ∧ ((StartupAt e.pc ∧ warp L g = 0 ∧ (act = .alloc 512 ∨ act = .relinquish)) ∨
      (Wg0At L g e.pc ∧ e.pc = 1840)) := by
  rcases hR.place hg he hk with h | h | h | h | h | h | h
  · obtain ⟨hw, ⟨d, hk'⟩ | hk'⟩ := hR.startup hg he h hk <;> rw [hk] at hk' <;> cases hk'
    · exact ⟨rfl, .inl ⟨h, hw, .inl rfl⟩⟩
    · exact ⟨rfl, .inl ⟨h, hw, .inr rfl⟩⟩
  · obtain h1 | h1 | h1 | h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨hpc, d, a, h1⟩ :=
      hR.wg0 hg he h hk <;> rw [hk] at h1 <;> cases h1
    exact ⟨rfl, .inr ⟨h, hpc⟩⟩
  · exact (hR.wg1 hg he h hk).elim
  · obtain h1 | ⟨_, _, -, -, h1, -⟩ | ⟨_, h1, -⟩ | ⟨_, _, -, -, h1, -⟩ |
        ⟨_, _, _, -, -, h1, -⟩ := hR.mma hg he h hk <;>
      rw [hk] at h1 <;> cases h1
  · exact (hR.tma hg he h hk).elim
  · exact (hR.index hg he h hk).elim
  · exact (hR.dequant hg he h hk).elim

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The MMA warp's tensor-core events

An MMA or a copy of a launched lane is the MMA warp's (`mma_place`), from the Tensor Memory
rows of the roles; `cover_one`: a byte a one-byte access covers is its location. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {X : Execution}

/-- An MMA or a copy of a launched lane is the MMA warp's. -/
theorem mma_place (hR : TmemRows P L X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) {c : TcKind} (hk : e.kind = .tc c)
    (hc : (∃ d s acc mk, c = .mma d s acc mk) ∨ ∃ s, c = .cp s) : MmaAt L g e.pc := by
  rcases hR.place hg he hk with h | h | h | h | h | h | h
  · obtain ⟨-, ⟨dst, h1⟩ | h1⟩ := hR.startup hg he h hk <;> rw [hk] at h1 <;> cases h1 <;>
      rcases hc with ⟨_, _, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
  · rcases hR.wg0 hg he h hk with h1 | h1 | h1 | h1 | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ |
      ⟨-, _, _, h1⟩ <;> rw [hk] at h1 <;> cases h1 <;>
      rcases hc with ⟨_, _, _, _, h2⟩ | ⟨_, h2⟩ <;> cases h2
  · exact (hR.wg1 hg he h hk).elim
  · exact h
  · exact (hR.tma hg he h hk).elim
  · exact (hR.index hg he h hk).elim
  · exact (hR.dequant hg he h hk).elim

/-- A covered byte of a one-byte access is its location. -/
theorem cover_one {a : Acc} {b : Loc} (hc : a.Covers b) (h1 : a.size = 1) : b = a.loc := by
  obtain ⟨h2, h3, h4, h5⟩ := hc
  rw [h1] at h5
  have h4' : a.loc.addr ≤ b.addr := h4
  have h5' : b.addr < a.loc.addr + 1 := h5
  cases b
  cases hl : a.loc
  rw [hl] at h2 h3 h4' h5'
  simp only at h2 h3 h4' h5' ⊢
  subst h2 h3
  simp only [Loc.mk.injEq, true_and]
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Barrier 9's ordinals among the role's

With `R` blocks, the role's events on barrier 9 below the role ordinal `3 r` are `2 r` (`r ≤ R`),
below `3 R + b` they are `2 R + min b 6`; the exchange sites sit between barrier 9's events
(`w0Cnt9_site`: the sites after block `r`'s first barrier and its pair barrier, and before and
after its last barrier, count `2 r + 1` and `2 r + 2`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

theorem w0Cnt9_loop (R p : Nat) : ∀ r ≤ R, w0IdCnt R p 9 (3 * r) = 2 * r := by
  intro r
  induction r with
  | zero => intro; simp [w0IdCnt]
  | succ r ih =>
    intro hr
    rw [show 3 * (r + 1) = 3 * r + 2 + 1 by omega, w0IdCnt_succ, w0IdCnt_succ, w0IdCnt_succ,
      ih (by omega)]
    simp only [Wg0.idAt]
    split_ifs <;> omega

theorem w0Cnt9_epi (R p : Nat) : ∀ b ≤ 7, w0IdCnt R p 9 (3 * R + b) = 2 * R + min b 6 := by
  intro b
  induction b with
  | zero => intro; simpa using w0Cnt9_loop R p R le_rfl
  | succ b ih =>
    intro hb
    rw [← Nat.add_assoc, w0IdCnt_succ, ih (by omega)]
    simp only [Wg0.idAt]
    split_ifs <;> omega

/-- **The sites of a block between its barriers**: the exchange store (after the block's first
barrier and the pair barrier, before barrier 9) is at count `2 r + 1`, the load after it at
`2 r + 2`. -/
theorem w0Cnt9_site (R p : Nat) {r : Nat} (hr : r < R) :
    w0IdCnt R p 9 (3 * r + 2) = 2 * r + 1 ∧ w0IdCnt R p 9 (3 * r + 3) = 2 * r + 2 := by
  have h0 := w0Cnt9_loop R p r hr.le
  have h2 : w0IdCnt R p 9 (3 * r + 2) = 2 * r + 1 := by
    rw [show 3 * r + 2 = 3 * r + 1 + 1 by omega, w0IdCnt_succ, w0IdCnt_succ, h0]
    simp only [Wg0.idAt]
    split_ifs <;> omega
  refine ⟨h2, ?_⟩
  rw [w0IdCnt_succ, h2]
  simp only [Wg0.idAt]
  split_ifs <;> omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The collectives of warps 0 to 3: the states and the count

A lane of warps 0 to 3 is in the startup, then in warpgroup 0's machine (`w0_cls`). The
collectives of warp `w` are `collList w`: the startup's, and for the warps 0 and 1 the four
elections of the output chunks. A warpgroup 0 state has made the startup's collectives and the
chunks before its site (`ncT_w0`); a step adds one exactly at an election (`w0_step`), which the
warps 2 and 3 never reach (`w0_noOel`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- The lanes of warp `w` of CTA `c`. -/
@[expose]
def W0Lane (L : Launch) (w c y : Nat) : Prop := y < L.threads ∧ warpOf L y = w ∧ y / L.block = c

/-- A state of warpgroup 0's machine. -/
abbrev w0S (P : Params) (L : Launch) (x : Nat) (d : Wg0.Control.D) (n : Cls → Nat) :
    (thread P L x).D := (.inr ⟨.inl .wg0, d⟩, n)

/-- The collectives of a warp before warpgroup 0's code. -/
@[expose]
def w0Base (w : Nat) : Nat := if w = 0 then 4 else 2

theorem w0_site_pc (s : Wg0.Site) : 103 ≤ s.pc := by
  rcases wg0_pc s with h | ⟨-, h⟩ <;> omega

theorem ncW_w0 {w pc : Nat} (hw : w < 4) (h : 103 ≤ pc) :
    ncW w pc = w0Base w + if w < 2 then Wg0.segOf pc else 0 := by
  have h6 : 6 < pc := by omega
  have h9 : 9 < pc := by omega
  have h16 : 16 < pc := by omega
  have h31 : 31 < pc := by omega
  interval_cases w <;>
    simp [ncW, collList, w0Base, Wg0.segOf, List.filter_cons, h6, h9, h16, h31] <;>
    split_ifs <;> simp_all

theorem pc_w0 (d : Wg0.Control.D) (n : Cls → Nat) :
    (thread P L x).pc (w0S P L x d n) = d.site.pc := rfl

theorem ncT_w0 (hw : warpOf L x < 4) (d : Wg0.Control.D) (n : Cls → Nat) :
    ncT P L x (w0S P L x d n) =
      w0Base (warpOf L x) + if warpOf L x < 2 then Wg0.segOf d.site.pc else 0 := by
  unfold ncT
  rw [pc_w0]
  exact ncW_w0 hw (w0_site_pc _)

/-- **A state of a lane of warps 0 to 3** is a startup state before its hand-over, or a state of
warpgroup 0's machine. -/
theorem w0_cls (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x < 4) {k : Nat}
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ Startup.RefW L x d (n .shfl) ∧ Startup.exitOf d = none) ∨
      ∃ d n, σ = w0S P L x d n := by
  have hJ := (follow_iff.mp hFw x hx k).2 σ hσ
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨e | r, d⟩
  · obtain ⟨-, hW, -⟩ := hJ
    exact .inl ⟨d, n, rfl, hW, by simpa [startupEnter] using glue_gate hσ⟩
  · cases e with
    | wg0 => exact .inr ⟨d, n, rfl⟩
    | dequant | wg1 =>
      obtain ⟨-, -, -, h⟩ := hJ
      simp only [Entry.wg, wgOf, tidOf] at h
      simp only [warpOf, tidOf] at hw
      omega
  · exact hJ.elim

/-- **A step from a startup state into warpgroup 0 lands at its first site.** -/
theorem startup_to_w0 (hp : Pre P L m) (hw : warpOf L x < 4) {d : Startup.D} {n : Cls → Nat}
    {e : Event} {σ' : (thread P L x).D} {d'' : Wg0.Control.D} {n'' : Cls → Nat}
    (hW : Startup.RefW L x d (n .shfl))
    (hn : (thread P L x).next (.inl d, n) e = some (some σ')) (hs' : σ' = w0S P L x d'' n'') :
    d''.site = .smr := by
  rw [next_startup] at hn
  rcases hsu : Startup.succ L x d e with _ | _ | d'
  · rw [hsu] at hn; cases hn
  · rw [hsu] at hn; cases hn
  · rw [hsu] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    subst hn
    by_cases hx' : Startup.exitOf d' = none
    · have hg : selectRole (startupEnter P L x) (sel P L x) d' = none :=
        selectRole_none.mpr (by simpa [startupEnter] using hx')
      simp only [V5.SiteMachine.enter, hg] at hs'
      cases hs'
    · obtain ⟨hb, hd'⟩ := succ_enter hsu hx'
      have hpc := enter_pc hp hW hb hd' (n' := V5.SiteMachine.bump cls n e)
      rw [entry_pc_eq hp] at hpc
      simp only [hw, ↓reduceIte] at hpc
      have h1 := congrArg (thread P L x).pc hs'
      exact wg0_pc103 (h1.symm.trans hpc)

/-- **The elections** are reached by the warps 0 and 1 only: a lane of warps 2 and 3 is at no
election. -/
theorem w0_noOel (hp : Pre P L m)
    (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x < 4) (h2 : 2 ≤ warpOf L x) :
    ∀ k σ, k ≤ (X.tr x).length → threadStateAt P L X x k = some (some σ) →
      ∀ d n, σ = w0S P L x d n → d.site.isOel = false := by
  refine thread_inv (X := X) (g := x) (fun k σ =>
    ∀ d n, σ = w0S P L x d n → d.site.isOel = false) ?_ ?_
  · intro d n h
    cases h
  · intro k e s s' he hσ hI hn
    rcases w0_cls hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨d, n, rfl⟩
    · intro d'' n'' hs'
      rw [startup_to_w0 hp hw hW hn hs']
      rfl
    · intro d'' n'' hs'
      rw [next_frag] at hn
      rcases hsu : (frag P L x .wg0).next d e with _ | _ | d'
      · rw [hsu] at hn; cases hn
      · rw [hsu] at hn; cases hn
      · rw [hsu] at hn
        simp only [Option.map_some, Option.some.injEq] at hn
        subst hn
        simp only [w0S, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
          at hs'
        obtain ⟨rfl, -⟩ := hs'
        by_contra hoel
        have hsu' : Wg0.Control.succ P L x (warpW L x) d e = some (some d') := hsu
        obtain ⟨-, hgt⟩ := Wg0.succ_oel (batch_in hp x) hsu' (by simpa using hoel)
        have : scmpi .gt .s (warpW L x) 1 = true := by
          simp only [warpW]
          generalize hk : warpOf L x = k
          rw [hk] at h2 hw
          interval_cases k <;> decide
        rw [this] at hgt
        cases hgt

theorem w0_pc_coll (s : Wg0.Site) : s.pc ∈ collPcs ↔ s.isOel = true := by
  cases s with
  | sld arm k => cases arm <;> fin_cases k <;> simp [Wg0.Site.pc, collPcs, Wg0.Site.isOel]
  | ost2 c k =>
    fin_cases c <;> fin_cases k <;> simp [Wg0.Site.pc, collPcs, Wg0.Site.isOel, Wg0.ost2Base]
  | pst k | pld k | ost k => fin_cases k <;> simp [Wg0.Site.pc, collPcs, Wg0.Site.isOel]
  | rld c | rldw c | rst c | rstw c | old c | oldw c | ofpx c | obar c | oel c | otma c =>
    fin_cases c <;> simp [Wg0.Site.pc, collPcs, Wg0.Site.isOel]
  | _ => simp [Wg0.Site.pc, collPcs, Wg0.Site.isOel]

/-- A step of warpgroup 0's machine. -/
theorem w0_next {d : Wg0.Control.D} {n : Cls → Nat} {e : Event} {σ' : (thread P L x).D}
    (hn : (thread P L x).next (w0S P L x d n) e = some (some σ')) :
    ∃ d', Wg0.Control.succ P L x (warpW L x) d e = some (some d') ∧
      σ' = w0S P L x d' (V5.SiteMachine.bump cls n e) := by
  rw [next_frag] at hn
  rcases hsu : (frag P L x .wg0).next d e with _ | _ | d'
  · rw [hsu] at hn; cases hn
  · rw [hsu] at hn; cases hn
  · rw [hsu] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    exact ⟨d', hsu, hn.symm⟩

theorem gt_warpW (hw : warpOf L x < 12) :
    scmpi .gt .s (warpW L x) 1 = decide (1 < warpOf L x) := by
  simp only [warpW]
  generalize hk : warpOf L x = k
  rw [hk] at hw
  interval_cases k <;> decide

/-- **A step of a lane of warps 0 to 3 keeps the pc count.** -/
theorem w0_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x < 4)
    {k : Nat} {σ σ' : (thread P L x).D} {e : Event}
    (he : X.get (x, k) = some e) (hσ : threadStateAt P L X x k = some (some σ))
    (hn : (thread P L x).next σ e = some (some σ')) :
    ncT P L x σ' = ncT P L x σ + if (thread P L x).pc σ ∈ collPcs then 1 else 0 := by
  rcases w0_cls hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨d, n, rfl⟩
  · exact startup_nc_step hp hX hFw hub hx he hσ hn
  · obtain ⟨d', hsu, rfl⟩ := w0_next hn
    rw [ncT_w0 hw, ncT_w0 hw, pc_w0]
    simp only [w0_pc_coll]
    have hk : k < (X.tr x).length := (List.getElem?_eq_some_iff.mp he).1
    by_cases h2 : 2 ≤ warpOf L x
    · have := w0_noOel hp hFw hx hw h2 k _ hk.le hσ d n rfl
      simp [this, show ¬ warpOf L x < 2 by omega]
    · have hlt : warpOf L x < 2 := by omega
      have hg : scmpi .gt .s (warpW L x) 1 = false := by
        rw [gt_warpW (by omega)]; simpa using hlt
      have hs := Wg0.succ_seg hg (batch_in hp x) hsu
      simp only [hlt, ite_true, Wg0.segOf_site, hs]
      split_ifs <;> omega

theorem collList_sub (w : Nat) : ∀ p ∈ collList w, p ∈ collPcs := by
  unfold collList
  split_ifs <;> decide

/-- **An election state is of the warps 0 and 1.** -/
theorem w0_lt2 (hp : Pre P L m) (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x < 4)
    {k : Nat} {d : Wg0.Control.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X x k = some (some (w0S P L x d n)))
    (hc : d.site.isOel = true) : warpOf L x < 2 := by
  obtain ⟨k', hk', hσ'⟩ : ∃ k', k' ≤ (X.tr x).length ∧
      threadStateAt P L X x k' = some (some (w0S P L x d n)) := by
    by_cases hk : k ≤ (X.tr x).length
    · exact ⟨k, hk, hσ⟩
    · exact ⟨(X.tr x).length, le_rfl, by
        rw [← threadState_of_le (P := P) (L := L) (X := X) (g := x) (k := k) (by omega)]
        exact hσ⟩
  by_contra h2
  have := w0_noOel hp hFw hx hw (by omega) k' _ hk' hσ' d n rfl
  rw [this] at hc
  cases hc

/-- **The pc of a collective state of warps 0 to 3 is one of the warp's list.** -/
theorem w0_reach (hp : Pre P L m) (hFw : Follow P L X) (hx : x < L.threads)
    (hw : warpOf L x < 4) {k : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ))
    (hc : (thread P L x).pc σ ∈ collPcs) : (thread P L x).pc σ ∈ collList (warpOf L x) := by
  rcases w0_cls hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨d, n, rfl⟩
  · rw [pc_startup] at hc ⊢
    by_cases h0 : warpOf L x = 0
    · rcases startup_coll_site hW hc with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hj, h0]; fin_cases j <;> simp [Startup.Site.pc, collList]
      · rw [hj, h0]; fin_cases j <;> simp [Startup.Site.pc, collList]
    · obtain ⟨j, hj⟩ := sh_site h0 hW hc
      have : ∀ p ∈ ([6, 9] : List Nat), p ∈ collList (warpOf L x) := by
        unfold collList
        split_ifs <;> intro p hp <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢ <;> omega
      rw [hj]; fin_cases j <;> exact this _ (by simp [Startup.Site.pc])
  · rw [pc_w0, w0_pc_coll] at hc
    obtain ⟨c, hc'⟩ : ∃ c, d.site = .oel c := by
      generalize d.site = s at hc
      cases s <;> simp [Wg0.Site.isOel] at hc ⊢
    have hlt : warpOf L x < 2 := w0_lt2 hp hFw hx hw hσ (by rw [hc']; rfl)
    rw [pc_w0, hc']
    rcases (by omega : warpOf L x = 0 ∨ warpOf L x = 1) with h | h <;> rw [h] <;> fin_cases c <;>
      simp [Wg0.Site.pc, collList]

/-- **A state of warps 0 to 3 is at a collective exactly when its pc is the list's entry at its
count.** -/
theorem w0_at (hp : Pre P L m) (hFw : Follow P L X) (hx : x < L.threads) (hw : warpOf L x < 4)
    {k : Nat} {σ : (thread P L x).D} (hσ : threadStateAt P L X x k = some (some σ)) :
    CollAt P L x σ ↔
      (collList (warpOf L x))[ncT P L x σ]? = some ((thread P L x).pc σ) := by
  rw [collAt_iff]
  unfold ncT
  rw [getElem_ncW_coll]
  exact ⟨w0_reach hp hFw hx hw hσ, collList_sub _ _⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A lane of warps 0 to 3 at the vote is released

The vote is reached from the load of the row maxima (`Wg0.succ_vote`), whose event is a load: the
lane's last event never blocks. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- **A lane of warps 0 to 3 at the vote is released.** -/
theorem w0_vote_rel (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x < 4)
    {d : Wg0.Control.D} {n : Cls → Nat}
    (hσ : threadStateAt P L X x (X.tr x).length = some (some (w0S P L x d n)))
    (hs : d.site = .vote) : Step.Released L X x := by
  by_cases h0 : (X.tr x).length = 0
  · exact V5.Progress.released_nil (List.length_eq_zero_iff.mp h0)
  have hlen : 0 < (X.tr x).length := Nat.pos_of_ne_zero h0
  obtain ⟨ey, hey⟩ : ∃ ey, (X.tr x)[(X.tr x).length - 1]? = some ey :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hst : threadStateAt P L X x ((X.tr x).length - 1 + 1) =
      some (some (w0S P L x d n)) := by
    rw [Nat.sub_add_cancel hlen]; exact hσ
  obtain ⟨σm, hσm, hnm⟩ := prev_state hey hst
  have heyget : X.get (x, (X.tr x).length - 1) = some ey := hey
  have hney : ∀ f, ey.kind ≠ .ub f := fun f hf => hub ⟨(x, (X.tr x).length - 1), ey.pc, f, by
    rw [heyget]; obtain ⟨pc, kd⟩ := ey; simp only at hf; rw [hf]⟩
  rcases w0_cls hFw hx hw hσm with ⟨dm, nm, rfl, hWm, -⟩ | ⟨dm, nm, rfl⟩
  · have := startup_to_w0 hp hw hWm hnm rfl
    rw [this] at hs
    cases hs
  · obtain ⟨d', hsu, hσeq⟩ := w0_next hnm
    simp only [w0S, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hσeq
    obtain ⟨rfl, -⟩ := hσeq
    have hmld := Wg0.succ_vote (batch_in hp x) hsu hs
    obtain ⟨σ0m, hσ0m, -, -, hevm⟩ := ev_state hp hX hFw heyget hney
    rw [hσm] at hσ0m
    obtain rfl := Option.some.inj (Option.some.inj hσ0m)
    obtain ⟨-, hKm⟩ : Wg0.Ev P L x (warpW L x) dm ey := hevm
    unfold Wg0.EvK at hKm
    rw [hmld] at hKm
    rcases hKm with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩
    · exact V5.Progress.released_of_unblocking heyget (by rw [hk]; trivial)
    · exact (hney f hk).elim

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The warp-pair barrier's ordinals among the role's

With `R` blocks, a lane of warp parity `p` has the role's events on barrier `10 + p` below the role
ordinal `3 r` (`r ≤ R`) exactly `r` (`w0CntP_loop`), below the epilogue's ordinals `3 R + b` also
`R` (`w0CntP_epi`); the exchange sites after block `r`'s first barrier (the stores, ordinal
`3 r + 1`) count `r`, those after the pair barrier (the loads, the P stores) count `r + 1`
(`w0CntP_site`). Barrier 9 is `Common/Wg0Cnt9.lean`'s. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof

theorem w0CntP_loop (R p : Nat) : ∀ r ≤ R, w0IdCnt R p (10 + p) (3 * r) = r := by
  intro r
  induction r with
  | zero => intro; simp [w0IdCnt]
  | succ r ih =>
    intro hr
    rw [show 3 * (r + 1) = 3 * r + 2 + 1 by omega, w0IdCnt_succ, w0IdCnt_succ, w0IdCnt_succ,
      ih (by omega)]
    simp only [Wg0.idAt]
    split_ifs <;> omega

theorem w0CntP_epi (R : Nat) {p : Nat} (hp : p < 2) :
    ∀ b ≤ 7, w0IdCnt R p (10 + p) (3 * R + b) = R := by
  intro b
  induction b with
  | zero => intro; simpa using w0CntP_loop R p R le_rfl
  | succ b ih =>
    intro hb
    rw [← Nat.add_assoc, w0IdCnt_succ, ih (by omega)]
    simp only [Wg0.idAt]
    split_ifs <;> omega

/-- **The sites of a block around its pair barrier**: the stores (before it) count `r`, the loads
and the P stores (after it) `r + 1`. -/
theorem w0CntP_site (R p : Nat) {r : Nat} (hr : r < R) :
    w0IdCnt R p (10 + p) (3 * r + 1) = r ∧ w0IdCnt R p (10 + p) (3 * r + 2) = r + 1 ∧
      w0IdCnt R p (10 + p) (3 * r + 3) = r + 1 := by
  have h0 := w0CntP_loop R p r hr.le
  have h1 : w0IdCnt R p (10 + p) (3 * r + 1) = r := by
    rw [w0IdCnt_succ, h0]
    simp only [Wg0.idAt]
    split_ifs <;> omega
  have h2 : w0IdCnt R p (10 + p) (3 * r + 2) = r + 1 := by
    rw [w0IdCnt_succ, h1]
    simp only [Wg0.idAt]
    split_ifs <;> omega
  refine ⟨h1, h2, ?_⟩
  rw [w0IdCnt_succ, h2]
  simp only [Wg0.idAt]
  split_ifs <;> omega

/-- Barrier 9's count at the block's first exchange sites (after its first barrier 9): `2 r + 1`. -/
theorem w0Cnt9_pst (R p : Nat) {r : Nat} (hr : r < R) : w0IdCnt R p 9 (3 * r + 1) = 2 * r + 1 := by
  have h0 := w0Cnt9_loop R p r hr.le
  rw [w0IdCnt_succ, h0]
  simp only [Wg0.idAt]
  split_ifs <;> omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The state after an allocation request

The state of a lane right after its allocation request is the startup's store of the word (lane
0) or its read-back, at pc 91 either way (`alloc_state`, `alloc_pc_at`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- The state after an allocation: the store for lane 0, the read-back otherwise. -/
theorem alloc_state {k pc n : Nat} {grp : CtaGroup} {dst : Option Loc}
    (ha : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) (hpc : StartupAt pc) :
    pc = 91 ∧ ∃ x1 x2 n', threadStateAt P L X g (k + 1) = some (some
      (.inl ⟨if PTX.laneOf L g = 0 then .allocSt else .ld, x1, x2⟩, n')) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw ha (fun f h => by cases h)
  obtain ⟨⟨site, x1, x2⟩, n0, rfl, -, -, hE, hx, hp91⟩ := startup_state hJ hi hev hpc' hpc
  obtain rfl : site = .alloc := by
    cases site with
    | alloc => rfl
    | sh j => fin_cases j <;> obtain ⟨r, ok, h⟩ := hE <;> cases h
    | elect j => obtain ⟨_, _, -, h⟩ := hE; cases h
    | allocSt => obtain ⟨col, -, h⟩ := hE; cases h
    | ld => rcases hE with ⟨a, bs, h, -⟩ | ⟨f, h⟩ <;> cases h
    | enter r => simp [Startup.exitOf] at hx
    | _ => simp [Startup.Ev] at hE
  refine ⟨hp91, x1, x2, V5.SiteMachine.bump cls n0 ⟨pc, .tc (.resource grp dst (.alloc n))⟩, ?_⟩
  rw [threadState_succ (P := P) (L := L) (show (X.tr g)[k]? = some _ from ha), hσ]
  change (thread P L g).next (.inl ⟨.alloc, x1, x2⟩, n0) _ = _
  rw [next_startup]
  have hs : Startup.succ L g ⟨.alloc, x1, x2⟩ ⟨pc, .tc (.resource grp dst (.alloc n))⟩ =
      some (some ⟨if PTX.laneOf L g = 0 then .allocSt else .ld, x1, x2⟩) := by
    simp only [Startup.succ]
    split_ifs <;> rfl
  rw [hs]
  simp only [Option.map_some]
  rw [enterTable_none (selectRole_none.mpr (by
    simp only [startupEnter, Startup.exitOf]; split_ifs <;> rfl))]


/-- **Lane 0's state after its last event, an allocation, is at the allocation's pc.** -/
theorem alloc_pc_at {k pc n : Nat} {grp : CtaGroup} {dst : Option Loc} {σ : (thread P L g).D}
    (ha : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) (hpc : StartupAt pc)
    (hl : PTX.laneOf L g = 0) (hk : (X.tr g).length = k + 1)
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ)) :
    (thread P L g).pc σ = 91 := by
  obtain ⟨-, x1, x2, n', hσ0⟩ := alloc_state hp hX hFw ha hpc
  simp only [hl, ↓reduceIte] at hσ0
  rw [hk, hσ0] at hσ
  cases hσ
  rfl

end
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The mask register of a state at an election

`elect_tmpl_at`: a thread state at one of the eight elections (pcs 16, 31, 1350, 1507, 1664, 1822,
1853, 2165) has a template whose static part is the full-mask election. By the one case split on
the thread's state (`state_role`) and the role's facts (`Common/CollMasks.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- The program counters of the eight elections. -/
@[expose]
def ElectPc (pc : Nat) : Prop :=
  pc = 16 ∨ pc = 31 ∨ pc = 1350 ∨ pc = 1507 ∨ pc = 1664 ∨ pc = 1822 ∨ pc = 1853 ∨ pc = 2165

/-- **A thread state at an election waits with the full mask.** -/
theorem elect_tmpl_at {σ : (thread P L g).D} (hJ : (table P L).J g σ) (hi : (thread P L g).inv σ)
    {t : TState} {ins : Instr} (hat : (thread P L g).AtD σ t)
    (hc : kernel.code[(thread P L g).pc σ]? = some ins) (he : ElectPc ((thread P L g).pc σ)) :
    V5.Progress.tmplShape (eventTmpl Assumptions.all L g t ins.op) = some (.elect 4294967295) := by
  have h := state_role hJ hi
  generalize (thread P L g).pc σ = q at h hc he
  cases h with
  | startup d n hR hW hx hpc hr =>
    have hcl : d.site.pc ∈ collPcs := by
      rw [← hpc]; unfold ElectPc at he; rcases he with h | h | h | h | h | h | h | h <;>
        simp [h, collPcs]
    rcases startup_coll_site hW hcl with ⟨j, hj⟩ | ⟨j, hj⟩
    · exfalso
      rw [hj] at hpc
      fin_cases j <;> simp [Startup.Site.pc] at hpc <;> unfold ElectPc at he <;> omega
    · obtain ⟨site, x1, x2⟩ := d
      simp only at hj
      subst hj
      have hs : (Startup.siteMachine L g).AtD ⟨.elect j, x1, x2⟩ t := hat
      exact Startup.startup_elect_tmpl j x1 x2 t ins (Startup.siteAt_iff_facts.mp hs) hi.1
        (by rw [hpc] at hc; exact hc)
  | head s n hs hpc hr hg hw => exfalso; unfold ElectPc at he; omega
  | idle s n hpc hw hr hret => exfalso; unfold ElectPc at he; omega
  | index d n hR hw hpc hr => exfalso; unfold ElectPc at he; omega
  | mma d n hR hok hl hw hpc hr =>
    have hs : d.site = .elect := by
      cases hs : d.site with
      | elect => rfl
      | leave i => exact absurd hs (hl i)
      | qLoad i => simp only [hs, Mma.Site.pc] at hpc; unfold ElectPc at he; omega
      | qCopy i | qk i | pv i =>
        simp only [hs, Mma.Site.pc] at hpc
        split_ifs at hpc <;> unfold ElectPc at he <;> omega
      | _ => simp only [hs, Mma.Site.pc] at hpc; unfold ElectPc at he; omega
    exact Mma.mma_elect_tmpl d hs t ins hat (by rw [hpc] at hc; exact hc)
  | tma d n hR hok hl hw hpc hr =>
    have hs : d.site = .elect := by
      cases hs : d.site with
      | elect => rfl
      | leave i => exact absurd hs (hl i)
      | coord0 i | coord1 i | coord2 i | coord3 i | gather i =>
        have := i.isLt
        simp only [hs, Tma.Site.pc, Tma.coordPc] at hpc
        split_ifs at hpc <;> unfold ElectPc at he <;> omega
      | _ => simp only [hs, Tma.Site.pc] at hpc; unfold ElectPc at he; omega
    exact Tma.tma_elect_tmpl d hs t ins hat (by rw [hpc] at hc; exact hc)
  | dequant d n hR hw hpc hr => exfalso; unfold ElectPc at he; omega
  | wg0 d n hR hw hpc hr =>
    have hcl : (d : Wg0.Control.D).site.pc ∈ collPcs := by
      rw [← hpc]; unfold ElectPc at he; rcases he with h | h | h | h | h | h | h | h <;>
        simp [h, collPcs]
    obtain ⟨c, hs⟩ : ∃ c, (d : Wg0.Control.D).site = .oel c := by
      rw [w0_pc_coll] at hcl
      generalize (d : Wg0.Control.D).site = s at hcl
      cases s <;> simp [Wg0.Site.isOel] at hcl ⊢
    exact Wg0.w0_elect_tmpl d ⟨c, hs⟩ t ins hat hi (by rw [hpc] at hc; exact hc)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The time table after the allocation

The time table's facts a lane blocked at a performed but unpublished allocation needs:

* `alloc_pc`: an allocation request is the startup's (warpgroup 0's resource operation is the
  deallocation, `wg0_deallocOps`);
* `alloc_next_wr`: lane 0's event after its allocation is the store of the word at pc 91;
* `alloc_earlier`: when two lanes' last events are their allocations, lane 0 (at the store,
  time 93) is earlier than any other lane (at the read-back, time 94). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **An allocation request is the startup's.** -/
theorem alloc_pc {k pc n : Nat} {grp : CtaGroup} {dst : Option Loc} (hg : g < L.threads)
    (ha : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) : StartupAt pc := by
  rcases (tmem_res (tmem_rows hp hX hFw) hg ha rfl).2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · obtain ⟨-, h2, -⟩ := wg0_deallocOps hp hX hFw ha h rfl
    cases h2

/-- **Lane 0's event after its allocation is the store of the word**, at the allocation's pc. -/
theorem alloc_next_wr (hnu : ¬ HasUb X) {k pc n : Nat} {grp : CtaGroup} {dst : Option Loc}
    {f : Event} (ha : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩)
    (hpc : StartupAt pc) (hl : PTX.laneOf L g = 0) (hf : X.get (g, k + 1) = some f) :
    pc = 91 ∧ ∃ bytes,
      f = ⟨91, .wr { loc := wsLoc L (g / L.block) Region.tmemWord.lo, size := 4 } bytes⟩ := by
  obtain ⟨h91, x1, x2, n', hσ⟩ := alloc_state hp hX hFw ha hpc
  simp only [hl, ↓reduceIte] at hσ
  obtain ⟨σ, hσ', hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw hf (noUb_kind hnu hf)
  rw [hσ] at hσ'
  cases hσ'
  have hf91 : f.pc = 91 := by rw [hpc']; rfl
  obtain ⟨d, n, hd, -, -, hE, -, -⟩ := startup_state hJ hi hev hpc' (by rw [hf91]; decide)
  simp only [Prod.mk.injEq, Sum.inl.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  obtain ⟨col, -, hk⟩ := hE
  obtain ⟨fpc, fk⟩ := f
  simp only at hf91 hk
  subst hf91 hk
  exact ⟨h91, _, rfl⟩

/-- **Lane 0 after its allocation is earlier than another lane after its own.** -/
theorem alloc_earlier {h kh kg pch pcg nh ng : Nat} {grp grp' : CtaGroup}
    {dst dst' : Option Loc}
    (hah : X.get (h, kh) = some ⟨pch, .tc (.resource grp dst (.alloc nh))⟩) (hph : StartupAt pch)
    (hlh : (X.tr h).length = kh + 1) (hl0 : PTX.laneOf L h = 0)
    (hag : X.get (g, kg) = some ⟨pcg, .tc (.resource grp' dst' (.alloc ng))⟩)
    (hpg : StartupAt pcg) (hlg : (X.tr g).length = kg + 1) (hl : PTX.laneOf L g ≠ 0) :
    V5.Progress.threadTime (timed P L) X h < V5.Progress.threadTime (timed P L) X g := by
  obtain ⟨-, x1, x2, n1, h1⟩ := alloc_state hp hX hFw hah hph
  obtain ⟨-, y1, y2, n2, h2⟩ := alloc_state hp hX hFw hag hpg
  rw [← hlh] at h1
  rw [← hlg] at h2
  rw [threadTime_of_state h1, threadTime_of_state h2]
  simp [hl0, hl, time, Startup.time, Startup.Site.pc]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The validity byte a lane of the index warp stores

At the validity byte's site of a lane `g` with `%tid.x % 4 = 0` in block `b`, the word the byte is
the low byte of (`ixByteW`) has bit `i < 8` the validity of lane `g + i / 2`'s position `i % 2`
in block `b` (`ix_byteBits`): its own bits, the receives from lanes `g + 1` and `g + 2` and
`g + 3` (`ix_recv1`, `ix_recv2`) and the quad bits (`byte_bits`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof Index
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The lanes of a quad: the butterflies of distance 1 and 2 from a lane `0 mod 4`. -/
theorem xor_quad {l : Nat} (hl : l < 32) (h4 : l % 4 = 0) :
    l ^^^ 1 = l + 1 ∧ l ^^^ 2 = l + 2 ∧ (l + 2) ^^^ 1 = l + 3 := by
  have : l = 0 ∨ l = 4 ∨ l = 8 ∨ l = 12 ∨ l = 16 ∨ l = 20 ∨ l = 24 ∨ l = 28 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The bits of the validity byte of block `b`.** -/
theorem ix_byteBits (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {d : Index.D} {n : Cls → Nat} (hub : NoUbBefore X g k)
    (hσ : threadStateAt P L X g k = some (some (idxState P L g d n)))
    (hx : g < L.threads) (hw : warpOf L g = 7) (hs : d.site = .bA ∨ d.site = .bB)
    (hm4 : tidOf L g % 4 = 0) :
    ∃ b, n (.index .st) = 3 * b + 2 ∧ (d.site = .bA → MainOk P L g d b) ∧
      (d.site = .bB → ExtraOk P L g d b) ∧
      ∀ i < 8, (truncBits 8 (ixByteW L g d)).toNat.testBit i = vbit P L (g + i / 2) b (i % 2) := by
  obtain ⟨b, hn, hst, hsk, hM, hE⟩ := ix_blk hp hX hFw hub hσ hx hw
  have hsoff : soff d.site = 2 := by rcases hs with h | h <;> simp [h]
  have hcn : n .shfl = ((X.tr g).take k).countP Execution.isShfl := state_count hσ .shfl
  have hskip : sgB L g = 1 := by
    have := hsk hs
    simp only [sgB, this]
    decide
  have hst' : n (.index .st) = 3 * b + 2 := by
    have h2 : stDone L g d.site d.el = 2 := by rcases hs with h | h <;> simp [h, stDone]
    rw [hst, h2, hskip]
  obtain ⟨hr1, hr2⟩ := ix_rv hp hX hFw hub hσ
  have r1 : RecvAt X g (3 + 2 * b) d.c.rv1 := by
    have := hr1 (by omega)
    rwa [show ((X.tr g).take k).countP Execution.isShfl - soff d.site = 3 + 2 * b by omega] at this
  have r2 : RecvAt X g (3 + 2 * b + 1) d.c.rv2 := by
    have := hr2 hsoff
    rwa [show ((X.tr g).take k).countP Execution.isShfl - 1 = 3 + 2 * b + 1 by omega] at this
  obtain ⟨y1, hy1, hy1t, hy1w, hv1⟩ := ix_recv1 hp hX hFw hx hw r1
  obtain ⟨y2, z, hy2, hz, hy2t, hzt, hy2w, hzw, hv2⟩ := ix_recv2 hp hX hFw hx hw r2
  refine ⟨b, hst', fun h => ?_, fun h => ?_, ?_⟩
  · exact hM (Or.inr (Or.inr (Or.inr h)))
  · exact hE (Or.inr (Or.inr (Or.inr h)))
  · intro i hi
    have ht : ∀ y, tidOf L y = y % 384 := fun y => tidOf_eq hp y
    have hlane : ∀ y, PTX.laneOf L y = y % 384 % 32 := fun y => by simp only [PTX.laneOf, hp.block]
    have hl4 : g % 384 % 32 % 4 = 0 := by have := ht g; omega
    have hq := xor_quad (Nat.mod_lt (g % 384) (by norm_num : 0 < 32)) hl4
    rw [hlane, hq.1] at hy1
    rw [hlane, hq.2.1] at hy2
    have e1 : y1 = g + 1 := by omega
    have e2 : y2 = g + 2 := by omega
    subst e1 e2
    have hl2 : (g + 2) % 384 % 32 = g % 384 % 32 + 2 := by omega
    rw [hlane, hl2, hq.2.2] at hz
    have e3 : z = g + 3 := by omega
    subst e3
    have hw' : ixByteW L g d = or32 (or32 (rvw d.c.rv1)
        (ixQuadW L g (vbit P L g b 0) (vbit P L g b 1))) (rvw d.c.rv2) := by
      rcases hs with h | h
      · obtain ⟨o0, o1⟩ := okMain_vbit (hM (Or.inr (Or.inr (Or.inr h))))
        simp only [ixByteW, h, o0, o1]
      · obtain ⟨o0, o1⟩ := okExtra_vbit (hE (Or.inr (Or.inr (Or.inr h))))
        simp only [ixByteW, h, o0, o1]
    have q0 := ixQuadW_lane L g (j := 0) (by norm_num) (by omega)
    have q1 := ixQuadW_lane L (g + 1) (j := 1) (by norm_num) (by have := ht (g + 1); omega)
    have q2 := ixQuadW_lane L (g + 2) (j := 2) (by norm_num) (by have := ht (g + 2); omega)
    have q3 := ixQuadW_lane L (g + 3) (j := 3) (by norm_num) (by have := ht (g + 3); omega)
    have hbb := byte_bits (vbit P L g b 0) (vbit P L g b 1) (vbit P L (g + 1) b 0)
      (vbit P L (g + 1) b 1) (vbit P L (g + 2) b 0) (vbit P L (g + 2) b 1)
      (vbit P L (g + 3) b 0) (vbit P L (g + 3) b 1) i hi
    rw [hw', hv1, hv2, q0, q1, q2, q3]
    refine hbb.trans ?_
    interval_cases i <;> rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Every thread makes one register request

For the safety classes (`ERR-SETMAXNREG`, the `setmaxnreg` class of `ERR-ALIGNED`): over a followed
consistent execution without undefined behaviour, a request is its thread's first
(`request_first`), at its warpgroup's pc (`request_pc`), and an `exit` follows a request
(`request_exit`); its direction and count are its warpgroup's (`request_value`, `regCount`).
The lemmas are `Common/RegReq.lean`'s (`req_first`, `req_state`, `req_exit`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **A request is at its warpgroup's pc.** -/
theorem request_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {k pc n inst : Nat} {inc : Bool}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    (pc = 103 ∧ warp L g < 4) ∨ (pc = 1842 ∧ 4 ≤ warp L g ∧ warp L g < 8) ∨
      (pc = 2606 ∧ 8 ≤ warp L g ∧ warp L g < 12) := by
  obtain ⟨-, -, -, h⟩ := req_state hp hX hFw hnu he
  exact h

/-- **A request is its thread's first.** -/
theorem request_first (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {k pc n inst : Nat} {inc : Bool}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    ((X.tr g).take k).countP SetMaxNReg.isRequest = 0 :=
  req_first hp hX hFw hnu he

/-- **A thread exits after its register request.** -/
theorem request_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {k pc : Nat}
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    1 ≤ ((X.tr g).take k).countP SetMaxNReg.isRequest :=
  req_exit hp hX hFw hnu he

/-- **The direction and count of a warp's request**: `inc 224` (warpgroup 0), `dec 72`
(warpgroup 1), `inc 208` (warpgroup 2). -/
@[expose]
def regCount (w : Nat) : Bool × Nat :=
  if w < 4 then (true, 224) else if w < 8 then (false, 72) else (true, 208)

/-- **A request has its warp's direction and count.** -/
theorem request_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {k pc n inst : Nat} {inc : Bool}
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    (inc, n) = regCount (warp L g) := by
  have hpc := request_pc hp hX hFw hnu he
  obtain ⟨ins, hc, hop⟩ := req_op hX he
  rcases hpc with ⟨rfl, hw⟩ | ⟨rfl, hw, hw'⟩ | ⟨rfl, hw, hw'⟩
  · rw [Wg0V5.acquireCode, Option.some.injEq] at hc
    subst hc
    simp only [Op.setMaxReg.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simp only [regCount, hw, ite_true]
  · have hcode : kernel.code[1842]? = some ⟨none, .setMaxReg false 72⟩ :=
      Shard3.code_setMaxReg_1
    rw [hcode, Option.some.injEq] at hc
    subst hc
    simp only [Op.setMaxReg.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simp only [regCount, show ¬ warp L g < 4 by omega, hw', ite_true, ite_false]
  · rw [DequantV5.acquireCode, Option.some.injEq] at hc
    subst hc
    simp only [Op.setMaxReg.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simp only [regCount, show ¬ warp L g < 4 by omega, show ¬ warp L g < 8 by omega, ite_false]

/-- The lanes of one warp have one warp index. -/
theorem warp_of_sameWarp (hp : Pre P L m) {g h : Nat} (hw : SameWarp L g h) :
    warp L g = warp L h := by
  simp only [warp, tidOf_x_eq hp, ← hp.block]
  exact hw.2

/-- The lanes of one warpgroup have one request. -/
theorem regCount_group (hp : Pre P L m) {g h : Nat} (hs : SetMaxNReg.SameGroup L g h) :
    regCount (warp L g) = regCount (warp L h) := by
  obtain ⟨-, hgrp⟩ := hs
  rw [hp.block] at hgrp
  simp only [warp, tidOf_x_eq hp, regCount]
  split_ifs <;> first | rfl | omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # An index lane's states

For the index warp's time exports (`Index/Export/Time.lean`, which imports this file privately):
under `Follow`, a state of a lane of warp 7 at any prefix of its trace is a startup state before
time `100` (`glue_gate`), a state of warpgroup 1's head (time at most `102`) or an index
state with the role's reference invariant at an element of its site (`ix_state`); the state
behind an `exit` of such a lane is the index warp's exit, with the reference invariant at the
prefix counts and the CTA's block count (`ix_exit_at`); the machine moves on at its arrivals
(`ix_arr_next`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **A state of a lane of warp 7**: before time `103`, or an index state with the role's
reference invariant at its counts. -/
theorem ix_state (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 7) (hg : g < L.threads)
    {i : Nat} {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ)) :
    time P L g σ ≤ 102 ∨ ∃ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n) ∧
      (n .ub = 0 → Index.Ref P L g d (fun c => n (.index c))) ∧ d.el < d.site.elems := by
  have hJ := (follow_iff.mp hFw g hg i).2 σ hσ
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨e | r, d⟩
  · left
    have hx : Startup.exitOf d = none := by simpa [startupEnter] using glue_gate hσ
    have := Startup.time_lt hx
    simp only [time]
    omega
  · cases e with
    | wg1 =>
      obtain ⟨-, hR, -, -⟩ := hJ
      rcases d with s | ⟨j | r, d⟩
      · left
        have := Wg1.time_le s
        simp only [time, fragTime, wg1Time, roleBase]
        omega
      · have hwo : warpOf L g = 7 := by simp only [warp] at hw; simp only [warpOf, tidOf]; omega
        cases j with
        | index =>
          obtain ⟨-, hel, -⟩ := ix_ok hp hX hσ d n rfl
          exact .inr ⟨d, n, rfl, hR.2.2, hel⟩
        | mma | tma => simp [wg1J, subOk, hwo] at hR
        | idle => simp [wg1J, subOk, hwo] at hR
      · exact hR.elim
    | wg0 | dequant =>
      obtain ⟨-, -, -, h⟩ := hJ
      simp only [Entry.wg, wgOf, tidOf] at h
      simp only [warp] at hw
      omega
  · exact hJ.elim

/-- **The state behind an `exit` of a lane of warp 7** is the index warp's exit, with the
reference invariant at the prefix counts and the CTA's block count. -/
theorem ix_exit_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g = 7) {k pc : Nat}
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ∃ d : Index.D, Index.Ref P L g d (fun c => ((X.tr g).take k).countP (Index.cls c)) ∧
      d.site = .exit ∧ roundsOf d.c.l0 d.c.l1 = blocksOf P L (g / L.block) := by
  have h103 := startup_exit hp hX hFw he
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he (fun _ h => by cases h)
  have h := state_role hJ hi
  rw [← hpc] at h
  simp only at h
  cases h with
  | index d n hR _ hpc' hr =>
    have hE : Index.Ev P L g d ⟨pc, .exit⟩ := hev
    have hs : d.site = .exit := by
      obtain ⟨-, hk⟩ := hE
      obtain ⟨site, el, ac, c⟩ := d
      cases site <;> simp [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv,
          Index.StoreEv] at hk ⊢
    refine ⟨d, ?_, hs, ix_rounds hp hX hσ (by rw [hs]; simp) (by rw [hs]; simp)⟩
    have hc : (fun c => n (.index c)) = fun c => ((X.tr g).take k).countP (Index.cls c) :=
      funext fun c => state_count hσ (.index c)
    rw [← hc]
    exact hR (state_ub hX hσ he)
  | startup _ _ _ _ _ _ hr => omega
  | head s _ hs =>
    have hE : Wg1.Ev L g s ⟨pc, .exit⟩ := hev
    rcases hs with rfl | rfl <;> simp [Wg1.Ev] at hE
  | idle _ _ _ hw' => simp only [warp] at hw; simp only [warpOf, tidOf] at hw'; omega
  | dequant _ _ _ hw' => omega
  | mma _ _ _ _ _ hw' => omega
  | tma _ _ _ _ _ hw' => omega
  | wg0 _ _ _ hw' => omega

/-- **The index warp's machine moves on at its arrivals.** -/
theorem ix_arr_next {d : Index.D} {n : Cls → Nat} {f : Event}
    (hs : d.site = .arrA ∨ d.site = .arrB) :
    (thread P L g).toMachine.next (some (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n)) f ≠
      none := by
  rcases hs with hs | hs <;>
    simp [V5.SiteMachine.toMachine, wg1Parts, subSites, Index.succ, hs]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Barrier 0 on the time table

The startup's `bar.sync 0` (pc 97) is at time `99` (`Startup.time`: two above the pc) and is its
thread's first barrier-0 event (`bar0_at`). A lane without a barrier-0 event has not exited
(`bar0_exit`) and its time is at most `99` (`bar0_lag`): its states are the startup's (a role's
state has passed the barrier), each at or before pc 97, and a lane stopped after its last event
is before the barrier, whose event is barrier 0. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The barrier-0 indicator is `isBarId 0`. -/
theorem isBar0_barId : isBar0 = Execution.isBarId 0 := by
  funext e
  obtain ⟨pc, k⟩ := e
  cases k <;> try rfl
  rename_i id _ _
  cases id <;> rfl

/-- **The startup's barrier event** is at time `99` and has no barrier-0 event before it. -/
theorem bar0_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) {j pc : Nat} {cnt : Option Nat} {md : BarMode}
    {σ : (thread P L g).D} (he : X.get (g, j) = some ⟨pc, .bar 0 cnt md⟩)
    (hσ : threadStateAt P L X g j = some (some σ)) :
    time P L g σ = 99 ∧ ((X.tr g).take j).countP (Execution.isBarId 0) = 0 := by
  have hg := V5.Frame.lt_of_get hX he
  have hpc : pc = 97 := by
    rcases bar_use hR hg he rfl with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact h
    · simp only [BarRow.Wg0Use, BarRow.Sync, BarRow.Everyone, Kind.bar.injEq] at h
      omega
    all_goals simp only [Kind.bar.injEq] at h; omega
  subst hpc
  have hub : ∀ f, Kind.bar 0 cnt md ≠ .ub f := fun _ h => by cases h
  obtain ⟨σ', hσ', hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  rw [hσ] at hσ'
  cases hσ'
  obtain ⟨d, n, rfl, -, -, -, -, hd⟩ := startup_state hJ hi hev hpc' (by simp)
  obtain ⟨-, -, -, -, -, h0, -⟩ := startup_at hp hX hFw he hub (by simp)
  refine ⟨?_, by rw [← isBar0_barId]; exact h0⟩
  simp only at hd
  simp only [time]
  rw [Startup.time_of_ne fun h => by rw [h] at hd; simp [Startup.Site.pc] at hd]
  omega

/-- **A lane without a barrier-0 event** has not exited and is at time at most `99`. -/
theorem bar0_lag (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {y : Nat} (hy : y < L.threads)
    (h0 : (X.tr y).countP (Execution.isBarId 0) = 0) :
    (∀ k pc, X.get (y, k) ≠ some ⟨pc, .exit⟩) ∧ V5.Progress.threadTime (timed P L) X y ≤ 99 := by
  have hle : ∀ k, ((X.tr y).take k).countP isBar0 = 0 := fun k => by
    have := (List.take_sublist k (X.tr y)).countP_le (p := isBar0)
    rw [isBar0_barId] at this ⊢
    omega
  refine ⟨fun k pc hx => ?_, ?_⟩
  · have := bar0_exit hp hX hFw hx
    rw [hle k] at this
    omega
  refine time_last (Q := fun t => t ≤ 99) (by omega) (fun σ hs => ?_) (fun σ f hs hf _ => ?_)
  · obtain ⟨s, n⟩ := σ
    have hJ := (follow_iff.mp hFw y hy _).2 _ hs
    have hn : n .bar0 = 0 := (state_count hs .bar0).trans (hle _)
    rcases s with d | ⟨i | r, d⟩
    · have hx : Startup.exitOf d = none := by simpa [startupEnter] using glue_gate hs
      have := Startup.time_lt hx
      simp only [time] at this ⊢
      omega
    · have : 1 ≤ n .bar0 := by cases i <;> exact hJ.1
      omega
    · exact hJ.elim
  · have hget : X.get (y, (X.tr y).length - 1) = some f := hf
    have hub : ∀ u, f.kind ≠ .ub u := noUb_kind hnu hget
    obtain ⟨σ', hσ', hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw hget hub
    rw [hs] at hσ'
    cases hσ'
    by_cases hlo : f.pc ≤ 97
    · obtain ⟨d, n, rfl, -, -, hE, hx, hd⟩ := startup_state hJ hi hev hpc' (by omega)
      have hne : d.site.pc ≠ 97 := by
        intro h97
        have hb := Startup.Site.eq_bar (fun r hr => by simp [Startup.exitOf, hr] at hx) h97
        have hk : f.kind = .bar 0 none .sync := by
          obtain ⟨site, x1, x2⟩ := d
          simp only at hb
          subst hb
          exact hE
        have hpos : 0 < (X.tr y).countP (Execution.isBarId 0) :=
          List.countP_pos_iff.mpr ⟨f, List.mem_of_getElem? hf, by
            obtain ⟨pc, kd⟩ := f
            simp only at hk
            subst hk
            rfl⟩
        omega
      have := Startup.Site.pc_le d.site fun r hr => by simp [Startup.exitOf, hr] at hx
      have := Startup.time_le d
      simp only [time]
      omega
    · have := bar0_before hp hX hFw hget hub (by omega)
      rw [hle] at this
      omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The region of a thread's shared access, by role

`access_region`: a shared byte a thread's memory access covers is a byte of the thread's CTA in
one of its role's regions (the rows of `Iface/MemRows.lean`): the startup's in the allocation word,
warpgroup 0's in the token-validity bytes, the P exchange, the row maxima or the output staging
(dequantized tile 1), the TMA warp's in the coordinates, the index warp's in the coordinates or
the token-validity bytes, and warpgroup 2's in a raw or a dequantized tile. The asynchronous
half is `Common/Export/Async.lean`'s `async_region`. `locIn_eq`: a byte is in one region. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A byte is in one region** of one CTA. -/
theorem locIn_eq {c c' : Nat} {r r' : Region} {l : Loc} (h : MemRow.LocIn L c r l)
    (h' : MemRow.LocIn L c' r' l) : c = c' ∧ r = r' := by
  obtain ⟨-, hc, h1, h2⟩ := h
  obtain ⟨-, hc', h1', h2'⟩ := h'
  refine ⟨hc.symm.trans hc', Region.disjoint (off := l.addr - L.sharedBase) ⟨?_, ?_⟩ ⟨?_, ?_⟩⟩ <;>
    omega

/-- A byte an access in a region covers is in the region. -/
theorem MemRow.SharedIn.locIn {c : Nat} {r : Region} {a : Acc} {b : Loc}
    (h : MemRow.SharedIn L c r a) (hc : a.Covers b) : MemRow.LocIn L c r b := by
  obtain ⟨hs, hcta, hlo, hhi⟩ := h
  obtain ⟨hbs, hbc, hblo, hbhi⟩ := hc
  have hbs' : b.space = a.loc.space := hbs
  have hbc' : b.cta = a.loc.cta := hbc
  have hblo' : a.loc.addr ≤ b.addr := hblo
  have hbhi' : b.addr < a.loc.addr + a.size := hbhi
  exact ⟨hbs'.trans hs, hbc'.trans hcta, by omega, by omega⟩

/-- **The region of a thread's shared access**, by the role of its event. -/
theorem access_region (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {a : Acc} {w : Bool} (hI : X.Access (g, k) a w) {b : Loc}
    (hc : a.Covers b) (hs : b.space = .shared) :
    ∃ e, X.get (g, k) = some e ∧
      ((StartupAt e.pc ∧ MemRow.LocIn L (g / L.block) .tmemWord b) ∨
      (Wg0At L g e.pc ∧ ((MemRow.LocIn L (g / L.block) .tokenValid b ∨
        MemRow.LocIn L (g / L.block) .pExchange b ∨ MemRow.LocIn L (g / L.block) .rowMax b) ∨
        MemRow.LocIn L (g / L.block) (.dequant 1) b)) ∨
      (TmaAt L g e.pc ∧ MemRow.LocIn L (g / L.block) .tmaCoord b) ∨
      (IndexAt L g e.pc ∧ (MemRow.LocIn L (g / L.block) .tmaCoord b ∨
        MemRow.LocIn L (g / L.block) .tokenValid b)) ∨
      (DequantAt L g e.pc ∧ ∃ r, MemRow.LocIn L (g / L.block) (.raw r) b ∨
        MemRow.LocIn L (g / L.block) (.dequant r) b)) := by
  obtain ⟨ev, hget, hk, hm⟩ := access_event hI
  have hrd : ∀ {a' : Acc} {bs}, ev.kind = .rd a' bs → a' = a := by
    intro a' bs h
    rcases hk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
    rfl
  have hwr : ∀ {a' : Acc} {bs}, ev.kind = .wr a' bs → a' = a := by
    intro a' bs h
    rcases hk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
    rfl
  have hnc : ∀ {a' : Acc} {bs}, ev.kind ≠ .nc a' bs := by
    intro a' bs h
    rcases hk with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h
  have hg := V5.Frame.lt_of_get hX hget
  have hR := mem_rows hp hX hFw
  refine ⟨ev, hget, ?_⟩
  rcases hR.place hg hget hm with h | h | h | h | h | h | h
  · refine .inl ⟨h, ?_⟩
    have hin : ∀ {a' : Acc}, MemRow.WsAcc L (g / L.block) Region.tmemWord.lo 4 a' →
        MemRow.SharedIn L (g / L.block) .tmemWord a' := fun h' =>
      MemRow.wsAcc_in h' (Nat.le_refl _) (by simp only [Region.lo, Region.size]; omega)
    obtain ⟨-, ⟨a', bs, hk', hws⟩ | ⟨-, a', bs, hk', hws⟩⟩ := hR.startup hg hget h hm
    · rw [hwr hk'] at hws
      exact (hin hws).locIn hc
    · rw [hrd hk'] at hws
      exact (hin hws).locIn hc
  · refine .inr (.inl ⟨h, ?_⟩)
    rcases wg0_mem_region hp hX hFw hg hget h hm with ⟨_, _, h1⟩ | ⟨a', bs, hk', -, hl, -⟩ |
      ⟨a', r, hk', hr, hS⟩
    · exact (hnc h1).elim
    · rw [hwr hk'] at hl
      have : b.space = a.loc.space := hc.1
      rw [hl] at this
      rw [hs] at this
      cases this
    · have ha : a' = a := by
        rcases hk' with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact hrd h1
        · exact hwr h1
      subst ha
      rcases hr with (rfl | rfl | rfl) | rfl
      · exact .inl (.inl (hS.locIn hc))
      · exact .inl (.inr (.inl (hS.locIn hc)))
      · exact .inl (.inr (.inr (hS.locIn hc)))
      · exact .inr (hS.locIn hc)
  · obtain ⟨_, _, h1⟩ := hR.wg1 hg hget h hm
    exact (hnc h1).elim
  · obtain ⟨_, _, h1⟩ := hR.mma hg hget h hm
    exact (hnc h1).elim
  · rcases hR.tma hg hget h hm with ⟨_, _, h1⟩ | ⟨a', bs, hk', hT⟩
    · exact (hnc h1).elim
    · rw [hrd hk'] at hT
      exact .inr (.inr (.inl ⟨h, (MemRow.tmaRd_in hT).locIn hc⟩))
  · rcases hR.index hg hget h hm with ⟨_, _, h1⟩ | ⟨a', bs, hk', hT⟩
    · exact (hnc h1).elim
    · rw [hwr hk'] at hT
      refine .inr (.inr (.inr (.inl ⟨h, ?_⟩)))
      rcases MemRow.ixWr_in hT with h1 | h1
      · exact .inl (h1.locIn hc)
      · exact .inr (h1.locIn hc)
  · refine .inr (.inr (.inr (.inr ⟨h, ?_⟩)))
    rcases hR.dequant hg hget h hm with ⟨_, _, h1⟩ | ⟨a', bs, r, hk', hS⟩ |
      ⟨a', bs, r, q, s, hk', hws⟩
    · exact (hnc h1).elim
    · rw [hrd hk'] at hS
      exact ⟨r, .inl (hS.locIn hc)⟩
    · rw [hwr hk'] at hws
      have hlt := MemRow.dqChunk_lt (i := g % 128) (Nat.mod_lt _ (by decide)) q.isLt s.isLt
      refine ⟨r, .inr (MemRow.SharedIn.locIn (MemRow.wsAcc_in hws (Nat.le_add_right _ _) ?_) hc)⟩
      simp only [Region.size]
      omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The votes of the lanes of warps 0 to 3

`VoteAt`: a thread state at the vote of warpgroup 0. The votes a lane has made are counted by
its state (`w0_tc`, `Wg0.vOrd`). A state at the vote has made fewer votes than the CTA has blocks
(`vote_cnt_lt`), a lane at its exit exactly as many (`vote_cnt_exit`), and a lane of the warp that
has made at most as many and is not at the vote with as many is at an earlier place
(`vote_lag`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g h y : Nat}

/-- **A thread state at the vote of warpgroup 0.** -/
@[expose]
def VoteAt (P : Params) (L : Launch) (g : Nat) (σ : (thread P L g).D) : Prop :=
  warpOf L g < 4 ∧ ∃ d n, σ = w0S P L g d n ∧ d.site = .vote

/-- The votes a lane has made, as the library counts them. -/
theorem vote_maskCount (X : Execution) (y : Nat) :
    Step.maskCount voteClass X y (2 ^ 32 - 1) = vCnt X y (X.tr y).length := by
  simp only [Step.maskCount, vCnt, List.take_length]
  rfl

/-- The reference facts of a state of warpgroup 0. -/
theorem w0_ref (hFw : Follow P L X) (hnu : ¬ HasUb X) (hw : warp L y < 4) (hy : y < L.threads)
    {i : Nat} {d : Wg0.Control.D} {n : Cls → Nat}
    (hs : threadStateAt P L X y i = some (some (w0S P L y d n))) :
    (∃ c, Wg0.RefCore L y d c) ∧ Wg0.LaunchOk P L y d := by
  rcases w0_bst hFw hnu hw hy hs with ⟨_, _, hx, -⟩ | ⟨d', n', hx, hC, hL, -⟩
  · cases hx
  · simp only [w0S, Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hx
    obtain ⟨rfl, -⟩ := hx
    exact ⟨⟨_, hC⟩, hL⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X)
include hp hX hFw hnu

/-- **A state at the vote has made fewer votes than the CTA has blocks.** -/
theorem vote_cnt_lt (hw : warp L y < 4) (hy : y < L.threads) {d : Wg0.Control.D}
    {n : Cls → Nat}
    (hσ : threadStateAt P L X y (X.tr y).length = some (some (w0S P L y d n)))
    (hs : d.site = .vote) :
    Step.maskCount voteClass X y (2 ^ 32 - 1) < blocksOf P L (y / L.block) := by
  obtain ⟨-, hv, -, -⟩ := w0_tc hp hX hFw hw hy _ (noUbBefore_of_noUb hnu) _ hσ
  obtain ⟨⟨_, hC⟩, hL⟩ := w0_ref hFw hnu hw hy hσ
  have h1 := Wg0.vote_lt_rounds hC hs
  rw [Wg0.rounds_blocks hL (Wg0.lens_two (by rw [hs]; decide))] at h1
  rw [vote_maskCount, hv]
  exact h1

/-- **A lane at its exit has made one vote per block.** -/
theorem vote_cnt_exit (hw : warp L y < 4) (hy : y < L.threads) {k pc : Nat}
    {σ : (thread P L y).D} (hσ : threadStateAt P L X y k = some (some σ))
    (hex : X.get (y, k) = some ⟨pc, .exit⟩) :
    blocksOf P L (y / L.block) ≤ vCnt X y k := by
  obtain ⟨σ0, hσ0, -, -, hev, -⟩ := ev_at hp hX hFw hex (fun _ h => by cases h)
  rw [hσ] at hσ0
  cases hσ0
  rcases w0_bst hFw hnu hw hy hσ with ⟨d, n, rfl, hxd⟩ | ⟨d, n, rfl, hC, hL, -⟩
  · exact (start_noExit hxd hev rfl).elim
  · obtain ⟨-, hv, -⟩ := w0_tc hp hX hFw hw hy k (noUbBefore_of_noUb hnu) _ hσ
    obtain ⟨-, hK⟩ : Wg0.Ev P L y (warpW L y) d ⟨pc, .exit⟩ := hev
    have hs := Wg0.evK_exit hK rfl
    have hR := Wg0.rounds_blocks hL (by rw [hs]; decide)
    rw [hv, Wg0.vOrd_exit hs, hR]

/-- **The lag at the vote**: a lane of the warp that has made at most the lane's votes and is not
at a vote with as many has a state at an earlier place. -/
theorem vote_lag (hw : warp L g < 4) (hsw : SameWarp L g h) {d : Wg0.Control.D}
    {n : Cls → Nat}
    (hσ : threadStateAt P L X g (X.tr g).length = some (some (w0S P L g d n)))
    (hs : d.site = .vote)
    (hle : Step.maskCount voteClass X h (2 ^ 32 - 1) ≤ Step.maskCount voteClass X g (2 ^ 32 - 1))
    (hnot : ¬ (Step.maskCount voteClass X h (2 ^ 32 - 1) =
      Step.maskCount voteClass X g (2 ^ 32 - 1) ∧ ∃ d', threadStateAt P L X h
        (X.tr h).length = some (some d') ∧ VoteAt P L h d'))
    (hne : threadStateAt P L X h (X.tr h).length ≠ none) :
    V5.Progress.threadTime (timed P L) X h < time P L g (w0S P L g d n) := by
  have hg : g < L.threads := hsw.1.1
  have hh : h < L.threads := hsw.1.2.1
  obtain ⟨hwe, hWe⟩ := warpW_same hp hsw
  have hwh : warp L h < 4 := hwe ▸ hw
  obtain ⟨-, gv, -, -⟩ := w0_tc hp hX hFw hw hg _ (noUbBefore_of_noUb hnu) _ hσ
  obtain ⟨⟨_, hC⟩, hL⟩ := w0_ref hFw hnu hw hg hσ
  have hRd := Wg0.rounds_blocks hL (Wg0.lens_two (by rw [hs]; decide))
  rw [threadTime_eq_stateAt]
  cases hst : threadStateAt P L X h (X.tr h).length with
  | none => exact absurd hst hne
  | some o =>
    cases o with
    | none =>
      rw [w0_time]
      simp only [wg0Org]
      omega
    | some σh =>
      show time P L h σh < time P L g (w0S P L g d n)
      rw [w0_time]
      rcases w0_bst hFw hnu hwh hh hst with ⟨s, n', rfl, hxs⟩ | ⟨s, n', rfl, hC', hL', -⟩
      · have := Startup.time_lt hxs
        simp only [time] at this ⊢
        simp only [wg0Org]
        omega
      · obtain ⟨-, hv, -, -⟩ := w0_tc hp hX hFw hwh hh _ (noUbBefore_of_noUb hnu) _ hst
        rw [w0_time]
        have hR' : s.site.reg ≠ .setup → Wg0.rounds s.l0 s.l1 = Wg0.rounds d.l0 d.l1 :=
          fun hr => by
            rw [Wg0.rounds_blocks hL' (Wg0.lens_two hr), hRd, hsw.1.2.2]
        rw [vote_maskCount, vote_maskCount, hv, gv] at hle
        have hlt := Wg0.vote_place_lt hC hC' hs hR' hle (fun ⟨h1, h2⟩ =>
          hnot ⟨by rw [vote_maskCount, vote_maskCount, hv, gv]; exact h1,
            _, hst, hwh, s, n', rfl, h2⟩)
        omega

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The object a lane's wait polls, from the lane's state

At a state of a role at one of the sixteen waits, an acquiring poll event fired from it polls an
object of the lane's CTA (`MbarRow.loc L g f` for a family `f`): the roles' event classes
(`<role>.ev_class`, as the next-event rows of `Common/Export.lean`), with no undefined behaviour
in the lane's trace taken from the execution (`¬ HasUb X`) and no next event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {e : Event}

/-- **A class of undefined behaviour counts none along a trace without it.** -/
theorem take_noUb_of_noUb {c : Event → Bool} (hc : ∀ f, c f = true → ∃ fl, f.kind = .ub fl)
    (hnu : ¬ HasUb X) (k : Nat) : ((X.tr g).take k).countP c = 0 := by
  refine List.countP_eq_zero.mpr fun f hf hcl => ?_
  obtain ⟨j, hget⟩ : ∃ j, X.get (g, j) = some f :=
    List.mem_iff_getElem?.mp (List.mem_of_mem_take hf)
  obtain ⟨fl, hfl⟩ := hc f hcl
  obtain ⟨pc, kd⟩ := f
  simp only at hfl
  subst hfl
  exact hnu ⟨_, _, _, hget⟩

/-- **A state of an execution without undefined behaviour has counted none.** -/
theorem state_ub0 (hnu : ¬ HasUb X) {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ)) : σ.2 .ub = 0 := by
  rw [state_count hσ .ub]
  exact take_noUb_of_noUb (fun f h => by
    obtain ⟨pc, kd⟩ := f
    cases kd with
    | ub fl => exact ⟨fl, rfl⟩
    | _ => simp [cls] at h) hnu _

variable {σ : (thread P L g).D} {l : Loc} {q : Nat} {ok : Bool} {sc : MbarScope}

/-- **The TMA warp's poll** at pc 2205, 2209, 2234 or 2245 is of an object of the lane's CTA. -/
theorem tma_loc (hp : Pre P L m) (hnu : ¬ HasUb X)
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ))
    (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hpc0 : 2162 ≤ e.pc ∧ e.pc < 2332) (hk : e.kind = .wait l q ok true sc) :
    ∃ f, l = MbarRow.loc L g f := by
  obtain ⟨d, n, rfl, hR, -, hE, hl, -⟩ := tma_state hJ hi hev hpc hpc0
  have hu : n (.tma .ub) = 0 := (state_count hσ (.tma .ub)).trans (take_noUb_of_noUb
    (X := X) (g := g) (c := Tma.cls .ub) (fun f h => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | ub fl => exact ⟨fl, rfl⟩
      | wait l q ok a sc => cases ok <;> simp [Tma.cls, Tma.kindOf] at h
      | _ => simp [Tma.cls, Tma.kindOf] at h) hnu _)
  rcases Tma.ev_class hp (hR (state_ub0 hnu hσ)) hu hl hE (fun f h => by rw [hk] at h; cases h)
    hpc0.2 with ⟨-, _, hk'⟩ | ⟨-, _, hk'⟩ | ⟨-, _, _, _, hk'⟩ | ⟨-, _, _, _, hk'⟩ | ⟨hnw, -⟩
  all_goals first
    | exact (hnw _ _ _ _ _ hk).elim
    | (rw [hk] at hk'; simp only [Kind.wait.injEq] at hk'; obtain ⟨rfl, -⟩ := hk'; exact ⟨_, rfl⟩)

/-- **The index warp's poll** at pc 2446 or 2534 is of an object of the lane's CTA. -/
theorem index_loc (hp : Pre P L m) (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hpc0 : 2332 ≤ e.pc ∧ e.pc < 2587) (hk : e.kind = .wait l q ok true sc) :
    ∃ f, l = MbarRow.loc L g f := by
  obtain ⟨d, n, rfl, -, hE, -⟩ := index_state hJ hi hev hpc hpc0
  rcases Index.ev_class hp hE (fun f h => by rw [hk] at h; cases h) hpc0.2 with
    ⟨-, _, _, _, hk'⟩ | ⟨-, _, _, _, hk'⟩ | ⟨-, hk'⟩ | ⟨hnw, -⟩
  all_goals first
    | exact (hnw _ _ _ _ _ hk).elim
    | (rw [hk] at hk'; simp only [Kind.wait.injEq] at hk'; obtain ⟨rfl, -⟩ := hk'; exact ⟨_, rfl⟩)
    | (rw [hk] at hk'; cases hk')

/-- **Warpgroup 2's poll** at pc 2644, 2677 or 2684 is of an object of the lane's CTA. -/
theorem dequant_loc (hp : Pre P L m) (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hpc0 : 2606 ≤ e.pc ∧ e.pc ≤ 3610) (hk : e.kind = .wait l q ok true sc) :
    ∃ f, l = MbarRow.loc L g f := by
  obtain ⟨d, n, rfl, -, hE, -⟩ := dequant_state hp hJ hi hev hpc ⟨hpc0.1, by omega⟩
  rcases Dequant.ev_class hp hE (fun f h => by rw [hk] at h; cases h) hpc0.2 with
    ⟨-, _, hk'⟩ | ⟨-, _, _, _, hk'⟩ | ⟨-, _, _, _, hk'⟩ | ⟨-, hk'⟩ | ⟨hnw, -⟩
  all_goals first
    | exact (hnw _ _ _ _ _ hk).elim
    | (rw [hk] at hk'; simp only [Kind.wait.injEq] at hk'; obtain ⟨rfl, -⟩ := hk'; exact ⟨_, rfl⟩)
    | (rw [hk] at hk'; cases hk')

/-- **The MMA warp's poll** at pc 1931, 1983, 2012 or 2107 is of an object of the lane's CTA. -/
theorem mma_loc (hp : Pre P L m) (hnu : ¬ HasUb X)
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ))
    (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hpc0 : 1853 ≤ e.pc ∧ e.pc ≤ 2160) (hk : e.kind = .wait l q ok true sc) :
    ∃ f, l = MbarRow.loc L g f := by
  obtain ⟨d, n, rfl, hR, hE, hl, -⟩ := mma_state hJ hi hev hpc ⟨by omega, by omega⟩
  have hR := hR (state_ub0 hnu hσ)
  have hc : (fun c => n (.mma c)) = fun c => (X.tr g).countP (Mma.cls c) :=
    funext fun c => (state_count hσ (.mma c)).trans (by rw [List.take_length]; rfl)
  rw [hc] at hR
  have hu : (X.tr g).countP (Mma.cls .ub) = 0 := by
    have := take_noUb_of_noUb (X := X) (g := g) (c := Mma.cls .ub) (fun f h => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | ub fl => exact ⟨fl, rfl⟩
      | wait l q ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf] at h
      | tc t => cases t <;> simp [Mma.cls, Mma.kindOf] at h
      | _ => simp [Mma.cls, Mma.kindOf] at h) hnu (X.tr g).length
    rwa [List.take_length] at this
  rcases Mma.ev_class hp hR hu hl hE (fun f h => by rw [hk] at h; cases h) hpc0.2 with
    ⟨-, _, hk'⟩ | ⟨-, _, hk'⟩ | ⟨-, _, _, _, hk'⟩ | ⟨-, _, _, _, hk'⟩ | ⟨hnw, -⟩
  all_goals first
    | exact (hnw _ _ _ _ _ hk).elim
    | (rw [hk] at hk'; simp only [Kind.wait.injEq] at hk'; obtain ⟨rfl, -⟩ := hk'; exact ⟨_, rfl⟩)

/-- **Warpgroup 0's poll** at pc 264, 272 or 1184 is of an object of the lane's CTA. -/
theorem wg0_loc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X)
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ))
    (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) (hev : (table P L).Ev g σ e) (hpc : e.pc = (thread P L g).pc σ)
    (hpc0 : 103 ≤ e.pc ∧ e.pc < 1842) (hk : e.kind = .wait l q ok true sc) :
    ∃ f, l = MbarRow.loc L g f := by
  obtain ⟨d, n, rfl, hR, hE, hw⟩ := wg0_state hJ hi hev hpc hpc0
  have hc : ∀ c, n (.wg0 c) = (X.tr g).countP (Wg0.cls c) := fun c =>
    (state_count hσ (.wg0 c)).trans (by rw [List.take_length]; rfl)
  have hu : n (.wg0 .ub) = 0 := by
    rw [hc]
    have := take_noUb_of_noUb (X := X) (g := g) (c := Wg0.cls .ub) (fun f h => by
      obtain ⟨pc, kd⟩ := f
      cases kd with
      | ub fl => exact ⟨fl, rfl⟩
      | wait l q ok a sc => cases ok <;> simp [Wg0.cls, Wg0.kindOf] at h
      | tc t => cases t <;> simp [Wg0.cls, Wg0.kindOf] at h
      | _ => simp [Wg0.cls, Wg0.kindOf] at h) hnu (X.tr g).length
    rwa [List.take_length] at this
  have hP : ∀ l, okPolls l (X.tr g) = n (.wg0 (.acq l)) := fun l => by
    have h := wg0_okPolls hp hX hFw hw (X.tr g).length l
    rw [List.take_length] at h
    rw [h, hc]
  rcases Wg0.ev_class hp (hR (state_ub0 hnu hσ)) hu hP hE
      (fun f h => by rw [hk] at h; cases h) hpc0.2 with
    ⟨-, hk'⟩ | ⟨-, hk'⟩ | ⟨-, hk'⟩ | ⟨hnw, -⟩
  all_goals first
    | exact (hnw _ _ _ _ _ hk).elim
    | (obtain ⟨ok', hk'⟩ := hk'; rw [hk] at hk'; simp only [Kind.wait.injEq] at hk';
       obtain ⟨rfl, -⟩ := hk'; exact ⟨_, rfl⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A released lane at an ordinary instruction steps, from its state

`VProgress.released_stepsUQ` and the library's steps of the other single-lane kinds
(`VProgress.other_next_stepsUQ`, `VProgress.tcStore_next_stepsUQ`, `VProgress.reg_next_stepsUQ`,
`VProgress.alloc_next_stepsUQ`) for the kernel's thread machines, at the state of a pending released
lane (`ordinary_at`, `other_at`, `reg_at`, `alloc_at`). A lane without events is at the startup's
first instruction, a warp collective, so it is never at these kinds; after lane 0's allocation
request the lane is at the allocation (`alloc_pc_at`), not at a store. The next-event forms of
`Common/Export/Quiet.lean` take the state from `next_state`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

theorem init_pc : (thread P L g).pc (thread P L g).init = 6 := rfl

theorem code6_rest :
    ∀ ins, kernel.code[6]? = some ins → (VProgress.opKind ins.op).Rest = true := by
  intro ins h
  have : kernel.code[6]?.map (fun i => (VProgress.opKind i.op).Rest) = some true := by
    decide +kernel
  rw [h] at this
  simpa using this

theorem code91_alloc :
    ∀ ins, kernel.code[91]? = some ins → VProgress.opKind ins.op = .alloc := by
  intro ins h
  have : kernel.code[91]?.map (fun i => VProgress.opKind i.op) = some .alloc := by
    decide +kernel
  rw [h] at this
  simpa using this

theorem code6_other : ∀ ins, kernel.code[6]? = some ins →
    (VProgress.otherOp ins.op || VProgress.tcStoreOp ins.op) = false := by
  intro ins h
  have : kernel.code[6]?.map (fun i => VProgress.otherOp i.op || VProgress.tcStoreOp i.op) =
      some false := by
    decide +kernel
  rw [h] at this
  simpa using this

/-- A lane at the state of an instruction that the startup's first instruction is not has
events. -/
theorem ne_nil {Q : Instr → Prop} {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g (X.tr g).length = some (some σ))
    (h6 : ∀ ins, kernel.code[6]? = some ins → ¬ Q ins)
    (hk : ∀ ins, kernel.code[(thread P L g).pc σ]? = some ins → Q ins) : X.tr g ≠ [] := by
  intro h0
  have h0' : threadStateAt P L X g (X.tr g).length =
      some (some (thread P L g).init) := by
    rw [h0]; exact threadState_zero
  rw [h0'] at hσ
  obtain rfl := Option.some.inj (Option.some.inj hσ)
  rw [init_pc] at hk
  obtain ⟨ins, hins⟩ : ∃ ins, kernel.code[6]? = some ins :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  exact h6 ins hins (hk ins hins)

variable (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
  (hFw : Follow P L X) (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
  {σ : (thread P L g).D}
  (hσ : threadStateAt P L X g (X.tr g).length = some (some σ))
include hp hc hFw hpd hrel hσ

/-- **A released pending lane at an instruction outside `Rest` steps**, when an exit's selected
stores have finished reading. -/
theorem ordinary_at
    (hk : ∀ ins, kernel.code[(thread P L g).pc σ]? = some ins →
      (VProgress.opKind ins.op).Rest = false)
    (hexit : ∀ ins, kernel.code[(thread P L g).pc σ]? = some ins →
      VProgress.opKind ins.op = .exit → TensorStore.Drained drainSel X g) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hlast : ∀ ins, kernel.code[(thread P L g).pc σ]? = some ins →
      VProgress.opKind ins.op = .store → ∀ pc grp dst n, X.get (g, (X.tr g).length - 1) =
        some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ → PTX.laneOf L g ≠ 0 := by
    intro ins hins hst pc grp dst n ha hl
    have hlen : (X.tr g).length = (X.tr g).length - 1 + 1 := by
      have := (List.getElem?_eq_some_iff.mp (show (X.tr g)[(X.tr g).length - 1]? = _ from ha)).1
      omega
    have h91 := alloc_pc_at hp hc.max.1 hFw ha
      (alloc_pc hp hc.max.1 hFw (V5.Frame.lt_of_get hc.max.1 ha) ha) hl hlen hσ
    rw [h91] at hins
    rw [code91_alloc ins hins] at hst
    cases hst
  have hne := ne_nil hσ (fun ins hins hr => by rw [code6_rest ins hins] at hr; cases hr)
    (hk := hk)
  exact VProgress.released_stepsUQ hc hpd hne hrel (fun _ _ => threadSite_sound hp)
    hσ
    (fun ins hins => by
      rw [threadSite_pc σ] at hins
      exact hk ins hins)
    (fun ins hins => by
      rw [threadSite_pc σ] at hins
      exact hlast ins hins)
    (fun ins hins hx _ _ => by
      rw [threadSite_pc σ] at hins
      exact wf_snoc_exit hc.max.1 (hexit ins hins hx))

omit hFw in
/-- **A released pending lane at a non-coherent load, a `tcgen05` fence, copy or shift, a Tensor
Memory store or a store wait steps.** -/
theorem other_at
    (hk : ∀ ins, kernel.code[(thread P L g).pc σ]? = some ins →
      (VProgress.otherOp ins.op || VProgress.tcStoreOp ins.op) = true) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hne := ne_nil hσ (fun ins hins hr => by rw [code6_other ins hins] at hr; cases hr)
    (hk := hk)
  by_cases ho : ∀ ins, kernel.code[(thread P L g).pc σ]? = some ins →
      VProgress.otherOp ins.op = true
  · exact VProgress.other_next_stepsUQ hc (fun _ _ => threadSite_sound hp) hpd
      hσ hne hrel
      (fun ins hins => by
        rw [threadSite_pc σ] at hins
        exact ho ins hins)
      (fun _ _ => wf_snoc_nc hc.max.1)
  · rw [timed_eq]
    refine VProgress.tcStore_next_stepsUQ (M := ⟨threadSite P L, time P L⟩) hc.wf hc.max hc.noUb
      (fun _ _ => threadSite_sound hp) hpd hσ hne hrel fun ins hins => ?_
    rw [threadSite_pc σ] at hins
    have h := hk ins hins
    rw [Bool.or_eq_true] at h
    refine h.resolve_left fun hi => ho fun ins' h' => ?_
    rw [hins] at h'
    cases h'
    exact hi

/-- **A released pending lane at a register request steps** (it is the lane's first). -/
theorem reg_at {J : (table P L).J g σ} {hi : (thread P L g).inv σ}
    (hk : ∀ ins, kernel.code[(thread P L g).pc σ]? = some ins → VProgress.regOp ins.op = true)
    (hins : ∃ ins, kernel.code[(thread P L g).pc σ]? = some ins) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨ins, hins⟩ := hins
  have hno := req_none_at hp hc.max.1 hFw hc.noUb hσ J hi hins (hk ins hins)
  have hne := ne_nil hσ (fun ins hins hr => by
    have : kernel.code[6]?.map (fun i => VProgress.regOp i.op) = some false := by decide +kernel
    rw [hins] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this] at hr
    cases hr) (hk := hk)
  rw [timed_eq]
  exact VProgress.reg_next_stepsUQ (M := ⟨threadSite P L, time P L⟩) hc.wf hc.max hc.noUb
    (fun _ _ => threadSite_sound hp) hpd hσ hne hrel
    (fun ins hins => by
      rw [threadSite_pc σ] at hins
      exact hk ins hins) hno

omit hFw in
/-- **A released pending lane at the allocation steps**, when every recorded allocation is at
column 0. -/
theorem alloc_at
    (hk : ∀ ins, kernel.code[(thread P L g).pc σ]? = some ins → VProgress.allocOp ins.op = true)
    (hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hne := ne_nil hσ (fun ins hins hr => by
    have : kernel.code[6]?.map (fun i => VProgress.allocOp i.op) = some false := by decide +kernel
    rw [hins] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this] at hr
    cases hr) (hk := hk)
  rw [timed_eq]
  exact VProgress.alloc_next_stepsUQ (M := ⟨threadSite P L, time P L⟩) hc.wf hc.max hc.noUb
    (fun _ _ => threadSite_sound hp) hpd hσ hne hrel
    (fun ins hins => by
      rw [threadSite_pc σ] at hins
      exact hk ins hins) hzero

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The collectives of warp 7 (the index warp)

`ixCls`: the `CollCls` of the lanes of warp 7 of one CTA. Its collectives are shuffles: the
startup's two and the head's, then two per block of the CTA's rows (`ixCn`), counted by the
thread machine's ghost count of shuffles. The only blocking event of the index code is its
barrier, after which the machine is at its exit; the head's `setmaxnreg` is the register request
every lane of the warp makes before its shuffle. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- Every event of the index code but the barrier is unblocking. -/
theorem ix_unblocking {d : Index.D} {e : Event} (hK : Index.EvK P L x d e)
    (hs : d.site ≠ .bar) : V5.Progress.Unblocking e.kind := by
  obtain ⟨site, el, ac, c⟩ := d
  unfold Index.EvK at hK
  simp only at hK hs
  cases site with
  | lenA | lenB => rcases hK with ⟨a, bs, hk⟩ | ⟨f, hk⟩ <;> simp [V5.Progress.Unblocking, hk]
  | pre | pf | xpre | xpf =>
    rcases hK with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩ <;> simp [V5.Progress.Unblocking, hk]
  | wA | wB => rcases hK with ⟨ok, hk⟩ | ⟨f, hk⟩ <;> simp [V5.Progress.Unblocking, hk]
  | sA1 | sA2 | sB1 | sB2 =>
    rcases hK with ⟨a, b, c', r, ok, hk⟩ | ⟨f, hk⟩ <;> simp [V5.Progress.Unblocking, hk]
  | stA | stB | bA | bB =>
    rcases hK with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩ <;> simp [V5.Progress.Unblocking, hk]
  | arrA | arrB | exit => simp [V5.Progress.Unblocking, hK]
  | bar => exact absurd rfl hs

/-- **A lane of warp 7 at the head's shuffle has made its register request**, from its ghost
count. -/
theorem ix_req (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 7)
    {σ : (thread P L x).D} (hσ : threadStateAt P L X x (X.tr x).length = some (some σ))
    (hc : CollAt P L x σ) (hn : σ.2 .shfl = 2) :
    ∃ j pc inc n i, X.get (x, j) = some ⟨pc, .setMaxReg inc n i⟩ := by
  rcases ix_cls2 hFw hx hw hσ with ⟨d, n, rfl, hW, hxd⟩ | ⟨s, n, rfl, hs, hn0⟩ | ⟨d, n, rfl⟩
  · have hc' := collAt_iff.mp hc
    rw [pc_startup] at hc'
    obtain ⟨j, hj⟩ := sh_site (by omega) hW hc'
    obtain ⟨site, x1, x2⟩ := d
    simp only at hj
    subst hj
    obtain ⟨h1, -⟩ := hW
    have := j.isLt
    simp only at hn
    omega
  · rcases hs with rfl | rfl
    · have := collAt_iff.mp hc
      rw [pc_smr] at this
      simp [collPcs] at this
    · exact hsh_req hp hX hFw hub hx hσ
  · obtain ⟨b, hsh, -⟩ := ix_facts hp hX hFw (noUbBefore_of_noUb hub) hσ hx hw
    have : (ixS P L x d n).2 .shfl = n .shfl := rfl
    omega

/-- **After a blocking event of a lane of warp 7** the machine runs on, at no collective, or
(after the head's `setmaxnreg`) at the head's shuffle, at which every lane of the warp that is
at it has made its request. -/
theorem ix_last (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads) (hw : warpOf L x = 7)
    {k : Nat} {σ : (thread P L x).D} {e : Event} (he : X.get (x, k) = some e)
    (hσ : threadStateAt P L X x k = some (some σ)) (hb : ¬ V5.Progress.Unblocking e.kind) :
    (thread P L x).next σ e ≠ none ∧ ∀ σ', (thread P L x).next σ e = some (some σ') →
      ¬ CollAt P L x σ' ∨ ((∃ inc n i, e.kind = .setMaxReg inc n i) ∧
        ∀ y σy, IxLane L (x / L.block) y → SameWarp L y x →
          threadStateAt P L X y (X.tr y).length = some (some σy) → CollAt P L y σy →
          σy.2 .shfl = σ'.2 .shfl → ∃ j pc inc n i,
            X.get (y, j) = some ⟨pc, .setMaxReg inc n i⟩) := by
  have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
    rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
  rcases ix_cls2 hFw hx hw hσ with ⟨d, n, rfl, hW, hxd⟩ | ⟨s, n, rfl, hs, hn0⟩ | ⟨d, n, rfl⟩
  · obtain ⟨h1, h2⟩ := startup_last hp hX hFw hub he hσ hb
    exact ⟨h1, fun σ' h => .inl fun hc => h2 σ' h (collAt_iff.mp hc)⟩
  · obtain ⟨σ0, hσ0, -, -, hev⟩ := ev_state hp hX hFw he hne
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    rcases hs with rfl | rfl
    · have hev' : Wg1.Ev L x .smr e := hev
      obtain ⟨inst, hk⟩ := hev'
      refine ⟨by rw [next_head]; simp [Wg1.succ], fun σ' hn => .inr ⟨⟨_, _, _, hk⟩, ?_⟩⟩
      have hs' := smr_next hn
      intro y σy hy _ hσy hcy hny
      have h2 : σ'.2 .shfl = 2 := by
        rw [hs']
        have : V5.SiteMachine.bump cls n e .shfl = n .shfl +
          if Execution.isShfl e then 1 else 0 := rfl
        have hns : ¬ Execution.isShfl e = true := by
          obtain ⟨pc, kd⟩ := e
          simp only at hk
          subst hk
          simp [Execution.isShfl]
        simp [this, hns, hn0]
      exact ix_req hp hX hFw hub hy.1 hy.2.1 hσy hcy (by rw [hny, h2])
    · have hev' : Wg1.Ev L x .hsh e := hev
      obtain ⟨r, ok, hk⟩ := hev'
      rw [hk] at hb
      simp [V5.Progress.Unblocking] at hb
  · obtain ⟨σ0, hσ0, -, -, hev⟩ := ev_state hp hX hFw he hne
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    have hev' : Index.Ev P L x d e := hev
    obtain ⟨hpc, hK⟩ := hev'
    have hbar : d.site = .bar := by
      by_contra hs
      exact hb (ix_unblocking hK hs)
    have hsu : Index.succ P L x d e = some (some { d with site := .exit }) := by
      obtain ⟨site, el, ac, c⟩ := d
      simp only at hbar
      subst hbar
      simp [Index.succ]
    refine ⟨by rw [next_sub]; show (Index.succ P L x d e).map _ ≠ none; simp [hsu], fun σ' hn => ?_⟩
    obtain ⟨d', hsu', rfl⟩ := ixD_next hn
    rw [hsu] at hsu'
    obtain rfl := Option.some.inj (Option.some.inj hsu')
    exact .inl fun hc => by
      have := ix_coll_site.mp hc
      simp at this

/-- **The collectives of the lanes of warp 7 of CTA `c`.** -/
@[expose]
def ixCls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
    (hub : ¬ HasUb X) (c : Nat) : CollCls P L X (IxLane L c) (collS P L) where
  cn := ixCn P L c
  slot := ixSlot
  nc := fun _ σ => σ.2 .shfl
  count := fun {y k σ} hA hσ => ix_count hp hX hFw hub hA.1 hA.2.1 k σ hσ
  at_ := fun {y k σ} hA hσ => by
    have h := ix_at hp hX hFw hub hA.1 hA.2.1 hσ
    rwa [hA.2.2] at h
  isP := fun hA hσ he hc => coll_isP hp hX hσ he hc
  slot_mono := fun {a b} hab hb => ixSlot_mono hab hb
  time_at := fun hA hσ hc => ix_time_at hp hX hFw hub hA.1 hA.2.1 hσ hc
  time_lt := fun {y k σ} hA hσ hc n hn hle => by
    obtain rfl := hA.2.2
    exact ix_time_lt hp hX hFw hub hA.1 hA.2.1 hσ hc hn hle
  static := fun {y z k k' σ σ'} hA hB hσ hσ' hc hc' hn => by
    have h1 := (ix_at hp hX hFw hub hA.1 hA.2.1 hσ).mp hc
    have h2 := (ix_at hp hX hFw hub hB.1 hB.2.1 hσ').mp hc'
    rw [hA.2.2] at h1
    rw [hB.2.2] at h2
    have hn' : σ.2 .shfl = σ'.2 .shfl := hn
    rw [hn', h2] at h1
    have := Option.some.inj h1
    show pcShape _ = pcShape _
    rw [this]
  exit := fun {y k pc σ} hA hσ he n hn => by
    obtain rfl := hA.2.2
    exact ix_exit hp hX hFw hub hA.1 hA.2.1 hσ he hn
  last := fun {y k σ e} hA he hσ hb => by
    obtain rfl := hA.2.2
    obtain ⟨h1, h2⟩ := ix_last hp hX hFw hub hA.1 hA.2.1 he hσ hb
    exact ⟨h1, fun σ' h => ((h2 σ' h).imp_right .inl)⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The phase of a state relative to barrier 12

The phase of a state (`ph`): `1` at a role's closing `barrier.sync 12` (the MMA and TMA lanes'
`outBar`, the index warp's and warpgroup 2's `bar`, the idle code's `bar`), `2` after it (the
exit, the idle code's `ret`), `0` elsewhere (the startup, warpgroup 1's head, warpgroup 0). For a
lane of warps 4–11 a state of phase `0` is before `endSlot`, of phase `1` at it, of phase `2`
after it (`ph_time`); a state firing a barrier-12 event is of phase `1`, one firing an `exit` of
phase `2`, and a state of phase `1` fires barrier 12 (`ph_ev`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-! ### The phase -/

/-- The phase of a sub-role's state. -/
@[expose]
def subPh (P : Params) (L : Launch) (g : Nat) : (j : SubEntry) → (subFrag P L g j).D → Nat
  | .mma => fun d => mmaPh d.site
  | .tma => fun d => tmaPh d.site
  | .index => fun d => ixPh d.site
  | .idle => fun s => idlePh s

/-- The phase of a state of warpgroup 1. -/
@[expose]
def wg1Ph (P : Params) (L : Launch) (g : Nat) : (wg1Code P L g).D → Nat
  | .inr ⟨.inl j, d⟩ => subPh P L g j d
  | _ => 0

/-- The phase of a warpgroup's state. -/
@[expose]
def fragPh (P : Params) (L : Launch) (g : Nat) : (i : Entry) → (frag P L g i).D → Nat
  | .wg0 => fun _ => 0
  | .wg1 => wg1Ph P L g
  | .dequant => fun d => deqPh d.site

/-- **The phase of a state** relative to barrier 12. -/
@[expose]
def ph (P : Params) (L : Launch) (g : Nat) : (thread P L g).D → Nat
  | (.inr ⟨.inl i, d⟩, _) => fragPh P L g i d
  | _ => 0

/-! ### No undefined behaviour in the counts -/

theorem mma_ubCls : ∀ f, Mma.cls .ub f = true → ∃ fl, f.kind = .ub fl := fun f h => by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | ub fl => exact ⟨fl, rfl⟩
  | wait l q ok a sc => cases ok <;> simp [Mma.cls, Mma.kindOf] at h
  | tc t => cases t <;> simp [Mma.cls, Mma.kindOf] at h
  | _ => simp [Mma.cls, Mma.kindOf] at h

theorem tma_ubCls : ∀ f, Tma.cls .ub f = true → ∃ fl, f.kind = .ub fl := fun f h => by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | ub fl => exact ⟨fl, rfl⟩
  | wait l q ok a sc => cases ok <;> simp [Tma.cls, Tma.kindOf] at h
  | _ => simp [Tma.cls, Tma.kindOf] at h

theorem ix_ubCls : ∀ f, Index.cls .ub f = true → ∃ fl, f.kind = .ub fl := fun f h => by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | ub fl => exact ⟨fl, rfl⟩
  | wait l q ok a sc => cases ok <;> simp [Index.cls, Index.kindOf] at h
  | _ => simp [Index.cls, Index.kindOf] at h

theorem deq_ubCls : ∀ f, Dequant.cls .ub f = true → ∃ fl, f.kind = .ub fl := fun f h => by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | ub fl => exact ⟨fl, rfl⟩
  | wait l q ok a sc => cases ok <;> simp [Dequant.cls, Dequant.kindOf] at h
  | _ => simp [Dequant.cls, Dequant.kindOf] at h

theorem cls_ubCls : ∀ f, cls .ub f = true → ∃ fl, f.kind = .ub fl := fun f h => by
  obtain ⟨pc, kd⟩ := f
  cases kd with
  | ub fl => exact ⟨fl, rfl⟩
  | _ => simp [cls] at h

/-- A count of undefined behaviour of a state is `0`. -/
theorem ph_ubZero (hnu : ¬ HasUb X) {i : Nat} {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g i = some (some σ)) {c : Cls}
    (hc : ∀ f, cls c f = true → ∃ fl, f.kind = .ub fl) : σ.2 c = 0 :=
  (state_count hσ c).trans (w0_noUbTakeW_pre hc (noUbBefore_of_noUb hnu))

/-! ### The phase and the time -/

theorem wg0_warp (hg : wgOf L g = 0) : warp L g < 4 := by
  simp only [wgOf, tidOf] at hg
  simp only [warp]
  omega

/-- **The time of a state by its phase**, for a lane of warps 4–11. -/
theorem ph_time (hnu : ¬ HasUb X) (hw : 4 ≤ warp L g) {i : Nat} {σ : (thread P L g).D}
    (hσ : threadStateAt P L X g i = some (some σ)) (hJ : (table P L).J g σ) :
    (ph P L g σ = 0 → time P L g σ < endSlot) ∧ (ph P L g σ = 1 → time P L g σ = endSlot) ∧
      (ph P L g σ = 2 → endSlot < time P L g σ) := by
  have h0 : σ.2 .ub = 0 := ph_ubZero hnu hσ cls_ubCls
  have hE : endSlot = 140 + 128 * (67108864 + 4) := rfl
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d⟩
  · have hx : Startup.exitOf d = none := by simpa [startupEnter] using glue_gate hσ
    have := Startup.time_lt hx
    simp only [ph, time]
    omega
  · cases i with
    | wg0 =>
      obtain ⟨-, -, -, hg⟩ := hJ
      have := wg0_warp hg
      omega
    | dequant =>
      obtain ⟨-, hR, -, -⟩ := hJ
      have hu : n (.dequant .ub) = 0 := ph_ubZero hnu hσ (c := .dequant .ub) deq_ubCls
      have h := deq_phPlace (hR h0) hu
      simp only [Dequant.endPlace, deqOrg, hE] at h
      simp only [ph, fragPh, time, fragTime, dequantTime, Dequant.time, idleBase, roleBase, hE]
      omega
    | wg1 =>
      obtain ⟨-, hW, -, -⟩ := hJ
      rcases d with s | ⟨j | r, d⟩
      · have := Wg1.time_le s
        simp only [ph, fragPh, wg1Ph, time, fragTime, wg1Time, roleBase, hE]
        omega
      · cases j with
        | mma =>
          obtain ⟨-, -, ⟨hR, -⟩, -⟩ := hW
          have hu : n (.mma .ub) = 0 := ph_ubZero hnu hσ (c := .mma .ub) mma_ubCls
          have h := mma_phPlace (hR h0 hu)
          simp only [Mma.endPlace, mmaOrg, hE] at h
          simp only [ph, fragPh, wg1Ph, subPh, time, fragTime, wg1Time, mmaTime, Mma.time,
            idleBase, roleBase, hE]
          omega
        | tma =>
          obtain ⟨-, -, ⟨hR, -⟩, -⟩ := hW
          have hu : n (.tma .ub) = 0 := ph_ubZero hnu hσ (c := .tma .ub) tma_ubCls
          have h := tma_phPlace (hR h0 hu)
          simp only [Tma.endPlace, tmaOrg, hE] at h
          simp only [ph, fragPh, wg1Ph, subPh, time, fragTime, wg1Time, tmaTime, Tma.time,
            idleBase, roleBase, hE]
          omega
        | index =>
          obtain ⟨-, -, hR⟩ := hW
          have hu : n (.index .ub) = 0 := ph_ubZero hnu hσ (c := .index .ub) ix_ubCls
          have h := ix_phPlace (hR h0 hu)
          simp only [Index.ixEndPlace, ixOrg, hE] at h
          simp only [ph, fragPh, wg1Ph, subPh, time, fragTime, wg1Time, indexTime, Index.time,
            idleBase, roleBase, hE]
          omega
        | idle =>
          show (idlePh d = 0 → idleTime d < endSlot) ∧ (idlePh d = 1 → idleTime d = endSlot) ∧
            (idlePh d = 2 → endSlot < idleTime d)
          cases d <;> simp [idlePh, idleTime, Wg1.itime, idleBase, roleBase, hE]
      · exact hW.elim
  · exact hJ.elim

/-! ### The phase and the events -/

theorem start_noBar12 {d : Startup.D} {e : Event} (hx : Startup.exitOf d = none)
    (hev : Startup.Ev L g d e) {c : Option Nat} {md : BarMode} (hk : e.kind = .bar 12 c md) :
    False := by
  obtain ⟨site, x1, x2⟩ := d
  cases site with
  | sh j => fin_cases j <;> obtain ⟨r, ok, h⟩ := hev <;> rw [hk] at h <;> cases h
  | elect j => obtain ⟨i, l, -, h⟩ := hev; rw [hk] at h; cases h
  | ld => rcases hev with ⟨a, bs, h, -⟩ | ⟨f, h⟩ <;> rw [hk] at h <;> cases h
  | allocSt => obtain ⟨c, -, h⟩ := hev; rw [hk] at h; cases h
  | enter r => simp [Startup.exitOf] at hx
  | _ => simp only [Startup.Ev] at hev; rw [hk] at hev; cases hev

/-- **A state firing an `exit` or a barrier-12 event**, of a lane of warps 4–11, is of phase `2`
(an exit) or `1`; a state of phase `1` fires barrier 12. -/
theorem ph_ev (hw : 4 ≤ warp L g) {σ : (thread P L g).D} {e : Event} (hJ : (table P L).J g σ)
    (hi : (thread P L g).inv σ) (hev : (table P L).Ev g σ e) :
    ((e.kind = .exit ∨ ∃ c md, e.kind = .bar 12 c md) →
      (ph P L g σ = 2 ∧ e.kind = .exit) ∨ ph P L g σ = 1) ∧
    (ph P L g σ = 1 → e.kind = .bar 12 none .sync) := by
  cases state_role hJ hi with
  | startup d n _ _ hx _ _ =>
    refine ⟨fun hk => ?_, fun h => by simp [ph] at h⟩
    rcases hk with hk | ⟨c, md, hk⟩
    · exact (start_noExit hx hev hk).elim
    · exact (start_noBar12 hx hev hk).elim
  | head s n hs _ _ _ _ =>
    refine ⟨fun hk => ?_, fun h => by simp [ph, fragPh, wg1Ph] at h⟩
    have hE : Wg1.Ev L g s e := hev
    rcases hs with rfl | rfl <;> rcases hk with hk | ⟨c, md, hk⟩ <;>
      simp [Wg1.Ev, hk] at hE
  | idle s n _ _ _ _ =>
    have hE : Wg1.IEv s e := hev
    show ((e.kind = .exit ∨ ∃ c md, e.kind = .bar 12 c md) →
      (idlePh s = 2 ∧ e.kind = .exit) ∨ idlePh s = 1) ∧ (idlePh s = 1 → _)
    cases s with
    | bar => exact ⟨fun _ => .inr rfl, fun _ => hE⟩
    | ret => exact ⟨fun _ => .inl ⟨rfl, hE⟩, fun h => by simp [idlePh] at h⟩
    | _ =>
      refine ⟨fun hk => ?_, fun h => by simp [idlePh] at h⟩
      rcases hk with hk | ⟨c, md, hk⟩ <;> rcases hE with ⟨a, bs, h⟩ | ⟨f, h⟩ <;>
        rw [hk] at h <;> cases h
  | index d n _ _ _ _ =>
    have hE : Index.Ev P L g d e := hev
    show (_ → (ixPh d.site = 2 ∧ _) ∨ ixPh d.site = 1) ∧ (ixPh d.site = 1 → _)
    refine ⟨fun hk => ?_, fun h => ?_⟩
    · rcases ix_evEnd hE hk with ⟨h1, h2⟩ | h1
      · simp [ixPh, h1, h2]
      · simp [ixPh, h1]
    · have hb : d.site = .bar := by unfold ixPh at h; split at h <;> simp_all
      have := hE.2
      simp only [Index.EvK, hb] at this
      exact this
  | mma d n _ _ hl _ _ _ =>
    have hE : Mma.Ev L g d e := hev
    show (_ → (mmaPh d.site = 2 ∧ _) ∨ mmaPh d.site = 1) ∧ (mmaPh d.site = 1 → _)
    refine ⟨fun hk => ?_, fun h => ?_⟩
    · rcases mma_evEnd hl hE hk with ⟨h1, h2⟩ | h1
      · simp [mmaPh, h1, h2]
      · simp [mmaPh, h1]
    · have hb : d.site = .outBar := by unfold mmaPh at h; split at h <;> simp_all
      have := hE.2
      simp only [Mma.EvK, hb] at this
      exact this
  | tma d n _ _ hl _ _ _ =>
    have hE : Tma.Ev L g d e := hev
    show (_ → (tmaPh d.site = 2 ∧ _) ∨ tmaPh d.site = 1) ∧ (tmaPh d.site = 1 → _)
    refine ⟨fun hk => ?_, fun h => ?_⟩
    · rcases tma_evEnd hl hE hk with ⟨h1, h2⟩ | h1
      · simp [tmaPh, h1, h2]
      · simp [tmaPh, h1]
    · have hb : d.site = .outBar := by unfold tmaPh at h; split at h <;> simp_all
      have := hE.2
      simp only [Tma.EvK, hb] at this
      exact this
  | dequant d n _ _ _ _ =>
    have hE : Dequant.Ev L g d e := hev
    show (_ → (deqPh d.site = 2 ∧ _) ∨ deqPh d.site = 1) ∧ (deqPh d.site = 1 → _)
    refine ⟨fun hk => ?_, fun h => ?_⟩
    · rcases deq_evEnd hE hk with ⟨h1, h2⟩ | h1
      · simp [deqPh, h1, h2]
      · simp [deqPh, h1]
    · have hb : d.site = .bar := by unfold deqPh at h; split at h <;> simp_all
      have := hE.2
      simp only [Dequant.EvK, hb] at this
      exact this
  | wg0 d n _ hw' _ _ => omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
-- domain: consistent
public section

/-! # A released lane at an ordinary instruction steps

`VProgress.released_stepsUQ` for the kernel's thread machines, stated by the next event only: a
pending released lane whose next event is at an instruction outside `Descent.NextKind.Rest`
(not an mbarrier poll, a warp collective, a register request, an allocation or another
instruction without a library step) performs it (`ordinary_steps`), given the execution facts
(`VProgress.NextEnvQ`, `Top/Prog/NextEnv.lean`) and that an exit's selected stores have finished
reading (`hexit`). The state behind the event is taken privately (`next_state`); a lane without
events is at the startup's first event, a warp collective, so it is never outside `Rest`; after
lane 0's allocation request the next event is at the allocation (`alloc_next_pc`), not a store. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat} {e : Event}

/-- **A next event is at an instruction that is no local one**: the machine's state behind it is
at a site. -/
theorem next_site (hp : Pre P L m) (hFw : Follow P L X)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ ins, kernel.code[e.pc]? = some ins ∧ ins.op.isLocal = false := by
  obtain ⟨σ, -, -, hi, -, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨ins, hc, hl, -⟩ := ((threadSite_sound hp).steps σ).site ((threadSite_inv σ).mpr hi)
  rw [threadSite_pc] at hc
  exact ⟨ins, hpc ▸ hc, hl⟩

/-- **A released pending lane whose next event is at an instruction outside `Rest` steps.** -/
theorem ordinary_steps (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins → (VProgress.opKind ins.op).Rest = false)
    (hexit : ∀ ins, kernel.code[e.pc]? = some ins → VProgress.opKind ins.op = .exit →
      TensorStore.Drained drainSel X g) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨σ, hσ, -, -, -, hpc⟩ := next_state hp hFw hn hub
  rw [hpc] at hk hexit
  exact ordinary_at hp hc hFw hpd hrel hσ hk hexit

/-- **A released pending lane whose next event is a non-coherent load, a `tcgen05` fence, copy
or shift, a Tensor Memory store or a store wait steps.** -/
theorem other_steps (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins →
      (VProgress.otherOp ins.op || VProgress.tcStoreOp ins.op) = true) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨σ, hσ, -, -, -, hpc⟩ := next_state hp hFw hn hub
  rw [hpc] at hk
  exact other_at hp hc hpd hrel hσ hk

/-- **A released pending lane whose next event is a register request steps**: it is the lane's
first. -/
theorem reg_quiet_steps (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins → VProgress.regOp ins.op = true) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨σ, hσ, hJ, hi, -, hpc⟩ := next_state hp hFw hn hub
  obtain ⟨ins, hins⟩ : ∃ ins, kernel.code[e.pc]? = some ins := by
    obtain ⟨ins, h, -⟩ := next_site hp hFw hn hub
    exact ⟨ins, h⟩
  rw [hpc] at hk hins
  exact reg_at hp hc hFw hpd hrel hσ (J := hJ) (hi := hi) hk ⟨ins, hins⟩

/-- **A released pending lane whose next event is the allocation steps**, when every recorded
allocation is at column 0. -/
theorem alloc_quiet_steps (hp : Pre P L m) (hc : VProgress.NextEnvQ L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hpd : V5.Frame.Pending L X g) (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hk : ∀ ins, kernel.code[e.pc]? = some ins → VProgress.allocOp ins.op = true)
    (hzero : ∀ {cta : Nat} {r : Tmem.Pair.Requests}, r ∈ X.tmemHistory cta →
      ∀ n col, r.action = .alloc n col → col = 0) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨σ, hσ, -, -, -, hpc⟩ := next_state hp hFw hn hub
  rw [hpc] at hk
  exact alloc_at hp hc hpd hrel hσ hk hzero

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # A released lane at a wait that cannot fail steps

The quiet rows (`NextRow.Quiet`) see a lane at a wait whose failed poll is no next event
(`FailsAt`). Such a lane polls successfully once the polled object has a final state
(`VProgress.wait_site_stepsUN`'s `hfin`). A failed poll would be a
next event. `role_quietWait` is that step with the state taken privately; the role supplies the
two poll facts of its state (as for `role_wait`, `Common/Export.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **A next event at an acquiring wait is a poll.** -/
theorem next_wait {e : Event} (hn : VProgress.NextEv L kernel Assumptions.all m X g e)
    (hub : ∀ f, e.kind ≠ .ub f) {ins : Instr} (hc : kernel.code[e.pc]? = some ins)
    (hk : VProgress.waitOp ins.op = true) : ∃ l q ok sc, e.kind = .wait l q ok true sc := by
  obtain ⟨Y, hY, -, he⟩ := hn
  rcases get_source hY he with ⟨f, hf⟩ | ⟨t, ins', o, -, hc', hfire⟩
  · exact (hub f hf).elim
  rw [hc] at hc'
  cases hc'
  obtain ⟨gd, op⟩ := ins
  cases op <;> simp only [VProgress.waitOp, Bool.false_eq_true] at hk
  subst hk
  rcases VProgress.eventTmpl_mbarWait_cases (A := Assumptions.all) (L := L) (g := g) (t := t) with
    ⟨f, hf⟩ | ⟨l, q, k, sc, -, htm⟩
  · rw [hf] at hfire
    obtain ⟨h, -⟩ := hfire
    exact (hub f (by rw [h])).elim
  · rw [htm] at hfire
    obtain ⟨ok, h, -⟩ := hfire
    exact ⟨l, q, ok, sc, by rw [h]⟩

/-- **A wait of any role that cannot fail steps** when the polled object has a final state. -/
private theorem role_quietWait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc q : Nat} {l : Loc} {ok : Bool} {sc : MbarScope}
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q ok true sc⟩)
    (hf : ¬ FailsAt L m X g pc)
    (hfin : ∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before)
    (hrole : ∀ σ, (table P L).J g σ → (thread P L g).inv σ →
      (table P L).Ev g σ ⟨pc, .wait l q ok true sc⟩ → pc = (thread P L g).pc σ →
      σ ≠ (thread P L g).init ∧
      (∀ ins, kernel.code[(thread P L g).pc σ]? = some ins → VProgress.waitOp ins.op = true) ∧
        ∀ l' q' ok' sc', (table P L).Ev g σ ⟨(thread P L g).pc σ, .wait l' q' ok' true sc'⟩ →
          l' = l ∧ q' = q) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := next_state hp hFw hn (fun f h => by cases h)
  obtain ⟨hin, hop, hdet⟩ := hrole σ hJ hi hev hpc
  have hne : X.tr g ≠ [] := by
    intro h0
    rw [h0, List.length_nil, threadState_zero] at hσ
    exact hin (Option.some.inj (Option.some.inj hσ)).symm
  rw [timed_eq]
  refine VProgress.wait_site_stepsUN (M := ⟨threadSite P L, time P L⟩) wfQuiet_all hmax hnu
    (fun _ _ => threadSite_sound hp) hpd hσ hne hrel
    (fun ins hins => by
      rw [threadSite_pc σ] at hins
      exact hop ins hins)
    (P := (table P L).Ev g _) (fun hat hi' hc hf _ => by
      rw [threadSite_pc σ] at hc hf
      exact (shapeOk hp (fun _ => True)).shape g trivial _ _ _ _ _ hJ
        ((threadSite_atD σ _).mp hat) ((threadSite_inv σ).mp hi') hc hf)
    (fun l' q' ok' sc' hP => ?_) (fun l' q' sc' _ hn' => ?_) (time_ge P L g σ)
  · rw [threadSite_pc (P := P) (L := L) (g := g) σ] at hP
    obtain ⟨hl', -⟩ := hdet l' q' ok' sc' hP
    exact hl' ▸ hfin
  · rw [threadSite_pc σ, ← hpc] at hn'
    exact (hf ⟨l', q', sc', hn'⟩).elim

/-- **Warpgroup 2, a wait that cannot fail**: a pending released lane whose next event is a poll
at a pc of warpgroup 2's code, where no failed poll is a next event, steps when the polled
object has a final state. -/
theorem dequant_quietWait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc q : Nat} {l : Loc} {ok : Bool} {sc : MbarScope}
    (hpc0 : 2606 ≤ pc ∧ pc ≤ 3610)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q ok true sc⟩)
    (hf : ¬ FailsAt L m X g pc)
    (hfin : ∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  role_quietWait hp hFw hmax hnu hpd hrel hn hf hfin fun σ hJ hi hev hpc => by
    obtain ⟨d, n, rfl, -, hE, -⟩ := dequant_state hp hJ hi hev hpc ⟨by simp only; omega,
      by simp only; omega⟩
    exact ⟨(fun h => by cases h), Dequant.wait_op (Dequant.evK_wait_site hE.2 rfl),
      fun l' q' ok' sc' hP => Dequant.evK_wait_det hE.2 hP.2 rfl rfl⟩

/-- **The index warp, a wait that cannot fail**, as `dequant_quietWait`. -/
theorem index_quietWait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc q : Nat} {l : Loc} {ok : Bool} {sc : MbarScope}
    (hpc0 : 2332 ≤ pc ∧ pc < 2587)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q ok true sc⟩)
    (hf : ¬ FailsAt L m X g pc)
    (hfin : ∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  role_quietWait hp hFw hmax hnu hpd hrel hn hf hfin fun σ hJ hi hev hpc => by
    obtain ⟨d, n, rfl, -, hE, -⟩ := index_state hJ hi hev hpc ⟨by simp only; omega,
      by simp only; omega⟩
    exact ⟨(fun h => by cases h), Index.wait_op (Index.evK_wait_site hE.2 rfl),
      fun l' q' ok' sc' hP => Index.evK_wait_det hE.2 hP.2 rfl rfl⟩

/-- **The TMA warp, a wait that cannot fail**, as `dequant_quietWait`. -/
theorem tma_quietWait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc q : Nat} {l : Loc} {ok : Bool} {sc : MbarScope}
    (hpc0 : 2162 ≤ pc ∧ pc < 2332)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q ok true sc⟩)
    (hf : ¬ FailsAt L m X g pc)
    (hfin : ∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  role_quietWait hp hFw hmax hnu hpd hrel hn hf hfin fun σ hJ hi hev hpc => by
    obtain ⟨d, n, rfl, -, -, hE, hl, -⟩ := tma_state hJ hi hev hpc ⟨by simp only; omega,
      by simp only; omega⟩
    exact ⟨(fun h => by cases h), Tma.wait_op (Tma.evK_wait_site hl hE.2 rfl),
      fun l' q' ok' sc' hP => Tma.evK_wait_det hl hE.2 hP.2 rfl rfl⟩

/-- **The MMA warp, a wait that cannot fail**, as `dequant_quietWait`. -/
theorem mma_quietWait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc q : Nat} {l : Loc} {ok : Bool} {sc : MbarScope}
    (hpc0 : 1850 ≤ pc ∧ pc < 2162)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q ok true sc⟩)
    (hf : ¬ FailsAt L m X g pc)
    (hfin : ∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  role_quietWait hp hFw hmax hnu hpd hrel hn hf hfin fun σ hJ hi hev hpc => by
    obtain ⟨d, n, rfl, -, hE, hl, -⟩ := mma_state hJ hi hev hpc ⟨by simp only; omega,
      by simp only; omega⟩
    exact ⟨(fun h => by cases h), Mma.wait_op (Mma.evK_wait_site hl hE.2 rfl),
      fun l' q' ok' sc' hP => Mma.evK_wait_det hl hE.2 hP.2 rfl rfl⟩

/-- **Warpgroup 0, a wait that cannot fail**, as `dequant_quietWait`. -/
theorem wg0_quietWait (hp : Pre P L m) (hFw : Follow P L X)
    (hmax : Maximal L kernel Assumptions.all m X) (hnu : ¬ HasUb X) (hpd : V5.Frame.Pending L X g)
    (hrel : Step.Released L X g) {pc q : Nat} {l : Loc} {ok : Bool} {sc : MbarScope}
    (hpc0 : 103 ≤ pc ∧ pc < 1842)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait l q ok true sc⟩)
    (hf : ¬ FailsAt L m X g pc)
    (hfin : ∃ before, MBarrier.stateBefore (X.objects l) (X.objects l).length = some before) :
    V5.Progress.Steps (timed P L) m X (.thread g) :=
  role_quietWait hp hFw hmax hnu hpd hrel hn hf hfin fun σ hJ hi hev hpc => by
    obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc ⟨by simp only; omega,
      by simp only; omega⟩
    exact ⟨(fun h => by cases h), Wg0.wait_op (Wg0.evK_wait_site hE.2 rfl),
      fun l' q' ok' sc' hP => Wg0.evK_wait_det hE.2 hP.2 rfl rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

public section

/-! # A lane of warp 4 or 5 before its election

For the pre-election exports (`Common/Export/PreElect.lean`, which imports this file privately).
The lane of warp 4 (5) whose sub-role is the MMA (TMA) code, `r` with `ElWarp r`, is past its
election (`PostE r`: its role's code past the election site, or the idle code) only after an event
at the election's pc `elPc r` (`pre_hist`). Its states are classified by `pre_cls`: a startup
state before the hand-over, a head state of warpgroup 1, a state past the election, or its role's
first state at the election site (time `idleBase` for the MMA code, `idleBase + 29` for the TMA
code), whose event is the election.

Going forward along the thread machine (`pre_step`): a startup step enters a startup state, a
head or another warpgroup; a head step enters the head's shuffle, or at the shuffle the sub-role
the dispatch selects on the received word, which is the launch's warp word (`head_recv`): the
role `r` at its first state, at the election site. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- The warp of an electing sub-role's lanes. -/
@[expose]
def ElWarp (L : Launch) (g : Nat) : SubEntry → Prop
  | .mma => warpOf L g = 4
  | .tma => warpOf L g = 5
  | _ => False

/-- The pc of an electing sub-role's election. -/
@[expose]
def elPc : SubEntry → Nat
  | .mma => 1853
  | .tma => 2165
  | _ => 0

/-- The glued time of an electing sub-role's first state. -/
@[expose]
def elTime : SubEntry → Nat
  | .mma => idleBase
  | .tma => idleBase + 29
  | _ => 0

/-- A sub-role's state at its election site. -/
@[expose]
def AtEl : (i : SubEntry) → (subFrag P L g i).D → Prop
  | .mma, d => d.site = .elect
  | .tma, d => d.site = .elect
  | _, _ => True

/-- **The states after the election** of sub-role `r`: its code past the election site, or the
idle code. -/
@[expose]
def PostE (r : SubEntry) : (thread P L g).D → Prop
  | (.inr ⟨.inl .wg1, .inr ⟨.inl .idle, _⟩⟩, _) => True
  | (.inr ⟨.inl .wg1, .inr ⟨.inl i, d⟩⟩, _) => i = r ∧ ¬ AtEl i d
  | _ => False

/-- **The dispatch on the launch's warp word** of warp 4 (5) selects the MMA (TMA) exit. -/
theorem el_disp (hp : Pre P L m) {r : SubEntry} (hw : ElWarp L g r) {pc : Nat} {a : Value}
    {ok : Bool} {s' : Wg1.Site}
    (hs : Wg1.succ .hsh ⟨pc, .shfl .idx a 0 31 (w32 (warpW L g)) ok⟩ = some (some s')) :
    wg1Enter P L g s' = some r := by
  have hlt : warpOf L g < 2 ^ 32 := by have := warpOf_lt (g := g) hp; omega
  have e7 : scmpi .eq .b (warpW L g) 7 = decide (warpOf L g = 7) :=
    scmpi_eq_b_W hlt (by decide) (by decide)
  have e5 : scmpi .eq .b (warpW L g) 5 = decide (warpOf L g = 5) :=
    scmpi_eq_b_W hlt (by decide) (by decide)
  have e4 : scmpi .ne .b (warpW L g) 4 = decide (warpOf L g ≠ 4) :=
    scmpi_ne_b_W hlt (by decide) (by decide)
  simp only [Wg1.succ, Wg1.dispatch, e7, e5, e4] at hs
  cases r <;> simp only [ElWarp] at hw <;> simp [hw] at hs <;> subst hs <;>
    simp [wg1Enter, Wg1.exitOf]

/-- **No startup step enters a state after the election.** -/
theorem start_post {r : SubEntry} {d : Startup.D} {n : Cls → Nat} {f : Event}
    {σ' : (thread P L g).D} (hn : (thread P L g).next (.inl d, n) f = some (some σ')) :
    ¬ PostE r σ' := by
  rw [next_startup] at hn
  rcases h : Startup.succ L g d f with _ | _ | d'
  · rw [h] at hn; cases hn
  · rw [h] at hn; cases hn
  rw [h] at hn
  simp only [Option.map_some, Option.some.injEq] at hn
  subst hn
  unfold enterTable V5.SiteMachine.enter
  split
  · next i _ =>
    rcases i with i | i
    · cases i <;> simp [PostE, V5.SiteMachine.enter, selectRole, wg1Enter, Wg1.exitOf,
        Wg1.headSiteMachine]
    · simp [PostE]
  · simp [PostE]

/-- **No head step of the electing warp enters a state after the election**: the dispatch
enters the role at its election site. -/
theorem head_post (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {r : SubEntry} (hw : ElWarp L g r) {k : Nat} {s : Wg1.Site}
    {n : Cls → Nat} {f : Event}
    (hσ : threadStateAt P L X g k = some (some (.inr ⟨.inl .wg1, .inl s⟩, n)))
    (he : X.get (g, k) = some f) (hu : ∀ fl, f.kind ≠ .ub fl)
    {σ' : (thread P L g).D}
    (hn : (thread P L g).next (.inr ⟨.inl .wg1, .inl s⟩, n) f = some (some σ')) :
    ¬ PostE r σ' := by
  have hg := V5.Frame.lt_of_get hX he
  have hJ := (follow_iff.mp hFw g hg k).2 _ hσ
  rw [next_head] at hn
  rcases hs : Wg1.succ s f with _ | _ | s'
  · rw [hs] at hn; cases hn
  · rw [hs] at hn; cases hn
  rw [hs] at hn
  simp only [Option.map_some, Option.some.injEq] at hn
  subst hn
  have hev : Wg1.Ev L g s f := ev_of_state hp hX he hσ hJ hu
  cases s with
  | smr =>
    simp only [Wg1.succ, Option.some.injEq] at hs
    subst hs
    rw [enterTable_none (by simp [selectRole, wg1Enter, Wg1.exitOf])]
    simp [PostE]
  | hsh =>
    obtain ⟨-, hR, -, hwg⟩ := hJ
    change Wg1.HRef L g .hsh (n .shfl) at hR
    obtain ⟨hsh, -⟩ := hR
    obtain ⟨rv, ok, hk⟩ := hev
    obtain ⟨pc, kd⟩ := f
    simp only at hk
    subst hk
    have hc : VFrame.cnt X Execution.isShfl g k = 2 := by
      rw [← hsh]
      exact (state_count hσ .shfl).symm
    have hF := follow_site_iff.mp hFw
    have hrv := head_recv hp hX he hc hwg fun h j hw _ => hF h hw.1 j
    subst hrv
    have hx := el_disp hp hw hs
    have hsel : subSel P L g r s' = some r := by
      cases r <;> simp only [ElWarp] at hw <;> simp [subSel, subOk, hw]
    rw [enterTable_some (i := .inl r) (by simp [selectRole, hx, hsel])]
    cases r <;> simp only [ElWarp] at hw <;>
      simp [PostE, AtEl] <;> rfl
  | _ => simp [Wg1.succ] at hs

/-- A lane of warpgroup 0 or 2 is no lane of an electing warp. -/
private theorem wg_ne {r : SubEntry} (hw : ElWarp L g r) {w : Nat} (hwg : wgOf L g = w)
    (h1 : w ≠ 1) : False := by
  simp only [wgOf] at hwg
  cases r <;> simp only [ElWarp, warpOf] at hw <;> omega

/-- **The states of a lane of an electing warp**: a startup state before its hand-over, a head
state, a state after the election, or the role's first state at the election site, at time
`elTime r`, whose event (no undefined behaviour) is at the election's pc. -/
theorem pre_cls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hg : g < L.threads) {r : SubEntry} (hw : ElWarp L g r) {i : Nat}
    {σ : (thread P L g).D} (hσ : threadStateAt P L X g i = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ startupEnter P L g d = none) ∨
      (∃ s n, σ = (.inr ⟨.inl .wg1, .inl s⟩, n)) ∨ PostE r σ ∨
      (time P L g σ = elTime r ∧ ∀ f, (X.tr g)[i]? = some f → (∀ fl, f.kind ≠ .ub fl) →
        f.pc = elPc r) := by
  have hJ := (follow_iff.mp hFw g hg i).2 σ hσ
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨e | e, d⟩
  · exact .inl ⟨d, n, rfl, glue_gate hσ⟩
  · cases e with
    | wg0 => obtain ⟨-, -, -, h⟩ := hJ; exact (wg_ne hw h (by decide)).elim
    | dequant => obtain ⟨-, -, -, h⟩ := hJ; exact (wg_ne hw h (by decide)).elim
    | wg1 =>
      rcases d with s | ⟨j | j, d⟩
      · exact .inr (.inl ⟨s, n, rfl⟩)
      · obtain ⟨-, hW, -, -⟩ := hJ
        have hev : ∀ f, (X.tr g)[i]? = some f → (∀ fl, f.kind ≠ .ub fl) →
            (table P L).Ev g (.inr ⟨.inl .wg1, .inr ⟨.inl j, d⟩⟩, n) f := fun f hf hu =>
          ev_of_state hp hX hf hσ ((follow_iff.mp hFw g hg i).2 _ hσ) hu
        cases j with
        | idle => exact .inr (.inr (.inl trivial))
        | index =>
          obtain ⟨-, hsub, -⟩ := hW
          simp only [subOk, beq_iff_eq] at hsub
          cases r <;> simp only [ElWarp] at hw <;> omega
        | mma =>
          obtain ⟨-, hsub, -⟩ := hW
          simp only [subOk, beq_iff_eq] at hsub
          cases r <;> simp only [ElWarp] at hw <;> try omega
          by_cases hA : d.site = .elect
          · refine .inr (.inr (.inr ⟨?_, fun f hf hu => ?_⟩))
            · simp [time, fragTime, wg1Time, mmaTime, Mma.time, Mma.place, hA, Mma.Site.inLoop,
                Mma.Site.ord, elTime]
            · have h1 := (hev f hf hu).1
              simp only [hA, Mma.Site.pc] at h1
              exact h1
          · exact .inr (.inr (.inl ⟨rfl, hA⟩))
        | tma =>
          obtain ⟨-, hsub, -⟩ := hW
          simp only [subOk, beq_iff_eq] at hsub
          cases r <;> simp only [ElWarp] at hw <;> try omega
          by_cases hA : d.site = .elect
          · refine .inr (.inr (.inr ⟨?_, fun f hf hu => ?_⟩))
            · simp [time, fragTime, wg1Time, tmaTime, Tma.time, Tma.place, hA, Tma.Site.inLoop,
                Tma.Site.ord, elTime]
            · have h1 := (hev f hf hu).1
              simp only [hA, Tma.Site.pc] at h1
              exact h1
          · exact .inr (.inr (.inl ⟨rfl, hA⟩))
      · exact hJ.2.1.elim
  · exact hJ.elim

/-- **A step into a state after the election** is from one, or is the election. -/
theorem pre_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hg : g < L.threads) {r : SubEntry}
    (hw : ElWarp L g r) {i : Nat} {σ σ' : (thread P L g).D} {f : Event}
    (hσ : threadStateAt P L X g i = some (some σ)) (hf : (X.tr g)[i]? = some f)
    (hn : (thread P L g).next σ f = some (some σ')) (hP : PostE r σ') :
    PostE r σ ∨ f.pc = elPc r := by
  have he : X.get (g, i) = some f := hf
  have hu : ∀ fl, f.kind ≠ .ub fl := fun fl h => hnu ⟨(g, i), f.pc, fl, by rw [he, ← h]⟩
  rcases pre_cls hp hX hFw hg hw hσ with ⟨d, n, rfl, -⟩ | ⟨s, n, rfl⟩ | h | ⟨-, h⟩
  · exact absurd hP (start_post hn)
  · exact absurd hP (head_post hp hX hFw hw hσ he hu hn)
  · exact .inl h
  · exact .inr (h f hf hu)

/-- **A state after the election follows an event at the election's pc.** -/
theorem pre_hist (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hg : g < L.threads) {r : SubEntry}
    (hw : ElWarp L g r) :
    ∀ i (σ : (thread P L g).D), threadStateAt P L X g i = some (some σ) →
      PostE r σ → ∃ j < i, ∃ e, X.get (g, j) = some e ∧ e.pc = elPc r := by
  intro i
  induction i with
  | zero =>
    intro σ hσ hP
    rw [threadState_zero, thread_init] at hσ
    obtain rfl := Option.some.inj (Option.some.inj hσ)
    simp [PostE] at hP
  | succ k ih =>
    intro σ hσ hP
    rcases hk : (X.tr g)[k]? with _ | e
    · have hlen : (X.tr g).length ≤ k := List.getElem?_eq_none_iff.mp hk
      have h' : threadStateAt P L X g (k + 1) = threadStateAt P L X g k := by
        unfold threadStateAt V5.Frame.stateAt
        rw [List.take_of_length_le hlen, List.take_of_length_le (by omega)]
      obtain ⟨j, hj, hw'⟩ := ih σ (h' ▸ hσ) hP
      exact ⟨j, by omega, hw'⟩
    · rw [threadState_succ (P := P) (L := L) hk] at hσ
      obtain ⟨τ, hτ, hn⟩ := Option.bind_eq_some_iff.mp hσ
      rcases τ with _ | σ0
      · cases hn
      rcases pre_step hp hX hFw hnu hg hw hτ hk hn hP with h | h
      · obtain ⟨j, hj, hw'⟩ := ih σ0 hτ h
        exact ⟨j, by omega, hw'⟩
      · exact ⟨k, by omega, e, hk, h⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The collectives of warps 8-11

`dqCls`: the `CollCls` of the lanes of warpgroup 2: two collectives, the startup's shuffles at
pcs 6 and 9, then warpgroup 2's code, which has none. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {x : Nat}

/-- The lanes of warps 8-11. -/
@[expose]
def DqLane (L : Launch) (y : Nat) : Prop := y < L.threads ∧ 8 ≤ warpOf L y ∧ warpOf L y < 12

/-- **A state of a lane of warps 8-11** is a startup state before its hand-over or a
warpgroup-2 state. -/
theorem dq_state (hFw : Follow P L X) (hx : x < L.threads)
    (hw : 8 ≤ warpOf L x ∧ warpOf L x < 12) {k : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ)) :
    (∃ d n, σ = (.inl d, n) ∧ Startup.RefW L x d (n .shfl) ∧ Startup.exitOf d = none) ∨
      ∃ d n, σ = (.inr ⟨.inl .dequant, d⟩, n) := by
  have hJ := (follow_iff.mp hFw x hx k).2 σ hσ
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨e | r, d⟩
  · obtain ⟨-, hW, -⟩ := hJ
    exact .inl ⟨d, n, rfl, hW, by simpa [startupEnter] using glue_gate hσ⟩
  · cases e with
    | dequant => exact .inr ⟨d, n, rfl⟩
    | wg0 | wg1 =>
      obtain ⟨-, -, -, h⟩ := hJ
      simp only [Entry.wg, wgOf, tidOf] at h
      simp only [warpOf, tidOf] at hw
      omega
  · exact hJ.elim

/-- A warpgroup-2 state is past every collective pc. -/
theorem dq_pc_ge (d : (frag P L x .dequant).D) (n : Cls → Nat) :
    2606 ≤ (thread P L x).pc (.inr ⟨.inl .dequant, d⟩, n) := by
  change 2606 ≤ (d : Dequant.Control.D).site.pc
  rcases dequant_pc (d : Dequant.Control.D).site with h | ⟨-, h⟩
  · exact h.1
  · omega

theorem ncT_dq (hw : 8 ≤ warpOf L x ∧ warpOf L x < 12) (d : (frag P L x .dequant).D)
    (n : Cls → Nat) : ncT P L x (.inr ⟨.inl .dequant, d⟩, n) = 2 := by
  have := dq_pc_ge (P := P) (L := L) (x := x) d n
  unfold ncT
  rw [ncW_dq hw.1 hw.2]
  simp only [show 6 < (thread P L x).pc (.inr ⟨.inl .dequant, d⟩, n) by omega,
    show 9 < (thread P L x).pc (.inr ⟨.inl .dequant, d⟩, n) by omega, ite_true]

theorem dq_noColl (d : (frag P L x .dequant).D) (n : Cls → Nat) :
    (thread P L x).pc (.inr ⟨.inl .dequant, d⟩, n) ∉ collPcs := fun h => by
  have := collPcs_lt _ h
  have := dq_pc_ge (P := P) (L := L) (x := x) d n
  omega

/-- **A step of a lane of warps 8-11 keeps the pc count.** -/
theorem dq_step (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads)
    (hw : 8 ≤ warpOf L x ∧ warpOf L x < 12) {k : Nat} {σ σ' : (thread P L x).D} {e : Event}
    (he : X.get (x, k) = some e) (hσ : threadStateAt P L X x k = some (some σ))
    (hn : (thread P L x).next σ e = some (some σ')) :
    ncT P L x σ' = ncT P L x σ + if (thread P L x).pc σ ∈ collPcs then 1 else 0 := by
  rcases dq_state hFw hx hw hσ with ⟨d, n, rfl, -, -⟩ | ⟨d, n, rfl⟩
  · exact startup_nc_step hp hX hFw hub hx he hσ hn
  · rw [next_frag] at hn
    cases hs : (frag P L x .dequant).next d e with
    | none => rw [hs] at hn; cases hn
    | some o =>
      cases o with
      | none => rw [hs] at hn; cases hn
      | some d' =>
        rw [hs] at hn
        simp only [Option.map_some, Option.some.injEq] at hn
        subst hn
        rw [ncT_dq hw, ncT_dq hw]
        have hc := dq_noColl (P := P) (L := L) (x := x) d n
        rw [ite_eq_right hc, Nat.add_zero]

/-- **The pc of a collective state of warps 8-11 is one of the list**: a startup shuffle. -/
theorem dq_reach (hFw : Follow P L X) (hx : x < L.threads)
    (hw : 8 ≤ warpOf L x ∧ warpOf L x < 12) {k : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ))
    (hc : (thread P L x).pc σ ∈ collPcs) : (thread P L x).pc σ ∈ ([6, 9] : List Nat) := by
  rcases dq_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨d, n, rfl⟩
  · rw [pc_startup] at hc ⊢
    rcases startup_coll_site hW hc with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [hj]; fin_cases j <;> simp [Startup.Site.pc]
    · exfalso
      obtain ⟨site, x1, x2⟩ := d
      simp only at hj
      subst hj
      obtain ⟨-, -, -, this⟩ := hW
      simp only [warpOf, tidOf] at this hw
      omega
  · exact absurd hc (dq_noColl d n)

/-- **A state of warps 8-11 is at a collective exactly when its pc is the list's entry at its
count.** -/
theorem dq_at (hFw : Follow P L X) (hx : x < L.threads)
    (hw : 8 ≤ warpOf L x ∧ warpOf L x < 12) {k : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ)) :
    CollAt P L x σ ↔ ([6, 9] : List Nat)[ncT P L x σ]? = some ((thread P L x).pc σ) := by
  rw [collAt_iff]
  unfold ncT
  rw [← collList_dq hw.1 hw.2, getElem_ncW_coll, collList_dq hw.1 hw.2]
  refine ⟨dq_reach hFw hx hw hσ, fun h => ?_⟩
  generalize (thread P L x).pc σ = p at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

theorem dq_time_at (hFw : Follow P L X) (hx : x < L.threads)
    (hw : 8 ≤ warpOf L x ∧ warpOf L x < 12) {k : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ)) (hc : CollAt P L x σ) :
    time P L x σ = (([6, 9] : List Nat)[ncT P L x σ]?).getD 0 + 2 := by
  rcases dq_state hFw hx hw hσ with ⟨d, n, rfl, hW, -⟩ | ⟨d, n, rfl⟩
  · have hc' := collAt_iff.mp hc
    rw [pc_startup] at hc'
    obtain ⟨j, hj⟩ := sh_site (by simp only [warpOf, tidOf] at hw ⊢; omega) hW hc'
    show Startup.time d = _
    rw [Startup.time_of_ne (by rw [hj]; simp)]
    unfold ncT
    rw [pc_startup, hj]
    fin_cases j <;> simp [Startup.Site.pc, ncW_six, ncW_nine]
  · exact absurd (collAt_iff.mp hc) (dq_noColl d n)

theorem dq_time_lt (hFw : Follow P L X) (hx : x < L.threads)
    (hw : 8 ≤ warpOf L x ∧ warpOf L x < 12) {k : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ)) (hc : ¬ CollAt P L x σ) {n : Nat}
    (hn : (([6, 9] : List Nat)[n]?).isSome = true) (hle : ncT P L x σ ≤ n) :
    time P L x σ < (([6, 9] : List Nat)[n]?).getD 0 + 2 := by
  have hn2 : n < 2 := by
    by_contra h
    have : ([6, 9] : List Nat)[n]? = none := List.getElem?_eq_none (by simp; omega)
    simp [this] at hn
  rcases dq_state hFw hx hw hσ with ⟨d, n0, rfl, hW, -⟩ | ⟨d, n0, rfl⟩
  · have hc' : (thread P L x).pc (.inl d, n0) ∉ collPcs := fun h => hc (collAt_iff.mpr h)
    have h6 : (thread P L x).pc (.inl d, n0) ≠ 6 := fun h => hc' (h ▸ by decide)
    have h9 : (thread P L x).pc (.inl d, n0) ≠ 9 := fun h => hc' (h ▸ by decide)
    have ht : time P L x (.inl d, n0) ≤ d.site.pc + 2 := Startup.time_le d
    rw [pc_startup] at h6 h9
    unfold ncT at hle
    rw [ncW_dq hw.1 hw.2, pc_startup] at hle
    interval_cases n <;> simp <;> split_ifs at hle <;> omega
  · rw [ncT_dq hw] at hle
    omega

theorem dq_exit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hw : 8 ≤ warpOf L x ∧ warpOf L x < 12) {k pc : Nat} {σ : (thread P L x).D}
    (hσ : threadStateAt P L X x k = some (some σ))
    (he : X.get (x, k) = some ⟨pc, .exit⟩) {n : Nat}
    (hn : (([6, 9] : List Nat)[n]?).isSome = true) : n < ncT P L x σ := by
  have hn2 : n < 2 := by
    by_contra h
    have : ([6, 9] : List Nat)[n]? = none := List.getElem?_eq_none (by simp; omega)
    simp [this] at hn
  have hpc := thread_event_pc hp hX he hσ
    (fun f h => by cases h)
  have h3 := exit_event_pc hX he
  unfold ncT
  rw [← hpc, h3, ncW_dq hw.1 hw.2]
  simp only [show 6 < 3611 by omega, show 9 < 3611 by omega, ite_true]
  omega

/-- A blocking event of warpgroup 2 is at its `setmaxnreg` or its barrier. -/
theorem dq_blocking_site {d : Dequant.Control.D} {e : Event} (hev : Dequant.Ev L x d e)
    (hb : ¬ V5.Progress.Unblocking e.kind) : d.site = .smr ∨ d.site = .bar := by
  obtain ⟨-, hk⟩ := hev
  cases h : d.site <;> simp only [Dequant.EvK, h] at hk
  · exact .inl rfl
  all_goals try exact .inr rfl
  all_goals exfalso
  all_goals first
    | (rcases hk with ⟨a, bs, hk⟩ | ⟨f, hk⟩ <;> rw [hk] at hb <;>
        simp [V5.Progress.Unblocking] at hb)
    | (rcases hk with ⟨a, bs, hk, -⟩ | ⟨f, hk⟩ <;> rw [hk] at hb <;>
        simp [V5.Progress.Unblocking] at hb)
    | (rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩ <;> rw [hk] at hb <;>
        simp [V5.Progress.Unblocking] at hb)
    | (rw [hk] at hb; simp [V5.Progress.Unblocking] at hb)

/-- **After a blocking event of a lane of warps 8-11** the machine runs on, at no collective. -/
theorem dq_last (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hub : ¬ HasUb X) (hx : x < L.threads)
    (hw : 8 ≤ warpOf L x ∧ warpOf L x < 12) {k : Nat} {σ : (thread P L x).D} {e : Event}
    (he : X.get (x, k) = some e) (hσ : threadStateAt P L X x k = some (some σ))
    (hb : ¬ V5.Progress.Unblocking e.kind) :
    (thread P L x).next σ e ≠ none ∧ ∀ σ', (thread P L x).next σ e = some (some σ') →
      ¬ CollAt P L x σ' := by
  rcases dq_state hFw hx hw hσ with ⟨d, n, rfl, -, -⟩ | ⟨d, n, rfl⟩
  · obtain ⟨h1, h2⟩ := startup_last hp hX hFw hub he hσ hb
    exact ⟨h1, fun σ' h hc => h2 σ' h (collAt_iff.mp hc)⟩
  · have hne : ∀ f, e.kind ≠ .ub f := fun f hf => hub ⟨(x, k), e.pc, f, by
      rw [he]; obtain ⟨pc, kd⟩ := e; simp only at hf; rw [hf]⟩
    obtain ⟨σ0, hσ0, -, -, hev⟩ := ev_state hp hX hFw he hne
    rw [hσ] at hσ0
    obtain rfl := Option.some.inj (Option.some.inj hσ0)
    have hev' : Dequant.Ev L x d e := hev
    refine ⟨?_, fun σ' hn hc => ?_⟩
    · rw [next_frag]
      rcases dq_blocking_site hev' hb with hs | hs <;>
        simp [frag, siteTable, SiteFacts.next, warpgroupSite, Dequant.Control.sites,
          Dequant.Control.succ, hs]
    · rw [next_frag] at hn
      cases hs : (frag P L x .dequant).next d e with
      | none => rw [hs] at hn; cases hn
      | some o =>
        cases o with
        | none => rw [hs] at hn; cases hn
        | some d' =>
          rw [hs] at hn
          simp only [Option.map_some, Option.some.injEq] at hn
          subst hn
          exact dq_noColl d' _ (collAt_iff.mp hc)

/-- **The collectives of the lanes of warps 8-11.** -/
@[expose]
def dqCls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
    (hub : ¬ HasUb X) : CollCls P L X (DqLane L) (collS P L) where
  cn n := ([6, 9] : List Nat)[n]?
  slot n := (([6, 9] : List Nat)[n]?).getD 0 + 2
  nc := ncT P L
  count := fun {y k σ} hA hσ =>
    ncT_count hp hX hub (x := y) (fun {_ _ _ _} he hσ' hn =>
      dq_step hp hX hFw hub hA.1 hA.2 he hσ' hn) k σ hσ
  at_ := fun {y k σ} hA hσ => dq_at hFw hA.1 hA.2 hσ
  isP := fun hA hσ he hc => coll_isP hp hX hσ he hc
  slot_mono := fun {a b} hab hb => by
    have : b < 2 := by
      by_contra h
      have : ([6, 9] : List Nat)[b]? = none := List.getElem?_eq_none (by simp; omega)
      simp [this] at hb
    interval_cases b
    · omega
    · interval_cases a
      simp
  time_at := fun hA hσ hc => dq_time_at hFw hA.1 hA.2 hσ hc
  time_lt := fun hA hσ hc n hn hle => dq_time_lt hFw hA.1 hA.2 hσ hc hn hle
  static := fun {y z k k' σ σ'} hA hB hσ hσ' hc hc' hn => by
    have h1 := (dq_at hFw hA.1 hA.2 hσ).mp hc
    have h2 := (dq_at hFw hB.1 hB.2 hσ').mp hc'
    have hn' : ncT P L y σ = ncT P L z σ' := hn
    rw [hn', h2] at h1
    have := Option.some.inj h1
    show pcShape _ = pcShape _
    rw [this]
  exit := fun {y k pc σ} hA hσ he n hn => dq_exit hp hX hA.2 hσ he hn
  last := fun {y k σ e} hA he hσ hb =>
    ⟨(dq_last hp hX hFw hub hA.1 hA.2 he hσ hb).1,
      fun σ' h => .inl ((dq_last hp hX hFw hub hA.1 hA.2 he hσ hb).2 σ' h)⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # Barrier 12 of warps 4–11 on the time table

The phase of a state (`ph`, `Common/Bar12Ph.lean`): `1` at a role's closing `barrier.sync 12`
(the MMA and TMA lanes' `outBar`, the index warp's, warpgroup 2's and the idle code's `bar`), `2`
after it (the exit, the idle code's `ret`), `0` elsewhere. For a lane of warps 4–11:

* `ph_time`, `ph_ev` (`Common/Bar12Ph.lean`): a state of phase `0` is before `endSlot`, of phase
  `1` at it, of phase `2` after it; a barrier-12 event is fired at phase `1`, an `exit` at `2`;
* `ph_step`: a step from phase `0` stays at most at phase `1` (the early returns of a CTA beyond
  the batch do not happen), from phase `1` or `2` it reaches phase `2`;
* `ph_cnt`: so a prefix has no barrier-12 event and its state is of phase at most `1`, or it has
  one and its state is of phase `2`.

Hence `bar12_at`: a barrier-12 event is at `endSlot` with none before it, and `bar12_lag`: a lane
without a barrier-12 event has not exited and is no later than `endSlot`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-! ### The phase along a step -/

theorem idle_first (hp : Pre P L m) : idleFirst P L g ≠ .ret := by
  unfold idleFirst idleAfterA
  simp only [batch_in hp g, Bool.false_eq_true, ite_false]
  split_ifs <;> simp

/-- The head's entry into a sub-role (or its own state) is of phase at most `1`. -/
theorem head_enter_ph (hp : Pre P L m) (s : Wg1.Site) (n : Cls → Nat) :
    ph P L g (.inr ⟨.inl .wg1, enterTable (wg1HeadCode P L g)
      (wg1PartTable P L g)
      (selectRole (wg1Enter P L g) (subSel P L g)) s⟩, n) ≤ 1 := by
  unfold enterTable V5.SiteMachine.enter
  split
  · next x _ =>
    rcases x with j | r
    · cases j with
      | mma => simp [ph, fragPh, wg1Ph, subPh, mmaPh, Mma.init]
      | tma => simp [ph, fragPh, wg1Ph, subPh, tmaPh, Tma.init]
      | index =>
        have h := ix_first (P := P) (L := L) (g := g) hp
        show ixPh (Index.ofC (ixFirst P L g)).site ≤ 1
        unfold ixPh
        split <;> simp_all
      | idle =>
        have h := idle_first (P := P) (L := L) (g := g) hp
        show idlePh (idleFirst P L g) ≤ 1
        unfold idlePh
        split <;> simp_all
    · simp [ph, fragPh, wg1Ph]
  · simp [ph, fragPh, wg1Ph]

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **The phase along a step**: from `0` at most `1`, from `1` or `2` exactly `2`. -/
theorem ph_step (hp : Pre P L m) {σ σ' : (thread P L g).D} {e : Event}
    (hn : (thread P L g).next σ e = some (some σ')) :
    (ph P L g σ = 0 → ph P L g σ' ≤ 1) ∧ (1 ≤ ph P L g σ → ph P L g σ' = 2) := by
  obtain ⟨s, n⟩ := σ
  rcases s with d | ⟨i | r, d⟩
  · rw [next_startup] at hn
    obtain ⟨d', -, rfl⟩ := map_some hn
    refine ⟨fun _ => ?_, fun h => by simp [ph] at h⟩
    unfold enterTable V5.SiteMachine.enter
    split
    · next x _ => rcases x with i | r <;> [cases i; skip] <;> simp [ph, fragPh, wg1Ph,
          V5.SiteMachine.enter,
        selectRole, wg1Enter, Wg1.exitOf, deqPh]
    · simp [ph]
  · cases i with
    | wg0 =>
      rw [next_frag] at hn
      obtain ⟨d', -, rfl⟩ := map_some hn
      simp [ph, fragPh]
    | dequant =>
      rw [next_frag] at hn
      obtain ⟨d', hs, rfl⟩ := map_some hn
      have hs' : Dequant.Control.succ P L g d e = some (some d') := hs
      show (deqPh d.site = 0 → deqPh d'.site ≤ 1) ∧ (1 ≤ deqPh d.site → deqPh d'.site = 2)
      refine ⟨fun h0 => ?_, fun h1 => ?_⟩
      · have hb : d.site ≠ .bar := fun h => by simp [deqPh, h] at h0
        have hx : d.site ≠ .exit := fun h => by simp [deqPh, h] at h0
        have := deq_noExit hp hs' hb hx
        unfold deqPh; split <;> simp_all
      · obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
        cases site <;> simp [deqPh] at h1 <;> simp [Dequant.Control.succ] at hs' <;>
          subst hs' <;> rfl
    | wg1 =>
      rcases d with s | ⟨j | r, d⟩
      · rw [next_head] at hn
        obtain ⟨s', -, rfl⟩ := map_some hn
        exact ⟨fun _ => head_enter_ph hp s' _, fun h => by simp [ph, fragPh, wg1Ph] at h⟩
      · rw [next_sub] at hn
        obtain ⟨d', hs, rfl⟩ := map_some hn
        cases j with
        | mma =>
          have hs' : Mma.succ P L g d e = some (some d') := hs
          cases hb : subBack P L g .mma d' with
          | some p =>
            have hp' : p = .idle := by
              simp only [subBack] at hb
              split at hb
              · split_ifs at hb; exact (Option.some.inj hb).symm
              · cases hb
            have hl : ∃ i, d'.site = .leave i := by
              simp only [subBack] at hb
              split at hb
              · rename_i i hi; exact ⟨i, hi⟩
              · cases hb
            simp only [V5.SiteMachine.backEnter, hb]
            refine ⟨fun _ => head_enter_ph hp p _, fun h1 => ?_⟩
            obtain ⟨i, hi⟩ := hl
            obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
            cases site <;> simp [ph, fragPh, wg1Ph, subPh, mmaPh] at h1 <;>
              simp [Mma.succ] at hs' <;> subst hs' <;> simp at hi
          | none =>
            simp only [V5.SiteMachine.backEnter, hb]
            show (mmaPh d.site = 0 → mmaPh d'.site ≤ 1) ∧ (1 ≤ mmaPh d.site → mmaPh d'.site = 2)
            refine ⟨fun h0 => ?_, fun h1 => ?_⟩
            · have hb : d.site ≠ .outBar := fun h => by simp [mmaPh, h] at h0
              have hx : d.site ≠ .exit := fun h => by simp [mmaPh, h] at h0
              have := mma_noExit hp hs' hb hx
              unfold mmaPh; split <;> simp_all
            · obtain ⟨site, l0, l1, neg, cnt, pha, par⟩ := d
              cases site <;> simp [mmaPh] at h1 <;> simp [Mma.succ] at hs' <;> subst hs' <;> rfl
        | tma =>
          have hs' : Tma.succ P L g d e = some (some d') := hs
          cases hb : subBack P L g .tma d' with
          | some p =>
            have hl : ∃ i, d'.site = .leave i := by
              simp only [subBack] at hb
              split at hb
              · rename_i i hi; exact ⟨i, hi⟩
              · cases hb
            simp only [V5.SiteMachine.backEnter, hb]
            refine ⟨fun _ => head_enter_ph hp p _, fun h1 => ?_⟩
            obtain ⟨i, hi⟩ := hl
            obtain ⟨site, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
            cases site <;> simp [ph, fragPh, wg1Ph, subPh, tmaPh] at h1 <;>
              simp [Tma.succ] at hs' <;> subst hs' <;> simp at hi
          | none =>
            simp only [V5.SiteMachine.backEnter, hb]
            show (tmaPh d.site = 0 → tmaPh d'.site ≤ 1) ∧ (1 ≤ tmaPh d.site → tmaPh d'.site = 2)
            refine ⟨fun h0 => ?_, fun h1 => ?_⟩
            · have hb : d.site ≠ .outBar := fun h => by simp [tmaPh, h] at h0
              have hx : d.site ≠ .exit := fun h => by simp [tmaPh, h] at h0
              have := tma_noExit hp hs' hb hx
              unfold tmaPh; split <;> simp_all
            · obtain ⟨site, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩ := d
              cases site <;> simp [tmaPh] at h1 <;> simp [Tma.succ] at hs' <;> subst hs' <;> rfl
        | index =>
          have hs' : Index.succ P L g d e = some (some d') := hs
          simp only [V5.SiteMachine.backEnter, subBack]
          show (ixPh d.site = 0 → ixPh d'.site ≤ 1) ∧ (1 ≤ ixPh d.site → ixPh d'.site = 2)
          refine ⟨fun h0 => ?_, fun h1 => ?_⟩
          · have hb : d.site ≠ .bar := fun h => by simp [ixPh, h] at h0
            have hx : d.site ≠ .exit := fun h => by simp [ixPh, h] at h0
            have := ix_noExit hs' hb hx
            unfold ixPh; split <;> simp_all
          · obtain ⟨site, el, ac, c⟩ := d
            cases site <;> simp [ixPh] at h1 <;> simp [Index.succ] at hs' <;> subst hs' <;> rfl
        | idle =>
          have hs' : Wg1.isucc P d e = some (some d') := hs
          simp only [V5.SiteMachine.backEnter, subBack]
          show (idlePh d = 0 → idlePh d' ≤ 1) ∧ (1 ≤ idlePh d → idlePh d' = 2)
          cases d <;> simp only [Wg1.isucc, Wg1.idleNext, Wg1.afterNc] at hs' <;>
            (repeat' split at hs') <;>
            simp only [Option.some.injEq, reduceCtorEq] at hs' <;> subst hs' <;>
            simp [idlePh, idleAfterA] <;> split_ifs <;> simp
      · rw [next_frag] at hn
        simp [frag, siteTable, SiteFacts.next, warpgroupSite, wg1Parts, stubSite] at hn
  · simp [thread] at hn

/-! ### Along the trace -/

theorem barId12_kind {e : Event} (h : Execution.isBarId 12 e = true) :
    ∃ c md, e.kind = .bar 12 c md := by
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar id c md =>
    simp only [Execution.isBarId, beq_iff_eq] at h
    subst h
    exact ⟨c, md, rfl⟩
  | _ => simp [Execution.isBarId] at h

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X) (hw : 4 ≤ warp L g)
include hp hX hFw hnu hw

/-- **A prefix has no barrier-12 event and a state of phase at most `1`, or one and a state of
phase `2`.** -/
theorem ph_cnt : ∀ i, i ≤ (X.tr g).length → ∀ σ, threadStateAt P L X g i = some (some σ) →
    (((X.tr g).take i).countP (Execution.isBarId 12) = 0 ∧ ph P L g σ ≤ 1) ∨
      (0 < ((X.tr g).take i).countP (Execution.isBarId 12) ∧ ph P L g σ = 2) := by
  intro i
  induction i with
  | zero =>
    intro _ σ h
    rw [threadState_zero] at h
    cases h
    left
    simp [ph, V5.SiteMachine.enter, selectRole, startupEnter, Startup.exitOf]
  | succ i ih =>
    intro hl σ' h
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[i]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨σ, hσ, hn⟩ := prev_state he h
    obtain ⟨σ0, hσ0, hJ, hi, hev, -⟩ := ev_at hp hX hFw he (noUb_kind hnu he)
    rw [hσ] at hσ0
    cases hσ0
    have hc : ((X.tr g).take (i + 1)).countP (Execution.isBarId 12) =
        ((X.tr g).take i).countP (Execution.isBarId 12) +
          if Execution.isBarId 12 e = true then 1 else 0 := by
      rw [List.take_add_one, he, Option.toList_some, List.countP_append]
      split_ifs with hb <;> simp [hb]
    obtain ⟨hE1, hE2⟩ := ph_ev hw hJ hi hev
    obtain ⟨hS0, hS1⟩ := ph_step hp hn
    rw [hc]
    rcases ih (by omega) σ hσ with ⟨h0, hph⟩ | ⟨h0, hph⟩
    · by_cases hb : Execution.isBarId 12 e = true
      · obtain ⟨c, md, hk⟩ := barId12_kind hb
        have h1 : ph P L g σ = 1 := by
          rcases hE1 (.inr ⟨c, md, hk⟩) with ⟨-, hx⟩ | h
          · rw [hk] at hx; cases hx
          · exact h
        exact .inr ⟨by simp [hb], hS1 (by omega)⟩
      · have h1 : ph P L g σ = 0 := by
          by_contra hne
          have := hE2 (by omega)
          simp [Execution.isBarId, this] at hb
        exact .inl ⟨by simp [hb, h0], hS0 h1⟩
    · exact .inr ⟨by omega, hS1 (by omega)⟩

/-- **A barrier-12 event of a lane of warps 4–11** is at `endSlot`, with none before it. -/
theorem bar12_at {j pc : Nat} {c : Option Nat} {md : BarMode} {σ : (thread P L g).D}
    (he : X.get (g, j) = some ⟨pc, .bar 12 c md⟩)
    (hσ : threadStateAt P L X g j = some (some σ)) :
    time P L g σ = endSlot ∧ ((X.tr g).take j).countP (Execution.isBarId 12) = 0 := by
  obtain ⟨σ0, hσ0, hJ, hi, hev, -⟩ := ev_at hp hX hFw he (noUb_kind hnu he)
  rw [hσ] at hσ0
  cases hσ0
  have h1 : ph P L g σ = 1 := by
    rcases (ph_ev hw hJ hi hev).1 (.inr ⟨c, md, rfl⟩) with ⟨-, hx⟩ | h
    · cases hx
    · exact h
  have hjl : j ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  refine ⟨(ph_time hnu hw hσ hJ).2.1 h1, ?_⟩
  rcases ph_cnt hp hX hFw hnu hw j hjl σ hσ with ⟨h0, -⟩ | ⟨-, h2⟩
  · exact h0
  · omega

/-- **After a barrier-12 event of a lane of warps 4–11** the state is later. -/
theorem bar12_after (hg : g < L.threads) {j pc : Nat} {c : Option Nat} {md : BarMode}
    {σ σ' : (thread P L g).D}
    (he : X.get (g, j) = some ⟨pc, .bar 12 c md⟩)
    (hσ : threadStateAt P L X g j = some (some σ))
    (hσ' : threadStateAt P L X g (j + 1) = some (some σ')) :
    time P L g σ < time P L g σ' := by
  obtain ⟨σ0, hσ0, hJ, hi, hev, -⟩ := ev_at hp hX hFw he (noUb_kind hnu he)
  rw [hσ] at hσ0
  cases hσ0
  have h1 : ph P L g σ = 1 := by
    rcases (ph_ev hw hJ hi hev).1 (.inr ⟨c, md, rfl⟩) with ⟨-, hx⟩ | h
    · cases hx
    · exact h
  obtain ⟨σm, hσm, hn⟩ := prev_state he hσ'
  rw [hσ] at hσm
  cases hσm
  have h2 := (ph_step hp hn).2 (by rw [h1])
  have hJ' := (follow_iff.mp hFw g hg (j + 1)).2 σ' hσ'
  have := (ph_time hnu hw hσ' hJ').2.2 h2
  rw [(ph_time hnu hw hσ hJ).2.1 h1]
  exact this

/-- **A lane of warps 4–11 without a barrier-12 event** has not exited and is no later than
`endSlot`. -/
theorem bar12_lag (hg : g < L.threads) (h0 : (X.tr g).countP (Execution.isBarId 12) = 0) :
    (∀ k pc, X.get (g, k) ≠ some ⟨pc, .exit⟩) ∧
      V5.Progress.threadTime (timed P L) X g ≤ endSlot := by
  have hle : ∀ i, ((X.tr g).take i).countP (Execution.isBarId 12) = 0 := fun i => by
    have := (List.take_sublist i (X.tr g)).countP_le (p := Execution.isBarId 12)
    omega
  have hcnt := ph_cnt hp hX hFw hnu hw
  refine ⟨fun k pc hx => ?_, ?_⟩
  · obtain ⟨σ, hσ, hJ, hi, hev, -⟩ := ev_at hp hX hFw hx (noUb_kind hnu hx)
    have hkl : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp hx).1.le
    have h2 : ph P L g σ = 2 := by
      rcases (ph_ev hw hJ hi hev).1 (.inl rfl) with ⟨h, -⟩ | h
      · exact h
      · have := (ph_ev hw hJ hi hev).2 h
        cases this
    rcases hcnt k hkl σ hσ with ⟨-, h⟩ | ⟨h, -⟩
    · omega
    · rw [hle k] at h
      omega
  refine time_last (Q := fun t => t ≤ endSlot) (Nat.zero_le _) (fun σ hs => ?_)
    (fun σ f hs hf _ => ?_)
  · have hJ := (follow_iff.mp hFw g hg _).2 σ hs
    rcases hcnt _ (Nat.le_refl _) σ hs with ⟨-, h⟩ | ⟨h, -⟩
    · have ht := ph_time hnu hw hs hJ
      rcases Nat.lt_or_ge (ph P L g σ) 1 with h' | h'
      · have := ht.1 (by omega); omega
      · have := ht.2.1 (by omega); omega
    · rw [hle] at h
      omega
  · have hget : X.get (g, (X.tr g).length - 1) = some f := hf
    obtain ⟨σ0, hσ0, hJ, hi, hev, -⟩ := ev_at hp hX hFw hget (noUb_kind hnu hget)
    rw [hs] at hσ0
    cases hσ0
    have hfl : (X.tr g).length - 1 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hf).1
    rcases hcnt _ hfl.le σ hs with ⟨-, h⟩ | ⟨h, -⟩
    · have h0' : ph P L g σ = 0 := by
        by_contra hne
        have hk := (ph_ev hw hJ hi hev).2 (by omega)
        have hpos : 0 < (X.tr g).countP (Execution.isBarId 12) :=
          List.countP_pos_iff.mpr ⟨f, List.mem_of_getElem? hf, by
            obtain ⟨pc, kd⟩ := f
            simp only at hk
            subst hk
            rfl⟩
        omega
      have := (ph_time hnu hw hs hJ).1 h0'
      omega
    · rw [hle] at h
      omega

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
-- domain: consistent
public section

/-! # Progress at a warp-collective `tcgen05` event

A pending lane blocked at a warp-collective event some lane of its warp has not reached steps
(`tc_steps`, by `VProgress.tc_stepsU`). The time table's two facts are taken privately here:

* a collective event is of warps 0–3 (`tc_warp`, from the Tensor Memory rows: the MMA warp's
  events are not collective), and the lag is `w0_tcLag`;
* after a collective event the lane's state is later (`tc_after`): warpgroup 0's collectives
  raise its place (`Wg0.place_next`), the startup's allocation (time 92) is followed by the
  address store or the read (93, 94) and its relinquishment (98) by the CTA barrier (99). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X)
include hp hX hFw

omit hnu in
/-- A collective event is of warps 0–3. -/
theorem tc_warp (hg : g < L.threads) {j : Nat} {e : Event} (he : X.get (g, j) = some e)
    (hc : isTcColl e = true) : warp L g < 4 := by
  have hR := tmem_rows hp hX hFw
  obtain ⟨pc, kd⟩ := e
  obtain ⟨a, rfl⟩ := isTcColl_kind hc
  rcases hR.place hg he rfl with h | h | h | h | h | h | h
  · obtain ⟨hw, -⟩ := hR.startup hg he h rfl
    omega
  · exact h.1
  · exact (hR.wg1 hg he h rfl).elim
  · rcases hR.mma hg he h rfl with h1 | ⟨_, _, -, -, h1, -⟩ | ⟨_, h1, -⟩ | ⟨_, _, -, -, h1, -⟩ |
      ⟨_, _, _, -, -, h1, -⟩ <;> simp only [Kind.tc.injEq] at h1 <;> subst h1 <;>
      simp [isTcColl] at hc
  · exact (hR.tma hg he h rfl).elim
  · exact (hR.index hg he h rfl).elim
  · exact (hR.dequant hg he h rfl).elim

include hnu

/-- **After a collective event the lane's state is later**, or the lane has no state after it. -/
private theorem tc_after (hg : g < L.threads) {j : Nat} {e : Event} {σ : (thread P L g).D}
    (he : X.get (g, j) = some e) (hc : isTcColl e = true)
    (hσ : threadStateAt P L X g j = some (some σ)) :
    (∃ σ', threadStateAt P L X g (j + 1) = some (some σ') ∧
      time P L g σ < time P L g σ') ∨ threadStateAt P L X g (j + 1) = none := by
  rcases h1 : threadStateAt P L X g (j + 1) with _ | _ | σ'
  · exact .inr rfl
  · exact absurd h1 ((follow_iff.mp hFw g hg (j + 1)).1)
  refine .inl ⟨σ', rfl, ?_⟩
  have hub := noUb_kind hnu he
  obtain ⟨σm, hσm, hn⟩ := prev_state he h1
  rw [hσ] at hσm
  cases hσm
  obtain ⟨σ0, hσ0, -, -, hev, -⟩ := ev_at hp hX hFw he hub
  rw [hσ] at hσ0
  cases hσ0
  rcases w0_bst hFw hnu (tc_warp hp hX hFw hg he hc) hg hσ with ⟨d, n, rfl, hxd⟩ |
    ⟨d, n, rfl, hC, -, -⟩
  · have hx : ∀ r, d.site ≠ .enter r := fun r h => by simp [Startup.exitOf, h] at hxd
    have hev' : Startup.Ev L g d e := hev
    have hsite := Startup.ev_tmem hx hev'
    rw [← (Startup.ev_tc hx hev').1, hc] at hsite
    rw [next_startup] at hn
    obtain ⟨d1, hs1, rfl⟩ := map_some hn
    have hsite' := hsite.symm
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hsite'
    obtain ⟨site, x1, x2⟩ := d
    simp only at hsite'
    rcases hsite' with rfl | rfl <;> simp only [Startup.succ] at hs1 <;> (try split_ifs at hs1) <;>
      simp only [Option.some.injEq] at hs1 <;> subst hs1 <;>
      simp [V5.SiteMachine.enter, selectRole, startupEnter, Startup.exitOf, time, Startup.time,
        Startup.Site.pc]
  · rw [next_frag] at hn
    obtain ⟨d', hs, rfl⟩ := map_some hn
    have hs' : Proof.Wg0.Control.succ P L g (warpW L g) d e = some (some d') := hs
    obtain ⟨pc, kd⟩ := e
    obtain ⟨a, rfl⟩ := isTcColl_kind hc
    rcases Wg0.place_next hC hs' with ⟨-, hk⟩ | hlt
    · simp [Event.counts] at hk
    · rw [w0_time, w0_time]
      omega

end

/-- **A lane blocked at a warp-collective `tcgen05` event steps.** -/
theorem tc_steps (hp : Pre P L m) (hs : SafeGoal kernel Assumptions.all L m)
    (hmax : Maximal L kernel Assumptions.all m X) (hFw : Follow P L X) {g : Nat}
    (hpd : V5.Frame.Pending L X g) (hrel : ¬ Step.Released L X g) (hw : V5.Progress.TcWait L X g) :
    V5.Progress.Steps (timed P L) m X (.thread g) := by
  have hX := hmax.1
  have hnu := V5.Progress.safe_noUb (hs.2 X hX)
  rw [timed_eq]
  refine VProgress.tc_stepsU (M := ⟨threadSite P L, time P L⟩)
    (fun _ _ => threadSite_sound hp) hs (fun h k hh => (follow_site_iff.mp hFw h hh k).1)
    ?_ ?_ hmax hpd hrel hw
  · intro g h j k d hg hh hsw hk hd hle
    obtain ⟨⟨e, he, hc⟩, -⟩ := id hk
    have h' := w0_tcLag hp hX hFw hnu (tc_warp hp hX hFw hg he hc) hsw
      hd hk hle
    rw [timed_eq] at h'
    exact h'
  · intro g j k d hg hk hd
    obtain ⟨⟨e, he, hc⟩, -⟩ := hk
    exact tc_after hp hX hFw hnu hg he hc hd

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The collective `tcgen05` events of the lanes of a warp agree

The collective events are warps 0-3's (`tc_warp`). At its `k`-th collective a startup lane is at
the allocation (`k = 0`) or the relinquishment (`k = 1`), a warpgroup-0 lane at a collective site
`d`; two lanes of a warp at one `k`:

* `tc_uniform`: are at one pc with one static part. Startup lanes by `k`; a startup and a
  warpgroup-0 lane do not meet at one `k` (the warpgroup's count starts at the startup's two);
  warpgroup-0 lanes at one place (`w0_tcKey` both ways), hence one site (`Wg0.tc_place_inj`; the
  score loads' arm is the warp word's, `w0_sldArm`), whose event is the site's (`EvK`).
* `tc_unexited`: no lane of the warp exits with at most `k` collectives. The exit's state has the
  largest place (`Wg0.place_le`), so `w0_tcKey` puts `k + 1` collectives before it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g h : Nat}

/-- The static part of the collective event of a warpgroup-0 site. -/
private def siteStatic : Wg0.Site → TcKind
  | .sld _ k => .ld (400 + 32 * k.val) [] .s32x32b
  | .rld c | .old c => .ld (64 * c.val) [] .s32x32b
  | .rst c => .st (64 * c.val) [] .s32x32b
  | .rstw _ => .waitSt
  | .dealloc => .resource .one none (.dealloc 0 512)
  | _ => .waitLd

/-- **The static part of a collective event of warpgroup 0 is its site's.** -/
private theorem evK_static {d : Wg0.Control.D} {e : Event} {w : BitVec 64}
    (hd : Wg0.EvK P L g w d e) (hu : ∀ f, e.kind ≠ .ub f) (hc : isTcColl e = true)
    {ke : TcKind} (he : e.kind = .tc ke) : tcStatic ke = siteStatic d.site := by
  have htc : d.site.isTc = true := by rw [← Wg0.evK_tc hu hd]; exact hc
  obtain ⟨st, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩ := d
  simp only at htc ⊢
  cases st <;> simp only [Wg0.Site.isTc, Bool.false_eq_true] at htc <;>
    simp only [Wg0.EvK, Wg0.TcLdEv, Wg0.TcStEv, siteStatic] at hd ⊢
  all_goals first
    | (rcases hd with ⟨vals, hk⟩ | ⟨f, hk⟩
       · rw [hk] at he; simp only [Kind.tc.injEq] at he; subst he; rfl
       · exact absurd hk (hu f))
    | (rw [hd] at he; simp only [Kind.tc.injEq] at he; subst he; rfl)
    | (rcases hd with hk | ⟨f, hk⟩
       · rw [hk] at he; simp only [Kind.tc.injEq] at he; subst he; rfl
       · exact absurd hk (hu f))

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X)
include hp hX hFw hnu

/-- **A startup collective** is the allocation (`k = 0`) or the relinquishment (`k = 1`), in
warp 0. -/
private theorem tc_start (hw : warp L g < 4) (hg : g < L.threads) {j k : Nat} {e : Event}
    {d0 : Startup.D} {n0 : Cls → Nat} (hce : isTcColl e = true) (hcnt : tcCnt X g j = k)
    (hσ : threadStateAt P L X g j = some (some (.inl d0, n0)))
    (hxd : Startup.exitOf d0 = none) (hev : Startup.Ev L g d0 e) (hpc : e.pc = d0.site.pc) :
    ((k = 0 ∧ e.pc = 91 ∧
        e.kind = .tc (.resource .one (some (Startup.tmemWordLoc L g)) (.alloc 512))) ∨
      (k = 1 ∧ e.pc = 96 ∧ e.kind = .tc (.resource .one none .relinquish))) ∧
      scmpi .ne .b (warpW L g) 0 = false := by
  obtain ⟨hK, hW0⟩ := w0_tcStart hp hX hFw hnu hw hg hσ hxd hev hce hcnt
  refine ⟨?_, hW0⟩
  rcases hK with ⟨hs, hk⟩ | ⟨hs, hk⟩
  · refine .inl ⟨hk, by rw [hpc, hs]; rfl, ?_⟩
    simpa only [Startup.Ev, hs] using hev
  · refine .inr ⟨hk, by rw [hpc, hs]; rfl, ?_⟩
    simpa only [Startup.Ev, hs] using hev

/-- **A startup lane and a warpgroup-0 lane of a warp are not at one collective ordinal**: the
warpgroup's count starts at the two of the startup. -/
private theorem tc_mixed (hsw : SameWarp L g h) {i k : Nat} {s : Wg0.Control.D}
    {n' : Cls → Nat} (hk1 : k ≤ 1) (hW0 : scmpi .ne .b (warpW L g) 0 = false)
    (hs : threadStateAt P L X h i = some (some (.inr ⟨.inl .wg0, s⟩, n')))
    (hk' : tcCnt X h i ≤ k) (hwh : warp L h < 4) : False := by
  obtain ⟨-, hWe⟩ := warpW_same hp hsw
  obtain ⟨h1, -⟩ := w0_tc hp hX hFw hwh hsw.1.2.1 i (noUbBefore_of_noUb hnu) _ hs
  have hb2 : tcBase L h = 2 := by simp [tcBase, ← hWe, hW0]
  omega

/-- **Two lanes of a warp at their `k`-th collective `tcgen05` event are at one pc with one
static part.** -/
theorem tc_uniform (hsw : SameWarp L g h) {j i k : Nat} {e e' : Event}
    (he : X.get (g, j) = some e) (he' : X.get (h, i) = some e')
    (hc : isTcColl e = true) (hc' : isTcColl e' = true)
    (hk : ((X.tr g).take j).countP isTcColl = k) (hk' : ((X.tr h).take i).countP isTcColl = k) :
    e.pc = e'.pc ∧ ∀ ke kf, e.kind = .tc ke → e'.kind = .tc kf → tcStatic ke = tcStatic kf := by
  have hg : g < L.threads := hsw.1.1
  have hh : h < L.threads := hsw.1.2.1
  have hw := tc_warp hp hX hFw hg he hc
  obtain ⟨hwe, hWe⟩ := warpW_same hp hsw
  have hwh : warp L h < 4 := hwe ▸ hw
  have hub := noUb_kind hnu he
  have hub' := noUb_kind hnu he'
  obtain ⟨σ, hσ, -, -, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨σ', hσ', -, -, hev', hpc'⟩ := ev_at hp hX hFw he' hub'
  have hsw' : SameWarp L h g := ⟨⟨hh, hg, hsw.1.2.2.symm⟩, hsw.2.symm⟩
  have hk2 : tcCnt X g j = k := hk
  have hk3 : tcCnt X h i = k := hk'
  have hj : j ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hi : i ≤ (X.tr h).length := (List.getElem?_eq_some_iff.mp he').1.le
  rcases w0_bst hFw hnu hw hg hσ with ⟨d0, n0, rfl, hxd⟩ | ⟨d, n, rfl, hC, hL, -⟩ <;>
    rcases w0_bst hFw hnu hwh hh hσ' with ⟨s0, m0, rfl, hxs⟩ | ⟨s, n', rfl, hC', hL', -⟩
  · -- two startup lanes
    change e.pc = d0.site.pc at hpc
    change e'.pc = s0.site.pc at hpc'
    obtain ⟨hK, -⟩ := tc_start hp hX hFw hnu hw hg hc hk hσ hxd hev hpc
    obtain ⟨hK', -⟩ := tc_start hp hX hFw hnu hwh hh hc' hk' hσ' hxs hev' hpc'
    have hcta : g / L.block = h / L.block := hsw.1.2.2
    rcases hK with ⟨h0, p0, k0⟩ | ⟨h1, p1, k1⟩ <;>
      rcases hK' with ⟨h0', p0', k0'⟩ | ⟨h1', p1', k1'⟩ <;> try omega
    · refine ⟨by omega, fun ke kf hke hkf => ?_⟩
      rw [k0, Kind.tc.injEq] at hke
      rw [k0', Kind.tc.injEq] at hkf
      subst hke hkf
      simp only [Startup.tmemWordLoc, hcta, tcStatic]
    · refine ⟨by omega, fun ke kf hke hkf => ?_⟩
      rw [k1, Kind.tc.injEq] at hke
      rw [k1', Kind.tc.injEq] at hkf
      subst hke hkf
      rfl
  · -- a startup lane and a warpgroup-0 lane
    change e.pc = d0.site.pc at hpc
    obtain ⟨hK, hW0⟩ := tc_start hp hX hFw hnu hw hg hc hk hσ hxd hev hpc
    exact (tc_mixed hp hX hFw hnu hsw (by omega) hW0 hσ' hk3.le hwh).elim
  · -- a warpgroup-0 lane and a startup lane
    change e'.pc = s0.site.pc at hpc'
    obtain ⟨hK, hW0⟩ := tc_start hp hX hFw hnu hwh hh hc' hk' hσ' hxs hev' hpc'
    exact (tc_mixed hp hX hFw hnu hsw' (by omega) hW0 hσ hk2.le hw).elim
  · -- two warpgroup-0 lanes
    obtain ⟨hcd, hKd⟩ := hev
    obtain ⟨hcs, hKs⟩ := hev'
    have hsldg := w0_sldArm hFw hnu hw hg hj hσ
    have hsldh := w0_sldArm hFw hnu hwh hh hi hσ'
    have htcd : d.site.isTc = true := by rw [← Wg0.evK_tc hub hKd]; exact hc
    have htcs : s.site.isTc = true := by rw [← Wg0.evK_tc hub' hKs]; exact hc'
    have hpl : Wg0.place d = Wg0.place s := by
      rcases le_total (Wg0.place d) (Wg0.place s) with hle | hle
      · rcases w0_tcKey hp hX hFw hnu hw hsw hσ htcd hk2 hσ' hle with ⟨-, h2⟩ | ⟨h1, -⟩
        · omega
        · exact h1.symm
      · rcases w0_tcKey hp hX hFw hnu hwh hsw' hσ' htcs hk3 hσ hle with ⟨-, h2⟩ | ⟨h1, -⟩
        · omega
        · exact h1
    have hR : Wg0.rounds s.l0 s.l1 = Wg0.rounds d.l0 d.l1 := by
      rw [Wg0.rounds_blocks hL' (Wg0.lens_two (Wg0.tc_reg htcs)),
        Wg0.rounds_blocks hL (Wg0.lens_two (Wg0.tc_reg htcd)), hsw.1.2.2]
    have hsite := Wg0.tc_place_inj hC hC' hR htcd htcs hpl
    have hsite' : d.site = s.site ∨ ∃ a a' k, d.site = .sld a k ∧ s.site = .sld a' k := hsite
    refine ⟨?_, fun ke kf hke hkf => ?_⟩
    · rw [hcd, hcs]
      rcases hsite' with h1 | ⟨a, a', k0, h1, h2⟩
      · rw [h1]
      · rw [h1, h2, hsldg a k0 h1, hsldh a' k0 h2, hWe]
    · rw [evK_static hKd hub hc hke, evK_static hKs hub' hc' hkf]
      rcases hsite' with h1 | ⟨a, a', k0, h1, h2⟩
      · rw [h1]
      · rw [h1, h2]; rfl

/-- **No lane of a warp exits with at most `k` collective `tcgen05` events while another lane of
the warp makes its `k`-th.** -/
theorem tc_unexited (hsw : SameWarp L g h) {j k f pc : Nat} {e : Event}
    (he : X.get (g, j) = some e) (hc : isTcColl e = true)
    (hk : ((X.tr g).take j).countP isTcColl = k) (hx : X.get (h, f) = some ⟨pc, .exit⟩)
    (hle : (X.tr h).countP isTcColl ≤ k) : False := by
  have hg : g < L.threads := hsw.1.1
  have hh : h < L.threads := hsw.1.2.1
  have hw := tc_warp hp hX hFw hg he hc
  obtain ⟨hwe, -⟩ := warpW_same hp hsw
  have hwh : warp L h < 4 := hwe ▸ hw
  have hsw' : SameWarp L h g := ⟨⟨hh, hg, hsw.1.2.2.symm⟩, hsw.2.symm⟩
  have hk2 : tcCnt X g j = k := hk
  have hub := noUb_kind hnu he
  have hubx := noUb_kind hnu hx
  obtain ⟨σ, hσ, -, -, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨σ', hσ', -, -, hev', -⟩ := ev_at hp hX hFw hx hubx
  have hfl : tcCnt X h f ≤ k := Nat.le_trans (List.take_sublist f (X.tr h)).countP_le hle
  rcases w0_bst hFw hnu hwh hh hσ' with ⟨s0, m0, rfl, hxs⟩ | ⟨s, n', rfl, hC', hL', -⟩
  · exact start_noExit hxs hev' rfl
  obtain ⟨-, hKs⟩ := hev'
  have hexit : s.site = .exit := Proof.Wg0.evK_exit hKs rfl
  rcases w0_bst hFw hnu hw hg hσ with ⟨d0, n0, rfl, hxd⟩ | ⟨d, n, rfl, hC, hL, -⟩
  · change e.pc = d0.site.pc at hpc
    obtain ⟨hK, hW0⟩ := tc_start hp hX hFw hnu hw hg hc hk2 hσ hxd hev hpc
    have hk1 : k ≤ 1 := by rcases hK with ⟨h0, -⟩ | ⟨h1, -⟩ <;> omega
    exact tc_mixed hp hX hFw hnu hsw hk1 hW0 hσ' hfl hwh
  · obtain ⟨-, hKd⟩ := hev
    have hj : j ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
    have htcd : d.site.isTc = true := by rw [← Wg0.evK_tc hub hKd]; exact hc
    have hpl : Wg0.place d ≤ Wg0.place s := by
      have h1 := Wg0.place_le hC
      have h2 : Wg0.place s = Wg0.top := by simp [Wg0.place, hexit, Wg0.top]
      omega
    rcases w0_tcKey hp hX hFw hnu hw hsw hσ htcd hk2 hσ' hpl with ⟨-, h2⟩ | ⟨-, h2, -⟩
    · omega
    · rw [hexit] at h2
      cases h2

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end
