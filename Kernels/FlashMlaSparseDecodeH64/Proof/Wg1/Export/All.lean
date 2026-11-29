-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.BarRows.Wg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Wg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows.Wg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.NcApart
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.NoUbAt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows.Quiet
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView.Wg1
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Core
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Steps
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.LenAlloc
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Grid
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.LaunchReads

public section
-- Merged from Bar.lean
/-! # Warpgroup 1's head and idle code: the CTA barrier

`wg1_bar`: a CTA-barrier event of a warpgroup-1 lane at a pc of the head or the idle code is the
idle code's `bar.sync 12` over the whole CTA (no count), at pc 2604 (`wg1_state`,
`Common/Where.lean`); `barRow_wg1` is the row `BarRow.Wg1`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **Warpgroup 1's barrier is `bar.sync 12` of the CTA at pc 2604.** -/
theorem wg1_bar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hat : Wg1At L g e.pc) {id : Nat}
    {cnt : Option Nat} {md : BarMode} (hk : e.kind = .bar id cnt md) :
    e.pc = 2604 ∧ id = 12 ∧ cnt = none ∧ md = .sync := by
  obtain ⟨-, -, hr⟩ := hat
  rcases RoleView.wg1_at hp hX hFw he (fun f h => by rw [hk] at h; cases h) hr with
    ⟨s, hs, hev, -⟩ | ⟨s, hne, hev, hpc'⟩
  · rcases hs with rfl | rfl
    · obtain ⟨inst, hk'⟩ := hev
      rw [hk] at hk'
      cases hk'
    · obtain ⟨r, ok, hk'⟩ := hev
      rw [hk] at hk'
      cases hk'
  · cases s with
    | ldA | ldB =>
      rcases hev with ⟨a, bs, hk'⟩ | ⟨f, hk'⟩ <;> rw [hk] at hk' <;> cases hk'
    | bar =>
      have hk' : e.kind = .bar 12 none .sync := hev
      rw [hk] at hk'
      cases hk'
      exact ⟨hpc', rfl, rfl, rfl⟩
    | ret => exact absurd rfl hne

/-- **Row `BarRow.Wg1`**: a barrier event of warpgroup 1 is `everyone_sync` at 2604. -/
theorem barRow_wg1 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Wg1 P L X := by
  intro g k e _ he hat hb
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar id cnt md =>
    obtain ⟨hpc, rfl, rfl, rfl⟩ := wg1_bar hp hX hFw he hat rfl
    exact ⟨hpc, rfl⟩
  | _ => simp [Execution.isBar] at hb

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Mbar.lean
/-! # Warpgroup 1's head and idle code name no mbarrier

`mbarRow_wg1`: an event of a warpgroup-1 lane at a pc of the head or the idle code is the head's
`setmaxnreg` or shuffle, or the idle code's loads (or their fault) or barrier
(`wg1_state`, `Common/Where.lean`), none of which names an mbarrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `MbarRow.Wg1`**. -/
theorem mbarRow_wg1 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MbarRow.Wg1 P L X := by
  intro g k e l _ he hat hm
  have no : ∀ kd : Kind, e.kind = kd → (∀ pc, ¬ Frame.MbarOf ⟨pc, kd⟩ l) → False := by
    intro kd hk h
    obtain ⟨pc, kd'⟩ := e
    simp only at hk
    subst hk
    exact h pc hm
  have hub : ∀ f, e.kind ≠ .ub f := fun f hk => no _ hk (by simp [Frame.MbarOf])
  obtain ⟨-, -, hr⟩ := hat
  rcases RoleView.wg1_at hp hX hFw he hub hr with ⟨s, hs, hev, -⟩ | ⟨s, hne, hev, -⟩
  · rcases hs with rfl | rfl
    · obtain ⟨inst, hk⟩ := hev
      exact no _ hk (by simp [Frame.MbarOf])
    · obtain ⟨r, ok, hk⟩ := hev
      exact no _ hk (by simp [Frame.MbarOf])
  · cases s with
    | ldA | ldB =>
      rcases hev with ⟨a, bs, hk⟩ | ⟨f, hk⟩
      · exact no _ hk (by simp [Frame.MbarOf])
      · exact hub f hk
    | bar => exact no _ hev (by simp [Frame.MbarOf])
    | ret => exact hne rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Mem.lean
/-! # Warpgroup 1's head and idle code: memory accesses

`memRow_wg1` (`MemRow.Wg1`): from the head's and the idle code's shape tables (`Wg1/Shape.lean`,
through `wg1_state`): the head's events are its `setmaxnreg` and its shuffle, the idle code's its
two length reads, its barrier and its return. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `MemRow.Wg1`**. -/
theorem memRow_wg1 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRow.Wg1 P L X := by
  intro g k e _ he hat hm
  have hub : ∀ f, e.kind ≠ .ub f := by
    rcases hm with ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, o, n, h⟩ <;> intro f hf <;>
      rw [h] at hf <;> cases hf
  obtain ⟨-, -, hr⟩ := hat
  obtain ⟨pc, kd⟩ := e
  rcases RoleView.wg1_at hp hX hFw he hub hr with ⟨s, hs, hev, -⟩ | ⟨s, hne, hev, -⟩
  · rcases hs with rfl | rfl <;>
      rcases hm with ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, o, n, rfl⟩ <;>
      simp [Wg1.Ev] at hev
  · cases s with
    | ret => exact absurd rfl hne
    | _ =>
      rcases hm with ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, o, n, rfl⟩ <;>
        simp [Wg1.IEv] at hev ⊢

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Nc.lean
/-! # The idle code's `.nc` reads are allocated

The idle code's two `.nc` reads are its length loads (pcs 2596 and 2601), whose pointers are set
(`idleOk`): each reads the four bytes of its row of the array (`Wg1.idle_topk_read`,
`Wg1.idle_extra_read`), which `Pre` allocates (`paramTopkLen`, `paramExtraTopkLen`). The head
(pcs 1842–1849) makes none. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The `.nc` read of warpgroup 1's head or idle code covers allocated bytes only.** -/
theorem wg1_ncAlloc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : Wg1At L g e.pc) {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs)
    (l : Loc) (hc : a.Covers l) : NcRead P m l := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨-, -, hr⟩ := hat
  rcases RoleView.wg1_fired_at hp hX hFw he hub hr with
    ⟨s, hs, hev'⟩ | ⟨s, hev', hA, hB, t, ins, o, hat', hc', hf⟩
  · rcases hs with rfl | rfl
    · obtain ⟨_, h⟩ := hev'; rw [hk] at h; cases h
    · obtain ⟨_, _, h⟩ := hev'; rw [hk] at h; cases h
  · cases s with
    | ldA =>
      obtain ⟨x, hx⟩ := len_ptr (hA rfl)
      obtain ⟨bs', hr⟩ := Wg1.idle_topk_read hp hx rfl hat' hc' hf
      obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
      exact len_alloc_topk hp (ctaid_lt hp g).2 hx hk hr l hc
    | ldB =>
      obtain ⟨x, hx⟩ := len_ptr (hB rfl)
      obtain ⟨bs', hr⟩ := Wg1.idle_extra_read hp hx rfl hat' hc' hf
      obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
      exact len_alloc_extra hp (ctaid_lt hp g).2 hx hk hr l hc
    | bar => simp only [Wg1.IEv] at hev'; rw [hk] at hev'; cases hev'
    | ret => simp only [Wg1.IEv] at hev'; rw [hk] at hev'; cases hev'

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from NoUb.lean
/-! # Warpgroup 1's head and idle code make no undefined behaviour

`wg1_noUb`: an event fired from a state of the head or the idle code of a followed lane is no
undefined behaviour, and the machine stops at it only if it is an exit. The state before the event
is strictly good (`strict_event_nontma`: the step before it is strict, the head's shuffle for the
words `4`, `5` and the idle code's by `Wg1.stepFor_hsh`), so the event is its site's:

* the head's events are the `setmaxnreg` and the shuffle, whose dispatch follows every word;
* the idle code's length loads read through a set pointer (`idle_ok`): a `.nc` read of the row's
  word (`Wg1.idle_topk_read`), whose four bytes `Pre` gives (`rebuild_topk`); its barrier and its
  return are no undefined behaviour by their shapes. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **Warpgroup 1's head and idle code make no undefined behaviour.** -/
theorem wg1_noUb (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (g k : Nat) (e : Event) (he : X.get (g, k) = some e) (ha : AliveIn P L X g k .wg1) :
    (∀ f, e.kind ≠ .ub f) ∧ (StopsAt P L X g k → e.kind = .exit) := by
  rcases RoleView.wg1_aliveIn hp hX he ha with
    ⟨s, hex, ⟨t, o, ins, hat, hinv, hc, hf⟩, hstop⟩ |
    ⟨s, hA, hB, ⟨t, o, ins, hat, hinv, hc, hf⟩, hstop⟩
  · have hev : Wg1.Ev L g s e := Wg1.shape hp (g := g) hat hinv hc hf
    cases s with
    | smr =>
      obtain ⟨inst, h⟩ := hev
      refine ⟨fun f hk => (by rw [h] at hk; cases hk), fun hs => ?_⟩
      have := hstop hs
      simp [Wg1.succ] at this
    | hsh =>
      obtain ⟨r, ok, h⟩ := hev
      refine ⟨fun f hk => (by rw [h] at hk; cases hk), fun hs => ?_⟩
      have := hstop hs
      obtain ⟨pc, kd⟩ := e
      simp only at h
      subst h
      exact absurd this (by simpa [Wg1.succ] using Wg1.dispatch_ne r)
    | _ => simp [Wg1.exitOf] at hex
  · have hev : Wg1.IEv s e := Wg1.ishape hp (g := g) hat hinv hc hf
    have hrow := (ctaid_lt hp g).2
    cases s with
    | ldA =>
      obtain ⟨x, hx⟩ := len_ptr (hA rfl)
      obtain ⟨bs, hr⟩ := Wg1.idle_topk_read hp hx rfl hat hc hf
      refine ⟨fun f hk => (by rw [hr.1] at hk; cases hk), fun hs => ?_⟩
      have h0 := hstop hs
      have hb := rebuild_topk hp hX hrow hx he hr
      simp only [Wg1.isucc, Wg1.afterNc, hr.1, hb] at h0
      cases h0
    | ldB =>
      obtain ⟨x, hx⟩ := len_ptr (hB rfl)
      obtain ⟨bs, hr⟩ := Wg1.idle_extra_read hp hx rfl hat hc hf
      refine ⟨fun f hk => (by rw [hr.1] at hk; cases hk), fun hs => ?_⟩
      have h0 := hstop hs
      have hb := rebuild_extra hp hX hrow hx he hr
      simp only [Wg1.isucc, Wg1.afterNc, hr.1, hb] at h0
      cases h0
    | bar =>
      refine ⟨fun f hk => (by rw [hev] at hk; cases hk), fun hs => ?_⟩
      have h0 := hstop hs
      simp [Wg1.isucc] at h0
    | ret =>
      exact ⟨fun f hk => (by rw [hev] at hk; cases hk), fun _ => hev⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Tmem.lean
/-! # Warpgroup 1 fires no `tcgen05` event

`tmemRow_wg1`: no event of warpgroup 1's head or idle code (`wg1_state`) is a `tcgen05` event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `TmemRow.Wg1`**. -/
theorem tmemRow_wg1 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRow.Wg1 P L X := by
  intro g k e c _ he hat hk
  obtain ⟨-, -, hr⟩ := hat
  rcases RoleView.wg1_at hp hX hFw he (fun f h => by rw [hk] at h; cases h) hr with
    ⟨s, hs, hev, -⟩ | ⟨s, hne, hev, -⟩
  · rcases hs with rfl | rfl <;> simp_all [Wg1.Ev]
  · cases s <;> simp_all [Wg1.IEv]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
