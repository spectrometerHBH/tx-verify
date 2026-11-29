-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.BarRows.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Index
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView.Index
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLane
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.RefNext

public section
-- Merged from Bar.lean
/-! # The index warp's named barrier

`barRow_index`: the only named-barrier event of the index code is the CTA barrier
`barrier.sync 12` at pc 2585 over the whole CTA (384 threads, so the event records no count),
fired from the index state at its `bar` site (`index_at`, the shape table `Index/Ev.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `BarRow.Index`**: a barrier event of a warp-7 lane at a pc of the index code is
`everyone_sync` at 2585. -/
theorem barRow_index (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Index P L X := by
  intro g k e _ he hat hb
  obtain ⟨-, hr1, hr2⟩ := hat
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar b cnt mode =>
    obtain ⟨d, -, ⟨hpc, hk⟩, -⟩ := index_at hp hX hFw he (fun _ h => by cases h) ⟨hr1, hr2⟩
    obtain ⟨site, el, ac, c⟩ := d
    cases site <;>
      simp [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv, Index.StoreEv] at hk
    case bar =>
      obtain ⟨rfl, rfl, rfl⟩ := hk
      exact ⟨hpc, rfl⟩
  | _ => simp [Execution.isBar] at hb

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Count.lean
/-! # The index warp's arrivals against its polls

The input of the index ring (`Protocol/Coord/Observe.lean`'s `CoordInputs.idxArr`) for a lane
of warp 7: an arrival on `coordReady s` follows more successful polls of `coordFree s` than the
lane's earlier arrivals on `coordReady s` (`index_readyArr`; `index_idxArr` for the protocol's
`idxLane L c a = c * L.block + 224 + a`). From the reference invariant at the arrival
(`index_at`): in block `i` the arrival is at the site `arrA` or `arrB` on slot `i % 4`, whose
barriers were used `ringUses 4 s i` times before the block, and the block's poll of the slot is
made. The prefix counts are the ledger's (`ix_okPolls`, `ix_arrivals`,
`Common/IndexLane.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem ready_slot {g c i : Nat} {s : Fin 4}
    (h : mbarLoc L c (.coordReady s) = loc L g (.coordReady (slot4 i))) :
    c = g / L.block ∧ s = slot4 i := by
  simp only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
  exact ⟨h.1, MbarFam.coordReady.inj (MbarFam.off_inj h.2)⟩

/-- **An index lane's arrival on `coordReady s` follows more successful polls of `coordFree s`
than its earlier arrivals on `coordReady s`.** -/
theorem index_readyArr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g c i pc : Nat} {s : Fin 4} {sc : MbarScope} (hw : warp L g = 7)
    (he : X.get (g, i) = some ⟨pc, .arrive (mbarLoc L c (.coordReady s)) 0 1 true sc⟩) :
    arrivals (mbarLoc L c (.coordReady s)) ((X.tr g).take i) <
      okPolls (mbarLoc L c (.coordFree s)) ((X.tr g).take i) := by
  have hin := ix_inRole hp hX hFw hw he (.inr (.inr (.inr ⟨_, 0, 1, true, sc, rfl⟩)))
  simp only [Index.inRole, decide_eq_true_eq] at hin
  obtain ⟨d, hR, hev, -⟩ :=
    index_at hp hX hFw he (fun f h => by cases h) ⟨hin.1, by dsimp only; omega⟩
  obtain ⟨j, -, hsl, -, hc, -⟩ := hR (ix_take_noUb hX he)
  simp only [Index.RingCounts] at hc
  obtain ⟨-, hk⟩ := hev
  rw [ix_arrivals hp hX hFw hw, ix_okPolls hp hX hFw hw]
  obtain ⟨site, el, ac, c'⟩ := d
  dsimp only at hsl hc
  cases site with
  | arrA | arrB =>
    simp only [Index.EvK, Kind.arrive.injEq] at hk
    have hl : mbarLoc L c (.coordReady s) = loc L g (.coordReady (slot4 j)) := by
      rw [hk.1, Index.ready_loc hp, hsl]
    obtain ⟨rfl, rfl⟩ := ready_slot hl
    obtain ⟨h1, h2⟩ := hc (slot4 j)
    simp only [loc] at h1 h2
    rw [h1, h2]
    simp only [Index.incW]
    rw [Index.ring_succ]
    simp
  | lenA | lenB | pre | pf | xpre | xpf | wA | wB | sA1 | sA2 | sB1 | sB2 | stA | stB | bA
    | bB =>
    simp [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv, Index.StoreEv] at hk
  | bar | exit => simp [Index.EvK] at hk

/-- **`CoordInputs.idxArr`** for lane `a` of warp 7 of CTA `c` (thread `c * L.block + 224 + a`,
the protocol's `idxLane`). -/
theorem index_idxArr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c i pc : Nat} {s : Fin 4} {a : Fin 32} {sc : MbarScope}
    (he : X.get (c * L.block + 224 + a.val, i) =
      some ⟨pc, .arrive (mbarLoc L c (.coordReady s)) 0 1 true sc⟩) :
    arrivals (mbarLoc L c (.coordReady s)) ((X.tr (c * L.block + 224 + a.val)).take i) <
      okPolls (mbarLoc L c (.coordFree s)) ((X.tr (c * L.block + 224 + a.val)).take i) := by
  refine index_readyArr hp hX hFw ?_ he
  have ha := a.isLt
  simp only [warp, tidOf_x_eq hp, hp.block]
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Mbar.lean
/-! # The index warp's mbarrier row

`mbarRow_index`: an event of a warp-7 lane at a pc of the index code that names an mbarrier is
fired from an index state (`index_at`, `Common/Where.lean`) at a poll of `valid_coord_free` or an
arrival on `valid_coord_ready` of the state's slot (`Index/Objs.lean`); the reference invariant's
counts are the lane's prefix counts (`ix_okPolls`, `ix_arrivals`, `Common/IndexLane.lean`): in
block `i` each slot `s` was used `ringUses 4 s i` times, `i` in all, so the slot is
`slot4 i` and the block's slot was polled `i / 4` times, whose parity the wait's word negates. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `MbarRow.Index`**: every event of a warp-7 lane at a pc of the index code that names
an mbarrier is one of `IndexUse`. -/
theorem mbarRow_index (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MbarRow.Index P L X := by
  intro g k e l _ he hat hm
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [Frame.MbarOf] at hm
  obtain ⟨hw, hr1, hr2⟩ := hat
  obtain ⟨d, hR, hev, -⟩ := index_at hp hX hFw he hub ⟨hr1, hr2⟩
  obtain ⟨i, -, hsl, hpa, hc, -⟩ := hR (ix_take_noUb hX he)
  simp only [Index.RingCounts] at hc
  have hP := ix_okPolls hp hX hFw hw k
  have hA := ix_arrivals hp hX hFw hw k
  have hpolls : polls4 L g .coordFree ((X.tr g).take k) = i + Index.incW d.site := by
    unfold polls4
    rw [hP, hP, hP, hP, (hc 0).1, (hc 1).1, (hc 2).1, (hc 3).1]
    exact Index.ring_sum _
  have harrs : arrs4 L g .coordReady ((X.tr g).take k) = i := by
    unfold arrs4
    rw [hA, hA, hA, hA, (hc 0).2, (hc 1).2, (hc 2).2, (hc 3).2]
    exact Index.ring_sum _
  obtain ⟨hpc, hk⟩ := hev
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub ⊢
  subst hpc
  obtain ⟨site, el, ac, c⟩ := d
  dsimp only at hsl hpa hc hpolls harrs
  cases site with
  | wA | wB =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · subst hk
      simp only [Frame.MbarOf] at hm
      have hl' : l = loc L g (.coordFree (slot4 i)) := by
        rw [hm, Index.free_loc hp, hsl]
      simp only [Index.incW, Nat.add_zero] at hpolls
      refine .freeWait (by first | exact .inl rfl | exact .inr rfl) (by rw [hpolls]; exact hl')
        ⟨ok, ?_⟩
      have hq : okPolls l ((X.tr g).take k) = i / 4 := by
        rw [hP, hl', (hc _).1]
        simp only [Index.incW, Nat.add_zero]
        exact Index.ring_here i
      rw [hq]
      dsimp only
      rw [← hm, Index.parW_bit, hpa]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one (i / 4) with h | h <;> simp [h] <;> omega
    · exact absurd hk (hub f)
  | arrA | arrB =>
    simp only [Index.EvK] at hk
    subst hk
    simp only [Frame.MbarOf] at hm
    have hl' : l = loc L g (.coordReady (slot4 i)) := by
      rw [hm, Index.ready_loc hp, hsl]
    exact .readyArrive (by first | exact .inl rfl | exact .inr rfl) (by rw [harrs]; exact hl')
      (by rw [hm]; rfl)
  | lenA | lenB =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [Frame.MbarOf] at hm
    · exact absurd hk (hub f)
  | pre | pf | xpre | xpf =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [Frame.MbarOf] at hm
    · exact absurd hk (hub f)
  | sA1 | sA2 | sB1 | sB2 =>
    rcases hk with ⟨_, _, _, _, _, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [Frame.MbarOf] at hm
    · exact absurd hk (hub f)
  | stA | stB | bA | bB =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [Frame.MbarOf] at hm
    · exact absurd hk (hub f)
  | bar | exit =>
    simp only [Index.EvK] at hk
    subst hk; simp [Frame.MbarOf] at hm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
