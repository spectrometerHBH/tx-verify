-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.StrictWalkC
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexRecvVal
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Gather
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Measure

section

-- domain: consistent
public section

/-! # The use of an index write

The per-use index of the index warp's shared writes (the ring regions `tmaCoord` and
`tokenValid`): a write of block `i` lies in slot `s = i % 4` (a coordinate pair element or the
validity byte of the slot, as in `MemRow.IxWr`), after the block's successful poll of
`coordFree s` and before its arrival on `coordReady s`, so the lane has made `u = i / 4`
arrivals on `coordReady s` and `u + 1` successful polls of `coordFree s` (`index_wrUse`); the
validity byte is written by lanes `0 mod 4` only (`IxSkip`, `Common/IndexLive.lean`). Read off
the reference invariant's ring counts at the store sites (`Index.RingCounts` with the poll's
success), the counts are the ledger's (`ix_arrivals`, `ix_okPolls`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The ring counts at a site after the block's poll, on the block's slot. -/
private theorem use_counts {g i : Nat} {n : Index.Cnt → Nat}
    (hc : Index.RingCounts L g n i 1) :
    n (.arrive (MbarRow.loc L g (.coordReady (MbarRow.slot4 i)))) = i / 4 ∧
      n (.acq (MbarRow.loc L g (.coordFree (MbarRow.slot4 i)))) = i / 4 + 1 := by
  obtain ⟨h1, h2⟩ := hc (MbarRow.slot4 i)
  rw [h1, h2, Index.ring_succ, Index.ring_here]
  simp

/-- A lane that does not skip the validity byte is a lane `0 mod 4`. -/
private theorem skip_tid (hp : Pre P L m) {g : Nat} (h : ixSkipB L g = false) :
    (L.tidOf g).x % 4 = 0 := by
  have ht := tidOf_lt hp g
  unfold ixSkipB at h
  rw [show (3 : Int) = ((2 ^ 2 - 1 : Nat) : Int) from rfl, show tw L g = W (tidOf L g) from rfl,
    andi_W_low ht (by norm_num), scmpi_ne_b_W (by omega) (by norm_num) (by norm_num)] at h
  have h2 := of_decide_eq_false h
  simp only [tidOf, Int.toNat_zero, ne_eq, not_not] at h2
  omega

/-- **The use of an index write**: a shared write of an index lane is at its pair or validity
places of a slot `s`, with `u` arrivals on `coordReady s` and `u + 1` successful polls of
`coordFree s` before it. -/
theorem index_wrUse (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hat : MbarRow.IndexAt L g pc) :
    ∃ s : Fin 4, ((∃ j < 2, MemRow.WsAcc L (g / L.block)
        (221728 + 256 * s.val + 8 * ((L.tidOf g).x % 32) + 4 * j) 4 a) ∨
      MemRow.WsAcc L (g / L.block) (221696 + 8 * s.val + (L.tidOf g).x % 32 / 4) 1 a ∧
        (L.tidOf g).x % 4 = 0) ∧
      ∃ u, arrivals (mbarLoc L (g / L.block) (.coordReady s)) ((X.tr g).take k) = u ∧
        okPolls (mbarLoc L (g / L.block) (.coordFree s)) ((X.tr g).take k) = u + 1 := by
  obtain ⟨hw, hr1, hr2⟩ := hat
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he (fun _ h => by cases h)
  obtain ⟨d, n, rfl, hR, ⟨-, hE⟩, -⟩ := index_state hJ hi hev hpc ⟨hr1, hr2⟩
  obtain ⟨-, hel, hsk⟩ := ix_ok hp hX hσ _ n rfl
  obtain ⟨i, -, hsl, -, hc, -⟩ := hR (state_ub hX hσ he)
    ((state_count hσ (.index .ub)).trans (ix_take_noUb hX he))
  have hA : ∀ l, arrivals l ((X.tr g).take k) = n (.index (.arrive l)) := fun l =>
    (ix_arrivals hp hX hFw hw k l).trans (state_count hσ (.index (.arrive l))).symm
  have hP : ∀ l, okPolls l ((X.tr g).take k) = n (.index (.acq l)) := fun l =>
    (ix_okPolls hp hX hFw hw k l).trans (state_count hσ (.index (.acq l))).symm
  obtain ⟨site, el, ac, c'⟩ := d
  dsimp only at hsl hc hel hsk
  have hpl := Index.pair_loc (g := g) hp c'
  have hbl := Index.byte_loc (g := g) hp c'
  simp only [tidOf] at hpl hbl
  have hcnt : ∀ (hw1 : Index.incW site = 1), ∃ u,
      arrivals (mbarLoc L (g / L.block) (.coordReady c'.slot)) ((X.tr g).take k) = u ∧
        okPolls (mbarLoc L (g / L.block) (.coordFree c'.slot)) ((X.tr g).take k) = u + 1 := by
    intro hw1
    rw [hw1] at hc
    obtain ⟨h1, h2⟩ := use_counts hc
    refine ⟨i / 4, ?_, ?_⟩
    · rw [hA, hsl]
      exact h1
    · rw [hP, hsl]
      exact h2
  cases site <;> simp [Index.EvK, Index.NcEv, Index.PollEv, Index.ShflEv, Index.StoreEv] at hE
  all_goals
    obtain ⟨hl, hsz⟩ := hE
    simp only [IxSite.elems] at hel
  · exact ⟨c'.slot, .inl ⟨el, hel, by
      rw [hl, hpl]; simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]; omega, hsz⟩,
      hcnt rfl⟩
  · exact ⟨c'.slot, .inr ⟨⟨by rw [hl, hbl]; simp [wsLoc, Loc.at], hsz⟩,
      skip_tid hp (hsk (by simp))⟩, hcnt rfl⟩
  · exact ⟨c'.slot, .inl ⟨el, hel, by
      rw [hl, hpl]; simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]; omega, hsz⟩,
      hcnt rfl⟩
  · exact ⟨c'.slot, .inr ⟨⟨by rw [hl, hbl]; simp [wsLoc, Loc.at], hsz⟩,
      skip_tid hp (hsk (by simp))⟩, hcnt rfl⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
-- Merged from Tmem.lean
/-! # The index warp fires no `tcgen05` event

`tmemRow_index`: no event of the index warp's shape table (`Index/Ev.lean`, through `index_at`)
is a `tcgen05` event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `TmemRow.Index`**. -/
theorem tmemRow_index (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRow.Index P L X := by
  intro g k e c _ he hat hk
  obtain ⟨-, hr1, hr2⟩ := hat
  obtain ⟨d, -, ⟨-, hE⟩, -⟩ :=
    index_at hp hX hFw he (fun _ h => by rw [hk] at h; cases h) ⟨hr1, hr2⟩
  obtain ⟨site, el, ac, c'⟩ := d
  cases site <;> simp [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv,
      Index.StoreEv, hk] at hE

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from NoUb.lean
/-! # The index warp makes no undefined behaviour

`index_noUb`: an event fired from a state of the index warp of a followed lane is no undefined
behaviour, and the machine stops at it only if it is the exit. The state before the event is
strictly good and satisfies the tag invariant (`ix_strictAt`: the window from the head's shuffle is
well formed, every loaded and shuffled word being 32-bit), so the event is the site's: the loads
read aligned words, the polls and stores name aligned words of the CTA's block, the shuffles send
registers of 32 bits (`ix_event`, `Index/NoUbSite.lean`, `Index/NoUbAlign.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- **The index warp makes no undefined behaviour.** -/
theorem index_noUb (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (g k : Nat) (e : Event) (he : X.get (g, k) = some e)
    (ha : AliveIn P L X g k .index) :
    (∀ f, e.kind ≠ .ub f) ∧ (StopsAt P L X g k → e.kind = .exit) := by
  obtain ⟨σ, hσ, hr⟩ := aliveIn_iff.mp ha
  obtain ⟨d, n, rfl⟩ : ∃ d n, σ = idxState P L g d n := by
    cases hr
    exact ⟨_, _, rfl⟩
  obtain ⟨⟨-, hK⟩, hnb, -, hnc⟩ := ix_event hp hX hFw he hσ
  refine ⟨hnb, fun hs => ?_⟩
  exact Index.succ_exit d hK hnb hnc (thread_next_none_sub (next_none_of_stops he hσ hs))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Mem.lean
/-! # The index warp's memory accesses

`memRow_index` (`MemRow.Index`): from the shape table (`Index/Ev.lean`, through `ev_at` and
`index_state`), case by site; the store words are workspace offsets by `Index/Addr.lean`, the
element of a pair below 2 (`ix_ok`). The consumers' fact `ix_mem_noMbar`: no access of the index
warp covers an mbarrier's bytes (the index part of `bytes`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A memory event is no undefined behaviour. -/
private theorem memEvent_ub {e : Event} (hm : MemRow.MemEvent e) : ∀ f, e.kind ≠ .ub f := by
  rcases hm with ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, bs, h⟩ | ⟨a, o, n, h⟩ <;> intro f hf <;>
    rw [h] at hf <;> cases hf

/-- **Row `MemRow.Index`**. -/
theorem memRow_index (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : MemRow.Index P L X := by
  intro g k e _ he hat hm
  obtain ⟨-, hr1, hr2⟩ := hat
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he (memEvent_ub hm)
  obtain ⟨d, n, rfl, -, ⟨-, hE⟩, -⟩ := index_state hJ hi hev hpc ⟨hr1, hr2⟩
  obtain ⟨site, el, ac, c'⟩ := d
  obtain ⟨-, hel, -⟩ := ix_ok hp hX hσ _ n rfl
  have hpl := Index.pair_loc (g := g) hp c'
  have hbl := Index.byte_loc (g := g) hp c'
  simp only [tidOf] at hpl hbl
  obtain ⟨pc, kd⟩ := e
  rcases hm with ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, bs, rfl⟩ | ⟨a, o, n, rfl⟩ <;>
    cases site <;> simp [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv,
        Index.StoreEv] at hE ⊢
  all_goals
    obtain ⟨hl, hsz⟩ := hE
    simp only [IxSite.elems] at hel
  · exact .inl ⟨c'.slot.val, c'.slot.isLt, el, hel, by
      rw [hl, hpl]; simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]; omega, hsz⟩
  · exact .inr ⟨c'.slot.val, c'.slot.isLt, by rw [hl, hbl]; simp [wsLoc, Loc.at], hsz⟩
  · exact .inl ⟨c'.slot.val, c'.slot.isLt, el, hel, by
      rw [hl, hpl]; simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]; omega, hsz⟩
  · exact .inr ⟨c'.slot.val, c'.slot.isLt, by rw [hl, hbl]; simp [wsLoc, Loc.at], hsz⟩

/-- **No access of the index warp covers an mbarrier's bytes** (the index part of `bytes`): it is
a non-coherent read, or a shared write that ends at or below the first mbarrier of the lane's
CTA. -/
theorem ix_mem_noMbar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hat : MbarRow.IndexAt L g e.pc) (hm : MemRow.MemEvent e) :
    (∃ a bs, e.kind = .nc a bs) ∨ ∃ a : Acc, (∃ bs, e.kind = .wr a bs) ∧
      a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo := by
  rcases memRow_index hp hX hFw hg he hat hm with h | ⟨a, bs, hk, h⟩
  · exact .inl h
  · exact .inr ⟨a, ⟨bs, hk⟩, MemRow.ixWr_below h⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

section

-- domain: consistent
public section

/-! # The coordinate words the index lane stores

A coordinate store of the index warp (pc `2471`, the main cache's blocks, or `2560`, the extra
cache's) writes the 32-bit word of the lane's block `r` and element `el`: the coordinate of the
index word at position `64 r + 2 lane + el` of the lane's row (the extra row at position
`64 (r - M) + 2 lane + el`, `M` the main cache's blocks), as `StoredWord` says: `-1`, or the
physical row of the selected slot. `r` is the block the lane's write count names. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The coordinate word of an index lane's store**: block `r`, element `el`, a 32-bit word that
is `-1` or the row of the slot the position names, of the main cache below its blocks and of the
extra cache from them on. -/
theorem index_coordStore (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hat : MbarRow.IndexAt L g pc)
    (hsz : a.size = 4) :
    (pc = 2471 ∨ pc = 2560) ∧ ∃ r el z, el < 2 ∧
      ((X.tr g).take k).countP idxWr = (2 + if (L.tidOf g).x % 4 = 0 then 1 else 0) * r + el ∧
      bs = (Value.bits 32 z).toBytes ∧
      (pc = 2471 → r < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) ∧
        StoredWordFull P (ctaidY L g) (ctaidX L g) false (64 * r + 2 * (tidOf L g % 32) + el) z) ∧
      (pc = 2560 → FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) ≤ r ∧
        StoredWordFull P (ctaidY L g) (ctaidX L g) true
          (64 * (r - FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) +
            2 * (tidOf L g % 32) + el) z) := by
  have hub : ∀ f, (⟨pc, .wr a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨hw, hr1, hr2⟩ := hat
  obtain ⟨d, n, rfl, hR, ⟨hpcE, hE⟩, -⟩ := index_state hJ hi hev hpcσ ⟨hr1, by dsimp only; omega⟩
  obtain ⟨hok, hel, hsk⟩ := ix_ok hp hX hσ _ n rfl
  obtain ⟨i0, -, hsl, -, hc, hct0, hst⟩ := hR (state_ub hX hσ he)
    ((state_count hσ (.index .ub)).trans (ix_take_noUb hX he))
  obtain ⟨iv, hctv, hV⟩ := ix_val hp hX hFw hσ
  have hS : ((X.tr g).take k).countP idxWr = n (.index .st) := by
    refine Eq.trans ?_ (state_count hσ (.index .st)).symm
    refine List.countP_congr fun e _ => ?_
    simp only [cls, Index.cls, Index.inRole, Index.kindOf, idxWr]
    cases e with | mk pc kd =>
      cases kd with
      | wait l q ok a sc => cases ok <;> simp
      | _ => simp
  obtain ⟨hn, -, -⟩ := hst
  have hn' : n (.index .st) = (2 + Index.sgB L g) * i0 + Index.stDone L g d.site d.el := hn
  rw [sgB_tid hp g] at hn'
  obtain ⟨-, -, -, t1, o', hgood, hq, hes⟩ := ix_strictAt hp hX hFw he hσ
  obtain ⟨ins, hc', hf⟩ := thread_fired_of_good hp hgood hes
  obtain ⟨hat', hinv⟩ := hgood
  obtain ⟨site, el, ac, c⟩ := d
  dsimp only at hpcE hel hct0 hctv hV hn' hok
  have hlenA := (len_words hp (g / L.block)).1
  have hlenB := (len_words hp (g / L.block)).2.1
  rw [rowOf_cta] at hlenA hlenB
  cases site <;> simp [IxSite.pc] at hpcE <;>
    simp only [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv,
      Index.StoreEv] at hE <;> try (exfalso; simp at hE; done)
  case stA => -- pc = 2471, the main cache's blocks
    have hpc2 : pc = 2471 := hpcE
    have hmw0 : Index.MainW P L g c i0 := hct0
    obtain rfl : iv = i0 := Index.mainW_inj hctv hmw0
    obtain ⟨hM, -⟩ := hV
    obtain ⟨h0, -⟩ := hok
    obtain ⟨a', ha'⟩ := Index.noUbq_pairVal hp ⟨.stA, el, ac, c⟩ rfl (.inl rfl) t1 ins _ o'
      hat' hinv.1 hc' hq hf
    have hbs : bs = (Value.bits 32 (Index.ixStW P ⟨.stA, el, ac, c⟩)).toBytes :=
      (Kind.wr.inj ha').2
    have hel2 : el < 2 := by simpa [IxSite.elems] using hel
    have hMn : Index.nMain c.l0 = FlashMlaSparseDecodeH64.numOrigBlocks
        (P.topkLen (ctaidY L g)) := nMain_lane hp h0
    have hbnd := (Index.nMain_bnd c.l0).2.1
    have hlt := hmw0.1
    have hmin : Index.nMin c.l0 c.l1 ≤ Index.nMain c.l0 := Nat.min_le_left _ _
    have hl2 : Index.lane2 L g < 64 := by
      have := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
      simp only [Index.lane2]; omega
    refine ⟨.inl hpc2, iv, el, Index.ixStW P ⟨.stA, el, ac, c⟩, hel2, ?_, hbs,
      fun _ => ⟨by omega, ?_⟩,
      fun h => absurd h (by omega)⟩
    · rw [hS, hn']
      simp [Index.stDone]
    · rcases (show el = 0 ∨ el = 1 by omega) with rfl | rfl
      · simp only [Index.ixStW, ↓reduceIte]
        refine stored_main hp (hM.1) ?_ (h0.trans hlenA) (by omega)
        have e1 := addi_negW (a := Index.lane2 L g + 1 + 64 * iv) (k := 1) (by omega) (by omega)
        rw [show Index.lane2 L g + 1 + 64 * iv - 1 = 64 * iv + Index.lane2 L g by omega] at e1
        rw [hM.2.2]
        exact e1
      · simp only [Index.ixStW, show ¬ (1 = 0) by omega, ↓reduceIte]
        refine stored_main hp (hM.2.1) ?_ (h0.trans hlenA) (by omega)
        rw [hM.2.2, show Index.lane2 L g + 1 + 64 * iv = 64 * iv + Index.lane2 L g + 1 by omega]
  case stB => -- pc = 2560, the extra cache's blocks
    have hpc2 : pc = 2560 := hpcE
    have hxw0 : Index.XW L g c i0 := hct0
    obtain rfl : iv = i0 := Index.xw_inj hctv hxw0
    obtain ⟨hE0, -⟩ := hV
    obtain ⟨h0, h1⟩ := hok
    obtain ⟨hMR, hge, hlr, -, -, hxa⟩ := hxw0
    obtain ⟨a', ha'⟩ := Index.noUbq_pairVal hp ⟨.stB, el, ac, c⟩ rfl (.inr rfl) t1 ins _ o'
      hat' hinv.1 hc' hq hf
    have hbs : bs = (Value.bits 32 (Index.ixStW P ⟨.stB, el, ac, c⟩)).toBytes :=
      (Kind.wr.inj ha').2
    have hel2 : el < 2 := by simpa [IxSite.elems] using hel
    have hMn : Index.nMain c.l0 = FlashMlaSparseDecodeH64.numOrigBlocks
        (P.topkLen (ctaidY L g)) := nMain_lane hp h0
    have hrl := Index.rounds_lt c.l0 c.l1
    have hl2 : Index.lane2 L g < 64 := by
      have := Nat.mod_lt (tidOf L g) (show 0 < 32 by norm_num)
      simp only [Index.lane2]; omega
    have hxa' : c.xa = W (Index.lane2 L g + 64 + 64 * (iv - Index.nMain c.l0)) := by
      rw [hxa, ixXa0_val hp g, toNat_W (by omega)]
      show W _ = W _
      rw [Nat.mod_eq_of_lt (by simp only [Index.lane2] at hl2 ⊢; omega)]
      simp only [Index.lane2]
      rw [show tidOf L g % 32 * 2 = 2 * (tidOf L g % 32) by omega]
    refine ⟨.inr hpc2, iv, el, Index.ixStW P ⟨.stB, el, ac, c⟩, hel2, ?_, hbs,
      fun h => absurd h (by omega),
      fun _ => ⟨by omega, ?_⟩⟩
    · rw [hS, hn']
      simp [Index.stDone]
    · rw [← hMn]
      rcases (show el = 0 ∨ el = 1 by omega) with rfl | rfl
      · simp only [Index.ixStW, ↓reduceIte]
        refine stored_extra hp (hE0.1) ?_ (h1.trans hlenB) (by omega)
        have e1 := addi_negW (a := Index.lane2 L g + 64 + 64 * (iv - Index.nMain c.l0)) (k := 64)
          (by omega) (by omega)
        rw [show Index.lane2 L g + 64 + 64 * (iv - Index.nMain c.l0) - 64 =
          64 * (iv - Index.nMain c.l0) + Index.lane2 L g by omega] at e1
        rw [hxa']
        exact e1
      · simp only [Index.ixStW, show ¬ (1 = 0) by omega, ↓reduceIte]
        refine stored_extra hp (hE0.2) ?_ (h1.trans hlenB) (by omega)
        have e1 := addi_negW (a := Index.lane2 L g + 64 + 64 * (iv - Index.nMain c.l0)) (k := 63)
          (by omega) (by omega)
        rw [show Index.lane2 L g + 64 + 64 * (iv - Index.nMain c.l0) - 63 =
          64 * (iv - Index.nMain c.l0) + Index.lane2 L g + 1 by omega] at e1
        rw [hxa']
        exact e1

  all_goals
    exfalso
    rcases hE with ⟨a', bs', h, -, hs'⟩ | ⟨f, h⟩
    · obtain ⟨rfl, rfl⟩ := Kind.wr.inj h
      omega
    · cases h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
-- Merged from Bar.lean
/-! # The index warp's named barrier

`barRow_index`: the only named-barrier event of the index code is the CTA barrier
`barrier.sync 12` at pc 2585 over the whole CTA (384 threads, so the event records no count),
fired from the index state at its `bar` site (`index_at`, the shape table `Index/Ev.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof RoleView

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
open PTX PTX.Proof MbarRow RoleView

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
open PTX PTX.Proof MbarRow RoleView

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
    simp [MbarRow.Names] at hm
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
      simp only [MbarRow.Names] at hm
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
    simp only [MbarRow.Names] at hm
    have hl' : l = loc L g (.coordReady (slot4 i)) := by
      rw [hm, Index.ready_loc hp, hsl]
    exact .readyArrive (by first | exact .inl rfl | exact .inr rfl) (by rw [harrs]; exact hl')
      (by rw [hm]; rfl)
  | lenA | lenB =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | pre | pf | xpre | xpf =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | sA1 | sA2 | sB1 | sB2 =>
    rcases hk with ⟨_, _, _, _, _, hk⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | stA | stB | bA | bB =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · subst hk; simp [MbarRow.Names] at hm
    · exact absurd hk (hub f)
  | bar | exit =>
    simp only [Index.EvK] at hk
    subst hk; simp [MbarRow.Names] at hm

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end
