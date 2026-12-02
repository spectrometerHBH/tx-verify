-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexLive
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowView
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.FollowStep
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.StrictWalkC
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Gather
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.IndexRecvVal
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Measure

section

public section

/-! # The index warp's time facts

**The role's lemma table** (channel: producer early / waiter / producer exit). Common
hypotheses: `hp : Pre P L m`, `hX : Consistent L kernel Assumptions.all m X`, `hFw : Follow P L X`;
a producer lane `g` additionally `hw : MbarRow.warp L g = 7`, `hc : g / L.block = c`, and for the
early fact `hub : ¬ HasUb X`, `hg : g < L.threads`; an exit fact `hx : X.get (g, k) = some ⟨pc,
.exit⟩`. A waiter is given by `hn : VProgress.NextEv L kernel Assumptions.all m X g ⟨pc, .wait
(mbarLoc L c F) p ok acq sc⟩`. `R = blocksOf P L c`; `A`, `u` the lane's arrivals on, successful
polls of, the slot's object (`arrivals`, `okPolls` over `X.tr g`); `t` is
`V5.Progress.threadTime (timed P L) X g`; the slots are those of `Lib/Slots.lean`.

* `valid_coord_free[j]` (waits 2446, 2534): waiter `ix_cfWait` (`hpc : pc = 2446 ∨ pc = 2534`,
  no other hypothesis): `warp L g = 7 ∧ g / L.block = c ∧ u < ringUses 4 j R ∧
  cfWait (4u + j) ≤ t` (block `4u + j` waits for block `4u + j - 4`'s frees); producers wg0 and
  the TMA lane.
* `valid_coord_ready[j]` (arrivals 2476, 2565): early `ix_crEarly`
  (`A < ringUses 4 j R → t ≤ crArr (4A + j)`), exit `ix_crExit` (`ringUses 4 j R ≤ A`);
  waiters wg0 and the TMA lane (`tma_crWait`).
* named barrier 12 (pc 2585): `ix_barSlot` (`hp`, `hFw`; `hn : NextEv … g e`, `e.pc = 2585`, `e`
  not a fault):
  `warp L g = 7 ∧ t = endSlot`.

The state does not hold its block: it is the block of the counts (`Index.blockOf`, the arrivals on
`valid_coord_ready`), the reference invariant's block `i` (`Index.RingCounts`), whose loops'
counters (`Index.Ctr`) put a wait or an arrival below the CTA's block count and the barrier and the
exit at it (`Index.ctr_blk_lt`; the lane's length words are the launch's, `ix_rounds`). The
producers' facts come from one view of the lane's last state (`ix_end`): a startup, head or
set-up state (time at most `142`), a block-`b` state at `frame b + x` (`x ≤ 12`) with `b`
arrivals' worth of counts, or the barrier or exit with every block's (`ix_step`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

/-- No undefined behaviour in the glued ledger: none in the role's. -/
private theorem ub_idx {k : Nat} (h : ((X.tr g).take k).countP (cls .ub) = 0) :
    ((X.tr g).take k).countP (Index.cls .ub) = 0 :=
  List.countP_eq_zero.mpr fun f hf hc => List.countP_eq_zero.mp h f hf (by
    obtain ⟨pc, kd⟩ := f
    cases kd with
    | wait l q ok a sc => cases ok <;> simp_all [Index.cls, Index.kindOf, cls]
    | _ => simp_all [Index.cls, Index.kindOf, cls])

/-- No undefined behaviour in any prefix. -/
private theorem ub_none (hub : ¬ HasUb X) (i : Nat) : ((X.tr g).take i).countP (cls .ub) = 0 :=
  List.countP_eq_zero.mpr fun f hf hcl => hub (by
    obtain ⟨j, -, hj⟩ := get_lt_of_mem_take hf
    obtain ⟨pc, kd⟩ := f
    cases kd <;> simp [cls] at hcl
    exact ⟨(g, j), pc, _, hj⟩)

/-- A state's counts on the role's classes at prefix `i`. -/
private def ixc (X : Execution) (g i : Nat) : Index.Cnt → Nat :=
  fun c => ((X.tr g).take i).countP (Index.cls c)

/-- The arrivals on `valid_coord_ready` after `b` blocks. -/
private abbrev Arr (L : Launch) (g : Nat) (n : Index.Cnt → Nat) (b : Nat) : Prop :=
  ∀ s : Fin 4, n (.arrive (loc L g (.coordReady s))) = ringUses 4 s.val b

/-- **The index lane at its wait on `coordFree j`** (pcs 2446, 2534): it is a lane of warp 7 of
CTA `c`, and is no earlier than `cfWait` of the block of its use. -/
theorem ix_cfWait (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c p pc : Nat} {j : Fin 4} {ok acq : Bool} {sc : MbarScope}
    (hpc : pc = 2446 ∨ pc = 2534)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨pc, .wait (mbarLoc L c (.coordFree j)) p ok acq sc⟩) :
    warp L g = 7 ∧ g / L.block = c ∧
    okPolls (mbarLoc L c (.coordFree j)) (X.tr g) < ringUses 4 j.val (blocksOf P L c) ∧
    cfWait (4 * okPolls (mbarLoc L c (.coordFree j)) (X.tr g) + j.val) ≤
      V5.Progress.threadTime (timed P L) X g := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := next_state hp hFw hn (fun _ h => by cases h)
  obtain ⟨d, n, rfl, hR, hE, hw⟩ := index_state hJ hi hev hpcσ
    ⟨by simp only; omega, by simp only; omega⟩
  have hu : ((X.tr g).take (X.tr g).length).countP (cls .ub) = 0 :=
    (state_count hσ .ub).symm.trans (next_ub hn hσ)
  have hu' : n (.index .ub) = 0 := (state_count hσ (.index .ub)).trans (ub_idx hu)
  obtain ⟨i, -, hslot, -, hrc, hct, -⟩ := hR (next_ub hn hσ) hu'
  have h1 : pc = d.site.pc := hE.1
  have hs : d.site = .wA ∨ d.site = .wB := by
    cases hsd : d.site <;> rw [hsd] at h1 <;> simp only [IxSite.pc] at h1 <;>
      first | omega | simp
  have hK : Index.PollEv L g (Index.freeW L d.c) (ixParW d.c.par)
      ⟨pc, .wait (mbarLoc L c (.coordFree j)) p ok acq sc⟩ := by
    obtain ⟨-, hK⟩ := hE
    rcases hs with h | h <;> simpa only [Index.EvK, h] using hK
  rcases hK with ⟨ok', hk⟩ | ⟨f, hk⟩
  · simp only [Kind.wait.injEq] at hk
    obtain ⟨hl', -⟩ := hk
    have hloc := hl'.trans (Index.free_loc hp d.c)
    simp only [loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at hloc
    obtain ⟨rfl, hf⟩ := hloc
    cases MbarFam.off_inj hf
    have hw0 : Index.incW d.site = 0 := by rcases hs with h | h <;> rw [h] <;> rfl
    rw [hw0] at hrc
    have hP := ix_okPolls hp hX hFw hw (X.tr g).length (loc L g (.coordFree d.c.slot))
    have hc := state_count hσ (.index (.acq (loc L g (.coordFree d.c.slot))))
    simp only at hc
    replace hP := hP.trans hc.symm
    have hr1 := (hrc d.c.slot).1
    simp only at hr1
    rw [hr1, hslot, Nat.add_zero, Index.ring_here, List.take_length] at hP
    simp only [loc] at hP
    have hlt := Index.ctr_blk_lt hct (by rcases hs with h | h <;> rw [h] <;> simp)
    rw [ix_rounds hp hX hσ (by rcases hs with h | h <;> rw [h] <;> simp)
      (by rcases hs with h | h <;> rw [h] <;> simp)] at hlt
    refine ⟨hw, rfl, ?_, ?_⟩
    · rw [hslot, hP]
      simp only [slot4, ringUses]
      omega
    rw [hslot, hP, threadTime_of_state hσ]
    have hb := Index.blockOf_eq (L := L) (g := g) hrc
    have hpl : Index.place L g d (fun c => n (.index c)) ≥ ixBlk0 + stride * i + ixWait := by
      rcases hs with h | h <;>
        simp only [Index.place, Index.placeAt, h, Index.ord, hb, ixWait] <;> omega
    simp only [time, fragTime, wg1Time, indexTime, Index.time, slot4, cfWait, frame,
      loopBase, stride, ixOff, ixWait, ixBlk0, ixOrg, idleBase, roleBase] at hpl ⊢
    omega
  · cases hk

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hw : warp L g = 7)
include hp hX hFw hw

/-- **The time of a state of the lane**, plus `δ` when the machine moves on from it. -/
private theorem ix_step (hub : ¬ HasUb X) (hg : g < L.threads) {Q : Nat → Prop}
    (hpro : ∀ t, t ≤ 142 → Q t)
    (hloop : ∀ i b x, i ≤ (X.tr g).length → b < blocksOf P L (g / L.block) → x ≤ 12 →
      Arr L g (ixc X g i) b → Q (frame b + x))
    (hend : ∀ i, i ≤ (X.tr g).length → Arr L g (ixc X g i) (blocksOf P L (g / L.block)) → False)
    {i δ : Nat} {σ : (thread P L g).D} (hi : i ≤ (X.tr g).length) (hδ : δ ≤ 1)
    (hσ : threadStateAt P L X g i = some (some σ))
    (hmv : δ = 1 → ∀ d n, σ = (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n) →
      d.site ≠ .arrA ∧ d.site ≠ .arrB) :
    Q (time P L g σ + δ) := by
  rcases ix_state hp hX hFw hw hg hσ with ht | ⟨d, n, rfl, hR, hel⟩
  · exact hpro _ (by omega)
  have hc : (fun c => n (.index c)) = ixc X g i := funext fun c => state_count hσ (.index c)
  rw [hc] at hR
  obtain ⟨b, hpre, -, -, hrc, hct, -⟩ :=
    hR ((state_count hσ .ub).trans (ub_none hub i)) (ub_idx (ub_none hub i))
  have harr : Arr L g (ixc X g i) b := fun s => (hrc s).2
  have hb : Index.blockOf L g (ixc X g i) = b := by
    unfold Index.blockOf
    rw [harr 0, harr 1, harr 2, harr 3]
    exact Index.ring_sum b
  have ht : time P L g (.inr ⟨.inl .wg1, .inr ⟨.inl .index, d⟩⟩, n) =
      idleBase + Index.placeAt b d.site d.el := by
    show idleBase + Index.placeAt (Index.blockOf L g (fun c => n (.index c))) d.site d.el = _
    rw [hc, hb]
  have hmv' := fun h => hmv h d n rfl
  rw [ht]
  have hR' := ix_rounds hp hX hσ
  obtain ⟨site, el, ac, c⟩ := d
  simp only at hel hpre hct hmv' hR' ⊢
  have hbase : idleBase = 103 := rfl
  by_cases hs : site = .lenA ∨ site = .lenB ∨ site = .pre ∨ site = .bar ∨ site = .exit
  · rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hpro _ (by simp only [Index.placeAt]; omega)
    · exact hpro _ (by simp only [Index.placeAt]; omega)
    · obtain rfl := hpre rfl
      exact hpro _ (by simp only [Index.placeAt, Index.ord, ixBlk0, loopBase, ixOff, ixOrg,
        roleBase, idleBase] at *; omega)
    · exact (hend i hi (by rw [← hR' (by simp) (by simp), ← (hct : b = _)]; exact harr)).elim
    · exact (hend i hi (by rw [← hR' (by simp) (by simp), ← (hct : b = _)]; exact harr)).elim
  have hA : site ≠ .lenA := fun h => hs (.inl h)
  have hB : site ≠ .lenB := fun h => hs (.inr (.inl h))
  have hlt : b < blocksOf P L (g / L.block) := by
    rw [← hR' hA hB]
    by_cases hx : site = .xpre
    · subst hx
      obtain ⟨h1, h2, -⟩ := hct
      omega
    · exact Index.ctr_blk_lt hct ⟨hA, hB, fun h => hs (.inr (.inr (.inl h))), hx,
        fun h => hs (.inr (.inr (.inr (.inl h)))), fun h => hs (.inr (.inr (.inr (.inr h))))⟩
  have hpl : Index.placeAt b site el = ixBlk0 + stride * b + Index.ord site + min el 1 := by
    cases site <;> first | rfl | exact absurd (by simp) hs
  have hx : Index.ord site + min el 1 + δ ≤ 12 := by
    by_cases ha : site = .arrA ∨ site = .arrB
    · have h0 : δ = 0 := by
        by_contra h1
        obtain ⟨h2, h3⟩ := hmv' (by omega)
        rcases ha with ha | ha <;> contradiction
      rcases ha with rfl | rfl <;> simp only [IxSite.elems] at hel <;>
        simp only [Index.ord] <;> omega
    · cases site <;> simp only [IxSite.elems] at hel <;> simp only [Index.ord] <;>
        first | omega | exact absurd (.inl rfl) ha | exact absurd (.inr rfl) ha
  rw [hpl]
  have := hloop i b _ hi hlt hx harr
  rw [show idleBase + (ixBlk0 + stride * b + Index.ord site + min el 1) + δ =
    frame b + (Index.ord site + min el 1 + δ) by
      simp only [ixBlk0, frame, loopBase, ixOff, ixOrg, idleBase, roleBase]; omega]
  exact this

/-- **The lane's last state**: the principle behind the producers' facts. -/
private theorem ix_end (hub : ¬ HasUb X) (hg : g < L.threads) {Q : Nat → Prop}
    (hpro : ∀ t, t ≤ 142 → Q t)
    (hloop : ∀ i b x, i ≤ (X.tr g).length → b < blocksOf P L (g / L.block) → x ≤ 12 →
      Arr L g (ixc X g i) b → Q (frame b + x))
    (hend : ∀ i, i ≤ (X.tr g).length → Arr L g (ixc X g i) (blocksOf P L (g / L.block)) → False) :
    Q (V5.Progress.threadTime (timed P L) X g) := by
  refine time_last (hpro 0 (by omega)) (fun σ hs => ?_) (fun σ f hs hf hn => ?_)
  · simpa using ix_step hp hX hFw hw hub hg hpro hloop hend (Nat.le_refl _) (Nat.zero_le 1) hs
      (by omega)
  · refine ix_step hp hX hFw hw hub hg hpro hloop hend (by omega) (Nat.le_refl 1) hs
      fun _ d n hd => ?_
    rw [hd] at hn
    exact ⟨fun h => ix_arr_next (.inl h) hn, fun h => ix_arr_next (.inr h) hn⟩

/-- The arrivals of the lane at prefix `i`: below the trace's, and the role's count. -/
private theorem ix_arr_at (i : Nat) (f : MbarFam) :
    arrivals (loc L g f) ((X.tr g).take i) ≤ arrivals (loc L g f) (X.tr g) ∧
    arrivals (loc L g f) ((X.tr g).take i) = ixc X g i (.arrive (loc L g f)) :=
  ⟨(List.take_sublist i _).countP_le, ix_arrivals hp hX hFw hw i _⟩

/-- **An index lane short of its uses of `valid_coord_ready j` is no later than the arrival slot
of its next use.** -/
theorem ix_crEarly (hub : ¬ HasUb X) (hg : g < L.threads) {c : Nat} {s : Fin 4}
    (hc : g / L.block = c)
    (hlt : arrivals (mbarLoc L c (.coordReady s)) (X.tr g) < ringUses 4 s.val (blocksOf P L c)) :
    V5.Progress.threadTime (timed P L) X g ≤
      crArr (4 * arrivals (mbarLoc L c (.coordReady s)) (X.tr g) + s.val) := by
  subst hc
  have hs := s.isLt
  refine ix_end hp hX hFw hw hub hg (Q := fun t => t ≤ crArr (4 * arrivals
    (mbarLoc L (g / L.block) (.coordReady s)) (X.tr g) + s.val)) (fun t ht => ?_)
    (fun i b x hi _ hx harr => ?_) (fun i hi harr => ?_)
  · simp only [crArr, frame, loopBase, stride, ixOff, ixArr]
    omega
  · obtain ⟨hle, heq⟩ := ix_arr_at hp hX hFw hw i (.coordReady s)
    rw [heq, harr s] at hle
    simp only [loc] at hle
    simp only [ringUses, crArr, frame, loopBase, stride, ixOff, ixArr] at hle ⊢
    omega
  · obtain ⟨hle, heq⟩ := ix_arr_at hp hX hFw hw i (.coordReady s)
    rw [heq, harr s] at hle
    simp only [loc] at hle
    omega

/-- **An index lane that exited has made all its uses of `valid_coord_ready j`.** -/
theorem ix_crExit {c k pc : Nat} {s : Fin 4} (hc : g / L.block = c)
    (hx : X.get (g, k) = some ⟨pc, .exit⟩) :
    ringUses 4 s.val (blocksOf P L c) ≤ arrivals (mbarLoc L c (.coordReady s)) (X.tr g) := by
  subst hc
  obtain ⟨d, hR, hs, hr⟩ := ix_exit_at hp hX hFw hw hx
  obtain ⟨i, -, -, -, hrc, hct, -⟩ := hR (ix_take_noUb hX hx)
  rw [hs] at hrc hct
  have hct' : i = roundsOf d.c.l0 d.c.l1 := hct
  obtain ⟨hle, heq⟩ := ix_arr_at hp hX hFw hw k (.coordReady s)
  have h3 : ixc X g k (.arrive (loc L g (.coordReady s))) = ringUses 4 s.val i := (hrc s).2
  rw [heq, h3, hct', hr] at hle
  simpa only [loc] using hle

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section
-- Merged from StoreWr.lean
/-! # What an index warp write writes, by its size

Every write of the index warp is a coordinate store (four bytes, the bytes of a 32-bit value) or a
validity store (one byte, the byte of an 8-bit value): the site's event table
(`Index.Ev`) leaves the stores as the only writes of the warp's code. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A write of the index warp** writes the bytes of a 32-bit value into four bytes, or those of
an 8-bit value into one. -/
theorem index_wr_bits (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hat : MbarRow.IndexAt L g pc) :
    (∃ z, bs = (Value.bits 32 z).toBytes ∧ a.size = 4) ∨
      ∃ z, bs = (Value.bits 8 z).toBytes ∧ a.size = 1 := by
  have hub : ∀ f, (⟨pc, .wr a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨-, hr1, hr2⟩ := hat
  obtain ⟨d, n, rfl, -⟩ := index_state hJ hi hev hpc ⟨hr1, hr2⟩
  obtain ⟨⟨-, hk⟩, -, hbits, -⟩ := ix_event hp hX hFw he hσ
  obtain ⟨site, el, ac, c⟩ := d
  cases site <;>
    simp only [Index.EvK, Index.Bits, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv,
      Index.StoreEv] at hk hbits
  all_goals try (exfalso; simp at hk; done)
  all_goals
    rcases hk with ⟨a', bs', h, -, hs⟩ | ⟨f, h⟩
    swap
    · cases h
    obtain ⟨rfl, rfl⟩ := Kind.wr.inj h
    obtain ⟨a'', z, h''⟩ := hbits
    obtain ⟨rfl, rfl⟩ := Kind.wr.inj h''
    first | exact .inl ⟨z, rfl, hs⟩ | exact .inr ⟨z, rfl, hs⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Store.lean
/-! # The index lane's writes in order

A lane of warp 7 makes, per block of the ring, two writes of its coordinate pair and, on lanes
`0 mod 4`, one of the validity byte (`Index.StEq`). So the lane's write of element `j` of its
block `4 u + s` (`u` arrivals on `coordReady s` before it; `j = 2` the validity byte) is preceded by
exactly `(2 + [lane % 4 = 0]) (4 u + s) + j` writes of the lane at the index warp's pcs
(`index_wrCount`). It is how the written word of a pair is told from the lane's other writes. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A lane that does not skip the validity byte is a lane `0 mod 4`. -/
private theorem skip_tid (hp : Pre P L m) {g : Nat} (h : ixSkipB L g = false) :
    (L.tidOf g).x % 4 = 0 := by
  by_contra hne
  have := sgB_tid hp g
  simp [Index.sgB, h, hne] at this

/-- **The write count of an index lane's write**: the lane's block `4 u + s` and element `j`. -/
theorem index_wrCount (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hat : MbarRow.IndexAt L g pc) :
    ∃ s : Fin 4, ∃ u j : Nat, ((∃ j' < 2, j = j' ∧ MemRow.WsAcc L (g / L.block)
        (221728 + 256 * s.val + 8 * ((L.tidOf g).x % 32) + 4 * j') 4 a) ∨
      j = 2 ∧ (L.tidOf g).x % 4 = 0 ∧
        MemRow.WsAcc L (g / L.block) (221696 + 8 * s.val + (L.tidOf g).x % 32 / 4) 1 a) ∧
      arrivals (mbarLoc L (g / L.block) (.coordReady s)) ((X.tr g).take k) = u ∧
      okPolls (mbarLoc L (g / L.block) (.coordFree s)) ((X.tr g).take k) = u + 1 ∧
      ((X.tr g).take k).countP idxWr =
        (2 + if (L.tidOf g).x % 4 = 0 then 1 else 0) * (4 * u + s.val) + j := by
  obtain ⟨hw, hr1, hr2⟩ := hat
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he (fun _ h => by cases h)
  obtain ⟨d, n, rfl, hR, ⟨-, hE⟩, -⟩ := index_state hJ hi hev hpc ⟨hr1, hr2⟩
  obtain ⟨-, hel, hsk⟩ := ix_ok hp hX hσ _ n rfl
  obtain ⟨i, -, hsl, -, hc, -, hst⟩ := hR (state_ub hX hσ he)
    ((state_count hσ (.index .ub)).trans (ix_take_noUb hX he))
  have hA : ∀ l, arrivals l ((X.tr g).take k) = n (.index (.arrive l)) := fun l =>
    (ix_arrivals hp hX hFw hw k l).trans (state_count hσ (.index (.arrive l))).symm
  have hP : ∀ l, okPolls l ((X.tr g).take k) = n (.index (.acq l)) := fun l =>
    (ix_okPolls hp hX hFw hw k l).trans (state_count hσ (.index (.acq l))).symm
  have hS : ((X.tr g).take k).countP idxWr = n (.index .st) := by
    refine Eq.trans ?_ (state_count hσ (.index .st)).symm
    refine List.countP_congr fun e _ => ?_
    simp only [cls, Index.cls, Index.inRole, Index.kindOf, idxWr]
    cases e with | mk pc kd =>
      cases kd with
      | wait l q ok a sc => cases ok <;> simp
      | _ => simp
  obtain ⟨site, el, ac, c'⟩ := d
  dsimp only at hsl hc hel hsk
  obtain ⟨hn, -, -⟩ := hst
  have hpl := Index.pair_loc (g := g) hp c'
  have hbl := Index.byte_loc (g := g) hp c'
  simp only [tidOf] at hpl hbl
  have hsg := sgB_tid hp g
  have hcnt : ∀ (hw1 : Index.incW site = 1), ∃ u,
      arrivals (mbarLoc L (g / L.block) (.coordReady c'.slot)) ((X.tr g).take k) = u ∧
        okPolls (mbarLoc L (g / L.block) (.coordFree c'.slot)) ((X.tr g).take k) = u + 1 ∧
        i = 4 * u + c'.slot.val := by
    intro hw1
    rw [hw1] at hc
    obtain ⟨h1, h2⟩ := hc (MbarRow.slot4 i)
    have a1 : n (.index (.arrive (MbarRow.loc L g (.coordReady (MbarRow.slot4 i))))) = i / 4 := by
      exact h2.trans (Index.ring_here i)
    have a2 : n (.index (.acq (MbarRow.loc L g (.coordFree (MbarRow.slot4 i))))) = i / 4 + 1 := by
      exact h1.trans (by rw [Index.ring_succ, Index.ring_here]; simp)
    refine ⟨i / 4, ?_, ?_, ?_⟩
    · rw [hA, hsl]; exact a1
    · rw [hP, hsl]; exact a2
    · rw [hsl]; simp only [MbarRow.slot4]; omega
  have hn' : n (.index .st) = (2 + Index.sgB L g) * i + Index.stDone L g site el := hn
  rw [hsg] at hn'
  cases site <;> simp [Index.EvK, Index.NcEv, Index.PollEv, Index.ShflEv, Index.StoreEv] at hE
  all_goals
    obtain ⟨hl, hsz⟩ := hE
    simp only [IxSite.elems] at hel
  · obtain ⟨u, h1, h2, h3⟩ := hcnt rfl
    refine ⟨c'.slot, u, el, .inl ⟨el, hel, rfl, by
      rw [hl, hpl]; simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]; omega, hsz⟩, h1, h2, ?_⟩
    rw [hS, hn', h3]; simp [Index.stDone]
  · obtain ⟨u, h1, h2, h3⟩ := hcnt rfl
    have hb := skip_tid hp (hsk (by simp))
    refine ⟨c'.slot, u, 2, .inr ⟨rfl, hb, by rw [hl, hbl]; simp [wsLoc, Loc.at], hsz⟩, h1, h2, ?_⟩
    rw [hS, hn', h3]; simp [Index.stDone, hb]
  · obtain ⟨u, h1, h2, h3⟩ := hcnt rfl
    refine ⟨c'.slot, u, el, .inl ⟨el, hel, rfl, by
      rw [hl, hpl]; simp only [wsLoc, Loc.at, Loc.mk.injEq, true_and]; omega, hsz⟩, h1, h2, ?_⟩
    rw [hS, hn', h3]; simp [Index.stDone]
  · obtain ⟨u, h1, h2, h3⟩ := hcnt rfl
    have hb := skip_tid hp (hsk (by simp))
    refine ⟨c'.slot, u, 2, .inr ⟨rfl, hb, by rw [hl, hbl]; simp [wsLoc, Loc.at], hsz⟩, h1, h2, ?_⟩
    rw [hS, hn', h3]; simp [Index.stDone, hb]

private theorem ready_slot' {g c i : Nat} {s : Fin 4}
    (h : mbarLoc L c (.coordReady s) = MbarRow.loc L g (.coordReady (MbarRow.slot4 i))) :
    c = g / L.block ∧ s = MbarRow.slot4 i := by
  simp only [MbarRow.loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
  exact ⟨h.1, MbarFam.coordReady.inj (MbarFam.off_inj h.2)⟩

/-- **The write count of an index lane's arrival**: the arrival on `coordReady s` that follows `u`
earlier ones ends block `4 u + s`, with all its writes made. -/
theorem index_arrCount (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g c i pc : Nat} {s : Fin 4} {sc : MbarScope} (hw : MbarRow.warp L g = 7)
    (he : X.get (g, i) = some ⟨pc, .arrive (mbarLoc L c (.coordReady s)) 0 1 true sc⟩) :
    c = g / L.block ∧ ((X.tr g).take i).countP idxWr =
      (2 + if (L.tidOf g).x % 4 = 0 then 1 else 0) *
        (4 * arrivals (mbarLoc L c (.coordReady s)) ((X.tr g).take i) + s.val + 1) := by
  have hin := ix_inRole hp hX hFw hw he (.inr (.inr (.inr ⟨_, 0, 1, true, sc, rfl⟩)))
  simp only [Index.inRole, decide_eq_true_eq] at hin
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he (fun f h => by cases h)
  obtain ⟨d, n, rfl, hR, ⟨hpcE, hk⟩, -⟩ := index_state hJ hi hev hpc ⟨hin.1, by dsimp only; omega⟩
  obtain ⟨j, -, hsl, -, hc, -, hst⟩ := hR (state_ub hX hσ he)
    ((state_count hσ (.index .ub)).trans (ix_take_noUb hX he))
  have hS : ((X.tr g).take i).countP idxWr = n (.index .st) := by
    refine Eq.trans ?_ (state_count hσ (.index .st)).symm
    refine List.countP_congr fun e _ => ?_
    simp only [cls, Index.cls, Index.inRole, Index.kindOf, idxWr]
    cases e with | mk pc kd =>
      cases kd with
      | wait l q ok a sc => cases ok <;> simp
      | _ => simp
  obtain ⟨site, el, ac, c'⟩ := d
  dsimp only at hsl hc
  obtain ⟨hn, -, -⟩ := hst
  rw [ix_arrivals hp hX hFw hw]
  have hsg := sgB_tid hp g
  cases site with
  | arrA | arrB =>
    simp only [Index.EvK, Kind.arrive.injEq] at hk
    have hl : mbarLoc L c (.coordReady s) = MbarRow.loc L g (.coordReady (MbarRow.slot4 j)) := by
      rw [hk.1, Index.ready_loc hp, hsl]
    obtain ⟨rfl, rfl⟩ := ready_slot' hl
    obtain ⟨-, h2⟩ := hc (MbarRow.slot4 j)
    have h3 : ((X.tr g).take i).countP (Index.cls (.arrive (MbarRow.loc L g
        (.coordReady (MbarRow.slot4 j))))) = j / 4 :=
      (state_count hσ (.index (.arrive (MbarRow.loc L g
        (.coordReady (MbarRow.slot4 j)))))).symm.trans (h2.trans (Index.ring_here j))
    have h4 : 4 * (j / 4) + (MbarRow.slot4 j).val = j := by simp only [MbarRow.slot4]; omega
    have hn' : n (.index .st) = (2 + Index.sgB L g) * j + (2 + Index.sgB L g) := hn
    refine ⟨rfl, ?_⟩
    rw [h3, hS, hn', h4, hsg]; ring
  | lenA | lenB | pre | pf | xpre | xpf | wA | wB | sA1 | sA2 | sB1 | sB2 | stA | stB | bA
    | bB =>
    simp [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv, Index.StoreEv] at hk
  | bar | exit => simp [Index.EvK] at hk

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from ValidByte.lean
/-! # The validity bytes the index lane stores

A validity store of the index warp (pc `2474`, the main cache's blocks, or `2563`, the extra
cache's) writes the byte of an 8-bit word of the lane's block `r`: the lane `%tid.x % 4 = 0` of
quad `o = lane / 4` stores, as the third store of its block (`3 r + 2` stores before it), the
byte whose bit `i` is `slotValid` of position `64 r + 8 o + i` of the main cache (of the extra
cache, `64 (r - M) + 8 o + i`, `M` the main cache's blocks). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The quad's lane `g + i / 2` is in the CTA of `g`, its place in the byte is `i`. -/
private theorem vbit_pos (hp : Pre P L m) {g i : Nat} (hm4 : tidOf L g % 4 = 0) (hi : i < 8) :
    ctaidY L (g + i / 2) = ctaidY L g ∧ ctaidX L (g + i / 2) = ctaidX L g ∧
      ∀ b, 64 * b + Index.lane2 L (g + i / 2) + i % 2 = 64 * b + 8 * (tidOf L g % 32 / 4) + i := by
  have ht := tidOf_eq hp g
  have ht' := tidOf_eq hp (g + i / 2)
  have hc : ctaOf L (g + i / 2) = ctaOf L g := by simp only [ctaOf, hp.block]; omega
  refine ⟨by simp only [ctaidY, hc], by simp only [ctaidX, hc], fun b => ?_⟩
  simp only [Index.lane2]
  omega

private theorem vbit_main (hp : Pre P L m) {g i b : Nat} (hm4 : tidOf L g % 4 = 0) (hi : i < 8)
    (hb : b < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) :
    vbit P L (g + i / 2) b (i % 2) = true ↔
      slotValid P (ctaidY L g) (ctaidX L g) false (64 * b + 8 * (tidOf L g % 32 / 4) + i) := by
  obtain ⟨e1, e2, e3⟩ := vbit_pos hp hm4 hi
  simp only [vbit, e1, hb, ↓reduceIte, e2, e3, decide_eq_true_eq]

private theorem vbit_extra (hp : Pre P L m) {g i b : Nat} (hm4 : tidOf L g % 4 = 0) (hi : i < 8)
    (hb : FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) ≤ b) :
    vbit P L (g + i / 2) b (i % 2) = true ↔
      slotValid P (ctaidY L g) (ctaidX L g) true
        (64 * (b - FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) +
          8 * (tidOf L g % 32 / 4) + i) := by
  obtain ⟨e1, e2, e3⟩ := vbit_pos hp hm4 hi
  simp only [vbit, e1, show ¬ b < FlashMlaSparseDecodeH64.numOrigBlocks
    (P.topkLen (ctaidY L g)) from by omega, ↓reduceIte, e2, e3, decide_eq_true_eq]

/-- **The validity byte of an index lane's store**: block `r`, quad `o`, the validity of the
slots at the positions of the quad's eight. -/
theorem index_validByte (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {a : Acc} {bs : List Byte}
    (he : X.get (g, k) = some ⟨pc, .wr a bs⟩) (hat : MbarRow.IndexAt L g pc)
    (hsz : a.size = 1) :
    (pc = 2474 ∨ pc = 2563) ∧ ∃ r z, ((X.tr g).take k).countP idxWr = 3 * r + 2 ∧
      tidOf L g % 4 = 0 ∧
      bs = (Value.bits 8 z).toBytes ∧
      (pc = 2474 → r < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) ∧
        ∀ i < 8, (z.toNat.testBit i = true ↔
          slotValid P (ctaidY L g) (ctaidX L g) false (64 * r + 8 * (tidOf L g % 32 / 4) + i))) ∧
      (pc = 2563 → FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) ≤ r ∧
        ∀ i < 8, (z.toNat.testBit i = true ↔
          slotValid P (ctaidY L g) (ctaidX L g) true
            (64 * (r - FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) +
              8 * (tidOf L g % 32 / 4) + i))) := by
  have hub : ∀ f, (⟨pc, .wr a bs⟩ : Event).kind ≠ .ub f := fun f h => by cases h
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨hw, hr1, hr2⟩ := hat
  obtain ⟨d, n, rfl, hR, ⟨hpcE, hE⟩, -⟩ := index_state hJ hi hev hpcσ ⟨hr1, by dsimp only; omega⟩
  have hx := V5.Frame.lt_of_get hX he
  have hw7 : warpOf L g = 7 := hw
  obtain ⟨hok, hel, hsk⟩ := ix_ok hp hX hσ _ n rfl
  obtain ⟨-, -, -, t1, o', hgood, hq, hes⟩ := ix_strictAt hp hX hFw he hσ
  obtain ⟨ins, hc', hf⟩ := thread_fired_of_good hp hgood hes
  obtain ⟨hat', hinv⟩ := hgood
  have hS : ((X.tr g).take k).countP idxWr = n (.index .st) := by
    refine Eq.trans ?_ (state_count hσ (.index .st)).symm
    refine List.countP_congr fun e _ => ?_
    simp only [cls, Index.cls, Index.inRole, Index.kindOf, idxWr]
    cases e with | mk pc kd =>
      cases kd with
      | wait l q ok a sc => cases ok <;> simp
      | _ => simp
  have hsite : d.site = .bA ∨ d.site = .bB := by
    obtain ⟨site, el, ac, c⟩ := d
    dsimp only
    cases site <;> simp only [Index.EvK, Index.NcEv, Index.NcAt, Index.PollEv, Index.ShflEv,
      Index.StoreEv] at hE <;> try (first | exact .inl rfl | exact .inr rfl)
    all_goals
      exfalso
      first
        | (simp at hE; done)
        | (rcases hE with ⟨a', bs', h, -, hs'⟩ | ⟨f, h⟩
           · obtain ⟨rfl, rfl⟩ := Kind.wr.inj h
             omega
           · cases h)
  have hm4 : tidOf L g % 4 = 0 := by
    have h1 := hsk hsite
    have h2 := sgB_tid hp g
    simp only [Index.sgB, h1, Bool.false_eq_true, ↓reduceIte] at h2
    simp only [tidOf]
    by_contra hne
    simp [hne] at h2
  obtain ⟨b, hst, hMo, hEo, hbits⟩ :=
    ix_byteBits hp hX hFw (noUbBefore_of_get hX he) hσ hx hw7 hsite hm4
  obtain ⟨a', ha'⟩ := Index.noUbq_byteVal d rfl hsite t1 ins _ o' hat' hinv.1 hc' hq hf
  have hbs : bs = (Value.bits 8 (truncBits 8 (Index.ixByteW L g d))).toBytes := (Kind.wr.inj ha').2
  have hpc : pc = 2474 ∨ pc = 2563 := by
    rcases hsite with h | h <;> rw [h] at hpcE <;> simp [IxSite.pc] at hpcE <;> omega
  refine ⟨hpc, b, truncBits 8 (Index.ixByteW L g d), by rw [hS, hst], hm4, hbs, fun h => ?_,
    fun h => ?_⟩
  · have hA : d.site = .bA := by
      rcases hsite with h' | h'
      · exact h'
      · rw [h'] at hpcE
        simp [IxSite.pc] at hpcE
        omega
    obtain ⟨hlt, -⟩ := hMo hA
    exact ⟨hlt, fun i hi => (by rw [hbits i hi]; exact vbit_main hp hm4 hi hlt)⟩
  · have hB : d.site = .bB := by
      rcases hsite with h' | h'
      · rw [h'] at hpcE
        simp [IxSite.pc] at hpcE
        omega
      · exact h'
    obtain ⟨hge, -⟩ := hEo hB
    exact ⟨hge, fun i hi => (by rw [hbits i hi]; exact vbit_extra hp hm4 hi hge)⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end
