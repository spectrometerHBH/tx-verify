-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsCorrMma
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsMmaEv
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsPollColl
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsRoles
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftAccept
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftRegs
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsStoreCorr
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWarps
public import Kernels.FlashAttn4Fwd.Proof.Ref.Follow
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderMmaTrace
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Safety.Kernel
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.Protocol.Region
public import Lemmas.Tcgen05.MmaObservedReads
public import Lemmas.Tensor.BoxWrite
public import Lemmas.Tensor.TensorSwizzle

public section

-- (merged from Ref.FactsMmaRead)
/-! # The MMA warp's operand reads of the rings

A byte an MMA reads lies in the region of the Q stage or KV slot its block's descriptor names,
in a CTA of the thread's pair (`mma_read_region`). The regions of the full barriers are
disjoint (`region_inj`), so a byte of full barrier `b`'s region is read by an MMA of a block
whose operand is `b`'s. At that MMA the thread has polled `b` for the use the block reads and
has not yet released that use (`Counts.qFull`, `Counts.kvFull`, `Counts.qEmpty`,
`Counts.kvEmpty`; `RingFacts.read`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The regions of two full barriers that share a byte are one. -/
theorem region_inj {c c' : Nat} {b b' : FBar} {l : Loc} (hb : b.isFull) (hb' : b'.isFull)
    (h : InRegion L c b l) (h' : InRegion L c' b' l) : b = b' := by
  obtain ⟨-, -, h1, h2⟩ := h
  obtain ⟨-, -, h1', h2'⟩ := h'
  cases b <;> simp [FBar.isFull] at hb <;> cases b' <;> simp [FBar.isFull] at hb' <;>
    simp only [FBar.regionOff, FBar.regionSize] at h1 h2 h1' h2' <;>
    rename_i x y <;> first
      | (congr 1; ext; omega)
      | omega

theorem slots_le_succ {R U N : Nat} (hR : R ≤ U) (hU : U < N) (s : Fin 6)
    (hs : U % 6 = s.val) : Mma.slots R s + 1 ≤ Mma.slots N s :=
  le_trans (Nat.add_le_add_right (slots_mono hR s) 1) (slots_succ_le hU s hs)

/-- An election of the full mask that returned the lane before an MMA state. -/
theorem MmaSt.leadAt {g k : Nat} {d : Mma.D} {b j : Fin 8} (h : MmaSt L X g k d b j) :
    LeadAt L X g k := by
  obtain ⟨e, he, inst, hk⟩ := h.counts.elected (by rw [h.site]; rfl)
  obtain ⟨j', hj, hget⟩ := mem_take_get he
  exact ⟨j', hj, e.pc, inst, by show (X.tr g)[j']? = _; rw [show (X.tr g)[j']? = some e from hget,
    ← show e.kind = _ from hk]⟩

/-- **The field `RingFacts.read`.** -/
theorem RingFacts_read (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k c : Nat} {b : FBar} {isB : Bool} {idx : Nat} {l : Loc}
    (hc : AsyncCovers X (g, k) (.mmaRead isB idx) l) (hb : b.isFull) (hr : InRegion L c b l) :
    PairTc X (g, k) ∧ warpOf L g = 12 ∧ ctaOf L g = 2 * (c / 2) ∧ LeadAt L X g k ∧
      ((X.tr g).take k).countP (commitsTo (b.partner.loc L (ctaOf L g))) + 1 ≤
        okPolls (b.loc L (ctaOf L g)) ((X.tr g).take k) := by
  obtain ⟨d, b', j, h, hA, hcta, hreg⟩ := mma_read_region hpre hX ht hc
  have hfull : (Mma.readBar L d b' isB).isFull := by
    unfold Mma.readBar
    split_ifs <;> rfl
  obtain rfl := region_inj hb hfull hr hreg
  have hc' : c = l.cta := hr.2.1.symm
  have hr0 := h.item.2
  simp only [Mma.rank] at hr0
  refine ⟨.inl ⟨_, _, _, _, h.issue, by rw [Mma.mmaSpec_desc]; split <;> rfl⟩, h.warp, ?_,
    h.leadAt, ?_⟩
  · simp only [ctaOf, Mma.pairLo] at hcta ⊢
    omega
  have hJ := h.counts
  have hL := h.leadTake
  have htr := h.tripAt
  obtain ⟨site, i, tt, base⟩ := d
  have hs := h.site
  simp only at hs htr hJ hA ⊢
  subst hs
  cases isB
  · have hp := hA rfl
    change ((X.tr g).take k).countP (commitsTo (Mma.bar L g (.qEmpty (Mma.mmaStage b')))) + 1 ≤
      okPolls (Mma.bar L g (.qFull (Mma.mmaStage b'))) _
    rw [hJ.qEmpty hL, hJ.qFull]
    fin_cases b' <;> simp [Mma.isPv] at hp <;> fin_cases j <;>
      simp [Mma.cnt, Mma.qeA, Mma.qA, Mma.mmaStage, Mma.Site.after, Mma.Site.ord, Mma.mmaOrd,
        Mma.isPv]
  · cases hpv : Mma.isPv b'
    · simp only [Mma.readBar, hpv, Bool.false_eq_true, ↓reduceIte]
      change ((X.tr g).take k).countP (commitsTo (Mma.bar L g (.kvEmpty (Mma.kSlot L _ b')))) +
        1 ≤ okPolls (Mma.bar L g (.kvFull (Mma.kSlot L _ b'))) _
      rw [hJ.kvEmpty hL, hJ.kvFull]
      apply slots_le_succ (U := Mma.kvUse L i (if b'.val < 2 then 0 else 2 + 2 * tt))
      · fin_cases b' <;> simp [Mma.isPv] at hpv <;> fin_cases j <;>
          simp [Mma.cnt, Mma.relA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
            Mma.mmaOrd, Mma.isPv, Mma.kvUse, Mma.kvBase] <;> omega
      · fin_cases b' <;> simp [Mma.isPv] at hpv <;> fin_cases j <;>
          simp [Mma.cnt, Mma.kvA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
            Mma.mmaOrd, Mma.isPv, Mma.kvUse, Mma.kvBase] <;> omega
      · simp only [Mma.kSlot, Mma.slotOf, Mma.kvSlot]
        split_ifs <;> rfl
    · simp only [Mma.readBar, hpv, ↓reduceIte]
      change ((X.tr g).take k).countP (commitsTo (Mma.bar L g (.kvEmpty (Mma.vSlot L _)))) +
        1 ≤ okPolls (Mma.bar L g (.kvFull (Mma.vSlot L _))) _
      rw [hJ.kvEmpty hL, hJ.kvFull]
      apply slots_le_succ (U := Mma.kvUse L i (1 + 2 * tt))
      · fin_cases b' <;> simp [Mma.isPv] at hpv <;> fin_cases j <;>
          simp [Mma.cnt, Mma.relA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
            Mma.mmaOrd, Mma.isPv, Mma.kvUse, Mma.kvBase] <;> omega
      · fin_cases b' <;> simp [Mma.isPv] at hpv <;> fin_cases j <;>
          simp [Mma.cnt, Mma.kvA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
            Mma.mmaOrd, Mma.isPv, Mma.kvUse, Mma.kvBase] <;> omega
      · rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsMmaCoverBytes)
/-! # Every byte of a ring region is an MMA step's operand byte

The 128-byte swizzle is an involution that keeps a byte's 128-byte row (`offset_involutive`,
`offset_row`), so a byte at offset `q` of a swizzled box is the image of `offset q`, whose row and
column give the operand coordinates. With the step starts of the descriptors
(`kStepStart`, `qStepStart`, `vStepStart`) and the byte formulas of the operands
(`SmemElements.qk_b_byteLoc`, `qk_a_byteLoc`, `pv_b_byteLoc`), each byte of a K slot, a Q stage or
a V slot, in either CTA of the pair, is read by some step `j < 8` at some operand index
(`Mma.k_cover`, `Mma.q_cover`, `Mma.v_cover`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch}

/-- A byte of a K-major box of `R` rows: the swizzle image of a row and a column. -/
theorem kbox_cover (base q R : Nat) (hq : q < 128 * R) :
    ∃ y < R, ∃ jj < 4, ∃ k < 16, ∃ z < 2,
      TensorSwizzle.offset .b128 base (128 * y + 2 * (16 * jj + k) + z) = q := by
  have hr := TensorSwizzle.offset_row .b128 base q
  refine ⟨TensorSwizzle.offset .b128 base q / 128, by omega,
    TensorSwizzle.offset .b128 base q % 128 / 32, by omega,
    TensorSwizzle.offset .b128 base q % 32 / 2, by omega,
    TensorSwizzle.offset .b128 base q % 2, by omega, ?_⟩
  rw [show 128 * (TensorSwizzle.offset .b128 base q / 128) +
      2 * (16 * (TensorSwizzle.offset .b128 base q % 128 / 32) +
        TensorSwizzle.offset .b128 base q % 32 / 2) + TensorSwizzle.offset .b128 base q % 2 =
      TensorSwizzle.offset .b128 base q by omega, TensorSwizzle.offset_involutive]

/-- A byte of an MN-major box of 128 rows: the swizzle image of a key row and a column. -/
theorem mnbox_cover (base q : Nat) (hq : q < 16384) :
    ∃ jv < 8, ∃ k < 16, ∃ y < 64, ∃ z < 2,
      TensorSwizzle.offset .b128 base (128 * (16 * jv + k) + 2 * y + z) = q := by
  have hr := TensorSwizzle.offset_row .b128 base q
  refine ⟨TensorSwizzle.offset .b128 base q / 128 / 16, by omega,
    TensorSwizzle.offset .b128 base q / 128 % 16, by omega,
    TensorSwizzle.offset .b128 base q % 128 / 2, by omega,
    TensorSwizzle.offset .b128 base q % 2, by omega, ?_⟩
  rw [show 128 * (16 * (TensorSwizzle.offset .b128 base q / 128 / 16) +
      TensorSwizzle.offset .b128 base q / 128 % 16) +
      2 * (TensorSwizzle.offset .b128 base q % 128 / 2) + TensorSwizzle.offset .b128 base q % 2 =
      TensorSwizzle.offset .b128 base q by omega, TensorSwizzle.offset_involutive]

/-- **A byte of a K slot** is read by some step as the B operand of a QK MMA. -/
theorem Mma.k_cover (hal : L.sharedBase % 1024 = 0) (sl : Fin 6) {a r : Nat} (ha : a < 16384)
    (hr : r < 2) :
    ∃ j : Fin 8, ∃ idx, ∀ s : OperandSpec, s.descriptor = SmemElements.qkDesc →
      s.b = kMajorDesc (kStepStart L sl j) →
      s.byteLoc .b idx = some ⟨.shared, if r = 0 then s.lowCta else s.highCta,
        L.sharedBase + (FBar.kvFull sl).regionOff + a⟩ := by
  have hsl := sl.isLt
  obtain ⟨y, hy, jj, hjj, k, hk, z, hz, hoff⟩ :=
    kbox_cover (L.sharedBase + (FBar.kvFull sl).regionOff + 8192 * (a / 8192)) (a % 8192) 64
      (by omega)
  refine ⟨⟨4 * (a / 8192) + jj, by omega⟩, 32 * (64 * r + y) + 2 * k + z, fun s hD hs => ?_⟩
  have hb : (L.sharedBase + (FBar.kvFull sl).regionOff + 8192 * (a / 8192)) % 128 = 0 := by
    simp only [FBar.regionOff]
    omega
  rw [SmemElements.qk_b_byteLoc hD (c := 16 * jj) (by
    rw [hs]
    simp only [kStepStart]
    congr 1
    omega) hb hr hy hk hz, hoff]
  congr 2
  omega

/-- **A byte of a Q stage** is read by some step as the A operand of a QK MMA. -/
theorem Mma.q_cover (hal : L.sharedBase % 1024 = 0) (st : Fin 2) {a r : Nat} (ha : a < 32768)
    (hr : r < 2) :
    ∃ j : Fin 8, ∃ idx, ∀ s : OperandSpec, s.descriptor = SmemElements.qkDesc →
      s.aTmem = none → s.a = kMajorDesc (qStepStart L st j) →
      s.byteLoc .a idx = some ⟨.shared, if r = 0 then s.lowCta else s.highCta,
        L.sharedBase + (FBar.qFull st).regionOff + a⟩ := by
  have hst := st.isLt
  obtain ⟨y, hy, jj, hjj, k, hk, z, hz, hoff⟩ :=
    kbox_cover (L.sharedBase + (FBar.qFull st).regionOff + 16384 * (a / 16384)) (a % 16384) 128
      (by omega)
  refine ⟨⟨4 * (a / 16384) + jj, by omega⟩, 32 * (128 * r + y) + 2 * k + z,
    fun s hD haT hs => ?_⟩
  have hb : (L.sharedBase + (FBar.qFull st).regionOff + 16384 * (a / 16384)) % 128 = 0 := by
    simp only [FBar.regionOff]
    omega
  rw [SmemElements.qk_a_byteLoc hD haT (c := 16 * jj) (by
    rw [hs]
    simp only [qStepStart]
    congr 1
    omega) hb hr hy hk hz, hoff]
  congr 2
  omega

/-- **A byte of a V slot** is read by some step as the B operand of a PV MMA. -/
theorem Mma.v_cover (hal : L.sharedBase % 1024 = 0) (sl : Fin 6) {a r : Nat} (ha : a < 16384)
    (hr : r < 2) :
    ∃ j : Fin 8, ∃ idx, ∀ s : OperandSpec, s.descriptor = SmemElements.pvDesc →
      s.b = mnMajorDesc (vStepStart L sl j) →
      s.byteLoc .b idx = some ⟨.shared, if r = 0 then s.lowCta else s.highCta,
        L.sharedBase + (FBar.kvFull sl).regionOff + a⟩ := by
  have hsl := sl.isLt
  obtain ⟨jv, hjv, k, hk, y, hy, z, hz, hoff⟩ :=
    mnbox_cover (L.sharedBase + (FBar.kvFull sl).regionOff) a ha
  refine ⟨⟨jv, hjv⟩, 32 * (64 * r + y) + 2 * k + z, fun s hD hs => ?_⟩
  have hb : (L.sharedBase + (FBar.kvFull sl).regionOff) % 128 = 0 := by
    simp only [FBar.regionOff]
    omega
  rw [SmemElements.pv_b_byteLoc hD (c := 16 * jv) (by
    rw [hs]
    simp only [vStepStart]
    congr 2
    omega) hb hr hy hk hz, hoff]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsMmaCoverUse)
/-! # The MMAs of a released ring use

A commit to a ring empty barrier releases one use, at its commit site (`commit_state`): the
item's first K (commit 2), a trip's V (commit 4) or K (commit 6), the last V (commit 11), a Q
stage (commits 7, 8). A block of the item reads that use's region: block 0 for the first K,
block 3 for a trip's K, block 2 for a trip's V, block 6 for the last V, block 0 or 1 for Q
stage 0 or 1. Each of its eight steps comes before the commit (`mma_at_val`, from the commit
state's MMA count, `Counts.mmas`), with as many earlier commits to the empty barrier as the
commit (`MmaSt.kvEmpty`, `MmaSt.qEmpty` against `Counts.kvEmpty`, `Counts.qEmpty`;
`commit_use`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The MMAs of the use a commit releases.** -/
theorem commit_use (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g jc pc : Nat} {b : FBar} {sp : TcCommit.Spec}
    (he : X.get (g, jc) = some ⟨pc, .tc (.commit sp)⟩) (hb : b.isFull)
    (hm : sp.mbar = b.partner.loc L (ctaOf L g)) :
    ∃ (b' : Fin 8) (isB : Bool), (isB = false → Mma.isPv b' = false) ∧
      ∀ j : Fin 8, ∃ kR < jc, ∃ d', MmaSt L X g kR d' b' j ∧ Mma.readBar L d' b' isB = b ∧
        ((X.tr g).take kR).countP (commitsTo sp.mbar) =
          ((X.tr g).take jc).countP (commitsTo sp.mbar) := by
  obtain ⟨-, d, c, hJ, hi, hs, hsp, -, -⟩ := commit_state hpre hX ht he
  have hL := (lead_of_site hX hJ (by rw [hs]; rfl)).take jc
  have hbb := commit_bar hsp hm
  have hcnt := hJ.mmas hL
  have htr := hi.trip
  have hn := mma_trips_pos hpre
  obtain ⟨site, i, tt, base⟩ := d
  simp only at hs hbb hcnt htr
  subst hs
  unfold Mma.TripOk at htr
  rw [hm]
  cases b <;> simp [FBar.isFull] at hb <;> simp only [FBar.partner] at hbb ⊢ <;>
    fin_cases c <;> simp [Mma.cBar] at hbb <;> simp [Mma.region] at htr
  · -- commit 7: Q stage 0, block 0 of the item
    subst hbb
    refine ⟨0, false, fun _ => rfl, fun j => ?_⟩
    obtain ⟨k, hk, d', h, hi', -⟩ := mma_at_val hpre hX ht (b := 0) (t := 0) (i := i)
      (by simp [Mma.TripAt]) j.isLt (by
        rw [hcnt]
        simp [Mma.cnt, Mma.mmaA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
          Mma.elCOrd, Mma.blockPos, Mma.blkNum]
        omega)
    refine ⟨k, hk, d', h, by simp [Mma.readBar, Mma.mmaStage], ?_⟩
    have h1 := h.qEmpty rfl 0
    have h2 := hJ.qEmpty hL 0
    unfold ringCommits at h1
    change _ = ((X.tr g).take jc).countP (commitsTo (Mma.bar L g (.qEmpty 0)))
    rw [h1, h2, hi']
    simp [Mma.cnt, Mma.qeA, Mma.Site.after, Mma.Site.ord, Mma.elCOrd]
  · -- commit 8: Q stage 1, block 1 of the item
    subst hbb
    refine ⟨1, false, fun _ => rfl, fun j => ?_⟩
    obtain ⟨k, hk, d', h, hi', -⟩ := mma_at_val hpre hX ht (b := 1) (t := 0) (i := i)
      (by simp [Mma.TripAt]) j.isLt (by
        rw [hcnt]
        simp [Mma.cnt, Mma.mmaA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
          Mma.elCOrd, Mma.blockPos, Mma.blkNum]
        omega)
    refine ⟨k, hk, d', h, by simp [Mma.readBar, Mma.mmaStage], ?_⟩
    have h1 := h.qEmpty rfl 1
    have h2 := hJ.qEmpty hL 1
    unfold ringCommits at h1
    change _ = ((X.tr g).take jc).countP (commitsTo (Mma.bar L g (.qEmpty 1)))
    rw [h1, h2, hi']
    simp [Mma.cnt, Mma.qeA, Mma.Site.after, Mma.Site.ord, Mma.elCOrd]
  · -- commit 2: block 0
    subst hbb
    refine ⟨0, true, fun h => absurd h (by decide), fun j => ?_⟩
    obtain ⟨k, hk, d', h, hi', ht'⟩ := mma_at_val hpre hX ht (b := 0) (t := 0) (i := i)
      (by simp [Mma.TripAt]) j.isLt (by
        rw [hcnt]
        simp [Mma.cnt, Mma.mmaA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
          Mma.elCOrd, Mma.blockPos, Mma.blkNum]
        omega)
    refine ⟨k, hk, d', h, by simp [Mma.readBar, Mma.isPv, Mma.kSlot, hi'], ?_⟩
    have h1 := h.kvEmpty (Mma.slotOf L i 0)
    have h2 := hJ.kvEmpty hL (Mma.slotOf L i 0)
    unfold ringCommits at h1
    change _ = ((X.tr g).take jc).countP (commitsTo (Mma.bar L g (.kvEmpty (Mma.slotOf L i 0))))
    rw [h1, h2, hi', ht']
    simp only [Mma.cnt, Mma.relA, Mma.rv, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
      Mma.Site.ord, Mma.elCOrd]
    norm_num
    simp only [Mma.slots, Mma.slotOf, Mma.kvSlot, Mma.kvUse, Mma.kvBase]
    ring_nf
  · -- commit 4: block 2
    subst hbb
    refine ⟨2, true, fun h => absurd h (by decide), fun j => ?_⟩
    obtain ⟨k, hk, d', h, hi', ht'⟩ := mma_at_val hpre hX ht (b := 2) (t := tt) (i := i)
      (by simp [Mma.TripAt]; omega) j.isLt (by
        rw [hcnt]
        simp [Mma.cnt, Mma.mmaA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
          Mma.elCOrd, Mma.blockPos, Mma.blkNum]
        omega)
    refine ⟨k, hk, d', h, by simp [Mma.readBar, Mma.isPv, Mma.vSlot, hi', ht'], ?_⟩
    have h1 := h.kvEmpty (Mma.slotOf L i (1 + 2 * tt))
    have h2 := hJ.kvEmpty hL (Mma.slotOf L i (1 + 2 * tt))
    unfold ringCommits at h1
    change _ = ((X.tr g).take jc).countP
      (commitsTo (Mma.bar L g (.kvEmpty (Mma.slotOf L i (1 + 2 * tt)))))
    rw [h1, h2, hi', ht']
    simp only [Mma.cnt, Mma.relA, Mma.rv, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
      Mma.Site.ord, Mma.elCOrd]
    norm_num
    simp only [Mma.slots, Mma.slotOf, Mma.kvSlot, Mma.kvUse, Mma.kvBase]
    ring_nf
  · -- commit 6: block 3
    subst hbb
    refine ⟨3, true, fun h => absurd h (by decide), fun j => ?_⟩
    obtain ⟨k, hk, d', h, hi', ht'⟩ := mma_at_val hpre hX ht (b := 3) (t := tt) (i := i)
      (by simp [Mma.TripAt]; omega) j.isLt (by
        rw [hcnt]
        simp [Mma.cnt, Mma.mmaA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
          Mma.elCOrd, Mma.blockPos, Mma.blkNum]
        omega)
    refine ⟨k, hk, d', h, by simp [Mma.readBar, Mma.isPv, Mma.kSlot, hi', ht'], ?_⟩
    have h1 := h.kvEmpty (Mma.slotOf L i (2 + 2 * tt))
    have h2 := hJ.kvEmpty hL (Mma.slotOf L i (2 + 2 * tt))
    unfold ringCommits at h1
    change _ = ((X.tr g).take jc).countP
      (commitsTo (Mma.bar L g (.kvEmpty (Mma.slotOf L i (2 + 2 * tt)))))
    rw [h1, h2, hi', ht']
    simp only [Mma.cnt, Mma.relA, Mma.rv, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
      Mma.Site.ord, Mma.elCOrd]
    norm_num
    simp only [Mma.slots, Mma.slotOf, Mma.kvSlot, Mma.kvUse, Mma.kvBase]
    ring_nf
    omega
  · -- commit 11: block 6
    subst hbb
    refine ⟨6, true, fun h => absurd h (by decide), fun j => ?_⟩
    obtain ⟨k, hk, d', h, hi', ht'⟩ := mma_at_val hpre hX ht (b := 6) (t := tt) (i := i)
      (by simp [Mma.TripAt]; omega) j.isLt (by
        rw [hcnt]
        simp [Mma.cnt, Mma.mmaA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop, Mma.Site.ord,
          Mma.elCOrd, Mma.blockPos, Mma.blkNum]
        omega)
    refine ⟨k, hk, d', h, by simp [Mma.readBar, Mma.isPv, Mma.vSlot, hi', ht'], ?_⟩
    have h1 := h.kvEmpty (Mma.slotOf L i (1 + 2 * tt))
    have h2 := hJ.kvEmpty hL (Mma.slotOf L i (1 + 2 * tt))
    unfold ringCommits at h1
    change _ = ((X.tr g).take jc).countP
      (commitsTo (Mma.bar L g (.kvEmpty (Mma.slotOf L i (1 + 2 * tt)))))
    rw [h1, h2, hi', ht']
    simp only [Mma.cnt, Mma.relA, Mma.rv, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
      Mma.Site.ord, Mma.elCOrd]
    norm_num
    simp only [Mma.slots, Mma.slotOf, Mma.kvSlot, Mma.kvUse, Mma.kvBase]
    ring_nf

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsMmaRingCover)
/-! # The MMAs of a released use cover its ring region

Before the leader MMA lane's commit to a ring empty barrier, the eight steps of a block of the
released use come, with as many earlier commits to the barrier (`commit_use`); a byte of the
partner full barrier's region, in either CTA of the pair, is the operand byte of one of the steps
(`Mma.k_cover`, `Mma.q_cover`, `Mma.v_cover`); a wait observing that MMA's completion finds the
read performed (`observed_mmaRead`; `RingFacts.cover`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An MMA's operand byte at a location covers it. -/
theorem covers_of_byteLoc {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    {isB : Bool} {idx : Nat} {l : Loc} (hi : X.MmaIssue i d s acc mask)
    (hl : s.byteLoc (if isB then .b else .a) idx = some l) :
    AsyncCovers X i (.mmaRead isB idx) l :=
  ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, .inl ⟨d, s, acc, mask, hi, hl⟩⟩,
    ⟨rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩⟩

/-- **The field `RingFacts.cover`.** -/
theorem RingFacts_cover (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g jc pc c : Nat} {b : FBar} {sp : TcCommit.Spec} {l : Loc}
    (_ : g < L.threads) (he : X.get (g, jc) = some ⟨pc, .tc (.commit sp)⟩) (hb : b.isFull)
    (hm : sp.mbar = b.partner.loc L (ctaOf L g)) (hr : InRegion L c b l)
    (hc : c / 2 = ctaOf L g / 2) :
    ∃ kR isB idx, kR < jc ∧ X.TcAsync (g, kR) ∧
      ((X.tr g).take kR).countP (commitsTo sp.mbar) =
        ((X.tr g).take jc).countP (commitsTo sp.mbar) ∧
      AsyncCovers X (g, kR) (.mmaRead isB idx) l ∧
      ∀ w ws, AsyncCopy.AsyncObserved X (g, kR) .mmaDone w true ws →
        X.AsyncPresent (g, kR) (.mmaRead isB idx) := by
  obtain ⟨b', isB, hA, huse⟩ := commit_use hpre hX ht he hb hm
  obtain ⟨hsp, hcta, hlo, hhi⟩ := hr
  have hal := hpre.sharedAlignment
  have hp : Mma.pairLo L g = g / L.block / 2 * 2 := rfl
  have hc' : c / 2 = g / L.block / 2 := hc
  have hr2 : c - Mma.pairLo L g < 2 := by rw [hp]; omega
  have hcr : c = if c - Mma.pairLo L g = 0 then Mma.pairLo L g else Mma.pairLo L g + 1 := by
    rw [hp]
    split_ifs <;> omega
  have hl : l = ⟨.shared, c, L.sharedBase + b.regionOff +
      (l.addr - (L.sharedBase + b.regionOff))⟩ := by
    obtain ⟨sp', c', a'⟩ := l
    simp only at hsp hcta hlo hhi ⊢
    subst hsp hcta
    simp only [Loc.mk.injEq, true_and]
    omega
  have ha : l.addr - (L.sharedBase + b.regionOff) < b.regionSize := by omega
  generalize l.addr - (L.sharedBase + b.regionOff) = a at hl ha
  subst hl
  cases b <;> simp [FBar.isFull] at hb
  · -- a Q stage: the A operand of a QK block
    rename_i st
    cases isB
    · have hpv := hA rfl
      obtain ⟨j, idx, hcov⟩ := Mma.q_cover hal st (a := a) (r := c - Mma.pairLo L g) ha hr2
      obtain ⟨kR, hk, d', h, hrb, hcnt⟩ := huse j
      simp only [Mma.readBar, Bool.false_eq_true, ↓reduceIte, FBar.qFull.injEq] at hrb
      have hbl := hcov (Mma.mmaSpec L g d' b' j) (mmaSpec_qkDesc hpv)
        (by simp [Mma.mmaSpec, hpv]) (by simp [Mma.mmaSpec, hpv, hrb])
      simp only [Mma.mmaSpec, hpv, Bool.false_eq_true, ↓reduceIte, ← hcr] at hbl
      exact ⟨kR, false, idx, hk, .inl ⟨_, _, _, _, h.issue⟩, hcnt,
        covers_of_byteLoc h.issue (by simpa [Mma.mmaSpec, hpv] using hbl),
        fun w ws hobs => observed_mmaRead hX h.issue (by simpa [Mma.mmaSpec, hpv] using hbl) hobs⟩
    · obtain ⟨kR, -, d', -, hrb, -⟩ := huse 0
      simp only [Mma.readBar, ↓reduceIte] at hrb
      split_ifs at hrb
  · -- a KV slot: the B operand of a QK or a PV block
    rename_i sl
    cases isB
    · obtain ⟨kR, -, d', -, hrb, -⟩ := huse 0
      simp [Mma.readBar] at hrb
    cases hpv : Mma.isPv b'
    · obtain ⟨j, idx, hcov⟩ := Mma.k_cover hal sl (a := a) (r := c - Mma.pairLo L g) ha hr2
      obtain ⟨kR, hk, d', h, hrb, hcnt⟩ := huse j
      simp only [Mma.readBar, hpv, Bool.false_eq_true, ↓reduceIte, FBar.kvFull.injEq] at hrb
      have hbl := hcov (Mma.mmaSpec L g d' b' j) (mmaSpec_qkDesc hpv)
        (by simp [Mma.mmaSpec, hpv, hrb])
      simp only [Mma.mmaSpec, hpv, Bool.false_eq_true, ↓reduceIte, ← hcr] at hbl
      exact ⟨kR, true, idx, hk, .inl ⟨_, _, _, _, h.issue⟩, hcnt,
        covers_of_byteLoc h.issue (by simpa [Mma.mmaSpec, hpv] using hbl),
        fun w ws hobs => observed_mmaRead hX h.issue (by simpa [Mma.mmaSpec, hpv] using hbl) hobs⟩
    · obtain ⟨j, idx, hcov⟩ := Mma.v_cover hal sl (a := a) (r := c - Mma.pairLo L g) ha hr2
      obtain ⟨kR, hk, d', h, hrb, hcnt⟩ := huse j
      simp only [Mma.readBar, hpv, ↓reduceIte, FBar.kvFull.injEq] at hrb
      have hbl := hcov (Mma.mmaSpec L g d' b' j) (mmaSpec_pvDesc hpv)
        (by simp [Mma.mmaSpec, hpv, hrb])
      simp only [Mma.mmaSpec, hpv, ↓reduceIte, ← hcr] at hbl
      exact ⟨kR, true, idx, hk, .inl ⟨_, _, _, _, h.issue⟩, hcnt,
        covers_of_byteLoc h.issue (by simpa [Mma.mmaSpec, hpv] using hbl),
        fun w ws hobs => observed_mmaRead hX h.issue (by simpa [Mma.mmaSpec, hpv] using hbl) hobs⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsMmaSync)
/-! # The MMA warp's P-ready polls

A poll of warp 12 on a P-ready or second P-ready barrier is a poll site of its own CTA's barrier
of the stage (`mma_wait`), with the parity `pPar` of the item and trip, which is the parity of
the thread's earlier successful polls of the barrier (`Counts.pReady`, `Counts.pReady2`: `n i + t`
of them); the instruction is an acquire wait, widened to cluster scope by the assumption
`clusterMbar` at these sites. Other roles' polls of these barriers are the other packages'
part.

One thread of a pair issues the MMAs and the commits: each issuer is a lane of warp 12 of the
leader CTA that led every election of its trace (`lead_of_site`), and one lane of a warp leads
(`electLead_unique`; `ScoreFacts.tc_one`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The P-ready poll sites are cluster-scope sites of the assumption. -/
theorem asms_cluster_p : ∀ k : Fin 4,
    asms.any (·.clusterScopeMbar (Mma.Site.pWait k).pc) = true ∧
    ∀ b : Bool, asms.any (·.clusterScopeMbar (Mma.Site.p2Wait k b).pc) = true := by
  decide +kernel

/-- **The field `PReadyFacts.p_poll`, for warp 12.** -/
theorem PReadyFacts_p_poll_mma (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}
    (_ : g < L.threads) (hw : warpOf L g = 12) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .wait (pReadyBar L c st) p ok acq sc⟩) :
    ctaOf L g = c ∧ warpOf L g = 12 ∧
      p % 2 = okPolls (pReadyBar L c st) ((X.tr g).take i) % 2 ∧
      (ok = true → acq = true ∧ sc = .cluster) := by
  rw [show pReadyBar L c st = pReadyBar L c (⟨st, hst⟩ : Fin 2) from rfl, pReadyBar_eq] at he ⊢
  obtain ⟨d, B, t, ins, hJ, hi, hB, hm, hp, hpc, hc, p', b, off, par, sc0, hop, hfl⟩ :=
    mma_wait hpre hX ht hw he
  obtain ⟨rfl, rfl⟩ := FBar.loc_inj hm
  refine ⟨rfl, hw, ?_, fun _ => ?_⟩
  · change p % 2 = okPolls (Mma.bar L g (.pReady ⟨st, hst⟩)) _ % 2
    rw [hJ.pReady, hp]
    have htr := hi.trip
    obtain ⟨site, ii, tt, base⟩ := d
    cases site <;> simp [Mma.pollBar] at hB
    rename_i k
    fin_cases k <;> simp [Mma.stOf, Fin.ext_iff] at hB <;> subst hB <;>
      simp [Mma.TripOk, Mma.region] at htr <;>
      simp [Mma.pollPar, Mma.pPar, Mma.pBase, Mma.cnt, Mma.pA, Mma.Site.after, Mma.Site.inTrip,
        Mma.Site.loop, Mma.Site.ord, Mma.pOrd]
  · obtain ⟨site, ii, tt, base⟩ := d
    cases site <;> simp [Mma.pollBar] at hB
    rename_i k
    simp only at hc hpc
    have hcl := (asms_cluster_p k).1
    fin_cases k <;> code_at hc <;> subst hc <;> simp only [Op.mbarWait.injEq] at hop <;>
      obtain ⟨-, -, -, -, rfl, rfl⟩ := hop <;> exact ⟨rfl, hfl (by rw [hpc]; exact hcl) rfl rfl⟩

/-- **The field `P2Facts.p2_poll`, for warp 12.** -/
theorem P2Facts_p2_poll_mma (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}
    (_ : g < L.threads) (hw : warpOf L g = 12) (hst : st < 2)
    (he : X.get (g, i) = some ⟨pc, .wait (pReady2Bar L c st) p ok acq sc⟩) :
    ctaOf L g = c ∧ warpOf L g = 12 ∧
      p % 2 = okPolls (pReady2Bar L c st) ((X.tr g).take i) % 2 ∧
      (ok = true → acq = true ∧ sc = .cluster) := by
  rw [show pReady2Bar L c st = pReady2Bar L c (⟨st, hst⟩ : Fin 2) from rfl, pReady2Bar_eq]
    at he ⊢
  obtain ⟨d, B, t, ins, hJ, hi, hB, hm, hp, hpc, hc, p', b, off, par, sc0, hop, hfl⟩ :=
    mma_wait hpre hX ht hw he
  obtain ⟨rfl, rfl⟩ := FBar.loc_inj hm
  refine ⟨rfl, hw, ?_, fun _ => ?_⟩
  · change p % 2 = okPolls (Mma.bar L g (.pReady2 ⟨st, hst⟩)) _ % 2
    rw [hJ.pReady2, hp]
    have htr := hi.trip
    obtain ⟨site, ii, tt, base⟩ := d
    cases site <;> simp [Mma.pollBar] at hB
    rename_i k ld
    fin_cases k <;> simp [Mma.stOf, Fin.ext_iff] at hB <;> subst hB <;>
      simp [Mma.TripOk, Mma.region] at htr <;>
      simp [Mma.pollPar, Mma.pPar, Mma.pBase, Mma.cnt, Mma.p2A, Mma.Site.after, Mma.Site.inTrip,
        Mma.Site.loop, Mma.Site.ord, Mma.p2Ord]
  · obtain ⟨site, ii, tt, base⟩ := d
    cases site <;> simp [Mma.pollBar] at hB
    rename_i k ld
    simp only at hc hpc
    have hcl := (asms_cluster_p k).2 ld
    fin_cases k <;> code_at hc <;> subst hc <;> simp only [Op.mbarWait.injEq] at hop <;>
      obtain ⟨-, -, -, -, rfl, rfl⟩ := hop <;> exact ⟨rfl, hfl (by rw [hpc]; exact hcl) rfl rfl⟩

/-- **An issuer of an MMA or a commit** is a lane of warp 12 of a leader CTA that led every
election of its trace, and one returned its lane. -/
theorem issuer (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {i : EvId} (h : IsMma X i ∨ ∃ s, X.Commit i s) :
    warpOf L i.1 = 12 ∧ ctaOf L i.1 % 2 = 0 ∧ ElectLead L i.1 (X.tr i.1) ∧
      Elected (X.tr i.1) (laneOf L i.1) := by
  have hJl : ∀ {d : Mma.D}, Mma.Counts L i.1 d ((X.tr i.1).take i.2) → d.site.lead = true →
      ElectLead L i.1 (X.tr i.1) ∧ Elected (X.tr i.1) (laneOf L i.1) := fun hJ hl => by
    obtain ⟨e, he, inst, hk⟩ := hJ.elected hl
    exact ⟨lead_of_site hX hJ hl, e, List.mem_of_mem_take he, _, inst, hk⟩
  rcases h with hm | ⟨s, pc, he⟩
  · obtain ⟨hw, d, hJ, hi, hs⟩ := mma_issue_state hpre hX ht hm
    have hr := (hi.i (by obtain ⟨site, _⟩ := d; cases site <;> simp_all [Mma.Site.isMma,
      Mma.ItemSite])).2
    refine ⟨hw, by simpa [Mma.rank, ctaOf] using hr, hJl hJ ?_⟩
    obtain ⟨site, _⟩ := d
    cases site <;> simp_all [Mma.Site.isMma, Mma.Site.lead]
  · obtain ⟨hw, d, c, hJ, -, hs, -, hr, -⟩ := commit_state hpre hX ht he
    exact ⟨hw, by simpa [Mma.rank, ctaOf] using hr, hJl hJ (by rw [hs]; rfl)⟩

/-- **The field `ScoreFacts.tc_one`.** -/
theorem ScoreFacts_tc_one (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {i i' : EvId} (hm : IsMma X i)
    (h' : IsMma X i' ∨ ∃ s, X.Commit i' s)
    (hc : leadCta (ctaOf L i.1) = leadCta (ctaOf L i'.1)) : i.1 = i'.1 := by
  obtain ⟨hw, he, hL, hE⟩ := issuer hpre hX ht (.inl hm)
  obtain ⟨hw', he', hL', hE'⟩ := issuer hpre hX ht h'
  have hg : i.1 < L.threads := by
    obtain ⟨_, _, _, _, pc, hget⟩ := hm
    exact V5.Frame.lt_of_get hX hget
  have hg' : i'.1 < L.threads := by
    rcases h' with ⟨_, _, _, _, pc, hget⟩ | ⟨_, pc, hget⟩ <;> exact V5.Frame.lt_of_get hX hget
  have hcta : i.1 / L.block = i'.1 / L.block := by
    simp only [leadCta, ctaOf] at hc he he'
    omega
  have hsw : SameWarp L i.1 i'.1 := ⟨⟨hg, hg', hcta⟩, by
    simp only [warpOf] at hw hw'
    omega⟩
  exact electLead_unique hX.elect hsw (elect_mask_full hX _) (elect_mask_full hX _) hE hE' hL hL'

/-- The ring full poll sites are cluster-scope sites of the assumption. -/
theorem asms_cluster_full : (∀ k : Fin 2, asms.any (·.clusterScopeMbar (Mma.Site.qWait k).pc) =
    true) ∧ ∀ k : Fin 4, asms.any (·.clusterScopeMbar (Mma.Site.kvWait k).pc) = true := by
  decide +kernel

/-- **The field `RingFacts.poll`, for warp 12** (its polls of ring barriers are of the full
barriers). -/
theorem RingFacts_poll_mma (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc p c : Nat} {b : FBar} {ok acq : Bool}
    {sc : MbarScope} (_ : g < L.threads) (hw : warpOf L g = 12)
    (he : X.get (g, k) = some ⟨pc, .wait (b.loc L c) p ok acq sc⟩) (hr : b.ring) :
    c = ctaOf L g ∧ (b.isFull → warpOf L g = 12 ∧ ctaOf L g % 2 = 0) ∧
      (b.isEmpty → warpOf L g = 14) ∧
      p % 2 = (okPolls (b.loc L c) ((X.tr g).take k) + b.pollOffset) % 2 ∧
      (ok = true → acq = true ∧ sc = .cluster) := by
  obtain ⟨d, B, t, ins, hJ, hi, hB, hm, hp, hpc, hc, p', b', off, par, sc0, hop, hfl⟩ :=
    mma_wait hpre hX ht hw he
  obtain ⟨rfl, rfl⟩ := FBar.loc_inj hm
  have hitem : Mma.ItemSite d.site := by
    obtain ⟨site, _⟩ := d
    cases site <;> simp [Mma.pollBar] at hB <;> subst hB <;> simp_all [Mma.ItemSite, FBar.ring]
  have hr0 := (hi.i hitem).2
  obtain ⟨site, ii, tt, base⟩ := d
  cases site <;> simp [Mma.pollBar] at hB <;> subst hB <;> simp [FBar.ring] at hr
  all_goals simp only at hc hpc
  case qWait kk =>
    refine ⟨rfl, fun _ => ⟨hw, by simpa [Mma.rank, ctaOf] using hr0⟩, fun h => by
      simp [FBar.isEmpty] at h, ?_, fun _ => ?_⟩
    · change p % 2 = (okPolls (Mma.bar L g (.qFull kk)) _ + 0) % 2
      rw [hJ.qFull, hp]
      fin_cases kk <;> simp [Mma.pollPar, Mma.cnt, Mma.qA, Mma.Site.after, Mma.Site.ord,
        Mma.qOrd]
    · have hcl := asms_cluster_full.1 kk
      fin_cases kk <;> code_at hc <;> subst hc <;> simp only [Op.mbarWait.injEq] at hop <;>
        obtain ⟨-, -, -, -, rfl, rfl⟩ := hop <;>
        exact ⟨rfl, hfl (by rw [hpc]; exact hcl) rfl rfl⟩
  case kvWait kk =>
    refine ⟨rfl, fun _ => ⟨hw, by simpa [Mma.rank, ctaOf] using hr0⟩, fun h => by
      simp [FBar.isEmpty] at h, ?_, fun _ => ?_⟩
    · change p % 2 = (okPolls (Mma.bar L g (.kvFull _)) _ + 0) % 2
      rw [hJ.kvFull, hp, Mma.kv_cnt]
      simp only [Mma.pollPar, Mma.kvPar, Mma.slots, Mma.slotOf, Mma.kvSlot]
      omega
    · have hcl := asms_cluster_full.2 kk
      fin_cases kk <;> code_at hc <;> subst hc <;> simp only [Op.mbarWait.injEq] at hop <;>
        obtain ⟨-, -, -, -, rfl, rfl⟩ := hop <;>
        exact ⟨rfl, hfl (by rw [hpc]; exact hcl) rfl rfl⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsOnlyCopies)
/-! # Only tensor copies write the ring regions (`RingFacts.only_copies`)

A memory write is a thread's, a tensor store's, a tensor copy's, a cancellation response's or a
bulk copy's (`MemWrites`). A thread's access lies below offset `68608` (`OlderFacts_access_low`),
where the ring regions start; a tensor store writes global memory (`store_writeLoc_global`); the
kernel issues no cancellation request and no bulk copy (`kernel_no_clc`, `kernel_no_bulk`). So a
write of a ring byte is a tensor copy's. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The kernel issues no cancellation request. -/
theorem kernel_no_clc : OpPcsFast kernel.code V5.Cert.Scan.clcOp [] = true := by
  decide +kernel

/-- An event of a kind no instruction of the kernel fires does not exist. -/
theorem no_event (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc : Nat} {kd : Kind} {p : Op → Bool}
    (he : X.get (g, k) = some ⟨pc, kd⟩) (hub : ∀ f, kd ≠ .ub f)
    (hk : OpPcsFast kernel.code p [] = true)
    (hop : ∀ {A L g t op q o}, Fires q (eventTmpl A L g t op) ⟨pc, kd⟩ o → p op = true) :
    False := by
  obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (J := fun _ _ _ => True)
        (fun g _ => trueJ_run L g) he
      (fun pc' f h => hub f (by cases h; rfl))
  exact absurd (OpPcsFast.mem hk hc (hop hf)) List.not_mem_nil

theorem FBar.regionOff_full : ∀ b : FBar, b.isFull = true → 68608 ≤ b.regionOff := by
  decide

/-- **Every memory write of a byte in a ring region is a tensor copy's.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.RingFacts_only_copies (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X)
    (hlow : LowAccessLow L X) :
    ∀ {w : AsyncCopy.Ref} {a : Acc} {bs : List Byte} {c : Nat} {b : FBar} {l : Loc},
      X.MemWrites w a bs → a.Covers l → b.isFull → InRegion L c b l →
        ∃ i x y z, w = .async i (.write (.load x y z)) := by
  intro w a bs c b l hw hc hb hr
  obtain ⟨hsp, -, hlo, -⟩ := hr
  have hoff := FBar.regionOff_full b hb
  rcases w with ⟨g, k⟩ | ⟨i, part⟩
  · -- a thread's write lies below the ring regions
    have hA : X.Access (g, k) a true := by
      rcases hw with hw | ⟨old, hw⟩
      · exact .inr (.inl ⟨bs, hw, rfl⟩)
      · exact .inr (.inr ⟨old, _, hw⟩)
    have h := OlderFacts_access_low hpre hX ht hlow hA hc
    omega
  cases part
  case writeLoad x y z => exact ⟨i, x, y, z, rfl⟩
  case writeStore x y z =>
    obtain ⟨o, addr, bb, -, -, hloc, -⟩ := hw
    obtain ⟨hcta, -⟩ := hc
    have hg := Execution.store_writeLoc_global hloc
    exfalso
    have : l.space = a.loc.space := hcta
    rw [this, hg] at hsp
    cases hsp
  case writeCta c' =>
    obtain ⟨s, targets, ⟨pc, he⟩, -⟩ := hw
    exact (no_event hpre hX ht he (fun _ h => by cases h) kernel_no_clc
      fun hf => fires_clcIssue_op hf rfl).elim
  case writeCopy =>
    obtain ⟨s, ⟨pc, he⟩, -⟩ := hw
    exact (no_event hpre hX ht he (fun _ h => by cases h) kernel_no_bulk
      fun hf => fires_bulk_op hf rfl).elim
  case writeElem j =>
    obtain ⟨s, ⟨pc, he⟩, -⟩ := hw
    exact (no_event hpre hX ht he (fun _ h => by cases h) kernel_no_bulk
      fun hf => fires_bulk_op hf rfl).elim
  all_goals exact hw.elim

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- (merged from Ref.FactsProgressAsync)
/-! # The threads' writes (`ProgressAsyncFacts.write_length`, `no_release`)

Every write fires from its site's instruction (`event_origin`): a store's element writes the
bytes of a value as wide as its footprint, and the allocation's address store four bytes
(`fires_write_length`); the kernel has no release store (`kernel_no_release`), so no write
releases (`fires_write_release`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The kernel has no release store. -/
theorem kernel_no_release : OpPcsFast kernel.code V5.Cert.Scan.releaseWriteOp [] = true := by
  decide +kernel

/-- Every write of the kernel is as wide as its footprint: it has no `movmatrix` row store. -/
theorem kernel_sizedWrite : OpPcsFast kernel.code (fun op => !sizedWrite op) [] = true := by
  decide +kernel

/-- **A thread's write carries as many bytes as its footprint.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ProgressAsyncFacts_write_length
    (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
        (ht : V5.Frame.Tracked (code L) X) :
    ∀ {e : EvId} {pc : Nat} {a : Acc} {bs : List Byte},
      X.get e = some ⟨pc, .wr a bs⟩ → bs.length = a.size := by
  intro ⟨g, k⟩ pc a bs he
  obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (J := fun _ _ _ => True)
        (fun g _ => trueJ_run L g) he nofun
  refine fires_write_length hf rfl ?_
  cases hs : sizedWrite ins.op
  · exact absurd (OpPcsFast.mem kernel_sizedWrite hc (by simp [hs])) List.not_mem_nil
  · rfl

/-- **No thread's write releases.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ProgressAsyncFacts_no_release
    (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
        (ht : V5.Frame.Tracked (code L) X) :
    ∀ {e : EvId} {pc : Nat} {a : Acc} {bs : List Byte},
      X.get e = some ⟨pc, .wr a bs⟩ → a.release = false := by
  intro ⟨g, k⟩ pc a bs he
  obtain ⟨d, t, ins, o, -, -, -, -, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (J := fun _ _ _ => True)
        (fun g _ => trueJ_run L g) he nofun
  refine fires_write_release hf rfl ?_
  by_contra hr
  simpa using OpPcsFast.mem kernel_no_release hc (by simpa using hr)

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- (merged from Ref.FactsResid2Access)
/-! # The named barriers and accesses of warps 12-15

* **Named barriers.** Only warps 0-12 make named-barrier events (`Cross.bar_warp13`), and warp
  12's are its two `bar.sync 2, 416` (`mma_bar_event`): the part of `StatsFacts.bar_form` for
  warps 12-15.
* **Accesses.** Only warps 0-12 access memory (`Cross.access_warp13`). Warp 12's accesses are of
  the four bytes of the base word at `+328` (`mma_access`), and a softmax thread's are its 4-byte
  stores of its statistics word, below `+1356` (`soft_wr`). Neither reaches the statistics words
  at `+332` (warp 12) or the staging buffers at `+3072`: the parts of
  `StatsFacts.stats_access` for warps 12-15 and of `OutputFacts.staging_access` for the warps
  other than 8-11. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- `StatsFacts.bar_form`, warps 12-15: warp 12's named-barrier events are `bar.sync 2, 416`,
and warps 13-15 make none. -/
theorem StatsFacts_bar_form_high :
    ∀ {g i pc id : Nat} {cnt : Option Nat} {m : BarMode}, g < L.threads → 12 ≤ warpOf L g →
      X.get (g, i) = some ⟨pc, .bar id cnt m⟩ → (id = 2 ∧ cnt = some 416) ∨
        (cnt = some 64 ∧ ((warpOf L g < 8 ∧ id = warpOf L g + 3 ∧ m = .arrive) ∨
          (8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ (id = warpOf L g - 5 ∨ id = warpOf L g - 1) ∧
            m = .sync))) := by
  intro g i pc id cnt m _ hw he
  have h13 := Cross.bar_warp13 hpre hX ht he
  rcases mma_bar_event hpre hX ht (by omega) he rfl with ⟨h, -⟩ | ⟨h, -⟩ <;>
    simp only [Event.mk.injEq, Kind.bar.injEq] at h <;> exact .inl ⟨h.2.1, h.2.2.1⟩

/-- A memory access of warp 12 covers only bytes below `+332`. -/
theorem mma_access_lt {g k : Nat} {a : Acc} {w : Bool} {l : Loc} (hw : warpOf L g = 12)
    (hA : X.Access (g, k) a w) (hc : a.Covers l) : l.addr < L.sharedBase + 332 := by
  obtain ⟨hloc, hsz⟩ := mma_access hpre hX ht hw hA
  obtain ⟨-, -, -, h⟩ := hc
  rw [hloc, hsz] at h
  simp only [Mma.baseAt] at h
  omega

/-- `StatsFacts.stats_access`, warps 12-15: none of their accesses covers a statistics word. -/
theorem StatsFacts_stats_access_high :
    ∀ {g i : Nat} {a : Acc} {w : Bool} {l : Loc}, g < L.threads → 12 ≤ warpOf L g →
      X.Access (g, i) a w → a.Covers l → InStatsArea L l →
        (warpOf L g < 8 ∧ SoftStore L X g i a w) ∨
          (8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ ∃ st < 2, CorrLoad L X g i a w st) := by
  intro g i a w l _ hw hA hc hin
  have h13 := Cross.access_warp13 hpre hX ht hA
  have hlt := mma_access_lt hpre hX ht (by omega) hA hc
  exact absurd hin.2.1 (by omega)

/-- A memory access of a softmax thread covers only bytes below `+1356`. -/
theorem soft_access_lt {g k : Nat} {a : Acc} {w : Bool} {l : Loc} (hw : warpOf L g < 8)
    (hA : X.Access (g, k) a w) (hc : a.Covers l) : l.addr < L.sharedBase + 1356 := by
  rcases Cross.access_rw hX hA with ⟨bs, ⟨pc, he⟩, rfl⟩ | ⟨bs, ⟨pc, he⟩, rfl⟩
  · exfalso
    obtain ⟨d, t, ins, o, -, -, -, -, -, -, hev⟩ :=
      soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
    obtain ⟨site, ii, tt, ww, mm, ll⟩ := d
    cases site <;> simp [Softmax.Ev] at hev
  · obtain ⟨d, -, -, -, hl, hsz, -⟩ := soft_wr hpre hX ht hw he
    obtain ⟨-, -, -, h⟩ := hc
    rw [hl, hsz] at h
    have hb := hpre.block
    simp only [Softmax.sb, Softmax.tidOf] at h
    simp only [warpOf] at hw
    omega

/-- `OutputFacts.staging_access`, warps other than 8-11: none of their accesses covers a staging
byte. -/
theorem OutputFacts_staging_access_other :
    ∀ {g i : Nat} {a : Acc} {w : Bool} {l : Loc}, g < L.threads →
      ¬ (8 ≤ warpOf L g ∧ warpOf L g < 12) → X.Access (g, i) a w → a.Covers l →
      InStaging L l →
        8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ w = true ∧ ∃ st < 2, CorrStage L X g i a st := by
  intro g i a w l _ hw hA hc hin
  exfalso
  have h13 := Cross.access_warp13 hpre hX ht hA
  have h1 := hin.2.1
  by_cases h8 : warpOf L g < 8
  · have := soft_access_lt hpre hX ht h8 hA hc
    omega
  · have := mma_access_lt hpre hX ht (by omega) hA hc
    omega

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsResid2Polls)
/-! # Which warps poll and arrive on which barriers

Every poll and every arrival names a barrier of the table in some CTA, and the barrier's kind
determines the warp that makes the event (`wait_by`, `arrive_by`). An event of a kind the
prologue does not fire is fired by a role state (`role_event`), and each role's poll and arrival
sites name only its own barriers:

* the loader polls the ring empty barriers and arrives on the ring full barriers
  (`Loader.wait_fact`, `Loader.arrive_fact`);
* the MMA warp polls the ring full, P-ready, second P-ready and handshake barriers and arrives on
  the peer's handshake barrier (`wait_ev`, `arrive_ev`);
* the softmax warps poll the statistics credit and S-full barriers and arrive on the leader's
  P-ready and second P-ready barriers (`Softmax.Ev`);
* the correction warps poll the O-full and free barriers and arrive on the credit, staged and the
  leader's P-ready barriers (`corr_wait`, `corr_arrive`);
* the store warp polls the staged barriers and arrives on the free barriers
  (`Store.Ev`);
* the idle warp has no poll and no arrival site (`Idle.site_not_poll`).

No thread arrives on an S-full, O-full, ring empty or spare barrier: those complete by commits
only. The other roles' parts of the per-warp poll and arrival fields follow (`*_other`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The warps that poll barrier `b`. -/
@[expose] def WaitBy (w : Nat) : FBar → Prop
  | .qEmpty _ | .kvEmpty _ => w = 14
  | .qFull _ | .kvFull _ | .pReady _ | .pReady2 _ | .dealloc => w = 12
  | .stats _ | .sFull _ => w < 8
  | .oFull _ | .oFree _ => 8 ≤ w ∧ w < 12
  | .oStaged _ => w = 13
  | .spare _ _ => False

/-- The warps that arrive on barrier `b`. -/
@[expose] def ArriveBy (w : Nat) : FBar → Prop
  | .qFull _ | .kvFull _ => w = 14
  | .dealloc => w = 12
  | .pReady _ => w < 12
  | .pReady2 _ => w < 8
  | .stats _ | .oStaged _ => 8 ≤ w ∧ w < 12
  | .oFree _ => w = 13
  | _ => False

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **Every poll** is of a barrier of the table whose kind names the thread's warp. -/
theorem wait_by {g k pc p : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩) :
    ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ WaitBy (warpOf L g) b := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨r, t, ins, u, hσ, hJ, hat, hi, hc, hf⟩ :=
    role_event hpre hX ht he (fun h => by rcases h with ⟨f, h⟩ | h <;> cases h) (fun h => h)
  have hw := Cross.role_of_state hpre hX hg hσ
  have hk : (⟨pc, .wait m p ok acq sc⟩ : Event).kind = .wait m p ok acq sc := rfl
  cases r with
  | store d =>
    simp only [Role.kind, RoleKind.Warp] at hw
    obtain ⟨st, -, rfl, -⟩ := Store.ev_wait (Store.shapeT hpre hg hat hi hc hf)
    refine ⟨.oStaged st, ctaOf L g, ?_, hw⟩
    rw [Store.stagedAt_eq, stagedBar_fbar L _ st.isLt]
  | loader d =>
    simp only [Role.kind, RoleKind.Warp] at hw
    obtain ⟨b, hb, hm, -⟩ := Loader.wait_fact hpre hg hJ hi
      hat hc hf hk
    refine ⟨b, _, hm, ?_⟩
    cases b <;> simp_all [FBar.isEmpty, WaitBy]
  | mma d =>
    simp only [Role.kind, RoleKind.Warp] at hw
    obtain ⟨B, hpb, hm, -⟩ := wait_ev (Mma.site_event hpre hg hat hi hc hf) hk
    refine ⟨B, _, hm, ?_⟩
    obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp only [Mma.pollBar, reduceCtorEq, Option.some.injEq] at hpb <;>
      subst hpb <;> exact hw
  | softmax d =>
    simp only [Role.kind, RoleKind.Warp] at hw
    have hev := Softmax.site_event hpre hg hat hi hc hf
    have hst : warpOf L g / 4 < 2 := by omega
    obtain ⟨site, i', tt, sc', m', l'⟩ := d
    cases site <;> simp only [Softmax.Ev, Kind.wait.injEq, reduceCtorEq, exists_false] at hev
    · obtain ⟨-, -, -, -, rfl, -⟩ := hev
      exact ⟨.stats ⟨_, hst⟩, ctaOf L g, by simp [FBar.loc, FBar.off], hw⟩
    · obtain ⟨-, -, -, -, rfl, -⟩ := hev
      exact ⟨.sFull ⟨_, hst⟩, ctaOf L g, by simp [FBar.loc, FBar.off], hw⟩
  | corr d =>
    simp only [Role.kind, RoleKind.Warp] at hw
    obtain ⟨d', -, -, -, -, h⟩ := corr_wait hpre hX ht hw.1 hw.2 he
    rcases h with ⟨st, -, rfl, -⟩ | ⟨st, -, rfl, -⟩ | ⟨-, rfl, -⟩
    · exact ⟨.oFull st, ctaOf L g, by simp [FBar.loc, FBar.off], hw⟩
    · exact ⟨.oFree st, ctaOf L g, by simp [FBar.loc, FBar.off], hw⟩
    · exact ⟨.oFree 1, ctaOf L g, by simp [FBar.loc, FBar.off], hw⟩
  | idle s =>
    exfalso
    obtain ⟨p', b, off, par, sc0, hop, -⟩ := fires_wait_flags hf hk
    exact (Idle.site_not_poll s.site).1 (OpPcsFast.mem kernel_poll_pcs hc (by rw [hop]; rfl))

/-- **Every arrival** is on a barrier of the table whose kind names the thread's warp. -/
theorem arrive_by {g k pc tx cnt : Nat} {m : Loc} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .arrive m tx cnt rel sc⟩) :
    ∃ (b : FBar) (c : Nat), m = b.loc L c ∧ ArriveBy (warpOf L g) b := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨r, t, ins, u, hσ, hJ, hat, hi, hc, hf⟩ :=
    role_event hpre hX ht he (fun h => by rcases h with ⟨f, h⟩ | h <;> cases h) (fun h => h)
  have hw := Cross.role_of_state hpre hX hg hσ
  have hk : (⟨pc, .arrive m tx cnt rel sc⟩ : Event).kind = .arrive m tx cnt rel sc := rfl
  cases r with
  | store d =>
    simp only [Role.kind, RoleKind.Warp] at hw
    obtain ⟨st, -, rfl, -⟩ := Store.ev_arrive (Store.shapeT hpre hg hat hi hc hf)
    refine ⟨.oFree st, ctaOf L g, ?_, hw⟩
    rw [Store.freeAt_eq, freeBar_fbar L _ st.isLt]
  | loader d =>
    simp only [Role.kind, RoleKind.Warp] at hw
    obtain ⟨b, hb, hm, -⟩ := Loader.arrive_fact hpre hg hJ hi
      hat hc hf hk
    refine ⟨b, _, hm, ?_⟩
    cases b <;> simp_all [FBar.isFull, ArriveBy]
  | mma d =>
    simp only [Role.kind, RoleKind.Warp] at hw
    obtain ⟨-, hm, -⟩ := arrive_ev (Mma.site_event hpre hg hat hi hc hf) hk
    exact ⟨.dealloc, _, hm, hw⟩
  | softmax d =>
    simp only [Role.kind, RoleKind.Warp] at hw
    have hev := Softmax.site_event hpre hg hat hi hc hf
    have hst : warpOf L g / 4 < 2 := by omega
    obtain ⟨site, i', tt, sc', m', l'⟩ := d
    cases site <;> simp only [Softmax.Ev, Kind.arrive.injEq, reduceCtorEq,
      exists_false] at hev
    · obtain ⟨-, -, -, -, rfl, -⟩ := hev
      exact ⟨.pReady ⟨_, hst⟩, 2 * (ctaOf L g / 2), by simp [FBar.loc, FBar.off],
        by simp only [ArriveBy]; omega⟩
    · obtain ⟨-, -, -, -, rfl, -⟩ := hev
      exact ⟨.pReady2 ⟨_, hst⟩, 2 * (ctaOf L g / 2), by simp [FBar.loc, FBar.off], hw⟩
  | corr d =>
    simp only [Role.kind, RoleKind.Warp] at hw
    obtain ⟨-, -, d', -, -, -, -, h⟩ := corr_arrive hpre hX ht hw.1 hw.2 he
    rcases h with ⟨a, -, rfl⟩ | ⟨st, -, rfl⟩ | ⟨st, -, rfl⟩
    · exact ⟨.stats ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩, ctaOf L g,
        by simp [FBar.loc, FBar.off], hw⟩
    · exact ⟨.oStaged st, ctaOf L g, by simp [FBar.loc, FBar.off], hw⟩
    · exact ⟨.pReady st, 2 * (ctaOf L g / 2), by simp [FBar.loc, FBar.off],
        by simp only [ArriveBy]; omega⟩
  | idle s =>
    exfalso
    obtain ⟨b, off, tx', c', cl, sc0, st', hop, -⟩ := fires_arrive_flags hf hk
    exact (Idle.site_not_poll s.site).2 (OpPcsFast.mem kernel_arrive_pcs hc (by rw [hop]; rfl))

/-- A poll of barrier `b` in CTA `c` is made by a warp `WaitBy` names. -/
theorem wait_by_of {g k pc p c : Nat} {b : FBar} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .wait (b.loc L c) p ok acq sc⟩) : WaitBy (warpOf L g) b := by
  obtain ⟨b', c', hm, hw⟩ := wait_by hpre hX ht he
  rwa [(FBar.loc_inj hm).1]

/-- An arrival on barrier `b` in CTA `c` is made by a warp `ArriveBy` names. -/
theorem arrive_by_of {g k pc tx cnt c : Nat} {b : FBar} {rel : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some ⟨pc, .arrive (b.loc L c) tx cnt rel sc⟩) :
    ArriveBy (warpOf L g) b := by
  obtain ⟨b', c', hm, hw⟩ := arrive_by hpre hX ht he
  rwa [(FBar.loc_inj hm).1]

/-! ### The other roles' parts of the poll and arrival fields -/

/-- `TmemFacts.hs_arrive`, warps other than 12. -/
theorem TmemFacts_hs_arrive_other :
    ∀ {g k pc tx c cta : Nat} {m : Loc} {rel : Bool} {sc : MbarScope},
      g < L.threads → warpOf L g ≠ 12 → X.get (g, k) = some ⟨pc, .arrive m tx c rel sc⟩ →
      m = FBar.loc L cta .dealloc →
        warpOf L g = 12 ∧ cta = pairCta (ctaOf L g) ∧ tx = 0 ∧ c = 1 ∧
          ∀ k' pc' tx' c' rel' sc', X.get (g, k') = some ⟨pc', .arrive m tx' c' rel' sc'⟩ →
            k' = k := by
  intro g k pc tx c cta m rel sc _ h12 he hm
  subst hm
  exact absurd (arrive_by_of hpre hX ht he) h12

/-- `TmemFacts.hs_wait`, warps other than 12. -/
theorem TmemFacts_hs_wait_other :
    ∀ {g k pc p cta : Nat} {m : Loc} {ok acq : Bool} {sc : MbarScope},
      g < L.threads → warpOf L g ≠ 12 → X.get (g, k) = some ⟨pc, .wait m p ok acq sc⟩ →
      m = FBar.loc L cta .dealloc → warpOf L g = 12 ∧ cta = ctaOf L g ∧ p = 0 := by
  intro g k pc p cta m ok acq sc _ h12 he hm
  subst hm
  exact absurd (wait_by_of hpre hX ht he) h12

/-- `RingFacts.poll`, warps other than 12 and 14. -/
theorem RingFacts_poll_other :
    ∀ {g k pc p c : Nat} {b : FBar} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
      warpOf L g ≠ 12 → warpOf L g ≠ 14 →
      X.get (g, k) = some ⟨pc, .wait (b.loc L c) p ok acq sc⟩ → b.ring →
        c = ctaOf L g ∧ (b.isFull → warpOf L g = 12 ∧ ctaOf L g % 2 = 0) ∧
        (b.isEmpty → warpOf L g = 14) ∧
        p % 2 = (okPolls (b.loc L c) ((X.tr g).take k) + b.pollOffset) % 2 ∧
        (ok = true → acq = true ∧ sc = .cluster) := by
  intro g k pc p c b ok acq sc _ h12 h14 he hb
  have hw := wait_by_of hpre hX ht he
  exfalso
  cases b <;> simp_all [WaitBy, FBar.ring]

/-- `RingFacts.arrive`, warps other than 14. -/
theorem RingFacts_arrive_other :
    ∀ {g k pc tx cnt c : Nat} {b : FBar} {rel : Bool} {sc : MbarScope},
      g < L.threads → warpOf L g ≠ 14 →
      X.get (g, k) = some ⟨pc, .arrive (b.loc L c) tx cnt rel sc⟩ → b.ring →
        b.isFull ∧ c = ctaOf L g ∧ ctaOf L g % 2 = 0 ∧ warpOf L g = 14 ∧ LeadAt L X g k ∧
        tx = b.useBytes ∧ cnt = 1 ∧
        arrivals (b.loc L c) ((X.tr g).take k) + 1 ≤
          okPolls (b.partner.loc L c) ((X.tr g).take k) := by
  intro g k pc tx cnt c b rel sc _ h14 he hb
  have hw := arrive_by_of hpre hX ht he
  exfalso
  cases b <;> simp_all [ArriveBy, FBar.ring]

/-- `StatsFacts.credit_arrive`, warps other than 8-11. -/
theorem StatsFacts_credit_arrive_other :
    ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      ¬ (8 ≤ warpOf L g ∧ warpOf L g < 12) → st < 2 →
      X.get (g, i) = some ⟨pc, .arrive (statsBar L c st) tx cnt rel sc⟩ →
        8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ c = ctaOf L g ∧ tx = 0 ∧ cnt = 1 ∧ rel = true := by
  intro g i pc tx cnt c st rel sc _ hw hst he
  rw [statsBar_eq L c ⟨st, hst⟩] at he
  exact absurd (arrive_by_of hpre hX ht he) hw

/-- `OutputFacts.staged_arrive`, warps other than 8-11. -/
theorem OutputFacts_staged_arrive_other :
    ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      ¬ (8 ≤ warpOf L g ∧ warpOf L g < 12) → st < 2 →
      X.get (g, i) = some ⟨pc, .arrive (stagedBar L c st) tx cnt rel sc⟩ →
        8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ c = ctaOf L g ∧ tx = 0 ∧ cnt = 1 ∧ rel = true ∧
        arrivals (stagedBar L c st) ((X.tr g).take i) + 1 ≤
          okPolls (freeBar L c st) ((X.tr g).take i) := by
  intro g i pc tx cnt c st rel sc _ hw hst he
  rw [stagedBar_fbar L c hst] at he
  exact absurd (arrive_by_of hpre hX ht he) hw

/-- `OutputFacts.free_poll`, warps other than 8-11. -/
theorem OutputFacts_free_poll_other :
    ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
      ¬ (8 ≤ warpOf L g ∧ warpOf L g < 12) → st < 2 →
      X.get (g, i) = some ⟨pc, .wait (freeBar L c st) p ok acq sc⟩ →
        8 ≤ warpOf L g ∧ warpOf L g < 12 ∧ c = ctaOf L g ∧
        p % 2 = (okPolls (freeBar L c st) ((X.tr g).take i) + 1) % 2 ∧
        (ok = true → acq = true) := by
  intro g i pc p c st ok acq sc _ hw hst he
  rw [freeBar_fbar L c hst] at he
  exact absurd (wait_by_of hpre hX ht he) hw

/-- `PReadyFacts.p_arrive`, warps 12-15. -/
theorem PReadyFacts_p_arrive_other :
    ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      12 ≤ warpOf L g → st < 2 →
      X.get (g, i) = some ⟨pc, .arrive (pReadyBar L c st) tx cnt rel sc⟩ →
        leadCta (ctaOf L g) = c ∧
          ((warpOf L g < 8 ∧ warpOf L g / 4 = st) ∨ (8 ≤ warpOf L g ∧ warpOf L g < 12)) ∧
          tx = 0 ∧ cnt = 1 ∧ rel = true ∧ sc = .cluster := by
  intro g i pc tx cnt c st rel sc _ hw hst he
  rw [pReadyBar_eq L c ⟨st, hst⟩] at he
  have h := arrive_by_of hpre hX ht he
  simp only [ArriveBy] at h
  omega

/-- `PReadyFacts.p_poll`, warps other than 12. -/
theorem PReadyFacts_p_poll_other :
    ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
      warpOf L g ≠ 12 → st < 2 →
      X.get (g, i) = some ⟨pc, .wait (pReadyBar L c st) p ok acq sc⟩ →
        ctaOf L g = c ∧ warpOf L g = 12 ∧
          p % 2 = okPolls (pReadyBar L c st) ((X.tr g).take i) % 2 ∧
          (ok = true → acq = true ∧ sc = .cluster) := by
  intro g i pc p c st ok acq sc _ h12 hst he
  rw [pReadyBar_eq L c ⟨st, hst⟩] at he
  exact absurd (wait_by_of hpre hX ht he) h12

/-- `P2Facts.p2_poll`, warps other than 12. -/
theorem P2Facts_p2_poll_other :
    ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
      warpOf L g ≠ 12 → st < 2 →
      X.get (g, i) = some ⟨pc, .wait (pReady2Bar L c st) p ok acq sc⟩ →
        ctaOf L g = c ∧ warpOf L g = 12 ∧
          p % 2 = okPolls (pReady2Bar L c st) ((X.tr g).take i) % 2 ∧
          (ok = true → acq = true ∧ sc = .cluster) := by
  intro g i pc p c st ok acq sc _ h12 hst he
  rw [pReady2Bar_eq L c ⟨st, hst⟩] at he
  exact absurd (wait_by_of hpre hX ht he) h12

/-- **`SFullFacts.s_arrive`**: no thread arrives on an S-full barrier. -/
theorem SFullFacts_s_arrive :
    ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, st < 2 →
      X.get (g, i) ≠ some ⟨pc, .arrive (sFullBar L c st) tx cnt rel sc⟩ := by
  intro g i pc tx cnt c st rel sc hst he
  rw [sFullBar_eq L c ⟨st, hst⟩] at he
  exact arrive_by_of hpre hX ht he

/-- **`OFullFacts.o_arrive`**: no thread arrives on an O-full barrier. -/
theorem OFullFacts_o_arrive :
    ∀ {g i pc tx cnt c st : Nat} {rel : Bool} {sc : MbarScope}, st < 2 →
      X.get (g, i) ≠ some ⟨pc, .arrive (oFullBar L c st) tx cnt rel sc⟩ := by
  intro g i pc tx cnt c st rel sc hst he
  rw [oFullBar_eq L c ⟨st, hst⟩] at he
  exact arrive_by_of hpre hX ht he

/-- `OFullFacts.o_poll`, warps other than 8-11. -/
theorem OFullFacts_o_poll_other :
    ∀ {g i pc p c st : Nat} {ok acq : Bool} {sc : MbarScope}, g < L.threads →
      ¬ (8 ≤ warpOf L g ∧ warpOf L g < 12) → st < 2 →
      X.get (g, i) = some ⟨pc, .wait (oFullBar L c st) p ok acq sc⟩ →
        ctaOf L g = c ∧ 8 ≤ warpOf L g ∧ warpOf L g < 12 ∧
          p % 2 = okPolls (oFullBar L c st) ((X.tr g).take i) % 2 ∧
          (ok = true → acq = true ∧ sc = .cluster) := by
  intro g i pc p c st ok acq sc _ hw hst he
  rw [oFullBar_eq L c ⟨st, hst⟩] at he
  exact absurd (wait_by_of hpre hX ht he) hw

/-- `TmemLifeFacts.hs_release`, warps other than 12. -/
theorem TmemLifeFacts_hs_release_other :
    ∀ {g y pc tx c cta : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      warpOf L g ≠ 12 →
      X.get (g, y) = some ⟨pc, .arrive (FBar.loc L cta .dealloc) tx c rel sc⟩ →
        rel = true ∧ sc = .cluster ∧ ∃ b < y, Bar2Sync X g b 1 := by
  intro g y pc tx c cta rel sc _ h12 he
  exact absurd (arrive_by_of hpre hX ht he) h12

/-- `ExitFacts.hs_arrive`, warps other than 12. -/
theorem ExitFacts_hs_arrive_other :
    ∀ {g k pc tx cnt cta : Nat} {rel : Bool} {sc : MbarScope}, g < L.threads →
      warpOf L g ≠ 12 →
      X.get (g, k) = some ⟨pc, .arrive (FBar.loc L cta .dealloc) tx cnt rel sc⟩ →
        rel = true ∧ sc = .cluster ∧
          ∃ i < k, ∃ pci cnti, X.IsBarrier (g, i) 2 cnti pci ∧ barOrd X g i 2 = 1 := by
  intro g k pc tx cnt cta rel sc _ h12 he
  exact absurd (arrive_by_of hpre hX ht he) h12

/-- `ExitFacts.hs_wait`, warps other than 12. -/
theorem ExitFacts_hs_wait_other :
    ∀ {g k pc p cta : Nat} {acq : Bool} {sc : MbarScope}, g < L.threads →
      warpOf L g ≠ 12 →
      X.get (g, k) = some ⟨pc, .wait (FBar.loc L cta .dealloc) p true acq sc⟩ →
        acq = true ∧ sc = .cluster := by
  intro g k pc p cta acq sc _ h12 he
  exact absurd (wait_by_of hpre hX ht he) h12

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsResid2Reg)
/-! # Every thread's register request (`Safety.RegFacts`)

* **No reentry.** No role's step enters its `setmaxnreg` site: the roles' parts
  `Cross.NoRegReentry_soft`, `_corr`, `_mma`, `_store`, `_loader`, `_idle` give
  `Cross.NoRegReentry` for every role (`noRegReentry_all`).
* **First request.** An event of a register request fires at a site of the register-request
  kind (`reg_kind`). A thread at a prologue state or at a register-request site has made no
  request (`reg_state_first`): the prologue has no register-request site, and no role step
  enters one. So a thread's request is its first.
* **Site and count.** The site of the request is its role's `setmaxnreg` site (`Cross.reg_site`)
  and its role is that of the thread's warp (`Cross.role_of_state`). The instruction at the site
  gives the direction and count (`Cert.Shard0.code_setMaxReg_0` to `Cert.Shard7.code_setMaxReg_5`).
* **Exit.** An exit fires at a role's exit site, which is past the role's register request, so
  the thread has made a request before it (`Cross.reg_made`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **`Cross.NoRegReentry` for every role.** -/
theorem noRegReentry_all : Cross.NoRegReentry L := by
  intro g r r' e h
  cases r with
  | softmax d => exact Cross.NoRegReentry_soft h
  | corr d => exact Cross.NoRegReentry_corr h
  | mma d => exact Cross.NoRegReentry_mma h
  | store d => exact Cross.NoRegReentry_store h
  | loader d => exact Cross.NoRegReentry_loader h
  | idle s => exact Cross.NoRegReentry_idle h

/-- A register request fires at a site of the register-request kind. -/
theorem reg_kind {g : Nat} {d : ThreadD} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[(code L g).pc d]? = some ins)
    (hf : Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) e o)
    (hr : Cross.isReg e = true) : nextKind d = .reg := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp only [Cross.isReg, Bool.false_eq_true] at hr
  have hop := fires_setMaxReg_op hf rfl
  have hk := Cross.site_kindOp d hc
  rw [hop] at hk
  generalize nextKind d = k at hk
  cases k <;> first | rfl | simp [Cross.kindOp] at hk

/-- **A thread at a prologue state or at a register-request site has made no request.** -/
theorem reg_state_first (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) {g : Nat}
    (hg : g < L.threads) :
    ∀ j d, V5.Frame.stateAt (code L) X g j = some (some d) →
      (nextKind d = .reg ∨ ∃ p, d = .inl p) → ∀ x ∈ (X.tr g).take j, Cross.isReg x = false := by
  have htr := V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg
  have h := V5.Domain.SiteMachine.run_inv (sound hpre hg) htr
    (fun d es => (nextKind d = .reg ∨ ∃ p, d = .inl p) → ∀ x ∈ es, Cross.isReg x = false)
    (fun _ x hx => (List.not_mem_nil hx).elim) ?_ (.inl rfl)
  · exact fun j d hσ => h j d hσ
  intro d d' pre e t ins o hJ _ _ hc hf hn hd' x hx
  rcases d with p | r
  · rcases List.mem_append.mp hx with hx | hx
    · exact hJ (.inr ⟨p, rfl⟩) x hx
    · rw [List.mem_singleton.mp hx]
      cases hr : Cross.isReg e
      · rfl
      · have := reg_kind hc hf hr
        obtain ⟨s⟩ := p
        cases s <;> simp [nextKind, prologueKind] at this
  · obtain ⟨r', rfl, -⟩ := code_next_inr hn
    rcases hd' with hk | ⟨p, hp⟩
    · exact absurd hk (noRegReentry_all hn)
    · cases hp

/-- **A thread's register request is its first, at its warp's site, with its warpgroup's
direction and count.** -/
theorem reg_request (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc n inst : Nat} {inc : Bool} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩) :
    SetMaxNReg.ordinal X (g, k) = 0 ∧ pc = Safety.regPc (warpOf L g) ∧
      (inc, n) = Safety.regOf (warpOf L g) := by
  obtain ⟨d, t, ins, u, hσ, -, -, -, hc, hf⟩ :=
    Cross.event_cont hpre hX ht (J := fun _ _ _ => True) (fun g _ => Cross.trueJ_run L g) he
      (by rintro (⟨f, hf⟩ | hf) <;> cases hf)
  have hreg : nextKind d = .reg := reg_kind hc hf rfl
  refine ⟨?_, ?_⟩
  · refine List.countP_eq_zero.mpr fun x hx => ?_
    have h0 := reg_state_first hpre hX hg k d hσ (.inl hreg) x hx
    change ¬ Cross.isReg x = true
    simp [h0]
  have hpc := EventFrame.fires_source_pc hf
  have hop := fires_setMaxReg_op hf rfl
  simp only at hpc
  rcases d with p | r
  · obtain ⟨s⟩ := p
    cases s <;> simp [nextKind, prologueKind] at hreg
  have hw := Cross.role_of_state hpre hX hg hσ
  rcases Cross.reg_site r hreg with ⟨s, rfl, hs⟩ | ⟨d, rfl, hs⟩ | ⟨d, rfl, hs⟩ |
      ⟨d, rfl, hs⟩ | ⟨d, rfl, hs⟩ | ⟨d, rfl, hs⟩
  · change kernel.code[s.site.pc]? = some ins at hc
    change pc = s.site.pc at hpc
    rw [hs] at hc hpc
    obtain rfl := (Option.some.inj
        (hc.symm.trans Cert.Shard0.code_setMaxReg_0)).trans Cert.Shard0.instr_setMaxReg_0.eq_def
    simp only [Op.setMaxReg.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simp only [Role.kind, RoleKind.Warp] at hw
    simp [Safety.regPc, Safety.regOf, hw, hpc, Idle.Site.pc]
  · change kernel.code[d.site.pc]? = some ins at hc
    change pc = d.site.pc at hpc
    rw [hs] at hc hpc
    obtain rfl := (Option.some.inj
        (hc.symm.trans Cert.Shard0.code_setMaxReg_1)).trans Cert.Shard0.instr_setMaxReg_1.eq_def
    simp only [Op.setMaxReg.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simp only [Role.kind, RoleKind.Warp] at hw
    simp [Safety.regPc, Safety.regOf, hw, hpc, Loader.Site.pc]
  · change kernel.code[d.site.pc]? = some ins at hc
    change pc = d.site.pc at hpc
    rw [hs] at hc hpc
    obtain rfl := (Option.some.inj
        (hc.symm.trans Cert.Shard1.code_setMaxReg_2)).trans Cert.Shard1.instr_setMaxReg_2.eq_def
    simp only [Op.setMaxReg.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simp only [Role.kind, RoleKind.Warp] at hw
    simp [Safety.regPc, Safety.regOf, hw, hpc, Mma.Site.pc]
  · change kernel.code[d.site.pc]? = some ins at hc
    change pc = d.site.pc at hpc
    rw [hs] at hc hpc
    obtain rfl := (Option.some.inj
        (hc.symm.trans Cert.Shard2.code_setMaxReg_3)).trans Cert.Shard2.instr_setMaxReg_3.eq_def
    simp only [Op.setMaxReg.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simp only [Role.kind, RoleKind.Warp] at hw
    simp [Safety.regPc, Safety.regOf, hw, hpc, Store.Site.pc]
  · change kernel.code[d.site.pc]? = some ins at hc
    change pc = d.site.pc at hpc
    rw [hs] at hc hpc
    obtain rfl := (Option.some.inj
        (hc.symm.trans Cert.Shard2.code_setMaxReg_4)).trans Cert.Shard2.instr_setMaxReg_4.eq_def
    simp only [Op.setMaxReg.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simp only [Role.kind, RoleKind.Warp] at hw
    simp [Safety.regPc, Safety.regOf, hw, hpc, Softmax.Site.pc]
  · change kernel.code[d.site.pc]? = some ins at hc
    change pc = d.site.pc at hpc
    rw [hs] at hc hpc
    obtain rfl := (Option.some.inj
        (hc.symm.trans Cert.Shard7.code_setMaxReg_5)).trans Cert.Shard7.instr_setMaxReg_5.eq_def
    simp only [Op.setMaxReg.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop
    simp only [Role.kind, RoleKind.Warp] at hw
    have h8 : ¬ warpOf L g < 8 := by omega
    have h12 : warpOf L g < 12 := hw.2
    simp [Safety.regPc, Safety.regOf, h8, h12, hpc, Correction.Site.pc]

/-- **A thread exits after its register request.** -/
theorem reg_exit (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc : Nat} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .exit⟩) : 1 ≤ SetMaxNReg.ordinal X (g, k) := by
  obtain ⟨d, t, ins, o, hσ, -, -, -, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (J := fun _ _ _ => True)
        (fun g _ => Cross.trueJ_run L g) he
      nofun
  have hk := Cross.site_kindOp d hc
  have hex : nextKind d = .exit := by
    generalize nextKind d = k at hk
    rcases fires_exit_op hf rfl with hop | hop <;> rw [hop] at hk <;>
      cases k <;> first | rfl | simp [Cross.kindOp] at hk
  rcases d with p | r
  · obtain ⟨s⟩ := p
    cases s <;> simp [nextKind, prologueKind] at hex
  obtain ⟨x, hx, hr⟩ := Cross.reg_made hpre hX hg k r hσ (by rw [hex]; decide)
  exact List.countP_pos_iff.mpr ⟨x, hx, hr⟩

/-- **The thread layer's facts for the register requests** (`Safety.RegFacts`). -/
theorem RegFacts_holds (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) : Safety.RegFacts L X where
  request hg hreq := reg_request hpre hX ht hg hreq
  exit hg he := reg_exit hpre hX ht hg he

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsShfl)
/-! # The shuffle fields of `FloatFacts`

Every shuffle of the kernel is a full-warp `shfl.sync.idx` from lane 0 whose source is the value
the state before it expects (`shfl_form` of `Tracked.lean`, `opv`). Two lanes of a warp at their
`n`-th shuffles are at states with the same shuffle count (`shflJ`), and the expected value is a
function of the warp and that count (`opv_eq`); a lane at its exit has made more shuffles than
any lane of its warp makes (`exit_cnt`). These give, in an execution whose threads the machine
follows:

* `FloatFacts_shfl_form`: every shuffle is `idx` from lane 0 over the full warp;
* `FloatFacts_shfl_uniform`: the `n`-th shuffles of two lanes of a warp have one source value;
* `FloatFacts_shfl_live`: lane 0 of a warp does not exit before its `n`-th shuffle when a lane of
  the warp makes one. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- The state before a thread's event, with the shuffle-count run invariant and the role's
warp. -/
theorem shfl_origin {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ d t ins o, V5.Frame.stateAt (code L) X g k = some (some d) ∧
      shflJ L g d ((X.tr g).take k) ∧ (code L g).AtD d t ∧ (code L g).inv d ∧
      kernel.code[(code L g).pc d]? = some ins ∧
      Fires ((code L g).pc d) (eventTmpl asms L g t ins.op) e o ∧
      ∀ r, d = .inr r → r.kind.Warp (warpOf L g) := by
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (J := shflJ L)
        (fun _ hg => shflJ_run hpre hg) he hub
  have hg := V5.Frame.lt_of_get hX he
  refine ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf, ?_⟩
  rintro r rfl
  exact role_warp_run hpre hg
      (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k r hσ

/-- A shuffle event is its state's broadcast of the expected value, at a shuffle site. -/
theorem shfl_event {g k pc b c : Nat} {md : ShflMode} {a recv : Value} {ok : Bool}
    (he : X.get (g, k) = some ⟨pc, .shfl md a b c recv ok⟩) :
    ∃ d, V5.Frame.stateAt (code L) X g k = some (some d) ∧ shflJ L g d ((X.tr g).take k) ∧
      (code L g).inv d ∧ (∀ r, d = .inr r → r.kind.Warp (warpOf L g)) ∧
      isShflSite d = true ∧ md = .idx ∧ a = opv L g d ∧ b = 0 ∧ c = 31 := by
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hi, hc, hf, hk⟩ := shfl_origin hpre hX ht he nofun
  obtain ⟨hs, recv', ok', he'⟩ := shfl_form hat hc hf rfl
  simp only [Event.mk.injEq, Kind.shfl.injEq] at he'
  obtain ⟨-, h1, h2, h3, h4, -, -⟩ := he'
  exact ⟨d, hσ, hJ, hi, hk, hs, h1, h2, h3, h4⟩

/-- **Every shuffle is a full-warp `shfl.sync.idx` from lane 0.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.FloatFacts_shfl_form :
    ∀ {g i pc b c : Nat} {md : ShflMode} {a recv : Value} {ok : Bool}, g < L.threads →
      X.get (g, i) = some ⟨pc, .shfl md a b c recv ok⟩ → md = .idx ∧ b = 0 ∧ c = 31 := by
  intro g i pc b c md a recv ok _ he
  obtain ⟨-, -, -, -, -, -, h1, -, h3, h4⟩ := shfl_event hpre hX ht he
  exact ⟨h1, h3, h4⟩

/-- **The `n`-th shuffles of two lanes of a warp have the same source value.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.FloatFacts_shfl_uniform :
    ∀ {g h i j n pc pc' b b' c c' : Nat} {md md' : ShflMode}
      {a a' r r' : Value} {o o' : Bool}, SameWarp L g h → X.ShflK (g, i) n →
      X.ShflK (h, j) n →
      X.get (g, i) = some ⟨pc, .shfl md a b c r o⟩ →
      X.get (h, j) = some ⟨pc', .shfl md' a' b' c' r' o'⟩ → a = a' := by
  intro g h i j n pc pc' b b' c c' md md' a a' r r' o o' hw hKg hKh heg heh
  obtain ⟨dg, -, hJg, hig, hkg, hsg, -, rfl, -⟩ := shfl_event hpre hX ht heg
  obtain ⟨dh, -, hJh, hih, hkh, hsh, -, rfl, -⟩ := shfl_event hpre hX ht heh
  refine opv_eq hpre hw hJg hJh hig hih hkg hkh hsg hsh ?_
  rw [← hJg.2.1, ← hJh.2.1]
  exact hKg.2.trans hKh.2.symm

/-- **Lane 0 of a warp does not exit before its `n`-th shuffle** when a lane of the warp makes
one. -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.FloatFacts_shfl_live :
    ∀ {g i n : Nat}, g < L.threads → X.ShflK (g, i) n →
      ¬ ShflExited X (g - laneOf L g) n := by
  intro g i n hg hK ⟨k, pc, hex, hcnt⟩
  obtain ⟨⟨pcs, md, a, b, c, r, o, he⟩, hn⟩ := hK
  obtain ⟨dg, -, hJg, hig, hkg, hsg, -⟩ := shfl_event hpre hX ht he
  have hpos : 0 < L.block := by rw [hpre.block]; decide
  obtain ⟨hw0, -⟩ := laneZero_sameWarp hpos hg
  obtain ⟨d0, t0, ins0, o0, -, hJ0, hat0, hi0, hc0, hf0, hk0⟩ :=
    shfl_origin hpre hX ht hex nofun
  have hret : retOp ins0.op = true := retOp_of_fires hf0 rfl
  have hpc := OpPcsFast.mem kernel_ret_pcs hc0 hret
  simp only [List.mem_singleton] at hpc
  have hlt := exit_cnt hpre hw0 hJg hJ0 hig hi0 hkg hk0 hsg hpc
  rw [← hJg.2.1, ← hJ0.2.1] at hlt
  change ((X.tr g).take i).countP Execution.isShfl = n at hn
  omega

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- (merged from Ref.FactsSoftLow)
/-! # `TcMmaThreadFacts.soft_low` and `soft_high`

At its P-ready arrival of tile `T` of item `i` a softmax thread has made `4 n i + 4 T + 3`
probability stores, and at the tile's warp barrier `4 n i + 4 T + 4`. The store of a column
`64 + 16 c + j` of the tile is the thread's store of ordinal `4 n i + 4 T + c`
(`nth_countP` finds it), at the site `pst lp c` of the tile (the count of its state decomposes
into item, tile and site), so it comes before the arrival when `c < 3` and before the warp
barrier when `c = 3`, with `n i + T + 1` S-full polls before it. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Store ordinals decompose into item, tile and site. -/
theorem st_decomp {n i T c i' T' c' : Nat} (hT : T < n) (hT' : T' < n) (hc : c < 4) (hc' : c' < 4)
    (h : 4 * n * i + (4 * T + c) = 4 * n * i' + (4 * T' + c')) : i = i' ∧ T = T' ∧ c = c' := by
  have e1 : 4 * n * i + (4 * T + c) = 4 * (n * i + T) + c := by ring
  have e2 : 4 * n * i' + (4 * T' + c') = 4 * (n * i' + T') + c' := by ring
  rw [e1, e2] at h
  have hcc : c = c' := by omega
  have hq : n * i + T = n * i' + T' := by omega
  obtain ⟨h1, h2⟩ := tile_inj hT hT' hq
  exact ⟨h1, h2, hcc⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **The store of ordinal `4 n i + 4 T + c`** of a softmax thread, before event `e` when the
thread has made more stores there: it is at site `pst lp c` of tile `T` of item `i`, writing the
stage's columns `64 + 16 c …`, after `n i + T + 1` S-full polls. -/
theorem soft_nth_st {g e i T c : Nat} (hw : warpOf L g < 8) (hT : T < Softmax.trips L)
    (hc : c < 4)
    (hlt : 4 * Softmax.trips L * i + (4 * T + c) <
      tcStsIn (Softmax.tmem L g 64) (Softmax.tmem L g 128) ((X.tr g).take e)) :
    ∃ k a, ∃ vals : List Value, k < e ∧ X.TSt (g, k) a vals .s32x32b ∧ vals.length = 16 ∧
      a = Softmax.tmem L g (64 + 16 * c) ∧
      sPolls L X g (warpOf L g / 4) k = Softmax.trips L * i + T + 1 := by
  obtain ⟨k, hk, x, hx, hp, hcnt⟩ := nth_countP hlt
  have hx' : X.get (g, k) = some x := hx
  obtain ⟨xpc, xk⟩ := x
  obtain ⟨a, vals, sh, rfl⟩ : ∃ a vals sh, xk = .tc (.st a vals sh) := by
    cases xk <;> simp_all [tcStAt]
    rename_i tk
    cases tk <;> simp_all
  obtain rfl := tc_shape_of_get hpre hX ht hx' (.inr rfl)
  obtain ⟨d, lp, c', -, hcn, hi, hs, ha, hl⟩ := soft_tst hpre hX ht hw hx'
  obtain ⟨h1, h2, h3, -⟩ := soft_tile hpre hi (.inr ⟨lp, c', hs⟩)
  have q := hcn.tcSt
  unfold tcStsIn at q
  rw [hcnt, h3, hs] at q
  simp only at q
  obtain ⟨hii, hTT, hcc⟩ := st_decomp hT h2 hc c'.isLt q
  refine ⟨k, a, vals, hk, ⟨xpc, hx'⟩, hl, by rw [ha, ← hcc], ?_⟩
  unfold sPolls
  rw [soft_sFullBar, hcn.score, h1, ← hii, ← hTT]
  omega

/-- **`TcMmaThreadFacts.soft_low`.** -/
theorem TcMmaThreadFacts_soft_low {h e pc tx cnt col : Nat} {rel : Bool} {sc : MbarScope}
    (_hh : h < L.threads) (hw : warpOf L h < 8)
    (he : X.get (h, e) = some ⟨pc,
      .arrive (pReadyBar L (leadCta (ctaOf L h)) (warpOf L h / 4)) tx cnt rel sc⟩)
    (hp : InP (warpOf L h / 4) (tcDataCell32 L h 0 col))
    (hn : ¬ InPHigh (warpOf L h / 4) (tcDataCell32 L h 0 col)) :
    ∃ k a j, ∃ vals : List Value, k < e ∧ X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧
      tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
      sPolls L X h (warpOf L h / 4) k = pArr L X h (warpOf L h / 4) e + 1 := by
  obtain ⟨d, -, hc, hi, -, -, -, hsite⟩ := soft_arrive hpre hX ht hw he
  have hso : Softmax.stOf L h = warpOf L h / 4 := rfl
  rcases hsite with ⟨lp, hs, -⟩ | ⟨lp, -, hm⟩
  swap
  · rw [← soft_pReady2Bar] at hm
    simp only [pReadyBar, pReady2Bar, Loc.mk.injEq] at hm
    omega
  simp only [InP, InPHigh, tcDataCell32, Nat.zero_mod, Nat.zero_add] at hp hn
  have hT := soft_trips_pos hpre
  have ht0 := hi.tile0
  have htr := hi.trip
  have hpos : Softmax.tileNo d < Softmax.trips L ∧ Softmax.pPos d = Softmax.tileNo d ∧
      Softmax.stPos d = 4 * Softmax.tileNo d + 3 := by
    obtain ⟨site, ii, tt, w, mm, l⟩ := d
    simp only at hs ht0 htr ⊢
    subst hs
    cases lp <;> simp [Softmax.pPos, Softmax.stPos, Softmax.tileNo, Softmax.Site.tile0,
      Softmax.Site.inTrip, Softmax.Site.afterP] at ht0 htr ⊢ <;> omega
  obtain ⟨hT', hpp, hsp⟩ := hpos
  set c := (col - (128 * (warpOf L h / 4) + 64)) / 16 with hcdef
  set j := (col - (128 * (warpOf L h / 4) + 64)) % 16 with hjdef
  have hc3 : c < 3 := by omega
  have hlt : 4 * Softmax.trips L * d.i + (4 * Softmax.tileNo d + c) <
      tcStsIn (Softmax.tmem L h 64) (Softmax.tmem L h 128) ((X.tr h).take e) := by
    rw [hc.tcSt, hsp]; omega
  obtain ⟨k, a, vals, hk, hst, hl, ha, hS⟩ := soft_nth_st hpre hX ht hw hT' (by omega) hlt
  refine ⟨k, a, j, vals, hk, hst, by omega, ?_, ?_⟩
  · have hcol := soft_column L h h (64 + 16 * c) j hw (by omega)
    rw [← ha] at hcol
    simp only [tcDataCell32, Nat.zero_mod, Nat.zero_add, TcMma.Cell.mk.injEq, true_and]
    simp only [tcDataCell32] at hcol
    omega
  · unfold pArr
    rw [hS, soft_pReadyBar, hc.pReady, hpp]

/-- **`TcMmaThreadFacts.soft_high`.** -/
theorem TcMmaThreadFacts_soft_high {h b m inst col : Nat} (_hh : h < L.threads)
    (hw : warpOf L h < 8) (he : X.WarpBar (h, b) m inst)
    (hp : InP (warpOf L h / 4) (tcDataCell32 L h 0 col))
    (hn : InPHigh (warpOf L h / 4) (tcDataCell32 L h 0 col)) :
    ∃ k a j, ∃ vals : List Value, k < b ∧ X.TSt (h, k) a vals .s32x32b ∧ j < vals.length ∧
      tcDataCell32 L h a j = tcDataCell32 L h 0 col ∧
      sPolls L X h (warpOf L h / 4) k = warpBars X h b + 1 := by
  obtain ⟨pc, he⟩ := he
  obtain ⟨d, t, ins, o, -, hc, hi, -, -, -, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  have hso : Softmax.stOf L h = warpOf L h / 4 := rfl
  obtain ⟨lp, hs⟩ : ∃ lp, d.site = .warpBar lp := by
    unfold Softmax.Ev at hev
    cases hsd : d.site <;> simp only [hsd, reduceCtorEq, exists_false] at hev
    all_goals exact ⟨_, rfl⟩
  simp only [InP, InPHigh, tcDataCell32, Nat.zero_mod, Nat.zero_add] at hp hn
  have hT := soft_trips_pos hpre
  have ht0 := hi.tile0
  have htr := hi.trip
  have hpos : Softmax.tileNo d < Softmax.trips L ∧ Softmax.wbPos d = Softmax.tileNo d ∧
      Softmax.stPos d = 4 * Softmax.tileNo d + 4 := by
    obtain ⟨site, ii, tt, w, mm, l⟩ := d
    simp only at hs ht0 htr ⊢
    subst hs
    cases lp <;> simp [Softmax.wbPos, Softmax.stPos, Softmax.tileNo, Softmax.Site.tile0,
      Softmax.Site.inTrip, Softmax.Site.afterWB] at ht0 htr ⊢ <;> omega
  obtain ⟨hT', hwp, hsp⟩ := hpos
  set j := col - (128 * (warpOf L h / 4) + 112) with hjdef
  have hlt : 4 * Softmax.trips L * d.i + (4 * Softmax.tileNo d + 3) <
      tcStsIn (Softmax.tmem L h 64) (Softmax.tmem L h 128) ((X.tr h).take b) := by
    rw [hc.tcSt, hsp]; omega
  obtain ⟨k, a, vals, hk, hst, hl, ha, hS⟩ := soft_nth_st hpre hX ht hw hT' (by omega) hlt
  refine ⟨k, a, j, vals, hk, hst, by omega, ?_, ?_⟩
  · have hcol := soft_column L h h (64 + 16 * 3) j hw (by omega)
    rw [← ha] at hcol
    simp only [tcDataCell32, Nat.zero_mod, Nat.zero_add, TcMma.Cell.mk.injEq, true_and]
    simp only [tcDataCell32] at hcol
    omega
  · unfold warpBars
    rw [hS, hc.warpBar, hwp]

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsSoftStoreF32)
/-! # The softmax statistics words as single-precision words

A softmax statistics store writes the bytes of the rescale factor's register (`alphaWord`: the
bits `0f3F800000` of `1`, or the number `2 ^ gap`) or of the row sum's (a number) (`soft_wr`):
each is a canonical single-precision word that rebuilds from its bytes (`F32Word`,
`FloatFacts_soft_store_f32`). A statistics arrival of generation `(n + 1) j + t + 1` (`t < n`) is
the named barrier `gen 1` of loop trip `t` or the item's last `gen 2`; the event before it is the
trip's store of the rescale factor or the item's store of the row sum (the only sites stepping to
them), of the same generation (`FloatFacts_soft_arrive_store`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A single-precision payload or a 32-bit pattern that reads as `x` is a canonical word of
`x`. -/
theorem f32Val_of {v : Value} {x : ℝ}
    (hf : (∃ y, v = .float .f32 y) ∨ ∃ b : BitVec 64, v = .bits 32 b ∧ b.toNat < 2 ^ 32)
    (hr : valFloat .f32 v = .ok x) : F32Val v x := by
  refine ⟨?_, hr⟩
  rcases hf with ⟨y, rfl⟩ | h
  · rw [valFloat_float] at hr
    cases hr
    exact .inl rfl
  · exact .inr h

/-- The rescale factor's word is a canonical single-precision word, on payload words and a
reference that is a number. -/
theorem alphaV_f32Val {L : Launch} (hsc : Softmax.ScaleOk L) {d : Softmax.D} {x : ℝ}
    (hm : d.m = .float .f32 x) (hw : Softmax.WordsF32 d.w) :
    F32Val (Softmax.alphaV L d) (Softmax.alpha L d) := by
  refine f32Val_of ?_ (Softmax.alphaV_read hsc hm hw)
  unfold Softmax.alphaV
  split
  · exact .inr ⟨_, rfl, by decide⟩
  · rw [Softmax.gapV_read hsc hm hw, Softmax.ex2E_fin valFloat_float]
    exact .inl ⟨_, rfl⟩

theorem f32Word_of {v : Value} {x : ℝ} (hv : F32Val v x) : F32Word v.toBytes x := by
  refine ⟨v, rfl, rebuild_scalar (by rw [hv.bytes_eq]; decide) ?_, hv⟩
  rcases hv.1 with rfl | ⟨b, rfl, -⟩ <;> rfl

theorem f32Val_float (x : ℝ) : F32Val (.float .f32 x) x :=
  ⟨.inl rfl, by simp [valFloat, pure, Except.pure]⟩

/-- The sites stepping to the named barriers `gen 1` and `gen 2`. -/
theorem soft_gen_prev_site {L : Launch} {g : Nat} {d d' : Softmax.D} {e : Event}
    (hn : Softmax.next L g d e = some (some d')) :
    (d'.site = .gen 1 → d.site = .alphaSt) ∧ (d'.site = .gen 2 → d.site = .lSt) := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  rcases site with _ | _ | w | lp | ⟨lp, c⟩ | ⟨lp, c⟩ | _ | j | ⟨lp, c⟩ | ⟨lp, c⟩ | lp |
    lp | lp | lp | _ | _ | _
  all_goals (try rcases Softmax.fin4_cases w with rfl | rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin3_cases j with rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin2_cases c with rfl | rfl)
  all_goals (try cases lp)
  all_goals simp only [Softmax.next, Softmax.nextItem, Softmax.afterStats,
    Softmax.afterLoad] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
  (ht : V5.Frame.Tracked (code L) X)
include hpre hX ht

/-- **At a statistics store site, after single-precision loads, the reference, the row sum
and the words are single-precision payloads.** -/
theorem stats_f32 {g i : Nat} {d : Softmax.D} (hw : warpOf L g < 8)
    (hc : Softmax.Counts L g d ((X.tr g).take i)) (hs : d.site = .alphaSt ∨ d.site = .lSt)
    (hld : ∀ k < i, ∀ pc a' (vals' : List Value),
      X.get (g, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') :
    (∃ x, d.m = .float .f32 x) ∧ (∃ y, d.l = .float .f32 y) ∧
      (d.site = .alphaSt → Softmax.WordsF32 d.w) := by
  have hF := soft_loadsF32_of hpre hX ht hw hld
  obtain ⟨-, hR⟩ := hc.refs hF (Softmax.scale_ok hpre)
  obtain ⟨hm, hl⟩ := hR (by rcases hs with h | h <;> simp [h, Softmax.Site.inTrip])
  exact ⟨⟨_, hm⟩, ⟨_, hl⟩, fun h =>
    Softmax.words_f32 hc.words hF (by simp [Softmax.chunks, h])⟩

/-- **`FloatFacts.soft_store_f32`**, once the thread's earlier loads returned single-precision
floats. -/
theorem FloatFacts_soft_store_f32 {g i pc : Nat} {a : Acc} {ws : List Byte} (_hg : g < L.threads)
    (hw : warpOf L g < 8) (he : X.get (g, i) = some ⟨pc, .wr a ws⟩)
    (_hs : SoftStore L X g i a true)
    (hld : ∀ k < i, ∀ pc a' (vals' : List Value),
      X.get (g, k) = some ⟨pc, .tc (.ld a' vals' .s32x32b)⟩ → F32s vals') :
    ∃ x, F32Word ws x := by
  obtain ⟨d, -, hc, -, -, -, hs⟩ := soft_wr hpre hX ht hw he
  obtain ⟨⟨xm, hm⟩, ⟨yl, hl⟩, hwf⟩ :=
    stats_f32 hpre hX ht hw hc (hs.imp (·.1) (·.1)) hld
  rcases hs with ⟨hs, rfl⟩ | ⟨-, v, hv, rfl⟩
  · exact ⟨_, f32Word_of (alphaV_f32Val (Softmax.scale_ok hpre) hm (hwf hs))⟩
  · rw [hl, storeValue_of_bytes (by rfl)] at hv
    cases hv
    exact ⟨_, f32Word_of (f32Val_float yl)⟩

/-- A softmax statistics store is a `SoftStore`. -/
theorem soft_softStore {g i pc : Nat} {a : Acc} {ws : List Byte} (hw : warpOf L g < 8)
    (he : X.get (g, i) = some ⟨pc, .wr a ws⟩) : SoftStore L X g i a true := by
  obtain ⟨d, -, -, -, hl, hsz, -⟩ := soft_wr hpre hX ht hw he
  have hb := hpre.block
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hcov : a.Covers a.loc := ⟨rfl, rfl, le_rfl, by omega⟩
  have hin : InStatsArea L a.loc := by
    rw [hl]
    simp only [InStatsArea, Softmax.sb, Softmax.tidOf]
    simp only [warpOf] at hw
    refine ⟨by trivial, by omega, by omega⟩
  rcases Facts.Soft.stats_access hpre hX ht hw (.inr (.inl ⟨ws, ⟨pc, he⟩, rfl⟩)) hcov hin with
    ⟨-, h⟩ | ⟨h8, -⟩
  · exact h
  · omega

/-- **`FloatFacts.soft_arrive_store`.** -/
theorem FloatFacts_soft_arrive_store {g y pc id : Nat} {cnt : Option Nat} {md : BarMode}
    (_hg : g < L.threads) (hw : warpOf L g < 8) (he : X.get (g, y) = some ⟨pc, .bar id cnt md⟩)
    (hid : id ≠ 2)
    (hG : ∃ j t, t < kvTiles L ∧ barOrd X g y id = (kvTiles L + 1) * j + t + 1) :
    ∃ i < y, ∃ pc' a ws, X.get (g, i) = some ⟨pc', .wr a ws⟩ ∧ SoftStore L X g i a true ∧
      barOrd X g i id = barOrd X g y id := by
  rcases soft_bar hpre hX ht hw he with ⟨h, -⟩ | ⟨-, -, rfl⟩
  · exact absurd h hid
  obtain ⟨d, t, ins, o, hσ, hc, hi, -, -, -, hev⟩ :=
    soft_state hpre hX ht he hw (fun _ _ h => by cases h) (by simp [Prologue.ProKind])
  obtain ⟨j, tt, htt, hb⟩ := hG
  rw [soft_barOrd_gen hpre hX ht hw hc] at hb
  have hn1 : kvTiles L = Softmax.trips L := rfl
  rw [hn1] at htt hb
  -- the site is `gen 1` or `gen 2`
  have hsite : d.site = .gen 1 ∨ d.site = .gen 2 := by
    have hla := hi.last
    have htr := hi.trip
    have ht0 := hi.tile0
    obtain ⟨site, ii, t', ww, mm, ll⟩ := d
    simp only at hla htr ht0 hb ⊢
    cases site <;> simp only [Softmax.Ev, Kind.bar.injEq, reduceCtorEq, exists_false] at hev
    all_goals (try omega)
    rename_i jj
    rcases Softmax.fin3_cases jj with rfl | rfl | rfl
    · exfalso
      have := ht0 rfl
      simp [Softmax.genPos, Softmax.tileNo, Softmax.Site.tile0, Softmax.Site.afterGen] at hb
      have h1 : ((Softmax.trips L + 1) * ii) % (Softmax.trips L + 1) = 0 := Nat.mul_mod_right _ _
      have h2 : ((Softmax.trips L + 1) * j + tt + 1) % (Softmax.trips L + 1) = tt + 1 := by
        rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hb] at h1
      omega
    · exact .inl rfl
    · exact .inr rfl
  -- the event before it
  obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := by
    rcases y with _ | y'
    · exfalso
      have hst := hc.stats
      simp only [List.take_zero, okPolls, List.countP_nil] at hst
      have hla := hi.last
      obtain ⟨site, ii, t', ww, mm, ll⟩ := d
      simp only at hsite hst hla
      rcases hsite with rfl | rfl <;>
        simp [Softmax.statsPos, Softmax.Site.inItem, Softmax.Site.tile0] at hst <;> omega
    · exact ⟨y', rfl⟩
  have hlen : y' < (X.tr g).length := by
    have := (List.getElem?_eq_some_iff.mp he).1; simp only at this; omega
  obtain ⟨x, hx⟩ : ∃ x, X.get (g, y') = some x := ⟨_, List.getElem?_eq_getElem hlen⟩
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  obtain ⟨D0, hσ0⟩ := V5.Frame.event_state hC hX ht hx
    (fun pc f h => Cross.not_ends_of_lt hX hx he (by omega) (.inl ⟨f, by rw [h]⟩))
  have hstep : V5.Frame.stateAt (code L) X g (y' + 1) = (code L g).next D0 x := by
    have hx' : (X.tr g)[y']? = some x := hx
    rw [V5.Frame.stateAt_succ hx', hσ0]
    rfl
  rw [hσ] at hstep
  replace hstep := hstep.symm
  -- the previous state is a softmax state at the store site
  obtain ⟨d0, rfl, hs0⟩ : ∃ d0 : Softmax.D, D0 = .inr (.softmax d0) ∧
      (d.site = .gen 1 → d0.site = .alphaSt) ∧ (d.site = .gen 2 → d0.site = .lSt) := by
    rcases D0 with p | r
    · exfalso
      simp only [code, Option.map_eq_some_iff] at hstep
      obtain ⟨o, -, ho⟩ := hstep
      cases o with
      | none => cases ho
      | some q =>
        simp only [Option.bind_some] at ho
        rcases q with p' | k
        · simp [handoff] at ho
        · simp only [handoff, Option.map_eq_some_iff] at ho
          obtain ⟨r, hr, hr'⟩ := ho
          injection hr' with hr'
          subst hr'
          cases k <;> simp only [Role.start, Option.some.injEq, reduceCtorEq] at hr
          injection hr with hr
          subst hr
          rcases hsite with h | h <;> simp [Softmax.start] at h
    · cases r with
      | softmax d0 =>
        refine ⟨d0, rfl, ?_⟩
        simp only [code] at hstep
        cases hn0 : Softmax.next L g d0 x with
        | none => rw [hn0] at hstep; cases hstep
        | some o =>
          rw [hn0] at hstep
          cases o with
          | none => simp at hstep
          | some d1 =>
            simp only [Option.map_some, Option.some.injEq, Function.comp, Sum.inr.injEq,
              Role.softmax.injEq] at hstep
            subst hstep
            exact soft_gen_prev_site hn0
      | _ =>
        exfalso
        obtain ⟨r', h1, h2⟩ := code_next_inr hstep
        injection h1 with h1
        subst h1
        simp [Role.kind] at h2
  -- the event before is the store
  obtain ⟨hev0, -, -⟩ := soft_ev_at hpre hX ht hσ0 hx
  have hwr : ∃ pc' a ws, x = ⟨pc', .wr a ws⟩ := by
    have hs0' : d0.site = .alphaSt ∨ d0.site = .lSt := by
      rcases hsite with h | h
      · exact .inl (hs0.1 h)
      · exact .inr (hs0.2 h)
    unfold Softmax.Ev at hev0
    rcases hs0' with h | h <;> rw [h] at hev0 <;>
      obtain ⟨sz, acq, rel, sc, el, rx, bs, hk⟩ := hev0 <;>
      exact ⟨x.pc, _, bs, by cases x with | mk xp xk => simp only at hk; subst hk; rfl⟩
  obtain ⟨pc', a, ws, rfl⟩ := hwr
  refine ⟨y', by omega, pc', a, ws, hx, soft_softStore hpre hX ht hw hx, ?_⟩
  unfold barOrd
  have hx' : (X.tr g)[y']? = some ⟨pc', .wr a ws⟩ := hx
  rw [List.take_add_one, hx', Option.toList_some, List.countP_append]
  simp [Execution.isBarId]

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsStoreTma)
/-! # The store warp's tensor stores: `StoreFacts.spec` and `OutputFacts.store_tma`

A tensor store fires at a TMA site `tma st hh` of item `n` of a thread of warp 13
(`Facts.store_tma_origin`), with the specification of that half of that stage of that item.
There the store warp's counts (`Store.Counts`) give: one more successful poll of the stage's
staged barrier than free arrivals of the stage, `n` of them; `n` earlier
stores at the instruction (`Counts.tmas`; every earlier event at a TMA position is a store,
`pc_store`); and `2 n + st` earlier commits. Its source bytes are in the stage's buffer
(`readLoc_stage`). A later free arrival of the stage or the exit comes after the stage's free
arrival of item `n` (the `n`-th one, `nth_countP`), which the bulk wait leaving `1 - st` groups
reading precedes (`Counts.lastWait`); that wait follows `2 n + 2` commits, so it observes the
store (`observes_of_commits`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### The source bytes -/

theorem mapO_box (P : Params) :
    TensorTile.count (FlashAttn4Fwd.mapO P.oBase P.sq P.h P.b P.oFill P.oClass).box 0 = 64 ∧
      TensorTile.rows (FlashAttn4Fwd.mapO P.oBase P.sq P.h P.b P.oFill P.oClass).box = 128 ∧
      (FlashAttn4Fwd.mapO P.oBase P.sq P.h P.b P.oFill P.oClass).format = .f16 ∧
      (FlashAttn4Fwd.mapO P.oBase P.sq P.h P.b P.oFill P.oClass).swizzle = .b128 := by
  simp [FlashAttn4Fwd.mapO, FlashAttn4Fwd.encodeTiled, TensorTile.count, TensorTile.step,
    TensorTile.rows, TensorTile.rowsOf]

/-- **The source bytes of a TMA store** are in its stage's buffer of the thread's CTA. -/
theorem readLoc_stage {g j st hh x y k : Nat} {l : Loc} (hhh : hh < 2)
    (h : TensorStore.readLoc (oSpec P L g j st hh) x y k = some l) :
    InStage L (ctaOf L g) st l := by
  have hw : TensorStore.readLoc (oSpec P L g j st hh) x y k =
      TensorCopy.writeLoc ⟨(oSpec P L g j st hh).toTensorBox, ⟨.shared, 0, 0⟩, true, .one⟩
        x y k := rfl
  rw [hw] at h
  obtain ⟨h0, hR, hfm, hsw⟩ := mapO_box P
  obtain ⟨hx, hy, hb⟩ := TensorCopy.writeLoc_bounds h
  have hx' : x < 64 := by rw [← h0]; exact hx
  have hy' : y < 128 := by rw [← hR]; exact hy
  have hb' : k < 2 := by
    have : TensorDescriptor.Format.bytes .f16 = 2 := rfl
    rw [← this, ← hfm]; exact hb
  rw [TensorCopy.box_writeLoc h0 hR hfm hsw hx' hy' hb'] at h
  have hoff := TensorCopy.box_offset_lt (base := stageBase L st hh) (R := 128) hx' hy' hb'
  simp only [Option.some.injEq] at h
  rw [← h]
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [oSpec, stageBase] at hoff ⊢ <;> omega

/-! ### Events at the TMA positions are stores -/

theorem pc_store_of (hX : Consistent L kernel asms mem0 X) {g j k : Nat} {x e : Event}
    {st hh : Fin 2} (hx : X.get (g, j) = some x) (he : X.get (g, k) = some e) (hjk : j < k)
    (hpc : x.pc = (Store.Site.tma st hh).pc) : Store.isStore x = true := by
  have hend := Cross.not_ends_of_lt hX hx he hjk
  rcases get_source hX hx with ⟨f, hf⟩ | ⟨t, ins, o, -, hc, hf⟩
  · exact absurd (.inl ⟨f, hf⟩) hend
  rw [hpc] at hc hf
  have hk : ∀ op, ins.op = op → ((∃ a s, x.kind = .tensorStore a s) ∨ ∃ f, x.kind = .ub f) →
      Store.isStore x = true := by
    intro op _ h
    rcases h with ⟨a, s, h⟩ | ⟨f, h⟩
    · simp [Store.isStore, h]
    · exact absurd (.inl ⟨f, h⟩) hend
  rcases Store.fin2_cases st with rfl | rfl <;> rcases Store.fin2_cases hh with rfl | rfl
  · obtain rfl := (Option.some.inj
      (hc.symm.trans Cert.Shard2.code_bulkCopy_10)).trans Cert.Shard2.instr_bulkCopy_10.eq_def
    exact hk _ rfl (fires_cpTensorStore_kind hf)
  · obtain rfl := (Option.some.inj
      (hc.symm.trans Cert.Shard2.code_bulkCopy_11)).trans Cert.Shard2.instr_bulkCopy_11.eq_def
    exact hk _ rfl (fires_cpTensorStore_kind hf)
  · obtain rfl := (Option.some.inj
      (hc.symm.trans Cert.Shard2.code_bulkCopy_13)).trans Cert.Shard2.instr_bulkCopy_13.eq_def
    exact hk _ rfl (fires_cpTensorStore_kind hf)
  · obtain rfl := (Option.some.inj
      (hc.symm.trans Cert.Shard2.code_bulkCopy_14)).trans Cert.Shard2.instr_bulkCopy_14.eq_def
    exact hk _ rfl (fires_cpTensorStore_kind hf)

/-- Before an event of the thread, the events at a TMA position are its stores. -/
theorem pc_count (hX : Consistent L kernel asms mem0 X) {g k : Nat} {e : Event} {st hh : Fin 2}
    (he : X.get (g, k) = some e) :
    ((X.tr g).take k).countP (·.pc == (Store.Site.tma st hh).pc) =
      ((X.tr g).take k).countP
        (fun x => x.pc == (Store.Site.tma st hh).pc && Store.isStore x) := by
  apply List.countP_congr
  intro x hx
  obtain ⟨j, hj', hget⟩ := get_of_mem_take hx
  constructor
  · intro h
    simp only [beq_iff_eq] at h
    simp [h, pc_store_of hX hget he hj' h]
  · intro h
    simp only [Bool.and_eq_true] at h
    exact h.1

/-! ### The free arrivals and the exit of a store lane -/

theorem Facts.store_free_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g f pc tx cnt st : Nat} {rel : Bool} {sc : MbarScope}
    (hg : g < L.threads) (hw : warpOf L g = 13) (hst : st < 2)
    (he : X.get (g, f) = some ⟨pc, .arrive (freeBar L (ctaOf L g) st) tx cnt rel sc⟩) :
    ∃ n, V5.Frame.stateAt (code L) X g f =
        some (some (.inr (.store ⟨.free ⟨st, hst⟩, n⟩))) ∧
      Store.Counts L g ⟨.free ⟨st, hst⟩, n⟩ ((X.tr g).take f) := by
  obtain ⟨⟨site, n⟩, hσ, hJ, -, hev, -⟩ := Facts.store_ev' hpre hX ht hg hw he id nofun
  obtain ⟨st0, rfl, hm, -⟩ := Store.ev_arrive hev
  obtain ⟨-, h0⟩ := Store.freeAt_inj hm
  obtain rfl : st0 = ⟨st, hst⟩ := Fin.ext h0.symm
  exact ⟨n, hσ, hJ⟩

theorem Facts.store_exit_state (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g e pc : Nat} (hg : g < L.threads) (hw : warpOf L g = 13)
    (he : X.get (g, e) = some ⟨pc, .exit⟩) :
    ∃ n, Store.Counts L g ⟨.exit, n⟩ ((X.tr g).take e) := by
  obtain ⟨⟨site, n⟩, -, hJ, -, hev, -⟩ := Facts.store_ev' hpre hX ht hg hw he id nofun
  cases site <;> simp only [Store.EvT, Store.Ev, reduceCtorEq, exists_false] at hev
  exact ⟨n, hJ⟩

/-! ### The store's source and its bulk wait -/

theorem commits_eq (es : List Event) : V5.Domain.commits es = es.countP Store.isCommit := by
  unfold V5.Domain.commits
  apply List.countP_congr
  intro x _
  rfl

/-- **A tensor store's source**: its stage's buffer, its polls, arrivals and earlier executions,
and the bulk wait that later free arrivals and the exit follow. -/
theorem Facts.store_src (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k pc a : Nat} {s : TensorStore.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorStore a s⟩) :
    ∃ st hh : Fin 2, warpOf L g = 13 ∧ StoreSrc L X g k pc s st ∧
      pc = Store.Site.pc (.tma st hh) ∧ a = P.oMap ∧
      workOf L g (arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k)) < totOf L ∧
      s = oSpec P L g (arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k)) st hh := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨hw, st, hh, n, -, hJ, hn, hpc, ha, hs⟩ := Facts.store_tma_origin hpre hX ht he
  have hst : st.val < 2 := st.isLt
  have hfr : arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k) = n := by
    have := hJ.freed st
    rw [Store.freeAt_eq] at this
    rw [this]
    rcases Store.fin2_cases st with rfl | rfl <;> rcases Store.fin2_cases hh with rfl | rfl <;>
      simp [Store.done, Store.before, Store.Site.pos]
  have hsg : okPolls (stagedBar L (ctaOf L g) st) ((X.tr g).take k) = n + 1 := by
    have := hJ.staged st
    rw [Store.stagedAt_eq] at this
    rw [this]
    rcases Store.fin2_cases st with rfl | rfl <;> rcases Store.fin2_cases hh with rfl | rfl <;>
      simp [Store.done, Store.before, Store.Site.pos]
  have hcm : V5.Domain.commits ((X.tr g).take k) = 2 * n + st.val := by
    rw [commits_eq, hJ.commits]
    rcases Store.fin2_cases st with rfl | rfl <;> rcases Store.fin2_cases hh with rfl | rfl <;>
      simp [Store.done, Store.before, Store.Site.pos]
  have htm : ((X.tr g).take k).countP (·.pc == pc) = n := by
    rw [hpc, pc_count hX he, hJ.tmas st hh]
    rcases Store.fin2_cases st with rfl | rfl <;> rcases Store.fin2_cases hh with rfl | rfl <;>
      simp [Store.done, Store.before, Store.Site.pos]
  refine ⟨st, hh, hw, ⟨by rw [hs]; rfl, fun x y z l hl => ?_, by rw [hsg, hfr], by rw [htm, hfr],
    ?_⟩, hpc, ha, by rw [hfr]; exact Work.workOf_lt hpre hn, by rw [hfr]; exact hs⟩
  · rw [hs] at hl
    exact readLoc_stage hh.isLt hl
  · intro e pce hke hev
    have hk := (List.getElem?_eq_some_iff.mp he).1
    -- The stage's free arrival of item `n` is before `e`.
    have hmore : ∃ K, K ≤ e + 1 ∧
        n < ((X.tr g).take K).countP (arrivesOn (freeBar L (ctaOf L g) st)) := by
      rcases hev with hx | ⟨tx, cnt, rel, sc, hx⟩
      · obtain ⟨m, hJe⟩ := Facts.store_exit_state hpre hX ht hg hw hx
        have := hJe.freed st
        rw [Store.freeAt_eq] at this
        refine ⟨e, by omega, ?_⟩
        show n < arrivals _ _
        rw [this]
        simp only [Store.done, ↓reduceIte, Store.before, Store.Site.pos]
        rcases Store.fin2_cases st with rfl | rfl <;> simp <;> omega
      · refine ⟨e + 1, le_refl _, ?_⟩
        have he' : (X.tr g)[e]? = some _ := hx
        rw [List.take_add_one, he', Option.toList_some, List.countP_append]
        have hmono := (List.take_sublist_take_left (l := X.tr g)
          (show k ≤ e by omega)).countP_le (p := arrivesOn (freeBar L (ctaOf L g) st))
        have h1 : arrivesOn (freeBar L (ctaOf L g) st)
            ⟨pce, .arrive (freeBar L (ctaOf L g) st) tx cnt rel sc⟩ = true :=
          arrivesOn_arrive rfl |>.trans (by simp)
        unfold arrivals at hfr
        simp only [List.countP_singleton, h1, ↓reduceIte]
        omega
    obtain ⟨K, hK, hlt⟩ := hmore
    obtain ⟨f, hfK, x, hx, hxa, hcf⟩ := nth_countP hlt
    have hfx : X.get (g, f) = some x := hx
    -- `f` is after the store.
    have hkf : k < f := by
      by_contra hle
      rcases Nat.lt_or_ge f k with hlt' | hge
      · have := (List.take_sublist_take_left (l := X.tr g)
          (show f + 1 ≤ k by omega)).countP_le (p := arrivesOn (freeBar L (ctaOf L g) st))
        rw [List.take_add_one, hx, Option.toList_some, List.countP_append, hcf] at this
        unfold arrivals at hfr
        simp only [List.countP_singleton, hxa, ↓reduceIte] at this
        omega
      · have hfk : f = k := by omega
        subst hfk
        rw [he] at hfx
        obtain rfl := Option.some.inj hfx
        simp [arrivesOn, sourceArrive] at hxa
    obtain ⟨xtx, xc, xrel, xsc, hxk⟩ := arrivesOn_form hxa
    have hfa : X.get (g, f) = some ⟨x.pc, .arrive (freeBar L (ctaOf L g) st) xtx xc xrel xsc⟩ := by
      rw [hfx]
      obtain ⟨xpc, xk⟩ := x
      simp only at hxk ⊢
      rw [hxk]
    obtain ⟨n', hσf, hJf⟩ := Facts.store_free_state hpre hX ht hg hw hst hfa
    have hn' : n' = n := by
      have := hJf.freed ⟨st, hst⟩
      rw [Store.freeAt_eq] at this
      unfold arrivals at this
      rw [hcf] at this
      have hb : Store.before (.free ⟨st, hst⟩) ⟨.free ⟨st, hst⟩, n'⟩ = 0 := by
        simp [Store.before]
      simp only [Store.done, hb] at this
      simp at this
      omega
    subst n'
    obtain ⟨wpc, hlast⟩ := hJf.lastWait ⟨st, hst⟩ rfl
    have hfl : f ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp hfx).1.le
    obtain ⟨w, hfw, hwget⟩ := getLast_take hlast hfl
    subst hfw
    have hkw : k < w := by
      rcases Nat.lt_or_ge k w with h | h
      · exact h
      · have : w = k := by omega
        subst this
        rw [he] at hwget
        cases hwget
    have harr : arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take w) = n := by
      have h1 := countP_take_succ_false (p := arrivesOn (freeBar L (ctaOf L g) st)) hwget
        (by simp [arrivesOn, sourceArrive])
      unfold arrivals
      rw [← h1, hcf]
    have hcw : V5.Domain.commits ((X.tr g).take w) = 2 * n + 2 := by
      have h1 := countP_take_succ_false (p := Store.isCommit) hwget (by simp [Store.isCommit])
      rw [commits_eq, ← h1, hJf.commits]
      rcases Store.fin2_cases (⟨st, hst⟩ : Fin 2) with h | h <;> rw [h] <;>
        simp [Store.done, Store.before, Store.Site.pos]
    refine ⟨w, hkw, by omega, ⟨wpc, _, hwget, observes_of_commits he hkw ?_⟩, by rw [harr, hfr]⟩
    rw [hcm, hcw]
    have : st.val = 0 ∨ st.val = 1 := by omega
    rcases this with h | h <;> simp [h]

/-- **`StoreFacts.spec`**: every tensor store is a store lane's store of a half of a stage of
the item numbered by its free arrivals of the stage. -/
theorem StoreFacts_spec (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k pc a : Nat} {s : TensorStore.Spec}, g < L.threads →
      X.get (g, k) = some ⟨pc, .tensorStore a s⟩ →
        ∃ st hh : Fin 2, warpOf L g = 13 ∧ StoreSrc L X g k pc s st ∧
          pc = Store.Site.pc (.tma st hh) ∧ a = P.oMap ∧
          workOf L g (arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k)) < totOf L ∧
          s = oSpec P L g (arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k)) st hh :=
  fun _ he => Facts.store_src hpre hX ht he

/-- **`OutputFacts.store_tma`**: every tensor store is a store lane's, of a stage. -/
theorem OutputFacts_store_tma (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g i pc addr : Nat} {s : TensorStore.Spec}, g < L.threads →
      X.get (g, i) = some ⟨pc, .tensorStore addr s⟩ →
        warpOf L g = 13 ∧ ∃ st < 2, StoreSrc L X g i pc s st := by
  intro g i pc addr s _ he
  obtain ⟨st, hh, hw, hsrc, -⟩ := Facts.store_src hpre hX ht he
  exact ⟨hw, st.val, st.isLt, hsrc⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsStoreIssued)
/-! # The store warp's tensor stores: `StoreFacts.issued` and `AsyncFacts.store_bounds`

* A store lane that exited is at its exit site with every item done, so each TMA site has fired
  one store per item (`Counts.tmas`); its `j`-th store there (`nth_countP`) has `j` earlier
  executions of the instruction, which number its free arrivals of the stage (`StoreSrc`).
* A tensor store's box is inside the O map (`oSpec_in_bounds`): its columns `64 hh + x < 128`,
  rows `512 m + 256 st + 128 r + y < 512 m + 512 ≤ seqlen_q`, and the item's head and batch below
  the map's (`Schedule.coords_lt`; `Safety.tile_in_bounds`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem Store.tma_pc_inj : ∀ st hh st' hh' : Fin 2,
    (Store.Site.tma st hh).pc = (Store.Site.tma st' hh').pc → st = st' ∧ hh = hh' := by
  decide

/-- **`StoreFacts.issued`**: a store lane that exited issued the store of every half of every
stage of every item of its cluster. -/
theorem StoreFacts_issued (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g : Nat}, g < L.threads → warpOf L g = 13 →
      (∃ pc, (X.tr g).getLast? = some ⟨pc, .exit⟩) → ∀ j, workOf L g j < totOf L →
        ∀ st hh : Fin 2, ∃ k a s, X.get (g, k) =
            some ⟨Store.Site.pc (.tma st hh), .tensorStore a s⟩ ∧
          arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k) = j := by
  intro g hg hw ⟨pce, hlast⟩ j hj st hh
  have hjT : j < Work.T L g := by
    rw [Work.lt_T_iff hpre, ← Work.totOf_eq' hpre]
    exact hj
  have hlen : 0 < (X.tr g).length := by
    rcases h : X.tr g with _ | ⟨x, xs⟩
    · rw [h] at hlast; cases hlast
    · simp
  have hE : X.get (g, (X.tr g).length - 1) = some ⟨pce, .exit⟩ := by
    show (X.tr g)[(X.tr g).length - 1]? = _
    rw [← List.getLast?_eq_getElem?]
    exact hlast
  obtain ⟨n, hJ⟩ := Facts.store_exit_state hpre hX ht hg hw hE
  have hcnt := hJ.tmas st hh
  simp only [Store.done, ↓reduceIte, Store.before, Store.Site.pos] at hcnt
  have hlt : j < ((X.tr g).take ((X.tr g).length - 1)).countP
      (fun e => e.pc == (Store.Site.tma st hh).pc && Store.isStore e) := by
    rw [hcnt]
    rcases Store.fin2_cases st with rfl | rfl <;> rcases Store.fin2_cases hh with rfl | rfl <;>
      simp <;> omega
  obtain ⟨b, hb, x, hx, hxp, hcb⟩ := nth_countP hlt
  simp only [Bool.and_eq_true, beq_iff_eq] at hxp
  obtain ⟨hpc, hst⟩ := hxp
  obtain ⟨xpc, xk⟩ := x
  simp only at hpc
  subst hpc
  obtain ⟨a, s, hxk⟩ : ∃ a s, xk = .tensorStore a s := by
    revert hst
    cases xk <;> simp [Store.isStore]
  subst hxk
  have hxb : X.get (g, b) = some ⟨(Store.Site.tma st hh).pc, .tensorStore a s⟩ := hx
  obtain ⟨st', hh', -, hsrc, hpc', -⟩ := Facts.store_src hpre hX ht hxb
  obtain ⟨rfl, rfl⟩ := Store.tma_pc_inj _ _ _ _ hpc'
  refine ⟨b, a, s, hxb, ?_⟩
  rw [← hsrc.2.2.2.1, pc_count hX hxb]
  exact hcb

/-! ### The box of a tensor store -/

/-- **The O map's box of an item's stage half is inside the map.** -/
theorem oSpec_in_bounds (hpre : Pre P L mem0) {g j st hh : Nat} (hj : j < Work.T L g)
    (hst : st < 2) (hhh : hh < 2) :
    ¬ TensorHasOob (oSpec P L g j st hh).descriptor (oSpec P L g j st hh).origin
      (oSpec P L g j st hh).rows := by
  obtain ⟨hw, -, -, hm⟩ := Work.Dm.item_bounds hpre hj
  have hwi : workOf L g j < P.items := (Work.lt_T_iff (g := g) hpre).mp hj
  have hc := Schedule.coords_eq hpre (show workOf L g j < 2 ^ 32 by omega)
  have hl := Schedule.coords_lt hpre hwi
  have hrk := rankOf_eq hpre g
  have hhd : tileHead L g j < P.h := by
    simp only [tileHead, hc]
    exact hl.2.1
  have hbt : tileBatch L g j < P.b := by
    simp only [tileBatch, hc]
    exact hl.1
  have htr : tileRow L g j st + 128 ≤ P.sq := by
    simp only [tileRow, tileBlock, hrk] at hm ⊢
    omega
  exact Safety.tile_in_bounds (base := P.oBase) (fill := P.oFill) (cls := P.oClass)
    (show 64 * hh + 64 ≤ 128 by omega) htr hhd hbt

/-- **`AsyncFacts.store_bounds`**: a tensor store's box is inside its map. -/
theorem AsyncFacts_store_bounds (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) :
    ∀ {i : EvId} {a : Nat} {s : TensorStore.Spec}, X.TensorStoreIssue i a s →
      ¬ TensorHasOob s.descriptor s.origin s.rows := by
  rintro ⟨g, k⟩ a s ⟨pc, he⟩
  obtain ⟨st, hh, -, -, -, -, hw, hs⟩ := Facts.store_src hpre hX ht he
  subst hs
  have hj : arrivals (freeBar L (ctaOf L g) st) ((X.tr g).take k) < Work.T L g := by
    rw [Work.lt_T_iff hpre, ← Work.totOf_eq' hpre]
    exact hw
  exact oSpec_in_bounds hpre hj st.isLt hh.isLt

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- (merged from Ref.FactsAllocNext)
/-! # After an allocation request (`NextFacts.alloc_next`)

An allocation request fires at a state of the paired Tensor Memory kind (`tmpl_kind`: every other
kind's templates fire no request), so at the MMA warp's allocation site: the relinquishment and
deallocation instructions request no allocation. From there the machine continues at the address
store on lane 0 and at the start barrier on the other lanes (`Mma.next`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A relinquishment or a deallocation instruction. -/
@[expose] def freeOp : Op → Bool
  | .tcRelinquish _ | .tcDealloc .. => true
  | _ => false

/-- A template of a kind other than the paired Tensor Memory operations fires no allocation
request. -/
theorem not_alloc_of_kind {k : NextKind} {m : Tmpl} {pc pc' : Nat} {grp : CtaGroup}
    {dst : Option Loc} {n : Nat} {o : Option TState}
    (hK : (∃ f, m = .ub f) ∨ KindTmpl k m)
    (hf : Fires pc m ⟨pc', .tc (.resource grp dst (.alloc n))⟩ o) : k = .tmem := by
  rcases hK with ⟨f, rfl⟩ | hK
  · simp [Fires] at hf
  cases k <;> simp only [KindTmpl] at hK
  case tmem => rfl
  all_goals exfalso
  all_goals try casesm* _ ∨ _, ∃ _, _, _ ∧ _
  all_goals subst_vars
  all_goals simp [Fires] at hf

/-- After a lane-0 allocation, the role advances to the second event of the same instruction. -/
theorem alloc_after (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    {g j site : Nat} {grp : CtaGroup} {dst : Option Loc} {n : Nat} {d : ThreadD}
    (he : X.get (g, j) = some ⟨site, .tc (.resource grp dst (.alloc n))⟩)
    (hσ : V5.Frame.stateAt (code L) X g (j + 1) = some (some d)) :
    (∃ m : Mma.D, d = .inr (.mma m) ∧ m.site = .allocWrite ∧ m.site.pc = site) ∨
      laneOf L g ≠ 0 := by
  have hst := V5.Frame.stateAt_succ (C := code L) he
  cases hσ0 : V5.Frame.stateAt (code L) X g j with
  | none => rw [hst, hσ0] at hσ; cases hσ
  | some σ =>
    cases σ with
    | none => rw [hst, hσ0] at hσ; cases hσ
    | some d0 =>
      obtain ⟨t, ins, o, hat, -, hc, hf⟩ :=
        V5.Frame.fired_site (C := code L) (fun _ hg => sound hpre hg) hX he hσ0 (.inl rfl)
      have hk := not_alloc_of_kind (tmpl_kind hat hc) hf
      have hnext : (code L g).next d0 ⟨site, .tc (.resource grp dst (.alloc n))⟩ =
          some (some d) := by
        rw [hst, hσ0] at hσ; exact hσ
      rcases d0 with p | (s | l | m | s | s | c)
      · obtain ⟨s⟩ := p; cases s <;> simp [nextKind, prologueKind] at hk
      · obtain ⟨s⟩ := s; cases s <;> simp [nextKind, idleKind] at hk
      · cases hs : l.site <;> simp [nextKind, loaderKind, hs] at hk
      · have hc' : kernel.code[m.site.pc]? = some ins := hc
        have htag : site = m.site.pc := EventFrame.fires_source_pc hf
        cases hs : m.site <;> simp [nextKind, mmaKind, hs] at hk
        · -- the allocation site
          simp only [code, Mma.next, hs, Option.map_eq_some_iff,
            Function.comp] at hnext
          by_cases hl : laneOf L g = 0
          · left
            simp only [hl, ↓reduceIte] at hnext
            obtain ⟨w, hw, a, hwa, had⟩ := hnext
            subst hwa had
            cases hw
            exact ⟨_, rfl, rfl, by simpa only [hs, Mma.Site.pc] using htag.symm⟩
          · exact .inr hl
        all_goals exfalso
        all_goals rw [hs] at hc'
        all_goals
          have hfree : (kernel.code[Ref.Sites.tmemRelinquish_0]?).all (fun i => freeOp i.op) &&
              (kernel.code[Ref.Sites.tmemDealloc_0]?).all (fun i => freeOp i.op) = true := by
            decide +kernel
          simp only [Mma.Site.pc, Bool.and_eq_true] at hc' hfree
          have hop : freeOp ins.op = true := by
            first
              | (rw [hc'] at hfree; simpa using hfree.1)
              | (rw [hc'] at hfree; simpa using hfree.2)
          generalize ins.op = op at hop hf
          cases op <;> simp only [freeOp, Bool.false_eq_true] at hop
          case' tcRelinquish grp0 =>
            have hev := eventTmpl_opTmpl (A := asms) (L := L) (g := g) (t := t)
              (.tcRelinquish grp0)
          case' tcDealloc grp0 ta nc =>
            have hev := eventTmpl_opTmpl (A := asms) (L := L) (g := g) (t := t)
              (.tcDealloc grp0 ta nc)
          all_goals
            rcases hev with
              ⟨f, hm⟩ | ⟨grp', act, u, hm, hact⟩
            · rw [hm] at hf; simp [Fires] at hf
            · rw [hm] at hf
              simp only [Fires, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hf
              exact hact n hf.1.2.2.2.symm
      · cases hs : s.site <;> simp [nextKind, storeKind, hs] at hk
      · cases hs : s.site <;> simp [nextKind, softmaxKind, hs] at hk
      · cases hs : c.site <;> simp [nextKind, corrKind, hs] at hk

/-- A thread whose last event is an allocation request is at the address store, or is not lane
0. -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.NextFacts_alloc_next (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) :
    ∀ {g pc : Nat} {grp : CtaGroup} {dst : Option Loc} {n : Nat} {d : ThreadD},
      g < L.threads →
      X.get (g, (X.tr g).length - 1) = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ →
      V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d) →
        nextKind d = .allocStore ∨ laneOf L g ≠ 0 := by
  intro g pc grp dst n d _ he hσ
  have hj := len_of_get he
  change (X.tr g).length - 1 < (X.tr g).length at hj
  have hlen : (X.tr g).length - 1 + 1 = (X.tr g).length := by omega
  rw [← hlen] at hσ
  rcases alloc_after hpre hX he hσ with ⟨m, rfl, hs, -⟩ | hl
  · exact .inl (by simp [nextKind, mmaKind, hs])
  · exact .inr hl

/-- The allocation's address store writes four bytes at the address of its operands. -/
private theorem fires_tcAllocStore_at {A : List Assumption} {g : Nat} {t : TState} {pc : Nat}
    {e : Event} {o : Option TState} {group : CtaGroup} {base : Nat} {off : Int}
    {nc : Opnd} {dst : Loc} (hd : effAddr L g t .shared base off = .ok dst) (hs : t.sub = 1)
    (hf : Fires pc (eventTmpl A L g t (.tcAlloc group base off nc)) e o)
    (hne : ∀ f, e.kind ≠ .ub f) :
    ∃ a bs, e.kind = .wr a bs ∧ a.loc = dst ∧ a.size = 4 ∧ bs.length = 4 := by
  simp only [eventTmpl, tcTmpl, hd, hs, bind, Except.bind, pure, Except.pure] at hf
  cases hn : readBits L g t 32 nc with
  | error f =>
    simp only [hn] at hf
    split_ifs at hf <;> simp only [ofExec, Fires, throw, throwThe, MonadExceptOf.throw] at hf <;>
      exact absurd (congrArg Event.kind hf.1) (hne _)
  | ok n =>
    simp only [hn] at hf
    split_ifs at hf
    all_goals simp only [ofExec, Fires, throw, throwThe, MonadExceptOf.throw] at hf
    all_goals first
      | contradiction
      | exact absurd (congrArg Event.kind hf.1) (hne _)
      | (obtain ⟨col, -, rfl, -⟩ := hf
         refine ⟨{ loc := dst, size := 4 }, _, rfl, rfl, rfl, ?_⟩
         simp [Value.toBytes, Value.bytes])

/-- A followed lane 0's event immediately after an allocation is its exact base-word store. -/
theorem alloc_result_event (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (htr : V5.Frame.Tracked (code L) X) (hub : ¬ HasUb X)
    {g j site : Nat} {grp : CtaGroup} {dst : Option Loc} {n : Nat} {e : Event}
    (he : X.get (g, j) = some ⟨site, .tc (.resource grp dst (.alloc n))⟩)
    (hnext : X.get (g, j + 1) = some e) (hl : laneOf L g = 0) :
    ∃ bytes, X.get (g, j + 1) =
      some ⟨site, .wr { loc := baseLoc L (ctaOf L g), size := 4 } bytes⟩ := by
  have hsound : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  obtain ⟨d, hd⟩ := V5.Frame.state_of_noUb hsound hX htr hub hnext
  rcases alloc_after hpre hX he hd with ⟨m, rfl, hm, hsite⟩ | hne
  · obtain ⟨t, ins, o, hat, -, hc, hf⟩ := V5.Frame.fired_site hsound hX hnext hd (.inl rfl)
    have hg : ∀ f, e.kind ≠ .ub f := by
      intro f he'
      exact hub ⟨(g, j + 1), e.pc, f, by cases e; simp_all⟩
    have hs : t.sub = 1 := by
      have hsub : t.sub = m.site.sub := Mma.atD_sub hat
      rwa [hm] at hsub
    have hc' : kernel.code[m.site.pc]? = some ins := hc
    have hb := Mma.sb_bounds hpre
    have hreg : t.regs 337 = some (b32 L.sharedBase) := by
      have h5 : Prologue.Base L g 12 (rankOf L g) t := (show Mma.AtD L g m t from hat).2.2.2.2.1
      simpa [Prologue.sb] using h5.smem
    rw [hm] at hc'
    have hcode :=
        (Option.some.inj (hc'.symm.trans Cert.Shard1.code_tc_0)).trans Cert.Shard1.instr_tc_0.eq_def
    subst ins
    obtain ⟨a, bytes, hk, hloc, -, -⟩ :=
      fires_tcAllocStore_at (effAddr_shared_off (k := 328) hreg (by omega)) hs hf hg
    have hkind : nextKind (.inr (.mma m)) = .allocStore := by simp [nextKind, mmaKind, hm]
    have htmpl := tmpl_kind hat hc
    rw [hkind] at htmpl
    rcases htmpl with ⟨f, htmpl⟩ | ⟨dst', t', htmpl⟩
    · rw [htmpl] at hf
      exact absurd (congrArg Event.kind hf.1) (hg f)
    · rw [htmpl] at hf
      obtain ⟨col, -, he', -⟩ := hf
      rw [he'] at hk
      simp only [Kind.wr.injEq] at hk
      obtain ⟨ha, rfl⟩ := hk
      rw [← ha] at hloc
      change dst' = baseLoc L (ctaOf L g) at hloc
      exact ⟨(Value.bits 32 (BitVec.ofNat 64 col)).toBytes,
        by simpa only [he', pcOf, hsite, hloc] using hnext⟩
  · exact (hne hl).elim

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- (merged from Ref.FactsClusterWait)
/-! # The cluster barrier's times (`ClusterWaitFacts.state_time`, `end_time`)

A prologue state has made as many cluster-barrier operations as its site's count
(`Prologue.Run.clusters`: one at the wait, none before; `pro_count`). A role state has made
exactly two (`role_count`): the thread's first cluster operation is its arrival, at the
prologue's arrival site; the state after it is the wait site (`cl_wait_state`); the role starts
after the wait, a cluster operation too (`cluster_event`); and a thread makes at most two
(`ThreadFacts_cluster_ops`). With the time tables (the prologue below the arrival's time but at
the arrival and the wait, every role state at least the register requests' time) this gives
the fields. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Cross
open PTX PTX.Proof PTX.Flow PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A prologue state has made its site's count of cluster-barrier operations. -/
theorem pro_count (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) {g k : Nat}
    (hg : g < L.threads) {p : Prologue.D}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inl p))) :
    ((X.tr g).take k).countP PTX.isCluster = p.site.clusters := by
  have h := (Prologue.run hpre hg (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg)
    k p hσ).clusters
  rw [← h]
  exact List.countP_congr fun x _ => by rw [isCluster_kind]

/-- An event fired at the prologue's arrival or wait site is a cluster-barrier operation. -/
theorem cluster_event (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) {g j : Nat}
    {p : Prologue.D} {e : Event} (hs : p.site = .clArrive ∨ p.site = .clWait)
    (hσ : V5.Frame.stateAt (code L) X g j = some (some (.inl p))) (he : X.get (g, j) = some e) :
    PTX.isCluster e = true := by
  obtain ⟨t, ins, o, -, -, hc, hf⟩ :=
    V5.Frame.fired_site (C := code L) (fun _ hg => sound hpre hg) hX he hσ (.inl rfl)
  have hk := site_kindOp (L := L) (g := g) (.inl p) hc
  have hkind : nextKind (.inl p) = .cluster := by
    rcases hs with hs | hs <;> simp [nextKind, prologueKind, hs]
  rw [hkind] at hk
  generalize ins.op = op at hk hf
  cases op <;> simp only [kindOp, Bool.false_eq_true] at hk
  simp only [eventTmpl, Fires] at hf
  obtain ⟨rfl, -⟩ := hf
  rfl

/-- **A role state has made exactly two cluster-barrier operations.** -/
theorem role_count (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} (hg : g < L.threads) {r : Role}
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr r))) :
    ((X.tr g).take k).countP PTX.isCluster = 2 := by
  have htr := V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg
  obtain ⟨x, hx, hxc⟩ := role_cluster hpre hg htr k r hσ
  -- the first cluster operation is before `k`
  have hfk : clFirst X g < k := by
    by_contra hle
    have hsub : x ∈ (X.tr g).take (clFirst X g) :=
      (List.take_sublist_take_left (by omega)).subset hx
    have := cl_none x hsub
    rw [hxc] at this
    cases this
  have hfl : clFirst X g < (X.tr g).length :=
    List.findIdx_lt_length_of_exists ⟨x, List.mem_of_mem_take hx, by rw [isCluster_kind]; exact hxc⟩
  have hw := cl_wait_state hpre hX ht hg hfl
  -- the wait's position is an event, a cluster-barrier operation
  have hk2 : clFirst X g + 1 < k := by
    rcases Nat.lt_or_ge (clFirst X g + 1) k with h | h
    · exact h
    · have hk : k = clFirst X g + 1 := by omega
      rw [hk, hw] at hσ
      cases hσ
  have hl2 : clFirst X g + 1 < (X.tr g).length := by
    by_contra hle
    have h1 : V5.Frame.stateAt (code L) X g k = V5.Frame.stateAt (code L) X g
        (clFirst X g + 1) := by
      rw [V5.Frame.stateAt_of_le (show (X.tr g).length ≤ k by omega),
        V5.Frame.stateAt_of_le (show (X.tr g).length ≤ clFirst X g + 1 by omega)]
    rw [h1, hw] at hσ
    cases hσ
  have he1 : X.get (g, clFirst X g + 1) = some (X.tr g)[clFirst X g + 1] :=
    List.getElem?_eq_getElem hl2
  have hc1 := cluster_event hpre hX (p := ⟨.clWait⟩) (.inr rfl) hw he1
  have hc0 : PTX.isCluster (X.tr g)[clFirst X g] = true := List.findIdx_getElem (w := hfl)
  -- two before `k`, at most two in all
  have hge : 2 ≤ ((X.tr g).take k).countP PTX.isCluster := by
    have hsub : ((X.tr g).take (clFirst X g + 2)).countP PTX.isCluster ≤
        ((X.tr g).take k).countP PTX.isCluster :=
      (List.take_sublist_take_left (by omega)).countP_le
    have h0 : ((X.tr g).take (clFirst X g)).countP PTX.isCluster = 0 :=
      List.countP_eq_zero.mpr fun y hy => by
        have := cl_none y hy
        rw [isCluster_kind]; simpa using this
    have hsplit : (X.tr g).take (clFirst X g + 2) = (X.tr g).take (clFirst X g) ++
        [(X.tr g)[clFirst X g], (X.tr g)[clFirst X g + 1]] := by
      rw [show clFirst X g + 2 = clFirst X g + 1 + 1 by omega,
        List.take_succ_eq_append_getElem hl2, List.take_succ_eq_append_getElem hfl,
        List.append_assoc]
      rfl
    rw [hsplit, List.countP_append, h0] at hsub
    simp [hc0, hc1] at hsub
    omega
  have hle : ((X.tr g).take k).countP PTX.isCluster ≤ 2 := by
    have h := ThreadFacts_cluster_ops hpre hX ht hg
    rw [← List.countP_eq_length_filter] at h
    have h2 : ((X.tr g).take k).countP PTX.isCluster ≤ (X.tr g).countP PTX.isCluster :=
      (List.take_sublist _ _).countP_le
    have h3 : (X.tr g).countP PTX.isCluster =
        (X.tr g).countP (fun e => Prologue.isCluster e.kind) :=
      List.countP_congr fun x _ => by rw [isCluster_kind]
    omega
  omega

theorem prologue_le_arrive (s : Prologue.Site) (h1 : s ≠ .clArrive) (h2 : s ≠ .clWait) :
    Progress.Time.prologue s + 1 ≤ Progress.Time.clArriveT := by
  cases s <;> (try simp at h1 h2) <;> site_decide

theorem role_regT (L : Launch) (g : Nat) (r : Role) :
    Progress.Time.regT ≤ stateTime L g (.inr r) := by
  by_cases h : nextKind (.inr r) = .reg
  · exact (reg_time L g r h).ge
  · exact (regT_lt_role L g r h).le

/-- **The time of a state is fixed by the cluster-barrier operations before it.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ClusterWaitFacts_state_time (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g k : Nat} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
      (((X.tr g).take k).countP PTX.isCluster = 1 →
        stateTime L g d = Progress.Time.clWaitT) ∧
      (((X.tr g).take k).countP PTX.isCluster = 2 → Progress.Time.regT ≤ stateTime L g d) := by
  intro g k d hg hσ
  rcases d with p | r
  · have hc := pro_count hpre hX hg hσ
    rw [hc]
    obtain ⟨s⟩ := p
    refine ⟨fun h1 => ?_, fun h2 => ?_⟩
    · cases s <;> simp_all [Prologue.Site.clusters, stateTime, Progress.Time.prologue]
    · cases s <;> simp_all [Prologue.Site.clusters]
  · have hc := role_count hpre hX ht hg hσ
    rw [hc]
    exact ⟨fun h => by omega, fun _ => role_regT L g r⟩

/-- **A thread's current time is at most the arrival's time before its arrival, the wait's before
its wait.** -/
theorem _root_.PTX.Kernels.FlashAttn4Fwd.Proof.ClusterWaitFacts_end_time (hpre : Pre P L mem0)
    (hX : Consistent L kernel asms mem0 X) (ht : V5.Frame.Tracked (code L) X) :
    ∀ {g : Nat}, g < L.threads →
      ((X.tr g).countP PTX.isCluster = 0 → endTime L X g ≤ Progress.Time.clArriveT) ∧
      ((X.tr g).countP PTX.isCluster = 1 → endTime L X g ≤ Progress.Time.clWaitT) := by
  intro g hg
  have hall : (X.tr g).take (X.tr g).length = X.tr g := List.take_length
  unfold V5.Progress.threadTime; dsimp only [timed]
  split
  · rename_i d hσ
    rcases d with p | r
    · have hc := pro_count hpre hX hg hσ
      rw [hall] at hc
      rw [hc]
      obtain ⟨s⟩ := p
      refine ⟨fun h0 => ?_, fun h1 => ?_⟩
      · have h1 : s ≠ .clWait := by rintro rfl; simp [Prologue.Site.clusters] at h0
        by_cases h2 : s = .clArrive
        · subst h2; simp [stateTime, Progress.Time.prologue]
        · have := prologue_le_arrive s h2 h1
          simp only [stateTime]; omega
      · have : s = .clWait := by cases s <;> simp_all [Prologue.Site.clusters]
        subst this; simp [stateTime, Progress.Time.prologue]
    · have hc := role_count hpre hX ht hg hσ
      rw [hall] at hc
      rw [hc]
      exact ⟨fun h => by omega, fun h => by omega⟩
  · exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  · rename_i hσ
    split
    · rename_i d hσ'
      have hlen : 0 < (X.tr g).length := by
        by_contra h0
        have hl : (X.tr g).length = 0 := by omega
        have h1 : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (code L g).init) := by
          rw [hl]; exact V5.Frame.stateAt_zero
        rw [h1] at hσ
        cases hσ
      have hj : (X.tr g).length - 1 < (X.tr g).length := by omega
      have he : X.get (g, (X.tr g).length - 1) = some (X.tr g)[(X.tr g).length - 1] :=
        List.getElem?_eq_getElem hj
      have hsplit : X.tr g = (X.tr g).take ((X.tr g).length - 1) ++
          [(X.tr g)[(X.tr g).length - 1]] := by
        have h := List.take_succ_eq_append_getElem hj
        rwa [Nat.sub_add_cancel hlen, List.take_length] at h
      rcases d with p | r
      · have hc := pro_count hpre hX hg hσ'
        obtain ⟨s⟩ := p
        refine ⟨fun h0 => ?_, fun h1 => ?_⟩
        · rw [hsplit, List.countP_append, hc] at h0
          have hs : s ≠ .clArrive ∧ s ≠ .clWait := by
            constructor <;> rintro rfl <;>
              simp [cluster_event hpre hX (p := ⟨_⟩) (by simp) hσ' he] at h0
          have := prologue_le_arrive s hs.1 hs.2
          simp only [stateTime]; omega
        · rw [hsplit, List.countP_append, hc] at h1
          by_cases hw : s = .clWait
          · subst hw
            simp [cluster_event hpre hX (p := ⟨_⟩) (by simp) hσ' he,
              Prologue.Site.clusters] at h1
          by_cases ha : s = .clArrive
          · subst ha
            simp [stateTime, Progress.Time.prologue, Progress.Time.clArriveT,
              Progress.Time.clWaitT]
          · have := prologue_le_arrive s ha hw
            simp only [stateTime, Progress.Time.clArriveT, Progress.Time.clWaitT] at this ⊢
            omega
      · have hc := role_count hpre hX ht hg hσ'
        rw [hsplit, List.countP_append, hc]
        exact ⟨fun h => by omega, fun h => by omega⟩
    · exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Cross

-- (merged from Ref.FactsCollShapeOp)
/-! # The static part of the kernel's warp collectives

Every warp-collective instruction of the kernel names its static operands as immediates: each
`shfl.sync` is `idx` with lane operands `0` and `31`, each `elect.sync` and `bar.warp.sync`
has the member mask `-1` (`collOpOk`, decided on the decoded code), and `vote.sync` has no rule
for another mask. So the static part of an instruction's template, when it is not undefined
behaviour, is a function of the instruction's opcode alone (`opShape`), and so of its position
(`pcShape`); every mask it names is the full one (`pcShape_full`). A thread at a warp-collective
state fires a template of that shape at the state's position (`out_shape`), and an event fired
from a followed state carries the shape of the state's position (`fired_shape`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The static part of the events of a warp-collective instruction. -/
@[expose] def opShape : Op → V5.Progress.CollShape
  | .warp ⟨.elect, _, _, _, _⟩ => .elect 4294967295
  | .warp ⟨.barWarp, _, _, _, _⟩ => .warpBar 4294967295
  | .warp ⟨.vote _ _, _, _, _, _⟩ => .vote 4294967295
  | _ => .shfl .idx 0 31

/-- The static part of the warp collective at a source position. -/
@[expose] def pcShape (pc : Nat) : V5.Progress.CollShape :=
  match kernel.code[pc]? with
  | some ins => opShape ins.op
  | none => .shfl .idx 0 31

theorem pcShape_full (pc : Nat) : (pcShape pc).Full := by
  unfold pcShape
  split
  · unfold opShape
    split <;> simp [V5.Progress.CollShape.Full]
  · trivial

/-- An immediate operand of value `v`. -/
@[expose] def isImm (o : Opnd) (v : Int) : Bool :=
  match o with
  | .imm x => x == v
  | _ => false

/-- The static operands of a warp-collective instruction are immediates: a shuffle is `idx`
from lane `0` over clamp `31`, an election's and a warp barrier's mask is `-1`. -/
@[expose] def collOpOk : Op → Bool
  | .warp ⟨.shfl md, _, _, [_, b, c], _⟩ => md == .idx && isImm b 0 && isImm c 31
  | .warp ⟨.shfl _, _, _, _, _⟩ => false
  | .warp ⟨.elect, _, _, _, some mask⟩ => isImm mask (-1)
  | .warp ⟨.barWarp, _, _, _, some mask⟩ => isImm mask (-1)
  | _ => true

theorem kernel_collOpOk : kernel.code.all (fun ins => collOpOk ins.op) = true := by
  decide +kernel

theorem collOpOk_at {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins) :
    collOpOk ins.op = true :=
  List.all_eq_true.mp kernel_collOpOk ins (List.mem_of_getElem? hc)

theorem imm_eq {o : Opnd} {v : Int} (h : isImm o v = true) : o = .imm v := by
  cases o <;> simp_all [isImm]

/-- **The template of a warp-collective instruction** is undefined behaviour or has the
instruction's static part. -/
theorem eventTmpl_shape {L : Launch} {g : Nat} {t : TState} {op : Op}
    (hw : kindOp .warp op = true) (hok : collOpOk op = true) :
    (∃ f, eventTmpl asms L g t op = .ub f) ∨
      V5.Progress.tmplShape (eventTmpl asms L g t op) = some (opShape op) := by
  cases op <;> simp only [kindOp, Bool.false_eq_true] at hw
  rename_i w
  rcases w with ⟨kind, ty, dsts, srcs, mask⟩
  simp only [eventTmpl, warpTmpl]
  split
  -- `kindOp .warp` accepts no mode vote, reduction, match or `activemask`.
  all_goals try (exfalso; (try cases ‹VoteMode›) <;> simp_all; done)
  · rename_i md d p a b c mask' _ _ _ _ _
    simp only [collOpOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨rfl, hb⟩, hc⟩ := hok
    obtain rfl := imm_eq hb
    obtain rfl := imm_eq hc
    simp only [shflTmpl]
    repeat' split
    all_goals try exact .inl ⟨_, rfl⟩
    all_goals simp_all [readBits, truncBits, pure, Except.pure, V5.Progress.tmplShape, opShape]
    all_goals subst_vars
    all_goals decide
  · simp only [voteTmpl]
    repeat' split
    all_goals try exact .inl ⟨_, rfl⟩
    all_goals simp_all [V5.Progress.tmplShape, opShape]
  · rename_i d p mask' _ _ _ _ _
    simp only [collOpOk] at hok
    obtain rfl := imm_eq hok
    simp only [electTmpl, readBits, truncBits, pure, Except.pure]
    split
    · exact .inr rfl
    · exact .inl ⟨_, rfl⟩
  · rename_i mask' _ _ _ _ _
    simp only [collOpOk] at hok
    obtain rfl := imm_eq hok
    simp only [warpBarTmpl, readBits, truncBits, pure, Except.pure]
    split
    · exact .inr rfl
    · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

/-- An event fired from a warp-collective template carries its static part. -/
theorem fires_shape {pc : Nat} {m : Tmpl} {e : Event} {o : Option TState}
    {s : V5.Progress.CollShape}
    (hm : V5.Progress.tmplShape m = some s)
        (hf : Fires pc m e o) : V5.Progress.kindShape e.kind = some s := by
  cases m <;> simp only [V5.Progress.tmplShape, reduceCtorEq] at hm
  all_goals simp only [Fires] at hf
  all_goals casesm* ∃ _, _, _ ∧ _
  all_goals subst_vars
  all_goals exact hm

/-- **A thread at a warp-collective state fires a template of its position's static part** at
that position, or undefined behaviour. -/
theorem out_shape {L : Launch} {g : Nat} {d : ThreadD} {t : TState} {m : Tmpl}
    (hat : (code L g).AtD d t) (hk : nextKind d = .warp)
    (hout : out kernel asms L g t = .ev m) :
    (∃ f, m = .ub f) ∨
        (t.pc = (code L g).pc d ∧ V5.Progress.tmplShape m = some (pcShape t.pc)) := by
  rcases out_ev hout with hub | ⟨ins, hc, rfl⟩
  · exact .inl hub
  have hpc : t.pc = (code L g).pc d := atD_pc hat
  have hw := site_kindOp (L := L) (g := g) d (hpc ▸ hc)
  rw [hk] at hw
  rcases eventTmpl_shape (L := L) (g := g) (t := t) hw (collOpOk_at hc) with hub | hs
  · exact .inl hub
  · refine .inr ⟨hpc, ?_⟩
    rw [hs]
    simp only [pcShape, hc]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **An event fired from a followed state at a warp collective carries the static part of the
state's position.** -/
theorem fired_shape (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (hok : SitesTmplOk L) {g k : Nat} {d : ThreadD} {e : Event} (hg : g < L.threads)
    (hσ : St L X g k = some (some d)) (he : X.get (g, k) = some e)
    (hw : V5.Progress.isWarpColl e = true) :
    nextKind d = .warp ∧ V5.Progress.kindShape e.kind = some (pcShape ((code L g).pc d)) := by
  have hC : ∀ g < L.threads, (code L g).Sound := fun _ hg => sound hpre hg
  have hk : nextKind d = .warp := by
    have := (fired_kind hpre hX hok hg hσ he).1
    rw [hw] at this
    exact (beq_iff_eq.mp this.symm)
  refine ⟨hk, ?_⟩
  obtain ⟨t, ins, o, hat, hinv, hc, hf⟩ := V5.Frame.fired_site hC hX he hσ (.inl rfl)
  have hkw := site_kindOp (L := L) (g := g) d hc
  rw [hk] at hkw
  rcases eventTmpl_shape (L := L) (g := g) (t := t) hkw (collOpOk_at hc) with ⟨f, hub⟩ | hs
  · exact absurd hub (hok g hg d t ins hat hinv hc f)
  · rw [fires_shape hs hf]
    simp only [pcShape, hc]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsCollShapePc)
/-! # The position of a warp collective from its time

A state's time (`stateTime`, the site tables of `Thread/Roles.lean`) determines the position of
the warp collective at the state, so the position is a function of the time (`collPc`):

* a fixed time (below `base`) is the prologue's (its shuffles and elections) or the MMA warp's
  broadcast of the Q descriptor (`shflQT`), each at a time of its own (`fixedTab`);
* a slot time `base + span (i (n + 1) + s) + o` with `o < span` and `s ≤ n` gives back the
  offset `o` and the slot `s` (`slotKey_at`); the slot's class (`slotCls`: the item's head slot
  `0`, a trip's slot, the last slot `n`) and the offset name one warp-collective site of one role
  (`slotTab`): the loader's broadcast and elections (in its use's band), the MMA warp's
  broadcasts and elections (by their part of the item), the softmax tiles' warp barriers and
  elections (by stage and tile), the correction's ballots (by stage).

`state_pc` states it for every warp-collective state of a thread with the machine's invariant:
its position is `collPc (Work.n L) (stateTime L g d)`. The tables are checked by `decide`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Sched
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

/-- The value a table gives a key (`0` for none). -/
@[expose] def tabGet {α : Type} [BEq α] (tab : List (α × Nat)) (k : α) : Nat :=
  ((tab.find? (·.1 == k)).map (·.2)).getD 0

/-- The prologue's warp-collective sites. -/
@[expose] def proWarp : List Prologue.Site :=
  [.shfl0, .shfl1, .shfl2, .elect12, .shfl3] ++ (List.finRange 14).map .elect

/-- The warp collectives at fixed times: the prologue's and the Q descriptor's broadcast. -/
@[expose] def fixedTab : List (Nat × Nat) :=
  proWarp.map (fun s => (prologue s, s.pc)) ++ [(shflQT, Mma.Site.shflQ.pc)]

/-- The class of slot `s` of an item of `n` slots after the head: the head `0`, a trip `1`, the
last `2`. -/
@[expose] def slotCls (n s : Nat) : Nat := if s = 0 then 0 else if s = n then 2 else 1

/-- The slot's class and the offset of a slot time. -/
@[expose]
def slotKey (n τ : Nat) : Nat × Nat := (slotCls n ((τ - base) / span % (n + 1)), (τ - base) % span)

/-- The class of a loader use's slot: the head's uses `0`, a trip's `1`. -/
@[expose] def useCls : Loader.UseK → Nat
  | .k | .v => 1
  | _ => 0

/-- The loader's warp collectives: the broadcast, each use's elections, the tail's election. -/
@[expose] def loaderTab : List ((Nat × Nat) × Nat) :=
  [((0, 0), Loader.Site.head.pc), ((0, 14), Loader.Site.elTail.pc)] ++
    [Loader.UseK.k0, .q0, .q1, .v0, .k, .v].flatMap fun u =>
      [((useCls u, 16 * loaderBand u + 2), (Loader.Site.elA u).pc),
        ((useCls u, 16 * loaderBand u + 4), (Loader.Site.elC u 0).pc),
        ((useCls u, 16 * loaderBand u + 6), (Loader.Site.elC u 1).pc)]

/-- The MMA warp's warp collectives in its item's parts. -/
@[expose] def mmaWarp : List Mma.Site :=
  (List.finRange 14).map .shfl ++ (List.finRange 8).map .elM ++ (List.finRange 12).map .elC

@[expose] def mmaTab : List ((Nat × Nat) × Nat) :=
  mmaWarp.map fun s => ((Mma.region s - 1, bandM + mmaOff s), s.pc)

/-- The softmax tiles' warp barriers and elections, of both stages. -/
@[expose] def softTab : List ((Nat × Nat) × Nat) :=
  [false, true].flatMap fun lp => [0, 1].flatMap fun st =>
    [(((if lp then 1 else 0), bandS st + 38), (Softmax.Site.warpBar lp).pc),
      (((if lp then 1 else 0), bandS st + 40), (Softmax.Site.el lp).pc)]

/-- The correction's ballots, of both stages. -/
@[expose] def corrTab : List ((Nat × Nat) × Nat) :=
  [(0 : Fin 2), 1].map fun st => ((1, bandC st.val + 4), (Correction.Site.vote st).pc)

@[expose] def slotTab : List ((Nat × Nat) × Nat) := loaderTab ++ mmaTab ++ softTab ++ corrTab

/-- **The position of the warp collective at a time.** -/
@[expose] def collPc (n τ : Nat) : Nat :=
  if τ < base then tabGet fixedTab τ else tabGet slotTab (slotKey n τ)

/-! ### Decoding a time -/

theorem slotKey_at {n i s o : Nat} (hs : s ≤ n) (ho : o < span) :
    slotKey n (slotTime n i s o) = (slotCls n s, o) := by
  have h : slotTime n i s o - base = o + span * (i * (n + 1) + s) := by
    unfold slotTime gslot; omega
  simp only [slotKey, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ho,
    Nat.add_mul_div_left _ _ (show 0 < span by decide), Nat.div_eq_of_lt ho, Nat.zero_add,
    Nat.add_comm (i * (n + 1)) s, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hs)]

theorem collPc_slot {n i s o : Nat} (hs : s ≤ n) (ho : o < span) :
    collPc n (slotTime n i s o) = tabGet slotTab (slotCls n s, o) := by
  have : ¬ slotTime n i s o < base := Nat.not_lt.mpr Progress.Time.base_le
  simp only [collPc, this, ↓reduceIte, slotKey_at hs ho]

theorem slotCls_zero (n : Nat) : slotCls n 0 = 0 := rfl

theorem slotCls_trip {n t : Nat} (h : t + 1 < n) : slotCls n (t + 1) = 1 := by
  simp only [slotCls]; split_ifs <;> omega

theorem slotCls_last {n : Nat} (h : 0 < n) : slotCls n n = 2 := by
  simp only [slotCls]; split_ifs <;> omega

/-! ### The roles' warp-collective sites -/

theorem pro_pc (n : Nat) {s : Prologue.Site} (hk : prologueKind s = .warp) :
    collPc n (prologue s) = s.pc := by
  have hl := Progress.Time.prologue_lt_reg s
  have : prologue s < base := by simp only [regT, base] at hl ⊢; omega
  simp only [collPc, this, ↓reduceIte]
  have he : ∀ e : Fin 14, tabGet fixedTab (prologue (.elect e)) = (Prologue.Site.elect e).pc := by
    decide +kernel
  cases s <;> simp only [prologueKind, reduceCtorEq] at hk
  all_goals first | exact he _ | decide +kernel

theorem mma_tab : ∀ s ∈ mmaWarp,
    tabGet slotTab (Mma.region s - 1, bandM + mmaOff s) = s.pc ∧
      (Mma.region s = 1 ∨ Mma.region s = 2 ∨ Mma.region s = 3) ∧ bandM + mmaOff s < span := by
  decide +kernel

theorem loader_tab : ∀ u : Loader.UseK,
    tabGet slotTab (useCls u, 16 * loaderBand u + 2) = (Loader.Site.elA u).pc ∧
    tabGet slotTab (useCls u, 16 * loaderBand u + 4) = (Loader.Site.elC u 0).pc ∧
    tabGet slotTab (useCls u, 16 * loaderBand u + 6) = (Loader.Site.elC u 1).pc := by
  intro u; cases u <;> decide +kernel

theorem soft_tab : ∀ (lp : Bool) (st : Fin 2),
    tabGet slotTab ((if lp then 1 else 0), bandS st.val + 38) = (Softmax.Site.warpBar lp).pc ∧
    tabGet slotTab ((if lp then 1 else 0), bandS st.val + 40) = (Softmax.Site.el lp).pc := by
  decide +kernel

theorem corr_tab : ∀ st : Fin 2,
    tabGet slotTab (1, bandC st.val + 4) = (Correction.Site.vote st).pc := by
  decide +kernel

/-- The loader's warp collectives. -/
theorem loader_pc {n T : Nat} {d : Loader.D} (hk : loaderKind d.site = .warp)
    (htrip : d.site.inTrip = true → d.t + 2 ≤ n) :
    collPc n (Progress.Time.loader n T d) = d.site.pc := by
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  have hslot : ∀ u : Loader.UseK, (u = .k ∨ u = .v → t + 2 ≤ n) →
      loaderSlot t u ≤ n ∧ slotCls n (loaderSlot t u) = useCls u := by
    intro u hu
    cases u <;> simp only [loaderSlot, useCls, slotCls_zero, Nat.zero_le, and_self,
      reduceCtorEq, or_false, false_or, forall_const] at hu ⊢
    all_goals exact ⟨by omega, slotCls_trip (by omega)⟩
  have hb : ∀ u, loaderBand u ≤ 3 := fun u => by cases u <;> decide
  cases site <;> simp only [loaderKind, reduceCtorEq] at hk
  · simp only [Progress.Time.loader, loaderUse, bandL]
    rw [collPc_slot (Nat.zero_le _) (by decide), slotCls_zero]
    decide +kernel
  · rename_i u
    obtain ⟨h1, h2⟩ := hslot u (by
      rintro (rfl | rfl) <;> exact htrip (by simp [Loader.Site.inTrip]))
    simp only [Progress.Time.loader, loaderUse, bandL, Nat.zero_add]
    rw [collPc_slot h1 (by have := hb u; simp only [span]; omega), h2]
    exact (loader_tab u).1
  · rename_i u j
    obtain ⟨h1, h2⟩ := hslot u (by
      rintro (rfl | rfl) <;> exact htrip (by simp [Loader.Site.inTrip]))
    simp only [Progress.Time.loader, loaderUse, bandL, Nat.zero_add]
    rw [collPc_slot h1 (by have := hb u; have := j.isLt; simp only [span]; omega), h2]
    fin_cases j
    · exact (loader_tab u).2.1
    · exact (loader_tab u).2.2
  · simp only [Progress.Time.loader, tailTime]
    rw [collPc_slot (Nat.zero_le _) (by decide), slotCls_zero]
    decide +kernel

/-- The MMA warp's warp collectives. -/
theorem mma_pc {n T : Nat} {d : Mma.D} (hk : mmaKind d.site = .warp)
    (h2 : Mma.region d.site = 2 → d.t + 1 < n) (h3 : Mma.region d.site = 3 → d.t + 1 = n) :
    collPc n (Progress.Time.mma n T d) = d.site.pc := by
  obtain ⟨site, i, t, b⟩ := d
  simp only at h2 h3 ⊢
  by_cases hq : site = .shflQ
  · subst hq
    have : shflQT < base := by decide
    simp only [Progress.Time.mma, collPc, this, ↓reduceIte]
    decide +kernel
  have hmem : site ∈ mmaWarp := by
    cases site <;> simp only [mmaKind, reduceCtorEq] at hk
    · exact absurd rfl hq
    all_goals simp [mmaWarp]
  obtain ⟨htab, hr, hoff⟩ := mma_tab site hmem
  have ht : Progress.Time.mma n T ⟨site, i, t, b⟩ = mmaAt n i
      (if Mma.region site = 1 then 0 else if Mma.region site = 2 then t + 1 else n)
      (mmaOff site) := by
    cases site <;> simp only [mmaKind, reduceCtorEq] at hk
    · exact absurd rfl hq
    all_goals simp only [Progress.Time.mma]
    all_goals split_ifs <;> rfl
  rw [ht, mmaAt, ← htab]
  rcases hr with hr | hr | hr
  · simp only [hr, ↓reduceIte]
    rw [collPc_slot (Nat.zero_le _) hoff, slotCls_zero]
  · have := h2 hr
    have e : (if Mma.region site = 1 then 0 else if Mma.region site = 2 then t + 1 else n) =
        t + 1 := by simp [hr]
    rw [e, hr, collPc_slot (by omega) hoff, slotCls_trip this]
  · have := h3 hr
    have e : (if Mma.region site = 1 then 0 else if Mma.region site = 2 then t + 1 else n) =
        n := by simp [hr]
    rw [e, hr, collPc_slot le_rfl hoff, slotCls_last (by omega)]

/-- The softmax tiles' warp collectives. -/
theorem soft_pc {n T st : Nat} {d : Softmax.D} (hst : st < 2) (hk : softmaxKind d.site = .warp)
    (htrip : d.site.inTrip = true → d.t + 1 < n) :
    collPc n (Progress.Time.softmax n T st d) = d.site.pc := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  simp only at htrip ⊢
  have hs : ∀ lp : Bool, (lp = true → t + 1 < n) →
      softSlot ⟨site, i, t, w, m, l⟩ lp ≤ n ∧
        slotCls n (softSlot ⟨site, i, t, w, m, l⟩ lp) = if lp then 1 else 0 := by
    intro lp h
    cases lp
    · simp [softSlot, slotCls_zero]
    · have := h rfl
      simp only [softSlot, ↓reduceIte]
      exact ⟨by omega, slotCls_trip this⟩
  have hst' : st = (⟨st, hst⟩ : Fin 2).val := rfl
  cases site <;> simp only [softmaxKind, reduceCtorEq] at hk
  all_goals rename_i lp
  all_goals obtain ⟨h1, h2⟩ := hs lp (fun h => htrip (by subst h; rfl))
  all_goals simp only [Progress.Time.softmax]
  all_goals rw [collPc_slot h1 (by simp only [bandS, span]; omega), h2, hst']
  · exact (soft_tab lp _).1
  · exact (soft_tab lp _).2

/-- The correction's ballots. -/
theorem corr_pc {n T : Nat} {d : Correction.D} (hk : corrKind d.site = .warp)
    (htrip : d.site.inTrip = true → d.t + 1 < n) :
    collPc n (Progress.Time.correction n T d) = d.site.pc := by
  cases hs : d.site <;> simp only [hs, corrKind, reduceCtorEq] at hk
  rename_i st
  have h := htrip (by rw [hs]; rfl)
  simp only [Progress.Time.correction, hs]
  rw [collPc_slot (by omega) (by simp only [bandC, span]; omega), slotCls_trip h]
  exact corr_tab st

/-- **The position of a thread's warp-collective state is the position of its time.** -/
theorem state_pc {L : Launch} {g : Nat} {d : ThreadD} (hinv : (code L g).inv d)
    (hk : nextKind d = .warp) : (code L g).pc d = collPc (Work.n L) (stateTime L g d) := by
  rcases d with ⟨s⟩ | (s | l | m | s | s | c)
  · exact (pro_pc _ hk).symm
  · obtain ⟨site⟩ := s
    cases site <;> simp [nextKind, idleKind] at hk
  · have hi : Loader.Inv L g l := hinv
    exact (loader_pc hk hi.trip).symm
  · have hi : Mma.Inv L g m := hinv.1
    have htr := hi.trip
    unfold Mma.TripOk at htr
    refine (mma_pc hk (fun h => ?_) (fun h => ?_)).symm
    · rw [h] at htr; exact htr
    · rw [h] at htr; exact htr
  · cases hs : s.site <;> simp [nextKind, storeKind, hs] at hk
  · have hi : Softmax.Inv L g s := hinv
    have hst : Softmax.stOf L g < 2 := by
      have := hi.warp; simp only [Softmax.stOf]; omega
    exact (soft_pc hst hk hi.trip).symm
  · have hi : Correction.Inv L g c := hinv
    exact (corr_pc hk hi.trip).symm

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Sched

-- (merged from Ref.FactsCollLastPred)
/-! # The steps into a warp collective from a blocking kind

The last event before a warp collective is fired from the state before it, and it has that state's
kind (`fires_unblocking`): it never blocks unless the kind is a cluster-barrier operation, a
register request, a named barrier, a warp-collective `tcgen05` event or a bulk async-group wait
(`Blocking`); no kind fires a `cp.async` group wait (`KindTmpl`). A machine steps from a state of
such a kind to a warp-collective state only in two places (`pred_blocking`): the loader from its
`setmaxnreg` to the broadcast of its first item, and a softmax thread from its second
`tcgen05.wait::st` of a tile to the tile's warp barrier, which is reached from nowhere else
(`soft_pred`). The prologue's cluster operations lead to the cluster wait and to the roles' requests
(`pro_succ`), the store warp makes no warp collective, the MMA warp's allocation, barriers and
deallocation to non-collective sites (`mma_pred`), the correction warps' barriers, loads and stores
neither (`corr_pred`). The loader reaches its first broadcast only from its request
(`loader_head_pred`), and no other loader warp collective has the broadcast's time `base`
(`loader_base`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.Flow Cross Progress.Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {L : Launch}

namespace Sched

/-- The kinds of events that may block a thread (`Step.Released`). -/
@[expose] def Blocking (k : NextKind) : Prop :=
  k = .cluster ∨ k = .reg ∨ k = .bar ∨ k = .tmem ∨ k = .tcLoad ∨ k = .tcStore ∨ k = .bulkWait

/-- An event of a template of a kind that does not block never blocks. -/
theorem fires_unblocking {pc : Nat} {k : NextKind} {m : Tmpl} {e : Event} {o : Option TState}
    (hk : KindTmpl k m) (hf : Fires pc m e o)
        (hb : ¬ Blocking k) : V5.Progress.Unblocking e.kind := by
  cases k <;> simp only [Blocking, reduceCtorEq, or_self, or_false, false_or, not_true_eq_false,
    not_false_eq_true] at hb
  all_goals simp only [KindTmpl] at hk
  all_goals (try casesm* _ ∨ _, ∃ _, _, _ ∧ _)
  all_goals subst_vars
  all_goals simp only [Fires] at hf
  all_goals (try casesm* _ ∨ _, ∃ _, _, _ ∧ _)
  all_goals subst_vars
  all_goals simp [V5.Progress.Unblocking, isTcColl]

/-- A softmax thread steps to a warp collective from a state of a blocking kind, or to a warp
barrier, only from the tile's second `tcgen05.wait::st` to its warp barrier. -/
theorem soft_pred {g : Nat} {d d' : Softmax.D} {e : Event}
    (hn : Softmax.next L g d e = some (some d')) (hk : softmaxKind d'.site = .warp)
    (hb : Blocking (softmaxKind d.site) ∨ ∃ lp, d'.site = .warpBar lp) :
    ∃ lp, d.site = .pwait lp 1 ∧ d'.site = .warpBar lp := by
  obtain ⟨site, i, t, w, m, l⟩ := d
  rcases site with _ | _ | w' | lp | ⟨lp, c⟩ | ⟨lp, c⟩ | _ | j | ⟨lp, c⟩ | ⟨lp, h⟩ | lp |
    lp | lp | lp | _ | _ | _
  all_goals (try rcases Softmax.fin4_cases w' with rfl | rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin3_cases j with rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin4_cases c with rfl | rfl | rfl | rfl)
  all_goals (try rcases Softmax.fin2_cases h with rfl | rfl)
  all_goals simp only [Softmax.next, Softmax.nextItem, Softmax.afterStats,
    Softmax.afterLoad] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all [softmaxKind, Blocking]

/-- The correction machine steps to a warp collective from no state of a blocking kind. -/
theorem corr_pred {g : Nat} {d d' : Correction.D} {e : Event}
    (hn : Correction.next L g d e = some (some d')) (hk : corrKind d'.site = .warp)
    (hb : Blocking (corrKind d.site)) : False := by
  obtain ⟨site, i, t, aw, a, o⟩ := d
  rcases site with _ | _ | st0 | ⟨st0, gen⟩ | a0 | st0 | st0 | ⟨st0, j0⟩ | ⟨st0, j0⟩ |
    ⟨st0, j0⟩ | st0 | ⟨st0, fin⟩ | st0 | st0 | st0 | ⟨st0, j0⟩ | ⟨st0, j0⟩ |
    ⟨st0, j0, h0, el0⟩ | st0 | st0 | _ | _ | _
  all_goals (try (exfalso; simp [corrKind, Blocking] at hb; done))
  all_goals (try fin_cases st0)
  all_goals (try cases gen)
  all_goals simp only [Correction.next] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all [corrKind]

/-- The MMA machine steps to a warp collective from no state of a blocking kind. -/
theorem mma_pred {g : Nat} {d d' : Mma.D} {e : Event}
    (hn : Mma.next L g d e = some (some d')) (hk : mmaKind d'.site = .warp)
    (hb : Blocking (mmaKind d.site)) : False := by
  obtain ⟨site, i, t, b⟩ := d
  cases site <;> (try (exfalso; simp [mmaKind, Blocking] at hb; done))
  all_goals simp only [Mma.next] at hn
  all_goals (try split_ifs at hn)
  all_goals simp only [Option.some.injEq] at hn
  all_goals subst hn
  all_goals simp [mmaKind] at hk

/-- The loader steps to a warp collective from a state of a blocking kind only from its
`setmaxnreg`, to the broadcast of its first item. -/
theorem loader_pred {g : Nat} {d d' : Loader.D} {e : Event}
    (hn : Loader.next L g d e = some (some d')) (hk : loaderKind d'.site = .warp)
    (hb : Blocking (loaderKind d.site)) : d'.site = .head ∧ d'.i = 0 := by
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  cases site <;> (try (exfalso; simp [loaderKind, Blocking] at hb; done))
  simp only [Loader.next] at hn
  split_ifs at hn <;> simp only [Option.some.injEq] at hn <;> subst hn
  · exact ⟨rfl, rfl⟩
  · simp [loaderKind] at hk

/-- A role's first state is at its register request. -/
theorem start_reg {g : Nat} {k : RoleKind} {r : Role} (h : Role.start L g k = some r) :
    nextKind (.inr r) = .reg := by
  cases k <;> simp only [Role.start, Option.some.injEq] at h <;> subst h <;> rfl

/-- A prologue step to a warp collective stays in the prologue. -/
theorem pro_succ {g : Nat} {p : Prologue.D} {e : Event} {d : ThreadD}
    (hn : (code L g).next (.inl p) e = some (some d)) (hk : nextKind d = .warp) :
    ∃ p', d = .inl p' := by
  simp only [code, Option.map_eq_some_iff] at hn
  obtain ⟨o, -, ho⟩ := hn
  rcases o with _ | (p' | k)
  · cases ho
  · simp only [Option.bind_some, handoff, Option.some.injEq] at ho
    exact ⟨p', ho.symm⟩
  · simp only [Option.bind_some, handoff, Option.map_eq_some_iff] at ho
    obtain ⟨r, hr, rfl⟩ := ho
    rw [start_reg hr] at hk
    cases hk

/-- **No machine steps from a blocking kind to a warp collective**, but the loader to its first
item's broadcast and a softmax thread to a warp barrier. -/
theorem pred_blocking {g : Nat} {d0 d : ThreadD} {e : Event}
    (hn : (code L g).next d0 e = some (some d)) (hk : nextKind d = .warp)
    (hb : Blocking (nextKind d0)) : (∃ l, d = .inr (.loader l) ∧ l.site = .head ∧ l.i = 0) ∨
      ∃ s lp, d = .inr (.softmax s) ∧ s.site = .warpBar lp := by
  rcases d0 with p | r
  · obtain ⟨p', rfl⟩ := pro_succ hn hk
    obtain ⟨s⟩ := p
    cases s <;> simp only [nextKind, prologueKind, Blocking, reduceCtorEq, or_self,
      or_false] at hb
    all_goals simp only [code, Prologue.next, Option.map_some, Option.bind_some, handoff,
      Option.some.injEq, Option.map_eq_some_iff, reduceCtorEq] at hn
    · obtain rfl := Sum.inl.inj hn
      simp [nextKind, prologueKind] at hk
    · obtain ⟨r, -, h⟩ := hn
      cases h
  · obtain ⟨r', rfl, hkr⟩ := code_next_inr hn
    cases r <;> cases r' <;> simp only [Role.kind, reduceCtorEq] at hkr
    all_goals rename_i x y
    · obtain ⟨site⟩ := y
      cases site <;> simp [nextKind, idleKind] at hk
    · exact .inl ⟨y, rfl, loader_pred (next_role (fun _ _ h => by cases h; rfl) hn) hk hb⟩
    · exact (mma_pred (next_role (fun _ _ h => by cases h; rfl) hn) hk hb).elim
    · cases hs : y.site <;> simp [nextKind, storeKind, hs] at hk
    · obtain ⟨lp, -, hs'⟩ := soft_pred (next_role (fun _ _ h => by cases h; rfl) hn) hk (.inl hb)
      exact .inr ⟨y, lp, rfl, hs'⟩
    · exact (corr_pred (next_role (fun _ _ h => by cases h; rfl) hn) hk hb).elim

/-- The loader steps to the broadcast of its first item only from its `setmaxnreg`. -/
theorem loader_head_pred {g : Nat} {d d' : Loader.D} {e : Event}
    (hn : Loader.next L g d e = some (some d')) (hs : d'.site = .head) (hi : d'.i = 0) :
    d.site = .setMaxReg := by
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  cases site
  · rfl
  all_goals exfalso
  all_goals simp only [Loader.next, Loader.afterCopy, Loader.afterUse,
    Loader.afterUse.itemEndOf] at hn
  all_goals repeat' (first | split_ifs at hn | split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try subst hn)
  all_goals simp_all

/-- The only loader warp collective at time `base` is the first item's broadcast. -/
theorem loader_base {n T : Nat} {d : Loader.D} (hk : loaderKind d.site = .warp)
    (h : Progress.Time.loader n T d = base) : d.site = .head ∧ d.i = 0 := by
  obtain ⟨site, i, t, s, ph, qp⟩ := d
  cases site <;> simp only [loaderKind, reduceCtorEq] at hk
  · simp only [Progress.Time.loader, loaderUse, slotTime, gslot, bandL] at h
    refine ⟨rfl, show i = 0 from ?_⟩
    have h0 : span * (i * (n + 1) + 0) = 0 := by omega
    simp only [Nat.add_zero, Nat.mul_eq_zero, span] at h0
    omega
  all_goals simp only [Progress.Time.loader, loaderUse, slotTime, tailTime, bandL] at h
  all_goals omega

end Sched

end
end PTX.Kernels.FlashAttn4Fwd.Proof
