-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Shared.Reads
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Life
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Rescale
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Inputs
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Collective
import Lemmas.Exec.Order.ReadLast
import Lemmas.Hw.Tcgen05.MmaOperandObservations
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Core.Tc.TcMmaOperands
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.Hw.Tcgen05.TcFence
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Operands
import Lemmas.Hw.Tcgen05.TcMmaIdealEval
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Assumption.IdealReal
public import Core.Data.AsyncTypes
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
public import Mathlib.Basic.Real.Basic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.ValidCore
public import Lemmas.Exec.Order.GuardOrder
public import Lemmas.Hw.Tmem.AccessCp
public import Lemmas.Hw.Tmem.Tmem1Protocol
import Lemmas.Hw.Tcgen05.TcMmaResultLayout
public import Core.Tc.TcMmaResultLayout
public import Core.Data.Value
public import Core.Source.Instr
public import Core.Tc.TcMmaOrder
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain
public import Core.Tc.TcMmaValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Out
import Lemmas.Protocol.ClusterTrace
import Lemmas.Exec.Order.ReadLastAll
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Export
public import Lemmas.Kernel.FullVote
import Lemmas.Hw.TensorStore.SourceBytes
import Lemmas.Hw.TensorStore.StoreWrite
public import Mathlib.Order.Notation

section

section
-- domain: consistent
public section

/-! # The lane's P store of the block a PV MMA reads

The PV MMA of block `d` reads the P tile after the polls of `soReady` it makes (`mma_pvBlock`).
The lane `h` of warpgroup 0 that stores a byte of the tile (the place of `pTile_place`) has its
arrival on `soReady (d % 2)` for use `d / 2` observed by the MMA's poll; the arrival is the one of
block `d` (`wg0_soArrBlk`), after the lane's 16 P stores of the block (`wg0_pStores`), so the
store covering the byte is block `d`'s, at an even barrier-9 count `2 d + 2`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The byte of the P tile at offset `o < 8192` is lane `t`'s store `(j, el)`**: its place. -/
theorem pTile_at {o : Nat} (ho : o < 8192) :
    ∃ t j el y, t < 128 ∧ j < 4 ∧ el < 4 ∧ y < 4 ∧
      o = 4096 * (t / 32 / 2) + 512 * (t / 32 % 2) + 16 * (t % 32) + 1024 * j + 4 * el + y :=
  ⟨32 * (2 * (o / 4096) + o % 1024 / 512) + o % 512 / 16, o % 4096 / 1024, o % 16 / 4, o % 4,
    by omega, by omega, by omega, by omega, by omega⟩

/-- The arrivals of block `d`'s lane are `d / 2` on the slot of `d`: the block of the arrival. -/
theorem blk_of_arrivals {n d : Nat} (h : ringUses 2 (slot2 n) n = d / 2) (hs : slot2 n = slot2 d) :
    n = d := by
  have h1 : n % 2 = d % 2 := by
    have := congrArg Fin.val hs
    simpa [slot2] using this
  simp only [slot2] at h
  unfold ringUses at h
  omega

/-- Two accesses of one byte at an even barrier-9 count by threads of warpgroup 0 are one lane's. -/
theorem pexUse_lane {t t' o r r' n9 np np' : Nat} (hu : PexUse t true o r n9 np)
    (hu' : PexUse t' true o r' n9 np') (hev : n9 % 2 = 0) (ht : t < 128) (ht' : t' < 128) :
    t = t' := by
  unfold PexUse at hu hu'
  rcases hu with hu | hu | ⟨-, h1, h2, j1, hj1, el1, hel1, h3, h4⟩
  · omega
  · simp at hu
  rcases hu' with hu' | hu' | ⟨-, h1', h2', j2, hj2, el2, hel2, h3', h4'⟩
  · omega
  · simp at hu'
  exact (MemRow.wg0Ost_inj ht ht' hj1 hj2 hel1 hel2 (by omega)).1

/-- The barrier-9 count of an access of the exchange is at most `2 r + 2`. -/
theorem pexUse_le {t o r n9 np : Nat} {w : Bool} (h : PexUse t w o r n9 np) : n9 ≤ 2 * r + 2 := by
  unfold PexUse at h
  omega

/-- A thread is its CTA's and its index in the CTA. -/
theorem thread_eq {g h : Nat} (h1 : g % L.block = h % L.block) (h2 : g / L.block = h / L.block) :
    g = h := by
  rw [← Nat.div_add_mod g L.block, ← Nat.div_add_mod h L.block, h1, h2]

/-- Two writes of one lane covering one byte are ordered by the lane's program order. -/
theorem pv_po {h k k' pcw pcw' : Nat} {ac ac' : Acc} {bs bs' : List Byte} {l : Loc}
    (hW : X.get (h, k') = some ⟨pcw', .wr ac' bs'⟩) (hW' : X.get (h, k) = some ⟨pcw, .wr ac bs⟩)
    (hc' : ac'.Covers l) (hc : ac.Covers l) (hlt : k' < k) :
    ByteCausality L X l (.thread (h, k')) (.thread (h, k)) :=
  .direct (.of_base L (.single (.inl (po_of_overlap (we := true) (wf := true)
    (Or.inr (Or.inl ⟨bs', ⟨pcw', hW⟩, rfl⟩)) (Or.inr (Or.inl ⟨bs, ⟨pcw, hW'⟩, rfl⟩)) rfl hlt
    ⟨l, hc', hc⟩))))

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **The block-`d` store of the lane that stores a P-tile byte**: the lane `h` of the byte's
place, its P store `(j, el)` of block `d` at index `i0` (at pc `704 + j`, covering the byte, at
the even barrier-9 count `2 d + 2`), where `d` is the PV MMA's block. -/
theorem pv_w0 {g i pc bb idx d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {l : Loc} (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩) (hbb : bb < 256)
    (hat : MmaAt L g pc) (hl : s.byteLoc .a idx = some l)
    (hd : ∀ j : Fin 2, okPolls (mbarLoc L (g / L.block) (.soReady j)) ((X.tr g).take i) =
      ringUses 2 j (d + 1)) :
    ∃ h i0 j a bs, warp L h < 4 ∧ h / L.block = g / L.block ∧
      X.get (h, i0) = some ⟨704 + j, .wr a bs⟩ ∧ j < 4 ∧ a.Covers l ∧
      ((X.tr h).take i0).countP (Execution.isBarId 9) = 2 * d + 2 := by
  have hg0 : g < L.threads := V5.Frame.lt_of_get hX hx
  obtain ⟨hlg, hl8⟩ := mmaFoot_pvA hp hX hFw hg0 hx hat hbb hl
  have hon := TmRace.pv_on (tmem_rows hp hX hFw) hX hx hbb
  have hg : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
  have hil : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨hls, hlcta, hlo, hhi⟩ := id hlg
  simp only [Region.lo] at hlo
  obtain ⟨t, j, el, y, ht, hj, hel, hy, hoeq⟩ := pTile_at (o := l.addr - L.sharedBase - 204800)
    (by omega)
  have hb384 : L.block = 384 := hp.block
  have hgrid : g / L.block < L.grid := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact hg0
  obtain ⟨c, hc⟩ : ∃ c, c = g / L.block := ⟨_, rfl⟩
  rw [← hc] at hlg hlcta hg hgrid hd
  let b : Fin 128 := ⟨t, ht⟩
  obtain ⟨hw4, hcb⟩ := wg0Lane_at hp c b
  have hh : wg0Lane L c b < L.threads := by
    have : (c + 1) * L.block ≤ L.grid * L.block := Nat.mul_le_mul_right _ hgrid
    simp only [wg0Lane, Launch.threads]
    nlinarith [b.isLt]
  set h := wg0Lane L c b with hhdef
  have hcc : g / L.block = h / L.block := by rw [← hc, hcb]
  have hpol : d / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.soReady (slot2 d)))
      ((X.tr g).take i) := by
    have h1 := hd (slot2 d)
    rw [← hcb] at h1
    rw [h1]
    show d / 2 + 1 ≤ ringUses 2 (d % 2) (d + 1)
    unfold ringUses
    omega
  obtain ⟨ia, pca, hga, hca, -, -⟩ := TmRace.soReady_after' hp hX hFw hR hI hB hh hw4
    (hg.trans (by rw [hcb])) hcc hil hpol
  obtain rfl : pca = 1122 := soArr_pc hR hh hga
  have hga' : X.get (c * L.block + t, ia) = some ⟨1122, .arrive (mbarLoc L c (.soReady (slot2 d)))
      0 1 true .cta⟩ := by
    rw [hcb] at hga
    exact hga
  obtain ⟨n, hsn, hcn⟩ := wg0_soArrBlk hp hX hFw (b := t) ht hga'
  have hca' : arrivals (mbarLoc L c (.soReady (slot2 d))) ((X.tr (c * L.block + t)).take ia) =
      d / 2 := by
    rw [hcb] at hca
    exact hca
  have hnd : n = d := by
    refine blk_of_arrivals ?_ hsn.symm
    have := hcn (slot2 d)
    rw [hca'] at this
    rw [← hsn]
    exact this.symm
  rw [hnd] at hcn
  have hcn' : ∀ s' : Fin 2, arrivals (mbarLoc L c (.soReady s')) ((X.tr h).take ia) =
      ringUses 2 s' d := hcn
  obtain ⟨i0, hi0, a, bs, hget0, hsz, hloc, hcnt⟩ := wg0_pStores hp hX hFw hw4 hga
    ⟨j, hj⟩ ⟨el, hel⟩
  have ht' : tidOf L h = t := by
    rw [tidOf_eq hp]
    simp only [hhdef, wg0Lane, hb384, b]
    omega
  rw [ht'] at hloc
  have hcov : a.Covers l := by
    unfold Acc.Covers Loc.InRange
    rw [hloc, hsz]
    simp only [wsLoc]
    refine ⟨hls, ?_, ?_, ?_⟩
    · rw [hlcta, hcb]
    · omega
    · omega
  have hacc : X.Access (h, i0) a true := .inr (.inl ⟨bs, ⟨_, hget0⟩, rfl⟩)
  obtain ⟨e, hW, -⟩ := pex_cls hp hX hFw hacc hcov hlg
  have he : e = ⟨704 + j, .wr a bs⟩ := Option.some.inj (hW.get.symm.trans hget0)
  obtain ⟨r, -, hu, hblk⟩ := hW.use
  have hr : r = d := by
    have e0 := (hblk 0).2
    have e1 := (hblk 1).2
    rw [hcnt, hcb, hcn'] at e0 e1
    simp only [Fin.val_zero, Fin.val_one] at e0 e1
    unfold ringUses at e0 e1
    omega
  have hev : ((X.tr h).take i0).countP (Execution.isBarId 9) % 2 = 0 :=
    (hW.ostPc rfl).2 ⟨j, hj, by rw [he]⟩
  refine ⟨h, i0, j, a, bs, hw4, hcb.trans hc, hget0, hj, hcov, ?_⟩
  unfold PexUse at hu
  rcases hu with hu | hu | hu
  · omega
  · simp at hu
  · omega

variable (hBar : BarRows P L X)
include hBar

/-- **Every write of a P-tile byte is the lane's block-`d` store, before it, or after the read**:
for the lane's store `(h, km)` covering the byte at the barrier-9 count `2 d + 2` that is the last
such store of the lane (`hmax`): the store is before the PV MMA's read (`hv`), and every write
covering the byte is the store, before it, or after the read. -/
theorem pv_order {g i pc bb idx d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {l : Loc} (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩) (hbb : bb < 256)
    (hat : MmaAt L g pc) (hl : s.byteLoc .a idx = some l)
    (hd : ∀ j : Fin 2, okPolls (mbarLoc L (g / L.block) (.soReady j)) ((X.tr g).take i) =
        ringUses 2 j (d + 1) ∧
      ((X.tr g).take i).countP (V5.Domain.commitsTo (mbarLoc L (g / L.block) (.qkDone j))) =
        ringUses 2 j (d + 1))
    {h km pcw : Nat} {ac : Acc} {bs : List Byte}
    (hW : X.get (h, km) = some ⟨pcw, .wr ac bs⟩) (hhw : h / L.block = g / L.block)
    (hcov : ac.Covers l) (hcnt : ((X.tr h).take km).countP (Execution.isBarId 9) = 2 * d + 2)
    (hmax : ∀ k', (∃ pcw' ac' bs', X.get (h, k') = some ⟨pcw', .wr ac' bs'⟩ ∧ 704 ≤ pcw' ∧
      pcw' < 708 ∧ ac'.Covers l ∧ ((X.tr h).take k').countP (Execution.isBarId 9) = 2 * d + 2) →
      k' ≤ km) :
    ByteCausality L X l (.thread (h, km)) (.async (g, i) (.mmaRead false idx)) ∧
      ∀ w' dst' bytes, X.MemWrites w' dst' bytes → dst'.Covers l →
        w' = .thread (h, km) ∨ ByteCausality L X l w' (.thread (h, km)) ∨
          ByteCausality L X l (.async (g, i) (.mmaRead false idx)) w' := by
  have hg0 : g < L.threads := V5.Frame.lt_of_get hX hx
  obtain ⟨hlg, hl8⟩ := mmaFoot_pvA hp hX hFw hg0 hx hat hbb hl
  have hf : X.MmaFootprint (g, i) false idx l :=
    Or.inl ⟨bb, s, acc, mask, ⟨pc, hx⟩, by simpa using hl⟩
  have hon := TmRace.pv_on (tmem_rows hp hX hFw) hX hx hbb
  have hg : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
  have hhg : g = mmaLane L X (h / L.block) := by rw [hhw]; exact hg
  have hcg : g / L.block = h / L.block := hhw.symm
  have hlc : l.cta = h / L.block := hlg.2.1.trans hcg
  have hh0 : h < L.threads := V5.Frame.lt_of_get hX hW
  have hkl : km < (X.tr h).length := (List.getElem?_eq_some_iff.mp hW).1
  have hacc : X.Access (h, km) ac true := .inr (.inl ⟨bs, ⟨_, hW⟩, rfl⟩)
  obtain ⟨e, hW0, -⟩ := pex_cls hp hX hFw hacc hcov hlg
  obtain ⟨r, -, hu, hblk⟩ := hW0.use
  have hr : r = d := by
    unfold PexUse at hu
    rcases hu with hu | hu | hu <;> omega
  refine ⟨.direct (pex_before hp hX hFw hR hI hB hW0 hblk ⟨_, hW⟩ hx hhg hcg
    (fun j => (hd j).1) (by omega) hlg.1 hlc hf), ?_⟩
  intro w' dst' bytes hw' hcw
  cases w' with
  | async y q =>
    exfalso
    rcases async_region hp hX hFw hw'.intent hcw hlg.1 with ⟨r', hr'⟩ | ⟨-, pc', bb', s', acc',
      mask', idx', -, -, -, hq, -⟩ | ⟨r', hr', -⟩
    · exact absurd (locIn_eq hr' hlg).2 (by simp)
    · have h1 := hw'.intent.1
      rw [hq] at h1
      exact absurd h1 (by simp [AsyncCopy.Part.writes])
    · exact absurd (locIn_eq hr' hlg).2 (by simp)
  | thread x =>
    obtain ⟨g', k'⟩ := x
    have hacc' : X.Access (g', k') dst' true := hw'.intent
    obtain ⟨e', hW', hwg'⟩ := pex_cls hp hX hFw hacc' hcw hlg
    obtain ⟨bs', hwr'⟩ := hwg' rfl
    obtain ⟨r', hr', hu', hblk'⟩ := hW'.use
    have hc' : g / L.block = g' / L.block := hlg.2.1.symm.trans hW'.cta
    have hle := pexUse_le hu'
    by_cases hrd : r' ≤ d
    · by_cases hlt : ((X.tr g').take k').countP (Execution.isBarId 9) < 2 * d + 2
      · refine .inr (.inl (.direct (.of_base L (bar9_order hp hX hFw hBar
          ⟨V5.Frame.lt_of_get hX hW'.get, hh0, hc'.symm.trans hcg⟩ hW'.warp hW'.get hW'.n9 hkl
          (by omega) (by omega)))))
      · have heq : ((X.tr g').take k').countP (Execution.isBarId 9) = 2 * d + 2 := by omega
        obtain ⟨j', hj', hpc'⟩ := (hW'.ostPc rfl).1 (by omega)
        obtain ⟨pcw', hget'⟩ := hwr'
        have he' : e' = ⟨pcw', .wr dst' bs'⟩ := Option.some.inj (hW'.get.symm.trans hget')
        have hl1 : g' % L.block = h % L.block := by
          have hu1 := hu
          have hu2 := hu'
          rw [hcnt] at hu1
          rw [heq] at hu2
          have ht1 := warp_tid hp g'
          have ht2 := warp_tid hp h
          have hw1 := hW'.warp
          have hw2 := hW0.warp
          exact pexUse_lane hu2 hu1 (by omega) (by omega) (by omega)
        obtain rfl : g' = h := thread_eq hl1 (hc'.symm.trans hcg)
        have hpc2 : pcw' = 704 + j' := by rw [he'] at hpc'; exact hpc'
        have hk' := hmax k' ⟨pcw', dst', bs', hget', by omega, by omega, hcw, heq⟩
        rcases Nat.lt_or_eq_of_le hk' with hlt' | heq'
        · exact .inr (.inl (pv_po hget' hW hcw hcov hlt'))
        · rw [heq']
          exact .inl rfl
    · exact .inr (.inr (pex_after hp hX hFw hR hI hB hW' hblk' hwr' hcw hx
        (by rw [← hc']; exact hg) hc' (fun j => (hd j).2) (by omega) hlg.1 hf))

/-- **A PV MMA's A byte is the byte of the last P store of its lane**: the byte at `l` the MMA read
is the byte of the P store `(h, k)` of the lane `h` (pc `704 + j`) of the block `d` the MMA reads,
the last such store of the lane covering `l`. -/
theorem pv_a_core {g i pc bb idx : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {l : Loc} {ops : AsyncCopy.MmaOperands}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩) (hbb : bb < 256)
    (hat : MmaAt L g pc) (hops : X.async.mmaOperands (g, i) = some ops)
    (hl : s.byteLoc .a idx = some l) :
    ∃ d h k pcw ac bs, (∀ j : Fin 2, okPolls (mbarLoc L (g / L.block) (.soReady j))
        ((X.tr g).take i) = ringUses 2 j (d + 1)) ∧
      warp L h < 4 ∧ h / L.block = g / L.block ∧ X.get (h, k) = some ⟨pcw, .wr ac bs⟩ ∧
      704 ≤ pcw ∧ pcw < 708 ∧ ac.Covers l ∧
      ((X.tr h).take k).countP (Execution.isBarId 9) = 2 * d + 2 ∧
      ops.a[idx]? = some (wbyte ac bs l) ∧
      ∀ k', (∃ pcw' ac' bs', X.get (h, k') = some ⟨pcw', .wr ac' bs'⟩ ∧ 704 ≤ pcw' ∧
        pcw' < 708 ∧ ac'.Covers l ∧ ((X.tr h).take k').countP (Execution.isBarId 9) = 2 * d + 2) →
        k' ≤ k := by
  classical
  obtain ⟨obs, hread, hobs⟩ := hX.mma_read_exists (isB := false) ⟨pc, hx⟩ hops hl
  obtain ⟨d, hd⟩ := mma_pvBlock hp hX hFw hx hat hbb
  obtain ⟨h, i0, j, a, bs, hw4, hhw, hget0, hj, hcov0, hcnt0⟩ :=
    pv_w0 hp hX hFw hR hI hB hx hbb hat hl (fun j => (hd j).1)
  let Q : Nat → Prop := fun k' => ∃ pcw ac bs, X.get (h, k') = some ⟨pcw, .wr ac bs⟩ ∧
    704 ≤ pcw ∧ pcw < 708 ∧ ac.Covers l ∧
    ((X.tr h).take k').countP (Execution.isBarId 9) = 2 * d + 2
  have hlen : ∀ {k' pc' kd}, X.get (h, k') = some ⟨pc', kd⟩ → k' ≤ (X.tr h).length :=
    fun h' => (List.getElem?_eq_some_iff.mp h').1.le
  have hQ0 : Q i0 := ⟨_, a, bs, hget0, by omega, by omega, hcov0, hcnt0⟩
  have hQm := Nat.findGreatest_spec (P := Q) (hlen hget0) hQ0
  obtain ⟨pcw, ac, bsm, hW, hp1, hp2, hcov, hcnt⟩ := hQm
  have hle : ∀ k', Q k' → k' ≤ Nat.findGreatest Q (X.tr h).length := by
    intro k' hk'
    obtain ⟨_, _, _, hg', -⟩ := id hk'
    exact Nat.le_findGreatest (hlen hg') hk'
  generalize hkm : Nat.findGreatest Q (X.tr h).length = km at *
  obtain ⟨hv, hall⟩ := pv_order hp hX hFw hR hI hB hBar hx hbb hat hl hd hW hhw hcov hcnt hle
  have hrd : X.MemReads (.async (g, i) (.mmaRead false idx)) { loc := l, size := 1 } [obs] :=
    ⟨obs, hread, rfl, rfl⟩
  have hrb := read_byte_of_last_write_ordered hX hrd (k := 0) Nat.zero_lt_one
    (show X.MemWrites (.thread (h, km)) ac bsm from .inl ⟨pcw, hW⟩)
    (by simpa [Loc.at] using hcov) (by simpa [Loc.at] using hv)
    (fun w' dst' bytes hw' hc' => by
      have hc2 : dst'.Covers l := by simpa [Loc.at] using hc'
      simpa [Loc.at] using hall w' dst' bytes hw' hc2)
  have hbo : obs = wbyte ac bsm l := by simpa [wbyte, Loc.at] using hrb
  refine ⟨d, h, km, pcw, ac, bsm, fun j => (hd j).1, hw4, hhw, hW, hp1, hp2, hcov, hcnt, ?_, hle⟩
  rw [← hbo]
  simpa using hobs

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # A P store of block `d` is before the PV MMA of block `d` in the tcgen05 order

A write of warpgroup 0 at pc `704 + j` (a P store) of the lane's block `d` (the barrier-9 count
`2 d + 2`) has a `TcStep` path to the PV MMA that polls `soReady` for use `d` (`pex_tc`): the
store is before the arrival and the proxy fence that end its block, which are before the MMA's
poll. The facts of the stored words may thus be taken from the induction on that order. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The P store of the block a PV MMA reads is before it** (`TcStep` path). -/
theorem pv_a_tc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X)
    (hB : Bar0Rows L X) {g i pc bb d h k pcw j : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {ac : Acc} {bs : List Byte}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩) (hbb : bb < 256)
    (hd : ∀ jj : Fin 2, okPolls (mbarLoc L (g / L.block) (.soReady jj)) ((X.tr g).take i) =
      ringUses 2 jj (d + 1))
    (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩) (hpcw : pcw = 704 + j) (hj : j < 4)
    (hw : warp L h < 4) (hhw : h / L.block = g / L.block)
    (hcnt : ((X.tr h).take k).countP (Execution.isBarId 9) = 2 * d + 2) :
    Relation.TransGen (TcMma.TcStep L X) (h, k) (g, i) := by
  have hon := TmRace.pv_on (tmem_rows hp hX hFw) hX hx hbb
  have hg : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
  have hhg : g = mmaLane L X (h / L.block) := by rw [hhw]; exact hg
  have hcg : g / L.block = h / L.block := hhw.symm
  subst hpcw
  obtain ⟨el, hel, hsz, hloc⟩ := wg0_ostAt hp hX hFw hw hj hW
  have hb384 : L.block = 384 := hp.block
  have ht : tidOf L h < 128 := MemRow.wg0_tid hw
  have hacc : X.Access (h, k) ac true := .inr (.inl ⟨bs, ⟨_, hW⟩, rfl⟩)
  have hcov : ac.Covers ac.loc := by
    unfold Acc.Covers Loc.InRange
    exact ⟨rfl, rfl, le_rfl, by omega⟩
  have hlg : MemRow.LocIn L (h / L.block) .pExchange ac.loc := by
    rw [hloc]
    refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [wsLoc, Region.lo, Region.size] <;> omega
  obtain ⟨e, hW0, -⟩ := pex_cls hp hX hFw hacc hcov hlg
  obtain ⟨r, -, hu, hblk⟩ := hW0.use
  have hr : r = d := by
    unfold PexUse at hu
    rcases hu with hu | hu | hu <;> omega
  exact pex_tc hp hX hFw hR hI hB hW0 hblk ⟨_, hW⟩ hx hhg hcg (fun jj => hd jj) (by omega)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: valid-rows
public section

/-! # The A elements of the PV MMAs are numbers

`pv_a_elements` (`PvAElements X`, valid rows): the two bytes of a PV MMA's A element are two bytes
of one P store of warpgroup 0 (`pv_a_pair`); the store writes the bytes of the bf16 pair of two
probabilities (`w0_pstore_value`, from the valid trace of the lane, `W0Trace`), and a 16-bit
half of that pair is a bf16 number. -/

/-! # The two bytes of a PV MMA's A element are two bytes of one P store

The bytes `2 n` and `2 n + 1` of the A operand of a PV MMA are bytes of one 4-byte P store of
the lane that stores them (`pv_a_pair`): the stores covering the two bytes are the lane's last
stores of block `d` (`pv_a_core`), the store is 4-byte aligned (`wg0_ostAt`) and covers both. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A 4-byte window at a multiple of 4 covers an even byte and its successor, or neither. -/
theorem covers_succ4 {ac : Acc} (h4 : ac.loc.addr % 4 = 0) (hs : ac.size = 4) {l : Loc}
    (hev : l.addr % 2 = 0) :
    (ac.Covers l ↔ ac.Covers ⟨l.space, l.cta, l.addr + 1⟩) := by
  unfold Acc.Covers Loc.InRange
  rw [hs]
  constructor <;> intro h <;> refine ⟨h.1, h.2.1, ?_, ?_⟩ <;> dsimp only at h ⊢ <;> omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
  (hBar : BarRows P L X)
include hp hX hFw hR hI hB hBar

/-- **The two bytes of a PV MMA's A element are bytes of one P store**: the lane `h`'s store at pc
`704 + j`, at an even offset `o` of its four bytes. -/
theorem pv_a_pair {g i pc bb n : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {l : Loc} {ops : AsyncCopy.MmaOperands}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩) (hbb : bb < 256)
    (hat : MmaAt L g pc) (hops : X.async.mmaOperands (g, i) = some ops)
    (hk : s.descriptor.kind = .f16 .bf16 .f32)
    (hd : s.a.start % 2 = 0 ∧ s.a.leading % 2 = 0 ∧ s.a.stride % 2 = 0)
    (hl : s.byteLoc .a (2 * n) = some l) :
    ∃ d h k j pcw ac bs o, (∀ jj : Fin 2, okPolls (mbarLoc L (g / L.block) (.soReady jj))
        ((X.tr g).take i) = ringUses 2 jj (d + 1)) ∧
      ((X.tr h).take k).countP (Execution.isBarId 9) = 2 * d + 2 ∧
      warp L h < 4 ∧ X.get (h, k) = some ⟨pcw, .wr ac bs⟩ ∧ pcw = 704 + j ∧
      j < 4 ∧ (o = 0 ∨ o = 2) ∧ (ops.a.drop (2 * n)).take 2 = [bs[o]?, bs[o + 1]?] ∧
      h / L.block = g / L.block ∧ ac.loc.addr + o = l.addr := by
  classical
  have hSB : L.sharedBase % 16 = 0 := by
    have := hp.sharedAlignment
    rw [← hp.sharedBase] at this
    omega
  obtain ⟨hl', hev⟩ := MmaFoot.byteLoc_pair (op := .a) hk hd hl
  obtain ⟨d, h, k, pcw, ac, bs, hdp, hw, hhw, hW, hp1, hp2, hcov, hcnt, hob, hmax⟩ :=
    pv_a_core hp hX hFw hR hI hB hBar hx hbb hat hops hl
  obtain ⟨d', h', k', pcw', ac', bs', hdp', hw', hhw', hW', hp1', hp2', hcov', hcnt', hob',
    hmax'⟩ := pv_a_core hp hX hFw hR hI hB hBar hx hbb hat hops hl'
  have hdd : d = d' := by
    have e0 := (hdp 0).symm.trans (hdp' 0)
    have e1 := (hdp 1).symm.trans (hdp' 1)
    simp only [Fin.val_zero, Fin.val_one] at e0 e1
    unfold ringUses at e0 e1
    omega
  subst hdd
  obtain ⟨el, hel, hsz, hloc⟩ := wg0_ostAt hp hX hFw hw (j := pcw - 704)
    (by omega) (by rw [show 704 + (pcw - 704) = pcw by omega]; exact hW)
  obtain ⟨el', hel', hsz', hloc'⟩ := wg0_ostAt hp hX hFw hw' (j := pcw' - 704)
    (by omega) (by rw [show 704 + (pcw' - 704) = pcw' by omega]; exact hW')
  have ha4 : ac.loc.addr % 4 = 0 := by
    rw [hloc]
    simp only [wsLoc]
    omega
  have ha4' : ac'.loc.addr % 4 = 0 := by
    rw [hloc']
    simp only [wsLoc]
    omega
  have hc1 : ac.Covers ⟨l.space, l.cta, l.addr + 1⟩ := (covers_succ4 ha4 hsz hev).1 hcov
  have hc2 : ac'.Covers l := (covers_succ4 ha4' hsz' hev).2 hcov'
  have haeq : ac.loc.addr = ac'.loc.addr := by
    obtain ⟨-, -, h1, h2⟩ := hcov
    obtain ⟨-, -, h3, h4⟩ := hcov'
    rw [hsz] at h2
    rw [hsz'] at h4
    dsimp only at h3 h4
    omega
  have hh : h = h' := by
    rw [hloc, hloc'] at haeq
    simp only [wsLoc] at haeq
    have ht : tidOf L h < 128 := MemRow.wg0_tid hw
    have ht' : tidOf L h' < 128 := MemRow.wg0_tid hw'
    have hi := MemRow.wg0Ost_inj ht ht' (k := pcw - 704)
      (k' := pcw' - 704) (by omega) (by omega) hel hel' (by omega)
    have h1 : h % L.block = h' % L.block := by
      have := hi.1
      rw [tidOf_eq hp, tidOf_eq hp, ← hp.block] at this
      exact this
    exact thread_eq h1 (hhw.trans hhw'.symm)
  subst hh
  have hkk : k' = k := le_antisymm (hmax k' ⟨pcw', ac', bs', hW', hp1', hp2', hc2, hcnt'⟩)
    (hmax' k ⟨pcw, ac, bs, hW, hp1, hp2, hc1, hcnt⟩)
  subst hkk
  obtain ⟨rfl, rfl, rfl⟩ : pcw = pcw' ∧ ac = ac' ∧ bs = bs' := by
    obtain ⟨h1, h2⟩ := Event.mk.inj (Option.some.inj (hW.symm.trans hW'))
    obtain ⟨h3, h4⟩ := Kind.wr.inj h2
    exact ⟨h1, h3, h4⟩
  obtain ⟨-, -, hlo, hhi⟩ := hcov
  rw [hsz] at hhi
  refine ⟨d, h, k', pcw - 704, pcw, ac, bs, l.addr - ac.loc.addr, hdp, hcnt, hw, hW, by omega,
    by omega, by omega, ?_, hhw, by omega⟩
  have h2 := TcMma.take_two hob hob'
  rw [h2]
  simp only [wbyte]
  rw [show l.addr + 1 - ac.loc.addr = l.addr - ac.loc.addr + 1 by omega]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The A row of a PV MMA's cell is below 128. -/
theorem pv_operandRow_lt :
    ∀ row < 64, ∀ col < 256, TcMma.operandRow MmaFoot.pvD row col < 128 := by
  decide +kernel

/-- The even-offset half of a bf16 pair's bytes is a bf16 number. -/
theorem pair_half {x y : ℝ} {o : Nat} (ho : o = 0 ∨ o = 2) :
    ∃ z : ℝ, [(Assumptions.bf16Pair x y).toBytes[o]?, (Assumptions.bf16Pair x y).toBytes[o + 1]?] =
      (Value.float .bf16 z).toBytes.map some := by
  rcases ho with rfl | rfl
  · exact ⟨x, rfl⟩
  · exact ⟨y, rfl⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
  (hBar : BarRows P L X)
  (hS : ∀ i d s acc mask, X.MmaIssue i d s acc mask → TcMma.IssueShape L i d s mask)
  (hT : TmemRows P L X)
include hp hX hFw hR hI hB hBar hS hT

/-- **The A elements of one completed PV MMA are numbers** (valid rows): given the validity of the
prefix of every warpgroup-0 lane before a write with a tcgen05 path to the MMA. -/
theorem pv_a_elem_at {i : EvId}
    (hW : ∀ h k2 ev, X.get (h, k2) = some ev →
      Relation.TransGen (TcMma.TcStep L X) (h, k2) i → warp L h < 4 →
      W0Valid P.scale ((X.tr h).take k2)) :
    ∀ d s acc mask ops row col cell, X.MmaIssue i d s acc mask → X.async.mmaDone i = true →
      X.async.mmaOperands i = some ops → TcMma.writeCell s d mask row col = some cell →
      d < 256 → ∀ k < 16, ∃ x, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
        (TcMma.operandRow s.descriptor row col) k = .ok x := by
  intro d s acc mask ops row col cell hi hdone hops hcell hd256 k hk16
  obtain ⟨g, j⟩ := i
  obtain ⟨pc, he⟩ := hi
  obtain ⟨hcol, hrow⟩ := writeCell_col hcell
  rcases mma_kind hT hX he with ⟨rfl, -⟩ | ⟨-, k', hk', rfl, hon, hmo⟩
  · omega
  have hD := MmaFoot.pvD_eq hmo.2.1
  have hkd := (desc_bf16 (Or.inr rfl) hmo.2.1).1
  obtain ⟨-, hvalid, -, -, ⟨-, -, -, hs1, hs2, hs3⟩, -, -, -, -, hex⟩ :=
    hS _ _ _ _ _ (show X.MmaIssue (g, j) d s acc mask from ⟨_, he⟩)
  have hr : TcMma.operandRow s.descriptor row col < 128 := by
    rw [hD] at hrow hcol ⊢
    exact pv_operandRow_lt row (by simpa [MmaFoot.pvD] using hrow) col
      (by simpa [MmaFoot.pvD] using hcol)
  have hidx : 2 * (TcMma.operandRow s.descriptor row col * 16 + k) <
      TcMma.Operand.a.bytes s.descriptor := by
    have hb : TcMma.Operand.a.bytes s.descriptor = 4096 := by
      rw [hD]
      decide
    omega
  obtain ⟨l, hl⟩ : ∃ l, s.byteLoc .a (2 * (TcMma.operandRow s.descriptor row col * 16 + k)) =
      some l := by
    rcases hex .a _ hidx with h | ⟨-, c, hc⟩
    · exact h
    · simp [TcMma.aCell, hmo.1] at hc
  obtain ⟨dd, h, k2, j2, pcw, ac, bs, o, hdp, hcnt, hw, hWe, hpcw, hj2, ho, hbytes, hhw, -⟩ :=
    pv_a_pair hp hX hFw hR hI hB hBar he (by omega) hon.1 hops hkd
      ⟨by omega, by omega, by omega⟩ hl
  have hv := hW h k2 _ hWe
    (pv_a_tc hp hX hFw hR hI hB he (by omega) hdp hWe hpcw hj2 hw hhw hcnt) hw
  obtain ⟨q, -, -, -, hbs⟩ := w0_pstore_value hp hX hFw hw hWe hj2 hpcw hv ac bs rfl
  obtain ⟨z, hz⟩ := pair_half (x := w0PWord P.scale ((X.tr h).take k2) (2 * (4 * j2 + q)))
    (y := w0PWord P.scale ((X.tr h).take k2) (2 * (4 * j2 + q) + 1)) ho
  rw [← hbs] at hz
  exact ⟨z, Result.bf16MmaElement_of_bytes (hbytes.trans hz)⟩

/-- **The A elements of the completed PV MMAs are numbers** (valid rows). -/
theorem pv_a_elements (hW : ∀ g, warp L g < 4 → W0Trace P X g) : PvAElements X :=
  fun _ d s acc mask ops row col cell hi hdone hops hcell hd256 =>
    pv_a_elem_at hp hX hFw hR hI hB hBar hS hT (fun h k _ _ _ hw => (hW h hw).take k) d s acc
      mask ops row col cell hi hdone hops hcell hd256

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: valid-rows
public section

/-! # The value of a PV MMA's A element

A PV MMA `k'` (block `d`) reads at A row `row < 64`, contraction element `kk < 16` the bf16 number
of the P store `(j, q)` of warpgroup 0's lane `64 (u / 4) + row`, `u = 2 (k' / 2) + kk / 8`, in
its block `d` (`pv_a_val`): `j = u % 4`, `q = (kk % 8) / 2`, the word `8 j + kk % 8` of the
lane's probabilities in the block in progress at the store (`w0PWord`). The P tile's layout
(`probDesc`: 16 bytes a row, 1024 bytes a group of eight keys) is the lane's place of the store. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- One half of a bf16 pair's bytes is the number of its element. -/
theorem pair_half_val {x y : ℝ} {o : Nat} (ho : o = 0 ∨ o = 2) :
    ∃ z : ℝ, [(Assumptions.bf16Pair x y).toBytes[o]?, (Assumptions.bf16Pair x y).toBytes[o + 1]?] =
      (Value.float .bf16 z).toBytes.map some ∧ z = if o = 0 then x else y := by
  rcases ho with rfl | rfl
  · exact ⟨x, rfl, rfl⟩
  · exact ⟨y, rfl, rfl⟩

private theorem pvPc_inj {k k' : Nat} (h : TmemRow.pvPc k = TmemRow.pvPc k') : k = k' := by
  simp only [TmemRow.pvPc] at h
  split_ifs at h <;> omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
  (hBar : BarRows P L X)
  (hS : ∀ i d s acc mask, X.MmaIssue i d s acc mask → TcMma.IssueShape L i d s mask)
  (hT : TmemRows P L X) (hW : ∀ g, warp L g < 4 → W0Trace P X g)
include hp hX hFw hnu hR hI hB hBar hS hT hW

/-- **The A element of a PV MMA is a probability of the block** (valid rows). -/
theorem pv_a_val {g i pc bb row col kk : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {ops : AsyncCopy.MmaOperands} {x : ℝ}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩) (hbb : bb < 256)
    (hops : X.async.mmaOperands (g, i) = some ops) (hrow : row < 64) (hcol : col < 256)
    (hkk : kk < 16)
    (hel : Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
      (TcMma.operandRow s.descriptor row col) kk = .ok x) :
    ∃ d k', k' < 8 ∧ pc = TmemRow.pvPc k' ∧ mmaIssues ((X.tr g).take i) = 24 * d + 16 + k' ∧
      ∃ h kst e, warp L h < 4 ∧ h / L.block = g / L.block ∧
        tidOf L h = 64 * ((2 * (k' / 2) + kk / 8) / 4) + row ∧ X.get (h, kst) = some e ∧
        704 ≤ e.pc ∧ e.pc < 708 ∧ (w0Fin ((X.tr h).take kst)).1.length = d ∧
        x = w0PWord P.scale ((X.tr h).take kst) (8 * ((2 * (k' / 2) + kk / 8) % 4) + kk % 8) := by
  have he : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩ := hx
  rcases mma_kind hT hX he with ⟨rfl, -⟩ | ⟨-, k', hk', rfl, hon, hmo⟩
  · omega
  obtain ⟨dB, k2, hk2, hpc, hbk, hiss, -, hD, haT, hA, hpolls, -⟩ :=
    mma_pvAt hp hX hFw he hon.1 hbb
  obtain rfl := pvPc_inj hpc
  have hkd := (desc_bf16 (Or.inr rfl) hmo.2.1).1
  obtain ⟨-, hvalid, -, -, ⟨-, -, -, hs1, hs2, hs3⟩, -, -, -, -, hex⟩ :=
    hS _ _ _ _ _ (show X.MmaIssue (g, i) bb s acc mask from ⟨_, he⟩)
  have hr : TcMma.operandRow s.descriptor row col < 128 := by
    rw [hD]
    exact pv_operandRow_lt row hrow col hcol
  have hidx : 2 * (TcMma.operandRow s.descriptor row col * 16 + kk) <
      TcMma.Operand.a.bytes s.descriptor := by
    have hb : TcMma.Operand.a.bytes s.descriptor = 4096 := by
      rw [hD]
      decide
    omega
  obtain ⟨l, hl⟩ : ∃ l, s.byteLoc .a (2 * (TcMma.operandRow s.descriptor row col * 16 + kk)) =
      some l := by
    rcases hex .a _ hidx with h | ⟨-, c, hc⟩
    · exact h
    · simp [TcMma.aCell, haT] at hc
  obtain ⟨dp, h, k3, j2, pcw, ac, bs, o, hdp, hcnt9, hw, hWe, hpcw, hj2, ho, hbytes, hhb, hao⟩ :=
    pv_a_pair hp hX hFw hR hI hB hBar he (by omega) hon.1 hops hkd
      ⟨by omega, by omega, by omega⟩ hl
  have hdd : dp = dB := by
    have e0 := (hdp 0).symm.trans (hpolls 0)
    have e1 := (hdp 1).symm.trans (hpolls 1)
    simp only [Fin.val_zero, Fin.val_one] at e0 e1
    unfold ringUses at e0 e1
    omega
  subst hdd
  have hladdr := MmaFoot.prob_addr hD hA haT (r := TcMma.operandRow s.descriptor row col)
    (kk := kk) (z := 0) hkk (by omega) hl
  have hv := (hW h hw).take (j := k3)
  obtain ⟨q, hq4, -, hloc, hbs⟩ := w0_pstore_value hp hX hFw hw hWe hj2 hpcw hv ac bs rfl
  have hopr : TcMma.operandRow s.descriptor row col % 64 = row := by
    rw [hD]
    exact (by decide +kernel : ∀ row < 64, ∀ col < 256,
      TcMma.operandRow MmaFoot.pvD row col % 64 = row) row hrow col hcol
  rw [hloc] at hao
  simp only [wsLoc] at hao
  have ht : tidOf L h < 128 := MemRow.wg0_tid hw
  rw [hopr] at hladdr
  have hcnt := w0_cnt_pst hp hX hFw hw hWe (noUb_kind hnu hWe)
    ⟨by simp only; omega, by simp only; omega⟩
  obtain ⟨z, hz, hzv⟩ := pair_half_val
    (x := w0PWord P.scale ((X.tr h).take k3) (2 * (4 * j2 + q)))
    (y := w0PWord P.scale ((X.tr h).take k3) (2 * (4 * j2 + q) + 1)) ho
  rw [← hbs] at hz
  have hzx : x = z := by
    have h1 : Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
        (TcMma.operandRow s.descriptor row col) kk = .ok z :=
      Result.bf16MmaElement_of_bytes (hbytes.trans hz)
    rw [hel] at h1
    exact Except.ok.inj h1
  have hj : j2 = (2 * (k' / 2) + kk / 8) % 4 := by omega
  have hqq : q = (kk % 8) / 2 := by omega
  have hoo : o = 2 * (kk % 2) := by omega
  have htid : tidOf L h = 64 * ((2 * (k' / 2) + kk / 8) / 4) + row := by omega
  refine ⟨dp, k', hk2, hpc, hiss, h, k3, ⟨pcw, .wr ac bs⟩, hw, hhb, htid, hWe,
    by simp only; omega, by simp only; omega, by omega, ?_⟩
  rw [hzx, hzv]
  split_ifs with hc
  · congr 1
    omega
  · congr 1
    omega

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: consistent
public section

/-! # The accumulator source of PV MMA `k ≥ 2` is PV MMA `k - 2` of its block

PV MMA `k` (D at `128 (k % 2)`) of block `d` accumulates the cell its PV MMA `k - 2` wrote
(`mma_pvPrev`: the previous MMA with its D column). The latest write ordered before the read is
that MMA: a write of the cell is a PV MMA of the lane (the only MMA with that D column between is
none) or a rescale store, and a store is ordered, by its block, before the whole block's PV MMAs
or after all of them (`pvStore_blk`), so it is not between them (`acc_source_pv`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A PV MMA is at `pvPc k`**, with D at `128 (k % 2)`. -/
theorem pv_pc (hR : TmemRows P L X) (hX : Consistent L kernel Assumptions.all m X)
    {g i pc d : Nat} {s : TcMma.OperandSpec} {a : Bool} {mask : List Nat}
    (he : X.get (g, i) = some ⟨pc, .tc (.mma d s a mask)⟩) (hd : d < 256) :
    ∃ k, k < 8 ∧ pc = TmemRow.pvPc k ∧ d = 128 * (k % 2) ∧ mask = [0, 0, 0, 0] ∧ MmaOn L g pc ∧
      TmemRow.MmaOps L g s none TmemRow.pvIdesc := by
  have hg := V5.Frame.lt_of_get hX he
  rcases tc_role hR hg he rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, hpc, h, hops⟩ |
      ⟨_, _, k, hk, hpc, h, -, hops⟩ <;> simp only [Kind.tc.injEq, TcKind.mma.injEq] at h
    · cases h
    · cases h
    · cases h
    · obtain ⟨h1, -⟩ := h
      omega
    · obtain ⟨h1, rfl, rfl, rfl⟩ := h
      refine ⟨k, hk, hpc, h1, rfl, ⟨hat, ?_⟩, hops⟩
      simp only [TmemRow.pvPc] at hpc
      split at hpc <;> omega
  · cases hc'

private theorem ru_two {a b : Nat} (h0 : ringUses 2 0 (a + 1) = ringUses 2 0 (b + 1))
    (h1 : ringUses 2 1 (a + 1) = ringUses 2 1 (b + 1)) : a = b := by
  unfold ringUses at h0 h1
  omega

private theorem pvPc_inj2 {k k' : Nat} (h : TmemRow.pvPc k = TmemRow.pvPc k') : k = k' := by
  simp only [TmemRow.pvPc] at h
  split_ifs at h <;> omega

private theorem pvPc_rng2 {k : Nat} (hk : k < 8) :
    1853 ≤ TmemRow.pvPc k ∧ TmemRow.pvPc k ≤ 2160 := by
  simp only [TmemRow.pvPc]
  split <;> omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hPS : PvStoreOrder L X)
  (hG : SyncGuarded L kernel X) (ht : Tmem.One.Tmem1Facts L X 0)
  (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
include hp hX hFw hR hI hB hT hO hPS hG ht hmd

/-- **The accumulator source of PV MMA `k ≥ 2`**: PV MMA `k - 2` of the lane. -/
theorem acc_source_pv {g i k : Nat} {s : TcMma.OperandSpec} {mask : List Nat} {cell : TcMma.Cell}
    (he : X.get (g, i) = some ⟨TmemRow.pvPc k, .tc (.mma (128 * (k % 2)) s true mask)⟩)
    (hk2 : 2 ≤ k) (hk : k < 8) (hr : X.MmaReadCell (g, i) cell) :
    ∃ j < i, (∃ s' acc' mask', X.get (g, j) =
        some ⟨TmemRow.pvPc (k - 2), .tc (.mma (128 * (k % 2)) s' acc' mask')⟩) ∧
      (∃ r, mmaIssues ((X.tr g).take i) = 24 * r + 16 + k ∧
        mmaIssues ((X.tr g).take j) = 24 * r + 16 + (k - 2)) ∧
      X.MmaCell (g, j) cell ∧ TcMma.ReadSource L X .acc (g, j) (g, i) cell := by
  obtain ⟨j, hji, s', a', m', hj, hrr, hbt⟩ := mma_pvPrev hp hX hFw he hk2 hk
  obtain ⟨src, hsrc⟩ := acc_source hp hX hFw hT hO hPS hG ht hmd hr
  have hwr := acc_write hX hT hr
  have hg := V5.Frame.lt_of_get hX he
  have hr0 := hr
  obtain ⟨d0, s0, mask0, row, col, ⟨pc0, he0⟩, hc⟩ := hr
  rw [he] at he0
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he0
  obtain ⟨-, rfl, rfl, -, rfl⟩ := he0
  obtain ⟨ki, hki, hpci, hdi, -, honi, hopsi⟩ := pv_pc hT hX he (by omega)
  obtain ⟨kj, hkj, hpcj, hdj, hmj, honj, hopsj⟩ := pv_pc hT hX hj (by omega)
  subst hmj
  have hdd : s.descriptor = s'.descriptor := by
    obtain ⟨-, hd1, -⟩ := hopsi
    obtain ⟨-, hd2, -⟩ := hopsj
    exact Option.some.inj (hd1.symm.trans hd2)
  obtain ⟨hl, hh⟩ := ops_cta hp hg (.inr rfl) hopsi
  obtain ⟨hl', hh'⟩ := ops_cta hp hg (.inr rfl) hopsj
  have hcell : TcMma.resultCell s' (128 * (k % 2)) row col = some cell := by
    have hlo : s.lowCta = s'.lowCta := hl.trans hl'.symm
    have hhi : s.highCta = s'.highCta := hh.trans hh'.symm
    rw [← hc]
    unfold TcMma.resultCell
    rw [hdd, hlo, hhi]
  have hW : TcMma.TmemWrite L X (g, j) cell :=
    .inl ⟨128 * (k % 2), s', a', [0, 0, 0, 0], row, col, ⟨_, hj⟩,
      writeCell_zeroMask (ops_group (.inr rfl) hopsj) (ops_m64 (.inr rfl) hopsj) hcell⟩
  have hBf : TcMma.WriteBefore L X (g, j) (g, i) :=
    .inl (TcMma.Before.of_mma_po ⟨_, hj⟩ ⟨_, he⟩ hg rfl hji
      ⟨rfl, by rw [hdd], by rw [hdd], by rw [hl, hl'], by rw [hh, hh']⟩)
  obtain ⟨-, -, -, hlatest, -⟩ := TcMma.readSource_acc.mp hsrc
  obtain ⟨hctaI, hclI⟩ := writer_cases hp hX hT hwr
  have hcol : 128 * (k % 2) ≤ cell.column ∧ cell.column < 128 * (k % 2) + 128 := by
    rcases hclI with ⟨k1, ⟨pc1, s1, hk1, he1, -⟩, -, -⟩ |
      ⟨b0, ⟨pc1, s1, a1, he1, -⟩, hb0, hb1, h1, h2⟩ |
      ⟨k1, ⟨pc1, c1, hk1, he1, -⟩, -, -⟩ | ⟨⟨pc1, a1, v1, he1, -⟩, -, -⟩
    · rw [he] at he1
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he1
      omega
    · rw [he] at he1
      simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he1
      obtain ⟨-, h3, -⟩ := he1
      subst h3
      exact ⟨h1, h2⟩
    · rw [he] at he1
      cases he1
    · rw [he] at he1
      cases he1
  obtain ⟨g2, i2⟩ := src
  obtain ⟨hctaS, hclS⟩ := writer_cases hp hX hT hsrc.2.1
  rcases hclS with ⟨k1, -, h1, -⟩ | ⟨b2, ⟨pc2, s2, a2, he2, hon2, hops2⟩, hb2, hb2m, h2l, h2h⟩ |
    ⟨k1, -, h1, -⟩ | ⟨⟨pcy, ay, vy, hy, -⟩, hy1, hy2⟩
  · omega
  · -- the source is a PV MMA of the lane
    have hb2eq : b2 = 128 * (k % 2) := by omega
    have hm : X.MmaCell (g2, i2) cell := by
      rcases hsrc.2.1 with hm | ⟨a3, vals, sh, jj, ⟨pcs, hst⟩, -, -⟩ | hcp | ⟨sp, ⟨pc', hsh⟩, -⟩
      · exact hm
      · cases get_tc_inj he2 hst
      · obtain ⟨c, cta, index, lane, ⟨pcc, hcg⟩, -⟩ := id hcp
        cases get_tc_inj he2 hcg
      · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift hsh sp)
    obtain ⟨hsg, hlt⟩ := acc_mma_prev hp hX hT hO hG hr0 hsrc hm
    simp only at hsg hlt
    subst hsg
    obtain ⟨k2, hk2', hpc2, -⟩ := pv_pc hT hX he2 (by omega)
    have hr2 := pvPc_rng2 hk2'
    have hij : i2 = j := by
      rcases Nat.lt_trichotomy i2 j with h | h | h
      · exfalso
        have hpo : po X (g2, i2) (g2, j) :=
          po_of_not_access rfl h (len_of_get hj) (by rw [hj]; rfl)
        rcases hlatest (g2, j) hW with h1 | h1 | h1 | h1
        · exact absurd (congrArg Prod.snd h1) (by simp only; omega)
        · exact absurd (congrArg Prod.snd h1) (by simp only; omega)
        · exact TcMma.tcStep_acyclic hX hG _ (h1.tcStep.tail (.inl (.single (.inl hpo))))
        · have hB' : TcMma.WriteBefore L X (g2, i) (g2, j) := .inl h1
          exact TcMma.tcStep_acyclic hX hG _ (hBf.tcStep.trans hB'.tcStep)
      · exact h
      · exfalso
        rw [← hpc2] at hr2
        exact hbt i2 h hlt _ b2 s2 a2 _ he2 (by omega) (by omega) hb2eq
    subst hij
    exact ⟨i2, hlt, ⟨s', a', [0, 0, 0, 0], hj⟩, hrr, hm, hsrc⟩
  · omega
  · -- the source is a rescale store: it is not between the two MMAs
    exfalso
    have hcI : (g, i).1 / L.block = (g2, i2).1 / L.block := hctaI.symm.trans hctaS
    have hcJ : (g, j).1 / L.block = (g2, i2).1 / L.block := hcI
    obtain ⟨d1, r1, hp1, hq1, h1 | h1⟩ := pvStore_blk hp hX hFw hR hI hB hT he (by omega) hy hcI
    swap
    · exact TcMma.tcStep_acyclic hX hG _ (h1.2.tcStep.trans hsrc.2.2.1.tcStep)
    obtain ⟨d2, r2, hp2, hq2, h2 | h2⟩ := pvStore_blk hp hX hFw hR hI hB hT hj (by omega) hy hcJ
    swap
    · -- the store is of a later block than the MMA `k - 2` but not than the MMA `k`
      have hrr' : r1 = r2 := ru_two (by simpa using (hq1 0).symm.trans (hq2 0))
        (by simpa using (hq1 1).symm.trans (hq2 1))
      obtain ⟨rr, hri, hrj⟩ := hrr
      obtain ⟨dB1, kB1, -, hpcB1, -, hiss1, -, -, -, -, hpl1, -⟩ := mma_pvAt hp hX hFw he
        honi.1 (by omega)
      obtain ⟨dB2, kB2, -, hpcB2, -, hiss2, -, -, -, -, hpl2, -⟩ := mma_pvAt hp hX hFw hj
        honj.1 (by omega)
      have e1 := pvPc_inj2 hpcB1
      have e2 := pvPc_inj2 hpcB2
      have hd1 : d1 = dB1 := ru_two
        (by simpa [V5.ringUses, ringUses] using (hp1 0).symm.trans (hpl1 0))
        (by simpa [V5.ringUses, ringUses] using (hp1 1).symm.trans (hpl1 1))
      have hd2 : d2 = dB2 := ru_two
        (by simpa [V5.ringUses, ringUses] using (hp2 0).symm.trans (hpl2 0))
        (by simpa [V5.ringUses, ringUses] using (hp2 1).symm.trans (hpl2 1))
      omega
    · have hrr' : r1 = r2 := ru_two (by simpa using (hq1 0).symm.trans (hq2 0))
        (by simpa using (hq1 1).symm.trans (hq2 1))
      rcases hlatest (g, j) hW with h3 | h3 | h3 | h3
      · have e := Prod.mk.inj h3
        rw [e.1, e.2] at hj
        rw [hj] at hy
        simp at hy
      · have e := Prod.mk.inj h3
        omega
      · exact TcMma.tcStep_acyclic hX hG _ (h3.tcStep.trans h2.2.tcStep)
      · exact TcMma.tcStep_acyclic hX hG _ (h3.tcStep.trans hBf.tcStep)

end
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: consistent
public section

/-! # The PV MMAs of a lane with one D column write the same cells

Every PV MMA of the MMA lane has the same descriptor and CTA group (`MmaOps`), so a cell written
by one is written by every PV MMA of the lane with the same D column, and the earlier one is a
write ordered before the later one. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A cell of one PV MMA is a cell of every PV MMA of the lane with the same D column.** -/
theorem pv_cell_shared (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmemRows P L X) {g i j pc pc' kk : Nat} {s s' : TcMma.OperandSpec} {a a' : Bool}
    {mask mask' : List Nat} {cell : TcMma.Cell}
    (hi : X.get (g, i) = some ⟨pc, .tc (.mma (128 * kk) s a mask)⟩)
    (hj : X.get (g, j) = some ⟨pc', .tc (.mma (128 * kk) s' a' mask')⟩) (hkk : kk < 2)
    (hm : X.MmaCell (g, i) cell) : X.MmaCell (g, j) cell := by
  obtain ⟨d, s0, a0, mask0, row, col, ⟨pcx, hx⟩, hc⟩ := hm
  rw [hi] at hx
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hx
  obtain ⟨-, rfl, rfl, -, rfl⟩ := hx
  have hg := V5.Frame.lt_of_get hX hi
  obtain ⟨ki, -, -, -, -, -, hopsi⟩ := pv_pc hT hX hi (by omega)
  obtain ⟨kj, -, -, -, hmj, -, hopsj⟩ := pv_pc hT hX hj (by omega)
  have hdd : s.descriptor = s'.descriptor := by
    obtain ⟨-, hd1, -⟩ := hopsi
    obtain ⟨-, hd2, -⟩ := hopsj
    exact Option.some.inj (hd1.symm.trans hd2)
  obtain ⟨hl, hh⟩ := ops_cta hp hg (.inr rfl) hopsi
  obtain ⟨hl', hh'⟩ := ops_cta hp hg (.inr rfl) hopsj
  have hcell : TcMma.resultCell s' (128 * kk) row col = some cell := by
    have hr := TcMma.writeCell_resultCell hc
    rw [← hr]
    unfold TcMma.resultCell
    rw [hdd, hl.trans hl'.symm, hh.trans hh'.symm]
  exact ⟨128 * kk, s', a', mask', row, col, ⟨_, hj⟩, hmj ▸
    writeCell_zeroMask (ops_group (.inr rfl) hopsj) (ops_m64 (.inr rfl) hopsj) hcell⟩

/-- **An earlier PV MMA of the lane is a write ordered before a later one with its D column.** -/
theorem pv_writeBefore (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmemRows P L X) {g i j pc pc' kk : Nat} {s s' : TcMma.OperandSpec} {a a' : Bool}
    {mask mask' : List Nat}
    (hi : X.get (g, i) = some ⟨pc, .tc (.mma (128 * kk) s a mask)⟩)
    (hj : X.get (g, j) = some ⟨pc', .tc (.mma (128 * kk) s' a' mask')⟩) (hkk : kk < 2)
    (hij : i < j) : TcMma.WriteBefore L X (g, i) (g, j) := by
  have hg := V5.Frame.lt_of_get hX hi
  obtain ⟨ki, -, -, -, -, -, hopsi⟩ := pv_pc hT hX hi (by omega)
  obtain ⟨kj, -, -, -, -, -, hopsj⟩ := pv_pc hT hX hj (by omega)
  have hdd : s.descriptor = s'.descriptor := by
    obtain ⟨-, hd1, -⟩ := hopsi
    obtain ⟨-, hd2, -⟩ := hopsj
    exact Option.some.inj (hd1.symm.trans hd2)
  obtain ⟨hl, hh⟩ := ops_cta hp hg (.inr rfl) hopsi
  obtain ⟨hl', hh'⟩ := ops_cta hp hg (.inr rfl) hopsj
  exact .inl (TcMma.Before.of_mma_po ⟨_, hi⟩ ⟨_, hj⟩ hg rfl hij
    ⟨rfl, by rw [hdd], by rw [hdd], by rw [hl, hl'], by rw [hh, hh']⟩)

/-- **The source of a load that is a PV MMA of the CTA is the CTA's MMA lane's, done.** -/
theorem ld_pv_src (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {gs is h pc2 b : Nat} {s : TcMma.OperandSpec} {a : Bool}
    {mask : List Nat} {cell : TcMma.Cell}
    (hsk : (X.MmaCell (gs, is) cell ∧ X.async.mmaDone (gs, is) = true) ∨
      TcMma.StoreCell L X (gs, is) cell)
    (he2 : X.get (gs, is) = some ⟨pc2, .tc (.mma b s a mask)⟩) (hon2 : MmaOn L gs pc2)
    (hxc2 : gs / L.block = h / L.block) :
    gs = mmaLane L X (h / L.block) ∧ X.MmaCell (gs, is) cell ∧
      X.async.mmaDone (gs, is) = true := by
  have hg : gs = mmaLane L X (h / L.block) := by
    rw [← hxc2]
    exact laneOn_eq (mmaOne hp hX hFw) he2 (fun _ h => by cases h) hon2
  rcases hsk with ⟨hm, hdone⟩ | ⟨a', vals, sh', jj, ⟨pcs, hst⟩, -⟩
  · exact ⟨hg, hm, hdone⟩
  · cases get_tc_inj he2 hst

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: consistent
public section

/-! # A rescale load reads PV MMA `6 + p` of the previous block

A rescale load of warpgroup 0 at block `r ≥ 1` (columns below `256`, chunk `c`) has polled
`qkDone` for the commit of block `r` (`qk_commit_poll`), before which the MMA lane issued the PV
MMAs of block `r - 1`: its PV MMA `6 + p` (`p = column / 128`, the D column) is done before the
load (`ld_second`). The source of a load register is the latest write ordered before the load
(`ReadSource`): not an earlier PV MMA of that D column (`pv_writeBefore`), not a later one (its
polls of `soReady` make the load's wait precede it, `ld_first`), not a store of an earlier block
(done before the PV MMA by `pvStore_blk`) and not a store of block `r` or later (after the load of
its chunk, `wg0_rld_before_rst`, or of another chunk's cells). So it is that PV MMA
(`ld_pin_rs`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem ru_after {r t : Nat} (h : r < t) : r / 2 + 1 ≤ ringUses 2 (r % 2) t := by
  unfold ringUses; omega

private theorem ru_eq {x y : Nat} (h : ∀ b : Fin 2, ringUses 2 b.val x = ringUses 2 b.val y) :
    x = y := by
  have h0 := h 0
  have h1 := h 1
  unfold ringUses at h0 h1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **The pin of a rescale load**: the source of a register of a rescale load of block `r ≥ 1`
(chunk `c`) is the lane's PV MMA `6 + p` of block `r - 1`, `p` the D column of the cell, done. -/
theorem ld_pin_rs (hG : SyncGuarded L kernel X)
    {h k a j r : Nat} {c : Fin 4} {vals : List Value} {sh : TcShape} {src : EvId}
    {cell : TcMma.Cell}
    (he : X.get (h, k) = some ⟨[716, 817, 918, 1019].getD c.val 0, .tc (.ld a vals sh)⟩)
    (hj : j < vals.length) (hcell : cell = tcDataCell L h sh a j) (h1r : 1 ≤ r)
    (hr : ∀ b : Fin 2, okPolls (mbarLoc L (h / L.block) (.qkDone b)) ((X.tr h).take k) =
        ringUses 2 b.val (r + 1) ∧ arrivals (mbarLoc L (h / L.block) (.soReady b))
        ((X.tr h).take k) = ringUses 2 b.val r)
    (hs : TcMma.ReadSource L X .ld src (h, k) cell) :
    ∃ i sx mask, src = (mmaLane L X (h / L.block), i) ∧
      X.get src = some ⟨TmemRow.pvPc (6 + cell.column / 128), .tc (.mma (128 * (cell.column / 128))
        sx true mask)⟩ ∧
      mmaIssues ((X.tr (mmaLane L X (h / L.block))).take i) =
        24 * (r - 1) + 16 + (6 + cell.column / 128) ∧
      X.async.mmaDone src = true ∧ X.MmaCell src cell := by
  obtain ⟨hat', hsh, ha', -⟩ := ld_class hp hX hFw he
  subst hsh
  obtain ⟨hca, -⟩ := wg0_rld_addr hp hX hFw hat'.1 he
  have hT := tmem_rows hp hX hFw
  obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat'.1 ha' (j := j)
  rw [← hcell] at hcta hlane hcol
  have hlen := ldLen hp hX he rfl
  have hc4 := c.isLt
  have hcol256 : cell.column < 256 := by omega
  have hl128 : cell.lane < 128 := by
    have hw4 := hat'.1
    unfold MbarRow.warp at hw4
    rw [tidOf_x_eq hp h] at hw4
    omega
  have hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.qkDone (slot2 r)))
      ((X.tr h).take k) := by
    rw [(hr (slot2 r)).1]
    simp only [slot2]
    unfold ringUses
    omega
  obtain ⟨ic, pcc, sp, hcom, hmb, hcnt, hrb, hn, -⟩ :=
    qk_commit_poll hp hX hFw hR hI hB hat'.1 hpol
  obtain ⟨hcy, -⟩ := mma_qkBlock hp hX hFw hcom hmb
  obtain ⟨p, hpe, hp2⟩ : ∃ p, p = cell.column / 128 ∧ p < 2 := ⟨_, rfl, by omega⟩
  -- PV MMA `6 + p` of block `r - 1`
  obtain ⟨xM, hxi, pcx, dcx, sx, accx, maskx, hM0, hpc1, hpc2, hxc⟩ :=
    mma_with_count (X := X) (g := mmaLane L X (h / L.block)) (i := ic)
      (c := 24 * (r - 1) + 22 + p) (by omega)
  obtain ⟨r', k', hk', hiss, hcases⟩ := mma_slot_pc hp hX hFw hM0 ⟨by omega, by omega⟩
  obtain ⟨hkk, hpcM, hdM⟩ : k' = 22 + p ∧ TmemRow.pvPc (6 + p) = pcx ∧ dcx = 128 * p := by
    rcases hcases with ⟨h1, -⟩ | ⟨h1, h2, h3, h4⟩
    · omega
    · refine ⟨by omega, ?_, ?_⟩
      · rw [← h3]; congr 1; omega
      · rw [h4]; omega
  subst hpcM hdM
  have hM : X.get (mmaLane L X (h / L.block), xM) =
      some ⟨TmemRow.pvPc (6 + p), .tc (.mma (128 * p) sx accx maskx)⟩ := hM0
  have hmono : ((X.tr (mmaLane L X (h / L.block))).take xM).countP
      (V5.Domain.commitsTo (mbarLoc L (h / L.block) (.qkDone (slot2 r)))) ≤ r / 2 :=
    hcnt ▸ V5.Core.countP_take_mono _ _ hxi.le
  have hdoneM : TcMma.DoneBefore L X (mmaLane L X (h / L.block), xM) (h, k) :=
    ld_second hp hX hFw hR hI hB hM he hat' rfl hcy.symm hmono hpol
  have hMw : TcMma.TmemWrite L X (mmaLane L X (h / L.block), xM) cell :=
    pv_write_of hp hX hFw hp2 hM (hcta.trans hcy) hl128 (by omega) (by omega)
  have hsk := ld_src_kind hp hX hFw ⟨_, he⟩ hj hcell hs
  obtain ⟨-, hsw, hWB, hlat, -⟩ := TcMma.readSource_ld.mp hs
  obtain ⟨gs, is⟩ := src
  obtain ⟨hcw, hcls⟩ := writer_cases hp hX hT hsw
  have hxc2 : gs / L.block = h / L.block := hcw.symm.trans hcta
  have hpR : 1853 ≤ TmemRow.pvPc (6 + p) ∧ TmemRow.pvPc (6 + p) ≤ 2160 := by
    simp only [TmemRow.pvPc]
    split <;> omega
  rcases hcls with ⟨k1, -, h1, -⟩ | ⟨b2, ⟨pc2, s2, a2, he2, hon2, hops2⟩, hb2, hb2m, h2l, h2h⟩ |
    ⟨k1, -, h1, -⟩ | ⟨⟨pcy, ay, vy, hy, -⟩, hy1, hy2⟩
  · omega
  · -- the source is a PV MMA of the lane
    have hb2eq : b2 = 128 * p := by omega
    subst hb2eq
    obtain ⟨hg, hm, hdone⟩ := ld_pv_src hp hX hFw hsk he2 hon2 hxc2
    subst hg
    obtain ⟨d, k2, hk2, hpcS, hbbS, hissS, hacc, -, -, -, hplS, -⟩ :=
      mma_pvAt hp hX hFw he2 hon2.1 (by omega)
    have hiseq : is = xM := by
      rcases Nat.lt_trichotomy is xM with hlt | heq | hgt
      · exfalso
        have hB1 := pv_writeBefore hp hX hT he2 hM hp2 hlt
        rcases hlat _ hMw with h1 | h1 | h1 | ⟨-, -, -, a2', v2', s2', pc2', hst⟩
        · exact absurd (congrArg Prod.snd h1) (by simp only; omega)
        · exact TcMma.tcStep_asymm hX hG hB1.tcStep h1.tcStep
        · exact TcMma.tcStep_asymm hX hG hdoneM.tcStep h1.tcStep
        · cases get_tc_inj hM hst
      · exact heq
      · exfalso
        have hlt := mmaIssues_lt hM hpR hgt
        have hrd : r ≤ d := by omega
        rw [hxc2] at hplS
        have hwait := ld_first hp hX hFw hR hI hB he hat' rfl hxc2
          (List.getElem?_eq_some_iff.mp he2).1
          (by rw [(hplS (slot2 r))]; exact ru_after (by omega))
          (by rw [(hr (slot2 r)).2]; simp only [slot2]; unfold ringUses; omega)
        exact TcMma.tcStep_asymm hX hG hWB.tcStep hwait.tcStep
    subst hiseq
    have hk26 : k2 = 6 + p := by omega
    subst hk26
    have ha2 : a2 = true := hacc.mpr (.inl (by omega))
    subst ha2 hpcS
    exact ⟨is, s2, _, rfl, by rw [← hpe]; exact he2, by rw [hxc, hpe]; omega, hdone, hm⟩
  · omega
  · -- the source is a rescale store
    exfalso
    have hgs : h = gs := by
      simp only at hy2
      rw [hp.block] at hxc2
      omega
    subst hgs
    obtain ⟨c', hpc', hay, hsh', hvl⟩ := wg0_rst_addr hp hX hFw hat'.1 hy
    have hcxy : (mmaLane L X (h / L.block), xM).1 / L.block = (h, is).1 / L.block := hcy.symm
    obtain ⟨d1, r1, hp1, hq1, h1 | h1⟩ := pvStore_blk hp hX hFw hR hI hB hT hM (by omega) hy hcxy
    · rcases hlat _ hMw with h2 | h2 | h2 | ⟨-, -, -, a3, v3, s3, pc3, hst⟩
      · simp only [Prod.mk.injEq] at h2
        obtain ⟨h21, h22⟩ := h2
        rw [h21, h22] at hM
        rw [hM] at hy
        simp at hy
      · exact TcMma.tcStep_asymm hX hG h2.tcStep h1.2.tcStep
      · exact TcMma.tcStep_asymm hX hG hdoneM.tcStep h2.tcStep
      · cases get_tc_inj hM hst
    · obtain ⟨kM, hkM, hpcM, -, -, honM, -⟩ := pv_pc hT hX hM (by omega)
      obtain ⟨d2, k2, hk2, -, -, hissM, -, -, -, -, hplM, -⟩ :=
        mma_pvAt hp hX hFw hM honM.1 (by omega)
      have hd12 : d1 + 1 = d2 + 1 := ru_eq fun b => by
        have := (hp1 b).symm.trans (hplM b)
        simpa only [V5.ringUses, ringUses] using this
      have hd2 : d2 = r - 1 := by omega
      obtain ⟨hat'', hstB⟩ : MbarRow.Wg0At L h pcy ∧ ∃ r2, ∀ b : Fin 2,
          okPolls (mbarLoc L (h / L.block) (.qkDone b)) ((X.tr h).take is) =
            ringUses 2 b.val (r2 + 1) ∧ arrivals (mbarLoc L (h / L.block) (.soReady b))
            ((X.tr h).take is) = ringUses 2 b.val r2 := by
        have hr4 : 103 ≤ pcy ∧ pcy < 1842 := by
          rw [hpc']; fin_cases c' <;> decide
        have hat3 : MbarRow.Wg0At L h pcy := ⟨hat'.1, hr4.1, hr4.2⟩
        exact ⟨hat3, wg0_stBlock hp hX hFw hy hat3⟩
      obtain ⟨r2, hr2⟩ := hstB
      have hr21' : r2 + 1 = r1 + 1 := ru_eq fun b => by
        have := (hr2 b).1.symm.trans (hq1 b)
        simpa using this
      have hr21 : r2 = r1 := by omega
      have hr1 : r ≤ r1 := by omega
      rcases Nat.lt_trichotomy is k with hlt | heq | hgt
      · -- the store is before the load
        have hmon : ∀ b : Fin 2, okPolls (mbarLoc L (h / L.block) (.qkDone b)) ((X.tr h).take is) ≤
            okPolls (mbarLoc L (h / L.block) (.qkDone b)) ((X.tr h).take k) := fun b =>
          V5.Core.countP_take_mono _ _ hlt.le
        have hrr : r1 = r := by
          have h3 := hmon (slot2 r1)
          rw [(hr2 _).1, (hr _).1, hr21] at h3
          simp only [slot2] at h3
          unfold ringUses at h3
          omega
        have hjj : j < 64 := by omega
        rcases hsk with hm' | ⟨a', vals', sh', jj, ⟨pcs, hst⟩, hjj', hcell'⟩
        · obtain ⟨⟨d0, s0, a0, m0, row, col, ⟨pc0, h0⟩, -⟩, -⟩ := hm'
          rw [hy] at h0
          simp at h0
        · have hinj := get_tc_inj hst hy
          simp only [TcKind.st.injEq] at hinj
          obtain ⟨rfl, rfl, rfl⟩ := hinj
          rw [hay] at hcell'
          obtain ⟨-, -, hc2⟩ := stCell hp hat'.1 c'.isLt (j := jj)
          rw [← hcell'] at hc2
          have hcc : c' = c := Fin.ext (by omega)
          subst hcc
          have hord := wg0_rld_before_rst hp hX hFw hat'.1 he (by rw [← hpc']; exact hy)
            (fun b => by rw [(hr b).2, (hr2 b).2, hr21, hrr])
          omega
      · exact hs.1 (by subst heq; rfl)
      · have hbc := TcMma.baseCausality_of_tc_po (L := L) (f := (h, is)) he rfl hgt
          (len_of_get (X := X) hy)
        exact TcMma.tcStep_acyclic hX hG _ (hWB.tcStep.tail (Or.inl hbc))

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: consistent
public section

/-! # The accumulator source of PV MMA `0` and `1` of a block `d ≥ 1`

PV MMA `k < 2` of block `d ≥ 1` accumulates the cell that PV MMA `6 + k` of block `d - 1` wrote
(`d` is the block's number of issues), unless the warpgroup's rescale arm wrote it in between:
the latest write ordered before the read is that MMA, or the rescale store of block `d` of the
lane of the cell (`acc_source_pv0`). A store of an earlier block is done before PV MMA `6 + k`
of block `d - 1` (`pvStore_blk`), a store of a later block is after the read. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem pvPc_inj0 {k k' : Nat} (h : TmemRow.pvPc k = TmemRow.pvPc k') : k = k' := by
  simp only [TmemRow.pvPc] at h
  split_ifs at h <;> omega

private theorem ru_eq0 {x y : Nat} (h : ∀ b : Fin 2, ringUses 2 b.val x = ringUses 2 b.val y) :
    x = y := by
  have h0 := h 0
  have h1 := h 1
  unfold ringUses at h0 h1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  omega

theorem cell_eq {z cell : TcMma.Cell} (h1 : z.cta = cell.cta) (h2 : z.lane = cell.lane)
    (h3 : z.column = cell.column) : cell = z := by
  obtain ⟨z1, z2, z3⟩ := z
  obtain ⟨y1, y2, y3⟩ := cell
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- **A cell written by a PV MMA with D column `128 k` is in its half of the columns.** -/
theorem pv_cell_col (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmemRows P L X) {g i k : Nat} {s : TcMma.OperandSpec} {a : Bool} {mask : List Nat}
    {cell : TcMma.Cell}
    (he : X.get (g, i) = some ⟨TmemRow.pvPc k, .tc (.mma (128 * k) s a mask)⟩)
    (hw : TcMma.TmemWrite L X (g, i) cell) :
    cell.cta = g / L.block ∧ 128 * k ≤ cell.column ∧ cell.column < 128 * k + 128 := by
  obtain ⟨hcta, hcl⟩ := writer_cases hp hX hT hw
  refine ⟨hcta, ?_⟩
  rcases hcl with h | ⟨b0, hpv, hb0, hb1, h1, h2⟩ | h | h
  · obtain ⟨k1, ⟨pc1, s1, hk1, he1, -⟩, -, -⟩ := h
    rw [he] at he1
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he1
    omega
  · obtain ⟨pc1, s1, a1, he1, -⟩ := hpv
    rw [he] at he1
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he1
    have h3 : b0 = 128 * k := he1.2.1.symm
    rw [h3] at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨k1, ⟨pc1, c1, hk1, he1, -⟩, -, -⟩ := h
    rw [he] at he1
    cases he1
  · obtain ⟨⟨pc1, a1, v1, he1, -⟩, -, -⟩ := h
    rw [he] at he1
    cases he1

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hPS : PvStoreOrder L X)
  (hG : SyncGuarded L kernel X) (ht : Tmem.One.Tmem1Facts L X 0)
  (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
include hp hX hFw hR hI hB hT hO hPS hG ht hmd

omit hPS ht hmd in
/-- **The accumulator source of PV MMA `k < 2` of a block `d ≥ 1`** (any source of the read). -/
theorem acc_source_pv0 {g i k : Nat} {s : TcMma.OperandSpec}
    {mask : List Nat} {cell : TcMma.Cell} {src : EvId}
    (he : X.get (g, i) = some ⟨TmemRow.pvPc k, .tc (.mma (128 * k) s true mask)⟩) (hk : k < 2)
    (hr : X.MmaReadCell (g, i) cell) (hsrc : TcMma.ReadSource L X .acc src (g, i) cell) :
    ∃ d, 1 ≤ d ∧ mmaIssues ((X.tr g).take i) = 24 * d + 16 + k ∧
        ((∃ j s' m', src = (g, j) ∧ X.get src = some ⟨TmemRow.pvPc (6 + k),
            .tc (.mma (128 * k) s' true m')⟩ ∧
          mmaIssues ((X.tr g).take j) = 24 * (d - 1) + 16 + (6 + k) ∧ X.MmaCell src cell) ∨
        (∃ (h is a c : Nat) (vals : List Value), src = (h, is) ∧ h / L.block = cell.cta ∧
          h % 384 = cell.lane ∧ warp L h < 4 ∧ c < 4 ∧
          X.get src = some ⟨[814, 915, 1016, 1117].getD c 0, .tc (.st a vals .s32x32b)⟩ ∧
          a = 64 * c ∧ vals.length = 64 ∧ cell.column / 64 = c ∧
          (∀ b : Fin 2, arrivals (mbarLoc L (h / L.block) (.soReady b)) ((X.tr h).take is) =
            ringUses 2 b.val d) ∧
          ∀ b : Fin 2, okPolls (mbarLoc L (h / L.block) (.qkDone b)) ((X.tr h).take is) =
            ringUses 2 b.val (d + 1))) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨kr, hkr, hpcr, hdr, -, honr, hopsr⟩ := pv_pc hT hX he (by omega)
  obtain ⟨d, kk, -, hpcA, hbbA, hiss, hacc, -, -, -, hplE, -⟩ :=
    mma_pvAt hp hX hFw he honr.1 (by omega)
  have hkk : k = kk := pvPc_inj0 hpcA
  subst hkk
  have hd1 : 1 ≤ d := by
    rcases hacc.mp rfl with h2 | h2
    · omega
    · exact h2
  refine ⟨d, hd1, hiss, ?_⟩
  have hwr := acc_write hX hT hr
  -- PV MMA `6 + k` of block `d - 1`
  obtain ⟨xM, hxi, pcx, dcx, sx, accx, maskx, hM0, hpx1, hpx2, hxc⟩ :=
    mma_with_count (X := X) (g := g) (i := i) (c := 24 * (d - 1) + 22 + k) (by omega)
  obtain ⟨r', k', hk', hiss', hcases⟩ := mma_slot_pc hp hX hFw hM0 ⟨by omega, by omega⟩
  obtain ⟨hkk, hpcM, hdM⟩ : k' = 22 + k ∧ TmemRow.pvPc (6 + k) = pcx ∧ dcx = 128 * k := by
    rcases hcases with ⟨h1, -⟩ | ⟨h1, h2, h3, h4⟩
    · omega
    · refine ⟨by omega, ?_, ?_⟩
      · rw [← h3]; congr 1; omega
      · rw [h4]; omega
  subst hpcM hdM
  have hM : X.get (g, xM) = some ⟨TmemRow.pvPc (6 + k), .tc (.mma (128 * k) sx accx maskx)⟩ := hM0
  obtain ⟨kM0, hkM0, hpcM0, hdM0, -, honM, hopsM⟩ := pv_pc hT hX hM (by omega)
  obtain ⟨dM, kM, -, hpcMA, hbbMA, hissM, haccM, -, -, -, hplM, -⟩ :=
    mma_pvAt hp hX hFw hM honM.1 (by omega)
  have hkM : 6 + k = kM := pvPc_inj0 hpcMA
  subst hkM
  have haccx : accx = true := haccM.mpr (.inl (by omega))
  subst haccx
  have hdM1 : dM = d - 1 := by omega
  have hmr : X.MmaCell (g, i) cell := by
    rcases hwr with h | ⟨a, vals, sh, j, ⟨pc, hst⟩, -⟩ | ⟨c, cta, index, lane, ⟨pc, hcg⟩, -⟩ |
      ⟨sp, ⟨pc, hsh⟩, -⟩
    · exact h
    · cases get_tc_inj he hst
    · cases get_tc_inj he hcg
    · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift hsh sp)
  have hmM : X.MmaCell (g, xM) cell := pv_cell_shared hp hX hT he hM hk hmr
  have hMw : TcMma.TmemWrite L X (g, xM) cell := .inl hmM
  have hBM : TcMma.WriteBefore L X (g, xM) (g, i) := pv_writeBefore hp hX hT hM he hk hxi
  obtain ⟨-, hsw, hWB, hlat, -⟩ := TcMma.readSource_acc.mp hsrc
  obtain ⟨hctaI, hcol1, hcol2⟩ := pv_cell_col hp hX hT he hwr
  have hcol : 128 * k ≤ cell.column ∧ cell.column < 128 * k + 128 := ⟨hcol1, hcol2⟩
  have hpR : 1853 ≤ TmemRow.pvPc (6 + k) ∧ TmemRow.pvPc (6 + k) ≤ 2160 := by
    simp only [TmemRow.pvPc]
    split <;> omega
  obtain ⟨g2, i2⟩ := src
  obtain ⟨hctaS, hclS⟩ := writer_cases hp hX hT hsw
  rcases hclS with ⟨k1, -, h1, -⟩ | ⟨b2, ⟨pc2, s2, a2, he2, hon2, hops2⟩, hb2, hb2m, h2l, h2h⟩ |
    ⟨k1, -, h1, -⟩ | ⟨⟨pcy, ay, vy, hy, hwy⟩, hy1, hy2⟩
  · omega
  · -- the source is a PV MMA of the lane
    have hb2eq : b2 = 128 * k := by omega
    subst hb2eq
    have hm : X.MmaCell (g2, i2) cell := by
      rcases hsw with hm | ⟨a3, vals, sh3, jj, ⟨pcs, hst⟩, -, -⟩ | hcp | ⟨sp, ⟨pc', hsh⟩, -⟩
      · exact hm
      · cases get_tc_inj he2 hst
      · obtain ⟨c, cta, index, lane, ⟨pcc, hcg⟩, -⟩ := id hcp
        cases get_tc_inj he2 hcg
      · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift hsh sp)
    obtain ⟨hsg, hlt⟩ := acc_mma_prev hp hX hT hO hG hr hsrc hm
    simp only at hsg hlt
    subst hsg
    obtain ⟨d2, kk2, hkk8, hpc2, hbb2, hiss2, -, -, -, -, -, -⟩ :=
      mma_pvAt hp hX hFw he2 hon2.1 (by omega)
    have hk2r : TmemRow.pvPc kk2 = pc2 := hpc2.symm
    have hlt2 := mmaIssues_lt he2 (by rw [← hk2r]; simp only [TmemRow.pvPc]; split <;> omega) hlt
    have hij : i2 = xM := by
      rcases Nat.lt_trichotomy i2 xM with hlt3 | heq | hgt
      · exfalso
        have hB1 := pv_writeBefore hp hX hT he2 hM hk hlt3
        rcases hlat (g2, xM) hMw with h1 | h1 | h1 | h1
        · exact absurd (congrArg Prod.snd h1) (by simp only; omega)
        · exact absurd (congrArg Prod.snd h1) (by simp only; omega)
        · exact TcMma.tcStep_acyclic hX hG _ (h1.tcStep.trans hB1.tcStep)
        · exact TcMma.tcStep_acyclic hX hG _ (h1.tcStep.trans hBM.tcStep)
      · exact heq
      · exfalso
        have hlt4 := mmaIssues_lt hM hpR hgt
        omega
    subst hij
    left
    exact ⟨i2, sx, maskx, rfl, hM, by omega, hm⟩
  · omega
  · -- the source is a rescale store
    right
    have hgh : g2 / L.block = g / L.block := hctaS.symm.trans hctaI
    simp only at hy2
    obtain ⟨c, hpc', hay, -, hvl⟩ := wg0_rst_addr hp hX hFw hwy hy
    have hcolc : cell.column / 64 = c := by
      rcases hsw with ⟨⟨d0, s0, a0, m0, row, col, ⟨pc0, h0⟩, -⟩⟩ |
        ⟨a3, vals3, sh3, jj, ⟨pcs, hst⟩, hjj, hcell3⟩ | hcp | ⟨sp, ⟨pc', hsh⟩, -⟩
      · rw [hy] at h0
        simp at h0
      · have hinj := get_tc_inj hst hy
        simp only [TcKind.st.injEq] at hinj
        obtain ⟨rfl, rfl, rfl⟩ := hinj
        rw [hay] at hcell3
        obtain ⟨-, -, hc2⟩ := stCell hp hwy c.isLt (j := jj)
        rw [← hcell3] at hc2
        omega
      · obtain ⟨c', cta, index, lane, ⟨pcc, hcg⟩, -⟩ := id hcp
        cases get_tc_inj hy hcg
      · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift hsh sp)
    have hcxy : (g, xM).1 / L.block = (g2, i2).1 / L.block := hgh.symm
    have hcey : (g, i).1 / L.block = (g2, i2).1 / L.block := hgh.symm
    obtain ⟨dA, rA, hpA, hqA, hA⟩ := pvStore_blk hp hX hFw hR hI hB hT hM (by omega) hy hcxy
    obtain ⟨dB, rB, hpB, hqB, hB'⟩ := pvStore_blk hp hX hFw hR hI hB hT he (by omega) hy hcey
    have hdA : dA + 1 = dM + 1 := ru_eq0 fun b => by
      have := (hpA b).symm.trans (hplM b)
      simpa only [V5.ringUses, ringUses] using this
    have hdB : dB + 1 = d + 1 := ru_eq0 fun b => by
      have := (hpB b).symm.trans (hplE b)
      simpa only [V5.ringUses, ringUses] using this
    have hrAB : rA + 1 = rB + 1 := ru_eq0 fun b => by
      have := (hqA b).symm.trans (hqB b)
      simpa using this
    have hrd : rA = d := by
      rcases hA with hA | hA
      · exfalso
        rcases hlat (g, xM) hMw with h2 | h2 | h2 | h2
        · obtain ⟨h21, h22⟩ := Prod.mk.inj h2
          rw [h21, h22] at hM
          rw [hM] at hy
          simp at hy
        · exact absurd (congrArg Prod.snd h2) (by simp only; omega)
        · exact TcMma.tcStep_asymm hX hG h2.tcStep hA.2.tcStep
        · exact TcMma.tcStep_acyclic hX hG _ (h2.tcStep.trans hBM.tcStep)
      · rcases hB' with hB' | hB'
        · omega
        · exact absurd (hB'.2.tcStep) (fun h3 => TcMma.tcStep_asymm hX hG h3 hWB.tcStep)
    have hr4 : 103 ≤ pcy ∧ pcy < 1842 := by
      rw [hpc']; fin_cases c <;> decide
    have hat3 : MbarRow.Wg0At L g2 pcy := ⟨hwy, hr4.1, hr4.2⟩
    obtain ⟨r2, hr2⟩ := wg0_stBlock hp hX hFw hy hat3
    have hr2A : r2 + 1 = rA + 1 := ru_eq0 fun b => by
      have := (hr2 b).1.symm.trans (hqA b)
      simpa using this
    refine ⟨g2, i2, ay, c, vy, rfl, hctaS.symm, hy2.symm, hwy, c.isLt, hpc' ▸ hy, hay, hvl, hcolc,
      fun b => ?_, fun b => ?_⟩
    · rw [(hr2 b).2]
      congr 1
      omega
    · have := hqA b
      rw [hrd] at this
      exact this

omit hO hPS ht hmd in
/-- **When the source is the MMA, the arm of the block was skipped**: the lane `h` of the cell has
its arrival at the end of block `d` (`ia`), and its vote 18 events before it is false. -/
theorem pv0_mma_noarm (hnu : ¬ HasUb X) {g i j k d h ia tx cnt : Nat} {l : Loc} {rel : Bool}
    {sc : MbarScope} {s s' : TcMma.OperandSpec} {mask m' : List Nat} {cell : TcMma.Cell}
    (he : X.get (g, i) = some ⟨TmemRow.pvPc k, .tc (.mma (128 * k) s true mask)⟩) (hk : k < 2)
    (hr : X.MmaReadCell (g, i) cell) (hd1 : 1 ≤ d)
    (hiss : mmaIssues ((X.tr g).take i) = 24 * d + 16 + k)
    (hs : TcMma.ReadSource L X .acc (g, j) (g, i) cell)
    (hM : X.get (g, j) = some ⟨TmemRow.pvPc (6 + k), .tc (.mma (128 * k) s' true m')⟩)
    (hissM : mmaIssues ((X.tr g).take j) = 24 * (d - 1) + 16 + (6 + k))
    (hh : h / L.block = cell.cta) (hl : h % 384 = cell.lane)
    (hw : warp L h < 4)
    (hia : X.get (h, ia) = some ⟨1122, .arrive l tx cnt rel sc⟩)
    (harr : ∀ b : Fin 2, arrivals (mbarLoc L (h / L.block) (.soReady b)) ((X.tr h).take ia) =
      ringUses 2 b.val d) :
    ∃ q mm a, 18 ≤ ia ∧ X.get (h, ia - 18) = some ⟨578, .voteMode q mm a false⟩ ∧
      ∀ l', arrivals l' ((X.tr h).take (ia - 18)) = arrivals l' ((X.tr h).take ia) := by
  obtain ⟨r, harr', hcase⟩ := wg0_arm hp hX hFw hnu hw hia
  have hrd : d = r := (ru_eq0 fun b => (harr' b).symm.trans (harr b)).symm
  subst hrd
  rcases hcase with ⟨h18, q, mm, a, res, hv, hres, hAr⟩ | ⟨h36, h1r, -, hst⟩
  · refine ⟨q, mm, a, h18, ?_, hAr⟩
    rcases hres with h0 | h0
    · omega
    · rw [← h0]; exact hv
  · exfalso
    have hwr := acc_write hX hT hr
    obtain ⟨hctaI, hcol1, hcol2⟩ := pv_cell_col hp hX hT he hwr
    have hcol : 128 * k ≤ cell.column ∧ cell.column < 128 * k + 128 := ⟨hcol1, hcol2⟩
    have hc4 : cell.column / 64 < 4 := by omega
    obtain ⟨a, vals, sh, hyc, harry⟩ := hst ⟨cell.column / 64, hc4⟩
    obtain ⟨c2, hpc2, ha2, hsh2, hvl2⟩ := wg0_rst_addr hp hX hFw hw hyc
    subst hsh2
    have hcinj : ∀ c c' : Fin 4, [814, 915, 1016, 1117].getD c.val 0 =
        [814, 915, 1016, 1117].getD c'.val 0 → c = c' := by decide
    have hcc : c2 = ⟨cell.column / 64, hc4⟩ := (hcinj _ _ hpc2.symm)
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = cell.column % 64 := ⟨_, rfl⟩
    have hc2v : c2.val = cell.column / 64 := by rw [hcc]
    obtain ⟨hcta2, hlane2, hcol2⟩ := stCell hp hw c2.isLt (j := jj)
    have hcell : cell = tcDataCell L h .s32x32b (64 * c2.val) jj := cell_eq (hcta2.trans hh)
      (hlane2.trans hl) (by omega)
    have hjl : jj < vals.length := by omega
    have hWy : TcMma.TmemWrite L X (h, ia - 16 + 4 * (cell.column / 64)) cell :=
      .inr (.inl ⟨a, vals, .s32x32b, jj, ⟨_, hyc⟩, hjl, by rw [ha2]; exact hcell⟩)
    have hr4 : 103 ≤ [814, 915, 1016, 1117].getD c2.val 0 ∧
        [814, 915, 1016, 1117].getD c2.val 0 < 1842 := by
      fin_cases c2 <;> decide
    have hat3 : MbarRow.Wg0At L h
        ([814, 915, 1016, 1117].getD (↑(⟨cell.column / 64, hc4⟩ : Fin 4)) 0) :=
      ⟨hw, by rw [hpc2]; exact hr4⟩
    obtain ⟨r2, hr2⟩ := wg0_stBlock hp hX hFw hyc hat3
    have hr2d : r2 = d := ru_eq0 fun b => (hr2 b).2.symm.trans ((harry _).trans (harr b))
    have hgh : g / L.block = h / L.block := hctaI.symm.trans hh.symm
    have hcxy : (g, j).1 / L.block = (h, ia - 16 + 4 * (cell.column / 64)).1 / L.block := hgh
    have hcey : (g, i).1 / L.block = (h, ia - 16 + 4 * (cell.column / 64)).1 / L.block := hgh
    obtain ⟨kr, -, -, -, -, honr, -⟩ := pv_pc hT hX he (by omega)
    obtain ⟨dE, kE, -, hpcE, -, hissE, -, -, -, -, hplE, -⟩ :=
      mma_pvAt hp hX hFw he honr.1 (by omega)
    have hkE : k = kE := pvPc_inj0 hpcE
    subst hkE
    obtain ⟨kM0, -, -, -, -, honM, -⟩ := pv_pc hT hX hM (by omega)
    obtain ⟨dM, kM, -, hpcMA, -, hissMA, -, -, -, -, hplM, -⟩ :=
      mma_pvAt hp hX hFw hM honM.1 (by omega)
    have hkM : 6 + k = kM := pvPc_inj0 hpcMA
    subst hkM
    obtain ⟨dB, rB, hpB, hqB, hB'⟩ := pvStore_blk hp hX hFw hR hI hB hT he (by omega) hyc hcey
    obtain ⟨dA, rA, hpA, hqA, hA⟩ := pvStore_blk hp hX hFw hR hI hB hT hM (by omega) hyc hcxy
    have hdB : dB + 1 = dE + 1 := ru_eq0 fun b => by
      have := (hpB b).symm.trans (hplE b)
      simpa only [V5.ringUses, ringUses] using this
    have hdA : dA + 1 = dM + 1 := ru_eq0 fun b => by
      have := (hpA b).symm.trans (hplM b)
      simpa only [V5.ringUses, ringUses] using this
    have hrB : rB + 1 = r2 + 1 := ru_eq0 fun b => by
      have := (hqB b).symm.trans (hr2 b).1
      simpa using this
    have hrA : rA + 1 = r2 + 1 := ru_eq0 fun b => by
      have := (hqA b).symm.trans (hr2 b).1
      simpa using this
    obtain ⟨-, -, hWB, hlat, -⟩ := TcMma.readSource_acc.mp hs
    have hSD : TcMma.StoreDoneBefore L X (h, ia - 16 + 4 * (cell.column / 64)) (g, i) := by
      rcases hB' with hB' | hB'
      · exact hB'.2
      · omega
    have hDM : TcMma.DoneBefore L X (g, j) (h, ia - 16 + 4 * (cell.column / 64)) := by
      rcases hA with hA | hA
      · omega
      · exact hA.2
    rcases hlat _ hWy with h2 | h2 | h2 | h2
    · obtain ⟨h21, h22⟩ := Prod.mk.inj h2
      rw [h21, h22] at hyc
      rw [hM] at hyc
      simp at hyc
    · obtain ⟨h21, h22⟩ := Prod.mk.inj h2
      rw [h21, h22] at hyc
      rw [he] at hyc
      simp at hyc
    · exact TcMma.tcStep_asymm hX hG h2.tcStep hDM.tcStep
    · exact TcMma.tcStep_asymm hX hG hSD.tcStep h2.tcStep

end
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: consistent
public section

/-! # The PV chain of a block: the result of PV MMA `k` is the base plus the products of its slices

PV MMA `k` (D at `128 (k % 2)`) of a block accumulates, at a cell, the result of PV MMA `k - 2` of
the same block (`acc_source_pv`); PV MMA `k % 2` starts from the base, `0` (no accumulation) or
the number its accumulator source's word reads as (a store of the previous block's rescale, or an
MMA result). With the value of one result (`mma_result_sum`), by induction on `k / 2`, `PvChain`:
the result at a cell is the single-precision number `base + Σ_{m ≤ k / 2} Σ_{t < 16} x_m t y_m t`,
the terms the decoded operand elements of PV MMAs `k % 2, k % 2 + 2 … k` of one block. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

/-- **One term of the chain**: PV MMA `k` at event `(g, j)` has the operand snapshot `ops`, the
cell is its output `(row, col)`, and `a` is the sum of the sixteen products of the decoded
elements of its A row and its B column. -/
@[expose]
def PvTerm (X : Execution) (g j k : Nat) (cell : TcMma.Cell) (a : ℝ) : Prop :=
  ∃ (s : TcMma.OperandSpec) (acc : Bool) (ops : AsyncCopy.MmaOperands) (row col : Nat)
    (x y : Nat → ℝ),
    X.get (g, j) = some ⟨TmemRow.pvPc k, .tc (.mma (128 * (k % 2)) s acc [0, 0, 0, 0])⟩ ∧
    X.async.mmaOperands (g, j) = some ops ∧
    TcMma.writeCell s (128 * (k % 2)) [0, 0, 0, 0] row col = some cell ∧
    (∀ t < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a
      (TcMma.operandRow s.descriptor row col) t = .ok (x t)) ∧
    (∀ t < 16, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b col t = .ok (y t)) ∧
    a = ∑ t ∈ Finset.range 16, x t * y t

/-- **The base of a chain**: PV MMA `p` at event `(g, j)` overwrites (base `0`) or accumulates the
number the word of its accumulator source reads as. -/
@[expose]
def PvBase (L : Launch) (X : Execution) (g j p : Nat) (cell : TcMma.Cell) (base : ℝ) : Prop :=
  ∃ (s : TcMma.OperandSpec) (acc : Bool) (mask : List Nat),
    X.get (g, j) = some ⟨TmemRow.pvPc p, .tc (.mma (128 * (p % 2)) s acc mask)⟩ ∧
    ((acc = false ∧ base = 0) ∨ (acc = true ∧ ∃ src old,
      TcMma.ReadSource L X .acc src (g, j) cell ∧
        (TcMma.Result L Assumptions.all X src cell old ∨ TcMma.StoreValue L X src cell old) ∧
        valFloat .f32 old = .ok base))

/-- **The chain of a result**: the events `j 0 < … < j (k / 2) = i` of the lane (the MMA issues
`24 r + 16 + k % 2 + 2 m` of one block `r`), their terms `a m` and the base. -/
@[expose]
def PvChain (L : Launch) (X : Execution) (g i k : Nat) (cell : TcMma.Cell) (v : Value) : Prop :=
  ∃ (j : Nat → Nat) (a : Nat → ℝ) (base : ℝ), j (k / 2) = i ∧
    PvBase L X g (j 0) (k % 2) cell base ∧
    (∀ m ≤ k / 2, PvTerm X g (j m) (k % 2 + 2 * m) cell (a m)) ∧
    (∀ m < k / 2, j m < j (m + 1)) ∧
    (∃ r, ∀ m ≤ k / 2, mmaIssues ((X.tr g).take (j m)) = 24 * r + 16 + (k % 2 + 2 * m)) ∧
    v = .float .f32 (base + ∑ m ∈ Finset.range (k / 2 + 1), a m)

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem pvPc_inj3 {k k' : Nat} (h : TmemRow.pvPc k = TmemRow.pvPc k') : k = k' := by
  simp only [TmemRow.pvPc] at h
  split_ifs at h <;> omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hPS : PvStoreOrder L X)
  (hG : SyncGuarded L kernel X) (ht : Tmem.One.Tmem1Facts L X 0)
  (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (b : EvId)
  (hE : ∀ j, (j = b ∨ Relation.TransGen (TcMma.TcStep L X) j b) → MmaElemAt X j)
  (hold : ∀ i src old cell, (i = b ∨ Relation.TransGen (TcMma.TcStep L X) i b) →
      Relation.TransGen (TcMma.TcStep L X) src i →
      ((X.async.mmaDone src = true ∧ TcMma.Result L Assumptions.all X src cell old) ∨
        TcMma.StoreValue L X src cell old) → ∃ r : ℝ, valFloat .f32 old = .ok r)
include hp hX hFw hR hI hB hT hO hPS hG ht hmd hE hold

/-- **The PV chain**: a done PV MMA `k` of the lane at event `(g, i)`, with its result at a cell,
has the chain of the slices `k % 2, k % 2 + 2 … k` of its block. -/
theorem pv_chain {g : Nat} : ∀ n k, k / 2 = n → k < 8 → ∀ {i : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} {cell : TcMma.Cell} {v : Value},
    X.get (g, i) = some ⟨TmemRow.pvPc k, .tc (.mma (128 * (k % 2)) s acc mask)⟩ →
    (2 ≤ k → acc = true) → X.async.mmaDone (g, i) = true →
    TcMma.Result L Assumptions.all X (g, i) cell v →
    ((g, i) = b ∨ Relation.TransGen (TcMma.TcStep L X) (g, i) b) →
    PvChain L X g i k cell v := by
  intro n
  induction n with
  | zero =>
    intro k hkn hk i s acc mask cell v he hacc hd hr hb
    obtain ⟨d, s', acc', mask', row, col, ops, x, y, prev, hi, hpos, hops, hx, hy, hv, hprev⟩ :=
      mma_result_sum hp hX hT hO hG (hE (g, i) hb)
        (fun src old hdep h => hold (g, i) src old cell hb hdep h) hd hr
    obtain ⟨pc, he'⟩ := id hi
    rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := he'
    obtain ⟨-, -, -, -, hm0, hon, -⟩ := pv_pc hT hX he (by omega)
    subst hm0
    obtain ⟨dd, kk, -, hpc, -, hiss, -, -, -, -, -, -⟩ := mma_pvAt hp hX hFw he hon.1
      (by omega)
    obtain rfl := pvPc_inj3 hpc
    have hkm : k % 2 = k := by omega
    refine ⟨fun _ => i, fun _ => ∑ t ∈ Finset.range 16, x t * y t, prev, rfl,
      ⟨s, acc, [0, 0, 0, 0], by simpa only [hkm, Nat.mod_mod] using he, ?_⟩, fun m hm => ?_,
      fun m h => absurd h (by omega),
      ⟨dd, fun m hm => ?_⟩, ?_⟩
    · rcases hprev with ⟨h1, h2⟩ | ⟨h1, src, old, h2, h3, h4⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, src, old, h2, h3, h4⟩
    · obtain rfl : m = 0 := by omega
      exact ⟨s, acc, ops, row, col, x, y,
        by simpa only [hkm, Nat.mod_mod, Nat.mul_zero, Nat.add_zero] using he, hops,
        by simpa only [hkm, Nat.mod_mod, Nat.mul_zero, Nat.add_zero] using hpos, hx, hy, rfl⟩
    · obtain rfl : m = 0 := by omega
      show mmaIssues ((X.tr g).take i) = _
      omega
    · have hk0 : k / 2 = 0 := hkn
      rw [hv, hk0, Finset.sum_range_one, add_comm]
  | succ n ih =>
    intro k hkn hk i s acc mask cell v he hacc hd hr hb
    have hk2 : 2 ≤ k := by omega
    have hacc' := hacc hk2
    subst hacc'
    obtain ⟨d, s', acc', mask', row, col, ops, x, y, prev, hi, hpos, hops, hx, hy, hv, hprev⟩ :=
      mma_result_sum hp hX hT hO hG (hE (g, i) hb)
        (fun src old hdep h => hold (g, i) src old cell hb hdep h) hd hr
    obtain ⟨pc, he'⟩ := id hi
    rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := he'
    obtain ⟨-, -, -, -, hm0, -⟩ := pv_pc hT hX he (by omega)
    subst hm0
    obtain ⟨-, src, old, hsrc, hold', hpv⟩ := hprev.resolve_left (by simp)
    have hrd : X.MmaReadCell (g, i) cell :=
      ⟨_, _, _, row, col, hi, TcMma.writeCell_resultCell hpos⟩
    obtain ⟨j, hji, ⟨s2, a2, m2, hj⟩, hrr, hmc, hsrc'⟩ :=
      acc_source_pv hp hX hFw hR hI hB hT hO hPS hG ht hmd he hk2 hk hrd
    have hsj : src = (g, j) := TcMma.readSource_unique hX hG hsrc hsrc'
    subst hsj
    have hdj := acc_mma_done hp hX hT hO hG hd hrd hsrc' hmc
    have hb' : (g, j) = b ∨ Relation.TransGen (TcMma.TcStep L X) (g, j) b := by
      rcases hb with h | h
      · exact .inr (h ▸ hsrc'.2.2.1.tcStep)
      · exact .inr (hsrc'.2.2.1.tcStep.trans h)
    rcases hold' with hres | ⟨a3, vals, sh, jj, ⟨pcs, hst⟩, -, -⟩
    · obtain ⟨k3, hk3, hpc3, hdc3, hm3, hon3, -⟩ := pv_pc hT hX hj (by omega)
      obtain rfl := pvPc_inj3 hpc3
      subst hm3
      obtain ⟨dj, kj, -, hpcj, -, -, haccj, -⟩ := mma_pvAt hp hX hFw hj hon3.1 (by omega)
      obtain rfl := pvPc_inj3 hpcj
      obtain ⟨jf, af, bf, hjf, hbase, hterms, hmono, ⟨r, hr'⟩, hold2⟩ :=
        ih (k - 2) (by omega) (by omega) (s := s2) (acc := a2) (mask := [0, 0, 0, 0])
          (by rw [show (k - 2) % 2 = k % 2 by omega]; exact hj) (fun h => haccj.mpr (.inl h))
          hdj hres hb'
      obtain ⟨r0, hr0, hr1⟩ := hrr
      have hn2 : (k - 2) / 2 = n := by omega
      have hp2 : (k - 2) % 2 = k % 2 := by omega
      rw [hn2] at hjf hold2
      rw [hp2] at hbase
      have hrj := hr' n (by omega)
      rw [hjf, hp2] at hrj
      have hrr0 : r = r0 := by omega
      subst hrr0
      have hpr : prev = bf + ∑ m ∈ Finset.range (n + 1), af m := by
        rw [hold2] at hpv
        simp [valFloat] at hpv
        exact (Except.ok.inj hpv).symm
      refine ⟨fun m => if m = n + 1 then i else jf m,
        fun m => if m = n + 1 then ∑ t ∈ Finset.range 16, x t * y t else af m, bf,
        by simp [hkn], ?_, fun m hm => ?_, fun m hm => ?_, ⟨r, fun m hm => ?_⟩, ?_⟩
      · have h0 : (0 : Nat) ≠ n + 1 := by omega
        simpa only [h0, ite_false, hp2] using hbase
      · by_cases h : m = n + 1
        · subst h
          simp only [ite_true]
          exact ⟨s, true, ops, row, col, x, y, by
            rw [show k % 2 + 2 * (n + 1) = k by omega]; exact he, hops, by
            rw [show k % 2 + 2 * (n + 1) = k by omega]; exact hpos, hx, hy, rfl⟩
        · simp only [h, ite_false]
          have := hterms m (by omega)
          rw [hp2] at this
          exact this
      · by_cases h : m = n
        · subst h
          simp only [hjf, ite_true, show m ≠ m + 1 by omega, ite_false]
          exact hji
        · simp only [show m ≠ n + 1 by omega, show m + 1 ≠ n + 1 by omega, ite_false]
          exact hmono m (by omega)
      · by_cases h : m = n + 1
        · subst h
          simp only [ite_true]
          rw [show k % 2 + 2 * (n + 1) = k by omega]
          omega
        · simp only [h, ite_false]
          have := hr' m (by omega)
          rw [hp2] at this
          exact this
      · have hs : ∑ m ∈ Finset.range (n + 1), (if m = n + 1 then
            (∑ t ∈ Finset.range 16, x t * y t) else af m) = ∑ m ∈ Finset.range (n + 1), af m :=
          Finset.sum_congr rfl fun m hm => by
            simp only [Finset.mem_range] at hm
            simp [show m ≠ n + 1 by omega]
        have hk3 : k / 2 = n + 1 := hkn
        rw [hk3, hv, hpr, Finset.sum_range_succ _ (n + 1), hs]
        simp only [ite_true]
        ring_nf
    · cases get_tc_inj hj hst

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: consistent
public section

/-! # An output load reads PV MMA `6 + p` of the last block

An output load of the epilogue (columns below `256`) is after the lane's poll of `svDone` at pc
1184, which observes the MMA lane's last commit, the one of block `R - 1` (`svDone_last`), after
`24 R` MMA issues (`mma_svCommit`): the lane's PV MMA `6 + p` of that block (`p = column / 128`)
is done before the load (`done_after_svPoll`) and every MMA of the lane is before the commit
(`mma_asyncSv`), so none is later. A store of the arm is of a block below `R`, so done before
that MMA (`pvStore_blk`). The source of a load register is the latest write ordered before the
load: that MMA (`ld_pin_epi`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem epilogue_pvPc_inj {k k' : Nat} (h : TmemRow.pvPc k = TmemRow.pvPc k') : k = k' := by
  simp only [TmemRow.pvPc] at h
  split_ifs at h <;> omega

private theorem ru_eq1 {x y : Nat} (h : ∀ b : Fin 2, ringUses 2 b.val x = ringUses 2 b.val y) :
    x = y := by
  have h0 := h 0
  have h1 := h 1
  unfold ringUses at h0 h1
  simp only [Fin.val_zero, Fin.val_one] at h0 h1
  omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **The pin of an output load**: the source of a register of an epilogue load of a column
below `256` is the lane's PV MMA `6 + p` of the last block `R - 1`, done. -/
theorem ld_pin_epi (hG : SyncGuarded L kernel X)
    {h k a j jw p0 pc : Nat} {vals : List Value} {sh : TcShape} {src : EvId}
    {cell : TcMma.Cell}
    (he : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (ha : a ≤ 192)
    (hj : j < vals.length) (hcell : cell = tcDataCell L h sh a j) (hjw : jw < k)
    (hpoll : X.get (h, jw) = some ⟨1184, .wait (mbarLoc L (h / L.block)
      (.svDone (slot2 (blocksOf P L (h / L.block) - 1)))) p0 true true .cta⟩)
    (hs : TcMma.ReadSource L X .ld src (h, k) cell) :
    ∃ i sx mask, src = (mmaLane L X (h / L.block), i) ∧
      X.get src = some ⟨TmemRow.pvPc (6 + cell.column / 128), .tc (.mma (128 * (cell.column / 128))
        sx true mask)⟩ ∧
      mmaIssues ((X.tr (mmaLane L X (h / L.block))).take i) =
        24 * (blocksOf P L (h / L.block) - 1) + 16 + (6 + cell.column / 128) ∧
      X.async.mmaDone src = true ∧ X.MmaCell src cell := by
  obtain ⟨hat', hsh, ha', -⟩ := ld_class hp hX hFw he
  subst hsh
  have hT := tmem_rows hp hX hFw
  obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat'.1 ha' (j := j)
  rw [← hcell] at hcta hlane hcol
  have hlen := ldLen hp hX he rfl
  have hcol256 : cell.column < 256 := by omega
  have hl128 : cell.lane < 128 := by
    have hw4 := hat'.1
    unfold MbarRow.warp at hw4
    rw [tidOf_x_eq hp h] at hw4
    omega
  have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hsl, ic, pci, spi, rank, hgc, hmi, -, hcnt, -, -⟩ :=
    svDone_last hp hX hFw hR hI hB hN hat'.1 hpoll
  obtain ⟨hcy, r, hrR, hsr, hall, hiss⟩ := mma_svCommit hp hX hFw hgc hmi
  have hrl : r = blocksOf P L (h / L.block) - 1 := by
    have h1 := hall (slot2 (blocksOf P L (h / L.block) - 1))
    rw [hcnt] at h1
    have h2 := congrArg Fin.val hsr
    simp only [slot2, V5.ringUses] at h1 h2
    omega
  obtain ⟨p, hpe, hp2⟩ : ∃ p, p = cell.column / 128 ∧ p < 2 := ⟨_, rfl, by omega⟩
  -- PV MMA `6 + p` of the last block
  obtain ⟨xM, hxi, pcx, dcx, sx, accx, maskx, hM0, hpx1, hpx2, hxc⟩ :=
    mma_with_count (X := X) (g := mmaLane L X (h / L.block)) (i := ic)
      (c := 24 * r + 22 + p) (by omega)
  obtain ⟨r', k', hk', hiss', hcases⟩ := mma_slot_pc hp hX hFw hM0 ⟨by omega, by omega⟩
  obtain ⟨hkk, hpcM, hdM⟩ : k' = 22 + p ∧ TmemRow.pvPc (6 + p) = pcx ∧ dcx = 128 * p := by
    rcases hcases with ⟨h1, -⟩ | ⟨h1, h2, h3, h4⟩
    · omega
    · refine ⟨by omega, ?_, ?_⟩
      · rw [← h3]; congr 1; omega
      · rw [h4]; omega
  subst hpcM hdM
  have hM : X.get (mmaLane L X (h / L.block), xM) =
      some ⟨TmemRow.pvPc (6 + p), .tc (.mma (128 * p) sx accx maskx)⟩ := hM0
  obtain ⟨kM0, hkM0, hpcM0, hdM0, -, honM, hopsM⟩ := pv_pc hT hX hM (by omega)
  obtain ⟨dM, kM, -, hpcMA, -, hissM, haccM, -, -, -, hplM, -⟩ :=
    mma_pvAt hp hX hFw hM honM.1 (by omega)
  have hkM : 6 + p = kM := epilogue_pvPc_inj hpcMA
  subst hkM
  have haccx : accx = true := haccM.mpr (.inl (by omega))
  subst haccx
  have hdM1 : dM = r := by omega
  have hdoneM : TcMma.DoneBefore L X (mmaLane L X (h / L.block), xM) (h, k) :=
    done_after_svPoll hp hX hFw hR hI hB hN hM (.inl ⟨128 * p, sx, true, maskx, rfl⟩) hcy
      hat'.1 hpoll hjw hkl
  have hMw : TcMma.TmemWrite L X (mmaLane L X (h / L.block), xM) cell :=
    pv_write_of hp hX hFw hp2 hM (hcta.trans hcy) hl128 (by omega) (by omega)
  have hsk := ld_src_kind hp hX hFw ⟨_, he⟩ hj hcell hs
  obtain ⟨-, hsw, hWB, hlat, -⟩ := TcMma.readSource_ld.mp hs
  obtain ⟨gs, is⟩ := src
  obtain ⟨hcw, hcls⟩ := writer_cases hp hX hT hsw
  have hxc2 : gs / L.block = h / L.block := hcw.symm.trans hcta
  have hpR : 1853 ≤ TmemRow.pvPc (6 + p) ∧ TmemRow.pvPc (6 + p) ≤ 2160 := by
    simp only [TmemRow.pvPc]
    split <;> omega
  rcases hcls with ⟨k1, -, h1, -⟩ | ⟨b2, ⟨pc2, s2, a2, he2, hon2, hops2⟩, hb2, hb2m, h2l, h2h⟩ |
    ⟨k1, -, h1, -⟩ | ⟨⟨pcy, ay, vy, hy, hwy⟩, hy1, hy2⟩
  · omega
  · -- the source is a PV MMA of the lane
    have hb2eq : b2 = 128 * p := by omega
    subst hb2eq
    obtain ⟨hg, hm, hdone⟩ := ld_pv_src hp hX hFw hsk he2 hon2 hxc2
    subst hg
    obtain ⟨d2, kk2, hkk8, hpc2, hbb2, hiss2, -, -, -, -, -, -⟩ :=
      mma_pvAt hp hX hFw he2 hon2.1 (by omega)
    have hr2 : 1853 ≤ pc2 ∧ pc2 ≤ 2160 := by
      rw [hpc2]
      simp only [TmemRow.pvPc]
      split <;> omega
    have hr3 : 1853 < pc2 := by
      rw [hpc2]
      simp only [TmemRow.pvPc]
      split <;> omega
    have hlt_ic : is < ic := by
      by_contra hge
      have hge' : ic ≤ is := Nat.le_of_not_lt hge
      have hcs := mma_asyncSv hp hX hFw he2 hon2.1 hr3 (Or.inl ⟨_, _, _, _, rfl⟩)
      rw [← hcy] at hcs
      rcases Nat.eq_or_lt_of_le hge' with heq | hlt'
      · subst heq
        rw [he2] at hgc
        cases hgc
      · have h1 := V5.Core.countP_take_succ (p := V5.Domain.commitsTo (mbarLoc L (h / L.block)
          (.svDone (slot2 (blocksOf P L (h / L.block) - 1))))) hgc
          (by simp [V5.Domain.commitsTo, hmi])
        have h2 := V5.Core.countP_take_mono (V5.Domain.commitsTo (mbarLoc L (h / L.block)
          (.svDone (slot2 (blocksOf P L (h / L.block) - 1)))))
          (X.tr (mmaLane L X (h / L.block))) (show ic + 1 ≤ is by omega)
        omega
    have hij : is = xM := by
      rcases Nat.lt_trichotomy is xM with hlt | heq | hgt
      · exfalso
        have hB1 := pv_writeBefore hp hX hT he2 hM hp2 hlt
        rcases hlat _ hMw with h1 | h1 | h1 | ⟨-, -, -, a2', v2', s2', pc2', hst⟩
        · exact absurd (congrArg Prod.snd h1) (by simp only; omega)
        · exact TcMma.tcStep_asymm hX hG hB1.tcStep h1.tcStep
        · exact TcMma.tcStep_asymm hX hG hdoneM.tcStep h1.tcStep
        · cases get_tc_inj hM hst
      · exact heq
      · exfalso
        have hlt4 := mmaIssues_lt hM hpR hgt
        have hlt5 := mmaIssues_lt he2 hr2 hlt_ic
        omega
    subst hij
    exact ⟨is, sx, maskx, rfl, by rw [← hpe]; exact hM, by rw [hxc, hrl, hpe]; omega, hdone, hm⟩
  · omega
  · -- the source is a rescale store: of a block below `R`, so before PV MMA `6 + p`
    exfalso
    obtain ⟨c', hpc', hay, -, hvl⟩ := wg0_rst_addr hp hX hFw hwy hy
    have hcxy : (mmaLane L X (h / L.block), xM).1 / L.block = (gs, is).1 / L.block :=
      hcy.symm.trans hxc2.symm
    obtain ⟨dA, rA, hpA, hqA, hA⟩ := pvStore_blk hp hX hFw hR hI hB hT hM (by omega) hy hcxy
    have hat3 : MbarRow.Wg0At L gs pcy := by
      have hr4 : 103 ≤ pcy ∧ pcy < 1842 := by
        rw [hpc']; fin_cases c' <;> decide
      exact ⟨hwy, hr4.1, hr4.2⟩
    obtain ⟨r2, hr2lt, hr2⟩ := wg0_stBlock_lt hp hX hFw hy hat3
    rw [hxc2] at hr2lt
    have hdA : dA + 1 = dM + 1 := ru_eq1 fun b => by
      have := (hpA b).symm.trans (hplM b)
      simpa only [V5.ringUses, ringUses] using this
    have hrA : rA + 1 = r2 + 1 := ru_eq1 fun b => by
      have := (hqA b).symm.trans (hr2 b).1
      simpa using this
    rcases hA with hA | hA
    · rcases hlat (mmaLane L X (h / L.block), xM) hMw with h1 | h1 | h1 |
        ⟨-, -, -, a2', v2', s2', pc2', hst⟩
      · obtain ⟨h21, h22⟩ := Prod.mk.inj h1
        rw [h21, h22] at hM
        rw [hM] at hy
        simp at hy
      · exact TcMma.tcStep_asymm hX hG h1.tcStep hA.2.tcStep
      · exact TcMma.tcStep_asymm hX hG hdoneM.tcStep h1.tcStep
      · cases get_tc_inj hM hst
    · omega

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

end

section

section

section
section

-- domain: valid-rows
public section

/-! # The partner lane's row-maximum store

Lane `g` of warpgroup 0 reads the word of its partner, the lane `tid ^ 64` of the same CTA (load
address `4 t ^^^ 256`), after `2 r + 2` barrier-9 events. The partner has its exchange store (pc 566
of block `r`, pc 1155 in the epilogue) after exactly `2 r + 1` of its own (`rmax_peer_store`):
it arrived at the barrier that `g` passed (`barId_arrive`), and the barrier event at pc 569 or
1156 follows the store (`w0_prev_569`, `w0_prev_1156`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Below an event**: the events of lane `h` before the event `(g, k)` in the tcgen05 order are no
undefined behaviour and have a valid prefix of warpgroup 0's trace through them (what the
induction on that order gives). -/
@[expose]
def W0Below (P : Params) (L : Launch) (X : Execution) (h g k : Nat) : Prop :=
  ∀ j e, X.get (h, j) = some e → Relation.TransGen (TcMma.TcStep L X) (h, j) (g, k) →
    W0Valid P.scale ((X.tr h).take (j + 1)) ∧ ∀ u, e.kind ≠ .ub u

/-- The partner lane of `g`: the lane `tid ^ 64` of its CTA. -/
@[expose]
def w0Partner (L : Launch) (g : Nat) : Nat := g - g % L.block + ((g % L.block) ^^^ 64)

theorem w0Partner_facts (hp : Pre P L m) {g : Nat} (hw : warp L g < 4) (hg : g < L.threads) :
    SameCta L (w0Partner L g) g ∧ warp L (w0Partner L g) < 4 ∧
      w0Partner L g / L.block = g / L.block ∧ w0Partner L g % L.block = (g % L.block) ^^^ 64 := by
  have hb : L.block = 384 := by have := hp.block; omega
  have hlt : g % 384 < 128 := by
    simp only [warp, tidOf_x_eq hp] at hw
    omega
  have hx : (g % 384) ^^^ 64 < 128 := Nat.xor_lt_two_pow (n := 7) (by omega) (by omega)
  have hth : L.threads = L.grid * 384 := by simp only [Launch.threads, hb]
  have hd : w0Partner L g / 384 = g / 384 := by simp only [w0Partner, hb]; omega
  have hm : w0Partner L g % 384 = (g % 384) ^^^ 64 := by simp only [w0Partner, hb]; omega
  refine ⟨⟨?_, hg, by rw [hb]; exact hd⟩, ?_, by rw [hb]; exact hd, by rw [hb]; exact hm⟩
  · rw [hth] at hg ⊢
    simp only [w0Partner, hb]
    omega
  · simp only [warp, tidOf_x_eq hp]
    omega

/-- **The partner's store** (valid rows): after `2 r + 2` barrier-9 events of lane `g` (`r` at most
the CTA's block count) the partner lane's exchange store (pc 566 or 1155) is the one after exactly
`2 r + 1` of its own, and the only one there. -/
theorem rmax_peer_store (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) {g k r : Nat} {e : Event}
    (hw : warp L g < 4) (he : X.get (g, k) = some e)
    (hcnt : ((X.tr g).take k).countP (Execution.isBarId 9) = 2 * r + 2)
    (hrR : r ≤ blocksOf P L (g / L.block)) (hv : W0Below P L X (w0Partner L g) g k) :
    ∃ j f, X.get (w0Partner L g, j) = some f ∧ (f.pc = 566 ∨ f.pc = 1155) ∧
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) = 2 * r + 1 ∧
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) ∧
      ∀ j' f', X.get (w0Partner L g, j') = some f' → (f'.pc = 566 ∨ f'.pc = 1155) →
        ((X.tr (w0Partner L g)).take j').countP (Execution.isBarId 9) = 2 * r + 1 → j' = j := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨hs, hwh, hdiv, -⟩ := w0Partner_facts hp hw hg
  set h := w0Partner L g with hh
  have hmem : barIn 9 ((h % L.block) / 32) = true := by
    simp only [warp, tidOf_x_eq hp] at hwh
    simp only [barIn, ite_true, decide_eq_true_eq]
    rw [hp.block]
    exact hwh
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨i', pc', hget, hci, hbc⟩ := barId_arrive hp hX hR hs hmem hk (n := 2 * r + 1)
    (by omega) (fun ⟨j, pcx, hx⟩ => by
    have := wg0_outExit hp hX hFw hwh hx
    rw [hdiv] at this
    omega)
  have hbar : Execution.isBarId 9 ⟨pc', .bar 9 (barCnt 9) .sync⟩ = true := by
    simp [Execution.isBarId]
  have hrange : 103 ≤ pc' ∧ pc' < 1842 := by
    rcases bar_cls (bar_use hR hs.1 hget rfl) with ⟨-, hc⟩ | ⟨⟨-, hlo, hhi⟩, -⟩ | ⟨hw4, -⟩
    · simp [BarRow.Cta] at hc
    · simp only at hlo hhi
      omega
    · omega
  have hodd := wg0_bar9_odd hp hX hFw hget hrange hbar hci (by rw [hdiv]; exact hrR)
  obtain ⟨j, rfl⟩ : ∃ j, i' = j + 1 := by
    cases i' with
    | zero => simp at hci
    | succ j => exact ⟨j, rfl⟩
  have hjl : j < (X.tr h).length := by
    have := (List.getElem?_eq_some_iff.mp hget).1
    simp only at this
    omega
  obtain ⟨f0, hf0⟩ : ∃ f0, X.get (h, j) = some f0 := ⟨_, List.getElem?_eq_getElem hjl⟩
  have htcj : Relation.TransGen (TcMma.TcStep L X) (h, j) (g, k) :=
    .single (.inl (hbc j (by omega)))
  have hvj : W0Valid P.scale ((X.tr h).take (j + 1)) := (hv j f0 hf0 htcj).1
  have hnext : ∃ f, X.get (h, j) = some f ∧ (f.pc = 566 ∨ f.pc = 1155) := by
    rcases hodd with h5 | h5
    · obtain ⟨f, hf, hfp⟩ := Wg0.w0_prev_569 hp hX hFw hwh hget (fun _ h => by cases h) h5 hvj
      exact ⟨f, hf, .inl hfp⟩
    · obtain ⟨f, hf, hfp⟩ := Wg0.w0_prev_1156 hp hX hFw hwh hget (fun _ h => by cases h) h5 hvj
      exact ⟨f, hf, .inr hfp⟩
  obtain ⟨f, hf, hfpc⟩ := hnext
  have hsplit : ((X.tr h).take (j + 1)) = (X.tr h).take j ++ [f] := by
    have hf' : (X.tr h)[j]? = some f := hf
    rw [List.take_add_one, hf']; rfl
  have hnb := wg0_store_notBar hp hX hFw hf hfpc
  have hcj : ((X.tr h).take j).countP (Execution.isBarId 9) = 2 * r + 1 := by
    rw [hsplit, List.countP_append] at hci
    simpa [hnb] using hci
  refine ⟨j, f, hf, hfpc, hcj, htcj, fun j' f' hf' hpc' hc' => ?_⟩
  have hbar' : ∀ x, x = j + 1 → X.get (h, x) = some ⟨pc', .bar 9 (barCnt 9) .sync⟩ →
      (pc' = 569 ∨ pc' = 1156) := fun _ _ _ => hodd
  rcases Nat.lt_trichotomy j' j with hlt | rfl | hgt
  · exfalso
    have hex : ∃ e2, X.get (h, j' + 1) = some e2 := by
      have : j' + 1 < (X.tr h).length := by
        have := (List.getElem?_eq_some_iff.mp hf).1
        simp only at this
        omega
      exact ⟨_, List.getElem?_eq_getElem this⟩
    obtain ⟨e2, he2⟩ := hex
    have hvj' : W0Valid P.scale ((X.tr h).take (j' + 1)) :=
      (hv j' f' hf' (.single (.inl (hbc j' (by omega))))).1
    have hu2 : ∀ u, e2.kind ≠ .ub u := noUb_kind_of_lt hX he2 (k := j + 1) (by omega) (by
      have := (List.getElem?_eq_some_iff.mp hget).1
      simp only at this
      omega)
    have hpc2 : e2.pc = 569 ∨ e2.pc = 1156 := by
      rcases hpc' with h1 | h1
      · exact .inl (Wg0.w0_next_566 hp hX hFw hwh hf' h1 he2 hu2 hvj')
      · exact .inr (Wg0.w0_next_1155 hp hX hFw hwh hf' h1 he2 hu2 hvj')
    have hb2 := wg0_bar9_of_pc hp hX hFw he2 hu2 hpc2
    have hne : j' + 1 ≠ j := by
      rintro rfl
      rw [hf] at he2
      cases he2
      omega
    have hlt2 := ClusterTrace.countP_take_lt (xs := X.tr h) (p := Execution.isBarId 9)
      (z := j' + 1) (m := j) (r := e2) (by omega) he2 hb2
    have hnb' := wg0_store_notBar hp hX hFw hf' hpc'
    have hsp : ((X.tr h).take (j' + 1)) = (X.tr h).take j' ++ [f'] := by
      have hf'' : (X.tr h)[j']? = some f' := hf'
      rw [List.take_add_one, hf'']; rfl
    rw [hsp, List.countP_append] at hlt2
    simp [hnb'] at hlt2
    omega
  · rfl
  · exfalso
    have hb2 : Execution.isBarId 9 (⟨pc', .bar 9 (barCnt 9) .sync⟩ : Event) = true := hbar
    have hne : j + 1 ≠ j' := by
      rintro rfl
      rw [hget] at hf'
      cases hf'
      simp only at hpc'
      omega
    have := ClusterTrace.countP_take_lt (xs := X.tr h) (p := Execution.isBarId 9)
      (z := j + 1) (m := j') (by omega) hget hb2
    omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section


/-! # The exchange load returns the partner's store

The load of a lane of warpgroup 0 at pc 572 (or 1157) after `2 r + 2` barrier-9 events returns the
bytes the partner lane wrote at pc 566 (1155) after `2 r + 1` of its own (`rmax_read_bytes`): that
store is ordered before the load by barrier 9, an earlier round's store of the byte is before it by
program order, a later round's store is after the load. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem count_lt_index {l : List Event} {p : Event → Bool} {i j : Nat}
    (h : (l.take i).countP p < (l.take j).countP p) : i < j := by
  by_contra hji
  have h1 : l.take j = (l.take i).take j := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have : (l.take j).countP p ≤ (l.take i).countP p := by
    rw [h1]
    exact (List.take_sublist _ _).countP_le
  omega

/-- **The exchange load returns the partner's store** (valid rows): the load of lane `g` at pc 572
or 1157 after `2 r + 2` barrier-9 events (`r` at most the CTA's block count) returns the bytes
`ws` of the partner's store at pc 566 or 1155 after `2 r + 1` of its own, when every such store of
the partner writes a four-byte word (`hlen`). -/
theorem rmax_read_bytes (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) {g k r pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (hw : warp L g < 4) (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hpc : pc = 572 ∨ pc = 1157)
    (hcnt : ((X.tr g).take k).countP (Execution.isBarId 9) = 2 * r + 2)
    (hrR : r ≤ blocksOf P L (g / L.block)) (hv : W0Below P L X (w0Partner L g) g k)
    (hlen : ∀ j f a' ws, X.get (w0Partner L g, j) = some f → (f.pc = 566 ∨ f.pc = 1155) →
      f.kind = .wr a' ws → Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) →
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) = 2 * r + 1 →
      ws.length = 4) :
    ∃ j f a' ws, X.get (w0Partner L g, j) = some f ∧ (f.pc = 566 ∨ f.pc = 1155) ∧
      f.kind = .wr a' ws ∧
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) = 2 * r + 1 ∧
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) ∧
      bs = ws.map some := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨hs, hwh, hdiv, hmod⟩ := w0Partner_facts hp hw hg
  obtain ⟨j, f, hf, hfpc, hcj, htc, huniq⟩ := rmax_peer_store hp hX hFw hR hw he hcnt hrR hv
  generalize hh : w0Partner L g = h at *
  have hat : MbarRow.Wg0At L g pc := ⟨hw, by omega, by omega⟩
  have hath : MbarRow.Wg0At L h f.pc := ⟨hwh, by omega, by omega⟩
  obtain ⟨-, hrd⟩ := wg0_peerPlace hp hX hFw he (fun _ h => by cases h) hat (by dsimp only; omega)
  obtain ⟨hwr, -⟩ := wg0_peerPlace hp hX hFw hf (hv j f hf htc).2 hath (by omega)
  obtain ⟨a1, bs1, hk1, hwa⟩ := hrd (by simpa using hpc)
  cases hk1
  obtain ⟨fpc, fk⟩ := f
  obtain ⟨a', ws, hk', hwa'⟩ := hwr (by simpa using hfpc)
  simp only at hk'
  subst hk'
  simp only at hfpc
  have hb0 : L.block = 384 := by have := hp.block; omega
  have hxor : 4 * (g % L.block) ^^^ 256 = 4 * ((g % L.block) ^^^ 64) := by
    have h1 : 4 * (g % L.block) = (g % L.block) <<< 2 := by simp [Nat.shiftLeft_eq, Nat.mul_comm]
    have h2 : 256 = 64 <<< 2 := by decide
    rw [h1, h2, ← Nat.shiftLeft_xor_distrib]
    simp [Nat.shiftLeft_eq, Nat.mul_comm]
  have hxh : (L.tidOf h).x = (g % L.block) ^^^ 64 := by rw [tidOf_x_eq hp, ← hmod, hb0]
  have hxg : (L.tidOf g).x = g % L.block := by rw [tidOf_x_eq hp, hb0]
  obtain ⟨hl1, hs1⟩ := id hwa
  obtain ⟨hl2, hs2⟩ := hwa'
  rw [hxg, hxor] at hl1
  rw [hxh] at hl2
  rw [← hdiv] at hl1
  have hloc : a'.loc = a.loc := by rw [hl1, hl2]
  have hsz : a'.size = a.size := by rw [hs1, hs2]
  have hws : ws.length = a.size := by
    rw [hs1]; exact hlen j ⟨fpc, .wr a' ws⟩ a' ws hf hfpc rfl htc hcj
  have hMR : X.MemReads (.thread (g, k)) a bs := Or.inl ⟨pc, he⟩
  have hMW : X.MemWrites (.thread (h, j)) a' ws := Or.inl ⟨fpc, hf⟩
  have hrow : MemRow.SharedIn L (g / L.block) .rowMax a := by
    have ht := MemRow.wg0_tid hw
    have hx : 4 * (L.tidOf g).x ^^^ 256 < 512 :=
      Nat.xor_lt_two_pow (n := 9) (by omega) (by omega)
    have h4 : (4 * (L.tidOf g).x ^^^ 256) % 2 ^ 2 = 0 := by
      rw [Nat.xor_mod_two_pow]
      simp only [Nat.reducePow, Nat.reduceMod, Nat.mul_mod_right, Nat.xor_self]
    exact MemRow.wsAcc_in hwa (by simp only [Region.lo]; omega)
      (by simp only [Region.lo, Region.size]; omega)
  have hkk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hnbf := wg0_store_notBar hp hX hFw hf (by simpa using hfpc)
  have hnbr : Execution.isBarId 9 (⟨pc, .rd a bs⟩ : Event) = false := by simp [Execution.isBarId]
  have hcov : ∀ k' < a.size, a'.Covers (a.loc.at k') := fun k' hk' => by
    rw [show a' = { a' with loc := a.loc, size := a.size } by cases a'; simp_all]
    exact Acc.covers_at hk'
  have hAw : X.Access (h, j) a' true := Or.inr (Or.inl ⟨ws, ⟨fpc, hf⟩, rfl⟩)
  have hv : ∀ k' < a.size, ByteCausality L X (a.loc.at k') (.thread (h, j)) (.thread (g, k)) :=
    fun k' _ => .direct (.of_base L (bar9_order hp hX hFw hR hs hwh hf hnbf hkk
      (by rw [hcj, hcnt]; omega) (by rw [hdiv]; omega)))
  have hall : ∀ k' < a.size, ∀ w' dst' bytes, X.MemWrites w' dst' bytes →
      dst'.Covers (a.loc.at k') → w' = .thread (h, j) ∨
        ByteCausality L X (a.loc.at k') w' (.thread (h, j)) ∨
        ByteCausality L X (a.loc.at k') (.thread (g, k)) w' := by
    intro k' hk' w' dst' bytes hMW' hc'
    have hl : MemRow.LocIn L (g / L.block) .rowMax (a.loc.at k') :=
      MemRow.SharedIn.locIn hrow (Acc.covers_at hk')
    obtain ⟨⟨g', k''⟩, rfl⟩ := region_thread hp hX hFw (by simp) (by simp) (by simp)
      hMW'.intent hc' hl
    have hacc : X.Access (g', k'') dst' true := hMW'.intent
    obtain ⟨e', he', -, hnb', hcta, r', hr', hcnt', hidx, hpc'⟩ :=
      rmax_cls hp hX hFw hacc hc' hl
    simp only [ite_true] at hcnt' hpc'
    have hg' : g' = h := by
      have h1 := hidx rfl
      have h2 : (a.loc.at k').addr = L.sharedBase + (221184 + 4 * ((g % L.block) ^^^ 64) + k') := by
        rw [hl1]
        simp only [Loc.at, wsLoc]
        omega
      have h3 : (a.loc.at k').cta = h / L.block := by rw [hl1]; rfl
      have h4 : g' / L.block = h / L.block := by rw [← hcta, h3]
      have h5 : g' % L.block = h % L.block := by rw [h1, h2, hmod]; omega
      calc g' = L.block * (g' / L.block) + g' % L.block := (Nat.div_add_mod _ _).symm
        _ = L.block * (h / L.block) + h % L.block := by rw [h4, h5]
        _ = h := Nat.div_add_mod _ _
    subst hg'
    have hk2 : k'' < (X.tr g').length := (List.getElem?_eq_some_iff.mp he').1
    rcases Nat.lt_trichotomy r' r with hlt | rfl | hgt
    · right; left
      have hlt' : k'' < j := count_lt_index (by rw [hcnt', hcj]; omega)
      exact .direct (.of_base L (.single (.inl
        (po_of_overlap hacc hAw rfl hlt' ⟨_, hc', hcov k' hk'⟩))))
    · left
      rw [huniq k'' e' he' hpc' hcnt']
    · right; right
      exact .direct (.of_base L (bar9_order hp hX hFw hR ⟨hs.2.1, hs.1, hs.2.2.symm⟩ hw he
        hnbr hk2 (by rw [hcnt, hcnt']; omega) (by omega)))
  have := read_of_last_write_ordered hX hMR hMW hloc hsz hws hv hall
  exact ⟨j, ⟨fpc, .wr a' ws⟩, a', ws, hf, hfpc, rfl, hcj, htc, this⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: complete
public section

/-! # The two lanes of a pair carry the same maximum

Lane `g` of warpgroup 0 and its partner `h` fold the same blocks: block `t` of `g` has the exchange
word `w0Loc` of the partner's block `t` (`rmax_pm_peer`) and the other way, so the true maxima the
two finished-block lists carry are equal (`rmax_carry_eq`), and a row without a kept column has no
kept column in the partner either. -/

/-! # The exchange word of a block is the partner's maximum

The exchange load at pc 572 of block `r` of lane `g` closes with the block at the event `K0`, and
the partner's store it read closes the partner's block `r` at `K0'`: the load's word, read as an
extended real (`w0FE`), is the partner's `w0Loc` of that block (`rmax_pm_peer`). -/

/-! # The exchange load returns the partner's value

The load of a lane of warpgroup 0 at pc 572 or 1157 reads the word the partner's store wrote, and
that word is a scalar value, so the load's value (`w0RdVal`) is the word itself (`rmax_read_value`):
at pc 566 the word reads as `w0Loc` of the words of the partner's block that closes after the store
(every store at pc 566 has a closing event after it, as the partner exits: `w0_closed_of_exit`),
at pc 1155 as the partner's carried row sum `w0ESum`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The exchange load reads the partner's value** (valid rows): the load of lane `g` at pc 572 or
1157 after `2 r + 2` barrier-9 events has the value `v` of the partner's store at pc 566 or 1155
after `2 r + 1` of its own, `v` a scalar word that reads as the partner's `w0Loc` (pc 566, with the
closing event of the partner's block) or its `w0ESum` (pc 1155). -/
theorem rmax_read_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) {g k r pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (hw : warp L g < 4) (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hpc : pc = 572 ∨ pc = 1157)
    (hcnt : ((X.tr g).take k).countP (Execution.isBarId 9) = 2 * r + 2)
    (hrR : r ≤ blocksOf P L (g / L.block)) (hv : W0Trace P X (w0Partner L g))
    (hC : Complete L X) :
    ∃ j f a' ws v, X.get (w0Partner L g, j) = some f ∧ (f.pc = 566 ∨ f.pc = 1155) ∧
      f.kind = .wr a' ws ∧
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) = 2 * r + 1 ∧
      bs = ws.map some ∧ ws = v.toBytes ∧ Scal v ∧ w0RdVal ⟨pc, .rd a bs⟩ = some v ∧
      ((f.pc = 566 ∧ ∃ K0 c0, j < K0 ∧ X.get (w0Partner L g, K0) = some c0 ∧ c0.pc = 1122 ∧
        (w0Fin ((X.tr (w0Partner L g)).take K0)).1 = (w0Fin ((X.tr (w0Partner L g)).take j)).1 ∧
        Rd v (w0Loc P.scale (w0Words (w0Fin ((X.tr (w0Partner L g)).take K0)).2))) ∨
      (f.pc = 1155 ∧ Rd v ((w0ESum (w0MxCarry P.scale (w0Fin ((X.tr (w0Partner L g)).take j)).1)
        (w0Carry P.scale (w0Fin ((X.tr (w0Partner L g)).take j)).1).2 : ℝ) : EReal))) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨⟨hpt, -, -⟩, hwh, -, -⟩ := w0Partner_facts hp hw hg
  obtain ⟨pcx, hlast⟩ := (hC.1 _ hpt).resolve_left (noCanceled hX _)
  have hcl : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 566 →
      ∃ K c, j < K ∧ X.get (w0Partner L g, K) = some c ∧ c.pc = 1122 :=
    fun j f hf hpc => w0_closed_of_exit hp hX hFw hwh hv hlast
      (startup_exit hp hX hFw (by rwa [List.getLast?_eq_getElem?] at hlast)) j f hf
      (by omega) (by omega)
  have hlen : ∀ j f a' ws, X.get (w0Partner L g, j) = some f → (f.pc = 566 ∨ f.pc = 1155) →
      f.kind = .wr a' ws → Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) →
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId 9) = 2 * r + 1 →
      ws.length = 4 := by
    intro j f a' ws hf hfpc hk _ _
    obtain ⟨v, hv1, -, hv3, -⟩ := peer_word hp hX hFw hnu hwh hv hcl hf hfpc hk
    rw [hv1]
    simp [Value.toBytes, hv3.1]
  obtain ⟨j, f, a', ws, hf, hfpc, hk, hcj, -, hbs⟩ :=
    rmax_read_bytes hp hX hFw hR hw he hpc hcnt hrR
      (fun j f hf _ => ⟨hv.take (j + 1), noUb_kind hnu hf⟩) hlen
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := peer_word hp hX hFw hnu hwh hv hcl hf hfpc hk
  refine ⟨j, f, a', ws, v, hf, hfpc, hk, hcj, hbs, hv1, hv2, ?_, hv4⟩
  rw [hbs, hv1]
  simp only [w0RdVal]
  rw [rebuild_of_scal (by rw [hv3.1]; omega) hv2]
  rfl

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A block's exchange word is the partner's maximum** (complete execution): the exchange load
of lane `g` at pc 572 after `2 r + 2` barrier-9 events (`r` below the CTA's block count) lies in
a block that closes at `K0` with `r` blocks before it, the partner's block `r` closes at `K0'`,
and the word of the first reads as the second's `w0Loc`. -/
theorem rmax_pm_peer (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) {g k r : Nat} {a : Acc}
    {bs : List (Option Byte)} (hw : warp L g < 4) (he : X.get (g, k) = some ⟨572, .rd a bs⟩)
    (hcnt : ((X.tr g).take k).countP (Execution.isBarId 9) = 2 * r + 2)
    (hrR : r < blocksOf P L (g / L.block)) (hv : W0Trace P X g)
    (hvh : W0Trace P X (w0Partner L g)) (hC : Complete L X) :
    ∃ K0 K0' c0 c0', k < K0 ∧ X.get (g, K0) = some c0 ∧ c0.pc = 1122 ∧
      (w0Fin ((X.tr g).take K0)).1.length = r ∧
      X.get (w0Partner L g, K0') = some c0' ∧ c0'.pc = 1122 ∧
      (w0Fin ((X.tr (w0Partner L g)).take K0')).1.length = r ∧
      w0FE (w0Words (w0Fin ((X.tr g).take K0)).2).pm =
        w0Loc P.scale (w0Words (w0Fin ((X.tr (w0Partner L g)).take K0')).2) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨⟨hpt, -, -⟩, hwh, -, -⟩ := w0Partner_facts hp hw hg
  obtain ⟨pcx, hlast⟩ := (hC.1 _ hg).resolve_left (noCanceled hX _)
  obtain ⟨K, c, hkK, hK, hKc⟩ := w0_closed_of_exit hp hX hFw hw hv hlast
    (startup_exit hp hX hFw (by rwa [List.getLast?_eq_getElem?] at hlast)) k _ he
    (by show 566 ≤ 572; omega) (by show 572 ≤ 1121; omega)
  obtain ⟨K0, hkK0, -, ⟨c0, hc0, hc0pc⟩, hfirst⟩ := w0_first_close hK hKc hkK
  have hpm := w0_pm_fin hp hX hFw hw (hv.take K0) he rfl rfl hc0 hkK0 hfirst
  have hrd := w0_pm_rd (hv.take (K0 + 1)) hc0 hc0pc
  have hlen : (w0Fin ((X.tr g).take K0)).1.length = r := by
    have hno := w0_noEarly hp hX hFw hnu hw
    rw [w0Fin_length (hno K0), w0Closed_take_eq hkK0.le (fun q hq1 hq2 ev hev => by
      rcases Nat.eq_or_lt_of_le hq1 with rfl | hq
      · rw [he] at hev; cases hev; simp
      · exact hfirst q hq hq2 ev hev), ← w0Fin_length (hno k)]
    exact w0Fin_length_exch hp hX hFw hw he (noUb_kind hnu he) (Or.inl rfl) hcnt
  obtain ⟨j, f, a', ws, v, hf, hfpc, hk, hcj, hbs, hv1, hv2, hrdv, hcase⟩ :=
    rmax_read_value hp hX hFw hnu hR hw he (Or.inl rfl) hcnt hrR.le hvh hC
  rcases hcase with ⟨hf566, K0', c0', hjK, hc0', hc0'pc, hsame, hRd⟩ | ⟨hf1155, -⟩
  · have hlj := w0Fin_length_st hp hX hFw hwh hf (noUb_kind hnu hf) (Or.inl hf566) hcj
    refine ⟨K0, K0', c0, c0', hkK0, hc0, hc0pc, hlen, hc0', hc0'pc, ?_, ?_⟩
    · rw [hsame]; exact hlj
    · simp only [w0RdVal] at hrdv
      have hv' : (rebuild 3 bs).toOption.getD (.pred false) = v := Option.some.inj hrdv
      have hpv := hpm.trans hv'
      have hrd' : ∀ y, Rd (w0Words (w0Fin ((X.tr g).take K0)).2).pm y → Rd v y :=
        fun y h => hpv ▸ h
      exact rd_unique (hrd' _ hrd) hRd
  · exfalso
    have h1 := w0Fin_length_st hp hX hFw hwh hf (noUb_kind hnu hf) (Or.inr hf1155) hcj
    have h2 := w0_len_epi hp hX hFw hwh hf (noUb_kind hnu hf) (Or.inl hf1155)
    have h3 : blocksOf P L (w0Partner L g / L.block) = blocksOf P L (g / L.block) := by
      rw [(w0Partner_facts hp hw hg).2.2.1]
    omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The partner of the partner is the lane itself. -/
theorem w0Partner_partner (hp : Pre P L m) {g : Nat} (hw : warp L g < 4) (hg : g < L.threads) :
    w0Partner L (w0Partner L g) = g := by
  obtain ⟨-, hwh, hdiv, hmod⟩ := w0Partner_facts hp hw hg
  have hb : L.block = 384 := by have := hp.block; omega
  have hlt : g % 384 < 128 := by
    simp only [warp, tidOf_x_eq hp] at hw
    omega
  rw [hb] at hdiv hmod
  generalize w0Partner L g = h at hdiv hmod ⊢
  unfold w0Partner
  rw [hb, hmod, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  omega

/-- **Block `t` of a lane and of its partner** (complete execution): at prefixes of the two lanes
with more than `t` finished blocks (`t` below the block count), entry `t` of the finished blocks
exists in both, and the exchange word of the lane's block reads as the `w0Loc` of the partner's. -/
theorem rmax_block_pair (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) {x kx ky t : Nat}
    (hw : warp L x < 4) (hg : x < L.threads) (hv : W0Trace P X x)
    (hvh : W0Trace P X (w0Partner L x)) (hC : Complete L X)
    (hlx : t < (w0Fin ((X.tr x).take kx)).1.length)
    (hly : t < (w0Fin ((X.tr (w0Partner L x)).take ky)).1.length)
    (ht : t < blocksOf P L (x / L.block)) :
    ∃ sx sy, (w0Fin ((X.tr x).take kx)).1[t]? = some sx ∧
      (w0Fin ((X.tr (w0Partner L x)).take ky)).1[t]? = some sy ∧
      w0FE (w0Words sx).pm = w0Loc P.scale (w0Words sy) := by
  obtain ⟨⟨hpt, -, -⟩, hwh, hdiv, -⟩ := w0Partner_facts hp hw hg
  have hcl : w0Closed ((X.tr x).take kx) = (w0Fin ((X.tr x).take kx)).1.length :=
    (w0Fin_length (w0_noEarly hp hX hFw hnu hw kx)).symm
  have hcl' : w0Closed ((X.tr (w0Partner L x)).take ky) =
      (w0Fin ((X.tr (w0Partner L x)).take ky)).1.length :=
    (w0Fin_length (w0_noEarly hp hX hFw hnu hwh ky)).symm
  obtain ⟨K, c, hKc, hKpc, hct⟩ := w0_close_idx (l := (X.tr x).take kx) (t := t) (by omega)
  have hKk : K < kx := by
    have := (List.getElem?_eq_some_iff.mp hKc).1
    simp only [List.length_take] at this
    omega
  have hK : X.get (x, K) = some c := by
    rw [List.getElem?_take_of_lt hKk] at hKc
    exact hKc
  have hlK : (w0Fin ((X.tr x).take K)).1.length = t := by
    rw [w0Fin_length (w0_noEarly hp hX hFw hnu hw K), ← hct, List.take_take,
      Nat.min_eq_left hKk.le]
  obtain ⟨k, a, bs, hkK, hget, hcnt⟩ := w0_load_of_close hp hX hFw hw hnu (noUb_kind hnu hK)
    (hv.take K) hK hKpc
  rw [hlK] at hcnt
  obtain ⟨K0, K0', c0, c0', hkK0, hc0, hc0pc, hlen0, hc0', hc0'pc, hlen0', hpm⟩ :=
    rmax_pm_peer hp hX hFw hnu hR hw hget hcnt ht hv hvh hC
  have hK0 : K0 < kx := by
    by_contra hge
    have := w0Closed_mono (l := X.tr x) (le_of_not_gt hge)
    rw [← w0Fin_length (w0_noEarly hp hX hFw hnu hw K0), hlen0] at this
    omega
  have hK0' : K0' < ky := by
    by_contra hge
    have := w0Closed_mono (l := X.tr (w0Partner L x)) (le_of_not_gt hge)
    rw [← w0Fin_length (w0_noEarly hp hX hFw hnu hwh K0'), hlen0'] at this
    omega
  refine ⟨_, _, ?_, ?_, hpm⟩
  · have := w0Fin_block_of_close hp hX hFw hw hc0 hc0pc hK0 hnu
    rwa [hlen0] at this
  · have := w0Fin_block_of_close hp hX hFw hwh hc0' hc0'pc hK0' hnu
    rwa [hlen0'] at this

/-- **The two lanes of a pair carry the same true maximum** (complete execution): at the epilogue
loads (pc 1157) of lane `g` and its partner, the maxima of their finished blocks are equal. -/
theorem rmax_carry_eq (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) {g k k' : Nat} {e e' : Event}
    (hw : warp L g < 4) (hv : W0Trace P X g) (hvh : W0Trace P X (w0Partner L g))
    (hC : Complete L X) (he : X.get (g, k) = some e) (hpc : e.pc = 1157)
    (he' : X.get (w0Partner L g, k') = some e') (hpc' : e'.pc = 1157) :
    w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1 =
      w0MxCarry P.scale (w0Fin ((X.tr (w0Partner L g)).take k')).1 := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨⟨hpt, -, -⟩, hwh, hdiv, -⟩ := w0Partner_facts hp hw hg
  have hpp := w0Partner_partner hp hw hg
  have hlx := w0_len_epi hp hX hFw hw he (noUb_kind hnu he) (Or.inr hpc)
  have hly := w0_len_epi hp hX hFw hwh he' (noUb_kind hnu he') (Or.inr hpc')
  rw [show w0Partner L g / L.block = g / L.block from hdiv] at hly
  let term : List Event → EReal := fun seg =>
    max (w0Loc P.scale (w0Words seg)) (w0FE (w0Words seg).pm)
  have hfold : ∀ bs : List (List Event), w0MxCarry P.scale bs = (bs.map term).foldl max ⊥ := by
    intro bs
    unfold w0MxCarry
    rw [List.foldl_map]
  have hmap : ((w0Fin ((X.tr g).take k)).1.map term) =
      ((w0Fin ((X.tr (w0Partner L g)).take k')).1.map term) := by
    refine List.ext_getElem? fun t => ?_
    by_cases ht : t < blocksOf P L (g / L.block)
    · obtain ⟨sg, sh, h1, h2, h3⟩ := rmax_block_pair hp hX hFw hnu hR hw hg hv hvh hC
        (kx := k) (ky := k')
        (by rw [hlx]; exact ht) (by rw [hly]; exact ht) ht
      have ht' : t < blocksOf P L (w0Partner L g / L.block) := by rw [hdiv]; exact ht
      obtain ⟨sh', sg', h1', h2', h3'⟩ := rmax_block_pair hp hX hFw hnu hR hwh hpt hvh
        (by rw [hpp]; exact hv) hC (kx := k') (ky := k) (by rw [hly]; exact ht)
        (by rw [hpp, hlx]; exact ht) ht'
      rw [hpp] at h2'
      rw [h2] at h1'
      rw [h1] at h2'
      cases h1'
      cases h2'
      simp only [List.getElem?_map, h1, h2]
      simp only [Option.map_some, term]
      rw [h3, h3', max_comm]
    · have h1 : (w0Fin ((X.tr g).take k)).1[t]? = none := by
        rw [List.getElem?_eq_none_iff]; omega
      have h2 : (w0Fin ((X.tr (w0Partner L g)).take k')).1[t]? = none := by
        rw [List.getElem?_eq_none_iff]; omega
      simp [List.getElem?_map, h1, h2]
  rw [hfold, hfold, hmap]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: complete
public section

/-! # The row sum the epilogue reads from its partner

An event of the epilogue of lane `g` (pc 1178 to 1839) has the lane's load at pc 1157 before it in
the same block, with no closing event between. That load returned the partner's store at pc 1155,
a word that reads as `w0ESum rP lP` with `rP` the true maximum the partner's finished blocks carry
(equal to the lane's: `rmax_carry_eq`) and `lP` its carried sum over all its blocks
(`rmax_peer_sum`: `lP = (w0Carry (w0Fin ((X.tr peer).take kq)).1).2` at a prefix `kq` of the partner
with all of the CTA's blocks finished, so that both sums are over the same blocks). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The peer's row sum at an epilogue event** (complete execution). -/
theorem rmax_peer_sum (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) {g k : Nat} {e : Event}
    (hw : warp L g < 4) (hv : W0Trace P X g) (hvh : W0Trace P X (w0Partner L g))
    (hC : Complete L X) (he : X.get (g, k) = some e) (h1 : 1157 < e.pc) (h2 : e.pc < 1840) :
    ∃ kp f a bs rP kq e', X.get (g, kp) = some f ∧ f.pc = 1157 ∧ f.kind = .rd a bs ∧ kp < k ∧
      (∀ q, kp < q → q < k → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122) ∧
      X.get (w0Partner L g, kq) = some e' ∧ e'.pc = 1157 ∧
      (w0Fin ((X.tr (w0Partner L g)).take kq)).1.length = blocksOf P L (g / L.block) ∧
      Rd ((rebuild 3 bs).toOption.getD (.pred false))
        ((w0ESum rP (w0Carry P.scale (w0Fin ((X.tr (w0Partner L g)).take kq)).1).2 : ℝ) : EReal) ∧
      w0MxCarry P.scale (w0Fin ((X.tr g).take k)).1 = rP ∧
      w0MxCarry P.scale (w0Fin ((X.tr (w0Partner L g)).take kq)).1 = rP ∧
      (w0Fin ((X.tr g).take k)).1.length = blocksOf P L (g / L.block) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨⟨hpt, -, -⟩, hwh, hdiv, -⟩ := w0Partner_facts hp hw hg
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => hnu ⟨(g, k), e.pc, f, by rw [← h]; exact he⟩
  obtain ⟨-, -, hs3⟩ := w0_boundSeen hp hX hFw hw he hub (by omega) (hv.take k)
  obtain ⟨f, hfm, hf1157⟩ := hs3 h1 h2
  have hfs : f ∈ (w0Scan ((X.tr g).take k)).2 := by rw [← w0Fin_snd]; exact hfm
  obtain ⟨i, hi, hci⟩ := w0Scan_snd_idx hfs
  have hik : i < k := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_take] at this
    omega
  have hget : X.get (g, i) = some f := by
    rw [List.getElem?_take_of_lt hik] at hi
    exact hi
  have hat : MbarRow.Wg0At L g f.pc := ⟨hw, by omega, by omega⟩
  obtain ⟨-, hrd⟩ := wg0_peerPlace hp hX hFw hget (noUb_kind hnu hget) hat (by omega)
  obtain ⟨a, bs, hkd, -⟩ := hrd (by omega)
  have hfirst : ∀ q, i < q → q < k → ∀ ev, X.get (g, q) = some ev → ev.pc ≠ 1122 := by
    have hci' : w0Closed ((X.tr g).take k) = w0Closed ((X.tr g).take i) := by
      rw [List.take_take, Nat.min_eq_left hik.le] at hci
      exact hci.symm
    exact fun q hq1 hq2 ev hev => w0_noClose_between hci' q hq1.le hq2 ev hev
  have hKl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨ex, -, -, hfin⟩ := w0_tail hp hX hFw hw (hv.take _) hget (by omega) (by omega)
    (lo := 1178) (by omega)
    (fun e' he' hu => by
      rcases Wg0.w0_next_1157 hp hX hFw hw hget hf1157 he' hu hv with h | h <;> omega)
    hik hKl hfirst
  have hlen := w0_len_epi hp hX hFw hw hget (noUb_kind hnu hget) (Or.inr hf1157)
  have hcnt := w0_cnt_exch hp hX hFw hw hget (noUb_kind hnu hget) (Or.inr hf1157)
  rw [hlen] at hcnt
  obtain ⟨pcf, kd⟩ := f
  simp only at hf1157 hkd
  subst hf1157 hkd
  obtain ⟨j, f', a', ws, v, hf', hfpc, hk', hcj, hbs, hv1, hv2, hrdv, hcase⟩ :=
    rmax_read_value hp hX hFw hnu hR hw hget (Or.inr rfl) hcnt le_rfl hvh hC
  rcases hcase with ⟨hf566, -⟩ | ⟨hf1155, hRd⟩
  · exfalso
    have h3 := w0Fin_length_st hp hX hFw hwh hf' (noUb_kind hnu hf') (Or.inl hf566) hcj
    have h4 := w0_len_lt hp hX hFw hwh hf' (noUb_kind hnu hf') (Or.inl hf566)
    rw [show w0Partner L g / L.block = g / L.block from hdiv] at h4
    omega
  obtain ⟨pcx, hlast⟩ := (hC.1 _ hpt).resolve_left (noCanceled hX _)
  have h103 : 103 ≤ pcx :=
    startup_exit hp hX hFw (by rwa [List.getLast?_eq_getElem?] at hlast)
  obtain ⟨e1, he1⟩ := w0_not_last hp hX hFw hwh hlast h103 hf' (by omega)
  have he1pc := Wg0.w0_next_1155 hp hX hFw hwh hf' hf1155 he1 (noUb_kind hnu he1)
    (hvh.take (j + 1))
  obtain ⟨e2, he2⟩ := w0_not_last hp hX hFw hwh hlast h103 he1 (by omega)
  have he2pc := Wg0.w0_next_1156 hp hX hFw hwh he1 he1pc he2 (noUb_kind hnu he2) hvh
  have hl2 : j + 2 < (X.tr (w0Partner L g)).length :=
    (List.getElem?_eq_some_iff.mp he2).1
  obtain ⟨ex', -, -, hfin'⟩ := w0_tail hp hX hFw hwh (hvh.take _) hf' (by omega) (by omega)
    (lo := 1156) (by omega) (fun e' he' _ => by rw [he1] at he'; cases he'; omega)
    (show j < j + 2 by omega) hl2
    (fun q hq1 hq2 ev hev => by
      obtain rfl : q = j + 1 := by omega
      rw [he1] at hev; cases hev; omega)
  have hcar := rmax_carry_eq hp hX hFw hnu hR hw hv hvh hC hget rfl he2 he2pc
  have hl := w0_len_epi hp hX hFw hwh he2 (noUb_kind hnu he2) (Or.inr he2pc)
  refine ⟨i, ⟨1157, .rd a bs⟩, a, bs,
    w0MxCarry P.scale (w0Fin ((X.tr (w0Partner L g)).take (j + 2))).1, j + 2, e2,
    hget, rfl, rfl, hik, hfirst, he2, he2pc, ?_, ?_, ?_, rfl, ?_⟩
  · rw [hl, hdiv]
  · have hv' : (rebuild 3 bs).toOption.getD (.pred false) = v := Option.some.inj hrdv
    rw [hv', hfin']
    exact hRd
  · rw [hfin, hcar]
  · rw [hfin]; exact hlen

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end
end

section
-- domain: complete
public section

/-! # The two lanes of a pair vote alike

The rescale vote at pc 578 sees, in lane `y` of one warp and in its partner `tid ^ 64` of another
warp, the same input: the exchange word of the one is the other's own maximum
(`rmax_block_pair`), so the larger of the two maxima is the same, and the carried maxima agree
by induction on the blocks. Equal inputs lane by lane give equal ORs (`voteMode_pair`) and equal
results, hence equal carried maxima after the block (`vote_in_pair`, `vote_agree`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- `x ^^^ 64` below 128 flips the half. -/
theorem xor64_of_lt : ∀ x < 128, x ^^^ 64 = if x < 64 then x + 64 else x - 64 := by decide

/-- **The lanes of a warp and of its partner's** (warpgroup 0): lane `l` of the warp of `g` is
in the warpgroup, in the CTA of `g`, and its partner is lane `l` of the partner's warp. -/
theorem lane_pair (hp : Pre P L m) {g l : Nat} (hw : warp L g < 4) (hg : g < L.threads)
    (hl : l < 32) :
    g - PTX.laneOf L g + l < L.threads ∧ warp L (g - PTX.laneOf L g + l) < 4 ∧
      (g - PTX.laneOf L g + l) / L.block = g / L.block ∧
      w0Partner L (g - PTX.laneOf L g + l) = w0Partner L g - PTX.laneOf L (w0Partner L g) + l := by
  obtain ⟨-, hwh, hdiv, hmod⟩ := w0Partner_facts hp hw hg
  have hb : L.block = 384 := by have := hp.block; omega
  have hlt : g % 384 < 128 := by
    simp only [warp, tidOf_x_eq hp] at hw
    omega
  have hth : L.threads = L.grid * 384 := by simp only [Launch.threads, hb]
  have hlg : PTX.laneOf L g = g % 384 % 32 := by unfold PTX.laneOf; rw [hb]
  have hy : g - PTX.laneOf L g + l < L.threads := by rw [hth] at hg ⊢; omega
  have hyd : (g - PTX.laneOf L g + l) / 384 = g / 384 := by omega
  have hym : (g - PTX.laneOf L g + l) % 384 < 128 := by omega
  refine ⟨hy, ?_, by rw [hb]; exact hyd, ?_⟩
  · simp only [warp, tidOf_x_eq hp]
    omega
  · rw [hb] at hdiv hmod
    have hx1 := xor64_of_lt (g % 384) hlt
    have hx2 := xor64_of_lt ((g - PTX.laneOf L g + l) % 384) hym
    have hlh : PTX.laneOf L (w0Partner L g) = (w0Partner L g) % 384 % 32 := by
      unfold PTX.laneOf; rw [hb]
    have hp1 : w0Partner L (g - PTX.laneOf L g + l) =
        (g - PTX.laneOf L g + l) - (g - PTX.laneOf L g + l) % 384 +
          (((g - PTX.laneOf L g + l) % 384) ^^^ 64) := by
      unfold w0Partner; rw [hb]
    rw [hp1, hlh, hmod, hx2, hx1]
    rw [hx1] at hmod
    by_cases hc : g % 384 < 64
    · have hc2 : (g - PTX.laneOf L g + l) % 384 < 64 := by omega
      simp only [hc, hc2, ↓reduceIte] at hmod ⊢
      omega
    · have hc2 : ¬ (g - PTX.laneOf L g + l) % 384 < 64 := by omega
      simp only [hc, hc2, ↓reduceIte] at hmod ⊢
      omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hnu : ¬ HasUb X) (hR : BarRows P L X) (hC : Complete L X)
  (hV : ∀ y, warp L y < 4 → W0Trace P X y)
include hp hX hFw hnu hR hC hV

/-- **The votes of a lane and its partner at block `t`** (complete): both have their `t`-th vote,
at pc 578, with equal inputs when the two carried maxima agree, and the finished block `t` of
each has the vote's result as its vote word; the larger of the two maxima of the block is the
same in both. -/
theorem vote_in_pair {y t : Nat} (hw : warp L y < 4) (hy : y < L.threads)
    (ht : t < blocksOf P L (y / L.block))
    (hcar : (w0Carry P.scale ((w0Fin (X.tr y)).1.take t)).1 =
      (w0Carry P.scale ((w0Fin (X.tr (w0Partner L y))).1.take t)).1) :
    ∃ j a r j' a' r' s s',
      X.get (y, j) = some ⟨578, .voteMode .any (2 ^ 32 - 1) a r⟩ ∧
      ((X.tr y).take j).countP (voteWith (2 ^ 32 - 1)) = t ∧
      X.get (w0Partner L y, j') = some ⟨578, .voteMode .any (2 ^ 32 - 1) a' r'⟩ ∧
      ((X.tr (w0Partner L y)).take j').countP (voteWith (2 ^ 32 - 1)) = t ∧ a = a' ∧
      (w0Fin (X.tr y)).1[t]? = some s ∧ (w0Fin (X.tr (w0Partner L y))).1[t]? = some s' ∧
      (w0Words s).vt = r ∧ (w0Words s').vt = r' ∧
      max (w0Loc P.scale (w0Words s)) (w0FE (w0Words s).pm) =
        max (w0Loc P.scale (w0Words s')) (w0FE (w0Words s').pm) := by
  obtain ⟨⟨hpt, -, -⟩, hwh, hdiv, -⟩ := w0Partner_facts hp hw hy
  have hpp := w0Partner_partner hp hw hy
  have ht' : t < blocksOf P L (w0Partner L y / L.block) := by rw [hdiv]; exact ht
  obtain ⟨j, a, r, hj, hcj, hlj, ha, hbl⟩ := w0_vote_exists hp hX hFw hnu hw hy (hV y hw) hC
    (fun _ _ h => startup_exit hp hX hFw h) ht
  obtain ⟨j', a', r', hj', hcj', hlj', ha', hbl'⟩ :=
    w0_vote_exists hp hX hFw hnu hwh hpt (hV _ hwh) hC
    (fun _ _ h => startup_exit hp hX hFw h) ht'
  obtain ⟨s, hs1, hs2, hvt, hloc, hpm⟩ := w0_vote_block hp hX hFw hnu hw (hV y hw) hj rfl
    (k := (X.tr y).length) (by rw [List.take_length, hlj]; omega)
  obtain ⟨s', hs1', hs2', hvt', hloc', hpm'⟩ := w0_vote_block hp hX hFw hnu hwh (hV _ hwh) hj' rfl
    (k := (X.tr (w0Partner L y)).length) (by rw [List.take_length, hlj']; omega)
  rw [List.take_length, hlj] at hs1 hs2
  rw [List.take_length, hlj'] at hs1' hs2'
  obtain ⟨sx, sy, hx1, hy1, hxy⟩ := rmax_block_pair hp hX hFw hnu hR hw hy (hV y hw) (hV _ hwh) hC
    (kx := (X.tr y).length) (ky := (X.tr (w0Partner L y)).length)
    (by rw [List.take_length]; omega) (by rw [List.take_length]; omega) ht
  obtain ⟨sy', sx', hy2, hx2, hyx⟩ := rmax_block_pair hp hX hFw hnu hR hwh hpt (hV _ hwh)
    (by rw [hpp]; exact hV y hw) hC (kx := (X.tr (w0Partner L y)).length)
    (ky := (X.tr y).length) (by rw [List.take_length]; omega)
    (by rw [hpp, List.take_length]; omega) ht'
  rw [hpp] at hx2
  rw [List.take_length] at hx1 hy1 hy2 hx2
  rw [hs1] at hx1 hx2
  rw [hs1'] at hy1 hy2
  cases hx1
  cases hy1
  cases hx2
  cases hy2
  have hmax : max (w0Loc P.scale (w0Words s)) (w0FE (w0Words s).pm) =
      max (w0Loc P.scale (w0Words s')) (w0FE (w0Words s').pm) := by
    rw [hxy, hyx, max_comm]
  have hA : ∀ {u l : Nat} {b : Bool} {blk : List Event}
      (hb : b = w0VoteIn P.scale ((X.tr u).take l))
      (h2 : (w0Fin ((X.tr u).take l)).1 = (w0Fin (X.tr u)).1.take t)
      (hl : w0Loc P.scale (w0Words blk) = w0Loc P.scale (w0Words (w0Fin ((X.tr u).take l)).2))
      (hq : (w0Words blk).pm = (w0Words (w0Fin ((X.tr u).take l)).2).pm),
      b = w0VoteArg P.scale (w0Words blk) (w0Carry P.scale ((w0Fin (X.tr u)).1.take t)).1 :=
    fun hb h2 hl hq => by
      rw [hb, w0VoteIn, h2]
      exact (w0VoteArg_of_max (by rw [← hl, ← hq])).symm
  refine ⟨j, a, r, j', a', r', s, s', hj, hcj, hj', hcj', ?_, hs1, hs1', hvt .any _ a r rfl,
    hvt' .any _ a' r' rfl, hmax⟩
  rw [hA ha hs2 hloc hpm, hA ha' hs2' hloc' hpm', hcar]
  exact w0VoteArg_of_max hmax

/-- **One block on** (complete): if every lane of warpgroup 0 carries, after `t` blocks, the same
maximum as its partner, the lane `y` and its partner carry the same one after block `t`. -/
theorem carry_succ {y t : Nat} (hw : warp L y < 4) (hy : y < L.threads)
    (ht : t < blocksOf P L (y / L.block))
    (hIH : ∀ y', y' < L.threads → warp L y' < 4 → t ≤ blocksOf P L (y' / L.block) →
      (w0Carry P.scale ((w0Fin (X.tr y')).1.take t)).1 =
        (w0Carry P.scale ((w0Fin (X.tr (w0Partner L y'))).1.take t)).1) :
    (w0Carry P.scale ((w0Fin (X.tr y)).1.take (t + 1))).1 =
      (w0Carry P.scale ((w0Fin (X.tr (w0Partner L y))).1.take (t + 1))).1 := by
  have hcar := hIH y hy hw ht.le
  obtain ⟨j, a, r, j', a', r', s, s', hj, hcj, hj', hcj', -, hs1, hs1', hvt, hvt', hmax⟩ :=
    vote_in_pair hp hX hFw hnu hR hC hV hw hy ht hcar
  have hrr : r = r' := by
    refine voteModePair hX (n := t) (m := 2 ^ 32 - 1) (fun l hl => by
      rw [Nat.testBit_two_pow_sub_one]; simp [hl]) hj hj'
      ⟨⟨_, ⟨2 ^ 32 - 1, .any, a⟩, hj, rfl, rfl⟩, hcj⟩
      ⟨⟨_, ⟨2 ^ 32 - 1, .any, a'⟩, hj', rfl, rfl⟩, hcj'⟩ ?_
    intro l hl
    obtain ⟨hy1, hw1, hd1, hpr⟩ := lane_pair hp hw hy hl
    obtain ⟨j1, a1, r1, j2, a2, r2, -, -, hj1, hc1, hj2, hc2, haa, -⟩ :=
      vote_in_pair hp hX hFw hnu hR hC hV hw1 hy1 (by rw [hd1]; exact ht)
        (hIH _ hy1 hw1 (by rw [hd1]; exact ht.le))
    rw [hpr] at hj2 hc2
    exact ⟨a1, ⟨j1, 578, r1, hj1, ⟨⟨_, ⟨2 ^ 32 - 1, .any, a1⟩, hj1, rfl, rfl⟩, hc1⟩⟩,
      ⟨j2, 578, r2, haa ▸ hj2, ⟨⟨_, ⟨2 ^ 32 - 1, .any, a2⟩, hj2, rfl, rfl⟩, hc2⟩⟩⟩
  have hm1 : ∀ {u : Nat} {s : List Event}, (w0Fin (X.tr u)).1[t]? = some s →
      (w0Carry P.scale ((w0Fin (X.tr u)).1.take (t + 1))).1 =
        w0Max P.scale (w0Carry P.scale ((w0Fin (X.tr u)).1.take t)).1 (w0Words s) :=
    fun hs => by
      rw [List.take_add_one, hs, Option.toList_some, w0Carry_snoc]
      rfl
  have hvv : (w0Words s).vt = (w0Words s').vt := by rw [hvt, hvt', hrr]
  rw [hm1 hs1, hm1 hs1', hcar]
  simp only [w0Max, hvv, hmax]

/-- **Every lane of warpgroup 0 carries the maximum of its partner, block by block.** -/
theorem carry_agree {y : Nat} (t : Nat) (hy : y < L.threads) (hw : warp L y < 4)
    (ht : t ≤ blocksOf P L (y / L.block)) :
    (w0Carry P.scale ((w0Fin (X.tr y)).1.take t)).1 =
      (w0Carry P.scale ((w0Fin (X.tr (w0Partner L y))).1.take t)).1 := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
    exact carry_succ hp hX hFw hnu hR hC hV hw hy ht
      (fun y' hy' hw' ht' => ih hy' hw' ht')

omit hR hC hV in
/-- The finished blocks of a prefix are the leading ones of the whole trace's. -/
theorem fin_take_eq {y k : Nat} (hw : warp L y < 4) :
    (w0Fin ((X.tr y).take k)).1 =
      (w0Fin (X.tr y)).1.take (w0Fin ((X.tr y).take k)).1.length := by
  by_cases hk : k ≤ (X.tr y).length
  · have := w0Fin_take_prefix hp hX hFw hnu hw hk
    rw [List.take_length] at this
    exact List.prefix_iff_eq_take.mp this
  · rw [List.take_of_length_le (by omega)]
    simp

/-- **The two lanes of a pair carry the same maximum** (complete execution): at prefixes of lane
`g` and of its partner with all the block count's blocks finished, the carried maxima are
equal. -/
theorem vote_agree {g k k' : Nat} (hw : warp L g < 4) (hg : g < L.threads)
    (hk : (w0Fin ((X.tr g).take k)).1.length = blocksOf P L (g / L.block))
    (hk' : (w0Fin ((X.tr (w0Partner L g)).take k')).1.length = blocksOf P L (g / L.block)) :
    (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1 =
      (w0Carry P.scale (w0Fin ((X.tr (w0Partner L g)).take k')).1).1 := by
  obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
  rw [fin_take_eq hp hX hFw hnu hw, fin_take_eq hp hX hFw hnu hwh (k := k'), hk, hk']
  exact carry_agree hp hX hFw hnu hR hC hV _ hg hw le_rfl

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
section

-- domain: valid-rows
public section

/-! # The partner's peer store of a block

A lane `g` of warpgroup 0 that read the peer word `k0` of block `r` (after `r + 1` events of its
pair barrier `10 + warp % 2`) has its partner `tid ^^^ 64` (`w0Partner`) at the pair barrier's event
after `r` of its own (`barId_arrive`), at pc 475; the events before it are the stores
`pst 7 .. pst 0` of the code's chain (`w0_prev_bar1`, `w0_prev_pst`), so the partner's store
`pst k0` of block `r` exists (`peer_store`), and it is the only one with `r` pair-barrier events
before it (`w0_next_pst`: the barrier at pc 475 follows). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  {h : Nat} (hwh : warp L h < 4) (id : Nat)
include hp hX hFw hwh

/-- The stores `pst k` and the pair barrier's neighbours are no barrier events of any id but the
barrier at pc 475. -/
private theorem pst_notBar {j : Nat} {f : Event} (hf : X.get (h, j) = some f) {k : Nat}
    (hk : k < 8) (hpc : f.pc = 403 + 10 * k) : Execution.isBarId id f = false := by
  by_contra hc
  have hb : Execution.isBar f = true := by
    obtain ⟨pc, kd⟩ := f
    cases kd <;> simp_all [Execution.isBarId, Execution.isBar]
  have hat : MbarRow.Wg0At L h f.pc := ⟨hwh, by omega, by omega⟩
  rcases barRow_wg0 hp hX hFw (V5.Frame.lt_of_get hX hf) hf hat hb with ⟨hm, -⟩ | ⟨h5, -⟩ | ⟨h5, -⟩
  · simp only [BarRow.wg0NineSites, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  · omega
  · omega

omit hp hX hFw hwh in
private theorem count_succ {j : Nat} {f : Event} (hf : X.get (h, j) = some f)
    (hn : Execution.isBarId id f = false) :
    ((X.tr h).take (j + 1)).countP (Execution.isBarId id) =
      ((X.tr h).take j).countP (Execution.isBarId id) := by
  have hsp : (X.tr h).take (j + 1) = (X.tr h).take j ++ [f] := by
    have hf' : (X.tr h)[j]? = some f := hf
    rw [List.take_add_one, hf']; rfl
  rw [hsp, List.countP_append]
  simp [hn]

end

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  {h N : Nat} (hwh : warp L h < 4) (hv : W0Valid P.scale ((X.tr h).take N)) (id : Nat)
include hp hX hFw hwh hv

/-- **Back from the pair barrier's event**: the `d + 1` events before the event at pc 475 at
index `i` are the stores `pst 7 .. pst (7 - d)`, none a barrier event. -/
private theorem pst_back {i r : Nat} {e : Event} (he : X.get (h, i) = some e)
    (hu : ∀ u, e.kind ≠ .ub u) (hpc : e.pc = 475) (hN : i ≤ N)
    (hc : ((X.tr h).take i).countP (Execution.isBarId id) = r) :
    ∀ d ≤ 7, ∃ j f, j + d + 1 = i ∧ X.get (h, j) = some f ∧ f.pc = 473 - 10 * d ∧
      ((X.tr h).take j).countP (Execution.isBarId id) = r := by
  have hnf : ∀ {j : Nat} {f : Event}, X.get (h, j) = some f → (∀ u, f.kind ≠ .ub u) →
      103 ≤ f.pc → f.pc < 1842 → ∃ j', j = j' + 1 := fun {j f} hf hu' h1 h2 => by
    cases j with
    | zero => exact (Wg0.w0_not_first hp hX hFw hf hu' ⟨h1, h2⟩).elim
    | succ j' => exact ⟨j', rfl⟩
  have hal := noUbBefore_of_get hX he
  intro d
  induction d with
  | zero =>
    intro _
    obtain ⟨j, rfl⟩ := hnf he hu (by omega) (by omega)
    obtain ⟨f, hf, hfpc⟩ := Wg0.w0_prev_bar1 hp hX hFw hwh he hu hpc
      (Wg0.W0Valid.take_le hv (by omega))
    refine ⟨j, f, rfl, hf, hfpc, ?_⟩
    rw [← count_succ id hf (pst_notBar hp hX hFw hwh id hf (k := 7) (by omega) (by omega))]
    exact hc
  | succ d ih =>
    intro hd
    obtain ⟨j, f, hji, hf, hfpc, hcj⟩ := ih (by omega)
    have huf := hal.ne (by omega) hf
    obtain ⟨j', rfl⟩ := hnf hf huf (by omega) (by omega)
    obtain ⟨f', hf', hf'pc⟩ := Wg0.w0_prev_pst hp hX hFw hwh (k := 6 - d) (by omega) hf huf
      (by omega) (Wg0.W0Valid.take_le hv (by omega))
    refine ⟨j', f', by omega, hf', by omega, ?_⟩
    rw [← count_succ id hf' (pst_notBar hp hX hFw hwh id hf' (k := 6 - d) (by omega) hf'pc)]
    exact hcj

/-- **Forward from a store**: from the store `pst k0` at index `a` with `r` barrier events before it
and a later event `b` at the same pc, the barrier at pc 475 lies between them, so `b` has
more than `r` barrier events before it. -/
private theorem pst_forward {a b r k0 : Nat} {f g' : Event} (hk0 : k0 < 8)
    (hf : X.get (h, a) = some f) (hfpc : f.pc = 403 + 10 * k0)
    (hca : ((X.tr h).take a).countP (Execution.isBarId id) = r) (hab : a < b)
    (hN : b ≤ N)
    (hg : X.get (h, b) = some g') (hgu : ∀ u, g'.kind ≠ .ub u) (hgpc : g'.pc = 403 + 10 * k0)
    (hbar : ∀ {j : Nat} {e : Event}, X.get (h, j) = some e → (∀ u, e.kind ≠ .ub u) →
      e.pc = 475 → Execution.isBarId id e = true) :
    r + 1 ≤ ((X.tr h).take b).countP (Execution.isBarId id) := by
  have key : ∀ t ≤ 8 - k0, a + t < b ∧ ∃ e, X.get (h, a + t) = some e ∧
      e.pc = (if t = 8 - k0 then 475 else 403 + 10 * (k0 + t)) ∧
      ((X.tr h).take (a + t)).countP (Execution.isBarId id) = r := by
    intro t
    induction t with
    | zero => intro _; exact ⟨by omega, f, hf, by simp [hfpc]; omega, hca⟩
    | succ t ih =>
      intro ht
      obtain ⟨hlt, e, he, hepc, hce⟩ := ih (by omega)
      have hlen : b < (X.tr h).length := (List.getElem?_eq_some_iff.mp hg).1
      have hl2 : a + t + 1 < (X.tr h).length := by omega
      obtain ⟨e', he'⟩ : ∃ e', X.get (h, a + t + 1) = some e' :=
        ⟨_, List.getElem?_eq_getElem hl2⟩
      have hue' : ∀ u, e'.kind ≠ .ub u := by
        by_cases hbb : a + t + 1 = b
        · rw [hbb, hg] at he'
          cases he'
          exact hgu
        · exact noUb_kind_of_lt hX he' (k := b) (by omega) hlen
      have hnext := Wg0.w0_next_pst hp hX hFw hwh (k := k0 + t) (by omega) he
        (by rw [hepc]; simp only [show t ≠ 8 - k0 by omega, ↓reduceIte]) he' hue'
        (Wg0.W0Valid.take_le hv (by omega))
      have hne : e'.pc ≠ 403 + 10 * k0 := by
        rw [hnext]; split_ifs <;> omega
      have hbne : a + t + 1 ≠ b := fun hb => by
        rw [hb] at he'
        rw [hg] at he'
        cases he'
        exact hne hgpc
      refine ⟨by omega, e', he', ?_, ?_⟩
      · rw [hnext]
        by_cases h1 : t + 1 = 8 - k0
        · simp [h1, show k0 + t = 7 by omega]
        · simp [h1, show k0 + t < 7 by omega]; omega
      · have hs := count_succ id he (pst_notBar hp hX hFw hwh id he (k := k0 + t) (by omega)
          (by rw [hepc]; simp only [show t ≠ 8 - k0 by omega, ↓reduceIte]))
        rw [← hce]
        exact hs
  obtain ⟨hlt, e, he, hepc, hce⟩ := key (8 - k0) le_rfl
  have h475 : e.pc = 475 := by simpa using hepc
  have hs := count_succ id he
  have hbe := hbar he
    (noUb_kind_of_lt hX he (k := b) (by omega) (List.getElem?_eq_some_iff.mp hg).1) h475
  have hsp : (X.tr h).take (a + (8 - k0) + 1) = (X.tr h).take (a + (8 - k0)) ++ [e] := by
    have hf' : (X.tr h)[a + (8 - k0)]? = some e := he
    rw [List.take_add_one, hf']; rfl
  have h1 : ((X.tr h).take (a + (8 - k0) + 1)).countP (Execution.isBarId id) = r + 1 := by
    rw [hsp, List.countP_append, hce]
    simp [hbe]
  have h2 : (X.tr h).take (a + (8 - k0) + 1) = ((X.tr h).take b).take (a + (8 - k0) + 1) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [← h1, h2]
  exact (List.take_sublist _ _).countP_le

end

/-- An event with `r` barrier events before it, after a barrier event with `r` before it, is no
event of that count. -/
private theorem lt_of_count {h i' j' r id : Nat} {X : Execution} {f : Event}
    (hf : X.get (h, i') = some f) (hb : Execution.isBarId id f = true)
    (hc : ((X.tr h).take i').countP (Execution.isBarId id) = r)
    (hc' : ((X.tr h).take j').countP (Execution.isBarId id) = r)
    (hne : i' ≠ j') : j' < i' := by
  by_contra hge
  have hlt : i' < j' := by omega
  have hsp : (X.tr h).take (i' + 1) = (X.tr h).take i' ++ [f] := by
    have hf'' : (X.tr h)[i']? = some f := hf
    rw [List.take_add_one, hf'']; rfl
  have h1 : ((X.tr h).take (i' + 1)).countP (Execution.isBarId id) = r + 1 := by
    rw [hsp, List.countP_append, hc]
    simp [hb]
  have h2 : (X.tr h).take (i' + 1) = ((X.tr h).take j').take (i' + 1) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have := (List.take_sublist (i' + 1) ((X.tr h).take j')).countP_le
    (p := Execution.isBarId id)
  rw [← h2, h1, hc'] at this
  omega

/-- **The partner's peer store `k0` of block `r` exists and is unique** (valid rows): after `r + 1`
pair-barrier events of lane `g`, the partner lane has the store at pc `403 + 10 k0` after `r`
pair-barrier events of its own, and every such store has the same index. -/
theorem peer_store (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) {g k r k0 : Nat}
    (hw : warp L g < 4) (hk : k < (X.tr g).length) (hk0 : k0 < 8)
    (hnp : ((X.tr g).take k).countP (Execution.isBarId (10 + warp L g % 2)) = r + 1)
    (hrR : r < blocksOf P L (g / L.block)) (hv : W0Below P L X (w0Partner L g) g k) :
    ∃ j f, X.get (w0Partner L g, j) = some f ∧ f.pc = 403 + 10 * k0 ∧
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId (10 + warp L g % 2)) = r ∧
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, k) ∧
      ∀ j' f', X.get (w0Partner L g, j') = some f' → (∀ u, f'.kind ≠ .ub u) →
        f'.pc = 403 + 10 * k0 →
        ((X.tr (w0Partner L g)).take j').countP (Execution.isBarId (10 + warp L g % 2)) = r →
        j' = j := by
  have hg : g < L.threads := by
    obtain ⟨e, he⟩ : ∃ e, X.get (g, k) = some e := ⟨_, List.getElem?_eq_getElem hk⟩
    exact V5.Frame.lt_of_get hX he
  obtain ⟨hs, hwh, hdiv, hmod⟩ := w0Partner_facts hp hw hg
  set h := w0Partner L g with hh
  have hwg := warp_tid hp g
  have hwhh := warp_tid hp h
  have hb := hp.block
  have hpar : warp L h % 2 = warp L g % 2 := by
    have key : ∀ x < 128, (x ^^^ 64) / 32 = x / 32 ^^^ 2 := by decide
    have e1 : h % L.block / 32 = g % L.block / 32 ^^^ 2 := by
      rw [hmod]
      exact key _ (by omega)
    rw [hwhh, hwg, e1, xor2_mod _ (by omega)]
  have hmem : barIn (10 + warp L g % 2) ((h % L.block) / 32) = true := by
    have hp2 : warp L g % 2 < 2 := Nat.mod_lt _ (by omega)
    have h4 : h % L.block / 32 < 4 := by rw [← hwhh]; exact hwh
    have h5 : (h % L.block / 32) % 2 = warp L g % 2 := by rw [← hwhh, hpar]
    simp only [barIn]
    split_ifs <;> simp only [decide_eq_true_eq] <;> omega
  obtain ⟨i', pc', hget, hci, hbc⟩ := barId_arrive hp hX hR hs hmem hk (n := r) (by omega)
    (fun ⟨j, pcx, hx⟩ => by
      have := wg0_pairExit hp hX hFw hwh hx
      rw [hdiv, hpar] at this
      omega)
  have h475 : pc' = 475 := by
    rcases bar_cls (bar_use hR hs.1 hget rfl) with ⟨-, hc⟩ | ⟨-, hu⟩ | ⟨hw4, -⟩
    · simp [BarRow.Cta] at hc
    · rcases hu with ⟨-, h9⟩ | ⟨h5, -⟩ | ⟨-, h12⟩
      · simp [BarRow.Sync] at h9
        omega
      · exact h5
      · simp at h12
        omega
    · omega
  obtain ⟨i1, rfl⟩ : ∃ i1, i' = i1 + 1 := by
    cases i' with
    | zero => exact (Wg0.w0_not_first hp hX hFw hget (fun _ h => by cases h)
        ⟨by simp only [h475]; omega, by simp only [h475]; omega⟩).elim
    | succ i1 => exact ⟨i1, rfl⟩
  have hvi : W0Valid P.scale ((X.tr h).take (i1 + 1)) := by
    have hl : i1 + 1 < (X.tr h).length := (List.getElem?_eq_some_iff.mp hget).1
    obtain ⟨e1, he1⟩ : ∃ e1, X.get (h, i1) = some e1 :=
      ⟨_, List.getElem?_eq_getElem (by omega : i1 < (X.tr h).length)⟩
    exact (hv i1 e1 he1 (.single (.inl (hbc i1 (by omega))))).1
  have hal0 := noUbBefore_of_get hX hget
  obtain ⟨j, f, hji, hf, hfpc, hcj⟩ := pst_back hp hX hFw hwh hvi (10 + warp L g % 2) hget
    (fun _ h => by cases h) h475 le_rfl hci (7 - k0) (by omega)
  have hf403 : f.pc = 403 + 10 * k0 := by omega
  have hbar : ∀ {j : Nat} {e : Event}, X.get (h, j) = some e → (∀ u, e.kind ≠ .ub u) →
      e.pc = 475 → Execution.isBarId (10 + warp L g % 2) e = true := fun {j e} he hu hpc => by
    rw [← hpar]
    exact wg0_bar1_of_pc hp hX hFw hwh he hu hpc
  have huf := hal0.ne (by omega) hf
  refine ⟨j, f, hf, hf403, hcj, .single (.inl (hbc j (by omega))),
    fun j' f' hf' hu' hpc' hc' => ?_⟩
  rcases Nat.lt_trichotomy j' j with hlt | heq | hgt
  · have := pst_forward hp hX hFw hwh hvi (10 + warp L g % 2) hk0 hf' hpc' hc' hlt
      (by omega) hf huf hf403 hbar
    omega
  · exact heq
  · have hne : i1 + 1 ≠ j' := fun hq => by
      rw [hq] at hget
      rw [hget] at hf'
      cases hf'
      simp only at hpc'
      omega
    have hlt' := lt_of_count hget (hbar hget (fun _ h => by cases h) h475) hci hc' hne
    have := pst_forward hp hX hFw hwh hvi (10 + warp L g % 2) hk0 hf hf403 hcj hgt
      (by omega) hf' hu' hpc' hbar
    omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The peer load returns the partner's peer store

The load of a lane `g` of warpgroup 0 at pc `477 + 5 k0` after `r + 1` pair-barrier events returns,
byte by byte, the bytes `8 el .. 8 el + 7` of the 16 bytes the partner `w0Partner` stored at pc
`403 + 10 k0` after `r` pair-barrier events (`peer_read_bytes`): the store is ordered before the
load by the pair barrier (`pex_sp`); every other writer of a byte is a thread access of the P
exchange (`pex_cls`), ordered before the store (barrier 9, fewer rounds), after the load (more
rounds), or the store itself (same round, same slot: `wg0Pst_inj`, `peer_store`'s uniqueness). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The warp of a lane of warpgroup 0 and its partner's have one parity. -/
theorem partner_warp_par {g : Nat} {h : Nat} (hp : Pre P L m)
    (hw : warp L g < 4) (hmod : h % L.block = (g % L.block) ^^^ 64) :
    warp L h % 2 = warp L g % 2 := by
  have hwg := warp_tid hp g
  have hwhh := warp_tid hp h
  have hb := hp.block
  have key : ∀ x < 128, (x ^^^ 64) / 32 = x / 32 ^^^ 2 := by decide
  have hg4 : g % L.block / 32 < 4 := by rw [← hwg]; exact hw
  have e1 : h % L.block / 32 = g % L.block / 32 ^^^ 2 := by
    rw [hmod]
    exact key _ (by omega)
  rw [hwhh, hwg, e1, xor2_mod _ hg4]

/-- A thread access of a byte of `pExchange` is at a pc of warpgroup 0's code. -/
private theorem pex_wg0At (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {a : Acc} {w : Bool} {l : Loc} {c : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hi : X.Access (g, k) a w) (hc : a.Covers l)
    (hl : MemRow.LocIn L c .pExchange l) (hcl : c = g / L.block) : Wg0At L g e.pc := by
  subst hcl
  obtain ⟨e', he', hr⟩ := access_region hp hX hFw hi hc hl.1
  rw [he] at he'
  cases he'
  rcases hr with ⟨-, h⟩ | ⟨hat, (h | h | h) | h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨-, r, h | h⟩
  all_goals first
    | exact hat
    | exact absurd (locIn_eq h hl).2 (by simp)

/-- A write at a byte of `pExchange` that is no P store is a peer store, at its place. -/
private theorem pst_of_wr (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc : Nat} {dst : Acc} {ws : List Byte} {l : Loc}
    (hget : X.get (g, k) = some ⟨pc, .wr dst ws⟩) (hat : Wg0At L g pc)
    (hn : ¬ ∃ j < 4, pc = 704 + j) (hc : dst.Covers l)
    (hl : MemRow.LocIn L (g / L.block) .pExchange l) :
    ∃ j < 8, pc = 403 + 10 * j ∧ MemRow.WsAcc L (g / L.block)
      (204800 + 4096 * ((L.tidOf g).x / 32 ^^^ 2) + 16 * ((L.tidOf g).x % 32) + 512 * j) 16
      dst := by
  have hg := V5.Frame.lt_of_get hX hget
  have ht := MemRow.wg0_tid hat.1
  have hm : MemRow.MemEvent (⟨pc, .wr dst ws⟩ : Event) := .inr (.inr (.inl ⟨dst, ws, rfl⟩))
  rcases memRow_wg0 hp hX hFw hg hget hat hm with ⟨a1, b1, h⟩ | ⟨a1, b1, h, -⟩ |
    ⟨a1, b1, h, hw'⟩ | ⟨a1, b1, h, hl' | hst⟩
  · cases h
  · cases h
  · cases h
    rcases hw' with ⟨j, hj, hpc, hw⟩ | ⟨-, hw⟩ | ⟨j, hj, el, hel, hpc, -⟩
    · exact ⟨j, hj, hpc, hw⟩
    · exfalso
      have hrow : MemRow.SharedIn L (g / L.block) .rowMax dst :=
        MemRow.wsAcc_in hw (by simp only [Region.lo]; omega)
          (by simp only [Region.lo, Region.size]; omega)
      exact absurd (locIn_eq (hrow.locIn hc) hl).2 (by simp)
    · exact absurd ⟨j, hj, hpc⟩ hn
  · cases h
    obtain ⟨-, hl', -⟩ := hl'
    obtain ⟨hcs, -⟩ := hc
    have h2 := hl.1
    rw [hl'] at hcs
    rw [h2] at hcs
    cases hcs
  · cases h
    exact absurd (locIn_eq ((MemRow.wg0Stage_in hat.1 hst).locIn hc) hl).2 (by simp)

private theorem pexUse_n9 {t o r n9 np : Nat} {w : Bool} (h : PexUse t w o r n9 np) :
    n9 ≤ 2 * r + 2 := by
  unfold PexUse at h
  omega


/-- **The peer load returns the partner's peer store** (valid rows): the load of lane `g` at pc
`477 + 5 k0` after `r + 1` pair-barrier events returns the bytes `8 el .. 8 el + 7` of the 16-byte
store of the partner at pc `403 + 10 k0` after `r` pair-barrier events (`peer_store`), when every
such store writes sixteen bytes (`hlen`); `el` is the load's element. -/
theorem peer_read_bytes (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) {g k r k0 : Nat} {a : Acc}
    {bs : List (Option Byte)} {kb : Nat} (hw : warp L g < 4) (hk0 : k0 < 8)
    (he : X.get (g, k) = some ⟨477 + 5 * k0, .rd a bs⟩)
    (hnp : ((X.tr g).take k).countP (Execution.isBarId (10 + warp L g % 2)) = r + 1)
    (hkb : kb < (X.tr g).length)
    (hnb : ((X.tr g).take kb).countP (Execution.isBarId (10 + warp L g % 2)) = r + 1)
    (hrR : r < blocksOf P L (g / L.block)) (hv : W0Below P L X (w0Partner L g) g kb)
    (hlen : ∀ j f a' ws, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 →
      f.kind = .wr a' ws → Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) →
      ws.length = 16) :
    ∃ j f a' ws, X.get (w0Partner L g, j) = some f ∧ f.pc = 403 + 10 * k0 ∧
      f.kind = .wr a' ws ∧
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId (10 + warp L g % 2)) = r ∧
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) ∧
      ∃ el < 2, a'.loc.addr + 8 * el = a.loc.addr ∧ bs = ((ws.drop (8 * el)).take 8).map some := by
  have hg := V5.Frame.lt_of_get hX he
  have hkl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hs, hwh, hdiv, hmod⟩ := w0Partner_facts hp hw hg
  obtain ⟨j, f, hf, hfpc, hcj, htc, huniq⟩ := peer_store hp hX hFw hR hw hkb hk0 hnb hrR hv
  generalize hh : w0Partner L g = h at *
  have hpar := partner_warp_par (h := h) hp hw hmod
  have hcjh : ((X.tr h).take j).countP (Execution.isBarId (10 + warp L h % 2)) = r := by
    rw [hpar]; exact hcj
  obtain ⟨fpc, fk⟩ := f
  simp only at hfpc
  obtain ⟨a', ws, hk', hwa'⟩ := wg0_pstAt hp hX hFw hwh hk0 hf (hv j ⟨fpc, fk⟩ hf htc).2 hfpc
  simp only at hk'
  subst hk'
  have hat : Wg0At L g (477 + 5 * k0) := ⟨hw, by omega, by omega⟩
  have hm : MemRow.MemEvent (⟨477 + 5 * k0, .rd a bs⟩ : Event) := .inl ⟨a, bs, rfl⟩
  obtain ⟨el, hel, hwa⟩ : ∃ el < 2, MemRow.WsAcc L (g / L.block)
      (204800 + 4096 * ((L.tidOf g).x / 32) + 16 * ((L.tidOf g).x % 32) + 512 * k0 + 8 * el)
      8 a := by
    rcases memRow_wg0 hp hX hFw hg he hat hm with ⟨a1, b1, h1⟩ | ⟨a1, b1, h1, hr1⟩ |
      ⟨a1, b1, h1, -⟩ | ⟨a1, b1, h1, -⟩
    · cases h1
    · cases h1
      rcases hr1 with ⟨hpc, -⟩ | ⟨k1, hk1, el, hel, hpc, hw1⟩ | ⟨hpc, -⟩
      · try simp only at hpc
        omega
      · try simp only at hpc
        obtain rfl : k1 = k0 := by omega
        exact ⟨el, hel, hw1⟩
      · try simp only at hpc
        omega
    · cases h1
    · cases h1
  have hb0 : L.block = 384 := by have := hp.block; omega
  have hxg : (L.tidOf g).x = g % L.block := by rw [tidOf_x_eq hp, hb0]
  have hxh : tidOf L h = (g % L.block) ^^^ 64 := by
    show (L.tidOf h).x = _
    rw [tidOf_x_eq hp, ← hb0, ← hmod]
  have hdec : ∀ x < 128, (x ^^^ 64) / 32 ^^^ 2 = x / 32 ∧ (x ^^^ 64) % 32 = x % 32 := by decide
  have htg : g % L.block < 128 := by
    have := hwa.2
    have h2 := MemRow.wg0_tid hw
    rw [hxg] at h2
    exact h2
  obtain ⟨hdv, hmd⟩ := hdec _ htg
  obtain ⟨hl1, hs1⟩ := hwa
  obtain ⟨hl2, hs2⟩ := hwa'
  rw [hxg] at hl1
  rw [hxh, hdv, hmd, hdiv] at hl2
  have hsp : a.loc.space = a'.loc.space := by rw [hl1, hl2]; rfl
  have hct : a.loc.cta = a'.loc.cta := by rw [hl1, hl2]; rfl
  have hA : a.loc.addr = a'.loc.addr + 8 * el := by
    rw [hl1, hl2]
    simp only [wsLoc]
    omega
  have hws : ws.length = 16 := hlen j ⟨fpc, .wr a' ws⟩ a' ws hf hfpc rfl htc
  have hcov : ∀ k' < 8, a'.Covers (a.loc.at k') := fun k' hk' => by
    refine ⟨hsp, hct, ?_, ?_⟩ <;> simp only [Loc.at, hs2] <;> omega
  have hMR : X.MemReads (.thread (g, k)) a bs := Or.inl ⟨_, he⟩
  have hMW : X.MemWrites (.thread (h, j)) a' ws := Or.inl ⟨fpc, hf⟩
  have hAr : X.Access (g, k) a false := Or.inl ⟨bs, ⟨_, he⟩, rfl⟩
  have hAw : X.Access (h, j) a' true := Or.inr (Or.inl ⟨ws, ⟨fpc, hf⟩, rfl⟩)
  have hrow : MemRow.SharedIn L (g / L.block) .pExchange a :=
    MemRow.wsAcc_in ⟨hl1, hs1⟩ (by simp only [Region.lo]; omega)
      (by simp only [Region.lo, Region.size]; omega)
  have hloc : ∀ k' < 8, MemRow.LocIn L (g / L.block) .pExchange (a.loc.at k') := fun k' hk' =>
    MemRow.SharedIn.locIn hrow (Acc.covers_at (by omega))
  have hclsR : ∀ k' < 8, ∃ e1, PexCls P L X g k e1 false
      ((a.loc.at k').addr - L.sharedBase - 204800) (a.loc.at k').cta := fun k' hk' =>
    (pex_cls hp hX hFw hAr (Acc.covers_at (by omega)) (hloc k' hk')).imp fun e h => h.1
  have hclsW : ∀ k' < 8, ∃ e1, PexCls P L X h j e1 true ((a.loc.at k').addr - L.sharedBase - 204800)
      (a.loc.at k').cta := fun k' hk' =>
    (pex_cls hp hX hFw hAw (hcov k' hk') (hloc k' hk')).imp fun e h => h.1
  have hn9r : ((X.tr g).take k).countP (Execution.isBarId 9) = 2 * r + 1 := by
    obtain ⟨e1, hc1⟩ := hclsR 0 (by omega)
    obtain ⟨r0, -, hu, -⟩ := hc1.use
    unfold PexUse at hu
    rcases hu with ⟨h1, -⟩ | ⟨-, h2, h3, -⟩ | ⟨h1, -⟩
    · cases h1
    · omega
    · cases h1
  have hn9s : ((X.tr h).take j).countP (Execution.isBarId 9) = 2 * r + 1 := by
    obtain ⟨e1, hc1⟩ := hclsW 0 (by omega)
    obtain ⟨r0, -, hu, -⟩ := hc1.use
    have he1 : e1 = ⟨fpc, .wr a' ws⟩ := Option.some.inj (hc1.get.symm.trans hf)
    unfold PexUse at hu
    rcases hu with ⟨-, h2, h3, -⟩ | ⟨h1, -⟩ | ⟨-, h2, h3, -⟩
    · omega
    · cases h1
    · obtain ⟨j', hj', hpc'⟩ := (hc1.ostPc rfl).mp (by omega)
      rw [he1] at hpc'
      simp only at hpc'
      omega
  have hv' : ∀ k' < a.size, ByteCausality L X (a.loc.at k') (.thread (h, j)) (.thread (g, k)) :=
    fun k' hk' => by
    obtain ⟨e1, hc1⟩ := hclsR k' (by omega)
    obtain ⟨e2, hc2⟩ := hclsW k' (by omega)
    exact .direct (.of_base L (pex_sp hp hX hFw hR hc2 hc1 rfl rfl (by rw [hn9s, hn9r])))
  have hnbr : Execution.isBarId 9 (⟨477 + 5 * k0, .rd a bs⟩ : Event) = false := by
    simp [Execution.isBarId]
  have hall : ∀ k' < a.size, ∀ w' dst' bytes, X.MemWrites w' dst' bytes →
      dst'.Covers (a.loc.at k') → w' = .thread (h, j) ∨
        ByteCausality L X (a.loc.at k') w' (.thread (h, j)) ∨
        ByteCausality L X (a.loc.at k') (.thread (g, k)) w' := by
    intro k' hk' w' dst' bytes hMW' hc'
    have hk8 : k' < 8 := by omega
    have hl := hloc k' hk8
    have hI := hMW'.intent
    cases w' with
    | async i q =>
      exfalso
      obtain ⟨gi, ki⟩ := i
      rcases async_region hp hX hFw hI hc' hl.1 with ⟨b, h1⟩ | ⟨hr', pc, bb, s1, acc, mask,
        idx, hget, hbb, hat', hp', hfp⟩ | ⟨b, h1, -⟩
      · exact absurd (locIn_eq h1 hl).2 (by simp)
      · subst hp'
        cases hI.1
      · exact absurd (locIn_eq h1 hl).2 (by simp)
    | thread x =>
      obtain ⟨g', k''⟩ := x
      have hacc : X.Access (g', k'') dst' true := hI
      obtain ⟨e', hcls, hwr'⟩ := pex_cls hp hX hFw hacc hc' hl
      obtain ⟨r', hr'R, hu', -⟩ := hcls.use
      have hg' := V5.Frame.lt_of_get hX hcls.get
      have hcta' : g' / L.block = g / L.block := by
        have := hcls.cta
        rw [hl1] at this
        exact this.symm
      have hk2 : k'' < (X.tr g').length := (List.getElem?_eq_some_iff.mp hcls.get).1
      have hb' := pexUse_n9 hu'
      rcases Nat.lt_trichotomy (((X.tr g').take k'').countP (Execution.isBarId 9)) (2 * r + 1)
        with hlt | heq | hgt
      · right; left
        have hj2 : j < (X.tr h).length := (List.getElem?_eq_some_iff.mp hf).1
        exact .direct (.of_base L (bar9_order hp hX hFw hR ⟨hg', V5.Frame.lt_of_get hX hf,
          by rw [hcta', hdiv]⟩ hcls.warp hcls.get hcls.n9 hj2 (by rw [hn9s]; exact hlt)
          (by omega)))
      · left
        obtain ⟨bs', pc'', hget''⟩ := hwr' rfl
        have he' : e' = ⟨pc'', .wr dst' bs'⟩ := Option.some.inj (hcls.get.symm.trans hget'')
        have hodd : ¬ ∃ j' < 4, pc'' = 704 + j' := fun hex => by
          have := (hcls.ostPc rfl).mpr (by rw [he']; exact hex)
          omega
        have hat'' := pex_wg0At hp hX hFw hget'' hacc hc' hl hcta'.symm
        obtain ⟨j', hj', hpc', hwa''⟩ := pst_of_wr hp hX hFw hget'' hat'' hodd hc'
          (by rw [hcta']; exact hl)
        have hcnt' := hu'
        unfold PexUse at hcnt'
        rcases hcnt' with ⟨-, h2, h3, -⟩ | ⟨h1, -⟩ | ⟨-, h2, -⟩
        swap
        · cases h1
        swap
        · omega
        obtain ⟨hl3, hs3⟩ := hwa''
        obtain ⟨-, -, hc1, hc2⟩ := hc'
        rw [hl3] at hc1 hc2
        rw [hs3] at hc2
        simp only [wsLoc, Loc.at] at hc1 hc2
        have hA' : a'.loc.addr = L.sharedBase + (204800 + 4096 * (g % L.block / 32) +
            16 * (g % L.block % 32) + 512 * k0) := by rw [hl2]; rfl
        have ht1 := MemRow.wg0_tid hat''.1
        have ht2 : (g % L.block) ^^^ 64 < 128 := by
          have := MemRow.wg0_tid hwh
          have h3 : (L.tidOf h).x = (g % L.block) ^^^ 64 := hxh
          omega
        obtain ⟨ht'', hjk⟩ := MemRow.wg0Pst_inj (t := (L.tidOf g').x) (t' := (g % L.block) ^^^ 64)
          ht1 ht2 hj' hk0 (by omega)
        have hg'' : g' = h := by
          have h1 : g' % L.block = h % L.block := by
            have := tidOf_x_eq hp g'
            rw [hmod, ← ht'', this, hb0]
          have h4 : g' / L.block = h / L.block := by rw [hcta', hdiv]
          calc g' = L.block * (g' / L.block) + g' % L.block := (Nat.div_add_mod _ _).symm
            _ = L.block * (h / L.block) + h % L.block := by rw [h4, h1]
            _ = h := Nat.div_add_mod _ _
        subst hg''
        have hpc3 : e'.pc = 403 + 10 * k0 := by rw [he']; simp only; omega
        rw [hpar] at h3
        rw [huniq k'' e' hcls.get (fun _ h => by rw [he'] at h; cases h) hpc3 (by omega)]
      · right; right
        exact .direct (.of_base L (bar9_order hp hX hFw hR ⟨hg, hg', by rw [hcta']⟩ hw he
          hnbr hk2 (by rw [hn9r]; exact hgt) (by omega)))
  have hbl : bs.length = a.size := (hX.rf _ a bs hMR).1
  have hbytes : bs = ((ws.drop (8 * el)).take 8).map some := by
    apply List.ext_getElem?
    intro k'
    by_cases hk' : k' < 8
    · have hk'' : k' < a.size := by omega
      have h1 := read_byte_of_last_write_ordered hX hMR hk'' hMW (hcov k' hk') (hv' k' hk'')
        (hall k' hk'')
      rw [h1]
      have hi : 8 * el + k' < ws.length := by omega
      have hidx : (a.loc.at k').addr - a'.loc.addr = 8 * el + k' := by
        simp only [Loc.at]
        omega
      unfold wbyte
      rw [hidx]
      simp [hk', List.getElem?_eq_getElem hi]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  exact ⟨j, ⟨fpc, .wr a' ws⟩, a', ws, hf, hfpc, rfl, hcj, htc, el, hel, hA.symm, hbytes⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The peer reads of a finished block are the partner's low words

The two reads at the peer pc `477 + 5 k0` of a finished block are the elements 0 and 1 of the
lane's slot (`w0_peer_events`), each reading the pair of the partner's low words at the partner's
store of the block (`peer_read_value`; the store is unique, `peer_store`): the block's peer pair
`k0` is the two pairs of the partner's words `4 k0 .. 4 k0 + 3`. -/

/-! # The peer load reads the partner's low words

The load of lane `g` at pc `477 + 5 k0` after `r + 1` pair-barrier events reads, as the value
`w0RdVal`, the pair of the partner's low words `4 k0 + 2 el` and `4 k0 + 2 el + 1` of its block in
progress at the peer store (`peer_read_value`), when the low words are `f32` numbers
(`hfl`) and the low half is loaded at the store (`hne`): `peer_read_bytes` (the load returns the
store's bytes `8 el .. 8 el + 7`) and `w0_pst_value` (the store writes the pack of the words). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The bytes of a pair are the first's and the second's. -/
theorem toBytes_pair (a b : Value) : (Value.pair a b).toBytes = a.toBytes ++ b.toBytes := by
  simp only [Value.toBytes, Value.bytes]
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    simp [Value.byteAt, List.mem_range.mp hk]
  · refine List.map_congr_left fun k hk => ?_
    simp [Value.byteAt]

/-- The bytes of a pair of `f32` numbers read back give the pair. -/
theorem rebuild_pair_float (x y : ℝ) :
    rebuild 3 ((Value.pair (.float .f32 x) (.float .f32 y)).toBytes.map some) =
      .ok (.pair (.float .f32 x) (.float .f32 y)) := by
  simp [Value.toBytes, Value.bytes, Value.byteAt, List.range_succ, FloatFmt.bytes, rebuild,
    rebuild.halves, intByte]
  rfl

/-- **The peer load reads the partner's low words** (valid rows): the load of lane `g` at pc
`477 + 5 k0` after `r + 1` pair-barrier events reads the pair of the low words `4 k0 + 2 el` and
`4 k0 + 2 el + 1` of the partner's block in progress at its peer store at pc `403 + 10 k0`
(after `r` pair-barrier events), `el` the load's element (`a'.loc.addr + 8 el = a.loc.addr`). -/
theorem peer_read_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) {g k r k0 : Nat} {a : Acc}
    {bs : List (Option Byte)} {kb : Nat} (hw : warp L g < 4) (hk0 : k0 < 8)
    (he : X.get (g, k) = some ⟨477 + 5 * k0, .rd a bs⟩)
    (hnp : ((X.tr g).take k).countP (Execution.isBarId (10 + warp L g % 2)) = r + 1)
    (hkb : kb < (X.tr g).length)
    (hnb : ((X.tr g).take kb).countP (Execution.isBarId (10 + warp L g % 2)) = r + 1)
    (hrR : r < blocksOf P L (g / L.block)) (hv : W0Below P L X (w0Partner L g) g kb)
    (hne : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 →
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) →
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo ≠ [])
    (hfl : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 →
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) → ∀ c < 32, ∃ x : ℝ,
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD c (.pred false) =
        .float .f32 x) :
    ∃ j f el, X.get (w0Partner L g, j) = some f ∧ f.pc = 403 + 10 * k0 ∧
      ((X.tr (w0Partner L g)).take j).countP (Execution.isBarId (10 + warp L g % 2)) = r ∧
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) ∧
      el < 2 ∧ (∃ a' ws, f.kind = .wr a' ws ∧ a'.loc.addr + 8 * el = a.loc.addr) ∧
      w0RdVal ⟨477 + 5 * k0, .rd a bs⟩ = some (.pair
        ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 2 * el)
          (.pred false))
        ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 2 * el + 1)
          (.pred false))) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
  have hwords : ∀ j f a' ws, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 →
      f.kind = .wr a' ws → Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) →
      ∃ x0 x1 x2 x3 : ℝ, ws = (Value.pair
        (.pair (.float .f32 x0) (.float .f32 x1))
        (.pair (.float .f32 x2) (.float .f32 x3))).toBytes ∧
        (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0) (.pred false) =
          .float .f32 x0 ∧
        (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 1) (.pred false) =
          .float .f32 x1 ∧
        (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 2) (.pred false) =
          .float .f32 x2 ∧
        (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 3) (.pred false) =
          .float .f32 x3 := by
    intro j f a' ws hf hpc hk htc
    have hws := w0_pst_value hp hX hFw hwh hf hk0 hpc
      (Wg0.W0Valid.take_le (hv j f hf htc).1 (Nat.le_succ j)) (hne j f hf hpc htc) a' ws hk
    obtain ⟨x0, h0⟩ := hfl j f hf hpc htc (4 * k0) (by omega)
    obtain ⟨x1, h1⟩ := hfl j f hf hpc htc (4 * k0 + 1) (by omega)
    obtain ⟨x2, h2⟩ := hfl j f hf hpc htc (4 * k0 + 2) (by omega)
    obtain ⟨x3, h3⟩ := hfl j f hf hpc htc (4 * k0 + 3) (by omega)
    rw [h0, h1, h2, h3] at hws
    exact ⟨x0, x1, x2, x3, hws, h0, h1, h2, h3⟩
  have hlen : ∀ j f a' ws, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 →
      f.kind = .wr a' ws → Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) →
      ws.length = 16 := by
    intro j f a' ws hf hpc hk htc
    obtain ⟨x0, x1, x2, x3, hws, -⟩ := hwords j f a' ws hf hpc hk htc
    rw [hws]
    simp [Value.toBytes, Value.bytes, FloatFmt.bytes]
  obtain ⟨j, f, a', ws, hf, hfpc, hk, hcj, htc, el, hel, hA, hbs⟩ :=
    peer_read_bytes hp hX hFw hR hw hk0 he hnp hkb hnb hrR hv hlen
  obtain ⟨x0, x1, x2, x3, hws, h0, h1, h2, h3⟩ := hwords j f a' ws hf hfpc hk htc
  refine ⟨j, f, el, hf, hfpc, hcj, htc, hel, ⟨a', ws, hk, hA⟩, ?_⟩
  have hl2 : ∀ u v : ℝ, (Value.pair (.float .f32 u) (.float .f32 v)).toBytes.length = 8 := by
    intro u v
    simp [Value.toBytes, Value.bytes, FloatFmt.bytes]
  rw [hws, toBytes_pair] at hbs
  simp only [w0RdVal]
  interval_cases el
  · rw [Nat.mul_zero, List.drop_zero, List.take_left' (hl2 x0 x1)] at hbs
    rw [hbs, rebuild_pair_float]
    simp only [Nat.mul_zero, Nat.add_zero, h0, h1]
    rfl
  · rw [Nat.mul_one, List.drop_left' (hl2 x0 x1), List.take_of_length_le (by rw [hl2]) ] at hbs
    rw [hbs, rebuild_pair_float]
    simp only [Nat.mul_one, h2, h3]
    rfl

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}


/-- The count facts of a peer read: the read's pair-barrier count is one more than the closed
blocks of its prefix, a ring round below the block count. -/
theorem peer_cnt (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hw : warp L g < 4) {k0 j : Nat} {a : Acc}
    {bs : List (Option Byte)} (hk0 : k0 < 8) (he : X.get (g, j) = some ⟨477 + 5 * k0, .rd a bs⟩) :
    ∃ r < blocksOf P L (g / L.block), r = w0Closed ((X.tr g).take j) ∧
      ((X.tr g).take j).countP (Execution.isBarId (10 + warp L g % 2)) = r + 1 := by
  obtain ⟨r, hrR, -, h2, -, hb⟩ := pex_cnt hp hX hFw (fun _ h => by cases h) he (by omega) hw
    (.inl ⟨k0, hk0, .inr rfl⟩)
  obtain ⟨-, h2'⟩ := h2 (by omega) (by omega)
  have := w0Closed_of_ring hp hX hFw hw (fun b => (hb b).2) (noUbBefore_of_get hX he)
  exact ⟨r, hrR, by omega, h2'⟩

theorem peer_pair_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) (hw : warp L g < 4)
    {N kb K0 k0 : Nat} (hvg : W0Valid P.scale ((X.tr g).take N)) (hk0 : k0 < 8)
    (hN : K0 ≤ N + 1) (hkb : kb < (X.tr g).length)
    (hn2 : 2 ≤ ((w0Scan ((X.tr g).take K0)).2.filter fun e =>
      e.pc = 477 + 5 * k0 && (w0RdVal e).isSome).length) (hal : LaneUbFree X g K0)
    (hnb : ((X.tr g).take kb).countP (Execution.isBarId (10 + warp L g % 2)) =
      w0Closed ((X.tr g).take K0) + 1)
    (hv : W0Below P L X (w0Partner L g) g kb)
    (hne : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 →
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) →
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo ≠ [])
    (hfl : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 →
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) → ∀ c < 32, ∃ x : ℝ,
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD c (.pred false) =
        .float .f32 x) :
    ∃ j f, X.get (w0Partner L g, j) = some f ∧ f.pc = 403 + 10 * k0 ∧
      Relation.TransGen (TcMma.TcStep L X) (w0Partner L g, j) (g, kb) ∧
      w0Closed ((X.tr (w0Partner L g)).take j) = w0Closed ((X.tr g).take K0) ∧
      w0Peer (w0Fin ((X.tr g).take K0)).2 k0 =
        (.pair ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0) (.pred false))
          ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 1) (.pred false)),
         .pair ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 2)
            (.pred false))
          ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 3)
            (.pred false))) := by
  obtain ⟨j0, j1, x, y, a0, b0, a1, b1, hj0, hj1, hg0, hg1, hc0, hc1, hk0', hk1', hp0, hp1, hw0,
    hw1, hpeer⟩ := w0_peer_events hp hX hFw hw hvg hk0 hN hn2 hal
  have hg := V5.Frame.lt_of_get hX hg0
  obtain ⟨-, hwh, hdiv, hmod⟩ := w0Partner_facts hp hw hg
  have hpar := partner_warp_par (h := w0Partner L g) hp hw hmod
  obtain ⟨pcx, kx⟩ := x
  obtain ⟨pcy, ky⟩ := y
  simp only at hk0' hk1' hp0 hp1
  subst hk0' hk1' hp0 hp1
  obtain ⟨r0, hr0, hr0e, hnp0⟩ := peer_cnt hp hX hFw hw hk0 hg0
  obtain ⟨r1, hr1, hr1e, hnp1⟩ := peer_cnt hp hX hFw hw hk0 hg1
  have hnb' : ((X.tr g).take kb).countP (Execution.isBarId (10 + warp L g % 2)) = r0 + 1 := by
    rw [hnb, hr0e, hc0]
  obtain ⟨js, fs, hfs, hfspc, hcs, htcs, huniq⟩ :=
    peer_store hp hX hFw hR hw hkb hk0 hnb' hr0 hv
  obtain ⟨jp0, f0, el0, hf0, hf0pc, hcn0, htc0, hel0, ⟨a', ws, hkf0, hA0⟩, hval0⟩ :=
    peer_read_value hp hX hFw hR hw hk0 hg0 hnp0 hkb hnb' hr0 hv hne hfl
  obtain ⟨jp1, f1, el1, hf1, hf1pc, hcn1, htc1, hel1, ⟨a'', ws', hkf1, hA1⟩, hval1⟩ :=
    peer_read_value hp hX hFw hR hw hk0 hg1 (by rw [hnp1, hr1e, hr0e, hc1, hc0]) hkb hnb' hr0
      hv hne hfl
  have hj0e : jp0 = js := huniq jp0 f0 hf0 (fun _ h => by rw [hkf0] at h; cases h) hf0pc hcn0
  have hj1e : jp1 = js := huniq jp1 f1 hf1 (fun _ h => by rw [hkf1] at h; cases h) hf1pc hcn1
  subst hj0e hj1e
  rw [hf0] at hf1
  cases hf1
  rw [hkf0] at hkf1
  simp only [Kind.wr.injEq] at hkf1
  obtain ⟨rfl, -⟩ := hkf1
  obtain ⟨hl0, -⟩ := hw0
  obtain ⟨hl1, -⟩ := hw1
  have ha0 : a0.loc.addr = L.sharedBase + (204800 + 4096 * (tidOf L g / 32) +
      16 * (tidOf L g % 32) + 512 * k0 + 8 * 0) := by rw [hl0]; rfl
  have ha1 : a1.loc.addr = L.sharedBase + (204800 + 4096 * (tidOf L g / 32) +
      16 * (tidOf L g % 32) + 512 * k0 + 8 * 1) := by rw [hl1]; rfl
  have he0 : el0 = 0 := by omega
  have he1 : el1 = 1 := by omega
  subst he0 he1
  refine ⟨_, f0, hf0, hf0pc, htc0, ?_, ?_⟩
  · obtain ⟨r', hrR', h1', -, -, hb'⟩ := pex_cnt hp hX hFw
      (fun _ h => by rw [hkf0] at h; cases h) hf0 (by omega) hwh
      (.inl ⟨k0, hk0, .inl hf0pc⟩)
    obtain ⟨-, hnpp⟩ := h1' (by omega)
    rw [hpar] at hnpp
    have := w0Closed_of_ring hp hX hFw hwh (fun b => (hb' b).2) (noUbBefore_of_get hX hf0)
    omega
  · rw [hpeer, w0A0_of_rdVal hval0]
    simp only [hval1, Option.getD_some]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at *

/-- **The peer reads of a finished block** with whole valid traces of the lane and its partner. -/
theorem peer_pair (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) (hw : warp L g < 4)
    (hvg : W0Trace P X g) (hv : W0Trace P X (w0Partner L g)) {K0 k0 : Nat} (hk0 : k0 < 8)
    (hOk : W0PeerOk ((w0Words (w0Fin ((X.tr g).take K0)).2).pw k0))
    (hne : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 →
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo ≠ [])
    (hfl : ∀ j f, X.get (w0Partner L g, j) = some f → f.pc = 403 + 10 * k0 → ∀ c < 32, ∃ x : ℝ,
      (w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD c (.pred false) =
        .float .f32 x) :
    ∃ j f, X.get (w0Partner L g, j) = some f ∧ f.pc = 403 + 10 * k0 ∧
      w0Closed ((X.tr (w0Partner L g)).take j) = w0Closed ((X.tr g).take K0) ∧
      w0Peer (w0Fin ((X.tr g).take K0)).2 k0 =
        (.pair ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0) (.pred false))
          ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 1) (.pred false)),
         .pair ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 2)
            (.pred false))
          ((w0Words (w0Fin ((X.tr (w0Partner L g)).take j)).2).lo.getD (4 * k0 + 3)
            (.pred false))) := by
  have hn2 := w0_peer_len hk0 hOk
  obtain ⟨j0, j1, x, y, a0, b0, a1, b1, hj0, hj1, hg0, hg1, hc0, hc1, hk0', hk1', hp0, hp1, hw0,
    hw1, hpeer⟩ := w0_peer_events hp hX hFw hw (hvg.take (j := K0)) hk0 (Nat.le_succ K0) hn2 hnu
  obtain ⟨pcx, kx⟩ := x
  simp only at hk0' hp0
  subst hk0' hp0
  obtain ⟨r0, -, hr0e, hnp0⟩ := peer_cnt hp hX hFw hw hk0 hg0
  have hkb : j0 < (X.tr g).length := (List.getElem?_eq_some_iff.mp hg0).1
  obtain ⟨j, f, hf, hpc, -, hcl, hpe⟩ := peer_pair_at hp hX hFw hR hw
    (hvg.take (j := K0)) hk0 (Nat.le_succ K0) hkb hn2 hnu (by rw [hnp0, hr0e, hc0])
    (fun j' f' hf' _ => ⟨hv.take (j' + 1), noUb_kind hnu hf'⟩) (fun j f hf hpc _ => hne j f hf hpc)
    (fun j f hf hpc _ => hfl j f hf hpc)
  exact ⟨j, f, hf, hpc, hcl, hpe⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end

end

section

section
section

-- domain: valid-rows
public section

/-! # The two lanes of a row carry its row sum

At its epilogue read (pc 1157) a lane of warpgroup 0 has finished all the CTA's blocks, and its
carried sum `l` with its carried maximum `m` is the sum of the weights of its 32 columns of each
block (`w0_lane_sum`: `ScoreRead` and `MaskRead` make the weights those of the reference's slots).
The lane and its partner (the other half of the columns) carry the same maximum (`vote_agree`), so
`(l + l') 2 ^ m` is the sum of the weights of all 64 columns of all blocks, the row sum
(`w0_pair_sum`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Valid rows give a valid trace to every lane of warpgroup 0**, launched or not. -/
theorem w0Trace_of_rows (hV : W0Rows P L X) (hX : Consistent L kernel Assumptions.all m X)
    {y : Nat} (hw : warp L y < 4) : W0Trace P X y := by
  by_cases hy : y < L.threads
  · exact hV y hy (by simp only [warp] at hw; omega)
  · have hnil : X.tr y = [] := by
      rcases hl : X.tr y with _ | ⟨e, l⟩
      · rfl
      · exfalso
        have : X.get (y, 0) = some e := by simp [Execution.get, hl]
        exact hy (V5.Frame.lt_of_get hX this)
    exact ⟨fun j _ => by simp [hnil, W0Now, w0Fin],
      fun j _ => Or.inl (by simp [hnil, w0Fin]),
      fun j _ => ⟨Or.inl (by simp [hnil, w0SkWord, w0NegInf]),
        Or.inl (by simp [hnil, w0Scan, w0EpiPe, w0Last]),
        Or.inl (by simp [hnil, w0Scan, w0EpiO, w0Last]),
        fun v hv => by simp [hnil, w0SkRaw] at hv⟩⟩

/-- **A lane's carried sum is its weights** (valid rows): at the lane's epilogue read, with all
the CTA's blocks finished. -/
theorem w0_lane_sum (hp : Pre P L m) (hV : W0Rows P L X) (hS : ScoreRead P L X hV)
    (hM : MaskRead P L X hV) {y k : Nat} {ev : Event} (hy : y < L.threads)
    (he : X.get (y, k) = some ev) (hpc : ev.pc = 1157)
    (hn : (w0Fin ((X.tr y).take k)).1.length = blocksOf P L (y / L.block)) :
    (w0Carry P.scale (w0Fin ((X.tr y).take k)).1).2 *
        (2 : ℝ) ^ (w0Carry P.scale (w0Fin ((X.tr y).take k)).1).1 =
      ∑ t ∈ Finset.range (Result.blocks P (w0Batch L y)), ∑ i ∈ Finset.range 32,
        Result.blockWeight P (w0Batch L y) (w0Query L y) (w0Head L y) t
          (32 * w0Half L y + i) := by
  rw [w0Carry_sum]
  have hb : (w0Fin ((X.tr y).take k)).1.length = Result.blocks P (w0Batch L y) := by
    rw [hn, blocksOf_eq hp]
    rfl
  rw [w0SumWt_eq _ _ (fun t => ∑ i ∈ Finset.range 32, Result.blockWeight P (w0Batch L y)
    (w0Query L y) (w0Head L y) t (32 * w0Half L y + i)) ?_, hb]
  intro t seg hseg
  unfold w0BlockWt
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  unfold Result.blockWeight
  rw [← w0BlockExtra_eq, ← w0BlockSlot_eq]
  exact w0Wt_eq_weight rfl (hS y k ev hy he hpc t seg hseg i hi')
    (hM y k ev hy he hpc t seg hseg i hi')

/-- **The pair's carried sums are the row sum** (valid rows, complete): the lane `g` below thread
64 and its partner, at their epilogue reads, carry the same maximum `m`, and `(l + l') 2 ^ m` is the
row sum of the lane's row. -/
theorem w0_pair_sum (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) (hC : Complete L X)
    (hV : W0Rows P L X) (hS : ScoreRead P L X hV) (hM : MaskRead P L X hV) {g k kq : Nat}
    {ev ev' : Event} (hw : warp L g < 4) (hg : g < L.threads) (hlow : tidOf L g < 64)
    (he : X.get (g, k) = some ev) (hpc : ev.pc = 1157)
    (he' : X.get (w0Partner L g, kq) = some ev') (hpc' : ev'.pc = 1157)
    (hn : (w0Fin ((X.tr g).take k)).1.length = blocksOf P L (g / L.block))
    (hn' : (w0Fin ((X.tr (w0Partner L g)).take kq)).1.length = blocksOf P L (g / L.block)) :
    (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1 =
        (w0Carry P.scale (w0Fin ((X.tr (w0Partner L g)).take kq)).1).1 ∧
      ((w0Carry P.scale (w0Fin ((X.tr g).take k)).1).2 +
          (w0Carry P.scale (w0Fin ((X.tr (w0Partner L g)).take kq)).1).2) *
        (2 : ℝ) ^ (w0Carry P.scale (w0Fin ((X.tr g).take k)).1).1 =
      rowSum P (w0Batch L g) (w0Query L g) (w0Head L g) := by
  obtain ⟨⟨hpt, -, -⟩, hwh, hdiv, hmod⟩ := w0Partner_facts hp hw hg
  have hV' : ∀ y, warp L y < 4 → W0Trace P X y := fun y hy => w0Trace_of_rows hV hX hy
  have hag := vote_agree hp hX hFw hnu hR hC hV' hw hg hn hn'
  have h1 := w0_lane_sum hp hV hS hM hg he hpc hn
  have h2 := w0_lane_sum hp hV hS hM hpt he' hpc' (by rw [hdiv]; exact hn')
  have hx := tidOf_x_eq hp g
  have hxp := tidOf_x_eq hp (w0Partner L g)
  have hb : L.block = 384 := by have := hp.block; omega
  have hlow' : g % 384 < 64 := by simp only [tidOf, hx] at hlow; exact hlow
  have hxor : (g % 384) ^^^ 64 = g % 384 + 64 := by
    have := xor64_of_lt (g % 384) (by omega)
    simpa [hlow'] using this
  have hxp' : (L.tidOf (w0Partner L g)).x = g % 384 + 64 := by
    rw [hxp, ← hb, hmod, hb, hxor]
  have hbat : w0Batch L (w0Partner L g) = w0Batch L g := by unfold w0Batch; rw [hdiv]
  have hqu : w0Query L (w0Partner L g) = w0Query L g := by unfold w0Query; rw [hdiv]
  have hhd : w0Head L (w0Partner L g) = w0Head L g := by
    unfold w0Head; rw [hxp', hx]; omega
  have hh0 : w0Half L g = 0 := by unfold w0Half; rw [hx]; omega
  have hh1 : w0Half L (w0Partner L g) = 1 := by unfold w0Half; rw [hxp']; omega
  rw [hbat, hqu, hhd, hh1] at h2
  rw [hh0] at h1
  refine ⟨hag, ?_⟩
  rw [add_mul, h1, hag, h2, ← Finset.sum_add_distrib]
  obtain ⟨-, -, -, htopk, hextra⟩ := len_words hp (g / L.block)
  have hrow : rowOf L (g / L.block) = w0Batch L g := rfl
  rw [hrow] at htopk hextra
  rw [← Result.sum_blockWeight_eq_rowSum P _ (w0Query L g) (w0Head L g) htopk hextra]
  refine Finset.sum_congr rfl fun t _ => ?_
  have := Finset.sum_range_add (fun j => Result.blockWeight P (w0Batch L g) (w0Query L g)
    (w0Head L g) t j) 32 32
  simp only [Result.topkBlock] at this ⊢
  rw [show (64 : Nat) = 32 + 32 from rfl, this]
  simp

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The LSE word a lane stores is its row's

A complete lane `g` of warpgroup 0 below thread 64 makes its LSE store (pc 1178), and the bytes it
writes are the word of the epilogue (`w0_lse_value_free`) from the lane's carried statistics and
the partner's carried sum (`rmax_peer_sum`). With the pair's weights the row sum (`w0_pair_sum`)
the word is `+inf` for an empty row and the Spec's `lse` otherwise (`w0LseV_row`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The LSE store of a lane** (valid rows, complete): lane `g` below thread 64 stores at pc 1178
the `+inf` word if its row's sum is zero, and the Spec's `lse` otherwise. -/
theorem w0_lse_row (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) (hC : Complete L X)
    (hV : W0Rows P L X) (hS : ScoreRead P L X hV) (hM : MaskRead P L X hV) {g : Nat}
    (hw : warp L g < 4) (hg : g < L.threads) (hlow : tidOf L g < 64) :
    ∃ k a bs, X.get (g, k) = some ⟨1178, .wr a bs⟩ ∧
      ((rowSum P (w0Batch L g) (w0Query L g) (w0Head L g) = 0 ∧
        bs = (Value.bits 32 (BitVec.ofNat 64 2139095040)).toBytes) ∨
      (rowSum P (w0Batch L g) (w0Query L g) (w0Head L g) ≠ 0 ∧
        bs = (Value.float .f32 (lse P (w0Batch L g) (w0Query L g) (w0Head L g))).toBytes)) := by
  obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
  have hvg := w0Trace_of_rows hV hX hw
  have hvh := w0Trace_of_rows hV hX hwh
  obtain ⟨k, a, bs, hk⟩ := w0_lse_exists hp hX hFw hnu hw hvg hlow hC hg
  obtain ⟨kp, f, a', bs', rP, kq, e', hf, hf1157, hfk, hkp, hfirst, he', hpc', hlenq, hrd,
    hcarL, hcarQ, hlenL⟩ := rmax_peer_sum hp hX hFw hnu hR hw hvg hvh hC hk (by simp) (by simp)
  have hKl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp hk).1
  have hfinEq := w0_fin_epi hp hX hFw hw hvg hf hf1157 hfk hkp hKl hfirst
  have hlenp := w0_len_epi hp hX hFw hw hf (noUb_kind hnu hf) (Or.inr hf1157)
  have hbytes := w0_lse_value_free hp hX hFw hw hvg hk rfl hf hf1157 hfk hkp hfirst
    (w0Carry_nonneg _ _) hrd a bs rfl
  have hpair := w0_pair_sum hp hX hFw hnu hR hC hV hS hM hw hg hlow hf hf1157 he' hpc' hlenp
    hlenq
  rw [← hfinEq] at hpair
  obtain ⟨hag, hsum⟩ := hpair
  refine ⟨k, a, bs, hk, ?_⟩
  rw [hbytes]
  unfold w0EpiLse
  rw [hcarL]
  have hbot : rP = ⊥ → rowSum P (w0Batch L g) (w0Query L g) (w0Head L g) = 0 := by
    intro hb
    rw [← hsum, add_mul, hag]
    have h1 := w0Carry_sum P.scale (w0Fin ((X.tr g).take k)).1
    have h2 := w0Carry_sum P.scale (w0Fin ((X.tr (w0Partner L g)).take kq)).1
    rw [hag] at h1
    have hsc : 0 < P.scale := hp.scalePos
    rw [h1, h2, w0MxCarry_bot hsc _ (hcarL.trans hb), w0MxCarry_bot hsc _ (hcarQ.trans hb)]
    simp
  have := w0LseV_row (r := rP) (w0Carry_nonneg P.scale (w0Fin ((X.tr g).take k)).1)
    (w0Carry_nonneg P.scale (w0Fin ((X.tr (w0Partner L g)).take kq)).1) hsum hbot
  rcases this with ⟨h0, hv⟩ | ⟨h0, hv⟩
  · left
    exact ⟨h0, by rw [hv]⟩
  · right
    exact ⟨h0, by rw [hv]; rfl⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end

section
section

-- domain: complete
public section

/-! # An output slot's byte is the staging store's byte

In a complete execution, the byte a tensor store writes at a slot is the byte it read from its
shared source (`TensorStore.CopyOk`), and the read returns the byte of the one staging store of
warpgroup 0 covering it: the staging store is before the read (`out_pub_stage`), a dequant lane's
store of the byte is before the staging store (`dq_stage`), and a second staging store of the
byte is the first (`wg0_stage_once`), so the staging store is the last write ordered before the
read (`Consistent.store_read_byte`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
  (hnu : ¬ HasUb X) (hBar : BarRows P L X) (hO : OutRows P L X)
include hp hX hFw hR hI hB hN hnu hBar hO

/-- **A tensor store's slot byte is a staging store's byte**: the slot `(x, y, z)` of the
store at `(g, k)` has a global byte `lw` and reads `lsrc`; the store writes there the byte `b`
that the one staging store of warpgroup 0 covering `lsrc` wrote (`some b = wbyte ac bs lsrc`). -/
theorem out_slot_byte (hC : Complete L X) {g k pcT addr x y z : Nat} {s : TensorStore.Spec}
    {lsrc lw : Loc} (hT : X.get (g, k) = some ⟨pcT, .tensorStore addr s⟩)
    (hat : Wg0At L g pcT) (hrl : TensorStore.readLoc s x y z = some lsrc)
    (hwl : TensorStore.writeLoc s x y z = some lw) :
    ∃ b gS kS pcS ac bs, X.MemWrites (.async (g, k) (.write (.store x y z)))
        ⟨lw, 1, false, false, .cta, 0, false⟩ [b] ∧
      X.get (gS, kS) = some ⟨pcS, .wr ac bs⟩ ∧ Wg0At L gS pcS ∧ MemRow.Wg0Stage L gS pcS ac ∧
      ac.Covers lsrc ∧ some b = wbyte ac bs lsrc := by
  have hi : X.TensorStoreIssue (g, k) addr s := ⟨pcT, hT⟩
  obtain ⟨-, -, hred⟩ := tensorStoreForm hX hi
  obtain ⟨o, b, ho, hwb, hmw⟩ := Complete.store_write hX hC hi hwl
  obtain ⟨c0, hc0, -, hsp, hcta, hlo, hhi⟩ := wg0_store_read hp hX hFw hT hat rfl hrl
  obtain ⟨hw2, -, -⟩ := tensor_store_origin hp hX hFw hnu hi
  have hloc : MemRow.LocIn L (g / L.block) (.dequant 1) lsrc := by
    refine ⟨hsp, hcta, ?_, ?_⟩ <;> simp only [Region.lo, Region.size] <;>
      (have ho' : MemRow.wg0OutOff c0 ≤ 40960 := by
        rcases (by omega : c0 = 0 ∨ c0 = 1 ∨ c0 = 2 ∨ c0 = 3) with rfl | rfl | rfl | rfl <;>
          decide
       omega)
  have hrl0 := hrl
  unfold TensorStore.readLoc at hrl
  obtain ⟨slot, hslot, hsl⟩ := Option.map_eq_some_iff.mp hrl
  have hxyj : slot.1.val = x ∧ slot.2.1.val = y ∧ slot.2.2.val = z := by
    unfold TensorTransfer.slotAt at hslot
    split_ifs at hslot
    simp only [Option.some.injEq] at hslot
    subst hslot
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨yw, iw, bw, bsw, hwr, hw4, hcw, hcaus⟩ := out_pub_stage hp hX hBar hO hi slot
  have hacc : X.Access (yw, iw) bw true := Or.inr (Or.inl ⟨bsw, hwr, rfl⟩)
  rw [hsl] at hcw hcaus
  obtain ⟨hlsp, hlcta, hllo, hlhi⟩ := hloc
  have hcta' := (access_below hp hX hFw hacc hcw hlsp).1
  obtain ⟨-, pcw, bsw', hget, hcls⟩ := access_dequant hp hX hFw hacc hcw
    ⟨hlsp, hcta', hllo, hlhi⟩
  rcases hcls with ⟨hatw, -, hstw⟩ | hdq
  swap
  · have := hdq.1
    omega
  obtain ⟨-, hbs⟩ : (X.get (yw, iw) = some ⟨pcw, .wr bw bsw'⟩) ∧ bsw' = bsw := by
    obtain ⟨pc', h'⟩ := hwr
    rw [hget] at h'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.wr.injEq] at h'
    exact ⟨hget, h'.2.2⟩
  subst hbs
  refine ⟨b, yw, iw, pcw, bw, bsw', hmw, hget, hatw, hstw, hcw, ?_⟩
  have hspec : o.spec = s := by
    obtain ⟨⟨addr', pc', he'⟩, -, -⟩ := hX.store (g, k) o ho
    rw [hT] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorStore.injEq] at he'
    exact he'.2.2.symm
  rw [← hspec] at hrl0 hred
  refine Consistent.store_read_byte hX ho hred hwb hrl0
    (w := .thread (yw, iw)) (dst := bw) (bs := bsw') ⟨.inl ⟨pcw, hget⟩, hcw, ?_, ?_⟩
  · rw [← hsl] at hrl0
    obtain ⟨rfl, rfl, rfl⟩ := hxyj
    exact hcaus
  · intro w' fp bs' hw' hc'
    have hI' := hw'.intent
    have hc2 : X.Intent w' fp true := hI'
    cases dq_classify hp hX hFw hc2 hc' ⟨hlsp, hlcta, hllo, hlhi⟩ with
    | dq hW2 hat2 hcov2 hc2' =>
      exact .inr (.inl (dq_stage hp hX hFw hR hI hB hN hW2 hat2 hcov2 hlsp
        (hc2'.trans (hcta.symm.trans hcta')) hget hatw hstw hcw))
    | tload hr => exact absurd hr (by decide)
    | stage hS2 hat2 _ hst2 hcov2 _ =>
      obtain ⟨rfl, rfl⟩ := wg0_stage_once hp hX hFw hatw.1 hat2.1 hget hS2 hstw hst2 hcw hcov2
      exact .inl rfl

end

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The words a lane stages are the reference's output

At a staging store `ost2 c j` of a lane of warpgroup 0 (valid rows, complete), the bytes it writes
are the bf16 pair of two columns of the lane's output row (`w0_out_word`): the accumulator word
of a column (`OutRead`: `O 2 ^ m` is the numerator) times the epilogue's factor
(`w0_ost2_value_free`, with the peer's row sum of `rmax_peer_sum`) is the Spec's `attn`
(`w0Fac_attn`: the pair's sums give the row sum, `w0_row_sum`). -/

/-! # The pair's carried sums are the row sum, for either lane of the pair

`w0_pair_sum` takes the lane below thread 64. A lane of the upper half is the partner of one
below it, and the pair's sum is symmetric: `w0_row_sum` states it for every lane of warpgroup 0. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The partner of a lane is in the same row: same batch, query and head. -/
theorem w0Partner_row (hp : Pre P L m) {g : Nat} (hw : warp L g < 4) (hg : g < L.threads) :
    w0Batch L (w0Partner L g) = w0Batch L g ∧ w0Query L (w0Partner L g) = w0Query L g ∧
      w0Head L (w0Partner L g) = w0Head L g := by
  obtain ⟨-, -, hdiv, hmod⟩ := w0Partner_facts hp hw hg
  have hx := tidOf_x_eq hp g
  have hxp := tidOf_x_eq hp (w0Partner L g)
  have hb : L.block = 384 := by have := hp.block; omega
  have hlt : g % 384 < 128 := by
    simp only [warp, tidOf_x_eq hp] at hw
    omega
  have hxor := xor64_of_lt (g % 384) hlt
  refine ⟨by unfold w0Batch; rw [hdiv], by unfold w0Query; rw [hdiv], ?_⟩
  unfold w0Head
  rw [hxp, hx, ← hb, hmod, hb, hxor]
  split_ifs <;> omega

/-- **The pair's carried sums are the row sum** (valid rows, complete), for any lane of
warpgroup 0 with its row-sum read at `kp` and its partner's at `kq`: the carried maxima agree and
`(l + l') 2 ^ m` is the row sum. -/
theorem w0_row_sum (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) (hC : Complete L X)
    (hV : W0Rows P L X) (hS : ScoreRead P L X hV) (hM : MaskRead P L X hV) {g kp kq : Nat}
    {f e' : Event} (hw : warp L g < 4) (hg : g < L.threads)
    (hf : X.get (g, kp) = some f) (hf1157 : f.pc = 1157)
    (he' : X.get (w0Partner L g, kq) = some e') (hpc' : e'.pc = 1157)
    (hn : (w0Fin ((X.tr g).take kp)).1.length = blocksOf P L (g / L.block))
    (hn' : (w0Fin ((X.tr (w0Partner L g)).take kq)).1.length = blocksOf P L (g / L.block)) :
    (w0Carry P.scale (w0Fin ((X.tr g).take kp)).1).1 =
        (w0Carry P.scale (w0Fin ((X.tr (w0Partner L g)).take kq)).1).1 ∧
      ((w0Carry P.scale (w0Fin ((X.tr g).take kp)).1).2 +
          (w0Carry P.scale (w0Fin ((X.tr (w0Partner L g)).take kq)).1).2) *
        (2 : ℝ) ^ (w0Carry P.scale (w0Fin ((X.tr g).take kp)).1).1 =
      rowSum P (w0Batch L g) (w0Query L g) (w0Head L g) := by
  by_cases hlow : tidOf L g < 64
  · exact w0_pair_sum hp hX hFw hnu hR hC hV hS hM hw hg hlow hf hf1157 he' hpc' hn hn'
  obtain ⟨-, hwh, hdiv, hmod⟩ := w0Partner_facts hp hw hg
  have hpp := w0Partner_partner hp hw hg
  have hgh : w0Partner L g < L.threads := by
    have hb : L.block = 384 := by have := hp.block; omega
    have := V5.Frame.lt_of_get hX he'
    exact this
  have hlow' : tidOf L (w0Partner L g) < 64 := by
    have hx := tidOf_x_eq hp g
    have hxp := tidOf_x_eq hp (w0Partner L g)
    have hb : L.block = 384 := by have := hp.block; omega
    have hlt : g % 384 < 128 := by
      simp only [warp, tidOf_x_eq hp] at hw
      omega
    have hxor := xor64_of_lt (g % 384) hlt
    have hg64 : ¬ g % 384 < 64 := by simp only [tidOf, hx] at hlow; exact hlow
    simp only [tidOf, hxp]
    rw [← hb, hmod, hb, hxor]
    simp only [hg64, ↓reduceIte]
    omega
  have hpf : X.get (w0Partner L (w0Partner L g), kp) = some f := by rw [hpp]; exact hf
  obtain ⟨hag, hsum⟩ := w0_pair_sum hp hX hFw hnu hR hC hV hS hM hwh hgh hlow' he' hpc' hpf
    hf1157 (by rw [hdiv]; exact hn') (by rw [hpp, hdiv]; exact hn)
  rw [hpp] at hag hsum
  obtain ⟨hb1, hq1, hh1⟩ := w0Partner_row hp hw hg
  rw [hb1, hq1, hh1] at hsum
  refine ⟨hag.symm, ?_⟩
  rw [← hsum, add_comm, ← hag]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The sink word's weight: the Spec's `sinkWeight` for the reading `w0SinkE`. -/
theorem w0SinkE_weight (P : Params) (h : Nat) :
    (w0SinkE P h = ⊥ ∧ sinkWeight P h = 0) ∨
      ∃ x : ℝ, w0SinkE P h = (x : EReal) ∧ sinkWeight P h = (2 : ℝ) ^ x := by
  unfold w0SinkE sinkWeight
  rcases P.sink h with _ | s
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, rfl, rfl⟩

/-- **The numerator of a column** from the finished blocks' sum (all the CTA's blocks). -/
theorem w0_numerator (hp : Pre P L m) {g : Nat} {l : List (List Event)} (d : Nat)
    (hn : l.length = blocksOf P L (g / L.block)) :
    ∑ t ∈ Finset.range l.length, ∑ j' ∈ Finset.range 64,
      weight P (w0Batch L g) (w0Query L g) (w0Head L g) (w0BlockExtra P (w0Batch L g) t)
          (w0BlockSlot P (w0Batch L g) t j') *
        slotValue P (w0Batch L g) (w0Query L g) (w0BlockExtra P (w0Batch L g) t)
          (w0BlockSlot P (w0Batch L g) t j') d =
      numerator P (w0Batch L g) (w0Query L g) (w0Head L g) d := by
  obtain ⟨-, -, -, htopk, hextra⟩ := len_words hp (g / L.block)
  have hrow : rowOf L (g / L.block) = w0Batch L g := rfl
  rw [hrow] at htopk hextra
  rw [← Result.sum_blockWeight_mul_value_eq_numerator P _ (w0Query L g) (w0Head L g) d htopk hextra,
    hn, blocksOf_eq hp, hrow]
  simp only [Result.blockWeight, Result.blockValue, w0BlockExtra_eq, w0BlockSlot_eq,
    Result.topkBlock]

/-- **The staging stores' bytes** (valid rows, complete): the store `ost2 c j` of a lane of
warpgroup 0 writes the bf16 pair of the Spec's `attn` at the output columns
`128 half + off c + 2 (4 j + q)` and the next, at the word `q` of the store's place. -/
theorem w0_out_word (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) (hC : Complete L X)
    (hV : W0Rows P L X) (hS : ScoreRead P L X hV) (hM : MaskRead P L X hV)
    (hOR : OutRead P L X hV) {g k : Nat} {e : Event} {c : Fin 4} {j : Fin 8}
    (hw : warp L g < 4) (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hpc : e.pc = Wg0.ost2Base c + j.val) :
    ∀ a bs, e.kind = .wr a bs → ∃ q < 4, a.size = 4 ∧ a.loc = wsLoc L (g / L.block)
        (65536 + 16384 * (tidOf L g / 64) + 128 * (tidOf L g % 64) +
          16 * (j.val ^^^ tidOf L g % 8) + MemRow.wg0OutOff c.val + 4 * q) ∧
      bs = (Assumptions.bf16Pair
        (attn P (w0Batch L g) (w0Query L g) (w0Head L g)
          (128 * w0Half L g + [0, 64, 256, 320].getD c.val 0 + 2 * (4 * j.val + q)))
        (attn P (w0Batch L g) (w0Query L g) (w0Head L g)
          (128 * w0Half L g + [0, 64, 256, 320].getD c.val 0 + (2 * (4 * j.val + q) + 1)))).toBytes
      := by
  intro a bs hk
  have hvg := w0Trace_of_rows hV hX hw
  obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
  have hvh := w0Trace_of_rows hV hX hwh
  have hjl := j.isLt
  have hpcr : 1157 < e.pc ∧ e.pc < 1840 := by
    rw [hpc]
    fin_cases c <;> simp only [Wg0.ost2Base, List.getD_cons_zero, List.getD_cons_succ] <;> omega
  obtain ⟨kp, f, a', bs', rP, kq, e', hf, hf1157, hfk, hkp, hfirst, he', hpc', hlenq, hrd,
    hcarL, hcarQ, hlenL⟩ := rmax_peer_sum hp hX hFw hnu hR hw hvg hvh hC he hpcr.1 hpcr.2
  have hKl : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨hlen, hsk, hOi⟩ := hOR g k e c j hg he hpc
  choose! O hOrd hOeq using hOi
  have hfin := w0_fin_epi hp hX hFw hw hvg hf hf1157 hfk hkp hKl hfirst
  have hlenp := w0_len_epi hp hX hFw hw hf (noUb_kind hnu hf) (Or.inr hf1157)
  have hbytes := w0_ost2_value_free hp hX hFw hw hvg he hpc hsk hlen hOrd hf hf1157 hfk hkp
    hfirst (w0Carry_nonneg _ _) hrd hcarL a bs hk
  obtain ⟨hag, hsum⟩ := w0_row_sum hp hX hFw hnu hR hC hV hS hM hw hg hf hf1157 he' hpc' hlenp
    hlenq
  rw [← hfin] at hsum hag
  have hbot : rP = ⊥ → rowSum P (w0Batch L g) (w0Query L g) (w0Head L g) = 0 := by
    intro hb
    rw [← hsum, add_mul, hag]
    have h1 := w0Carry_sum P.scale (w0Fin ((X.tr g).take k)).1
    have h2 := w0Carry_sum P.scale (w0Fin ((X.tr (w0Partner L g)).take kq)).1
    rw [hag] at h1
    have hsc : 0 < P.scale := hp.scalePos
    rw [h1, h2, w0MxCarry_bot hsc _ (hcarL.trans hb), w0MxCarry_bot hsc _ (hcarQ.trans hb)]
    simp
  have hcol : ∀ i < 64, O i * w0EpiF P.scale ((X.tr g).take k)
      (w0ESum rP (w0Carry P.scale (w0Fin ((X.tr (w0Partner L g)).take kq)).1).2)
      (w0SinkE P (w0Head L g)) =
      attn P (w0Batch L g) (w0Query L g) (w0Head L g)
        (128 * w0Half L g + [0, 64, 256, 320].getD c.val 0 + i) := by
    intro i hi
    have hN := (hOeq i hi).trans (w0_numerator hp _ (hfin ▸ hlenL))
    unfold w0EpiF
    rw [hcarL]
    have := w0Fac_attn (r := rP) (sk := w0SinkE P (w0Head L g)) (m := (w0Carry P.scale
      (w0Fin ((X.tr g).take k)).1).1) (w0Carry_nonneg _ _) (w0Carry_nonneg _ _) hsum hbot hN
      (w0SinkE_weight P (w0Head L g))
    rw [this]
    unfold attn
    rfl
  obtain ⟨q, hq, hsz, hloc, hb⟩ := hbytes
  refine ⟨q, hq, hsz, hloc, ?_⟩
  rw [hb, hcol _ (by omega), hcol _ (by omega)]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end

section
-- domain: valid-rows
public section

/-! # The probabilities a lane stores are the reference's weights

A probability store of lane `y` (the lane `g` or its partner) of block `d` writes the word `n < 32`
of the block in progress (`w0PWord`): the weight `weight` of the slot `32 half + n` of block `d`
times `2 ^ (-M)`, `M` the maximum lane `g` carries after block `d` (`pword_val`): the words of the
block are those of its finished entry (`w0_ev_block`), the lanes of a pair carry the same maximum
(`carry_agree`), and the scores and masks read as the reference's (`ScoreRead`, `MaskRead`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The block of an event past the vote** (valid rows): the finished block `d` of the whole
trace has the words of the block in progress at the event, and the maximum after it is the one
the block in progress computes. -/
theorem w0_max_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {y j K d : Nat} {e : Event} (hw : warp L y < 4)
    (hv : W0Trace P X y) (he : X.get (y, j) = some e) (hpc : 579 ≤ e.pc ∧ e.pc < 1122)
    (hd : (w0Fin ((X.tr y).take j)).1.length = d)
    (hK : d < (w0Fin ((X.tr y).take K)).1.length) :
    ∃ s, (w0Fin (X.tr y)).1[d]? = some s ∧ w0Words s = w0Words (w0Fin ((X.tr y).take j)).2 ∧
      (w0Fin ((X.tr y).take j)).1 = (w0Fin (X.tr y)).1.take d ∧
      w0Max P.scale (w0Carry P.scale (w0Fin ((X.tr y).take j)).1).1
        (w0Words (w0Fin ((X.tr y).take j)).2) =
        (w0Carry P.scale ((w0Fin (X.tr y)).1.take (d + 1))).1 := by
  have hk : (w0Fin ((X.tr y).take j)).1.length < (w0Fin ((X.tr y).take K)).1.length := by
    rw [hd]; exact hK
  obtain ⟨s, hs, hpre, hws⟩ := w0_ev_block hp hX hFw hnu hw hv he hpc hk
  have hfin := fin_take_eq hp hX hFw hnu hw (k := K)
  have hF : (w0Fin ((X.tr y).take K)).1 =
      (w0Fin (X.tr y)).1.take (w0Fin ((X.tr y).take K)).1.length := hfin
  have htk : (w0Fin ((X.tr y).take j)).1 = (w0Fin (X.tr y)).1.take d := by
    rw [hpre, hF, List.take_take, Nat.min_eq_left (by omega), hd]
  have hs' : (w0Fin (X.tr y)).1[d]? = some s := by
    rw [hF, hd, List.getElem?_take_of_lt hK] at hs
    exact hs
  refine ⟨s, hs', hws, htk, ?_⟩
  rw [List.take_add_one, hs', htk, ← hws]
  simp only [Option.toList_some, w0Carry_snoc, w0Next]

/-- **A block without a rise keeps the maximum** (valid rows): the vote at index `j` of lane `y`
is false and the block `d` of its trace is finished: the maximum after block `d` is the one
before. -/
theorem w0_max_novote (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {y j K d mm : Nat} {q : VoteMode}
    {a : Bool}
    (hw : warp L y < 4) (hv : W0Trace P X y)
    (hj : X.get (y, j) = some ⟨578, .voteMode q mm a false⟩)
    (hd : (w0Fin ((X.tr y).take j)).1.length = d)
    (hK : d < (w0Fin ((X.tr y).take K)).1.length) :
    (w0Carry P.scale ((w0Fin (X.tr y)).1.take (d + 1))).1 =
      (w0Carry P.scale ((w0Fin (X.tr y)).1.take d)).1 := by
  have hk : (w0Fin ((X.tr y).take j)).1.length < (w0Fin ((X.tr y).take K)).1.length := by
    rw [hd]; exact hK
  obtain ⟨s, hs, -, hvt, -, -⟩ := w0_vote_block hp hX hFw hnu hw hv hj rfl hk
  have hfin := fin_take_eq hp hX hFw hnu hw (k := K)
  have hs' : (w0Fin (X.tr y)).1[d]? = some s := by
    rw [hfin, hd, List.getElem?_take_of_lt hK] at hs
    exact hs
  have hvf : (w0Words s).vt = false := hvt q mm a false rfl
  rw [List.take_add_one, hs']
  simp only [Option.toList_some, w0Carry_snoc, w0Next, w0Max, hvf]
  simp

/-- **The probability a lane stores is the slot's weight** (valid rows, complete). -/
theorem pword_val (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) (hR : BarRows P L X) (hC : Complete L X)
    (hV : W0Rows P L X) (hS : ScoreRead P L X hV) (hM : MaskRead P L X hV)
    {g y kst K n d : Nat} {e e1 : Event} (hw : warp L g < 4) (hg : g < L.threads)
    (hy : y = g ∨ y = w0Partner L g) (he : X.get (y, kst) = some e)
    (hpc : 704 ≤ e.pc ∧ e.pc < 708) (hK : X.get (y, K) = some e1) (hpc1 : e1.pc = 1157)
    (hKn : (w0Fin ((X.tr y).take K)).1.length = blocksOf P L (g / L.block))
    (hd : (w0Fin ((X.tr y).take kst)).1.length = d) (hdb : d < blocksOf P L (g / L.block))
    (hn : n < 32) :
    w0PWord P.scale ((X.tr y).take kst) n =
      weight P (w0Batch L y) (w0Query L y) (w0Head L y) (w0BlockExtra P (w0Batch L y) d)
          (w0BlockSlot P (w0Batch L y) d (32 * w0Half L y + n)) *
        (2 : ℝ) ^ (-(w0Carry P.scale ((w0Fin (X.tr g)).1.take (d + 1))).1) := by
  have hV' : ∀ y, warp L y < 4 → W0Trace P X y := fun y hy => w0Trace_of_rows hV hX hy
  have hwy : warp L y < 4 := by
    obtain ⟨-, hwh, -, -⟩ := w0Partner_facts hp hw hg
    rcases hy with rfl | rfl <;> assumption
  have hyl : y < L.threads := V5.Frame.lt_of_get hX hK
  have hdle : d + 1 ≤ blocksOf P L (g / L.block) := hdb
  obtain ⟨s, hs', hws, -, hcs⟩ := w0_max_at hp hX hFw hnu hwy (hV' y hwy) he
    ⟨by omega, by omega⟩ hd (K := K) (by rw [hKn]; exact hdb)
  have hcar : (w0Carry P.scale ((w0Fin (X.tr y)).1.take (d + 1))).1 =
      (w0Carry P.scale ((w0Fin (X.tr g)).1.take (d + 1))).1 := by
    rcases hy with rfl | rfl
    · rfl
    · exact (carry_agree hp hX hFw hnu hR hC hV' (d + 1) hg hw hdle).symm
  have hfin := fin_take_eq hp hX hFw hnu hwy (k := K)
  have hsd : (w0Fin ((X.tr y).take K)).1[d]? = some s := by
    rw [hfin, List.getElem?_take_of_lt (by rw [hKn]; exact hdb)]
    exact hs'
  unfold w0PWord
  rw [hcs, ← hws, w0Prob_eq, hcar]
  congr 1
  have h1 := hS y K e1 hyl hK hpc1 d s hsd n hn
  have h2 := hM y K e1 hyl hK hpc1 d s hsd n hn
  exact w0Wt_eq_weight rfl h1 h2

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

end
