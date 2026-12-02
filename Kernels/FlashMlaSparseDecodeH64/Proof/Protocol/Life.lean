-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Export
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Shared.Reads
public import Lemmas.Protocol.UnitReachBlocker
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Export
import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Inputs
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Out
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Lemmas.Hw.Tcgen05.TcMmaResultLayout
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Values.Operands
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Rescale
import Lemmas.Protocol.KindRingBlock
public import Lemmas.Protocol.GatedFaults
public import Lemmas.Protocol.KindRingGate
public import Lemmas.Protocol.TmaUnitsFault
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
public import Lemmas.Protocol.KindRingOffGate
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Collective
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Lemmas.Hw.Tcgen05.MmaObservedReads
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Core.Assembly.SharedLifetime
public import Lemmas.Kernel.ExitChain
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Lemmas.Kernel.SharedEnabled
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
import Lemmas.Kernel.SharedLifetime
import Lemmas.Hw.Async.AsyncOrigins
import Lemmas.Kernel.StoreDrain
import Lemmas.Protocol.UnitHandoff
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView
import Lemmas.Protocol.ClusterTrace
import Lemmas.Protocol.CountNth
import Lemmas.Protocol.PollIndex
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Chain
import Lemmas.Protocol.ObjectSource
import Lemmas.Protocol.Region

open PTX.V5.Domain (commitsTo issuesTo_tensorIssue)

section

public section

/-! # The raw ring's free side: progress row (`raw_free`, wait at 2245)

The TMA lane waits at pc 2245 on `rawFree j` of its CTA with the parity of its successful polls
plus one (the first use of each slot passes). Block `r` of slot `j = r % 2` is released by the 128
dequant lanes' arrivals at `rfArr r` and awaited by the TMA lane in block `r + 2` at
`rfWait (r + 2)` (`rf_lt`). The schedule (`rawFree_lag`, `VProgress.LagN`, `δ = 1`):
`τ u = 0` for `u = 0`, else `rfArr (2 (u - 1) + j) + 1`; producers the dequant lanes short of the
CTA's uses of the slot (`deq_rfEarly`, `deq_rfExit`), consumers the lanes whose next event is the
wait (`tma_rfWait`).

At a blocked poll with a successful earlier poll, the final phase is the TMA lane's successful
polls less one and some dequant lane has made no more arrivals (`Unit.Obj.reach_short`, reuse
paths `freeReach` from the ring, `KRing.reachE`). Before its first successful poll the object is
still in phase 0 (`rawFree_first`: an arrival of the slot would follow a dequant lane's
successful poll of `rawReady j`, which observes the TMA lane's arrival, which follows the TMA
lane's successful poll of `rawFree j`), so the poll with parity 1 is not blocked. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The producers of `rawFree j` of CTA `c` while they lag: its dequant lanes short of the
uses of the slot. -/
@[expose]
def FreeProd (P : Params) (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) (y : Nat) : Prop :=
  (∃ a, y = deqLane L c a) ∧
    arrivals (mbarLoc L c (.rawFree j)) (X.tr y) < ringUses 2 j.val (blocksOf P L c)

/-- Lane `g`'s next event is the wait at 2245 on `rawFree j` of CTA `c`. -/
@[expose]
def FreeCons (L : Launch) (m : Mem0) (X : Execution) (c : Nat) (j : Fin 2) (g : Nat) : Prop :=
  ∃ p ok acq sc, VProgress.NextEv L kernel Assumptions.all m X g
    ⟨2245, .wait (mbarLoc L c (.rawFree j)) p ok acq sc⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The `rawFree` schedule** of slot `j` of CTA `c`. -/
theorem rawFree_lag (hub : ¬ HasUb X) (c : Nat) (j : Fin 2) :
    VProgress.LagN (timed P L) X (mbarLoc L c (.rawFree j)) 1 (FreeProd P L X c j)
      (FreeCons L m X c j) (fun u => if u = 0 then 0 else rfArr (2 * (u - 1) + j.val) + 1)
      (ringUses 2 j.val (blocksOf P L c)) (arrivesOn (mbarLoc L c (.rawFree j))) := by
  refine ⟨fun a b h => ?_, fun g hg => ?_, fun y hy hyt => ?_, fun y k pc hy hx => ?_,
    fun g hg => ?_⟩
  · simp only [rfArr, frame, stride, loopBase, deqOff, deqArrF]
    split_ifs <;> omega
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    obtain ⟨-, -, hw⟩ := tma_rfWait hp hX hFw hn
    split_ifs with h0
    · exact Nat.zero_le _
    · have := rf_lt (2 * (okPolls (mbarLoc L c (.rawFree j)) (X.tr g) - 1) + j.val)
      have he : 2 * (okPolls (mbarLoc L c (.rawFree j)) (X.tr g) - 1) + j.val + 2 =
          2 * okPolls (mbarLoc L c (.rawFree j)) (X.tr g) + j.val := by omega
      rw [he] at this
      omega
  · obtain ⟨⟨a, rfl⟩, hlt⟩ := hy
    have := deq_rfEarly hp hX hFw hub (deqLane_warp hp c a) hyt (deqLane_cta hp c a) hlt
    simp only [arrivals] at this ⊢
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    omega
  · obtain ⟨⟨a, rfl⟩, -⟩ := hy
    exact deq_rfExit hp hX hFw (deqLane_warp hp c a) (deqLane_cta hp c a) hx
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    have := (tma_rfWait hp hX hFw hn).2.1
    omega

variable (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
include hR hI hB hN

/-- **The reuse paths of `rawFree s`** as the TMA lane polls it (`KRing.reachE`). -/
theorem freeReach (c : Nat) (s : Fin 2) :
    Unit.Reach L kernel Assumptions.all X (mbarLoc L c (.rawFree s)) 128 (deqLane L c) 1
      (tmaThread L X c) :=
  fun _ hx _ hj => (rawSlot hp hX hFw hR hI hB hN c s).reachE hX hx 0 (by omega) (by omega)

/-- **Before the TMA lane's first successful poll of `rawFree s` the object is in phase 0.** -/
theorem rawFree_first (c : Nat) (s : Fin 2) {st : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (mbarLoc L c (.rawFree s)))
      (X.objects (mbarLoc L c (.rawFree s))).length = some st)
    (h0 : okPolls (mbarLoc L c (.rawFree s)) (X.tr (tmaThread L X c)) = 0) : st.phase = 0 := by
  classical
  by_contra hne
  have O := rawFree_obj hp hX hFw hR hI hB c s
  have hch := X.objects_checked hX (mbarLoc L c (.rawFree s))
  have hU := hch.card_unit_arrivals_phase O.noInval (n := 128) (q := 0)
    (fun p r c tx hr _ ha => (O.arrive_rec hr ha).1)
    (fun p st' _ hs' => PairTmaRing.expected_of_init hX O.init O.noInval hs') O.noIncrement
    le_rfl hst (by omega)
  obtain ⟨p, hp'⟩ := Finset.card_pos.mp (by rw [hU]; decide)
  obtain ⟨-, r, tx, hr, ha, hf, -⟩ := Finset.mem_filter.mp hp'
  obtain ⟨x, hx, -⟩ := O.rec_S hr hf ha
  let R := rawSlot hp hX hFw hR hI hB hN c s
  obtain ⟨i, -, -, hcnt⟩ := R.polE x hx
  have h4 : okPolls R.F ((X.tr (R.cons x.1)).take i) ≤ okPolls R.F (X.tr (R.cons x.1)) :=
    (List.take_sublist i _).countP_le
  have h1 : 0 < okPolls R.F (X.tr (R.cons x.1)) := by omega
  obtain ⟨hS, -⟩ := R.full_observes hX h1 0
  obtain ⟨i', -, -, hc'⟩ := R.polF _ hS
  have h2 : okPolls R.E ((X.tr (R.prod (R.ownF (0, 0).1))).take i') ≤
      okPolls R.E (X.tr (R.prod (R.ownF (0, 0).1))) := (List.take_sublist i' _).countP_le
  have h3 : okPolls R.E (X.tr (R.prod (R.ownF (0, 0).1))) = 0 := h0
  omega

/-- **The TMA lane's wait on `rawFree s` is blocked** by a lagging dequant lane, when the
object's records do not fault. -/
theorem rawFree_blk (hub : ¬ HasUb X) {g q : Nat} {s : Fin 2} {sc : MbarScope}
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g (.rawFree s)), r.fault = none)
    (hq : q = (okPolls (MbarRow.loc L g (.rawFree s)) (X.tr g) + 1) % 2)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2245, .wait (MbarRow.loc L g (.rawFree s)) q false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g (.rawFree s)) q := by
  simp only [MbarRow.loc] at hff hq hn ⊢
  obtain ⟨⟨k, e, he, hu, hon⟩, hlt, -⟩ := tma_rfWait hp hX hFw hn
  have hg := hn.lt
  have hy : g = tmaThread L X (g / L.block) := tma_thread_on hN.tmaOne he hu hon
  have hb0 := bar0_before hp hX hFw he hu (by have := hon.2; omega)
  have O := rawFree_obj hp hX hFw hR hI hB (g / L.block) s
  obtain ⟨st, hst⟩ := Unit.final_of_init hX O.init O.noInval
    (objects_ne hp hX hFw hI hg (.inl (List.getElem?_eq_some_iff.mp he).1) hb0 (.rawFree s))
  refine ⟨st, hst, fun hpar => ?_⟩
  rw [hq, Nat.mod_mod] at hpar
  have hpar' : st.phase % 2 = (okPolls (mbarLoc L (g / L.block) (.rawFree s))
      (X.tr (tmaThread L X (g / L.block))) + 1) % 2 := by
    rw [← hy]
    exact hpar
  by_cases h0 : okPolls (mbarLoc L (g / L.block) (.rawFree s)) (X.tr g) = 0
  · rw [h0] at hpar
    have := rawFree_first hp hX hFw hR hI hB hN (g / L.block) s hst (by rw [← hy]; exact h0)
    omega
  obtain ⟨hph, a, ha⟩ := O.reach_short hX (freeReach hp hX hFw hR hI hB hN (g / L.block) s) hff
    hst (by rw [← hy]; omega) hpar'
  rw [← hy] at hph
  have hcy := deqLane_cta hp (g / L.block) a
  have hyl : deqLane L (g / L.block) a < L.threads := by
    have := a.isLt
    have h := NamedBar.cta_thread_lt (NamedBar.cta_lt hg) (g := 256 + a.val)
      (by rw [hp.block]; omega)
    simp only [deqLane]
    omega
  have hne' : X.tr g ≠ [] := by
    intro h
    simp [Execution.get, h] at he
  exact (rawFree_lag hp hX hFw hub (g / L.block) s).blk hX hub hg ⟨_, _, _, _, hn⟩ hne'
    ⟨⟨a, rfl⟩, by omega⟩ hyl (by rw [hcy]) (by simp only [arrivals] at ha; omega)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A score load of warpgroup 0 reads QK MMA 15 of its block

A load of warpgroup 0 of block `r` at a score column (`400 ≤ a`) has `r / 2 + 1` successful polls of
`qkDone (r % 2)`, which observe the commit of block `r` (`qk_commit_poll`): the lane's QK MMA 15 of
the block is before the commit, so done before the load (`ld_second`). A QK MMA of a later block
is ordered after the load's wait (`ld_first`). The source of a load register is the latest write
ordered before the load (`ReadSource`): it cannot be an earlier QK MMA of the block (QK MMA 15 is
a later write before the load) nor a later one. So it is QK MMA 15 of block `r` (`ld_pin`). -/

/-! # The QK MMAs of a lane write the same cells

Every QK MMA of the MMA lane has the same descriptor and CTA group (`MmaOps`), so a cell written by
one is written by all of them: the result cell of output `(row, col)` is the same.
-/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A cell of one QK MMA is a cell of every QK MMA of the lane.** -/
theorem qk_cell_shared (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmemRows P L X) {g i j pc pc' : Nat} {s s' : TcMma.OperandSpec} {a a' : Bool}
    {mask mask' : List Nat} {cell : TcMma.Cell}
    (hi : X.get (g, i) = some ⟨pc, .tc (.mma 400 s a mask)⟩)
    (hj : X.get (g, j) = some ⟨pc', .tc (.mma 400 s' a' mask')⟩)
    (hm : X.MmaCell (g, i) cell) : X.MmaCell (g, j) cell := by
  obtain ⟨d, s0, a0, mask0, row, col, ⟨pcx, hx⟩, hc⟩ := hm
  rw [hi] at hx
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at hx
  obtain ⟨-, rfl, rfl, -, rfl⟩ := hx
  have hg := V5.Frame.lt_of_get hX hi
  obtain ⟨ki, -, -, -, -, -, hopsi⟩ := qk_pc hT hX hi
  obtain ⟨kj, -, -, -, hmj, -, hopsj⟩ := qk_pc hT hX hj
  have hdd : s.descriptor = s'.descriptor := by
    obtain ⟨-, hd1, -⟩ := hopsi
    obtain ⟨-, hd2, -⟩ := hopsj
    exact Option.some.inj (hd1.symm.trans hd2)
  obtain ⟨hl, hh⟩ := ops_cta hp hg (.inl rfl) hopsi
  obtain ⟨hl', hh'⟩ := ops_cta hp hg (.inl rfl) hopsj
  have hcell : TcMma.resultCell s' 400 row col = some cell := by
    have hr := TcMma.writeCell_resultCell hc
    rw [← hr]
    unfold TcMma.resultCell
    rw [hdd, hl.trans hl'.symm, hh.trans hh'.symm]
  exact ⟨400, s', a', mask', row, col, ⟨_, hj⟩, hmj ▸
    writeCell_zeroMask (ops_group (.inl rfl) hopsj) (ops_m64 (.inl rfl) hopsj) hcell⟩

/-- **An earlier QK MMA of the lane is a write ordered before a later one.** -/
theorem qk_writeBefore (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmemRows P L X) {g i j pc pc' : Nat} {s s' : TcMma.OperandSpec} {a a' : Bool}
    {mask mask' : List Nat}
    (hi : X.get (g, i) = some ⟨pc, .tc (.mma 400 s a mask)⟩)
    (hj : X.get (g, j) = some ⟨pc', .tc (.mma 400 s' a' mask')⟩) (hij : i < j) :
    TcMma.WriteBefore L X (g, i) (g, j) := by
  have hg := V5.Frame.lt_of_get hX hi
  obtain ⟨ki, -, -, -, -, -, hopsi⟩ := qk_pc hT hX hi
  obtain ⟨kj, -, -, -, -, -, hopsj⟩ := qk_pc hT hX hj
  have hdd : s.descriptor = s'.descriptor := by
    obtain ⟨-, hd1, -⟩ := hopsi
    obtain ⟨-, hd2, -⟩ := hopsj
    exact Option.some.inj (hd1.symm.trans hd2)
  obtain ⟨hl, hh⟩ := ops_cta hp hg (.inl rfl) hopsi
  obtain ⟨hl', hh'⟩ := ops_cta hp hg (.inl rfl) hopsj
  exact .inl (TcMma.Before.of_mma_po ⟨_, hi⟩ ⟨_, hj⟩ hg rfl hij
    ⟨rfl, by rw [hdd], by rw [hdd], by rw [hl, hl'], by rw [hh, hh']⟩)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem qkPc_inj {k k' : Nat} (h : TmemRow.qkPc k = TmemRow.qkPc k') : k = k' := by
  simp only [TmemRow.qkPc] at h
  split_ifs at h <;> omega

private theorem ru_after {r t : Nat} (h : r < t) : r / 2 + 1 ≤ ringUses 2 (r % 2) t := by
  unfold ringUses; omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **The pin of a score load**: the source of a register of a warpgroup-0 load at a score column
is QK MMA 15 of the load's block `r` (the `24 r + 15`-th MMA issue of the MMA lane), done. -/
theorem ld_pin (hG : SyncGuarded L kernel X)
    {h k pc a j : Nat} {vals : List Value} {sh : TcShape} {src : EvId} {cell : TcMma.Cell}
    (he : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hat : Wg0At L h pc) (ha : 400 ≤ a)
    (hj : j < vals.length) (hcell : cell = tcDataCell L h sh a j)
    (hs : TcMma.ReadSource L X .ld src (h, k) cell) :
    ∃ r, (∀ b : Fin 2, okPolls (mbarLoc L (h / L.block) (.qkDone b)) ((X.tr h).take k) =
        ringUses 2 b.val (r + 1) ∧ arrivals (mbarLoc L (h / L.block) (.soReady b))
        ((X.tr h).take k) = ringUses 2 b.val r) ∧
      ∃ i sx mask, src = (mmaLane L X (h / L.block), i) ∧
        X.get src = some ⟨TmemRow.qkPc 15, .tc (.mma 400 sx true mask)⟩ ∧
        mmaIssues ((X.tr (mmaLane L X (h / L.block))).take i) = 24 * r + 15 ∧
        X.async.mmaDone src = true ∧ X.MmaCell src cell := by
  obtain ⟨hat', hsh, ha', -⟩ := ld_class hp hX hFw he
  subst hsh
  have hT := tmem_rows hp hX hFw
  obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat.1 ha' (j := j)
  rw [← hcell] at hcta hlane hcol
  obtain ⟨hcw, -⟩ := writer_cases hp hX hT hs.2.1
  obtain ⟨gs, is, ks, pcs, ss, as, masks, hsrc, hks, hpcs, hget, -⟩ :=
    qk_writer hp hX hT hs.2.1 (by omega)
  subst hsrc
  subst hpcs
  obtain ⟨kq, hkq, hpcq, has, -, hon, -⟩ := qk_pc hT hX hget
  have hxc : gs / L.block = h / L.block := hcw.symm.trans hcta
  have hg : gs = mmaLane L X (h / L.block) := by
    rw [← hxc]
    exact laneOn_eq (mmaOne hp hX hFw) hget (fun _ h => by cases h) hon
  have hsk := ld_src_kind hp hX hFw ⟨pc, he⟩ hj hcell hs
  obtain ⟨hmc, hdone⟩ : X.MmaCell (gs, is) cell ∧ X.async.mmaDone (gs, is) = true := by
    rcases hsk with hm | ⟨a', vals', sh', jj, ⟨pcs, hst⟩, -⟩
    · exact hm
    · cases get_tc_inj hget hst
  obtain ⟨r, -, -, hr⟩ | ⟨hlt, -⟩ := wg0_ldPlace hp hX hFw he hat
  swap
  · omega
  refine ⟨r, hr, ?_⟩
  have hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.qkDone (slot2 r)))
      ((X.tr h).take k) := by
    rw [(hr (slot2 r)).1]
    simp only [slot2]
    unfold ringUses
    omega
  obtain ⟨ic, pcc, sp, hcom, hmb, hcnt, hrb, hn, xM, hxi, pcx, sx, accx, maskx, hM, hatM, hcM⟩ :=
    qk_commit_poll hp hX hFw hR hI hB hat.1 hpol
  subst hg
  have hdoneM : TcMma.DoneBefore L X (mmaLane L X (h / L.block), xM) (h, k) :=
    ld_second hp hX hFw hR hI hB hM he hat rfl hxc
      (hcnt ▸ V5.Core.countP_take_mono _ _ hxi.le) hpol
  have hMw : TcMma.TmemWrite L X (mmaLane L X (h / L.block), xM) cell :=
    .inl (qk_cell_shared hp hX hT hget hM hmc)
  obtain ⟨-, -, -, hlat, -⟩ := TcMma.readSource_ld.mp hs
  have hisx : is = xM := by
    rcases Nat.lt_trichotomy is xM with hlt | heq | hgt
    · exfalso
      have hB1 := qk_writeBefore hp hX hT hget hM hlt
      rcases hlat _ hMw with h1 | h1 | h1 | ⟨-, -, -, a2, v2, s2, pc2, hst⟩
      · exact absurd (congrArg Prod.snd h1) (by simp only; omega)
      · exact TcMma.tcStep_asymm hX hG hB1.tcStep h1.tcStep
      · exact TcMma.tcStep_asymm hX hG hdoneM.tcStep h1.tcStep
      · cases get_tc_inj hM hst
    · exact heq
    · exfalso
      obtain ⟨kM, hkM, hpcM, -⟩ := qk_pc hT hX hM
      obtain ⟨d, k', hk', hcnS, hpolS⟩ := mma_qkAt hp hX hFw hget hon.1
      rw [hxc] at hpolS
      have hlt := mmaIssues_lt hM (by
        subst hpcM
        simp only [TmemRow.qkPc]
        split <;> omega) hgt
      have hrd : r < d := by omega
      have hwait := ld_first hp hX hFw hR hI hB he hat rfl hxc
        (List.getElem?_eq_some_iff.mp hget).1
        (by rw [(hpolS (slot2 r)).1]; exact ru_after hrd)
        (by rw [(hr (slot2 r)).2]; simp only [slot2]; unfold ringUses; omega)
      exact TcMma.tcStep_asymm hX hG hs.2.2.1.tcStep hwait.tcStep
  subst hisx
  obtain ⟨r0, hr0⟩ := mma_qkCount hp hX hFw hget hks
  obtain rfl : ks = 15 := by omega
  obtain rfl := qkPc_inj hpcq
  refine ⟨is, ss, masks, rfl, ?_, hcM, hdone, hmc⟩
  rw [hget, has]
  rfl

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

end

section

public section

/-! # The PV channel's progress rows (`sv_done`, waits at 2684 and 1184)

`svDone j` of CTA `c` is a commit object of the CTA's MMA lane (`svDone_obj`): block `r` of slot
`j = r % 2` is completed by its commit at `svCommit r`.

* **The dequant lanes** (pc 2684, offset 1) wait for the use `u` (their successful polls) at
  `svWaitD (2u + j)`, after the commit of block `2(u-1) + j` (`sv_lt_d`). The schedule
  (`svDone_lag`, `δ = 1`): `τ u = svCommit (2(u-1)+j) + 1` (`0` for the first use), producers the
  CTA's MMA producer short of the CTA's uses of the slot (`mma_svEarly`, `mma_svExit`, before the
  election `elect_lt`). At a blocked poll (`svDone_dqBlk`) the final phase is one below the lane's
  polls (`KRing.E_phase_le`, `KRing.E_phase` on the dequantized buffer ring `dqSlot`: also the
  first use), and every commit delivered makes the phase at least the MMA lane's commits
  (`Notify.Obj.phase_ge_of_records`), so the MMA producer is short of the waited use.
* **Warpgroup 0** (pc 1184) waits once, after its last block `R - 1` (`R = blocksOf`, at least
  one: `blocksOf_pos`), on its slot with that block's parity, at `svWaitW0 R` (`wg0_svWait`). At
  a blocked poll (`svDone_w0Blk`) the MMA producer either is short of the slot's uses `U` (then it
  is earlier than `svCommit (R - 1) < svWaitW0 R`, `sv_lt_w0`, and does not exit: it lags), or it
  made all `U` of them: then with every commit delivered the phase is the MMA lane's commits
  (`phase_le_commit_count`, `phase_ge_of_records`), which are `U` (`mma_svCommits_le`), whose
  parity is not the waited one. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The producer of `svDone j` of CTA `c` while it lags: the CTA's MMA producer short of the uses
of the slot. -/
@[expose]
def SvProd (P : Params) (L : Launch) (X : Execution) (c : Nat) (j : Fin 2) (y : Nat) : Prop :=
  MmaProd P L X c y ∧
    (X.tr y).countP (commitsTo (mbarLoc L c (.svDone j))) < ringUses 2 j.val (blocksOf P L c)

/-- Lane `g`'s next event is a dequant lane's wait at 2684 on `svDone j` of CTA `c`. -/
@[expose]
def SvCons (L : Launch) (m : Mem0) (X : Execution) (c : Nat) (j : Fin 2) (g : Nat) : Prop :=
  ∃ p ok acq sc, VProgress.NextEv L kernel Assumptions.all m X g
    ⟨2684, .wait (mbarLoc L c (.svDone j)) p ok acq sc⟩

private theorem svCommit_mono {a b : Nat} (h : a ≤ b) : svCommit a ≤ svCommit b := by
  simp only [svCommit, frame, stride, loopBase, mmaOff, mmaPvc]
  omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The `svDone` schedule of the dequant lanes** for slot `j` of CTA `c`. -/
theorem svDone_lag (hub : ¬ HasUb X) (c : Nat) (j : Fin 2) :
    VProgress.LagN (timed P L) X (mbarLoc L c (.svDone j)) 1 (SvProd P L X c j) (SvCons L m X c j)
      (fun u => if u = 0 then 0 else svCommit (2 * (u - 1) + j.val) + 1)
      (ringUses 2 j.val (blocksOf P L c)) (commitsTo (mbarLoc L c (.svDone j))) := by
  refine ⟨fun a b h => ?_, fun g hg => ?_, fun y hy _ => ?_, fun y k pc hy hx => ?_,
    fun g hg => ?_⟩
  · have := svCommit_mono (a := 2 * (a - 1) + j.val) (b := 2 * (b - 1) + j.val) (by omega)
    split_ifs <;> omega
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    obtain ⟨-, -, hw⟩ := deq_svWait hp hX hFw hn
    split_ifs with h0
    · exact Nat.zero_le _
    · have := sv_lt_d (2 * (okPolls (mbarLoc L c (.svDone j)) (X.tr g) - 1) + j.val)
      rw [show 2 * (okPolls (mbarLoc L c (.svDone j)) (X.tr g) - 1) + j.val + 2 =
        2 * okPolls (mbarLoc L c (.svDone j)) (X.tr g) + j.val by omega] at this
      omega
  · obtain ⟨⟨hyc, -, ⟨-, ht⟩ | ⟨k, e0, he0, hu0, hon⟩⟩, hlt⟩ := hy
    · have := elect_lt (2 * (X.tr y).countP (commitsTo (mbarLoc L c (.svDone j))) + j.val)
        (mmaOff + mmaPvc)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, svCommit]
      omega
    · have := mma_svEarly hp hX hFw hub he0 hu0 hon hyc hlt
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      omega
  · obtain ⟨⟨hyc, -, ⟨hnx, -⟩ | ⟨k0, e0, he0, hu0, hon⟩⟩, -⟩ := hy
    · exact (hnx k pc hx).elim
    · exact mma_svExit hp hX hFw he0 hu0 hon hyc hx
  · obtain ⟨p, ok, acq, sc, hn⟩ := hg
    have := (deq_svWait hp hX hFw hn).2.1
    omega

variable (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hR hI hB

omit hI hB in
/-- The MMA producer of the waiter's CTA made no more commits to `svDone s` than the CTA's MMA
lane. -/
private theorem prod_le (hub : ¬ HasUb X) {g : Nat} (hg : g < L.threads) (s : Fin 2) :
    ∃ y, y < L.threads ∧ MmaProd P L X (g / L.block) y ∧
      (X.tr y).countP (commitsTo (mbarLoc L (g / L.block) (.svDone s))) ≤
        (X.tr (mmaLane L X (g / L.block))).countP
          (commitsTo (mbarLoc L (g / L.block) (.svDone s))) := by
  obtain ⟨y, hyt, hyP, -⟩ := mma_producer hp hX hFw hub (c := g / L.block) (by
    have := hp.block
    have := Nat.div_mul_le_self g L.block
    omega)
  refine ⟨y, hyt, hyP, ?_⟩
  by_cases h0 : (X.tr y).countP (commitsTo (mbarLoc L (g / L.block) (.svDone s))) = 0
  · omega
  · obtain ⟨hym, -⟩ := score_lane hp hX hFw hR (z := y) (c := g / L.block) ⟨s, .inr rfl⟩
      (by omega)
    rw [hym]

/-- With every commit delivered, the phase of `svDone s` is at least the MMA lane's commits. -/
private theorem phase_ge (c : Nat) (s : Fin 2)
    (hff : ∀ r ∈ X.objects (mbarLoc L c (.svDone s)), r.fault = none)
    (hall : ∀ i sp rank m', X.Commit i sp → TcCommit.target sp rank = some m' →
      rank ∈ X.tcNotified i) {st : MBarrier.State}
    (hst : MBarrier.stateBefore (X.objects (mbarLoc L c (.svDone s)))
      (X.objects (mbarLoc L c (.svDone s))).length = some st) :
    (X.tr (mmaLane L X c)).countP (commitsTo (mbarLoc L c (.svDone s))) ≤ st.phase :=
  (svDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c s).phase_ge_of_records hX hst le_rfl
    fun _ ht => Notify.Obj.notified_rec hX hff (fun he' hm' => mma_commitHit hp hX he' hm') hall ht

/-- **A dequant lane's wait on `svDone s` is blocked**, when the object's records do not fault:
by an undelivered commit notification, or by the CTA's MMA producer short of the waited use. -/
theorem svDone_dqBlk (hN : DequantInputs L X) (hub : ¬ HasUb X) {g q : Nat} {s : Fin 2}
    {sc : MbarScope} (hb0 : 0 < (X.tr g).countP isBar0)
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g (.svDone s)), r.fault = none)
    (hq : q = (okPolls (MbarRow.loc L g (.svDone s)) (X.tr g) + 1) % 2)
    (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨2684, .wait (MbarRow.loc L g (.svDone s)) q false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g (.svDone s)) q := by
  simp only [MbarRow.loc] at hff hq hn ⊢
  obtain ⟨⟨-, hw8, hw12⟩, hlt, -⟩ := deq_svWait hp hX hFw hn
  have hg := hn.lt
  obtain ⟨b, hb⟩ := deq_lane hp (pc := 2684) ⟨hw8, hw12, by decide, by decide⟩
  have N := svDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) (g / L.block) s
  have hb0' : 0 < ((X.tr g).take (X.tr g).length).countP isBar0 := by
    rw [List.take_length]
    exact hb0
  obtain ⟨st, hst⟩ := Unit.final_of_init hX N.init N.noInval
    (objects_ne hp hX hFw hI hg (.inr ⟨rfl, hrel⟩) hb0' (.svDone s))
  refine ⟨st, hst, fun hpar => ?_⟩
  rw [hq, Nat.mod_mod] at hpar
  have hle := (dqSlot hp hX hFw hR hI hB hN (g / L.block) s).E_phase_le hX one_pos N.init
    (fun r hr hi => by
      cases N.src r hr with
      | init ha | poll _ _ ha | commit _ _ _ _ ha => rw [hi] at ha; cases ha)
    (fun hk _ ha => (N.arrive_rec hk ha).1)
    (fun hk hf ha => N.rec_S hk hf ha) b hst
  have hph := (dqSlot hp hX hFw hR hI hB hN (g / L.block) s).E_phase hX b hst hle (by
    change st.phase % 2 = (okPolls (mbarLoc L (g / L.block) (.svDone s))
      (X.tr (deqLane L (g / L.block) b)) + 1) % 2
    rw [← hb]
    exact hpar)
  change st.phase + 1 = okPolls (mbarLoc L (g / L.block) (.svDone s))
    (X.tr (deqLane L (g / L.block) b)) at hph
  rw [← hb] at hph
  by_cases hall : ∀ i sp rank m', X.Commit i sp → TcCommit.target sp rank = some m' →
      rank ∈ X.tcNotified i
  · have hge := phase_ge hp hX hFw hR hI hB (g / L.block) s hff hall hst
    obtain ⟨y, hyt, hyP, hCy⟩ := prod_le hp hX hFw hR hub hg s
    have hne : X.tr g ≠ [] := by
      intro h
      simp [h] at hb0
    exact (svDone_lag hp hX hFw hub (g / L.block) s).blk hX hub hg ⟨_, _, _, _, hn⟩ hne
      ⟨hyP, by omega⟩ hyt (by rw [hyP.1]) (by omega)
  · exact .inl ⟨.commit, .inl rfl, hall⟩

/-- **Warpgroup 0's wait on `svDone s` is blocked**, when the object's records do not fault: by
an undelivered commit notification, or by the CTA's MMA producer short of the slot's uses. -/
theorem svDone_w0Blk (hub : ¬ HasUb X) {g q : Nat} {s : Fin 2} {sc : MbarScope}
    (hff : ∀ r ∈ X.objects (MbarRow.loc L g (.svDone s)), r.fault = none)
    (hrel : Step.Released L X g)
    (hn : VProgress.NextEv L kernel Assumptions.all m X g
      ⟨1184, .wait (MbarRow.loc L g (.svDone s)) q false true sc⟩) :
    VProgress.WaitBlk (timed P L) X g (MbarRow.loc L g (.svDone s)) q := by
  simp only [MbarRow.loc] at hff hn ⊢
  obtain ⟨-, hj, hpq, hwt, hb0⟩ := wg0_svWait hp hX hFw hn
  have hg := hn.lt
  have hR1 := blocksOf_pos hp (g / L.block)
  have N := svDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) (g / L.block) s
  have hb0' : 0 < ((X.tr g).take (X.tr g).length).countP isBar0 := by
    rw [List.take_length]
    exact hb0
  obtain ⟨st, hst⟩ := Unit.final_of_init hX N.init N.noInval
    (objects_ne hp hX hFw hI hg (.inr ⟨rfl, hrel⟩) hb0' (.svDone s))
  refine ⟨st, hst, fun hpar => ?_⟩
  have hU : V5.ringUses 2 s.val (blocksOf P L (g / L.block)) =
      (blocksOf P L (g / L.block) - 1) / 2 + 1 := by
    rw [hj]
    simp only [MbarRow.slot2, V5.ringUses]
    omega
  have hne : X.tr g ≠ [] := by
    intro h
    simp [h] at hb0
  obtain ⟨y, hyt, hyP, hCy⟩ := prod_le hp hX hFw hR hub hg s
  by_cases hshort : (X.tr y).countP (commitsTo (mbarLoc L (g / L.block) (.svDone s))) <
      V5.ringUses 2 s.val (blocksOf P L (g / L.block))
  · refine VProgress.blk_of_lagsN hX hub hg hne hyt (by rw [hyP.1]) fun _ => ⟨fun k pc hx => ?_, ?_⟩
    · obtain ⟨hyc, -, ⟨hnx, -⟩ | ⟨k0, e0, he0, hu0, hon⟩⟩ := hyP
      · exact hnx k pc hx
      · have := mma_svExit hp hX hFw he0 hu0 hon hyc hx (j := s)
        omega
    · have hlt := sv_lt_w0 _ hR1
      have hlast : 2 * ((blocksOf P L (g / L.block) - 1) / 2) + s.val =
          blocksOf P L (g / L.block) - 1 := by
        rw [hj]
        simp only [MbarRow.slot2]
        omega
      obtain ⟨hyc, -, ⟨-, ht⟩ | ⟨k0, e0, he0, hu0, hon⟩⟩ := hyP
      · have := elect_lt (blocksOf P L (g / L.block) - 1) (mmaOff + mmaPvc)
        simp only [svCommit] at hlt
        omega
      · have h1 := mma_svEarly hp hX hFw hub he0 hu0 hon hyc hshort
        have h2 := svCommit_mono (a := 2 * (X.tr y).countP
          (commitsTo (mbarLoc L (g / L.block) (.svDone s))) + s.val)
          (b := blocksOf P L (g / L.block) - 1) (by omega)
        omega
  by_cases hall : ∀ i sp rank m', X.Commit i sp → TcCommit.target sp rank = some m' →
      rank ∈ X.tcNotified i
  · have hge := phase_ge hp hX hFw hR hI hB (g / L.block) s hff hall hst
    have hle := N.phase_le_commit_count hX hst
    have hmax := mma_svCommits_le hp hX hFw (y := mmaLane L X (g / L.block)) (g / L.block) s
    omega
  · exact .inl ⟨.commit, .inl rfl, hall⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
-- domain: consistent
public section

/-! # The barriers of one lane's tensor copies do not fault

A full barrier of one lane's tensor copies and expecting arrivals is a `TmaUnits` object of the
lane. In a ring of kinds whose producer is that lane (`tma_fault_ring`), every item of use
`t ≥ 1` follows the lane's `t + 1` polls of the empty barrier, so by the ring's gate
(`KRing.gateF`) it follows the consumer's poll of the full barrier with `t - 1` earlier ones, and
that poll's record precedes the item's in the history: the object is gated
(`TmaUnits.Obj.fault_free`). The raw ring's `rawReady s` is such an object. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section

variable {L : Launch} {m : Mem0} {X : Execution}

/-- **A recorded arrival item of use `t` is the lane's arrival after `t` earlier ones.** -/
theorem tma_arrive_item {F : Loc} {y n bytes : Nat} (O : TmaUnits.Obj X F y n bytes) {k : Nat}
    {r} {x : Fin (n + 1) × Nat} (hk : (X.objects F)[k]? = some r)
    (hid : r.id = TmaUnits.it X F y n x.1 x.2) {c tx : Nat} (ha : r.action = .arrive c tx) :
    ∃ j pc rel sc, X.get (y, j) = some ⟨pc, .arrive F (n * bytes) 1 rel sc⟩ ∧
      arrivals F ((X.tr y).take j) = x.2 ∧ r.id = .thread (y, j) := by
  obtain ⟨-, rfl, j, pc, rel, sc, hj, he⟩ := O.arrive hk ha
  have hx0 : x.1.val = 0 := by
    by_contra hne
    rw [hj] at hid
    simp [TmaUnits.it, hne] at hid
  have hj2 : j = nthEv X (arrivesOn F) y x.2 := by
    rw [hj] at hid
    simp only [TmaUnits.it, hx0, ↓reduceIte, Ref.thread.injEq, TmaUnits.op, Prod.mk.injEq,
      true_and] at hid
    exact hid
  refine ⟨j, pc, rel, sc, he, ?_, hj⟩
  unfold arrivals
  rw [hj2]
  exact (nthEv_spec_of_get (hj2 ▸ he)).2

/-- **A recorded copy item of use `t` is the lane's `(n t + a)`-th tensor load to the barrier.** -/
theorem tma_copy_item {F : Loc} {y n bytes : Nat} (O : TmaUnits.Obj X F y n bytes) {k : Nat}
    {r} {x : Fin (n + 1) × Nat} (hk : (X.objects F)[k]? = some r)
    (hid : r.id = TmaUnits.it X F y n x.1 x.2) {b : Nat} (ha : r.action = .completeTx b) :
    ∃ j pc al sp, X.get (y, j) = some ⟨pc, .tensorIssue al sp⟩ ∧ sp.mbar = F ∧
      ((X.tr y).take j).countP (issuesTo F) = n * x.2 + (x.1.val - 1) ∧
      r.id = .async (y, j) (.notify .load) := by
  obtain ⟨-, j, pc, al, sp, hj, he, hm⟩ := O.copy hk ha
  have hx0 : x.1.val ≠ 0 := by
    intro h0
    rw [hj] at hid
    simp [TmaUnits.it, h0] at hid
  have hj2 : j = nthEv X (issuesTo F) y (n * x.2 + (x.1.val - 1)) := by
    rw [hj] at hid
    simp only [TmaUnits.it, hx0, ↓reduceIte, Ref.async.injEq, and_true, TmaUnits.op,
      Prod.mk.injEq, true_and] at hid
    exact hid
  refine ⟨j, pc, al, sp, he, hm, ?_, hj⟩
  rw [hj2]
  exact (nthEv_spec_of_get (hj2 ▸ he)).2

/-- **A full barrier of one lane's tensor copies in a ring of kinds does not fault.** -/
theorem tma_fault_ring (hX : Consistent L kernel Assumptions.all m X) {F E : Loc}
    {y n bytes nc : Nat} (O : TmaUnits.Obj X F y n bytes) (hn : 0 < n)
    (hfit : 2 * (n * bytes) ≤ MBarrier.limit)
    (R : KRing L kernel X 1 (nc + 1) (n + 1)) (hF : R.F = F) (hE : R.E = E) (hP : R.prod 0 = y)
    (hS : R.SF = TmaUnits.S X F y n bytes)
    (harr : ∀ {j pc tx cnt rel sc}, X.get (y, j) = some ⟨pc, .arrive F tx cnt rel sc⟩ →
      arrivals F ((X.tr y).take j) < okPolls E ((X.tr y).take j))
    (hcopy : ∀ {j pc al sp}, X.get (y, j) = some ⟨pc, .tensorIssue al sp⟩ → sp.mbar = F →
      ((X.tr y).take j).countP (issuesTo F) < n * okPolls E ((X.tr y).take j)) :
    ∀ r ∈ X.objects F, r.fault = none := by
  have key : ∀ {k i t : Nat} {r}, (X.objects F)[k]? = some r →
      ((∃ c tx, r.action = .arrive c tx) ∨ ∃ b, r.action = .completeTx b) →
      i < (X.tr y).length → 1 ≤ t → t + 1 ≤ okPolls E ((X.tr y).take i) →
      Relation.ReflTransGen (DepStep L kernel X) (.thread (y, i), false) (r.id, false) →
      ∃ kw w sw, kw < k ∧ (X.objects F)[kw]? = some w ∧ w.reply.waited = some true ∧
        MBarrier.stateBefore (X.objects F) kw = some sw ∧ t ≤ sw.phase := by
    intro k i t r hk hact hi ht hpoll hpath
    have hg' := R.gateF hX (a := 0) (i := i) (u := t - 1) (by rw [hP]; exact hi)
      (by rw [hE, hP, Nat.sub_add_cancel ht]; exact hpoll) 0
    rw [hP, hF] at hg'
    obtain ⟨pc, par, acq, sc, hw, hcnt⟩ := poll_of_path hg'
    obtain ⟨kw, w, sw, hkw, hwid, ⟨p', hwa⟩, hww, hsw, hge⟩ := poll_phase_ge_for_thread hX
      (Nat.zero_le 1) O.noInval (PairTmaRing.poll_clean hX O.init O.noInval)
      (fun he => by have := R.parF 0 (hF ▸ he); rw [hF] at this; exact this) hw
    refine ⟨kw, w, sw, ?_, hkw, hww, hsw, by omega⟩
    exact Unit.Gate.poll_before hX (hg'.trans_left hpath) hk rfl hkw hwid (by
      rcases hact with ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h, hwa] <;> simp)
  refine O.fault_free hX hn hfit ?_ ?_
  · intro k r x hk hid hact hpos
    rcases id hact with ⟨c, tx, ha⟩ | ⟨b, ha⟩
    · obtain ⟨j, pc, rel, sc, he, hc, hj⟩ := tma_arrive_item O hk hid ha
      have hb := harr he
      rw [hc] at hb
      exact key hk hact (len_of_get he) hpos hb (by rw [hj])
    · obtain ⟨j, pc, al, sp, he, hm, hc, hj⟩ := tma_copy_item O hk hid ha
      have hb := hcopy he hm
      rw [hc] at hb
      have hb' : x.2 + 1 ≤ okPolls E ((X.tr y).take j) := by
        have : x.2 < okPolls E ((X.tr y).take j) :=
          Nat.lt_of_mul_lt_mul_left (a := n) (by omega)
        omega
      refine key hk hact (len_of_get he) hpos hb' ?_
      have hpr := object_record_present hX.tma (List.mem_of_getElem? hk)
      rw [hj] at hpr ⊢
      obtain ⟨ob, hob, hn⟩ := id hpr
      obtain ⟨x', y', k', hwp⟩ := tensor_write_present hX.effectValidity hob hn
      exact (((Relation.TransGen.single (DepStep.issue (L := L) (K := kernel)
        (p := .write (.load x' y' k')) ⟨_, he⟩ hwp (fun _ h => by cases h) (by intro h; cases h)
        (by intro h; cases h) (by intro h; cases h))).tail (DepStep.node hwp)).tail (DepStep.stage
          (c := (.async (y, j) (.notify .load), false))
          (.inr ⟨rfl, rfl, rfl, rfl, hwp, hpr⟩))).to_reflTransGen
  · intro t hnot x hx
    by_contra hlt
    have hr := R.reachF hX (x := x) (by rw [hS]; exact hx) 0 (j := t) (by omega)
    have hu : t < okPolls R.F (X.tr (R.cons 0)) := Poll.nth_present.mp (present_of_path hr)
    have := (R.full_observes hX hu 0).1
    rw [hS] at this
    exact hnot this

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The query and closing barriers do not fault

Three barriers are used once per lane: `lastStoreDone` (one arrival per warpgroup-0 lane, so no
arrival has an earlier one: `wg0_lastArr`), `qUtccp` (one commit of the MMA lane, `mma_commits_le`)
and `qTma` (one arrival and eight tensor loads of the MMA lane, `mma_arrivals_le`,
`mma_issues_le`). An update of a use `t ≥ 1` is then none, so every gate is vacuous. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **No record of `lastStoreDone` faults.** -/
theorem lastStore_fault (c : Nat) :
    ∀ r ∈ X.objects (mbarLoc L c .lastStoreDone), r.fault = none := by
  refine (lastStore_obj hp hX hFw hR hI hB c).fault_free hX
    (Unit.gated_of_paths (K := kernel) (A := Assumptions.all) fun {a i pc sc} he hpos => ?_)
  have h0 : arrivals (mbarLoc L c .lastStoreDone) ((X.tr (wg0Lane L c a)).take i) = 0 :=
    wg0_lastArr hp hX hFw (c := c) (b := a.val) a.isLt he
  omega

/-- **No record of `qUtccp` faults.** -/
theorem qUtccp_fault (c : Nat) :
    ∀ r ∈ X.objects (mbarLoc L c .qUtccp), r.fault = none := by
  refine (qUtccp_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) (c := c)).fault_free hX
    (Notify.gated_of_paths (K := kernel) (A := Assumptions.all) fun {i pc sp rank}
      hget hb ht hrec hpos => ?_)
  exfalso
  have hw4 := mma_commit_warp hp hX hFw hget
  have hc : mmaLane L X c / L.block = c := by
    rcases qUtccp_use hR (V5.Frame.lt_of_get hX hget) hget ⟨rank, ht⟩ with ⟨n, hk⟩ | ⟨hc, -⟩
    · cases hk
    · exact hc
  have hC1 : ((X.tr (mmaLane L X c)).countP (V5.Domain.commitsTo (mbarLoc L c .qUtccp))) ≤ 1 := by
    have := mma_commits_le hp hX hFw hw4
    rw [flow_commitsTo] at this
    simpa only [MbarRow.loc, hc, flow_commitsTo] using this
  have hlt := countP_lt_of_get (p := V5.Domain.commitsTo (mbarLoc L c .qUtccp)) hget
    (by simp [V5.Domain.commitsTo, hb])
  dsimp only at hlt
  omega

/-- **No record of `qTma` faults**: the MMA lane arrives once and loads eight times, so no item
has a use `t ≥ 1`. -/
theorem qTma_fault (c : Nat) :
    ∀ r ∈ X.objects (mbarLoc L c .qTma), r.fault = none := by
  have O := qTma_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) (c := c)
  -- the lane's counts are bounded as soon as it has an event on the barrier
  have hbd : ∀ {j pc : Nat} {kd : Kind}, X.get (mmaLane L X c, j) = some ⟨pc, kd⟩ →
      MbarRow.Names ⟨pc, kd⟩ (mbarLoc L c .qTma) →
      (∀ n, kd ≠ .mbInit (mbarLoc L c .qTma) n) →
      (∀ q ok acq sc, kd ≠ .wait (mbarLoc L c .qTma) q ok acq sc) →
      (X.tr (mmaLane L X c)).countP (issuesTo (mbarLoc L c .qTma)) ≤ 8 ∧
        arrivals (mbarLoc L c .qTma) (X.tr (mmaLane L X c)) ≤ 1 := by
    intro j pc kd he hm hni hnw
    rcases qTma_use hR (V5.Frame.lt_of_get hX he) he hm with ⟨n, hk⟩ | ⟨hon, hc, -⟩
    · exact absurd hk (hni n)
    have hw4 : MbarRow.warp L (mmaLane L X c) = 4 := hon.1.1
    refine ⟨?_, ?_⟩
    · have := mma_issues_le hp hX hFw hw4
      simpa only [MbarRow.loc, hc] using this
    · have := mma_arrivals_le hp hX hFw hw4 (mbarLoc L c .qTma)
      exact this
  refine O.fault_free hX (by decide) (by decide) ?_ ?_
  · intro k r x hk hid hact hpos
    rcases id hact with ⟨c', tx, ha⟩ | ⟨b, ha⟩
    · obtain ⟨j, pc, rel, sc, he, hc, -⟩ := tma_arrive_item O hk hid ha
      obtain ⟨-, hA⟩ := hbd he rfl (fun n h => by cases h) (fun q ok acq sc h => by cases h)
      have hlt := countP_lt_of_get (p := arrivesOn (mbarLoc L c .qTma)) he
        (by simp [arrivesOn, sourceArrive])
      simp only [arrivals] at hc hA
      dsimp only at hlt
      omega
    · obtain ⟨j, pc, al, sp, he, hm, hc, -⟩ := tma_copy_item O hk hid ha
      obtain ⟨hN, -⟩ := hbd he hm (fun n h => by cases h) (fun q ok acq sc h => by cases h)
      have hlt := countP_lt_of_get (p := issuesTo (mbarLoc L c .qTma)) he
        (by rw [issuesTo_tensorIssue]; simpa using hm)
      dsimp only at hlt
      omega
  · intro t hnot x hx
    obtain ⟨-, h0, h1⟩ := O.source hx
    have hb : (X.tr (mmaLane L X c)).countP (issuesTo (mbarLoc L c .qTma)) ≤ 8 ∧
        arrivals (mbarLoc L c .qTma) (X.tr (mmaLane L X c)) ≤ 1 := by
      by_cases hz : x.1.val = 0
      · obtain ⟨⟨pc, rel, sc, hget⟩, -⟩ := h0 hz
        exact hbd hget rfl (fun n h => by cases h) (fun q ok acq sc h => by cases h)
      · obtain ⟨⟨pc, al, sp, hget, hm⟩, -⟩ := h1 hz
        exact hbd hget hm (fun n h => by cases h) (fun q ok acq sc h => by cases h)
    rw [qTma_items O hb.1 hb.2 hx]
    exact Nat.zero_le _

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The score ring's barriers do not fault

`soReady s` is a unit object of the 128 warpgroup-0 lanes: a lane's arrival of use `t ≥ 1` has
`t + 1` successful polls of `qkDone s` before it (`wg0_soArr`), so by the ring's gate
(`KRingOff.gateE`) it follows the MMA lane's poll of `soReady s` with `t - 1` earlier ones.
`qkDone s` is the commit object of the MMA lane: its commit of use `t ≥ 1` has `t` polls of
`soReady s` before it (`mma_qkArr`), so it follows the lanes' polls of `qkDone s` with `t - 1`
earlier ones (`KRingOff.gateF`). `svDone s` is the commit object of the MMA lane
(`svDone_fault`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **No record of `soReady s` faults.** -/
theorem soReady_fault (c : Nat) (s : Fin 2) :
    ∀ r ∈ X.objects (mbarLoc L c (.soReady s)), r.fault = none := by
  refine (soReady_obj hp hX hFw hR hI hB c s).fault_free hX
    (Unit.gated_of_paths (K := kernel) (A := Assumptions.all) fun {a i pc sc} he hpos => ?_)
  have hn : arrivals (mbarLoc L c (.soReady s)) ((X.tr (wg0Lane L c a)).take i) <
      okPolls (mbarLoc L c (.qkDone s)) ((X.tr (wg0Lane L c a)).take i) :=
    wg0_soArr hp hX hFw a.isLt he
  refine ⟨mmaLane L X c, ?_⟩
  have h := (scoreSlot hp hX hFw hR hI hB c s).gateE hX (b := a) (i := i)
    (t := arrivals (mbarLoc L c (.soReady s)) ((X.tr (wg0Lane L c a)).take i))
    (len_of_get he) (by simp only [scoreSlot]; omega) hpos 0
  simpa only [scoreSlot, Nat.add_zero] using h

/-- **No record of `qkDone s` faults.** -/
theorem qkDone_fault (c : Nat) (s : Fin 2) :
    ∀ r ∈ X.objects (mbarLoc L c (.qkDone s)), r.fault = none := by
  refine (qkDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c s).fault_free hX
    (Notify.gated_of_paths (K := kernel) (A := Assumptions.all) fun {i pc sp rank}
      hget hb ht hrec hpos => ?_)
  obtain ⟨r, hr, hid⟩ := hrec
  obtain ⟨-, -, -, -, hn⟩ := Reach.notify_rec hX hr hid
  have hq := mma_qkArr hp hX hFw (mma_commit_warp hp hX hFw hget) hget hb
  refine ⟨wg0Lane L c 0, ?_⟩
  have h := (scoreSlot hp hX hFw hR hI hB c s).gateF hX (a := 0) (i := i)
    (u := ((X.tr (mmaLane L X c)).take i).countP (commitsTo (mbarLoc L c (.qkDone s))) - 1)
    (len_of_get hget) (by simp only [scoreSlot]; omega) 0
  simp only [scoreSlot] at h
  exact h.tail (Reach.commit_notify (K := kernel) (L := L) hget hn)

end

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **No record of `svDone s` faults**: the MMA lane's commit of use `t ≥ 1` has `t + 1` polls of
`dequantReady s` before it (`DequantInputs.mmaSvArr`), so it follows the dequant lanes' polls of
`svDone s` with `t` earlier ones (`KRing.gateE`). -/
theorem svDone_fault (c : Nat) (s : Fin 2) :
    ∀ r ∈ X.objects (mbarLoc L c (.svDone s)), r.fault = none := by
  refine (svDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c s).fault_free_selected hX
    (Notify.selected_gated_of_paths (K := kernel) (A := Assumptions.all) fun {i pc sp rank}
      hget hb ht hrec hpos => ?_)
  obtain ⟨r, hr, hid⟩ := hrec
  obtain ⟨-, -, -, -, hn⟩ := Reach.notify_rec hX hr hid
  have hq := hN.mmaSvArr hget hb
  refine ⟨deqLane L c 0, (deqLane_warp hp c 0).1.trans' (by omega), ?_⟩
  have h := (dqSlot hp hX hFw hR hI hB hN c s).gateE hX (b := 0) (i := i)
    (t := ((X.tr (mmaLane L X c)).take i).countP (commitsTo (mbarLoc L c (.svDone s))) - 1 + 1)
    (len_of_get hget) (by simp only [dqSlot]; omega) (by omega) 0
  simp only [dqSlot] at h
  exact h.tail (Reach.commit_notify (K := kernel) (L := L) hget hn)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # No record of an mbarrier object faults

The eleven families of the kernel's objects (`MbarFam`) are of three kinds, and each is
fault-free by the gates of its ring or by the counts of its one lane: the tensor-copy objects
`qTma`, `rawReady` (`qTma_fault`, `rawReady_fault`), the unit objects `lastStoreDone`,
`dequantReady`, `rawFree`, `coordReady`, `coordFree`, `soReady` and the commit objects `qUtccp`,
`qkDone`, `svDone`. One dispatch over the family (`mbar_fault`) gives every object of every
CTA. -/

/-! # The dequantized buffer ring's barriers do not fault

`dequantReady s` is a unit object of the 128 dequant lanes: a lane's arrival of use `t ≥ 1` has
`t + 1` successful polls of `svDone s` before it (`dequant_readyArr`), so by the ring's gate
(`KRing.gateF`) it follows the MMA lane's poll of `dequantReady s` with `t - 1` earlier ones
(`Unit.gated_of_paths`, `Unit.Obj.fault_free`). -/

/-! # The raw ring's barriers do not fault

`rawReady s` is a `TmaUnits` object of the TMA lane (`rawReady_fault`). `rawFree s` is a unit
object of the 128 dequant lanes: a lane's arrival of use `t ≥ 1` has `t + 1`
successful polls of `rawReady s` before it (`RawInputs.deqArr`), so by the ring's gate
(`KRing.gateE`) it follows the TMA lane's poll of `rawFree s` with `t` earlier ones. -/

/-! # The index ring's barriers do not fault

`coordReady s` and `coordFree s` are unit objects (of the 32 index lanes and of the 129
consumers). An arrival of use `t ≥ 1` has `t + 1` successful polls of the other barrier before it
(`CoordInputs.idxArr`, `consArr`), so by the ring's gates (`KRing.gateF`, `gateE`) it follows the
other side's poll of its own barrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)
include hp hX hFw hR hI hB hN

/-- **No record of `coordReady s` faults.** -/
theorem coordReady_fault (c : Nat) (s : Fin 4) :
    ∀ r ∈ X.objects (mbarLoc L c (.coordReady s)), r.fault = none := by
  refine (coordReady_obj hp hX hFw hR hI hB c s).fault_free hX
    (Unit.gated_of_paths (K := kernel) (A := Assumptions.all) fun {a i pc sc} he hpos => ?_)
  have hn := hN.idxArr he
  refine ⟨coordCons L X c 0, ?_⟩
  have h := (coordSlot hp hX hFw hR hI hB hN c s).gateF hX (a := a) (i := i)
    (u := arrivals (mbarLoc L c (.coordReady s)) ((X.tr (idxLane L c a)).take i) - 1)
    (len_of_get he) (by simp only [coordSlot]; omega) 0
  simpa only [coordSlot, Nat.add_zero] using h

/-- **No record of `coordFree s` faults.** -/
theorem coordFree_fault (c : Nat) (s : Fin 4) :
    ∀ r ∈ X.objects (mbarLoc L c (.coordFree s)), r.fault = none := by
  refine (coordFree_obj hp hX hFw hR hI hB hN.tmaOne c s).fault_free hX
    (Unit.gated_of_paths (K := kernel) (A := Assumptions.all) fun {a i pc sc} he hpos => ?_)
  have hn := hN.consArr he
  refine ⟨idxLane L c 0, ?_⟩
  have h := (coordSlot hp hX hFw hR hI hB hN c s).gateE hX (b := a) (i := i)
    (t := arrivals (mbarLoc L c (.coordFree s)) ((X.tr (coordCons L X c a)).take i) - 1 + 1)
    (len_of_get he) (by simp only [coordSlot]; omega) (by omega) 0
  simpa only [coordSlot] using h

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
include hp hX hFw hR hI hB hN

/-- **No record of `rawFree s` faults.** -/
theorem rawFree_fault (c : Nat) (s : Fin 2) :
    ∀ r ∈ X.objects (mbarLoc L c (.rawFree s)), r.fault = none := by
  refine (rawFree_obj hp hX hFw hR hI hB c s).fault_free hX
    (Unit.gated_of_paths (K := kernel) (A := Assumptions.all) fun {a i pc sc} he hpos => ?_)
  have hn := hN.deqArr he
  refine ⟨tmaThread L X c, ?_⟩
  have h := (rawSlot hp hX hFw hR hI hB hN c s).gateE hX (b := a) (i := i)
    (t := arrivals (mbarLoc L c (.rawFree s)) ((X.tr (deqLane L c a)).take i) - 1 + 1)
    (len_of_get he) (by simp only [rawSlot]; omega) (by omega) 0
  simpa only [rawSlot] using h

/-- **No record of `rawReady s` faults**: the TMA lane's items, gated by its polls of `rawFree s`
(`tma_fault_ring`). -/
theorem rawReady_fault (c : Nat) (s : Fin 2) :
    ∀ r ∈ X.objects (mbarLoc L c (.rawReady s)), r.fault = none :=
  tma_fault_ring hX (rawReady_obj hp hX hFw hR hI hB hN.tmaOne c s) (by decide) (by decide)
    (rawSlot hp hX hFw hR hI hB hN c s) rfl rfl rfl rfl (fun he => hN.tmaArr he)
    (fun he hm => hN.tmaIss he hm)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **No record of `dequantReady s` faults.** -/
theorem dequantReady_fault (c : Nat) (s : Fin 2) :
    ∀ r ∈ X.objects (mbarLoc L c (.dequantReady s)), r.fault = none := by
  refine (dequantReady_obj hp hX hFw hR hI hB c s).fault_free hX
    (Unit.gated_of_paths (K := kernel) (A := Assumptions.all) fun {a i pc sc} he hpos => ?_)
  have hn := dequant_readyArr hp hX hFw (deqLane_warp hp c a) he
  refine ⟨mmaLane L X c, ?_⟩
  have h := (dqSlot hp hX hFw hR hI hB hN c s).gateF hX (a := a) (i := i)
    (u := arrivals (mbarLoc L c (.dequantReady s)) ((X.tr (deqLane L c a)).take i) - 1)
    (len_of_get he) (by simp only [dqSlot]; omega) 0
  simpa only [dqSlot, Nat.add_zero] using h

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **No record of an object of a family faults.** -/
theorem mbar_fault (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hN : DequantInputs L X) (hRaw : RawInputs L X) (hCo : CoordInputs L X) (c : Nat)
    (f : MbarFam) : ∀ r ∈ X.objects (mbarLoc L c f), r.fault = none := by
  cases f with
  | lastStoreDone => exact lastStore_fault hp hX hFw hR hI hB c
  | qTma => exact qTma_fault hp hX hFw hR hI hB c
  | qUtccp => exact qUtccp_fault hp hX hFw hR hI hB c
  | dequantReady s => exact dequantReady_fault hp hX hFw hR hI hB hN c s
  | rawReady s => exact rawReady_fault hp hX hFw hR hI hB hRaw c s
  | rawFree s => exact rawFree_fault hp hX hFw hR hI hB hRaw c s
  | coordReady s => exact coordReady_fault hp hX hFw hR hI hB hCo c s
  | coordFree s => exact coordFree_fault hp hX hFw hR hI hB hCo c s
  | qkDone s => exact qkDone_fault hp hX hFw hR hI hB c s
  | soReady s => exact soReady_fault hp hX hFw hR hI hB c s
  | svDone s => exact svDone_fault hp hX hFw hR hI hB hN c s

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

section
-- domain: consistent
public section

/-! # The P exchange's thread accesses are ordered

A thread access of a byte of `pExchange` is warpgroup 0's (`access_region`, the rows of
`wg0_pexUse`): a peer store `pst` of block `r` after `2 r + 1` barrier-9 events and `r` of its
warp pair's, a peer load `pld` after `2 r + 1` and `r + 1`, a P store `ost` after `2 r + 2` and
`r + 1`. Two such accesses of one byte (one a write) are ordered:

* different barrier-9 counts: barrier 9 orders the one after fewer before the other
  (`bar9_order`; the counts of a `pst`/`pld` and an `ost` have different parity);
* equal counts, so both of block `r` and a `pst` and a `pld` (two `pst` or two `ost` are one
  thread's, `wg0Pst_inj`, `wg0Ost_inj`): the byte lies in the quadrant of the load's warp
  `w ^^^ 2` of the store's, the pair of one parity, and the pair barrier orders the store (count
  `r`) before the load (count `r + 1`, `barId_order`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A thread access of `pExchange`** at event `e` of lane `g`, index `k`: warpgroup 0's, not a
barrier event, in CTA `cta`, a peer store, peer load or P store of a block `r` with its counts. -/
structure PexCls (P : Params) (L : Launch) (X : Execution) (g k : Nat) (e : Event) (w : Bool)
    (o cta : Nat) : Prop where
  get : X.get (g, k) = some e
  warp : MbarRow.warp L g < 4
  n9 : Execution.isBarId 9 e = false
  np : Execution.isBarId (10 + MbarRow.warp L g % 2) e = false
  cta : cta = g / L.block
  use : ∃ r < blocksOf P L (g / L.block), PexUse (g % L.block) w o r
    (((X.tr g).take k).countP (Execution.isBarId 9))
    (((X.tr g).take k).countP (Execution.isBarId (10 + MbarRow.warp L g % 2))) ∧
    PexBlk L X g k r
  /-- A write at an even barrier-9 count is a P store (pcs 704 to 707); a peer store's is odd. -/
  ostPc : w = true → (((X.tr g).take k).countP (Execution.isBarId 9) % 2 = 0 ↔
    ∃ j < 4, e.pc = 704 + j)

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)

include hp hX hFw in
/-- **The class of a thread access of `pExchange`**: warpgroup 0's, with its place and counts. -/
theorem pex_cls {c g k : Nat} {a : Acc} {w : Bool} {l : Loc}
    (hi : X.Access (g, k) a w) (hc : a.Covers l) (hl : MemRow.LocIn L c .pExchange l) :
    ∃ e, PexCls P L X g k e w (l.addr - L.sharedBase - 204800) l.cta ∧
      (w = true → ∃ bs, X.Writes (g, k) a bs) := by
  obtain ⟨e, he, hr⟩ := access_region hp hX hFw hi hc hl.1
  have hrow : MbarRow.Wg0At L g e.pc ∧ MemRow.LocIn L (g / L.block) .pExchange l := by
    rcases hr with ⟨-, h⟩ | ⟨hat, (h | h | h) | h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨-, r, h | h⟩ <;>
      first
      | exact ⟨hat, h⟩
      | exact absurd (locIn_eq h hl).2 (by simp)
  obtain ⟨hat, hl'⟩ := hrow
  obtain ⟨hw, hn9, hnp, hcta, hwr, hu, hpar⟩ := wg0_pexUse hp hX hFw he hat hi hc hl'
  exact ⟨e, ⟨he, hw, hn9, hnp, hcta, hu, hpar⟩, hwr⟩

end

/-- A lane's warp is its thread index's. -/
theorem warp_tid (hp : Pre P L m) (g : Nat) : MbarRow.warp L g = g % L.block / 32 := by
  simp only [MbarRow.warp, tidOf_x_eq hp, hp.block]

/-- The warp of the quadrant `w ^^^ 2` has the parity of `w`. -/
theorem xor2_mod : ∀ w < 4, (w ^^^ 2) % 2 = w % 2 := by decide

/-- A thread index and a CTA index name a thread. -/
private theorem thr_eq {g h : Nat} (h1 : g % L.block = h % L.block)
    (h2 : g / L.block = h / L.block) : g = h := by
  rw [← Nat.div_add_mod g L.block, ← Nat.div_add_mod h L.block, h1, h2]

private theorem pex_n9_le {t o r n9 np : Nat} {w : Bool} (h : PexUse t w o r n9 np) :
    n9 ≤ 2 * r + 2 := by
  unfold PexUse at h
  omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : BarRows P L X)
include hp hX hFw hR

/-- A peer store is before the peer load of its warp pair's partner of the same block (equal
barrier-9 counts): the pair barrier. -/
theorem pex_sp {g k h j : Nat} {e f : Event} {o c : Nat} {w w' : Bool}
    (hg : PexCls P L X g k e w o c) (hh : PexCls P L X h j f w' o c) (hw : w = true)
    (hw' : w' = false)
    (heq : ((X.tr g).take k).countP (Execution.isBarId 9) =
      ((X.tr h).take j).countP (Execution.isBarId 9)) :
    baseCausality L X (g, k) (h, j) := by
  obtain ⟨r, hr, hu, -⟩ := hg.use
  obtain ⟨s, hs, hu', -⟩ := hh.use
  have hg' := V5.Frame.lt_of_get hX hg.get
  have hh' := V5.Frame.lt_of_get hX hh.get
  have hwg := warp_tid hp g
  have hwh := warp_tid hp h
  have hb := hp.block
  have hq : ∀ x : Nat, x % L.block / 32 < 4 → x % L.block / 32 ^^^ 2 < 4 := fun x hx =>
    Nat.xor_lt_two_pow (n := 2) hx (by omega)
  have hx1 := hq g (by rw [← hwg]; exact hg.warp)
  have hx2 := xor2_mod (g % L.block / 32) (by rw [← hwg]; exact hg.warp)
  subst hw hw'
  simp only [PexUse, Bool.true_eq_false, Bool.false_eq_true, false_and, or_false,
    false_or, true_and] at hu hu'
  obtain ⟨h1', h2', j2, hj2, el, hel, h3', h4'⟩ := hu'
  rcases hu with ⟨h1, h2, j1, hj1, h3, h4⟩ | ⟨h1, -⟩
  swap
  · omega
  have hh4 : h % L.block / 32 < 4 := by rw [← hwh]; exact hh.warp
  have hpar : MbarRow.warp L h % 2 = MbarRow.warp L g % 2 := by
    have e1 : h % L.block / 32 = g % L.block / 32 ^^^ 2 := by omega
    rw [hwh, hwg, e1, hx2]
  obtain rfl : r = s := by omega
  rw [hpar] at h2'
  have hmem : barIn (10 + MbarRow.warp L g % 2) ((g % L.block) / 32) = true := by
    have hg4 : g % L.block / 32 < 4 := by rw [← hwg]; exact hg.warp
    have hp2 : MbarRow.warp L g % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [barIn]
    split_ifs <;> simp only [decide_eq_true_eq] <;> omega
  exact barId_order hp hX hR ⟨hg', hh', hg.cta.symm.trans hh.cta⟩ hmem hg.get hg.np
    (List.getElem?_eq_some_iff.mp hh.get).1 (by omega) fun jx pcx hx => by
    have := wg0_pairExit hp hX hFw hg.warp hx
    omega

/-- **Two thread accesses of one byte of `pExchange`, one a write, are ordered** (or one thread's):
by barrier 9's counts, and for a peer store and the partner's load of one block by the pair
barrier. -/
theorem pex_ord {g k h j : Nat} {e f : Event} {o c : Nat} {w w' : Bool}
    (hg : PexCls P L X g k e w o c) (hh : PexCls P L X h j f w' o c) (hw : w = true ∨ w' = true) :
    g = h ∨ baseCausality L X (g, k) (h, j) ∨ baseCausality L X (h, j) (g, k) := by
  obtain ⟨r, hr, hu, -⟩ := hg.use
  obtain ⟨s, hs, hu', -⟩ := hh.use
  have hg' := V5.Frame.lt_of_get hX hg.get
  have hh' := V5.Frame.lt_of_get hX hh.get
  have hcta : SameCta L g h := ⟨hg', hh', hg.cta.symm.trans hh.cta⟩
  have hcta' : SameCta L h g := ⟨hh', hg', hh.cta.symm.trans hg.cta⟩
  have b1 := pex_n9_le hu
  have b2 := pex_n9_le hu'
  rcases lt_trichotomy (((X.tr g).take k).countP (Execution.isBarId 9))
      (((X.tr h).take j).countP (Execution.isBarId 9)) with hlt | heq | hgt
  · exact .inr (.inl (bar9_order hp hX hFw hR hcta hg.warp hg.get hg.n9
      (List.getElem?_eq_some_iff.mp hh.get).1 hlt (by omega)))
  · have hwg := warp_tid hp g
    have hwh := warp_tid hp h
    have hb := hp.block
    have ht1 : g % L.block < 128 := by have := hg.warp; omega
    have ht2 : h % L.block < 128 := by have := hh.warp; omega
    unfold PexUse at hu hu'
    rcases hu with ⟨hw1, h1, h2, j1, hj1, h3, h4⟩ | ⟨hw1, h1, h2, j1, hj1, el1, hel1, h3, h4⟩ |
        ⟨hw1, h1, h2, j1, hj1, el1, hel1, h3, h4⟩ <;>
      rcases hu' with ⟨hw2, h1', h2', j2, hj2, h3', h4'⟩ |
        ⟨hw2, h1', h2', j2, hj2, el2, hel2, h3', h4'⟩ |
        ⟨hw2, h1', h2', j2, hj2, el2, hel2, h3', h4'⟩
    · refine .inl (thr_eq ?_ (hg.cta.symm.trans hh.cta))
      exact (MemRow.wg0Pst_inj ht1 ht2 hj1 hj2 (by omega)).1
    · exact .inr (.inl (pex_sp hp hX hFw hR hg hh hw1 hw2 heq))
    · omega
    · exact .inr (.inr (pex_sp hp hX hFw hR hh hg hw2 hw1 heq.symm))
    · rcases hw with h | h <;> simp_all
    · omega
    · omega
    · omega
    · refine .inl (thr_eq ?_ (hg.cta.symm.trans hh.cta))
      exact (MemRow.wg0Ost_inj ht1 ht2 hj1 hj2 hel1 hel2 (by omega)).1
  · exact .inr (.inr (bar9_order hp hX hFw hR hcta' hh.warp hh.get hh.n9
      (List.getElem?_eq_some_iff.mp hg.get).1 hgt (by omega)))

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The P tile's writes and the PV MMA's asynchronous read

A thread write `W` of the P exchange (a peer store or a P store of warpgroup 0's lane `h`, block
`r`, `PexBlk`) and the asynchronous read of operand A by a PV MMA `A` of the MMA lane of the CTA
(block `d`, `mma_pvBlock`): the score ring of slot `r % 2`, use `r / 2` orders them.

* `r ≤ d` (`pex_before`): the lane's proxy fence (the event before its arrival of use `r / 2` on
  `soReady`, `wg0_fenceArr`) follows `W`, the arrival is observed by the MMA lane's poll before `A`
  (`soReady_after`): `ProxyBefore W A`.
* `r > d` (`pex_after`): the lane's poll of `qkDone` for use `r / 2` before `W` observes the
  notification of the commit tracking `A` (`mma_first_obs`), so `A` finished before `W`
  (`completed_mma_source_before_store`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- An arrival on `soReady` by a lane of warpgroup 0 is at pc 1122. -/
theorem soArr_pc (hR : MbarRows P L X) {c g k pc tx n : Nat} {s : Fin 2} {rel : Bool}
    {sc : MbarScope} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .arrive (mbarLoc L c (.soReady s)) tx n rel sc⟩) :
    pc = 1122 := by
  rcases mbar_use hR hg he rfl with ⟨-, ⟨-, j, -, -, hk⟩⟩ | ⟨hat, h⟩ | ⟨hat, h⟩ | ⟨-, h⟩ |
    ⟨-, h⟩ | ⟨hat, h⟩
  · cases hk
  · cases h with
    | lastStore _ hl _ | coordReady _ hl _ | coordFree _ hl _ | qkDone _ hl _ | svDone _ hl _ =>
      exact absurd (fam_eq hl).2 (by simp)
    | soReady hpc _ _ => exact hpc
  all_goals
    exfalso
    cases h <;> first
      | (simp_all [MbarRow.Wait, MbarRow.Commit, MbarRow.Arrive]; done)
      | exact absurd (fam_eq ‹_›).2 (by simp)

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **The write, a fence of its lane, then the MMA**: a thread write of warpgroup 0's block `r`
is before the arrival that ends the block, whose proxy fence is before the PV MMA of block
`d ≥ r` after its poll. -/
theorem pex_fence {h k g i pc bb d : Nat} {f : Event} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {o c r : Nat} {a : Acc} {bs : List Byte}
    (hW : PexCls P L X h k f true o c) (hr : PexBlk L X h k r)
    (hwr : X.Writes (h, k) a bs) (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩)
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hd : ∀ j : Fin 2, okPolls (mbarLoc L (g / L.block) (.soReady j)) ((X.tr g).take i) =
      ringUses 2 j (d + 1)) (hrd : r ≤ d) :
    ∃ jf, X.IsProxyFence (h, jf) (.async (some (.shared .cta))) none ∧ k < jf ∧
      jf < (X.tr h).length ∧ baseCausality L X (h, jf) (g, i) := by
  have hh : h < L.threads := V5.Frame.lt_of_get hX hW.get
  have hg' : g < L.threads := V5.Frame.lt_of_get hX hx
  have hil : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hx).1
  have hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.soReady (slot2 r)))
      ((X.tr g).take i) := by
    have h1 := hd (slot2 r)
    rw [hc] at h1
    rw [h1]
    show r / 2 + 1 ≤ ringUses 2 (r % 2) (d + 1)
    unfold ringUses
    omega
  obtain ⟨ia, pca, hga, hq, hbc⟩ := TmRace.soReady_after hp hX hFw hR hI hB hh hW.warp hg hc hil
    hpol
  have harr : arrivals (mbarLoc L (h / L.block) (.soReady (slot2 r))) ((X.tr h).take k) =
      r / 2 := by
    rw [(hr (slot2 r)).2]
    show ringUses 2 (r % 2) r = r / 2
    unfold ringUses
    omega
  have hki : k ≤ ia := by
    rcases hq _ le_rfl k harr with h1 | h1
    · exact h1
    · omega
  obtain rfl : pca = 1122 := soArr_pc hR hh hga
  obtain ⟨jf, hia, hfence⟩ := wg0_fenceArr hp hX hFw hW.warp hga
  obtain ⟨pcw, hwk⟩ := hwr
  obtain ⟨pcf, hfg⟩ := hfence
  have hkjf : k < jf := by
    have hn1 : k ≠ ia := fun h1 => by
      rw [h1] at hwk
      rw [hwk] at hga
      cases hga
    have hn2 : k ≠ jf := fun h1 => by
      rw [h1] at hwk
      rw [hwk] at hfg
      cases hfg
    omega
  exact ⟨jf, ⟨pcf, hfg⟩, hkjf, (List.getElem?_eq_some_iff.mp hfg).1, hbc jf (by omega)⟩

/-- **The write first, in the tcgen05 order**: the write of warpgroup 0's block `r` has a `TcStep`
path to the PV MMA of block `d ≥ r`. -/
theorem pex_tc {h k g i pc bb d : Nat} {f : Event} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {o c r : Nat} {a : Acc} {bs : List Byte}
    (hW : PexCls P L X h k f true o c) (hr : PexBlk L X h k r)
    (hwr : X.Writes (h, k) a bs) (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩)
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hd : ∀ j : Fin 2, okPolls (mbarLoc L (g / L.block) (.soReady j)) ((X.tr g).take i) =
      ringUses 2 j (d + 1)) (hrd : r ≤ d) :
    Relation.TransGen (TcMma.TcStep L X) (h, k) (g, i) := by
  obtain ⟨jf, ⟨pcf, hfg⟩, hkjf, hflen, hbc⟩ := pex_fence hp hX hFw hR hI hB hW hr hwr hx hg hc
    hd hrd
  refine .head (.inl (.single (.inl (po_of_not_access (e := (h, k)) (f := (h, jf)) rfl hkjf
    hflen ?_)))) (.single (.inl hbc))
  rw [hfg]
  rfl

/-- **The write first**: a thread write of warpgroup 0's block `r` is ordered before the PV MMA's
read of block `d ≥ r`. -/
theorem pex_before {h k g i pc bb idx d : Nat} {f : Event} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {o c r : Nat} {a : Acc} {bs : List Byte} {l : Loc}
    (hW : PexCls P L X h k f true o c) (hr : PexBlk L X h k r)
    (hwr : X.Writes (h, k) a bs) (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩)
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hd : ∀ j : Fin 2, okPolls (mbarLoc L (g / L.block) (.soReady j)) ((X.tr g).take i) =
      ringUses 2 j (d + 1)) (hrd : r ≤ d) (hls : l.space = .shared) (hlc : l.cta = h / L.block)
    (hf : X.MmaFootprint (g, i) false idx l) :
    modelCausality L X l (.thread (h, k)) (.async (g, i) (.mmaRead false idx)) := by
  have hh : h < L.threads := V5.Frame.lt_of_get hX hW.get
  have hg' : g < L.threads := V5.Frame.lt_of_get hX hx
  obtain ⟨jf, hfence, hkjf, hflen, hbc⟩ := pex_fence hp hX hFw hR hI hB hW hr hwr hx hg hc
    hd hrd
  obtain ⟨pcf, hfg⟩ := hfence
  obtain ⟨pcw, hwk⟩ := hwr
  refine ⟨⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, hf⟩,
    Acc.covers_at (k := 0) (show 0 < 1 by decide)⟩, .inl ⟨(h, jf), some (.shared .cta), none,
    ⟨pcf, hfg⟩, hh, ⟨hls, hlc⟩, ⟨hh, hg', congrArg L.clusterOfCta hc.symm⟩, ?_,
    hbc⟩⟩
  refine .single (.inl ⟨rfl, hkjf, hflen, fun hs => ?_⟩)
  have h1 := hs.1
  rw [hfg] at h1
  simp [Event.acc] at h1

/-- **The write after**: a thread write of warpgroup 0's block `r` is after the PV MMA's read of
block `d < r` finished. -/
theorem pex_after {h k g i pc bb idx d : Nat} {f : Event} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {o c r : Nat} {a : Acc} {bs : List Byte} {l : Loc}
    (hW : PexCls P L X h k f true o c) (hr : PexBlk L X h k r)
    (hwr : X.Writes (h, k) a bs) (hcov : a.Covers l)
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩)
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hd : ∀ j : Fin 2, ((X.tr g).take i).countP
      (V5.Domain.commitsTo (mbarLoc L (g / L.block) (.qkDone j))) = ringUses 2 j (d + 1))
    (hrd : d < r) (hls : l.space = .shared) (hf : X.MmaFootprint (g, i) false idx l) :
    ByteCausality L X l (.async (g, i) (.mmaRead false idx)) (.thread (h, k)) := by
  have hh : h < L.threads := V5.Frame.lt_of_get hX hW.get
  have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp hW.get).1
  have hcm : ((X.tr g).take i).countP
      (V5.Domain.commitsTo (mbarLoc L (h / L.block) (.qkDone (slot2 r)))) ≤ r / 2 := by
    have h1 := hd (slot2 r)
    rw [hc] at h1
    rw [h1]
    show ringUses 2 (r % 2) (d + 1) ≤ r / 2
    unfold ringUses
    omega
  have hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.qkDone (slot2 r)))
      ((X.tr h).take k) := by
    rw [(hr (slot2 r)).1]
    show r / 2 + 1 ≤ ringUses 2 (r % 2) (r + 1)
    unfold ringUses
    omega
  obtain ⟨j, hjk, ws, hobs, hsc, hbase⟩ :=
    TmRace.mma_first_obs hp hX hFw hR hI hB hx hh hW.warp hkl hg hc hcm hpol
  exact completed_mma_source_before_store (f := (h, k)) ⟨pc, hx⟩ hf (.inr ⟨ws, hobs, hsc⟩) rfl
    hjk hbase hls hwr hcov

/-- **A thread write and the PV MMA's read are ordered**: of one CTA's warpgroup 0 and MMA lane,
block `r` of the write and block `d` of the MMA. -/
theorem pex_tm {h k g i pc bb idx : Nat} {f : Event} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {o c : Nat} {a : Acc} {bs : List Byte} {l : Loc}
    (hW : PexCls P L X h k f true o c) (hwr : X.Writes (h, k) a bs) (hcov : a.Covers l)
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩) (hbb : bb < 256)
    (hat : MmaAt L g pc) (hlg : MemRow.LocIn L (g / L.block) .pExchange l)
    (hlc : l.cta = h / L.block) (hf : X.MmaFootprint (g, i) false idx l) :
    ByteCausality L X l (.thread (h, k)) (.async (g, i) (.mmaRead false idx)) ∨
      ByteCausality L X l (.async (g, i) (.mmaRead false idx)) (.thread (h, k)) := by
  have hc : g / L.block = h / L.block := hlg.2.1.symm.trans hlc
  have hT := tmem_rows hp hX hFw
  have hon := TmRace.pv_on hT hX hx hbb
  have hg : g = mmaLane L X (h / L.block) := by
    rw [← hc]
    exact laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
  obtain ⟨d, hd⟩ := mma_pvBlock hp hX hFw hx hat hbb
  obtain ⟨r, hr, hu, hblk⟩ := hW.use
  by_cases hrd : r ≤ d
  · exact .inl (.direct (pex_before hp hX hFw hR hI hB hW hblk hwr hx hg hc
      (fun j => (hd j).1) hrd hlg.1 hlc hf))
  · exact .inr (pex_after hp hX hFw hR hI hB hW hblk hwr hcov hx hg hc
      (fun j => (hd j).2) (by omega) hlg.1 hf)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The P exchange is ordered

A conflict at a byte of `pExchange` is between two accesses of warpgroup 0's threads (`pex_cls`,
`pex_ord`: the barriers' counts) or between a thread's write (a peer store or a P store) and
the asynchronous operand read of a PV MMA (`async_region`: the only asynchronous access of the P
tile; `pex_tm`: the score ring). Two reads are no conflict. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hBar : BarRows P L X) (hR : MbarRows P L X) (hI : InitRows L X)
  (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

omit hR hI hB in
/-- **An asynchronous access of the P tile** is a PV MMA's read of operand A. -/
private theorem pex_async {g k : Nat} {p : AsyncCopy.Part} {a : Acc} {w : Bool} {l : Loc} {c : Nat}
    (hi : X.Intent (.async (g, k) p) a w) (hc : a.Covers l) (hl : MemRow.LocIn L c .pExchange l) :
    w = false ∧ ∃ pc bb s acc mask idx, X.get (g, k) = some ⟨pc, .tc (.mma bb s acc mask)⟩ ∧
      bb < 256 ∧ MbarRow.MmaAt L g pc ∧ p = .mmaRead false idx ∧
      MemRow.LocIn L (g / L.block) .pExchange l ∧ X.MmaFootprint (g, k) false idx l := by
  rcases async_region hp hX hFw hi hc hl.1 with ⟨r, hr⟩ | ⟨hr, pc, bb, s, acc, mask, idx, hget, hbb,
    hat, hp', hfp⟩ | ⟨r, hr, -⟩
  · exact absurd (locIn_eq hr hl).2 (by simp)
  · subst hp'
    exact ⟨hi.1, pc, bb, s, acc, mask, idx, hget, hbb, hat, rfl, hr, hfp⟩
  · exact absurd (locIn_eq hr hl).2 (by simp)

include hBar in
/-- **The P exchange is ordered.** -/
theorem pExchange_ordered : RegionOrdered L X .pExchange := by
  intro e f a b l hcon ha hb hl _
  obtain ⟨hne, we, wf, he, hf, hw, hov⟩ := hcon
  obtain ⟨c, hlc⟩ := hl
  have lift : ∀ {x y : EvId}, baseCausality L X x y →
      ByteCausality L X l (.thread x) (.thread y) := fun h => .direct (.of_base L h)
  cases e with
  | thread x =>
    obtain ⟨g, k⟩ := x
    have he' : X.Access (g, k) a we := he
    obtain ⟨e1, hg, hwg⟩ := pex_cls hp hX hFw he' ha hlc
    cases f with
    | thread y =>
      obtain ⟨h, j⟩ := y
      have hf' : X.Access (h, j) b wf := hf
      obtain ⟨f1, hh, -⟩ := pex_cls hp hX hFw hf' hb hlc
      rcases pex_ord hp hX hFw hBar hg hh hw with rfl | h1 | h1
      · exact same_thread he' hf' (fun h' => hne (by rw [h'])) hov l
      · exact .inl (lift h1)
      · exact .inr (lift h1)
    | async y q =>
      obtain ⟨gi, ki⟩ := y
      obtain ⟨hwf, pc, bb, s, acc, mask, idx, hget, hbb, hat, rfl, hlg, hfp⟩ :=
        pex_async hp hX hFw hf hb hlc
      subst hwf
      have hwe : we = true := by rcases hw with h | h <;> simp_all
      subst hwe
      obtain ⟨bs, hwr⟩ := hwg rfl
      exact pex_tm hp hX hFw hR hI hB hg hwr ha hget hbb hat hlg (hg.cta ▸ rfl) hfp
  | async x p =>
    obtain ⟨gi, ki⟩ := x
    obtain ⟨hwe, pc, bb, s, acc, mask, idx, hget, hbb, hat, rfl, hlg, hfp⟩ :=
      pex_async hp hX hFw he ha hlc
    subst hwe
    cases f with
    | thread y =>
      obtain ⟨h, j⟩ := y
      have hf' : X.Access (h, j) b wf := hf
      obtain ⟨f1, hh, hwh⟩ := pex_cls hp hX hFw hf' hb hlc
      have hwf : wf = true := by rcases hw with h | h <;> simp_all
      subst hwf
      obtain ⟨bs, hwr⟩ := hwh rfl
      exact (pex_tm hp hX hFw hR hI hB hh hwr hb hget hbb hat hlg (hh.cta ▸ rfl) hfp).symm
    | async y q =>
      obtain ⟨hwf, -⟩ := pex_async hp hX hFw hf hb hlc
      subst hwf
      rcases hw with h | h <;> cases h

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # A P-tile byte the PV MMA reads has a covering write before the read

The PV MMA of block `d` reads the P tile, the first 8192 bytes of `pExchange`, as A. A byte of the
tile is covered by one P store `(k, el)` of one lane `h` of warpgroup 0 (the places of `ost`:
`4096 (w / 2) + 512 (w % 2) + 16 l + 1024 k + 4 el`, a bijection of the lanes and stores onto the
bytes). The MMA's poll of `soReady (d % 2)` for use `d / 2` observes the lane's arrival of that
use (`soReady_after'`), which follows the lane's 16 stores of its block (`wg0_pStores`, with no
arrival between): the store's block `r` is at most `d`, and the store is before the read
(`pex_before`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The byte of the P tile at offset `o < 8192` is lane `t`'s store `(j, el)`**: its place. -/
private theorem pTile_place {o : Nat} (ho : o < 8192) :
    ∃ t j el y, t < 128 ∧ j < 4 ∧ el < 4 ∧ y < 4 ∧
      o = 4096 * (t / 32 / 2) + 512 * (t / 32 % 2) + 16 * (t % 32) + 1024 * j + 4 * el + y :=
  ⟨32 * (2 * (o / 4096) + o % 1024 / 512) + o % 512 / 16, o % 4096 / 1024, o % 16 / 4, o % 4,
    by omega, by omega, by omega, by omega, by omega⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **A P-tile byte a PV MMA reads has a covering write before the read**: a P store of a lane of
warpgroup 0 of the CTA. -/
theorem pv_visible {g i pc bb idx : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {l : Loc} (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb s acc mask)⟩) (hbb : bb < 256)
    (hat : MmaAt L g pc) (hf : X.MmaFootprint (g, i) false idx l)
    (hlg : MemRow.LocIn L (g / L.block) .pExchange l)
    (hl8 : l.addr < L.sharedBase + 204800 + 8192) :
    ∃ w a bs, X.MemWrites w a bs ∧ a.Covers l ∧
      ByteCausality L X l w (.async (g, i) (.mmaRead false idx)) := by
  have hon := TmRace.pv_on (tmem_rows hp hX hFw) hX hx hbb
  have hg : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
  obtain ⟨d, hd⟩ := mma_pvBlock hp hX hFw hx hat hbb
  have hg0 : g < L.threads := V5.Frame.lt_of_get hX hx
  have hil : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨hls, hlcta, hlo, hhi⟩ := id hlg
  simp only [Region.lo] at hlo
  obtain ⟨t, j, el, y, ht, hj, hel, hy, hoeq⟩ := pTile_place (o := l.addr - L.sharedBase - 204800)
    (by omega)
  -- the lane
  have hb384 : L.block = 384 := hp.block
  have hgrid : g / L.block < L.grid := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact hg0
  generalize hc : g / L.block = c at *
  let b : Fin 128 := ⟨t, ht⟩
  obtain ⟨hw4, hcb⟩ := wg0Lane_at hp c b
  have hh : wg0Lane L c b < L.threads := by
    have : (c + 1) * L.block ≤ L.grid * L.block := Nat.mul_le_mul_right _ hgrid
    simp only [wg0Lane, Launch.threads]
    nlinarith [b.isLt]
  set h := wg0Lane L c b with hhdef
  have hcc : g / L.block = h / L.block := by rw [hc, hcb]
  -- the arrival of the lane
  have hpol : d / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.soReady (slot2 d)))
      ((X.tr g).take i) := by
    have h1 := (hd (slot2 d)).1
    rw [← hcb] at h1
    rw [h1]
    show d / 2 + 1 ≤ ringUses 2 (d % 2) (d + 1)
    unfold ringUses
    omega
  obtain ⟨ia, pca, hga, hca, -, -⟩ := TmRace.soReady_after' hp hX hFw hR hI hB hh hw4
    (hg.trans (by rw [hcb])) hcc hil hpol
  obtain rfl : pca = 1122 := soArr_pc hR hh hga
  obtain ⟨i0, hi0, a, bs, hget0, hsz, hloc, hcnt⟩ := wg0_pStores hp hX hFw hw4 hga
    ⟨j, hj⟩ ⟨el, hel⟩
  have hwr : X.Writes (h, i0) a bs := ⟨_, hget0⟩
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
  have hacc : X.Access (h, i0) a true := .inr (.inl ⟨bs, hwr, rfl⟩)
  have hlg' : MemRow.LocIn L c .pExchange l := ⟨hls, hlcta, by simpa [Region.lo] using hlo,
    by simp only [Region.lo, Region.size]; omega⟩
  obtain ⟨e, hW, -⟩ := pex_cls hp hX hFw hacc hcov hlg'
  obtain ⟨r, -, -, hblk⟩ := hW.use
  have hrd : r ≤ d := by
    have h1 := (hblk (slot2 d)).2
    rw [hcnt, hca] at h1
    have h2 : d / 2 = ringUses 2 (d % 2) r := h1
    by_contra hlt
    unfold ringUses at h2
    omega
  refine ⟨.thread (h, i0), a, bs, .inl hwr, hcov, .direct ?_⟩
  refine pex_before hp hX hFw hR hI hB hW hblk hwr hx (hg.trans (by rw [hcb])) hcc
    (fun j' => ?_) hrd hls (by rw [hlcta, hcb]) hf
  rw [hc]
  exact (hd j').1

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

section

public section
-- Merged from Def.lean
/-! # The asynchronous uses of shared memory whose end is the protocols'

Each statement is about the trace of one execution: an operation issued by a lane of CTA `c`
finishes before an exit of `c` once `c` has exited (`SharedFinished`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX

/-- **A tensor load's arrival finishes before its CTA exits** (a gather: the dequant lanes' polls
of `rawReady`; the query load: the poll of `qTma`). -/
@[expose]
def LoadNotified (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i a (s : TensorCopy.Spec), X.TensorIssue i a s → CtaExited L X (i.1 / L.block) →
    SharedFinished L K A X (.async i (.notify .load)) (i.1 / L.block)

/-- **A query load's arrival finishes before its CTA exits** (the MMA lane's tensor loads of the
query tile: the poll of `qTma` at pc 1931 observes them). -/
@[expose]
def QueryNotified (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ g k pc a (s : TensorCopy.Spec), X.get (g, k) = some ⟨pc, .tensorIssue a s⟩ →
    MbarRow.MmaAt L g pc → CtaExited L X (g / L.block) →
    SharedFinished L K A X (.async (g, k) (.notify .load)) (g / L.block)

/-- **A Tensor Core MMA or copy finishes before its CTA exits** (the last `svDone` commit that
warpgroup 0's poll at pc 1184 observes tracks it). -/
@[expose]
def MmaFinished (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i, ((∃ d s acc mask, X.MmaIssue i d s acc mask) ∨ ∃ cp, X.CpIssue i cp) →
    CtaExited L X (i.1 / L.block) → SharedFinished L K A X (.async i .mmaDone) (i.1 / L.block)

/-- **A commit's arrival finishes before its CTA exits.** -/
@[expose]
def CommitFinished (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i s rank m, X.Commit i s → TcCommit.target s rank = some m → CtaExited L X (i.1 / L.block) →
    SharedFinished L K A X (.async i (.tcNotify rank)) (i.1 / L.block)

/-- **A tensor store's source reads finish before its CTA exits.** -/
@[expose]
def StoreFinished (L : Launch) (K : Kernel) (A : List Assumption) (X : Execution) : Prop :=
  ∀ i a (s : TensorStore.Spec), X.TensorStoreIssue i a s → CtaExited L X (i.1 / L.block) →
    SharedFinished L K A X (.async i .readsDone) (i.1 / L.block)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

public section
-- Merged from Exit.lean
/-! # The exit that follows an event of an exited CTA -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX

variable {L : Launch} {m : Mem0} {X : Execution}

/-- **An event that is no exit is followed, in its lane, by the lane's exit** once its CTA
exited. -/
theorem exit_after (hX : Consistent L kernel Assumptions.all m X) {i : EvId} {e : Event}
    (he : X.get i = some e) (hne : e.kind ≠ .exit) (hx : CtaExited L X (i.1 / L.block)) :
    ∃ finish, OwnerExit L X (i.1 / L.block) finish ∧ TraceBefore X i finish := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨tag, hl⟩ := hx i.1 hg rfl
  rw [List.getLast?_eq_getElem?] at hl
  have hGet : X.get (i.1, (X.tr i.1).length - 1) = some ⟨tag, .exit⟩ := hl
  have hi := PTX.len_of_get he
  have hLast := PTX.len_of_get hGet
  have hlt : i.2 < (X.tr i.1).length - 1 := by
    by_contra hn
    have hIndex : i = (i.1, (X.tr i.1).length - 1) := Prod.ext rfl (by omega)
    have hEq := Option.some.inj ((hIndex ▸ he).symm.trans hGet)
    exact hne (congrArg Event.kind hEq)
  exact ⟨(i.1, (X.tr i.1).length - 1), ⟨hg, rfl, tag, hGet⟩, rfl, hlt, hLast⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

public section
-- Merged from Obs.lean
/-! # An observed update finishes before its observer exits

A successful poll `w` that observes the update `x` of an object (`WaitObserves`) is a canonical
spin: it resumes the lane's exit, so `x`'s completion is before that exit in the lifetime order of
the object (the object's order from `x` to `w`, then the dependency edge). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.AsyncCopy

variable {L : Launch} {m : Mem0} {X : Execution}

/-- **A returned poll of an exited lane enables the lane's exit.** -/
theorem exit_after_poll (hX : Consistent L kernel Assumptions.all m X) {w : EvId} {mb : Loc}
    {tag parity : Nat} {acq : Bool} {scope : MbarScope}
    (hw : X.get w = some ⟨tag, .wait mb parity true acq scope⟩)
    (hx : CtaExited L X (w.1 / L.block)) : ∃ finish, OwnerExit L X (w.1 / L.block) finish ∧
      Relation.TransGen (DepStep L kernel X) (.thread w, true) (.thread finish, false) := by
  obtain ⟨finish, he, htrace⟩ := exit_after hX hw (by simp) hx
  obtain ⟨_, hspin⟩ := poll_canonical hX hw
  exact ⟨finish, he, .single (DepStep.of_resumes L
    (Resumes.of_spin hw hspin htrace.1 htrace.2.1 htrace.2.2))⟩

/-- **An update a poll observes is enabled before an exit of the polling lane's CTA**: the
object's order from the update to the poll, then the dependency edge. -/
theorem observed_enabled (hX : Consistent L kernel Assumptions.all m X) {ref} {w : EvId}
    {mb : Loc} {acq : Bool} {scope : MbarScope} (hw : WaitObserves X ref w mb acq scope)
    (hx : CtaExited L X (w.1 / L.block)) :
    SharedEnabled L kernel Assumptions.all X (w.1 / L.block) ref := by
  obtain ⟨⟨tag, parity, he⟩, i, j, ri, rj, _, hi, hid, _, hj, hjd, _, _, hij, _, _, _⟩ := hw
  have hp := object_record_present hX.tma (List.mem_of_getElem? hi)
  rw [hid] at hp
  obtain ⟨finish, hExit, hPath⟩ := exit_after_poll hX he hx
  exact ⟨hp, finish, hExit, .inl ⟨.mbar mb, trivial,
    .head (.inr (.inl ⟨rfl, rfl, i, j, ri, rj, hi, hid, hj, hjd, hij⟩))
      (Relation.TransGen.mono (fun _ _ => Or.inl) _ _ hPath)⟩⟩

/-- **An update a poll observes finishes before the polling lane's exit.** -/
theorem observed_finished (hX : Consistent L kernel Assumptions.all m X) {ref} {w : EvId}
    {mb : Loc} {acq : Bool} {scope : MbarScope} (hw : WaitObserves X ref w mb acq scope)
    (hx : CtaExited L X (w.1 / L.block)) :
    SharedFinished L kernel Assumptions.all X ref (w.1 / L.block) :=
  (observed_enabled hX hw hx).finished

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

public section
-- Merged from Wg0Poll.lean
/-! # A lane of warpgroup 0 that exited has made its poll of `svDone`

A lane of warpgroup 0 of an exited CTA made its barrier-12 event before its exit
(`wg0_exitBar12`) and, before it, its poll of `svDone` at pc 1184 (`wg0_bar12_poll`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.AsyncCopy MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A warpgroup-0 lane of an exited CTA polled `svDone` at pc 1184**: the lane `Y` of warpgroup 0
that is first in its CTA. -/
theorem exit_poll1184 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) {y0 : Nat}
    (hy0 : y0 < L.threads) (hx : CtaExited L X (y0 / L.block)) :
    ∃ Y jw p, Y < L.threads ∧ Y / L.block = y0 / L.block ∧ warp L Y < 4 ∧
      X.get (Y, jw) = some ⟨1184, .wait (mbarLoc L (y0 / L.block)
        (.svDone (slot2 (blocksOf P L (y0 / L.block) - 1)))) p true true .cta⟩ := by
  have hb : 0 < L.block := by rw [hp.block]; decide
  set y := y0 / L.block * L.block with hydef
  have hyc : y / L.block = y0 / L.block := by rw [hydef]; exact Nat.mul_div_cancel _ hb
  have hy : y < L.threads := by
    have : y ≤ y0 := Nat.div_mul_le_self _ _
    omega
  have hy4 : warp L y < 4 := by
    simp only [warp, tidOf_x_eq hp, hp.block, hydef]
    omega
  obtain ⟨pcx, hlast⟩ := hx y hy hyc
  rw [List.getLast?_eq_getElem?] at hlast
  have hxy : X.get (y, (X.tr y).length - 1) = some ⟨pcx, .exit⟩ := hlast
  have hcnt := wg0_exitBar12 hp hX hFw hy4 hxy
  obtain ⟨j, pcj, hj, -⟩ := barId_nth hR hy (id := 12) (c := 0) (by omega)
  obtain rfl := wg0_bar12_pc hp hX hFw hy4 hj
  obtain ⟨jw, p, -, hpoll⟩ := wg0_bar12_poll hp hX hFw hy4 hj
  rw [hyc] at hpoll
  exact ⟨y, jw, p, hy, hyc, hy4, hpoll⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

public section
-- Merged from Mma.lean
/-! # An MMA or copy finishes before its CTA exits

Warpgroup 0's lane 0 of the CTA exits, so it made its barrier-12 event (`wg0_exitBar12`) and,
before it, its poll of `svDone` at pc 1184 (`wg0_bar12_poll`), which observes the notification of
the MMA lane's last commit, and that commit tracks every MMA and copy of the lane
(`svDone_done`). The poll is a canonical spin that resumes the lane's exit. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.AsyncCopy MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : BarRows P L X) (hMb : MbarRows P L X) (hI : InitRows L X)
  (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hMb hI hB hN

/-- **Every MMA and copy finishes before an exit of its CTA**, once the CTA exited. -/
theorem life_mma : MmaFinished L kernel Assumptions.all X := by
  intro i hi hx
  obtain ⟨y0, i0⟩ := i
  obtain ⟨pc0, k0, hx0, hk0⟩ : ∃ pc0 k0, X.get (y0, i0) = some ⟨pc0, .tc k0⟩ ∧
      ((∃ b sp acc mask, k0 = .mma b sp acc mask) ∨ ∃ cs, k0 = .cp cs) := by
    rcases hi with ⟨b, sp, acc, mask, pc0, hx0⟩ | ⟨cs, pc0, hx0⟩
    · exact ⟨pc0, _, hx0, .inl ⟨b, sp, acc, mask, rfl⟩⟩
    · exact ⟨pc0, _, hx0, .inr ⟨cs, rfl⟩⟩
  obtain ⟨hatm, h1853⟩ := TmRace.mma_role hp hX hFw hx0 hk0
  have hgm : y0 = mmaLane L X (y0 / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx0 (fun _ h => by cases h) ⟨hatm, h1853⟩
  have hgm' : mmaLane L X (y0 / L.block) = y0 := hgm.symm
  have hy0 : y0 < L.threads := V5.Frame.lt_of_get hX hx0
  obtain ⟨y, jw, p, hy, hyc, hy4, hpoll⟩ := exit_poll1184 hp hX hFw hR hy0 hx
  obtain ⟨hobs, -⟩ := svDone_done (pc0 := pc0) (i0 := i0) hp hX hFw hMb hI hB hN hy4
    (by rw [hgm']) hpoll (by rw [hgm']; exact hx0) (by rw [hgm']; exact hatm) h1853 hk0
  rw [hgm'] at hobs
  obtain ⟨finish, hOwn, hPath⟩ := exit_after_poll hX hpoll (by simpa only [hyc] using hx)
  obtain ⟨hd, hcb⟩ := CompletedBefore.of_observesMma (L := L) (K := kernel)
    (A := Assumptions.all) hX.tcCommit hobs hPath
  exact SharedFinished.of_completedBefore hd (by simpa only [hyc] using hOwn) hcb

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

public section
-- Merged from Store.lean
/-! # An output store's source reads finish before its lane exits

The assumption `storeDrain` (`Assumptions.lean`) selects the four output-store sites
(`tensor_store_origin`: a tensor store is at pc 1358, 1516, 1673 or 1831) and requires the
read completion of each selected store at its lane's exit (`TensorStore.ReadsDrainedBeforeExit`,
a constraint of every consistent execution). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A tensor store's source reads finish before its CTA exits.** -/
theorem life_store (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) : StoreFinished L kernel Assumptions.all X := by
  intro i a s hi hx
  obtain ⟨g, k⟩ := i
  obtain ⟨-, -, c, hc, hget, -⟩ := tensor_store_origin hp hX hFw hnu hi
  obtain ⟨finish, hfin, hb⟩ := exit_after hX hget (by simp) hx
  have hsel : TensorStore.Selected Assumptions.storeDrain.storeReadsBeforeExit X (g, k) := by
    refine ⟨_, a, s, hget, ?_⟩
    simp only [Assumptions.storeDrain]
    interval_cases c <;> decide
  have hmem : Assumptions.storeDrain ∈ Assumptions.all := by simp [Assumptions.all]
  have hd : TensorStore.ReadsDrainedBeforeExit Assumptions.storeDrain.storeReadsBeforeExit X :=
    hX.asm _ hmem
  exact SharedFinished.of_storeReadsDrained (A := Assumptions.all) (a := Assumptions.storeDrain)
    hmem hb hsel hfin hd

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
end

end

section

-- domain: consistent
public section

/-! # A commit's arrival finishes before its CTA exits

Every commit of the code is the arrive-on, at rank 0, of its CTA's MMA lane (`commit_kind`). The
query copy's and the QK commits' arrivals are observed by a poll of the exited CTA's lanes
(`commit_q_enabled`, `commit_qk_enabled`). The PV commit of the last block is observed by
warpgroup 0's poll at pc 1184 (`commit_pv_last_enabled`); the PV commit of an earlier block is
followed by a later commit of the lane, and the assumption `commitOrder` orders its arrive-on
before the next commit's (`SharedEnabled.of_commit_next`), whose chain is the induction's
hypothesis (a decreasing distance to the end of the lane's trace). -/

/-! # The commits whose arrival a poll observes

* The query copy's commit (pc 1982): the MMA lane's own poll of `qUtccp` at pc 1983, which the
  exited lane made (`mma_qUtPollExit`), observes it (`qUtccp_observes`).
* A QK commit (pc 2105) of use `u` of `qkDone s`: warpgroup 0's lane that exited made all the
  CTA's uses of the slot (`wg0_svPoll`), among them its `u`-th poll, which observes the commit
  (`Notify.Obj.observes`).

Each is enabled (`SharedEnabled`) before an exit of its CTA by the poll's lane. -/

/-! # What a commit of the code is

Every commit of the code is the arrive-on, at rank 0 of its one-CTA cluster, of the CTA's MMA
lane: at pc 1982 on `qUtccp`, at pc 2105 on a slot of `qkDone`, at pc 2148 on a slot of `svDone`
(`commit_kind`). Two events of a lane with one count of a predicate before them are one event
(`idx_eq_of_count`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.AsyncCopy MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A commit's only target rank is 0**, and it targets the mbarrier it names. -/
theorem commit_rank (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    {y i pc : Nat} {sp : TcCommit.Spec} {rank : Fin 16} {l : Loc}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (ht : TcCommit.target sp rank = some l) :
    rank = 0 ∧ l = sp.mbar ∧ TcCommit.target sp 0 = some sp.mbar := by
  obtain ⟨r, hr⟩ := mma_commitHit hp hX he rfl
  have h1 := mma_commitOne hp hX he
  have hr1 : r.val < 1 := by
    unfold TcCommit.target at hr
    split_ifs at hr with h
    omega
  have hk1 : rank.val < 1 := by
    unfold TcCommit.target at ht
    split_ifs at ht with h
    omega
  obtain rfl : r = 0 := Fin.ext (by omega)
  obtain rfl : rank = 0 := Fin.ext (by omega)
  exact ⟨rfl, Option.some.inj (ht.symm.trans hr), hr⟩

/-- **The kind of a commit**: the commit of an exited-or-not CTA's MMA lane, by its pc. -/
theorem commit_kind (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hMb : MbarRows P L X) {y i pc : Nat} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) :
    y < L.threads ∧ y = mmaLane L X (y / L.block) ∧
      ((pc = 1982 ∧ sp.mbar = mbarLoc L (y / L.block) .qUtccp) ∨
        (pc = 2105 ∧ ∃ s, sp.mbar = mbarLoc L (y / L.block) (.qkDone s)) ∨
        (pc = 2148 ∧ ∃ s, sp.mbar = mbarLoc L (y / L.block) (.svDone s))) := by
  have hw := mma_commit_warp hp hX hFw he
  have hpc := commit_pcs hX he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  have hat : MmaOn L y pc := ⟨⟨hw, by omega, by omega⟩, by omega⟩
  obtain ⟨r, htg⟩ := mma_commitHit hp hX he rfl
  have hy := V5.Frame.lt_of_get hX he
  refine ⟨hy, laneOn_eq (mmaOne hp hX hFw) he (fun _ h => by cases h) hat, ?_⟩
  cases hMb.mma hy he hat.1 (l := sp.mbar) ⟨r, htg⟩ with
  | qLoad hq => simp only [qLoadPcs, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  | qArrive hq => simp only at hq; omega
  | qWait hq => simp only at hq; omega
  | qCommit hq hl => exact .inl ⟨hq, hl⟩
  | qCopyWait hq => simp only at hq; omega
  | kvWait hq => simp only at hq; omega
  | qkCommit hq hl => exact .inr (.inl ⟨hq, _, hl⟩)
  | soWait hq => simp only at hq; omega
  | svCommit hq hl => exact .inr (.inr ⟨hq, _, hl⟩)

/-- **Two events of a thread that satisfy a predicate, with one count of it before them, are one
event.** -/
theorem idx_eq_of_count {p : Event → Bool} {y i j : Nat} {e e' : Event}
    (hi : X.get (y, i) = some e) (hj : X.get (y, j) = some e') (hp : p e = true)
    (hp' : p e' = true) (h : ((X.tr y).take i).countP p = ((X.tr y).take j).countP p) :
    i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · have e1 := V5.Core.countP_take_succ hi hp
    have e2 := V5.Core.countP_take_mono p (X.tr y) (show i + 1 ≤ j from h1)
    omega
  · exact h1
  · have e1 := V5.Core.countP_take_succ hj hp'
    have e2 := V5.Core.countP_take_mono p (X.tr y) (show j + 1 ≤ i from h1)
    omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.MbarRing PTX.AsyncCopy MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hMb : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hMb hI hB

/-- **The query copy's commit is enabled before an exit of its CTA.** -/
theorem commit_q_enabled {y i : Nat} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨1982, .tc (.commit sp)⟩)
    (hm : sp.mbar = mbarLoc L (y / L.block) .qUtccp) (hy : y < L.threads)
    (hgm : y = mmaLane L X (y / L.block)) (hx : CtaExited L X (y / L.block)) :
    SharedEnabled L kernel Assumptions.all X (y / L.block) (.async (y, i) (.tcNotify 0)) := by
  obtain ⟨pcx, hlast⟩ := hx y hy rfl
  rw [List.getLast?_eq_getElem?] at hlast
  have hxy : X.get (y, (X.tr y).length - 1) = some ⟨pcx, .exit⟩ := hlast
  have hw4 := mma_commit_warp hp hX hFw he
  have hpoll := mma_qUtPollExit hp hX hFw he (fun _ h => by cases h)
    ⟨by simp only; omega, by simp only; omega⟩ hw4 hxy
  have hEnough : 0 + 1 ≤ okPolls (mbarLoc L (y / L.block) .qUtccp)
      ((X.tr y).take (X.tr y).length) := by
    rw [List.take_length]
    exact hpoll
  obtain ⟨j, pcj, p, acq, sc, -, hget, -⟩ := MbarRing.Poll.exists_nth hEnough
  have hC1 : (X.tr (mmaLane L X (y / L.block))).countP
      (V5.Domain.commitsTo (mbarLoc L (y / L.block) .qUtccp)) ≤ 1 := by
    rw [← hgm]
    exact mma_commits_le hp hX hFw hw4
  obtain ⟨-, -, i', sp', rank', hget', hmb', htg', hrank', hobs⟩ :=
    qUtccp_observes hp hX hFw hMb hI hB (mmaOne hp hX hFw) hC1 hget
  rw [← hgm] at hget' hobs hC1
  have hpi : V5.Domain.commitsTo (mbarLoc L (y / L.block) .qUtccp)
      ⟨1982, .tc (.commit sp)⟩ = true := by
    simp [V5.Domain.commitsTo, hm]
  have hpi' : V5.Domain.commitsTo (mbarLoc L (y / L.block) .qUtccp)
      ⟨1982, .tc (.commit sp')⟩ = true := by
    simp [V5.Domain.commitsTo, hmb']
  have h1 := countP_lt_of_get (p := V5.Domain.commitsTo (mbarLoc L (y / L.block) .qUtccp)) he hpi
  have h2 := countP_lt_of_get (p := V5.Domain.commitsTo (mbarLoc L (y / L.block) .qUtccp))
    hget' hpi'
  simp only at h1 h2
  obtain rfl := idx_eq_of_count hget' he hpi' hpi (by omega)
  obtain ⟨rfl, -⟩ := commit_rank hp hX hget' htg'
  exact observed_enabled hX hobs hx

/-- **A QK commit is enabled before an exit of its CTA**: the poll of warpgroup 0's lane that
exited, with as many earlier polls of the slot as the commit has earlier commits to it. -/
theorem commit_qk_enabled (hBar : BarRows P L X) {y i : Nat}
    {s : Fin 2} {sp : TcCommit.Spec} (he : X.get (y, i) = some ⟨2105, .tc (.commit sp)⟩)
    (hm : sp.mbar = mbarLoc L (y / L.block) (.qkDone s)) (hy : y < L.threads)
    (hgm : y = mmaLane L X (y / L.block)) (hx : CtaExited L X (y / L.block)) :
    SharedEnabled L kernel Assumptions.all X (y / L.block) (.async (y, i) (.tcNotify 0)) := by
  obtain ⟨-, r, hr, hs, hcnt⟩ := mma_qkBlock hp hX hFw he hm
  obtain ⟨Y, jw, p, hYt, hYc, hY4, hpoll⟩ := exit_poll1184 hp hX hFw hBar hy hx
  obtain ⟨-, -, -, -, hall⟩ := wg0_svPoll hp hX hFw hpoll
  have hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (y / L.block) (.qkDone s)) ((X.tr Y).take jw) := by
    rw [hall s, hs]
    simp only [slot2, ringUses]
    omega
  obtain ⟨j, pcj, pp, acq, sc, hjk, hget, hq⟩ := MbarRing.UnitHandoff.exists_poll hpol
  obtain ⟨b', hbq⟩ := wg0_lane hp (g := Y) (pc := 103) ⟨hY4, by omega, by omega⟩
  rw [hYc] at hbq
  have O := qkDone_obj hp hX hFw hMb hI hB (mmaOne hp hX hFw) (y / L.block) s
  rw [hbq] at hget hq
  obtain ⟨ic, pcc, sp', rank', hcom, hmb, htg, hcnt', hrank, hobs⟩ :=
    O.observes hX (u := r / 2) (qkReach hp hX hFw hMb hI hB (y / L.block) s b') hget hq
  rw [← hbq] at hget hobs
  rw [← hgm] at hcom hobs hcnt'
  have hpi : V5.Domain.commitsTo (mbarLoc L (y / L.block) (.qkDone s))
      ⟨2105, .tc (.commit sp)⟩ = true := by
    simp [V5.Domain.commitsTo, hm]
  have hpi' : V5.Domain.commitsTo (mbarLoc L (y / L.block) (.qkDone s))
      ⟨pcc, .tc (.commit sp')⟩ = true := by
    simp [V5.Domain.commitsTo, hmb]
  obtain rfl := idx_eq_of_count hcom he hpi' hpi (by rw [hcnt, hcnt'])
  obtain ⟨rfl, -⟩ := commit_rank hp hX hcom htg
  have hx' : CtaExited L X ((Y, j).1 / L.block) := by
    simp only [hYc]
    exact hx
  simpa only [hYc] using observed_enabled hX hobs hx'

/-- **The last PV commit is enabled before an exit of its CTA**: warpgroup 0's poll of `svDone`
at pc 1184 observes it. -/
theorem commit_pv_last_enabled (hBar : BarRows P L X) (hN : DequantInputs L X)
    {y i pc : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩)
    (hm : sp.mbar = mbarLoc L (y / L.block) (.svDone s)) (hy : y < L.threads)
    (hgm : y = mmaLane L X (y / L.block)) (hx : CtaExited L X (y / L.block))
    (hs : s = slot2 (blocksOf P L (y / L.block) - 1))
    (hcnt : ((X.tr y).take i).countP (V5.Domain.commitsTo (mbarLoc L (y / L.block) (.svDone s))) =
      (blocksOf P L (y / L.block) - 1) / 2) :
    SharedEnabled L kernel Assumptions.all X (y / L.block) (.async (y, i) (.tcNotify 0)) := by
  obtain ⟨Y, jw, p, hYt, hYc, hY4, hpoll⟩ := exit_poll1184 hp hX hFw hBar hy hx
  obtain ⟨-, ic, pci, spi, rank, hgc, hmi, hti, hci, hrk, hobs⟩ :=
    svDone_last hp hX hFw hMb hI hB hN hY4 hpoll
  rw [← hs] at hmi hti hci hobs
  rw [← hgm] at hgc hobs hci
  have hpi : V5.Domain.commitsTo (mbarLoc L (y / L.block) (.svDone s))
      ⟨pc, .tc (.commit sp)⟩ = true := by
    simp [V5.Domain.commitsTo, hm]
  have hpi' : V5.Domain.commitsTo (mbarLoc L (y / L.block) (.svDone s))
      ⟨pci, .tc (.commit spi)⟩ = true := by
    simp [V5.Domain.commitsTo, hmi]
  obtain rfl := idx_eq_of_count hgc he hpi' hpi (by rw [hcnt, hci])
  obtain ⟨rfl, -⟩ := commit_rank hp hX hgc hti
  have hx' : CtaExited L X ((Y, jw).1 / L.block) := by
    simp only [hYc]
    exact hx
  simpa only [hYc] using observed_enabled hX hobs hx'

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.AsyncCopy MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hBar : BarRows P L X) (hMb : MbarRows P L X) (hI : InitRows L X)
  (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hBar hMb hI hB hN

/-- **Every commit's arrive-on is enabled before an exit of its CTA**, once the CTA exited. -/
theorem commit_enabled {y : Nat} (n : Nat) :
    ∀ {i pc : Nat} {sp : TcCommit.Spec}, (X.tr y).length - i = n →
      X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩ → CtaExited L X (y / L.block) →
      SharedEnabled L kernel Assumptions.all X (y / L.block) (.async (y, i) (.tcNotify 0)) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i pc sp hn he hx
    obtain ⟨hy, hgm, hk⟩ := commit_kind hp hX hFw hMb he
    rcases hk with ⟨rfl, hm⟩ | ⟨rfl, s, hm⟩ | ⟨rfl, s, hm⟩
    · exact commit_q_enabled hp hX hFw hMb hI hB he hm hy hgm hx
    · exact commit_qk_enabled hp hX hFw hMb hI hB hBar he hm hy hgm hx
    obtain ⟨-, r, hr, hs, hall⟩ := mma_svBlock hp hX hFw he hm
    by_cases hlast : r + 1 < blocksOf P L (y / L.block)
    · obtain ⟨pcx, hl⟩ := hx y hy rfl
      rw [List.getLast?_eq_getElem?] at hl
      have hxy : X.get (y, (X.tr y).length - 1) = some ⟨pcx, .exit⟩ := hl
      obtain ⟨j0, pc0, sp0, hij0, hj0⟩ := mma_svNext hp hX hFw he rfl hxy hlast hs hall hm
      have hex : ∃ j, i < j ∧ ∃ pc' sp', X.get (y, j) = some ⟨pc', .tc (.commit sp')⟩ :=
        ⟨j0, hij0, pc0, sp0, hj0⟩
      obtain ⟨hij, pcj, spj, hj⟩ := Nat.find_spec hex
      have hBetween : ∀ k, i < k → k < Nat.find hex → ¬ ∃ s, X.Commit (y, k) s :=
        fun k hik hkj ⟨s', pc', hk'⟩ => Nat.find_min hex hkj ⟨hik, pc', s', hk'⟩
      have hlen : Nat.find hex < (X.tr y).length := (List.getElem?_eq_some_iff.mp hj).1
      have hE := ih ((X.tr y).length - Nat.find hex) (by omega) rfl hj hx
      have hsel : Assumptions.all.any (·.commitInOrder 2148) = true := by
        rw [Assumptions.all_commitInOrder]
        decide
      have hw := hX.asm Assumptions.commitOrder (by simp [Assumptions.all])
      have hPrev := hw y i (Nat.find hex) 2148 sp 0 he (by decide) hij ⟨spj, pcj, hj⟩
        hBetween hE.1
      exact SharedEnabled.of_commit_next (i := (y, i)) (j := (y, Nat.find hex)) (r := 0)
        ⟨rfl, rfl, hij, hPrev, hE.1, ⟨2148, sp, he, hsel⟩, ⟨spj, pcj, hj⟩, hBetween⟩ hE
    · have hrl : r = blocksOf P L (y / L.block) - 1 := by omega
      subst hrl
      refine commit_pv_last_enabled hp hX hFw hMb hI hB hBar hN he hm hy hgm hx hs ?_
      rw [hall s, hs]
      simp only [slot2, V5.ringUses]
      omega

end

/-- **Every commit's arrival finishes before an exit of its CTA**, once the CTA exited. -/
theorem life_commit (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hBar : BarRows P L X) (hMb : MbarRows P L X)
    (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X) :
    CommitFinished L kernel Assumptions.all X := by
  intro i s rank mm hc htg hx
  obtain ⟨y, i0⟩ := i
  obtain ⟨pc, he⟩ := hc
  obtain ⟨rfl, -⟩ := commit_rank hp hX he htg
  exact (commit_enabled hp hX hFw hBar hMb hI hB hN _ rfl he hx).finished

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life

end

section

-- domain: consistent
public section

/-! # A tensor load's arrival finishes before its CTA exits

A tensor load is a TMA gather (`life_gather`) or a query load of the MMA lane (`life_query`), by
the load's place (`tensor_place`). -/

/-! # A query load's arrival finishes before its CTA exits

The MMA lane that issued the loads exited, so it made its poll of `qTma` (pc 1931,
`mma_qPollExit`), which observes the arrival and each of its eight loads (`qTma_observes`); the
poll is a canonical spin that resumes the lane's exit (`observed_finished`). -/

/-! # A gather's arrival finishes before its CTA exits

Gather `q` of use `u` of raw tile `s` is observed by the dequant lanes' poll of `rawReady s` with
`u` earlier ones (`rawReady_observes`). Dequant lane 0 of the CTA exits, having polled `rawReady s`
once per use of the slot (`deq_rawReady_polls`), and the gather's use is below the CTA's uses
(`tma_gather_lt`), so the lane made that poll; it is a canonical spin that resumes the lane's exit
(`observed_finished`). -/

/-! # An exited dequant lane has polled every use of `rawReady`

A dequant lane that exited made all its arrivals on `rawFree s` (`deq_rfExit`), and each follows
more successful polls of `rawReady s` than its earlier arrivals (`dequant_freeArr`): so its last
arrival, the one of the CTA's last use of the slot, follows as many polls as there are uses. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An exited dequant lane polled `rawReady s` once per use of the slot.** -/
theorem deq_rawReady_polls (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {c k pc : Nat} {b : Fin 128} {s : Fin 2}
    (hx : X.get (deqLane L c b, k) = some ⟨pc, .exit⟩) :
    ringUses 2 s.val (blocksOf P L c) ≤
      okPolls (mbarLoc L c (.rawReady s)) (X.tr (deqLane L c b)) := by
  have hw : 8 ≤ warp L (deqLane L c b) ∧ warp L (deqLane L c b) < 12 := by
    have hb := b.isLt
    simp only [warp, deqLane, tidOf_x_eq hp, hp.block]
    omega
  have hc := deqLane_cta hp c b
  have htot := deq_rfExit hp hX hFw hw hc hx (j := s)
  have htot' : ringUses 2 s.val (blocksOf P L c) ≤
      (X.tr (deqLane L c b)).countP (arrivesOn (mbarLoc L c (.rawFree s))) := htot
  rcases Nat.eq_zero_or_pos (ringUses 2 s.val (blocksOf P L c)) with h0 | hpos
  · omega
  obtain ⟨t, e, het, hpe, hcnt⟩ := MbarRing.Slot.exists_nth_countP
    (arrivesOn (mbarLoc L c (.rawFree s))) (xs := X.tr (deqLane L c b))
    (c := ringUses 2 s.val (blocksOf P L c) - 1) (by omega)
  obtain ⟨pce, kd⟩ := e
  cases kd <;> simp only [arrivesOn, sourceArrive, Bool.false_eq_true] at hpe
  rename_i l' tx cnt rel sc
  simp only [decide_eq_true_eq] at hpe
  subst hpe
  have hlt := dequant_freeArr hp hX hFw hw (g := deqLane L c b) (i := t) het
  have hmono : okPolls (mbarLoc L c (.rawReady s)) ((X.tr (deqLane L c b)).take t) ≤
      okPolls (mbarLoc L c (.rawReady s)) (X.tr (deqLane L c b)) :=
    (List.take_sublist t _).countP_le
  have hc' : arrivals (mbarLoc L c (.rawFree s)) ((X.tr (deqLane L c b)).take t) =
      ringUses 2 s.val (blocksOf P L c) - 1 := hcnt
  omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.MbarRing PTX.AsyncCopy MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
include hp hX hFw hR hI hB hN

/-- **A TMA gather's arrival finishes before an exit of its CTA**, once the CTA exited. -/
theorem life_gather {g k pc a : Nat} {s : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue a s⟩) (hat : TmaAt L g pc)
    (hx : CtaExited L X (g / L.block)) :
    SharedFinished L kernel Assumptions.all X (.async (g, k) (.notify .load)) (g / L.block) := by
  obtain ⟨-, b, q, hq, u, hmb, -, -, -, hcnt, -⟩ := tma_gatherUse hp hX hFw he hat rfl
  have hlt := tma_gather_lt hp hX hFw he hat rfl hmb
  have hg : g < L.threads := V5.Frame.lt_of_get hX he
  have hb0 : 0 < L.block := by rw [hp.block]; decide
  have hc : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hb0).2 hg
  have hh : deqLane L (g / L.block) 0 < L.threads := by
    have := Nat.mul_le_mul_right L.block (show g / L.block + 1 ≤ L.grid by omega)
    simp only [deqLane, Launch.threads, hp.block] at this ⊢
    omega
  have hcc := deqLane_cta hp (g / L.block) 0
  obtain ⟨pcx, hlast⟩ := hx _ hh hcc
  rw [List.getLast?_eq_getElem?] at hlast
  have hxy : X.get (deqLane L (g / L.block) 0, (X.tr (deqLane L (g / L.block) 0)).length - 1) =
      some ⟨pcx, .exit⟩ := hlast
  have hpolls := deq_rawReady_polls hp hX hFw (s := b) hxy
  have hu : u < ringUses 2 b.val (blocksOf P L (g / L.block)) := by omega
  have hEnough : u + 1 ≤ okPolls (mbarLoc L (g / L.block) (.rawReady b))
      ((X.tr (deqLane L (g / L.block) 0)).take (X.tr (deqLane L (g / L.block) 0)).length) := by
    rw [List.take_length]
    omega
  obtain ⟨j, pcj, p, acq, sc, -, hget, hcntj⟩ := MbarRing.Poll.exists_nth hEnough
  obtain ⟨-, -, hloads⟩ := rawReady_observes hp hX hFw hR hI hB hN hget
  obtain ⟨i', pc', al, sp, hget', hsp, -, hcnt', hobs⟩ := hloads ⟨q, hq⟩
  have hqv : ((⟨q, hq⟩ : Fin 16) : Nat) = q := rfl
  rw [hcntj] at hcnt'
  have hgT : g = tmaThread L X (g / L.block) :=
    rawReady_lane hX hR hN hg he hmb (fun _ _ _ _ h => by cases h) (fun _ h => by cases h)
  have hpred : issuesTo (mbarLoc L (g / L.block) (.rawReady b)) ⟨pc, .tensorIssue a s⟩ = true := by
    simp [issuesTo, hmb]
  have hpred' : issuesTo (mbarLoc L (g / L.block) (.rawReady b)) ⟨pc', .tensorIssue al sp⟩ =
      true := by simp [issuesTo, hsp]
  rw [← hgT] at hget' hobs hcnt'
  have hki : i' = k := by
    rcases Nat.lt_trichotomy i' k with h1 | h1 | h1
    · have := ClusterTrace.countP_take_lt (xs := X.tr g) (p := issuesTo
        (mbarLoc L (g / L.block) (.rawReady b))) h1 hget' hpred'
      omega
    · exact h1
    · have := ClusterTrace.countP_take_lt (xs := X.tr g) (p := issuesTo
        (mbarLoc L (g / L.block) (.rawReady b))) h1 he hpred
      omega
  subst hki
  have hx' : CtaExited L X ((deqLane L (g / L.block) 0, j).1 / L.block) := by
    simp only [hcc]
    exact hx
  have hfin := observed_finished hX hobs hx'
  simp only [hcc] at hfin
  exact hfin

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.MbarRing PTX.AsyncCopy MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A query load's arrival finishes before an exit of its CTA**, once the CTA exited. -/
theorem life_query (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) :
    QueryNotified L kernel Assumptions.all X := by
  intro g k pc a s he hat hx
  have hw : warp L g = 4 := hat.1
  have hg : g < L.threads := V5.Frame.lt_of_get hX he
  obtain ⟨hpc, hmb, q, hq, hcnt, -⟩ := mma_qLoad_range hp hX hFw hw he
  have hcnt2 : ((X.tr g).take k).countP (issuesTo (mbarLoc L (g / L.block) .qTma)) = q := hcnt
  have hgm : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) he (fun _ h => by cases h) ⟨hat, hpc⟩
  obtain ⟨pcx, hlast⟩ := hx g hg rfl
  rw [List.getLast?_eq_getElem?] at hlast
  have hxy : X.get (g, (X.tr g).length - 1) = some ⟨pcx, .exit⟩ := hlast
  have hpoll := mma_qPollExit hp hX hFw he (fun _ h => by cases h) ⟨hpc, hat.2.2⟩ hw hxy
  have hEnough : 0 + 1 ≤ okPolls (mbarLoc L (g / L.block) .qTma)
      ((X.tr g).take (X.tr g).length) := by
    rw [List.take_length]
    exact hpoll
  obtain ⟨j, pcj, p, acq, sc, -, hget, -⟩ := MbarRing.Poll.exists_nth hEnough
  have hN : (X.tr (mmaLane L X (g / L.block))).countP (issuesTo (mbarLoc L (g / L.block) .qTma)) ≤
      8 := by
    rw [← hgm]
    exact mma_issues_le hp hX hFw hw
  have hA : arrivals (mbarLoc L (g / L.block) .qTma) (X.tr (mmaLane L X (g / L.block))) ≤ 1 := by
    rw [← hgm]
    exact mma_arrivals_le hp hX hFw hw _
  obtain ⟨-, -, -, hloads⟩ := qTma_observes hp hX hFw hR hI hB (mmaOne hp hX hFw) hN hA hget
  obtain ⟨i', pc', al, sp, hget', hsp, hcnt', hobs⟩ := hloads ⟨q, by omega⟩
  rw [← hgm] at hget' hobs hcnt'
  have hqv : ((⟨q, by omega⟩ : Fin 8) : Nat) = q := rfl
  have hpred : issuesTo (mbarLoc L (g / L.block) .qTma) ⟨pc, .tensorIssue a s⟩ = true := by
    simp [issuesTo, hmb]
  have hpred' : issuesTo (mbarLoc L (g / L.block) .qTma) ⟨pc', .tensorIssue al sp⟩ = true := by
    simp [issuesTo, hsp]
  have hki : i' = k := by
    rcases Nat.lt_trichotomy i' k with h1 | h1 | h1
    · have := ClusterTrace.countP_take_lt (xs := X.tr g) (p := issuesTo
        (mbarLoc L (g / L.block) .qTma)) h1 hget' hpred'
      omega
    · exact h1
    · have := ClusterTrace.countP_take_lt (xs := X.tr g) (p := issuesTo
        (mbarLoc L (g / L.block) .qTma)) h1 he hpred
      omega
  subst hki
  exact observed_finished hX hobs hx

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every tensor load's arrival finishes before an exit of its CTA**, once the CTA exited. -/
theorem life_loads (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hN : RawInputs L X) :
    LoadNotified L kernel Assumptions.all X := by
  intro i a s hi hx
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, he⟩ := hi
  have hpc : 1850 ≤ pc ∧ pc < 2332 := load_pc hX he rfl
  rcases tensor_place hp hX hFw he (.inl ⟨a, s, rfl⟩) with h | h | h | h | h | h | h
  · simp only [StartupAt] at h; omega
  · simp only [Wg0At] at h; omega
  · simp only [Wg1At] at h; omega
  · exact life_query hp hX hFw hR hI hB g k pc a s he h hx
  · exact life_gather hp hX hFw hR hI hB hN he h hx
  · simp only [IndexAt] at h; omega
  · simp only [DequantAt] at h; omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life

end

section

-- domain: consistent
public section

/-! # Every use of a CTA's shared memory is of the issuer's CTA

`life_own`: each of the six forms of `SharedUse` (an access, an action on an mbarrier, a commit's
issue, a tensor load's write, a tensor store's read, the completing stage of an operation) names
the CTA of the issuing lane. -/

/-! # A lane uses the shared memory of its own CTA

The clusters have one CTA (`Pre.clusterSize`), so a commit's group, a tensor load's destination
and mbarrier, a tensor store's source and an mbarrier an event names are of the issuing lane's
CTA. A shared access is of the lane's CTA by `access_place`; an asynchronous one by
`async_below`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A CTA of the cluster of a CTA is that CTA** (clusters have one CTA). -/
theorem life_cluster_eq (hp : Pre P L m) {c owner : Nat} (h : CtaInCluster L c owner) :
    owner = c := by
  have hSize (k : Nat) : L.clusterSizeAt k = L.clusterSize.val := by
    simp [Launch.clusterSizeAt, hp.clusterPlaces, gridPlace, Dim3.prod, hp.clusterSize]
  have hc := h.2.2
  simp only [Launch.clusterOfCta, Launch.locate_regular hSize, hp.clusterSize, Nat.div_one,
    Nat.zero_add] at hc
  exact hc.symm

/-- **A named mbarrier is of the naming lane's CTA** (`mbar_use`, `use_cta`). -/
theorem life_mbar_own (hR : MbarRows P L X) {g k : Nat} {e : Event} {l : Loc}
    (hg : g < L.threads) (he : X.get (g, k) = some e) (hm : MbarRow.Names e l) :
    l.cta = g / L.block := by
  obtain ⟨f, rfl⟩ := use_cta (mbar_use hR hg he hm)
  rfl

/-- **A tensor load's mbarrier is of its lane's CTA.** -/
theorem life_load_mbar (hR : MbarRows P L X) {g k a : Nat} {s : TensorCopy.Spec}
    (hg : g < L.threads) (h : X.TensorIssue (g, k) a s) : s.mbar.cta = g / L.block := by
  obtain ⟨pc, he⟩ := h
  exact life_mbar_own hR hg he rfl

/-- **A written byte of a tensor load is of its lane's CTA.** -/
theorem life_load_byte (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k a : Nat} {s : TensorCopy.Spec} (h : X.TensorIssue (g, k) a s)
    {x y j : Nat} {b : Loc} (hl : TensorCopy.writeLoc s x y j = some b) :
    b.cta = g / L.block := by
  obtain ⟨pc, he⟩ := h
  have hpc : 1850 ≤ pc ∧ pc < 2332 := load_pc hX he rfl
  rcases tensor_place hp hX hFw he (.inl ⟨a, s, rfl⟩) with h | h | h | h | h | h | h
  · simp only [StartupAt] at h; omega
  · simp only [Wg0At] at h; omega
  · simp only [Wg1At] at h; omega
  · exact ((memRow_mmaLoad hp hX hFw (V5.Frame.lt_of_get hX he) he h rfl).2 hl).2.1
  · obtain ⟨r, hr⟩ := tma_gather_raw hp hX hFw he h rfl hl
    exact hr.2.1
  · simp only [IndexAt] at h; omega
  · simp only [DequantAt] at h; omega

/-- **A tensor load with a slot has its destination in its lane's CTA.** -/
theorem life_load_base (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k a : Nat} {s : TensorCopy.Spec} (h : X.TensorIssue (g, k) a s)
    {x y j : Nat} (hsl : (TensorTransfer.slotAt s.descriptor x y j).isSome) :
    s.sharedBase.cta = g / L.block := by
  obtain ⟨slot, hs⟩ := Option.isSome_iff_exists.mp hsl
  have hl : TensorCopy.writeLoc s x y j = some (s.sharedLoc slot) := by
    simp [TensorCopy.writeLoc, hs]
  have hb := life_load_byte hp hX hFw h hl
  exact hb

/-- **A tensor store's source is in its lane's CTA.** -/
theorem life_store_base (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k a : Nat} {s : TensorStore.Spec}
    (h : X.TensorStoreIssue (g, k) a s) : s.sharedBase.cta = g / L.block := by
  obtain ⟨pc, he⟩ := h
  have hpc : 103 ≤ pc ∧ pc < 1842 := store_pc hX he rfl
  rcases tensor_place hp hX hFw he (.inr ⟨a, s, rfl⟩) with h | h | h | h | h | h | h
  · simp only [StartupAt] at h; omega
  · obtain ⟨c, -, -, hb, -⟩ := wg0_tensorStore_src hp hX hFw he h rfl
    rw [hb]
    rfl
  all_goals
    simp only [Wg1At, MmaAt, TmaAt, IndexAt, DequantAt] at h
    omega

/-- **An MMA of the code names its own CTA twice** (`cta_group::1` in single-CTA clusters). -/
theorem life_mma_cta (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) {g k d : Nat}
    {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue (g, k) d s acc mask) : s.lowCta = g / L.block ∧ s.highCta = g / L.block := by
  obtain ⟨hgr, ctas, hc, hlo, hhi⟩ := mmaOwnership hX hi
  have hg := V5.Frame.lt_of_get hX hi.choose_spec
  have hb : 0 < L.block := by rw [hp.block]; decide
  have hlt : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul hb).2 hg
  rw [hgr, ctaGroup_self hp hlt] at hc
  cases hc
  simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hlo hhi
  exact ⟨hlo.symm, hhi.symm⟩

/-- **A `tcgen05.cp` names its own CTA** (the Tensor Memory rows). -/
theorem life_cp_ctas (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {c : TcCopy.Spec} (hi : X.CpIssue (g, k) c) :
    c.ctas = [g / L.block] := by
  obtain ⟨pc, he⟩ := hi
  have hg := V5.Frame.lt_of_get hX he
  rcases TmRace.tc_role (tmem_rows hp hX hFw) hg he rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ |
    ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hM with h | ⟨s', k, hk, hpc, h, hsh, -, ha, hctas⟩ | ⟨_, h, -⟩ |
      ⟨_, _, -, -, h, -⟩ | ⟨_, _, _, -, -, h, -⟩ <;> cases h
    have hb : 0 < L.block := by rw [hp.block]; decide
    rw [ctaGroup_self hp ((Nat.div_lt_iff_lt_mul hb).2 hg)] at hctas
    exact (Option.some.inj hctas).symm
  · cases hc'

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life
open PTX PTX.AsyncCopy

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem shRef_size {i : EvId} {p : AsyncCopy.Part} {a : Acc} (h : AsyncShRef X i p a) :
    a.size = 1 := by
  rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ <;>
    exact h

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X)
include hp hX hFw hR

/-- **Every use of shared memory is of the issuing lane's CTA.** -/
theorem life_own {e} {c : Nat} (huse : SharedUse L X e c) : c = e.issuer.1 / L.block := by
  have hmb : ∀ {i : EvId} {ev : Event} {l : Loc}, X.get i = some ev → MbarRow.Names ev l →
      l.cta = i.1 / L.block := fun he hm => life_mbar_own hR (V5.Frame.lt_of_get hX he) he hm
  rcases huse with ⟨hpres, ⟨a, w, hint, hsp, hcta⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨i, s, rfl, hc, hgrp⟩ | ⟨i, address, s, x, y, k, rfl, hi, hsl, hcta⟩ |
      ⟨i, address, s, rfl, hi, hcta⟩ | ⟨i, q, rfl, hfin, hsu⟩
  · rcases e with i | ⟨i, q⟩
    · rcases access_place hp hX hFw hint with hg | ⟨-, hc, -, -⟩
      · rw [hg] at hsp
        cases hsp
      · exact hcta.symm.trans hc
    · rcases async_ref hX hint with hr | ⟨x, y, k, s, addr, -, -, hl, -⟩ |
        ⟨x, y, k, s, addr, -, -, hl, -⟩
      · have hcov : a.Covers a.loc := ⟨rfl, rfl, Nat.le_refl _, by have := shRef_size hr; omega⟩
        exact hcta.symm.trans (async_below hp hX hFw hint hcov hsp).1
      · rw [Execution.store_writeLoc_global hl] at hsp
        cases hsp
      · rw [Execution.tensor_readLoc_global hl] at hsp
        cases hsp
  · have hsrc := objectAction_source (r := (⟨e, act, { state := none }, none⟩ :
      MBarrier.Record _)) hact
    cases hsrc with
    | @init g j pc n hid he ha' => subst hid; exact hmb he rfl
    | @inval g j pc hid he ha' => exact (no_inval hX hR _ _ ⟨pc, he⟩).elim
    | @arrive g j pc tx n rel sc hid he ha' => subst hid; exact hmb he rfl
    | @wait g j pc q ok acq sc hid he ha' => subst hid; exact hmb he rfl
    | @increment g j pc hid he ha' => exact (no_asyncArrive hX hR he).elim
    | @tensor i pc a sp hid he hm ha' =>
      subst hid
      have h := life_load_mbar hR (V5.Frame.lt_of_get hX he) ⟨pc, he⟩
      rw [hm] at h
      exact h
    | @arriveOn i pc m' noinc hid he hm hn ha' => exact (no_asyncArrive hX hR he).elim
    | @bulk i pc s hid he hc hn ha' => exact (no_copy hX hR he hc).elim
    | @commit i pc sp rank hid he htg ha' =>
      subst hid
      exact hmb he ⟨rank, htg⟩
    | @clc i pc sp tg c' hid he hm htg ha' => exact (no_clc hX hR he htg).elim
  · exact (life_cluster_eq hp hgrp.1).symm ▸ rfl
  · exact hcta.symm.trans (life_load_base hp hX hFw hi hsl)
  · exact hcta.symm.trans (life_store_base hp hX hFw hi)
  · rcases hfin with ⟨s, l, hcopy, hcm, rfl⟩ | ⟨s, hcopy, -, rfl⟩ | ⟨l, noinc, hao, rfl⟩ |
      ⟨-, rfl⟩ | ⟨s, tg, c', hcl, -, rfl⟩ | ⟨a, s, hti, rfl⟩ | ⟨a, s, -, rfl⟩ |
      ⟨s, rank, l, hcm, htg, rfl⟩
    · exact (noCopy hX hcopy).elim
    · exact (noCopy hX hcopy).elim
    · exact (noAsyncArrive hX hao).elim
    · rcases hsu with ⟨d, s, acc, mask, hmi, hlh⟩ | ⟨cp, hcpi, hc⟩
      · obtain ⟨g, k⟩ := i
        obtain ⟨h1, h2⟩ := life_mma_cta hp hX hmi
        rcases hlh with h | h
        · exact h.trans h1
        · exact h.trans h2
      · obtain ⟨g, k⟩ := i
        rw [life_cp_ctas hp hX hFw hcpi, List.mem_singleton] at hc
        exact hc
    · exact (noClcIssue hX hcl).elim
    · obtain ⟨address, s', hti', -, hcta⟩ := hsu
      obtain ⟨g, k⟩ := i
      exact hcta.symm.trans (life_load_mbar hR (V5.Frame.lt_of_get hX hti'.choose_spec) hti')
    · exact hsu.elim
    · obtain ⟨s', m', ⟨pc, he⟩, htg', hcta⟩ := hsu
      exact hcta.symm.trans (hmb he ⟨rank, htg'⟩)

omit hp hFw hR in
/-- **A tensor load's destination byte finishes with its arrival.** -/
private theorem load_byte_finished {i : EvId} {address x y k : Nat} {sp : TensorCopy.Spec}
    (hi : X.TensorIssue i address sp) (hSlot : (TensorTransfer.slotAt sp.descriptor x y k).isSome)
    {c : Nat} (hn : SharedFinished L kernel Assumptions.all X (.async i (.notify .load)) c) :
    SharedFinished L kernel Assumptions.all X (.async i (.write (.load x y k))) c := by
  obtain ⟨o, ho, hnote⟩ := hn.1
  obtain ⟨⟨mapAddr, hi'⟩, hCopy, _⟩ := hX.tensor i o ho
  have hSpec := (Kind.tensorIssue.inj (congrArg Event.kind
    (Option.some.inj (hi.choose_spec.symm.trans hi'.choose_spec)))).2
  rw [hSpec] at hSlot
  obtain ⟨slot, hs⟩ := Option.isSome_iff_exists.mp hSlot
  obtain ⟨value, hv⟩ := hCopy.complete hnote slot
  have hp : X.AsyncPresent i (.write (.load x y k)) := ⟨o, slot, value, ho, hs, hv⟩
  exact SharedFinished.of_stage (j := i) (q := .notify .load) hp
    (.inr ⟨rfl, rfl, rfl, rfl, hp, hn.1⟩) hn

/-- **Every asynchronous use finishes before an exit of an exited CTA**, from the completion of
the loads' arrivals, the MMAs, the commits' arrivals and the stores' source reads. -/
theorem life_async (hld : LoadNotified L kernel Assumptions.all X)
    (hmma : MmaFinished L kernel Assumptions.all X)
    (hcom : CommitFinished L kernel Assumptions.all X)
    (hst : StoreFinished L kernel Assumptions.all X) {i : EvId} {p : AsyncCopy.Part} {c : Nat}
    (huse : SharedUse L X (.async i p) c) (hx : CtaExited L X c) :
    SharedFinished L kernel Assumptions.all X (.async i p) c := by
  have hc : c = i.1 / L.block := life_own hp hX hFw hR huse
  subst hc
  have hmb : ∀ {j : EvId} {ev : Event} {l : Loc}, X.get j = some ev → MbarRow.Names ev l →
      l.cta = j.1 / L.block := fun he hm => life_mbar_own hR (V5.Frame.lt_of_get hX he) he hm
  rcases huse with ⟨hpres, ⟨a, w, hint, hsp, hcta⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨j, s, he, -⟩ | ⟨j, address, s, x, y, k, he, hi, hsl, -⟩ | ⟨j, address, s, he, hi, -⟩ |
      ⟨j, q, he, hfin, hsu⟩
  · rcases async_ref hX hint with hr | ⟨x, y, k, s, addr, -, -, hl, -⟩ |
        ⟨x, y, k, s, addr, -, -, hl, -⟩
    · rcases hr with ⟨isB, idx, hpp, hsz, hf⟩ | ⟨x, y, k, s, addr, hpp, hts, hl, hsz⟩ |
        ⟨x, y, k, s, addr, hpp, hti, hl, hsz⟩
      · subst hpp
        have hf' := hmma i (by
          rcases hf with ⟨d, s, acc, mask, hmi, -⟩ | ⟨cp, k, cta, hcp, -⟩
          · exact .inl ⟨d, s, acc, mask, hmi⟩
          · exact .inr ⟨cp, hcp⟩) hx
        exact SharedFinished.of_stage (j := i) (q := .mmaDone) hpres
          (.inr ⟨rfl, rfl, rfl, hpres, hf'.1⟩) hf'
      · subst hpp
        have hf' := hst i addr s hts hx
        exact SharedFinished.of_stage (j := i) (q := .readsDone) hpres
          (.inr ⟨rfl, rfl, rfl, hpres, hf'.1⟩) hf'
      · subst hpp
        exact load_byte_finished hX hti (by
          obtain ⟨slot, hs⟩ := Option.map_eq_some_iff.mp hl
          exact Option.isSome_iff_exists.mpr ⟨_, hs.1⟩) (hld i addr s hti hx)
    · rw [Execution.store_writeLoc_global hl] at hsp
      cases hsp
    · rw [Execution.tensor_readLoc_global hl] at hsp
      cases hsp
  · have hsrc := objectAction_source (r := (⟨.async i p, act, { state := none }, none⟩ :
      MBarrier.Record _)) hact
    cases hsrc with
    | @init g j pc n hid he ha' => cases hid
    | @inval g j pc hid he ha' => cases hid
    | @arrive g j pc tx n rel sc hid he ha' => cases hid
    | @wait g j pc q ok acq sc hid he ha' => cases hid
    | @increment g j pc hid he ha' => cases hid
    | @tensor i' pc a sp hid he hm ha' =>
      obtain ⟨rfl, rfl⟩ : i = i' ∧ p = .notify .load := by
        injection hid with h1 h2
        exact ⟨h1, h2⟩
      exact hld i a sp ⟨pc, he⟩ hx
    | @arriveOn i' pc m' noinc hid he hm hn ha' => exact (no_asyncArrive hX hR he).elim
    | @bulk i' pc s hid he hc hn ha' => exact (no_copy hX hR he hc).elim
    | @commit i' pc sp rank hid he htg ha' =>
      obtain ⟨rfl, rfl⟩ : i = i' ∧ p = .tcNotify rank := by
        injection hid with h1 h2
        exact ⟨h1, h2⟩
      exact hcom i sp rank _ ⟨pc, he⟩ htg hx
    | @clc i' pc sp tg c' hid he hm htg ha' => exact (no_clc hX hR he htg).elim
  · cases he
  · obtain ⟨rfl, rfl⟩ : i = j ∧ p = .write (.load x y k) := by
      injection he with h1 h2
      exact ⟨h1, h2⟩
    exact load_byte_finished hX hi hsl (hld i address s hi hx)
  · obtain ⟨rfl, rfl⟩ : i = j ∧ p = .readsDone := by
      injection he with h1 h2
      exact ⟨h1, h2⟩
    exact hst i address s hi hx
  · obtain ⟨rfl, rfl⟩ : i = j ∧ p = q := by
      injection he with h1 h2
      exact ⟨h1, h2⟩
    rcases hfin with ⟨s, l, hcopy, hcm, rfl⟩ | ⟨s, hcopy, -, rfl⟩ | ⟨l, noinc, hao, rfl⟩ |
      ⟨htc, rfl⟩ | ⟨s, tg, c', hcl, -, rfl⟩ | ⟨a, s, hti, rfl⟩ | ⟨a, s, -, rfl⟩ |
      ⟨s, rank, l, hcm, htg, rfl⟩
    · exact (noCopy hX hcopy).elim
    · exact (noCopy hX hcopy).elim
    · exact (noAsyncArrive hX hao).elim
    · rcases htc with ⟨d, s, acc, mask, hmi⟩ | ⟨cp, hcpi⟩ | ⟨sh, hsh⟩
      · exact hmma i (.inl ⟨d, s, acc, mask, hmi⟩) hx
      · exact hmma i (.inr ⟨cp, hcpi⟩) hx
      · obtain ⟨pc, he⟩ := hsh
        exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift he sh)
    · exact (noClcIssue hX hcl).elim
    · exact hld i a s hti hx
    · exact hsu.elim
    · exact hcom i s rank l hcm htg hx

/-- **No use of a CTA's shared memory is unsafe**, from the completion of the loads' arrivals, the
MMAs, the commits' arrivals and the stores' source reads. -/
theorem no_sharedLifetime (hld : LoadNotified L kernel Assumptions.all X)
    (hmma : MmaFinished L kernel Assumptions.all X)
    (hcom : CommitFinished L kernel Assumptions.all X)
    (hst : StoreFinished L kernel Assumptions.all X) :
    ¬ SharedLifetimeUnsafe L kernel Assumptions.all X :=
  noSharedLifetimeOwn hX (fun _ _ huse => life_own hp hX hFw hR huse)
    fun _ _ _ huse hx => life_async hp hX hFw hR hld hmma hcom hst huse hx

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Life

end

end
