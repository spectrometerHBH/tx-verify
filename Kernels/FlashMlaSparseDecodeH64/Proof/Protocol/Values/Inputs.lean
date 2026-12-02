-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Export
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Bar
public import Lemmas.Hw.Tmem.AccessCp
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.CollWg1
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.TcSteps
import Lemmas.Protocol.CountNth
import Lemmas.Protocol.NamedBarMember
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Lemmas.Hw.Tcgen05.MmaFinishTmemA
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Export.Collective
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Protocol.Shared.Reads
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.MiscA
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Out
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Rescale
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Lemmas.Protocol.ClusterTrace
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Lemmas.Exec.Order.GuardOrder
public import Lemmas.Hw.Tmem.Tmem1Protocol
public import Lemmas.Hw.Tcgen05.TmemLatestSource
import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Export
import Lemmas.Hw.Tcgen05.TcMmaSource
import Lemmas.Hw.Tcgen05.TcMmaIdealEval
import Lemmas.Hw.Tcgen05.TcFence
public import Lemmas.Hw.Tcgen05.TcProgramOrder
public import Lemmas.Protocol.StagingHandoff
public import Lemmas.Protocol.UnitHandoff
public import Lemmas.Exec.Order.OrderWaits
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Export
import Lemmas.Hw.Tcgen05.MmaObservedReads
public import Lemmas.Hw.Tcgen05.MmaSources
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Lemmas.Hw.Tensor.LoadWrittenZero
import Lemmas.Hw.Async.ReadReuse
public import Core.Data.AsyncTypes
public import Core.Data.Value
public import Core.Source.Instr
public import Core.Tc.TcDataAddress
public import Core.Tc.TcMmaOrder
public import Core.Tc.TcMmaResultLayout
public import Core.Tc.TmemStore
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows
import Lemmas.Arith.Kit.CountAt
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Export.Store
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Export
import Lemmas.Exec.Order.ReadLast
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Coord
import Lemmas.Arith.Data.RebuildBits
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Gather
import Lemmas.Hw.Tensor.TensorReadSources
import Kernels.FlashMlaSparseDecodeH64.Proof.Index.Export.Rows
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.ValidCore
import Lemmas.Hw.Tensor.LoadWritten
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Numeric.Dequant
import Lemmas.Hw.Tcgen05.MmaOperandObservations
public import Lemmas.Arith.Kit.IntBytes

section

section

section
-- domain: consistent
public section

/-! # Every Tensor Memory access follows lane 0 of warp 0's allocation (`LifeCp.alloc_before`)

The allocation is handed to every access through barrier 0 (`bar0_pub`):

* an access (an MMA, a copy, a load or a store) is past pc 97, so its lane has a barrier-0 event
  before it (`bar0_before`), and its first one is the CTA's `bar.sync 0` (`startup_bar0`);
* that barrier completed, so lane 0 of warp 0 of the CTA made its first barrier-0 arrival
  (`NamedBar.Sources.member_arrival_any`; a lane that exits has a barrier-0 event first,
  `bar0_exit`); at it, the lane has made its two paired operations (`startup_bar0_tmem`);
* the first of them, before any barrier-0 event of the lane, is a startup event and so the
  allocation of 512 columns (`startup_tmemShape`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- An access of the class is a `tcgen05` event past the startup. -/
private theorem op_event (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h f : Nat} (hop : Tmem.AccessCp.Op X (h, f)) :
    ∃ e, X.get (h, f) = some e ∧ 97 < e.pc := by
  have hR := tmem_rows hp hX hFw
  obtain ⟨pc, c, he, hc⟩ : ∃ pc c, X.get (h, f) = some ⟨pc, .tc c⟩ ∧
      ∀ grp dst act, c ≠ .resource grp dst act := by
    rcases hop with ⟨_, _, _, _, pc, he⟩ | ⟨_, pc, he⟩ | ⟨_, _, _, pc, he⟩ | ⟨_, _, _, pc, he⟩ <;>
      exact ⟨pc, _, he, fun _ _ _ h => by cases h⟩
  refine ⟨_, he, ?_⟩
  have hg := V5.Frame.lt_of_get hX he
  rcases hR.place hg he rfl with h | h | h | h | h | h | h
  · obtain ⟨-, ⟨dst, h1⟩ | h1⟩ := hR.startup hg he h rfl <;> cases h1 <;>
      exact absurd rfl (hc _ _ _)
  all_goals simp only [Wg0At, Wg1At, MmaAt, TmaAt, IndexAt, DequantAt] at h; simp only; omega

/-- A barrier-0 event with no barrier-0 event before it is a startup event. -/
private theorem first_bar0_startup (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g i : Nat} {e : Event} (he : X.get (g, i) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (h0 : ((X.tr g).take i).countP isBar0 = 0) : StartupAt e.pc := by
  by_contra hn
  have := bar0_before hp hX hFw he hub (by simp only [StartupAt] at hn; omega)
  omega

/-- A member of a prefix of a trace is an event of it before the prefix's end. -/
private theorem get_of_take {g n j : Nat} {x : Event} (h : ((X.tr g).take n)[j]? = some x) :
    j < n ∧ X.get (g, j) = some x := by
  have hj : j < n := by
    have := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_take] at this
    omega
  refine ⟨hj, ?_⟩
  change (X.tr g)[j]? = _
  rw [← h, List.getElem?_take, ite_eq_left hj]

/-- **Every access follows lane 0 of warp 0's allocation** of its CTA, in causality, and that
lane has an event after the allocation. -/
theorem alloc_before (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hB : Bar0Rows L X) {e : EvId} (hop : Tmem.AccessCp.Op X e) :
    ∃ j pc grp dst n, X.get ((e.1 / L.block) * L.block + 0 * 32, j) =
        some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ ∧
      j + 1 < (X.tr ((e.1 / L.block) * L.block + 0 * 32)).length ∧
      baseCausality L X ((e.1 / L.block) * L.block + 0 * 32, j) e := by
  have hb := hp.block
  obtain ⟨h, f⟩ := e
  obtain ⟨ev, he, hpc⟩ := op_event hp hX hFw hop
  have hg := V5.Frame.lt_of_get hX he
  have hflen : f < (X.tr h).length :=
    (List.getElem?_eq_some_iff.mp (show (X.tr h)[f]? = _ from he)).1
  have hf0 := bar0_before hp hX hFw he (fun f' hf' => by
    obtain ⟨pc, kd⟩ := ev; simp only at hpc hf'; subst hf'; rcases hop with
      ⟨_, _, _, _, _, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, _, _, h'⟩ | ⟨_, _, _, _, h'⟩ <;>
      rw [he] at h' <;> cases h') hpc
  -- the lane's first barrier-0 event
  obtain ⟨b, evb, hbget, hbid, hbc⟩ :=
    MbarRing.Slot.exists_nth_countP isBar0 (show 0 + 1 ≤ ((X.tr h).take f).countP isBar0 by omega)
  obtain ⟨hbf, hgb⟩ := get_of_take hbget
  rw [List.take_take, Nat.min_eq_left hbf.le] at hbc
  obtain ⟨pcb, kb⟩ := evb
  obtain ⟨cntb, mb, rfl⟩ : ∃ cnt mode, kb = .bar 0 cnt mode := by
    cases kb <;> simp [isBar0] at hbid
    rename_i id c md
    cases id <;> simp at hbid
    exact ⟨c, md, rfl⟩
  obtain ⟨rfl, rfl, -⟩ := startup_bar0 hp hX hFw hgb rfl hbc
  -- lane 0 of warp 0 of the CTA
  set z := (h / L.block) * L.block + 0 * 32 with hzdef
  have hcta : z / L.block = h / L.block := by rw [hzdef, hb]; omega
  have hz : z < L.threads := by
    show (h / L.block) * L.block + 0 * 32 < L.grid * L.block
    have hg' : h < L.grid * L.block := hg
    rw [hb] at hg' ⊢
    omega
  have hzw : MbarRow.warp L z = 0 := by
    simp only [MbarRow.warp, tidOf_x_eq hp]
    rw [hzdef, hb]
    omega
  -- its first barrier-0 arrival
  obtain ⟨i, pci, mi, hzi, hci⟩ := NamedBar.Sources.member_arrival_any hX (bar0_sources hp hB)
    (bar0_shape hp) (f := (h, b)) hgb (by simp only; omega) hcta
    (by simp only [Finset.mem_range]; rw [hzdef, hb]; omega)
    (fun ⟨jx, pcx, hx⟩ => by
      have h1 := bar0_exit hp hX hFw hx
      obtain ⟨i, ev', hi, hbi, hci⟩ := MbarRing.Slot.exists_nth_countP isBar0
        (show 0 + 1 ≤ ((X.tr z).take jx).countP isBar0 by omega)
      obtain ⟨hij, hgi⟩ := get_of_take hi
      rw [List.take_take, Nat.min_eq_left hij.le] at hci
      obtain ⟨pc', k'⟩ := ev'
      obtain ⟨c', m', rfl⟩ : ∃ cnt mode, k' = .bar 0 cnt mode := by
        cases k' <;> simp [isBar0] at hbi
        rename_i id c md
        cases id <;> simp at hbi
        exact ⟨c, md, rfl⟩
      obtain ⟨rfl, -, -⟩ := startup_bar0 hp hX hFw hgi rfl hci
      refine ⟨i, pc', m', hgi, ?_⟩
      rw [← isBar0_eq, hci, hbc])
  rw [← isBar0_eq, hbc] at hci
  have hilen : i < (X.tr z).length :=
    (List.getElem?_eq_some_iff.mp (show (X.tr z)[i]? = _ from hzi)).1
  have hzS := first_bar0_startup hp hX hFw hzi (fun _ h => by cases h) hci
  have h2 := startup_bar0_tmem hp hX hFw hzi hzS rfl hzw
  -- its first paired operation
  obtain ⟨j, x, hxget, hxop, hxc⟩ := MbarRing.Slot.exists_nth_countP Tmem.Pair.isTmemOp
    (show 0 + 1 ≤ ((X.tr z).take i).countP Tmem.Pair.isTmemOp by
      have : Tmem.Pair.tmemOps ((X.tr z).take i) = 2 := h2
      unfold Tmem.Pair.tmemOps at this
      omega)
  obtain ⟨hji, hgj⟩ := get_of_take hxget
  rw [List.take_take, Nat.min_eq_left hji.le] at hxc
  have hj0 : ((X.tr z).take (j + 1)).countP isBar0 = 0 := by
    have hle : ((X.tr z).take (j + 1)).countP isBar0 ≤ ((X.tr z).take i).countP isBar0 :=
      (List.take_sublist_take_left (by omega)).countP_le
    omega
  obtain ⟨pcx, kx⟩ := x
  obtain ⟨grp, dst, act, rfl⟩ : ∃ grp dst act, kx = .tc (.resource grp dst act) := by
    cases kx <;> simp [Tmem.Pair.isTmemOp] at hxop
    rename_i c
    cases c <;> simp at hxop
    exact ⟨_, _, _, rfl⟩
  have hxS := first_bar0_startup hp hX hFw hgj (fun _ h => by cases h)
    (by
      have hle : ((X.tr z).take j).countP isBar0 ≤ ((X.tr z).take (j + 1)).countP isBar0 :=
        (List.take_sublist_take_left (by omega)).countP_le
      omega)
  have hsh := startup_tmemShape hp hX hFw hgj hxS rfl
  have h0 : Tmem.Pair.tmemOps ((X.tr z).take j) = 0 := hxc
  rw [h0] at hsh
  simp only [Tmem.Pair.TmemShape] at hsh
  subst hsh
  refine ⟨j, pcx, grp, dst, 512, hgj, by omega, ?_⟩
  exact bar0_pub hp hX hFw hB ⟨hz, hg, hcta⟩ hj0 hflen (by omega)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: consistent
public section

/-! # No MMA writes a cell another MMA reads as operand A

The QK MMA `k` reads its A cells in columns `[256 + 8 k, 264 + 8 k)` (`qk_aCell`), below 384,
and the PV MMAs read A from shared memory. The cells an MMA writes (`writer_cases`) are in
columns `[400, 464)` (a QK MMA) or below 256 (a PV MMA), so no MMA's result cell is an A cell:
`TcMma.ATmemApart`, the premise of the MMA completions (`Sched.mma_steps_cpQ`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace TmRace

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An A cell of an MMA is in columns `[256, 384)`.** -/
theorem aCell_range (hX : Consistent L kernel Assumptions.all m X)
    (hR : TmemRows P L X) {e : EvId} {cell : TcMma.Cell} (ha : X.MmaACell e cell) :
    256 ≤ cell.column ∧ cell.column < 384 := by
  obtain ⟨d, s, acc, mask, index, b, ⟨pc, he⟩, hac⟩ := ha
  have hg := V5.Frame.lt_of_get hX he
  rcases tc_role hR hg he rfl with ⟨-, hW⟩ | ⟨-, hM⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, -, h, hops⟩ |
      ⟨_, _, k, -, -, h, -, hops⟩ <;> cases h
    · obtain ⟨-, h1, h2⟩ := TmemRow.qk_aCell hk hops hac
      omega
    · obtain ⟨haT, -⟩ := hops
      simp [TcMma.aCell, haT] at hac
  · cases hc'

/-- **No MMA writes a cell another MMA reads as operand A.** -/
theorem mma_aApart (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hR : TmemRows P L X) : TcMma.ATmemApart X := by
  intro j d s acc mask hj index cell pos hac w d' s' acc' mask' row col hw _ hwc
  obtain ⟨hlo, hhi⟩ := aCell_range hX hR ⟨d, s, acc, mask, index, pos, hj, hac⟩
  obtain ⟨hc, h⟩ := writer_cases hp hX hR (x := w) (cell := cell)
    (.inl ⟨d', s', acc', mask', row, col, hw, hwc⟩)
  obtain ⟨pc, hget⟩ := hw
  rcases h with ⟨k, ⟨pc', s'', hk, hg, -⟩, h1, h2⟩ | ⟨b, ⟨pc', s'', a'', hg, -⟩, hb, -, h1, h2⟩ |
    ⟨k, ⟨pc', c, hk, hg, -⟩, -⟩ | ⟨⟨pc', a, vals, hg, -⟩, -⟩
  · omega
  · omega
  · rw [hget] at hg
    cases hg
  · rw [hget] at hg
    cases hg

end TmRace

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The deallocation follows every Tensor Memory access of its CTA

The deallocation (pc 1840) is warp 0 of warpgroup 0's, after its barrier-12 event (pc 1835,
`wg0_deallocBar12`). Every load and store belongs to a lane of warpgroup 0 with no barrier-12
event before it (`wg0_ldstBar12`), and the lane makes its barrier-12 event (it arrives, or exits
after one, `wg0_exitBar12`); its `wait::ld` (`wg0_ldWait`) or `wait::st` (`wg0_stWait`) lies
before that event. Barrier 12's first generation (`barId_arrive`) orders that event's lane's
earlier events before the deallocation (`dealloc_ldst`): the wait is `WaitBefore` it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : BarRows P L X)
include hp hX hFw hR

omit hR in
/-- A load or a store is warpgroup 0's. -/
private theorem ldst_wg0 {y k pc : Nat} {c : TcKind} (he : X.get (y, k) = some ⟨pc, .tc c⟩)
    (hc : (∃ a vals sh, c = .ld a vals sh) ∨ ∃ a vals sh, c = .st a vals sh) :
    MbarRow.Wg0At L y pc := by
  have hg := V5.Frame.lt_of_get hX he
  rcases tc_role (tmem_rows hp hX hFw) hg he rfl with ⟨hat, -⟩ | ⟨-, hM⟩ | ⟨_, _, _, hc'⟩
  · exact hat
  · exfalso
    rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, -, -, h, -⟩ |
      ⟨_, _, _, -, -, h, -⟩ <;> cases h <;> rcases hc with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ <;>
      cases h'
  · exfalso
    rcases hc with ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ <;> cases h' <;> cases hc'

/-- **The barrier-12 event of a lane of warpgroup 0 is before the deallocation**: a lane of the
CTA's warpgroup 0 has a barrier-12 event, with none before it, and each earlier event of the lane
is before the deallocation. -/
private theorem bar12_before {y h kd pc : Nat} {grp : CtaGroup} {dst : Option Loc}
    {act : Tmem.Request}
    (hd : X.get (h, kd) = some ⟨pc, .tc (.resource grp dst act)⟩)
    (hat : MbarRow.Wg0At L h pc) (hy : MbarRow.warp L y < 4) (hs : SameCta L y h) :
    ∃ i' pc', X.get (y, i') = some ⟨pc', .bar 12 none .sync⟩ ∧
      ((X.tr y).take i').countP (Execution.isBarId 12) = 0 ∧
      ∀ i, i < i' → baseCausality L X (y, i) (h, kd) := by
  have hmem : barIn 12 ((y % L.block) / 32) = true := by
    simp only [MbarRow.warp, tidOf_x_eq hp] at hy
    simp only [barIn]
    norm_num
    rw [hp.block]
    omega
  have hkd : kd < (X.tr h).length := (List.getElem?_eq_some_iff.mp hd).1
  have hlt := wg0_deallocBar12 hp hX hFw hd hat rfl
  obtain ⟨i', pc', hget, hcnt, hcaus⟩ := barId_arrive hp hX hR hs hmem hkd (n := 0) (by omega)
    fun ⟨j, pcx, hx⟩ => wg0_exitBar12 hp hX hFw hy hx
  exact ⟨i', pc', hget, hcnt, hcaus⟩

/-- **A load or a store of the CTA is before the barrier-12 event of its lane**, and the lane's
earlier events are before the deallocation. -/
private theorem ldst_bar12 {y ke h kd pc pcy : Nat} {c : TcKind} {grp : CtaGroup}
    {dst : Option Loc} {act : Tmem.Request}
    (hd : X.get (h, kd) = some ⟨pc, .tc (.resource grp dst act)⟩)
    (hat : MbarRow.Wg0At L h pc) (hc : y / L.block = h / L.block)
    (hy : X.get (y, ke) = some ⟨pcy, .tc c⟩)
    (hc' : (∃ a vals sh, c = .ld a vals sh) ∨ ∃ a vals sh, c = .st a vals sh) :
    MbarRow.Wg0At L y pcy ∧ ∃ i' pc', X.get (y, i') = some ⟨pc', .bar 12 none .sync⟩ ∧
      ke < i' ∧ ∀ i, i < i' → baseCausality L X (y, i) (h, kd) := by
  have hatY := ldst_wg0 hp hX hFw hy hc'
  have hyg := V5.Frame.lt_of_get hX hy
  have hg := V5.Frame.lt_of_get hX hd
  obtain ⟨i', pc', hget, hcnt, hcaus⟩ := bar12_before hp hX hFw hR hd hat hatY.1
    ⟨hyg, hg, hc⟩
  have h0 : ((X.tr y).take ke).countP (Execution.isBarId 12) = 0 := by
    rcases hc' with ⟨a, vals, sh, rfl⟩ | ⟨a, vals, sh, rfl⟩
    · exact wg0_ldstBar12 hp hX hFw hy hatY (.inl rfl)
    · exact wg0_ldstBar12 hp hX hFw hy hatY (.inr rfl)
  refine ⟨hatY, i', pc', hget, ?_, hcaus⟩
  rcases Nat.lt_trichotomy ke i' with h1 | h1 | h1
  · exact h1
  · subst h1
    rw [hy] at hget
    simp only [Option.some.injEq, Event.mk.injEq] at hget
    obtain ⟨-, hk⟩ := hget
    rcases hc' with ⟨a, vals, sh, rfl⟩ | ⟨a, vals, sh, rfl⟩ <;> cases hk
  · have hbar : Execution.isBarId 12 ⟨pc', .bar 12 none .sync⟩ = true := by
      simp [Execution.isBarId]
    have := ClusterTrace.countP_take_lt (xs := X.tr y) (p := Execution.isBarId 12) h1 hget hbar
    omega

/-- **A load or a store precedes every deallocation of its CTA**, by its wait. -/
theorem dealloc_ldst {e d : EvId} {pc : Nat} {grp : CtaGroup} {dst : Option Loc} {da n a : Nat}
    {vals : List Value} {sh : TcShape}
    (hd : X.get d = some ⟨pc, .tc (.resource grp dst (.dealloc da n))⟩)
    (hc : d.1 / L.block = e.1 / L.block) :
    (X.TLd e a vals sh → TcMma.WaitBefore L X .waitLd e d) ∧
    (X.TSt e a vals sh → TcMma.WaitBefore L X .waitSt e d) := by
  obtain ⟨h, kd⟩ := d
  obtain ⟨y, ke⟩ := e
  have hg := V5.Frame.lt_of_get hX hd
  obtain ⟨-, hres⟩ := tmem_res (tmem_rows hp hX hFw) hg hd rfl
  have hat : MbarRow.Wg0At L h pc := by
    rcases hres with ⟨-, -, h1 | h1⟩ | ⟨hat, -⟩
    · cases h1
    · cases h1
    · exact hat
  refine ⟨fun ⟨pcl, hld⟩ => ?_, fun ⟨pcs, hst⟩ => ?_⟩
  · obtain ⟨hatY, i', pc', hget, hke, hcaus⟩ := ldst_bar12 hp hX hFw hR hd hat hc.symm hld
      (.inl ⟨_, _, _, rfl⟩)
    obtain ⟨w, pcw, hkw, hwi, hw⟩ := wg0_ldWait hp hX hFw hld hatY hget rfl hke
    exact ⟨(y, w), ⟨pcw, hw⟩, rfl, hkw, .inl (hcaus w hwi)⟩
  · obtain ⟨hatY, i', pc', hget, hke, hcaus⟩ := ldst_bar12 hp hX hFw hR hd hat hc.symm hst
      (.inr ⟨_, _, _, rfl⟩)
    obtain ⟨pcw, hw⟩ := wg0_stWait hp hX hFw hst hatY hget (fun fl h => by cases h) hke
    refine ⟨(y, ke + 1), ⟨pcw, hw⟩, rfl, Nat.lt_succ_self _, .inl (hcaus _ ?_)⟩
    rcases Nat.lt_or_ge (ke + 1) i' with h1 | h1
    · exact h1
    · obtain rfl : i' = ke + 1 := by omega
      rw [hw] at hget
      simp only [Option.some.injEq, Event.mk.injEq] at hget
      obtain ⟨-, hk⟩ := hget
      cases hk

omit hR in
/-- **An MMA or copy is the MMA lane's**, at a pc of its code above 1853. -/
theorem mma_role {g k pc : Nat} {c : TcKind} (he : X.get (g, k) = some ⟨pc, .tc c⟩)
    (hc : (∃ b sp acc mask, c = .mma b sp acc mask) ∨ ∃ cs, c = .cp cs) :
    MmaAt L g pc ∧ 1853 < pc := by
  have hg := V5.Frame.lt_of_get hX he
  rcases tc_role (tmem_rows hp hX hFw) hg he rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ | ⟨_, _, _, hc'⟩
  · exfalso
    rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;>
      cases h <;> rcases hc with ⟨_, _, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
  · refine ⟨hat, ?_⟩
    rcases hM with h | ⟨_, k, hk, hpc, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, hpc, h, -⟩ |
      ⟨_, _, k, hk, hpc, h, -⟩
    · cases h
      rcases hc with ⟨_, _, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
    · simp only [TmemRow.cpPc] at hpc
      split_ifs at hpc <;> omega
    · cases h
      rcases hc with ⟨_, _, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'
    · simp only [TmemRow.qkPc] at hpc
      split_ifs at hpc <;> omega
    · simp only [TmemRow.pvPc] at hpc
      split_ifs at hpc <;> omega
  · exfalso
    rcases hc with ⟨_, _, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h' <;> cases hc'

variable (hMb : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hMb hI hB hN

omit hR in
/-- **An MMA or copy is done before every later event of a lane of warpgroup 0 after its poll of
`svDone`** (pc 1184, the CTA's last block's slot): the poll observes the lane's last commit,
which tracks every MMA and copy before it. -/
theorem done_after_svPoll {y0 i0 h k jw pc0 p : Nat} {k0 : TcKind}
    (hx : X.get (y0, i0) = some ⟨pc0, .tc k0⟩)
    (hk0 : (∃ b sp acc mask, k0 = .mma b sp acc mask) ∨ ∃ cs, k0 = .cp cs)
    (hc : h / L.block = y0 / L.block) (hw : MbarRow.warp L h < 4)
    (hpoll : X.get (h, jw) = some ⟨1184, .wait (mbarLoc L (h / L.block)
      (.svDone (slot2 (blocksOf P L (h / L.block) - 1)))) p true true .cta⟩)
    (hjw : jw < k) (hkl : k < (X.tr h).length) : TcMma.DoneBefore L X (y0, i0) (h, k) := by
  obtain ⟨hatm, h1853⟩ := mma_role hp hX hFw hx hk0
  have hgm : y0 = mmaLane L X (y0 / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) ⟨hatm, h1853⟩
  have hgm' : mmaLane L X (y0 / L.block) = y0 := hgm.symm
  have hg := V5.Frame.lt_of_get hX hpoll
  have hyl : y0 < L.threads := V5.Frame.lt_of_get hX hx
  rw [hc] at hpoll
  obtain ⟨hobs, -⟩ := svDone_done (pc0 := pc0) (i0 := i0) hp hX hFw hMb hI hB hN hw
    (by rw [hgm']) hpoll (by rw [hgm']; exact hx) (by rw [hgm']; exact hatm) h1853 hk0
  rw [hgm'] at hobs
  refine .inl ⟨(h, jw), .cta, hobs, ⟨⟨hyl, hg, ?_⟩, hg, hyl, hc⟩, ?_⟩
  · show L.clusterOfCta (y0 / L.block) = _
    rw [hc]
  exact .single (.inl (po_of_source_not_access rfl hjw hkl (by rw [hpoll]; rfl)))

/-- **Every MMA and copy is done before every deallocation of its CTA**: warpgroup 0's lane of
the deallocation polled `svDone` of the last block before its barrier-12 event (pc 1835), which
precedes the deallocation, and every MMA and copy is done at that poll (`svDone_done`). -/
theorem dealloc_async : Tmem.AccessCp.AsyncDoneDealloc L X := by
  intro i d pc a n grp dst hi hd hc
  obtain ⟨y0, i0⟩ := i
  obtain ⟨h, kd⟩ := d
  have hg := V5.Frame.lt_of_get hX hd
  obtain ⟨-, hres⟩ := tmem_res (tmem_rows hp hX hFw) hg hd rfl
  have hat : MbarRow.Wg0At L h pc := by
    rcases hres with ⟨-, -, h1 | h1⟩ | ⟨hat, -⟩
    · cases h1
    · cases h1
    · exact hat
  obtain ⟨pc0, k0, hx, hk0⟩ : ∃ pc0 k0, X.get (y0, i0) = some ⟨pc0, .tc k0⟩ ∧
      ((∃ b sp acc mask, k0 = .mma b sp acc mask) ∨ ∃ cs, k0 = .cp cs) := by
    rcases hi with ⟨b, sp, acc, mask, pc0, hx⟩ | ⟨cs, pc0, hx⟩
    · exact ⟨pc0, _, hx, .inl ⟨b, sp, acc, mask, rfl⟩⟩
    · exact ⟨pc0, _, hx, .inr ⟨cs, rfl⟩⟩
  have hcnt := wg0_deallocBar12 hp hX hFw hd hat rfl
  have hkd : kd < (X.tr h).length := (List.getElem?_eq_some_iff.mp hd).1
  have hle := (List.take_sublist kd (X.tr h)).countP_le (p := Execution.isBarId 12)
  obtain ⟨j, pcj, hj, hjn⟩ := barId_nth hR hg (id := 12) (c := 0) (by omega)
  have hjk : j < kd := by
    by_contra hge
    have := V5.Core.countP_take_mono (Execution.isBarId 12) (X.tr h) (show kd ≤ j by omega)
    omega
  obtain rfl := wg0_bar12_pc hp hX hFw hat.1 hj
  obtain ⟨jw, p, hjw, hpoll⟩ := wg0_bar12_poll hp hX hFw hat.1 hj
  exact done_after_svPoll hp hX hFw hMb hI hB hN hx hk0 hc hat.1 hpoll (hjw.trans hjk) hkd

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

section
-- domain: consistent
public section

/-! # An MMA's source is live

`TcMma.SourceLive` of a read by an MMA: the MMA is completed before every release of an
allocation covering the cell. Re-derived as `Tmem.AccessCp.no_access_unsafe_cp` does: a release is
a deallocation of the cell's CTA (`release_info`), and every MMA is done before every deallocation
of its CTA (`dealloc_async`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX Tmem.Pair TcMma Tmem.One Tmem.Access

noncomputable section

variable {L : Launch} {m : Mem0} {X : Execution}

/-- **The source of a read by an MMA is live**, given that every MMA is done before every
deallocation of its CTA and the cell is of the MMA's CTA. -/
theorem source_live_mma (hX : Consistent L kernel Assumptions.all m X) (ht : Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) {source e : EvId} {cell : Cell} {d : Nat}
    {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (he : X.MmaIssue e d s acc mask) (hc : cell.cta = e.1 / L.block) :
    SourceLive L X source e cell := by
  intro cta r hr hcov rel hrel
  refine .inl ?_
  obtain ⟨⟨pc, grp, a, n, hd⟩, hdc⟩ := release_info hX ht.toTmem1Ops hr hrel
  have hown := covers_owner hcov
  obtain ⟨hlc, -⟩ := record_info hX ht.toTmem1Ops hr
  have hcell : rel.1 / L.block = e.1 / L.block := by rw [hdc, ← hlc, ← hown, hc]
  obtain ⟨pce, hge⟩ := he
  refine ⟨fun ⟨a', vals, sh, pc', h⟩ => ?_, fun ⟨a', vals, sh, pc', h⟩ => ?_, fun _ => ?_⟩
  · rw [hge] at h
    cases h
  · rw [hge] at h
    cases h
  · exact hmd (.inl ⟨d, s, acc, mask, pce, hge⟩) hd hcell

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
end
end

end

section

section

-- domain: consistent
public section

/-! # The accumulator reads of the MMAs have a source

An accumulating MMA of the MMA lane (QK MMA `k ≥ 1`, PV MMA `k ≥ 2` or in a block past the
first) has an earlier MMA of the lane with its D column (`mma_prev`): a write of the cell it
reads, ordered before it by the accumulator pipeline of the lane (`Before.of_mma_po`). Every
write of the cell is ordered with the read (`reads_safe`), the read is live (`source_live_mma`),
so the latest write ordered before the read is its source (`readSourceOfCandidate`): the
previous MMA, or warpgroup 0's rescale store of the PV accumulator. The words the source
leaves are `Result` and `StoreValue`, not stated here. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An MMA of the rows**: at an MMA pc of the lane, zero output masks, and the operands of one
of the two instruction words, by its D column. -/
private theorem mma_row (hR : TmemRows P L X) (hX : Consistent L kernel Assumptions.all m X)
    {x : EvId} {pc d : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (he : X.get x = some ⟨pc, .tc (.mma d s acc mask)⟩) :
    MmaOn L x.1 pc ∧ mask = [0, 0, 0, 0] ∧
      ((d = 400 ∧ ∃ aT, TmemRow.MmaOps L x.1 s aT TmemRow.qkIdesc) ∨
        (d < 256 ∧ ∃ aT, TmemRow.MmaOps L x.1 s aT TmemRow.pvIdesc)) := by
  rcases tc_role hR (V5.Frame.lt_of_get hX he) he rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, hpc, h, hops⟩ |
      ⟨_, _, k, hk, hpc, h, -, hops⟩ <;> cases h
    · refine ⟨⟨hat, ?_⟩, rfl, .inl ⟨rfl, _, hops⟩⟩
      simp only [TmemRow.qkPc] at hpc
      split at hpc <;> omega
    · refine ⟨⟨hat, ?_⟩, rfl, .inr ⟨by omega, _, hops⟩⟩
      simp only [TmemRow.pvPc] at hpc
      split at hpc <;> omega
  · cases hc'

/-- The cell of an MMA's result depends on its descriptor and CTAs only. -/
private theorem resultCell_congr {s s' : TcMma.OperandSpec} {b r c : Nat}
    (hd : s.descriptor = s'.descriptor) (hl : s.lowCta = s'.lowCta) (hh : s.highCta = s'.highCta) :
    TcMma.resultCell s b r c = TcMma.resultCell s' b r c := by
  unfold TcMma.resultCell
  rw [hd, hl, hh]

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hPS : PvStoreOrder L X)
  (hG : SyncGuarded L kernel X) (ht : Tmem.One.Tmem1Facts L X 0)
  (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
include hp hX hFw hT hO hPS hG ht hmd

/-- **Every accumulator read of an MMA has a source**: the latest write of the cell ordered before
the read. -/
theorem acc_source {i : EvId} {cell : TcMma.Cell} (hr : X.MmaReadCell i cell) :
    ∃ source, TcMma.ReadSource L X .acc source i cell := by
  have hwr := acc_write hX hT hr
  obtain ⟨g, j⟩ := i
  obtain ⟨d, s, mask, row, col, ⟨pc, he⟩, hc⟩ := hr
  obtain ⟨hon, rfl, hcls⟩ := mma_row hT hX he
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨j', hj, pc', s', acc', mask', he', hr'⟩ := mma_prev hp hX hFw he ⟨hon.1.2.1, hon.1.2.2⟩
  obtain ⟨hon', rfl, hcls'⟩ := mma_row hT hX he'
  obtain ⟨i, hi, ⟨aT, hs⟩, ⟨aT', hs'⟩⟩ : ∃ i, (i = TmemRow.qkIdesc ∨ i = TmemRow.pvIdesc) ∧
      (∃ aT, TmemRow.MmaOps L g s aT i) ∧ ∃ aT', TmemRow.MmaOps L g s' aT' i := by
    rcases hcls with ⟨h1, aT, h2⟩ | ⟨h1, aT, h2⟩ <;>
      rcases hcls' with ⟨h3, aT', h4⟩ | ⟨h3, aT', h4⟩
    · exact ⟨_, .inl rfl, ⟨_, h2⟩, _, h4⟩
    · omega
    · omega
    · exact ⟨_, .inr rfl, ⟨_, h2⟩, _, h4⟩
  obtain ⟨hl, hh⟩ := ops_cta hp hg hi hs
  obtain ⟨hl', hh'⟩ := ops_cta hp hg hi hs'
  have hdd : s.descriptor = s'.descriptor := by
    obtain ⟨-, hd1, -⟩ := hs
    obtain ⟨-, hd2, -⟩ := hs'
    exact Option.some.inj (hd1.symm.trans hd2)
  have hcell : TcMma.resultCell s' d row col = some cell := by
    rw [← resultCell_congr hdd (hl.trans hl'.symm) (hh.trans hh'.symm)]
    exact hc
  have hW : TcMma.TmemWrite L X (g, j') cell :=
    .inl ⟨d, s', acc', [0, 0, 0, 0], row, col, ⟨pc', he'⟩,
      writeCell_zeroMask (ops_group hi hs') (ops_m64 hi hs') hcell⟩
  have hB : TcMma.WriteBefore L X (g, j') (g, j) :=
    .inl (TcMma.Before.of_mma_po ⟨_, he'⟩ ⟨_, he⟩ hg rfl hj
      ⟨rfl, by rw [hdd], by rw [hdd], by rw [hl, hl'], by rw [hh, hh']⟩)
  have hcta : cell.cta = g / L.block := (writer_cases hp hX hT hwr).1
  refine TcMma.readSourceOfCandidate hX hG (writes_safe hp hX hFw hT hO hPS) ?_
    (fun _ _ _ => source_live_mma hX ht hmd ⟨pc, he⟩ hcta) hW hB
  intro w hw
  rcases (TcMma.readsSafe_iff.mp (reads_safe hp hX hFw hT hO hPS)).1 (g, j) w cell
      ⟨d, s, [0, 0, 0, 0], row, col, ⟨pc, he⟩, hc⟩ hw with h | h | h
  · exact .inr (.inl h.symm)
  · exact .inl h
  · exact .inr h

end

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

end

section

-- domain: consistent
public section

/-! # The A reads of the QK MMAs have a source

QK MMA `k` of the MMA lane reads its A operand from the cells of copy `k` (`qk_aCell_eq`), which
precedes the MMA in the lane (`mma_cp_exists`), is done before it (`cp_done_of_mma`) and is
ordered before the A read by the copy-to-A pipeline. No other write has such a cell: the writers
of the other column classes are apart (`writer_cases`), and a second copy to the same column is
the same event (`mma_cp_once`). The source is live (`source_live_mma`). Its value is the copy's
word (`CpDefined`): the bytes of the copied query tile are defined. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

/-- **The words of a done copy are defined**: every cell of a copy that is done has the word of
its bytes (they are the query tile's, read once the load that wrote them is observed). -/
@[expose]
def CpDefined (X : Execution) : Prop :=
  ∀ (cp : EvId) (c : TcCopy.Spec) (cell : TcMma.Cell), X.CpIssue cp c →
    X.async.mmaDone cp = true → TcMma.CpCell X cp cell → ∃ v, TcMma.CpValue X cp cell v

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hT : TmemRows P L X) (hO : MmaOne L X) (hM : MbarRows P L X) (hI : InitRows L X)
  (hB : Bar0Rows L X) (ht : Tmem.One.Tmem1Facts L X 0)
  (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) (hD : CpDefined X)
include hp hX hFw hT hO hM hI hB ht hmd hD

/-- **Every Tensor Memory A read of an MMA has a source with a value**: copy `k` for QK MMA `k`. -/
theorem a_source {i : EvId} {cell : TcMma.Cell} (ha : X.MmaACell i cell) :
    ∃ source value, TcMma.ReadSource L X .a source i cell ∧
      TcMma.Wrote L Assumptions.all X source cell value := by
  obtain ⟨g, j⟩ := i
  obtain ⟨d, s, acc, mask, index, b, ⟨pc, he⟩, hac⟩ := ha
  have hg := V5.Frame.lt_of_get hX he
  rcases tc_role hT hg he rfl with ⟨-, hW⟩ | ⟨hat, hMm⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hMm with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, hpc, h, hops⟩ |
        ⟨_, _, k, -, -, h, -, hops⟩ <;> cases h
    · obtain ⟨hlo, hhi⟩ := ops_cta hp hg (.inl rfl) hops
      obtain ⟨hidx, hceq⟩ := TmemRow.qk_aCell_eq hk hops hlo hhi hac
      have hon : MmaOn L g pc :=
        ⟨hat, by simp only [TmemRow.qkPc] at hpc; split at hpc <;> omega⟩
      obtain ⟨ic, hic, pcc, c, hgc, hrc, hcaddr⟩ :=
        mma_cp_exists hp hX hFw he ⟨hat.2.1, hat.2.2⟩ hk
      obtain ⟨-, hsh, -, hct⟩ := mma_cp_spec hp hX hFw hgc hrc
      obtain ⟨hatc, h1853⟩ := mma_role hp hX hFw hgc (.inr ⟨c, rfl⟩)
      have hcp : TcMma.CpCell X (g, ic) cell := by
        refine ⟨c, g / L.block, index, index / 32, ⟨pcc, hgc⟩, by rw [hct]; simp, ?_, ?_, ?_⟩
        · rw [hsh]
          simp only [TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]
          omega
        · rw [hsh]
          simp [TcCpShape.lanes, TcCpShape.rowBytes]
        · rw [hsh, hcaddr]
          exact hceq
      have hdone := cp_done_of_mma hp hX hFw hM hI hB hgc hatc he hat
      have hcta : cell.cta = g / L.block := by rw [hceq]; rfl
      refine ⟨(g, ic), _, ?_, .inr (.inr (.inl (hD _ c cell ⟨pcc, hgc⟩ hdone hcp).choose_spec))⟩
      refine ⟨?_, .inr (.inr (.inl hcp)), .inr (.inr ⟨TcMma.sameWarp_self hg, .inl
        (TcMma.baseCausality_of_tc_po hgc rfl hic (len_of_get he)), c, _, s, _, _,
        ⟨pcc, hgc⟩, by rw [hsh]; decide, ⟨pc, he⟩, by rw [hops.1, hcaddr]⟩), ?_,
        source_live_mma hX ht hmd ⟨pc, he⟩ hcta⟩
      · intro heq
        have := congrArg Prod.snd heq
        simp only at this
        omega
      · have hcol := TmemRow.cp_cell (cta := g / L.block) (lane := index / 32)
          (index := index) hk
        rw [← hceq] at hcol
        intro w hw
        left
        obtain ⟨hcw, cw⟩ := writer_cases hp hX hT hw
        rcases cw with ⟨k', -, h1', h2'⟩ | ⟨b', -, hb2, -, h1', h2'⟩ |
          ⟨k', ⟨pc', c', hk', hgw, hon', ha', hsh'⟩, h1', h2'⟩ | ⟨-, h1', -⟩
        · omega
        · omega
        · have hkk : k' = k := by
            have := TmemRow.cp_cell (cta := g / L.block) (lane := index / 32) (index := index)
              (k := k) hk
            rw [hceq] at h1' h2'
            omega
          subst hkk
          have hc : w.1 / L.block = g / L.block := by rw [← hcw, hcta]
          have ht2 := mma_same hO hgw hgc hon' ⟨hatc, h1853⟩ hc
          obtain ⟨g', i'⟩ := w
          simp only at ht2
          subst ht2
          have := mma_cp_once hp hX hFw hgw hgc hon'.1.2 hrc (by rw [ha', hcaddr])
          rw [this]
        · omega
    · obtain ⟨haT, -⟩ := hops
      simp [TcMma.aCell, haT] at hac
  · cases hc'

end

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

end

section

-- domain: consistent
public section

/-! # The word of a read source exists once the completed MMAs have their results

A read source `source` of a load or an accumulator read is a Tensor Memory write ordered before
the read (`WriteBefore`). The word it left (`TcMma.Wrote`) exists when

* it is an MMA that is done: `TcMma.CompletedValues` of that MMA (the hypothesis `hCV`);
* it is a store: the register the store wrote to the cell (`StoreValue` is the store's own list);
* it is a copy that is done: `CpDefined` (`cp_defined`);
* the kernel fires no shift (`no_shift_of_code`).

`wrote_of_done` is that case split. An ordered source is done: by the observed commit
(`DoneBefore.done`), or, for an accumulator read, by the D to D pipeline of the lane
(`CompletionClosed`: the source is an earlier MMA of the same accumulator and the same cells,
`acc_source_done`). A load's source is never in a pipelined pair: the pairs start at an MMA. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Two readings of one event as `tcgen05` instructions are the same instruction. -/
theorem get_tc_inj {e : EvId} {pc pc' : Nat} {k k' : TcKind}
    (h : X.get e = some ⟨pc, .tc k⟩) (h' : X.get e = some ⟨pc', .tc k'⟩) : k = k' := by
  rw [h] at h'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq] at h'
  exact h'.2

/-- **The case split**: a Tensor Memory write has a word when a done MMA or copy is completed. -/
theorem wrote_of_done (hX : Consistent L kernel Assumptions.all m X)
    (hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      TcMma.CompletedValues L Assumptions.all X i)
    (hD : CpDefined X) {src : EvId} {cell : TcMma.Cell} (hw : TcMma.TmemWrite L X src cell)
    (hd : (X.MmaCell src cell ∨ TcMma.CpCell X src cell) → X.async.mmaDone src = true) :
    ∃ value, TcMma.Wrote L Assumptions.all X src cell value := by
  rcases hw with hm | ⟨a, vals, sh, j, hst, hj, rfl⟩ | hc | ⟨sp, ⟨pc, he⟩, -⟩
  · obtain ⟨d, s, acc, mask, row, col, hi, hc⟩ := id hm
    obtain ⟨v, hv⟩ := hCV src d s acc mask hi (hd (.inl hm)) cell hm
    exact ⟨v, .inl hv⟩
  · exact ⟨vals[j], .inr (.inl ⟨a, vals, sh, j, hst, List.getElem?_eq_getElem hj, rfl⟩)⟩
  · obtain ⟨c, cta, index, lane, hi, -⟩ := id hc
    obtain ⟨v, hv⟩ := hD src c cell hi (hd (.inr hc)) hc
    exact ⟨v, .inr (.inr (.inl hv))⟩
  · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift he sp)

/-- A write of the issuing kind is not of another kind: an MMA or a copy is no store. -/
private theorem write_not_st {src : EvId} {cell : TcMma.Cell} {a : Nat} {vals : List Value}
    {sh : TcShape} (hst : X.TSt src a vals sh)
    (hmc : X.MmaCell src cell ∨ TcMma.CpCell X src cell) : False := by
  obtain ⟨pc, h⟩ := hst
  rcases hmc with ⟨d, s, acc, mask, row, col, ⟨pc', h'⟩, -⟩ | ⟨c, cta, index, lane, ⟨pc', h'⟩, -⟩
  · cases get_tc_inj h h'
  · cases get_tc_inj h h'

/-- **A load's source is done** when it is an MMA or a copy: its order before the load is an
observed commit. -/
theorem ld_wrote (hX : Consistent L kernel Assumptions.all m X)
    (hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      TcMma.CompletedValues L Assumptions.all X i)
    (hD : CpDefined X) {e : EvId} {a : Nat} {vals : List Value} {sh : TcShape}
    (hld : X.TLd e a vals sh) {src : EvId} {cell : TcMma.Cell}
    (hs : TcMma.ReadSource L X .ld src e cell) :
    ∃ value, TcMma.Wrote L Assumptions.all X src cell value := by
  refine wrote_of_done hX hCV hD hs.2.1 fun hmc => ?_
  obtain ⟨pcl, hl⟩ := hld
  rcases hs.2.2.1 with (hdn | hpl) | ⟨⟨a', vals', sh', hst⟩, -⟩ | ⟨-, -, c, d, s, acc, mask, -, -,
      ⟨pc, hy⟩, -⟩
  · exact hdn.done hX.tcCommit
  · obtain ⟨-, -, d, s, acc, mask, d', s', acc', mask', -, ⟨pc, hy⟩, -⟩ := hpl
    cases get_tc_inj hl hy
  · exact (write_not_st hst hmc).elim
  · cases get_tc_inj hl hy

/-- **The column of a cell an MMA writes**, and its descriptor row: zero output masks, and the
operand words of the QK MMA (columns `[400, 464)`) or of the PV MMA (columns below 256). -/
theorem mma_class (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hT : TmemRows P L X) {x : EvId} {pc d : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {cell : TcMma.Cell}
    (he : X.get x = some ⟨pc, .tc (.mma d s acc mask)⟩) (hw : TcMma.TmemWrite L X x cell) :
    MmaOn L x.1 pc ∧ cell.cta = x.1 / L.block ∧ mask = [0, 0, 0, 0] ∧
      ∃ aT idc, ((idc = TmemRow.qkIdesc ∧ 400 ≤ cell.column ∧
      cell.column < 464) ∨ (idc = TmemRow.pvIdesc ∧ cell.column < 256)) ∧
      TmemRow.MmaOps L x.1 s aT idc := by
  obtain ⟨hcta, hc⟩ := writer_cases hp hX hT hw
  rcases hc with ⟨k, ⟨pc', s', hk, he', hon, hops⟩, h1, h2⟩ |
    ⟨b, ⟨pc', s', acc', he', hon, hops⟩, hb, hb2, h1, h2⟩ | ⟨k, ⟨pc', c, hk, he', -⟩, -, -⟩ |
    ⟨⟨pc', a, vals, he', -⟩, -, -⟩
  · rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    obtain ⟨rfl, -, rfl, -, rfl⟩ := he'
    exact ⟨hon, hcta, rfl, _, _, .inl ⟨rfl, h1, h2⟩, hops⟩
  · rw [he] at he'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at he'
    obtain ⟨rfl, -, rfl, -, rfl⟩ := he'
    exact ⟨hon, hcta, rfl, _, _, .inr ⟨rfl, by omega⟩, hops⟩
  · cases get_tc_inj he he'
  · cases get_tc_inj he he'

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hT : TmemRows P L X)
include hp hX hT

/-- **No copy writes the cell an MMA accumulates**: the copies write columns `[256, 392)`. -/
theorem acc_no_cp {i src : EvId} {cell : TcMma.Cell} (hr : X.MmaReadCell i cell)
    (hcp : TcMma.CpCell X src cell) : False := by
  have hw := acc_write hX hT hr
  obtain ⟨d, s, mask, row, col, ⟨pc, he⟩, hc⟩ := hr
  obtain ⟨-, -, -, aT, idc, hcol, -⟩ := mma_class hp hX hT he hw
  obtain ⟨-, hq⟩ := writer_cases hp hX hT (.inr (.inr (.inl hcp)))
  obtain ⟨c, cta, index, lane, ⟨pcc, hcg⟩, -⟩ := id hcp
  rcases hq with ⟨k, ⟨pc', s', hk, he', -⟩, -⟩ | ⟨b, ⟨pc', s', acc', he', -⟩, -⟩ |
    ⟨k, ⟨pc', c', hk, he', -⟩, h1, h2⟩ | ⟨⟨pc', a, vals, he', -⟩, -, -⟩
  · cases get_tc_inj hcg he'
  · cases get_tc_inj hcg he'
  · omega
  · cases get_tc_inj hcg he'

/-- **An accumulator read's source MMA is done**: by the observed commit, or by the D to D
pipeline: an earlier MMA of the lane with the same accumulator and the same cells, whose
completion the done reader forces (`CompletionClosed`). -/
theorem acc_mma_done (hO : MmaOne L X) (hG : SyncGuarded L kernel X)
    {i : EvId} {cell : TcMma.Cell} (hdi : X.async.mmaDone i = true)
    (hr : X.MmaReadCell i cell) {src : EvId} (hs : TcMma.ReadSource L X .acc src i cell)
    (hm : X.MmaCell src cell) : X.async.mmaDone src = true := by
  rcases hs.2.2.1 with (hdn | hpl) | ⟨⟨a', vals', sh', hst⟩, -⟩ | ⟨-, -, c, d, s, acc, mask,
      ⟨pcc, hcc⟩, -, -, -⟩
  · exact hdn.done hX.tcCommit
  · have hw := acc_write hX hT hr
    obtain ⟨-, -, d, s, a, mask, d', s', a', mask', ⟨pcx, hxg⟩, ⟨pci, hig⟩, hsa⟩ := id hpl
    obtain ⟨hon, hct, hm1, aT, idc, hcol, hops⟩ := mma_class hp hX hT hxg hs.2.1
    obtain ⟨hon', hct', hm2, aT', idc', hcol', hops'⟩ := mma_class hp hX hT hig hw
    have hid : idc = idc' ∧ (idc = TmemRow.qkIdesc ∨ idc = TmemRow.pvIdesc) := by
      rcases hcol with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> rcases hcol' with ⟨h4, h5, h6⟩ | ⟨h4, h5⟩
      · exact ⟨h1.trans h4.symm, .inl h1⟩
      · omega
      · omega
      · exact ⟨h1.trans h4.symm, .inr h1⟩
    obtain ⟨rfl, hi⟩ := hid
    have hthr : src.1 = i.1 := mma_same hO hxg hig hon hon' (hct.symm.trans hct')
    have hg : src.1 < L.threads := V5.Frame.lt_of_get hX hxg
    obtain ⟨hl, hh⟩ := ops_cta hp hg hi hops
    obtain ⟨hl', hh'⟩ := ops_cta hp (hthr ▸ hg) hi hops'
    obtain ⟨-, hd1, -⟩ := hops
    obtain ⟨-, hd2, -⟩ := hops'
    have hdd : s.descriptor = s'.descriptor := Option.some.inj (hd1.symm.trans hd2)
    have hlo : s.lowCta = s'.lowCta := by rw [hl, hl', hthr]
    have hhi : s.highCta = s'.highCta := by rw [hh, hh', hthr]
    obtain ⟨hdd', hm', hn', hlo', hhi'⟩ := hsa
    subst hdd' hm1 hm2
    have hlt : src.2 < i.2 := by
      rcases Nat.lt_trichotomy src.2 i.2 with h | h | h
      · exact h
      · exact absurd (Prod.ext hthr h) hs.1
      · exact (TcMma.writeBefore_asymm hX hG hs.2.2.1 (.inl (TcMma.Before.of_mma_po ⟨_, hig⟩
          ⟨_, hxg⟩ (hthr ▸ hg) hthr.symm h ⟨rfl, hm'.symm, hn'.symm, hlo'.symm, hhi'.symm⟩))).elim
    obtain ⟨d0, s0, a0, m0, row, col, ⟨pc0, h0⟩, hc0⟩ := hm
    rw [hxg] at h0
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at h0
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h0
    exact hX.mmaCompletion src i ⟨hthr, hlt, hpl, _, _, _, _, _, _, _, _, ⟨_, hxg⟩, ⟨_, hig⟩,
      fun r c => TcMma.writeCell_congr hdd hlo hhi _ _ r c, row, col, cell, hc0⟩ hdi
  · exact (write_not_st hst (.inl hm)).elim
  · obtain ⟨d0, s0, a0, m0, row, col, ⟨pc0, h0⟩, -⟩ := hm
    cases get_tc_inj h0 hcc

/-- **An accumulator read's source is done** (an MMA or a copy): by `acc_mma_done`; no copy
writes an accumulator cell. -/
theorem acc_wrote (hO : MmaOne L X) (hG : SyncGuarded L kernel X)
    (hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      TcMma.CompletedValues L Assumptions.all X i)
    (hD : CpDefined X) {i : EvId} {cell : TcMma.Cell} (hdi : X.async.mmaDone i = true)
    (hr : X.MmaReadCell i cell) {src : EvId} (hs : TcMma.ReadSource L X .acc src i cell) :
    ∃ value, TcMma.Wrote L Assumptions.all X src cell value := by
  refine wrote_of_done hX hCV hD hs.2.1 fun hmc => ?_
  rcases hmc with hm | hcp
  · exact acc_mma_done hp hX hT hO hG hdi hr hs hm
  · exact (acc_no_cp hp hX hT hr hcp).elim

end

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

end

section

public section

/-! # The PV/rescale order (`PvStoreOrder`)

A PV MMA `x` of block `d` (`mma_pvBlock`) and a rescale store `y` of warpgroup 0 of block `r`
(`wg0_stBlock`) of one CTA are ordered by the score ring of slot `j = r % 2`, use `u = r / 2`:

* `r ≤ d` (`store_first`): the store's wait `tcgen05.wait::st` is its next event
  (`wg0_stWait`), before the lane's arrival of use `u` on `soReady j`; the MMA lane polled
  `soReady j` for use `u` before `x` (its polls at `x` are the uses among blocks `0 … d`), and
  that poll observes the arrival (`KRingOff.empty_observes` of `scoreSlot`, `Unit.Obj.wait_obs`).
  So the wait happens before `x` (`Staging.baseCausality_of_handoff`): `StoreDoneBefore y x`.
* `r > d` (`mma_first`): warpgroup 0's lane polled `qkDone j` for use `u` before `y`; that poll
  observes the notification of the MMA lane's commit of use `u` (`Notify.Obj.observes`, reuse
  paths `qkReach`), which comes after `x` in the lane's program order (its commits at `x` are the
  uses among blocks `0 … d`, fewer than `u + 1`). So the commit tracks `x`, and `x` is done
  before `y`: `DoneBefore x y`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

noncomputable section
set_option maxRecDepth 4000

namespace TmRace

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem ru_lt {r d : Nat} (h : r ≤ d) : r / 2 + 1 ≤ ringUses 2 (r % 2) (d + 1) := by
  unfold ringUses; omega

private theorem ru_le {r d : Nat} (h : d < r) : ringUses 2 (r % 2) (d + 1) ≤ r / 2 := by
  unfold ringUses; omega

private theorem ru_self (r : Nat) : ringUses 2 (r % 2) r = r / 2 := by
  unfold ringUses; omega

private theorem ru_succ (r : Nat) : ringUses 2 (r % 2) (r + 1) = r / 2 + 1 := by
  unfold ringUses; omega

/-- An arrival on an mbarrier of the rows is a release of CTA scope. -/
private theorem arrive_cta (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {w : EvId} {pc tx n : Nat} {l : Loc} {rel : Bool} {sc : MbarScope}
    (he : X.get w = some ⟨pc, .arrive l tx n rel sc⟩) : sc = .cta := by
  rcases mbar_kind hX hR he rfl with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hc, -⟩ |
    ⟨_, _, _, hc, -⟩
  · cases hc
  · cases hc
    rfl
  · cases hc
  · cases hc
  · cases hc

/-- An MMA with D below column 256 is the MMA lane's PV MMA. -/
theorem pv_on (hR : TmemRows P L X) (hX : Consistent L kernel Assumptions.all m X)
    {x : EvId} {pc b : Nat} {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hx : X.get x = some ⟨pc, .tc (.mma b s acc mask)⟩) (hb : b < 256) : MmaOn L x.1 pc := by
  rcases tc_role hR (V5.Frame.lt_of_get hX hx) hx rfl with ⟨-, hW⟩ | ⟨hat, hM⟩ | ⟨_, _, _, hc⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, -, -, h, -⟩ |
      ⟨_, _, k, -, hpc, h, -⟩
    · cases h
    · cases h
    · cases h
    · cases h
      omega
    · refine ⟨hat, ?_⟩
      simp only [TmemRow.pvPc] at hpc
      split at hpc <;> omega
  · cases hc

/-- A `tcgen05.st` is warpgroup 0's. -/
private theorem st_at (hR : TmemRows P L X) (hX : Consistent L kernel Assumptions.all m X)
    {y : EvId} {pc a : Nat} {vals : List Value} {sh : TcShape}
    (hy : X.get y = some ⟨pc, .tc (.st a vals sh)⟩) : Wg0At L y.1 pc := by
  rcases tc_role hR (V5.Frame.lt_of_get hX hy) hy rfl with ⟨hat, -⟩ | ⟨-, hM⟩ | ⟨_, _, _, hc⟩
  · exact hat
  · rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, -, -, h, -⟩ |
      ⟨_, _, _, -, -, h, -⟩ <;> cases h
  · cases hc

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **The arrival first, any event before it**: a lane `h` of warpgroup 0 with `r / 2` earlier
arrivals on `soReady (r % 2)` has an arrival of that use, and every event of the lane up to the
arrival is before an event of the MMA lane after its poll of that slot for use `r / 2`. -/
theorem soReady_after' {g i h r : Nat} (hh : h < L.threads) (hw : MbarRow.warp L h < 4)
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hi : i < (X.tr g).length)
    (hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.soReady (slot2 r))) ((X.tr g).take i)) :
    ∃ ia pca, X.get (h, ia) = some ⟨pca, .arrive (mbarLoc L (h / L.block) (.soReady (slot2 r)))
        0 1 true .cta⟩ ∧
      arrivals (mbarLoc L (h / L.block) (.soReady (slot2 r))) ((X.tr h).take ia) = r / 2 ∧
      (∀ q, q ≤ r / 2 → ∀ j, arrivals (mbarLoc L (h / L.block) (.soReady (slot2 r)))
        ((X.tr h).take j) = q → j ≤ ia ∨ q < r / 2) ∧
      ∀ e, e ≤ ia → baseCausality L X (h, e) (g, i) := by
  obtain ⟨b, hbq⟩ := wg0_lane hp (pc := 103) ⟨hw, by omega, by omega⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = h / L.block := ⟨_, rfl⟩
  rw [← hcd] at hbq hg hc hpol
  subst hg
  have hn := Poll.nth_lt hpol
  have hlt : r / 2 < okPolls (mbarLoc L c (.soReady (slot2 r))) (X.tr (mmaLane L X c)) := by
    have h2 := Poll.okPolls_mono (mbarLoc L c (.soReady (slot2 r))) (X.tr (mmaLane L X c)) hi.le
    rw [List.take_length] at h2
    omega
  obtain ⟨hS, hub⟩ := (scoreSlot hp hX hFw hR hI hB c (slot2 r)).empty_observes hX
    (a := 0) (u := r / 2) hlt b
  have hS' : (b, r / 2) ∈ Unit.S X (mbarLoc L c (.soReady (slot2 r))) (wg0Lane L c) := hS
  obtain ⟨pcn, p, acq, sc, hget, -⟩ := Poll.nth_spec hlt
  have hub' : MBarrier.UpdateBeforeWait (X.objects (mbarLoc L c (.soReady (slot2 r))))
      (.thread (Unit.it X (mbarLoc L c (.soReady (slot2 r))) (wg0Lane L c) (b, r / 2).1
        (b, r / 2).2))
      (.thread (mmaLane L X c, Poll.nth X (mbarLoc L c (.soReady (slot2 r))) (mmaLane L X c)
        (r / 2))) := hub
  obtain ⟨ia, pca, sca, hga, hca, hobs⟩ :=
    (soReady_obj hp hX hFw hR hI hB c (slot2 r)).wait_obs hS' hget hub'
  dsimp only at hga hca hobs
  rw [← hbq] at hga hca hobs
  obtain ⟨rfl, rfl⟩ := mbarWait_cta hX hR hget
  obtain rfl := arrive_cta hX hR hga
  have hg' : mmaLane L X c < L.threads := V5.Frame.lt_of_get hX hget
  have hsc : ScopesMeet L .cta h .cta (mmaLane L X c) :=
    ⟨⟨hh, hg', by rw [hc, hcd]⟩, hg', hh, by rw [hc, hcd]⟩
  have hga' := hga
  rw [hcd] at hga' hca
  exact ⟨ia, pca, hga', hca, fun q hq j hj => by
      by_cases hqr : q < r / 2
      · exact .inr hqr
      · obtain rfl : q = r / 2 := by omega
        exact .inl (MbarRing.arrival_index_ge hga' (by simp [arrivesOn, sourceArrive]) hca hj.le),
    fun e he => Staging.baseCausality_of_handoff ⟨0, 1, pca, hga⟩ hobs hsc ⟨rfl, he⟩
      ⟨rfl, hn, hi⟩⟩

/-- **The arrival first, any event before it**: `soReady_after'` without the arrival's count. -/
theorem soReady_after {g i h r : Nat} (hh : h < L.threads) (hw : MbarRow.warp L h < 4)
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hi : i < (X.tr g).length)
    (hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.soReady (slot2 r))) ((X.tr g).take i)) :
    ∃ ia pca, X.get (h, ia) = some ⟨pca, .arrive (mbarLoc L (h / L.block) (.soReady (slot2 r)))
        0 1 true .cta⟩ ∧
      (∀ q, q ≤ r / 2 → ∀ j, arrivals (mbarLoc L (h / L.block) (.soReady (slot2 r)))
        ((X.tr h).take j) = q → j ≤ ia ∨ q < r / 2) ∧
      ∀ e, e ≤ ia → baseCausality L X (h, e) (g, i) := by
  obtain ⟨ia, pca, hga, -, hq, hbc⟩ := soReady_after' hp hX hFw hR hI hB hh hw hg hc hi hpol
  exact ⟨ia, pca, hga, hq, hbc⟩

/-- **The store first**: a store of lane `h` with `r / 2` earlier arrivals on `soReady (r % 2)`
is done before an event of the MMA lane after its poll of that slot for use `r / 2`. -/
theorem store_first {g i h k r pc a : Nat} {vals : List Value} {sh : TcShape}
    (hy : X.get (h, k) = some ⟨pc, .tc (.st a vals sh)⟩) (hat : Wg0At L h pc)
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hi : i < (X.tr g).length)
    (hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.soReady (slot2 r))) ((X.tr g).take i))
    (harr : arrivals (mbarLoc L (h / L.block) (.soReady (slot2 r))) ((X.tr h).take k) =
      r / 2) :
    TcMma.StoreDoneBefore L X (h, k) (g, i) := by
  have hh : h < L.threads := V5.Frame.lt_of_get hX hy
  obtain ⟨ia, pca, hga, hq, hbc⟩ := soReady_after hp hX hFw hR hI hB hh hat.1 hg hc hi hpol
  have hki : k ≤ ia := by
    rcases hq _ le_rfl k harr with h1 | h1
    · exact h1
    · omega
  have hki' : k < ia := by
    rcases Nat.lt_or_eq_of_le hki with h1 | rfl
    · exact h1
    · rw [hy] at hga
      cases hga
  obtain ⟨pcw, hw⟩ := wg0_stWait hp hX hFw hy hat hga (fun _ h => by cases h) hki'
  exact ⟨⟨a, vals, sh, pc, hy⟩, .inl ⟨(h, k + 1), ⟨pcw, hw⟩, rfl, Nat.lt_succ_self k,
    .inl (hbc (k + 1) hki')⟩⟩

/-- **The MMA first, observed**: an MMA of the MMA lane with at most `r / 2` earlier commits to
`qkDone (r % 2)` has its completion observed by an acquire wait of a warpgroup-0 lane `h` that is
before an event `(h, k)` after the lane's poll of that slot for use `r / 2`. -/
theorem mma_first_obs {g i h k r pc b : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hx : X.get (g, i) = some ⟨pc, .tc (.mma b s acc mask)⟩)
    (hh : h < L.threads) (hw : MbarRow.warp L h < 4) (hkl : k < (X.tr h).length)
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hcm : ((X.tr g).take i).countP
      (V5.Domain.commitsTo (mbarLoc L (h / L.block) (.qkDone (slot2 r)))) ≤ r / 2)
    (hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.qkDone (slot2 r))) ((X.tr h).take k)) :
    ∃ j < k, ∃ ws, AsyncCopy.AsyncObserved X (g, i) .mmaDone (h, j) true ws ∧
      ScopesMeet L .cluster g ws h ∧ baseCausality L X (h, j) (h, k) := by
  obtain ⟨b', hbq⟩ := wg0_lane hp (pc := 103) ⟨hw, by omega, by omega⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = h / L.block := ⟨_, rfl⟩
  rw [← hcd] at hbq hg hc hcm hpol
  subst hg
  obtain ⟨j, pcp, p, acq, sc, hjk, hget, hq⟩ := UnitHandoff.exists_poll hpol
  have O := qkDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c (slot2 r)
  rw [hbq] at hget hq
  obtain ⟨ic, pcc, sp, rank, hcom, hmb, htg, hcnt, hrank, hobs⟩ :=
    O.observes hX (u := r / 2) (qkReach hp hX hFw hR hI hB c (slot2 r) b') hget hq
  rw [← hbq] at hget hobs
  obtain ⟨rfl, rfl⟩ := mbarWait_cta hX hR hget
  have hlt : i < ic := by
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with h1 | rfl
    · have e1 := V5.Core.countP_take_succ
        (p := V5.Domain.commitsTo (mbarLoc L c (.qkDone (slot2 r))))
        hcom (by simp [V5.Domain.commitsTo, hmb])
      have e2 := V5.Core.countP_take_mono (V5.Domain.commitsTo (mbarLoc L c (.qkDone (slot2 r))))
        (X.tr (mmaLane L X c)) (show ic + 1 ≤ i by omega)
      omega
    · rw [hx] at hcom
      cases hcom
  have hg' : mmaLane L X c < L.threads := V5.Frame.lt_of_get hX hx
  have hsc : ScopesMeet L .cluster (mmaLane L X c) .cta h :=
    ⟨⟨hg', hh, by rw [hc, hcd]⟩, hh, hg', by rw [hc, hcd]⟩
  exact ⟨j, hjk, .cta, ⟨_, _, ⟨(mmaLane L X c, ic), sp, rank, rfl,
    ⟨rfl, hlt, .inl ⟨b, s, acc, mask, pc, hx⟩, sp, pcc, hcom⟩, ⟨pcc, hcom⟩, htg, hrank⟩, hobs⟩,
    hsc, .single (.inl (po_of_source_not_access rfl hjk hkl (by rw [hget]; rfl)))⟩

/-- **The MMA first**: an MMA of the MMA lane with at most `r / 2` earlier commits to
`qkDone (r % 2)` is done before an event of a warpgroup-0 lane after its poll of that slot for
use `r / 2`. -/
theorem mma_first {g i h k r pc pc' b a : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {vals : List Value} {sh : TcShape}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma b s acc mask)⟩)
    (hy : X.get (h, k) = some ⟨pc', .tc (.st a vals sh)⟩) (hat : Wg0At L h pc')
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hcm : ((X.tr g).take i).countP
      (V5.Domain.commitsTo (mbarLoc L (h / L.block) (.qkDone (slot2 r)))) ≤ r / 2)
    (hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.qkDone (slot2 r))) ((X.tr h).take k)) :
    TcMma.DoneBefore L X (g, i) (h, k) := by
  obtain ⟨j, -, ws, ho, hs, hb⟩ := mma_first_obs hp hX hFw hR hI hB hx (V5.Frame.lt_of_get hX hy)
    hat.1 (List.getElem?_eq_some_iff.mp hy).1 hg hc hcm hpol
  exact .inl ⟨(h, j), ws, ho, hs, hb⟩

/-- **The PV/rescale order with the blocks**: a PV MMA `x` (block `d`, its polls of `soReady` are
the uses among blocks `0 … d`) and a store `y` of warpgroup 0 of one CTA (block `r`) are ordered:
the store is done before the MMA when `r ≤ d`, the MMA is done before the store when `d < r`. -/
theorem pvStore_blk (hT : TmemRows P L X) {x y : EvId} {pc pc' b a : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} {vals : List Value}
    (hx : X.get x = some ⟨pc, .tc (.mma b s acc mask)⟩) (hb : b < 256)
    (hy : X.get y = some ⟨pc', .tc (.st a vals .s32x32b)⟩) (hc : x.1 / L.block = y.1 / L.block) :
    ∃ d r, (∀ j : Fin 2, okPolls (mbarLoc L (x.1 / L.block) (.soReady j)) ((X.tr x.1).take x.2) =
        ringUses 2 j (d + 1)) ∧
      (∀ j : Fin 2, okPolls (mbarLoc L (y.1 / L.block) (.qkDone j)) ((X.tr y.1).take y.2) =
        ringUses 2 j (r + 1)) ∧
      ((r ≤ d ∧ TcMma.StoreDoneBefore L X y x) ∨ (d < r ∧ TcMma.DoneBefore L X x y)) := by
  obtain ⟨g, i⟩ := x
  obtain ⟨h, k⟩ := y
  dsimp only at hc ⊢
  have hon := pv_on hT hX hx hb
  have hat := st_at hT hX hy
  have hg : g = mmaLane L X (h / L.block) := by
    rw [← hc]
    exact laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
  obtain ⟨d, hd⟩ := mma_pvBlock hp hX hFw hx hon.1 hb
  obtain ⟨r, hr⟩ := wg0_stBlock hp hX hFw hy hat
  obtain ⟨hdP, hdC⟩ := hd (slot2 r)
  obtain ⟨hrP, hrA⟩ := hr (slot2 r)
  have hdall : ∀ j : Fin 2, okPolls (mbarLoc L (g / L.block) (.soReady j)) ((X.tr g).take i) =
      ringUses 2 j (d + 1) := fun j => (hd j).1
  rw [hc] at hdP hdC
  have hs : ((slot2 r : Fin 2) : Nat) = r % 2 := rfl
  rw [hs] at hdP hdC hrP hrA
  refine ⟨d, r, hdall, fun j => (hr j).1, ?_⟩
  by_cases hrd : r ≤ d
  · exact .inl ⟨hrd, store_first hp hX hFw hR hI hB hy hat hg hc
      (List.getElem?_eq_some_iff.mp hx).1 (by rw [hdP]; exact ru_lt hrd)
      (by rw [hrA]; exact ru_self r)⟩
  · exact .inr ⟨by omega, mma_first hp hX hFw hR hI hB hx hy hat hg hc
      (by rw [hdC]; exact ru_le (by omega)) (by rw [hrP, ru_succ])⟩

/-- **The PV/rescale order**: a PV MMA and a store of warpgroup 0 of one CTA are ordered. -/
theorem pvStore_order (hT : TmemRows P L X) : PvStoreOrder L X := by
  intro x y pc pc' b s acc mask a vals hx hb hy hc
  obtain ⟨d, r, -, -, h1 | h1⟩ := pvStore_blk hp hX hFw hR hI hB hT hx hb hy hc
  · exact .inr h1.2
  · exact .inl h1.2

end

end TmRace

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

end

section

section

section
-- domain: consistent
public section

/-! # The accesses of a dequantized tile, by kind

Every access covering a byte of the dequantized tile `r` of CTA `c` is one of six kinds
(`dq_classify`, from `access_dequant` and `async_dequant`): a dequant lane's chunk store, a staging
store of warpgroup 0 (tile 1), an MMA operand read, a copy's source read (tile 0), a query tensor
load's write (tile 0), an output tensor store's read (tile 1). The index `w` says whether the
access writes. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The six kinds of access to the bytes of a dequantized tile.** -/
inductive DqRef (L : Launch) (X : Execution) (c : Nat) (r : Fin 2) (l : Loc) :
    AccessRef → Bool → Prop
  | dq {h k pcw : Nat} {ac : Acc} {bs : List Byte} :
      X.get (h, k) = some ⟨pcw, .wr ac bs⟩ → DequantAt L h pcw → ac.Covers l → h / L.block = c →
      DqRef L X c r l (.thread (h, k)) true
  | stage {y i pc : Nat} {a : Acc} {bs : List Byte} :
      X.get (y, i) = some ⟨pc, .wr a bs⟩ → Wg0At L y pc → r = 1 → MemRow.Wg0Stage L y pc a →
      a.Covers l → y / L.block = c → DqRef L X c r l (.thread (y, i)) true
  | mma {g j pc bb : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat} {isB : Bool}
      {idx : Nat} :
      X.get (g, j) = some ⟨pc, .tc (.mma bb sp acc mask)⟩ → MmaAt L g pc →
      X.MmaFootprint (g, j) isB idx l → g / L.block = c →
      DqRef L X c r l (.async (g, j) (.mmaRead isB idx)) false
  | cp {g j pc idx : Nat} {cs : TcCopy.Spec} :
      r = 0 → X.get (g, j) = some ⟨pc, .tc (.cp cs)⟩ → MmaAt L g pc →
      X.MmaFootprint (g, j) false idx l → g / L.block = c →
      DqRef L X c r l (.async (g, j) (.mmaRead false idx)) false
  | tload {g i pc al x y j : Nat} {s : TensorCopy.Spec} :
      r = 0 → X.get (g, i) = some ⟨pc, .tensorIssue al s⟩ → MmaAt L g pc →
      TensorCopy.writeLoc s x y j = some l → g / L.block = c →
      DqRef L X c r l (.async (g, i) (.write (.load x y j))) true
  | tstore {g i pc addr x y j : Nat} {s : TensorStore.Spec} :
      r = 1 → X.get (g, i) = some ⟨pc, .tensorStore addr s⟩ → Wg0At L g pc →
      TensorStore.readLoc s x y j = some l → g / L.block = c →
      DqRef L X c r l (.async (g, i) (.read (.store x y j))) false

/-- A copy's footprint is a copy's (not an MMA operand B). -/
private theorem cp_isB {i : EvId} {pc idx : Nat} {cs : TcCopy.Spec} {isB : Bool} {l : Loc}
    (hC : X.get i = some ⟨pc, .tc (.cp cs)⟩) (hf : X.MmaFootprint i isB idx l) : isB = false := by
  rcases hf with ⟨d, s, acc, mk, ⟨pc', hm⟩, -⟩ | ⟨c', k, cta, -, hB, -⟩
  · rw [hC] at hm
    cases hm
  · exact hB

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **An access covering a byte of the dequantized tile `r` of CTA `c` is of one of six kinds.** -/
theorem dq_classify {e : AccessRef} {a : Acc} {w : Bool} {c : Nat} {r : Fin 2} {l : Loc}
    (hI : X.Intent e a w) (hc : a.Covers l) (hl : MemRow.LocIn L c (.dequant r) l) :
    DqRef L X c r l e w := by
  cases e with
  | thread i =>
    obtain ⟨g, k⟩ := i
    have hgc : g / L.block = c := (access_below hp hX hFw hI hc hl.1).1.symm.trans hl.2.1
    obtain ⟨hw, pc, bs, hget, hcls⟩ := access_dequant hp hX hFw hI hc (by rw [hgc]; exact hl)
    subst hw
    rcases hcls with ⟨hat, hr, hst⟩ | hat
    · exact .stage hget hat hr hst hc hgc
    · exact .dq hget hat hc hgc
  | async i p =>
    obtain ⟨g, k⟩ := i
    have hgc : g / L.block = c := (async_below hp hX hFw hI hc hl.1).1.symm.trans hl.2.1
    rcases async_dequant hp hX hFw hI hc (by rw [hgc]; exact hl) with
      ⟨hw, pc, bb, sp, acc, mask, isB, idx, hget, hat, hpp, hf⟩ |
      ⟨hw, hr, pc, cs, isB, idx, hget, hat, hpp, hf⟩ |
      ⟨hw, hr, x, y, j, pc, s, addr, hget, hat, hpp, hrl⟩ |
      ⟨hw, hr, x, y, j, pc, s, addr, hget, hat, hpp, hrl⟩
    · subst hw hpp
      exact .mma hget hat hf hgc
    · subst hw hpp
      obtain rfl := cp_isB hget hf
      exact .cp hr hget hat hf hgc
    · subst hw hpp
      exact .tload hr hget hat hrl hgc
    · subst hw hpp
      exact .tstore hr hget hat hrl hgc

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # A dequant lane's chunk store and an MMA's read of the tile

A dequant lane's chunk store `W` into tile `b` (use `u` of the slot: `u + 1` polls of `svDone b`,
`u` arrivals on `dequantReady b`, `dequant_wrUse`) and the asynchronous read of a QK or PV MMA of
the CTA's MMA lane of the same tile (use `u'`: `u' + 1` polls of `dequantReady b`, `u'` commits to
`svDone b`, `mma_dqUse`) are ordered:

* `u ≤ u'` (`dq_before`): the lane's proxy fence before its arrival of use `u` on `dequantReady b`
  (`dequant_readyFence`) follows `W`, and the MMA lane's poll of use `u` before the MMA observes
  the arrival (`dequantReady_observes`): `Publish` (`ProxyBefore W A`);
* `u' < u` (`dq_after`): the lane's poll of `svDone b` for use `u - 1` before `W` observes the
  notification of the commit `u - 1`, after the MMA in the MMA lane's program order (it has
  `u' ≤ u - 1` earlier commits), so the MMA is done before `W`
  (`completed_mma_source_before_store`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow PTX.AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- An arrival on an mbarrier of the rows is a release of CTA scope. -/
private theorem arrive_cta' (hX : Consistent L kernel Assumptions.all m X) (hR : MbarRows P L X)
    {w : EvId} {pc tx n : Nat} {l : Loc} {rel : Bool} {sc : MbarScope}
    (he : X.get w = some ⟨pc, .arrive l tx n rel sc⟩) : sc = .cta := by
  rcases mbar_kind hX hR he rfl with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨_, hc, -⟩ |
    ⟨_, _, _, hc, -⟩
  · cases hc
  · cases hc
    rfl
  · cases hc
  · cases hc
  · cases hc

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **The write first**: a dequant lane's chunk store of use `u` is ordered before an MMA's read of
use `u' ≥ u`. -/
theorem dq_before {c k i u pcw pc bb idx : Nat} {a : Fin 128} {s : Fin 2} {ac : Acc}
    {bs : List Byte} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat} {isB : Bool}
    {l : Loc} (hW : X.get (deqLane L c a, k) = some ⟨pcw, .wr ac bs⟩)
    (hWa : arrivals (mbarLoc L c (.dequantReady s)) ((X.tr (deqLane L c a)).take k) = u)
    (hx : X.get (mmaLane L X c, i) = some ⟨pc, .tc (.mma bb sp acc mask)⟩)
    (hpol : u + 1 ≤ okPolls (mbarLoc L c (.dequantReady s)) ((X.tr (mmaLane L X c)).take i))
    (hf : X.MmaFootprint (mmaLane L X c, i) isB idx l) (hls : l.space = .shared)
    (hlc : l.cta = c) (hmc : mmaLane L X c / L.block = c) :
    modelCausality L X l (.thread (deqLane L c a, k))
      (.async (mmaLane L X c, i) (.mmaRead isB idx)) := by
  have hh : deqLane L c a < L.threads := V5.Frame.lt_of_get hX hW
  have hg' : mmaLane L X c < L.threads := V5.Frame.lt_of_get hX hx
  have hil : i < (X.tr (mmaLane L X c)).length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨jw, pcp, p, acq, sc, hjw, hget, hq⟩ := UnitHandoff.exists_poll hpol
  obtain ⟨-, hall⟩ := dequantReady_observes hp hX hFw hR hI hB hN hget
  obtain ⟨ia, pca, sca, hga, hca, hobs⟩ := hall a
  rw [hq] at hca
  obtain ⟨rfl, rfl⟩ := mbarWait_cta hX hR hget
  obtain rfl := arrive_cta' hX hR hga
  have hki : k ≤ ia := arrival_index_ge hga (by simp [arrivesOn, sourceArrive]) hca hWa.le
  obtain ⟨jf, hia, hfence⟩ := dequant_readyFence hp hX hFw (deqLane_warp hp c a) hga
  obtain ⟨pcf, hfg⟩ := hfence
  have hkjf : k < jf := by
    have hn1 : k ≠ ia := fun h1 => by
      rw [h1, hga] at hW
      cases hW
    have hn2 : k ≠ jf := fun h1 => by
      rw [h1, hfg] at hW
      cases hW
    omega
  have hflen : jf < (X.tr (deqLane L c a)).length := (List.getElem?_eq_some_iff.mp hfg).1
  have hsc : ScopesMeet L .cta (deqLane L c a) .cta (mmaLane L X c) :=
    ⟨⟨hh, hg', by rw [deqLane_cta hp c a, hmc]⟩, hg', hh,
      by rw [deqLane_cta hp c a, hmc]⟩
  have hpub : Staging.Publish L X (deqLane L c a, k) (deqLane L c a, jf) (deqLane L c a, ia)
      (mmaLane L X c, jw) (mmaLane L X c, i) (mbarLoc L c (.dequantReady s)) :=
    ⟨⟨pcf, hfg⟩, hh, .single (.inl ⟨rfl, hkjf, hflen, fun hs => by
      have h1 := hs.1
      rw [hfg] at h1
      simp [Event.acc] at h1⟩), ⟨.cta, ⟨0, 1, pca, hga⟩, .cta, hobs, hsc⟩, ⟨rfl, by omega⟩,
      ⟨rfl, hjw, hil⟩, ⟨hh, hg', by rw [deqLane_cta hp c a, hmc]⟩⟩
  exact hpub.modelCausality hls (by rw [hlc, deqLane_cta hp c a])
    ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, hf⟩, Acc.covers_at (k := 0) (show 0 < 1 by decide)⟩

/-- **The MMA first**: an MMA of the MMA lane with at most `u` earlier commits to `svDone s` has
its completion observed by the poll of a dequant lane with `u + 1` earlier ones, before the lane's
later events. -/
theorem dq_first_obs {c k i u pcw pc bb : Nat} {a : Fin 128} {s : Fin 2} {ac : Acc}
    {bs : List Byte} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (hW : X.get (deqLane L c a, k) = some ⟨pcw, .wr ac bs⟩)
    (hx : X.get (mmaLane L X c, i) = some ⟨pc, .tc (.mma bb sp acc mask)⟩)
    (hmc : mmaLane L X c / L.block = c)
    (hcm : ((X.tr (mmaLane L X c)).take i).countP
      (V5.Domain.commitsTo (mbarLoc L c (.svDone s))) ≤ u)
    (hpol : u + 2 ≤ okPolls (mbarLoc L c (.svDone s)) ((X.tr (deqLane L c a)).take k)) :
    ∃ j < k, ∃ ws, AsyncObserved X (mmaLane L X c, i) .mmaDone (deqLane L c a, j) true ws ∧
      ScopesMeet L .cluster (mmaLane L X c) ws (deqLane L c a) ∧
      baseCausality L X (deqLane L c a, j) (deqLane L c a, k) := by
  have hh : deqLane L c a < L.threads := V5.Frame.lt_of_get hX hW
  have hkl : k < (X.tr (deqLane L c a)).length := (List.getElem?_eq_some_iff.mp hW).1
  obtain ⟨j, pcp, p, acq, sc, hjk, hget, hq⟩ := UnitHandoff.exists_poll (c := u + 1) hpol
  obtain ⟨ic, pcc, sp', rank, hcom, hmb, htg, hcnt, hrank, hobs⟩ :=
    svDone_observes hp hX hFw hR hI hB hN hget hq
  obtain ⟨rfl, rfl⟩ := mbarWait_cta hX hR hget
  have hlt : i < ic := by
    by_contra hle
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with h1 | rfl
    · have e1 := V5.Core.countP_take_succ (p := V5.Domain.commitsTo (mbarLoc L c (.svDone s))) hcom
        (by simp [V5.Domain.commitsTo, hmb])
      have e2 := V5.Core.countP_take_mono (V5.Domain.commitsTo (mbarLoc L c (.svDone s)))
        (X.tr (mmaLane L X c)) (show ic + 1 ≤ i by omega)
      omega
    · rw [hx] at hcom
      cases hcom
  have hg' : mmaLane L X c < L.threads := V5.Frame.lt_of_get hX hx
  have hsc : ScopesMeet L .cluster (mmaLane L X c) .cta (deqLane L c a) :=
    ⟨⟨hg', hh, by rw [hmc, deqLane_cta hp c a]⟩, hh, hg', by rw [hmc, deqLane_cta hp c a]⟩
  exact ⟨j, hjk, .cta, ⟨_, _, ⟨(mmaLane L X c, ic), sp', rank, rfl,
    ⟨rfl, hlt, .inl ⟨bb, sp, acc, mask, pc, hx⟩, sp', pcc, hcom⟩, ⟨pcc, hcom⟩, htg, hrank⟩, hobs⟩,
    hsc, .single (.inl (po_of_source_not_access rfl hjk hkl (by rw [hget]; rfl)))⟩

/-- **The write after**: a dequant lane's chunk store of use `v` is after an MMA's read of use
`u' < v` finished. -/
theorem dq_after {c k i v pcw pc bb idx : Nat} {a : Fin 128} {s : Fin 2} {ac : Acc}
    {bs : List Byte} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat} {isB : Bool}
    {l : Loc} (hW : X.get (deqLane L c a, k) = some ⟨pcw, .wr ac bs⟩)
    (hWp : okPolls (mbarLoc L c (.svDone s)) ((X.tr (deqLane L c a)).take k) = v + 1)
    (hx : X.get (mmaLane L X c, i) = some ⟨pc, .tc (.mma bb sp acc mask)⟩)
    (hmc : mmaLane L X c / L.block = c)
    (hcm : ((X.tr (mmaLane L X c)).take i).countP
      (V5.Domain.commitsTo (mbarLoc L c (.svDone s))) < v)
    (hf : X.MmaFootprint (mmaLane L X c, i) isB idx l) (hls : l.space = .shared)
    (hwr : X.Writes (deqLane L c a, k) ac bs) (hcov : ac.Covers l) :
    ByteCausality L X l (.async (mmaLane L X c, i) (.mmaRead isB idx))
      (.thread (deqLane L c a, k)) := by
  obtain ⟨j, hjk, ws, hobs, hsc, hbase⟩ := dq_first_obs hp hX hFw hR hI hB hN hW hx hmc
    (s := s) (u := v - 1) (by omega) (by omega)
  exact completed_mma_source_before_store (f := (deqLane L c a, k)) ⟨pc, hx⟩ hf
    (.inr ⟨ws, hobs, hsc⟩) rfl hjk hbase hls hwr hcov

/-- **A dequant lane's chunk store and an MMA's read of the tile are ordered**: of one CTA, the
store of lane `h` and the QK or PV MMA read of the byte `l` of the dequantized tile `b0`. -/
theorem dq_mma {h k g i pcw pc bb idx : Nat} {ac : Acc} {bs : List Byte} {sp : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} {isB : Bool} {l : Loc} {b0 : Fin 2}
    (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩) (hat : MbarRow.DequantAt L h pcw)
    (hcov : ac.Covers l) (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb sp acc mask)⟩)
    (hatm : MbarRow.MmaAt L g pc) (hf : X.MmaFootprint (g, i) isB idx l)
    (hlg : MemRow.LocIn L (g / L.block) (.dequant b0) l) :
    ByteCausality L X l (.thread (h, k)) (.async (g, i) (.mmaRead isB idx)) ∨
      ByteCausality L X l (.async (g, i) (.mmaRead isB idx)) (.thread (h, k)) := by
  obtain ⟨bw, r, s', u, hws, hpol, harr, -⟩ := dequant_wrUse hp hX hFw hW hat
  have hlt := MemRow.dqChunk_lt (i := h % 128) (Nat.mod_lt _ (by decide)) r.isLt s'.isLt
  have hlw : MemRow.LocIn L (h / L.block) (.dequant bw) l :=
    (MemRow.wsAcc_in hws (Nat.le_add_right _ _) (by simp only [Region.size]; omega)).locIn hcov
  obtain ⟨hcc, hb⟩ := locIn_eq hlw hlg
  obtain rfl : bw = b0 := by injection hb
  obtain ⟨a, ha⟩ := deq_lane hp hat
  obtain ⟨hpcm, u', hpm, hcmm⟩ := mma_dqUse hp hX hFw hx hatm hf hlg
  have hon : MmaOn L g pc := ⟨hatm, hpcm⟩
  have hg : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
  generalize hcd : h / L.block = c at *
  subst ha
  rw [← hcc] at hg
  subst hg
  obtain ⟨hls, hlcm, -, -⟩ := id hlg
  have hmc : mmaLane L X c / L.block = c := hcc.symm
  rw [hmc] at hpm hcmm
  have hlc : l.cta = c := by rw [hlcm, hmc]
  rcases le_or_gt u u' with hle | hlt
  · exact .inl (.direct (dq_before hp hX hFw hR hI hB hN hW harr hx (by omega) hf hls hlc hmc))
  · exact .inr (dq_after hp hX hFw hR hI hB hN hW hpol hx hmc (by omega) hf hls ⟨pcw, hW⟩ hcov)

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # Every tile byte a dequant store writes is read by an MMA of its use

A dequant lane's chunk store `W` of use `u` into tile `b` of its CTA (block `2 u + b`) writes
bytes of the tile; every byte is read by a QK MMA of the same block (`mma_qkCover`), which has
`u + 1` polls of `dequantReady b`, so `W` is ordered before that read (`dq_before`).
The MMA exists once a PV commit to `svDone` of a block at or after `2 u + b` does (the lane's
block count bounds the block of `W`, `dequant_wrUse`): `dq_mmaCover`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **A dequant store is ordered before the QK MMA that reads its byte**: for a PV commit to
`svDone s0` of the MMA lane of CTA `c` with `n` earlier commits to it, at the CTA's last block
(`blocksOf ≤ 2 n + s0 + 1`), a chunk store of a lane of the CTA covering `l` is before a QK MMA of
the lane that reads `l`, which is before the commit. -/
theorem dq_mmaCover {c h k ic pcw pc0 : Nat} {s0 : Fin 2} {ac : Acc} {bs : List Byte}
    {sp : TcCommit.Spec} {l : Loc}
    (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩) (hat : MbarRow.DequantAt L h pcw)
    (hcov : ac.Covers l) (hhc : h / L.block = c) (hmc : mmaLane L X c / L.block = c)
    (hi : X.get (mmaLane L X c, ic) = some ⟨pc0, .tc (.commit sp)⟩)
    (hm : sp.mbar = mbarLoc L c (.svDone s0))
    (hlast : blocksOf P L c ≤ 2 * ((X.tr (mmaLane L X c)).take ic).countP
      (V5.Domain.commitsTo (mbarLoc L c (.svDone s0))) + s0.val + 1) :
    ∃ j < ic, ∃ pc bb idx sp' acc mask,
      X.get (mmaLane L X c, j) = some ⟨pc, .tc (.mma bb sp' acc mask)⟩ ∧
      MbarRow.MmaAt L (mmaLane L X c) pc ∧ 1853 < pc ∧
      X.MmaFootprint (mmaLane L X c, j) true idx l ∧
      modelCausality L X l (.thread (h, k)) (.async (mmaLane L X c, j) (.mmaRead true idx)) := by
  obtain ⟨bw, r, s', u, hws, hpol, harr, hub⟩ := dequant_wrUse hp hX hFw hW hat
  have hlt := MemRow.dqChunk_lt (i := h % 128) (Nat.mod_lt _ (by decide)) r.isLt s'.isLt
  have hsi : MemRow.SharedIn L (h / L.block) (.dequant bw) ac :=
    MemRow.wsAcc_in hws (Nat.le_add_right _ _) (by simp only [Region.size]; omega)
  have hlw : MemRow.LocIn L c (.dequant bw) l := by
    rw [← hhc]
    exact hsi.locIn hcov
  obtain ⟨a, ha⟩ := deq_lane hp hat
  rw [hhc] at ha hpol harr hub
  subst ha
  obtain ⟨hls, hlcm, -, -⟩ := id hlw
  have hmc' : (mmaLane L X c) / L.block = c := hmc
  have hb' : bw.val = (2 * u + bw.val) % 2 := by have := bw.isLt; omega
  have hcm : 2 * u + bw.val ≤ 2 * ((X.tr (mmaLane L X c)).take ic).countP
      (V5.Domain.commitsTo (mbarLoc L c (.svDone s0))) + s0.val := by
    simp only [ringUses] at hub
    omega
  obtain ⟨j, hj, pc', bb, idx, sp', acc, mask, hx, hatm, h1853, hfp, hpoll, -⟩ :=
    mma_qkCover hp hX hFw (y := mmaLane L X c) (c := c) hi hm hcm hb' (by rw [hmc']; exact hlw)
  rw [hmc'] at hpoll
  refine ⟨j, hj, pc', bb, idx, sp', acc, mask, hx, hatm, h1853, hfp, ?_⟩
  refine dq_before hp hX hFw hR hI hB hN hW harr hx ?_ hfp hls ?_ hmc'
  · rw [hpoll]
    simp only [V5.ringUses]
    omega
  · rw [hlcm]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # Two dequant lanes' chunk stores

Two chunk stores of dequant lanes covering one byte are of one lane (`dqChunk_inj`: the lane's
chunk is a function of its index, the row and the step; the chunks are 16-aligned and below the
tile's size), so they are ordered by that lane's program order (`same_thread`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The place of a covered byte**: a byte a dequant lane's chunk store covers lies in the
store's chunk, `dequant b`'s chunk `dqChunk i r s` of the lane `i`. -/
theorem dq_cover {h k pcw : Nat} {ac : Acc} {bs : List Byte} {l : Loc}
    (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩) (hat : MbarRow.DequantAt L h pcw)
    (hc : ac.Covers l) :
    ∃ (b : Fin 2) (r : Fin 4) (s : Fin 8), l.cta = h / L.block ∧
      L.sharedBase + 65536 * b.val + MemRow.dqChunk (h % 128) r s ≤ l.addr ∧
      l.addr < L.sharedBase + 65536 * b.val + MemRow.dqChunk (h % 128) r s + 16 := by
  obtain ⟨b, r, s, -, hws, -, -⟩ := dequant_wrUse hp hX hFw hW hat
  obtain ⟨hl, hs⟩ := hws
  obtain ⟨-, hcta, hlo, hhi⟩ := hc
  rw [hl] at hcta hlo hhi
  rw [hs] at hhi
  simp only [wsLoc, Region.lo] at hcta hlo hhi
  exact ⟨b, r, s, hcta, by omega, by omega⟩

/-- **Two chunk stores covering one byte are of one lane.** -/
theorem dq_same_lane {h k h' k' pcw pcw' : Nat} {ac ac' : Acc} {bs bs' : List Byte} {l : Loc}
    (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩) (hat : MbarRow.DequantAt L h pcw)
    (hW' : X.get (h', k') = some ⟨pcw', .wr ac' bs'⟩) (hat' : MbarRow.DequantAt L h' pcw')
    (hc : ac.Covers l) (hc' : ac'.Covers l) : h = h' := by
  obtain ⟨b, r, s, hcta, hlo, hhi⟩ := dq_cover hp hX hFw hW hat hc
  obtain ⟨b', r', s', hcta', hlo', hhi'⟩ := dq_cover hp hX hFw hW' hat' hc'
  have hi := MemRow.dqChunk_lt (i := h % 128) (Nat.mod_lt _ (by decide)) r.isLt s.isLt
  have hi' := MemRow.dqChunk_lt (i := h' % 128) (Nat.mod_lt _ (by decide)) r'.isLt s'.isLt
  have ha := MemRow.dqChunk_al (i := h % 128) (r := r) (s := s) (Nat.mod_lt _ (by decide))
  have ha' := MemRow.dqChunk_al (i := h' % 128) (r := r') (s := s') (Nat.mod_lt _ (by decide))
  have hb := b.isLt
  have hb' := b'.isLt
  have hbb : b.val = b'.val := by
    have : MemRow.dqChunk (h % 128) r s + 16 ≤ 65536 := hi
    omega
  have hq : MemRow.dqChunk (h % 128) r s = MemRow.dqChunk (h' % 128) r' s' := by omega
  obtain ⟨h1, -, -⟩ := MemRow.dqChunk_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    r.isLt r'.isLt hq
  obtain ⟨a, ha⟩ := deq_lane hp hat
  obtain ⟨a', ha'⟩ := deq_lane hp hat'
  have hb384 := hp.block
  simp only [deqLane, hb384] at ha ha'
  rw [hb384] at hcta hcta'
  have := a.isLt
  have := a'.isLt
  omega

/-- **Two chunk stores of dequant lanes are ordered**: of one lane, by program order. -/
theorem dq_ww {h k h' k' pcw pcw' : Nat} {ac ac' : Acc} {bs bs' : List Byte} {l : Loc}
    (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩) (hat : MbarRow.DequantAt L h pcw)
    (hW' : X.get (h', k') = some ⟨pcw', .wr ac' bs'⟩) (hat' : MbarRow.DequantAt L h' pcw')
    (hc : ac.Covers l) (hc' : ac'.Covers l) (hne : (h, k) ≠ (h', k')) :
    ByteCausality L X l (.thread (h, k)) (.thread (h', k')) ∨
      ByteCausality L X l (.thread (h', k')) (.thread (h, k)) := by
  obtain rfl := dq_same_lane hp hX hFw hW hat hW' hat' hc hc'
  exact same_thread (we := true) (wf := true) (Or.inr (Or.inl ⟨bs, ⟨pcw, hW⟩, rfl⟩))
    (Or.inr (Or.inl ⟨bs', ⟨pcw', hW'⟩, rfl⟩)) (fun hk => hne (by rw [hk])) ⟨l, hc, hc'⟩ l

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The epilogue's stores follow the MMAs and the dequant stores of their tile

A staging store, and the tensor store reading the staging tiles, of a lane of warpgroup 0 follow
that lane's successful poll of `svDone` at pc 1184 (`wg0_stage_poll`, `wg0_store_poll`), which
observes the completion of every MMA and copy of the CTA (`svDone_done`) and carries the order of
the writes before an MMA's operand read to the later accesses of the polling lane
(`ByteCausality.commitOperand`, the observed operand handoff). So:

* an MMA operand read of a byte is before a staging store of it (`mma_stage`);
* a dequant lane's chunk store of a byte is before a staging store (`dq_stage`) and the tensor
  store (`dq_store`) of it: the store is before a QK MMA reading the byte (`dq_mmaCover`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR

/-- **A commit to `svDone` of CTA `c` is the CTA's MMA lane's.** -/
theorem svCommit_lane {y i pc c : Nat} {s : Fin 2} {sp : TcCommit.Spec}
    (he : X.get (y, i) = some ⟨pc, .tc (.commit sp)⟩) (hm : sp.mbar = mbarLoc L c (.svDone s)) :
    y / L.block = c ∧ y = mmaLane L X c := by
  have hub : ∀ f, (⟨pc, .tc (.commit sp)⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  rcases score_use hR ⟨s, .inr (.inr rfl)⟩ (V5.Frame.lt_of_get hX he) he
      (mma_commitHit hp hX he hm) with ⟨n, hk⟩ | ⟨hc, ⟨hat, ⟨-, hk⟩ | ⟨⟨_, hf⟩, -⟩⟩ |
      ⟨hw, ⟨⟨_, hf⟩, -⟩ | ⟨⟨_, hf⟩, -⟩ | ⟨-, q, ok, hk⟩⟩ | ⟨-, -, ok, hk⟩⟩
  · cases hk
  · have hy := laneOn_eq (mmaOne hp hX hFw) he hub hat
    rw [hc] at hy
    exact ⟨hc, hy⟩
  all_goals first | cases hf | cases hk

end

/-- **The polling lane meets the MMA lane**: a lane of the CTA and the MMA lane of the CTA meet at
cluster scope. -/
private theorem meets {c y : Nat} (hyc : y / L.block = c) (hmc : mmaLane L X c / L.block = c)
    (hy : y < L.threads) (hg : mmaLane L X c < L.threads) :
    ScopesMeet L .cluster (mmaLane L X c) .cta y :=
  ⟨⟨hg, hy, by rw [hmc, hyc]⟩, hy, hg, by rw [hmc, hyc]⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **The poll at pc 1184 gives the MMA lane of its CTA** and its last commit, after which the
earlier writes to an MMA's operand byte are before the later accesses of the polling lane. -/
private theorem dq_epi {h k c y jw p pcw : Nat} {ac : Acc} {bs : List Byte} {l : Loc}
    {dst : AsyncCopy.Ref} (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩)
    (hat : DequantAt L h pcw) (hcov : ac.Covers l) (hls : l.space = .shared)
    (hhc : h / L.block = c) (hy : warp L y < 4)
    (hpoll : X.get (y, jw) = some ⟨1184, .wait (mbarLoc L c
      (.svDone (slot2 (blocksOf P L c - 1)))) p true true .cta⟩)
    (hpo : po X (y, jw) dst.issuer) (hd : ∃ a, X.MemTouches dst a ∧ a.Covers l) :
    ByteCausality L X l (.thread (h, k)) dst := by
  obtain ⟨-, ic, pci, spi, rank, hgc, hmi, -, hci, -⟩ :=
    svDone_last hp hX hFw hR hI hB hN hy hpoll
  obtain ⟨hmc, -⟩ := svCommit_lane hp hX hFw hR hgc hmi
  have hpos := blocksOf_pos hp c
  have hlast : blocksOf P L c ≤ 2 * ((X.tr (mmaLane L X c)).take ic).countP
      (V5.Domain.commitsTo (mbarLoc L c (.svDone (slot2 (blocksOf P L c - 1))))) +
      (slot2 (blocksOf P L c - 1)).val + 1 := by
    rw [hci]
    simp only [slot2]
    omega
  obtain ⟨j, -, pc, bb, idx, sp', acc, mask, hx, hatm, h1853, hfp, hmodel⟩ :=
    dq_mmaCover hp hX hFw hR hI hB hN hW hat hcov hhc hmc hgc hmi hlast
  obtain ⟨hobs, -⟩ := svDone_done hp hX hFw hR hI hB hN hy hmc hpoll hx hatm h1853
    (.inl ⟨bb, sp', acc, mask, rfl⟩)
  have hyc := (wg0_svPoll hp hX hFw hpoll).1
  have hfp0 := hfp
  rcases hfp with ⟨d, s, accum, mk, hiss, hbl⟩ | ⟨cc, kk, cta, ⟨pcc, hcp⟩, -⟩
  · obtain ⟨l', b, hr⟩ := observed_mmaRead hX hiss hbl hobs
    exact .commitOperand hls ⟨ac, (show X.MemWrites (.thread (h, k)) ac bs from
      .inl ⟨pcw, hW⟩).intent, hcov⟩ (.inl ⟨d, s, accum, mk, hiss⟩)
      ⟨b, hfp0, hr.2⟩ (.direct hmodel)
      ⟨.cta, hobs, meets hyc hmc (V5.Frame.lt_of_get hX hpoll)
        (V5.Frame.lt_of_get hX hx)⟩ hpo hd
  · rw [hx] at hcp
    cases hcp

/-- **A dequant lane's chunk store is before a staging store of its byte** (of the CTA). -/
theorem dq_stage {h k y i pcw pcS : Nat} {ac aS : Acc} {bs bsS : List Byte} {l : Loc}
    (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩) (hat : DequantAt L h pcw)
    (hcov : ac.Covers l) (hls : l.space = .shared) (hhc : h / L.block = y / L.block)
    (hS : X.get (y, i) = some ⟨pcS, .wr aS bsS⟩) (hatS : Wg0At L y pcS)
    (hst : MemRow.Wg0Stage L y pcS aS) (hcovS : aS.Covers l) :
    ByteCausality L X l (.thread (h, k)) (.thread (y, i)) := by
  obtain ⟨jw, p, hj, hpoll⟩ := wg0_stage_poll hp hX hFw hatS.1 hS hst
  have hkl : i < (X.tr y).length := (List.getElem?_eq_some_iff.mp hS).1
  exact dq_epi hp hX hFw hR hI hB hN hW hat hcov hls hhc hatS.1 hpoll
    (po_of_source_not_access rfl hj hkl (by rw [hpoll]; rfl))
    ⟨aS, .inl ⟨true, (show X.MemWrites (.thread (y, i)) aS bsS from .inl ⟨pcS, hS⟩).intent⟩,
      hcovS⟩

/-- **A dequant lane's chunk store is before the tensor store reading its byte** (of the CTA);
`hd` says the tensor store's read covers the byte. -/
theorem dq_store {h k g i pcw pcT addr : Nat} {ac : Acc} {bs : List Byte} {l : Loc}
    {s : TensorStore.Spec} {x y j : Nat} (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩)
    (hat : DequantAt L h pcw) (hcov : ac.Covers l) (hls : l.space = .shared)
    (hhc : h / L.block = g / L.block) (hT : X.get (g, i) = some ⟨pcT, .tensorStore addr s⟩)
    (hatT : Wg0At L g pcT) (hrl : TensorStore.readLoc s x y j = some l)
    (hd : ∃ a, X.MemTouches (.async (g, i) (.read (.store x y j))) a ∧ a.Covers l) :
    ByteCausality L X l (.thread (h, k)) (.async (g, i) (.read (.store x y j))) := by
  obtain ⟨c0, hc4, hpc0, -⟩ := wg0_store_read hp hX hFw hT hatT rfl hrl
  obtain ⟨jw, p, hj, hpoll⟩ := wg0_store_poll hp hX hFw hatT.1 hT ⟨c0, hc4, hpc0⟩
  have hkl : i < (X.tr g).length := (List.getElem?_eq_some_iff.mp hT).1
  exact dq_epi hp hX hFw hR hI hB hN hW hat hcov hls hhc hatT.1 hpoll
    (po_of_source_not_access rfl hj hkl (by rw [hpoll]; rfl)) hd

/-- **An MMA's operand read of a byte is before a staging store of it** (of the CTA): the MMA is
done at the storing lane's poll of `svDone`. -/
theorem mma_stage {g j y i pcm pcS bb : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {isB : Bool} {idx : Nat} {aS : Acc} {bsS : List Byte} {l : Loc}
    {b0 : Fin 2} (hx : X.get (g, j) = some ⟨pcm, .tc (.mma bb sp acc mask)⟩)
    (hatm : MmaAt L g pcm) (hf : X.MmaFootprint (g, j) isB idx l)
    (hlg : MemRow.LocIn L (g / L.block) (.dequant b0) l) (hyc : y / L.block = g / L.block)
    (hS : X.get (y, i) = some ⟨pcS, .wr aS bsS⟩) (hatS : Wg0At L y pcS)
    (hst : MemRow.Wg0Stage L y pcS aS) (hcovS : aS.Covers l) :
    ByteCausality L X l (.async (g, j) (.mmaRead isB idx)) (.thread (y, i)) := by
  obtain ⟨jw, p, hj, hpoll⟩ := wg0_stage_poll hp hX hFw hatS.1 hS hst
  obtain ⟨h1853, -⟩ := mma_dqUse hp hX hFw hx hatm hf hlg
  have hg : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) ⟨hatm, h1853⟩
  obtain ⟨-, ic, pci, spi, rank, hgc, hmi, -⟩ := svDone_last hp hX hFw hR hI hB hN hatS.1 hpoll
  obtain ⟨hmc, -⟩ := svCommit_lane hp hX hFw hR hgc hmi
  rw [← hyc] at hg
  subst hg
  obtain ⟨hobs, -⟩ := svDone_done hp hX hFw hR hI hB hN hatS.1 hmc hpoll hx hatm h1853
    (.inl ⟨bb, sp, acc, mask, rfl⟩)
  have hkl : i < (X.tr y).length := (List.getElem?_eq_some_iff.mp hS).1
  have hls := hlg.1
  have hf0 := hf
  rcases hf with ⟨d, s, accum, mk, hiss, hbl⟩ | ⟨cc, kk, cta, ⟨pcc, hcp⟩, -⟩
  · exact completed_mma_source_before_store (f := (y, i)) hiss hf0
      (.inr ⟨.cta, hobs, meets rfl hmc (V5.Frame.lt_of_get hX hpoll) (V5.Frame.lt_of_get hX hx)⟩)
      rfl hj (.single (.inl (po_of_source_not_access rfl hj hkl (by rw [hpoll]; rfl)))) hls
      ⟨pcS, hS⟩ hcovS
  · rw [hx] at hcp
    cases hcp

end

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # A staging store is before the tensor store that reads its byte

The output publication (`out_pub_stage`) gives, for a byte of an output tensor store's source
box, a staging store made by a thread of warpgroup 0 that is ordered before the read. Any staging
store of warpgroup 0 covering that byte is that store (`wg0_stage_once`), so it is before the
read (`stage_store_order`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A staging store covering a byte of a tensor store's source is before the store's read.** -/
theorem stage_store_order (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : BarRows P L X) (hO : OutRows P L X)
    {g k gS kS pcT pcS addr x y j : Nat} {s : TensorStore.Spec} {ac : Acc} {bs : List Byte}
    {l : Loc} (hT : X.get (g, k) = some ⟨pcT, .tensorStore addr s⟩)
    (hrl : TensorStore.readLoc s x y j = some l)
    (hS : X.get (gS, kS) = some ⟨pcS, .wr ac bs⟩) (hatS : MbarRow.Wg0At L gS pcS)
    (hst : MemRow.Wg0Stage L gS pcS ac) (hcov : ac.Covers l)
    (hl : MemRow.LocIn L (g / L.block) (.dequant 1) l) :
    ByteCausality L X l (.thread (gS, kS)) (.async (g, k) (.read (.store x y j))) := by
  unfold TensorStore.readLoc at hrl
  obtain ⟨slot, hslot, rfl⟩ := Option.map_eq_some_iff.mp hrl
  have hxyj : slot.1.val = x ∧ slot.2.1.val = y ∧ slot.2.2.val = j := by
    unfold TensorTransfer.slotAt at hslot
    split_ifs at hslot
    simp only [Option.some.injEq] at hslot
    subst hslot
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := hxyj
  obtain ⟨yw, iw, b, bs', hwr, hw4, hc, hb⟩ := out_pub_stage hp hX hR hO ⟨pcT, hT⟩ slot
  have hacc : X.Access (yw, iw) b true := Or.inr (Or.inl ⟨bs', hwr, rfl⟩)
  obtain ⟨hls, -, hlo, hhi⟩ := hl
  have hcta := (access_below hp hX hFw hacc hc hls).1
  obtain ⟨-, pcw, bsw, hget, hcls⟩ := access_dequant hp hX hFw hacc hc
    ⟨hls, hcta, hlo, hhi⟩
  rcases hcls with ⟨hatw, -, hstw⟩ | hdq
  · obtain ⟨rfl, rfl⟩ := wg0_stage_once hp hX hFw hatw.1 hatS.1 hget hS hstw hst hc hcov
    exact hb
  · have := hdq.1
    omega

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # The dequantized tiles are ordered

Two conflicting accesses of a byte of a dequantized tile are of two of the six kinds of
`dq_classify`, one of them a write (a dequant lane's chunk store, a staging store, a query load's
write). Each pair of kinds is ordered by the lemma of its protocol:

* chunk store with chunk store: one lane's program order (`dq_ww`); with an MMA read: the poll
  of `dequantReady`, or of `svDone` (`dq_mma`); with the copy or the query load: the query tile's
  (`q_cp_dq`, `q_tload_dq`);
* staging store with an MMA read, a chunk store, the tensor store: the poll of `svDone` at pc 1184
  (`mma_stage`, `dq_stage`, `dq_store`), the publication of barrier 9 (`stage_store_order`);
  two staging stores of a byte are one (`wg0_stage_once`);
* query load with the copy and the MMA reads: its `qTma` poll (`q_tload_after`); two loads of a
  byte are one (`q_tload_ww`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The asynchronous read footprint of an MMA or copy covers its byte. -/
private theorem fp_cov {i : EvId} {isB : Bool} {idx : Nat} {l : Loc}
    (hf : X.MmaFootprint i isB idx l) : AsyncCovers X i (.mmaRead isB idx) l :=
  ⟨{ loc := l, size := 1 }, false, ⟨rfl, rfl, hf⟩, Acc.covers_at (k := 0) (show 0 < 1 by decide)⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **A query load is before an MMA read or a copy read of the lane's CTA after the lane's `qTma`
poll** (the MMA or copy `g2`, `i2`, at a pc after the election). -/
private theorem tload_after {g iT pcT al x yy j g2 i2 : Nat} {s : TensorCopy.Spec} {aT : Acc}
    {q : AsyncCopy.Part} {l : Loc} {e2 : Event}
    (hT : X.get (g, iT) = some ⟨pcT, .tensorIssue al s⟩) (hatT : MmaAt L g pcT)
    (hiT : X.Intent (.async (g, iT) (.write (.load x yy j))) aT true) (hcvT : aT.Covers l)
    (he2 : X.get (g2, i2) = some e2) (hon : MmaOn L g2 e2.pc)
    (hq : okPolls (mbarLoc L (g2 / L.block) .qTma) ((X.tr g2).take i2) = 1)
    (hc2 : AsyncCovers X (g2, i2) q l) (hcg : g / L.block = g2 / L.block)
    (hu2 : ∀ f, e2.kind ≠ .ub f) :
    ByteCausality L X l (.async (g, iT) (.write (.load x yy j))) (.async (g2, i2) q) := by
  obtain ⟨hpc, -⟩ := mma_qLoad_range hp hX hFw hatT.1 hT
  have e1 : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hT (fun _ h => by cases h) ⟨hatT, hpc⟩
  have e2 : g2 = mmaLane L X (g2 / L.block) := laneOn_eq (mmaOne hp hX hFw) he2 hu2 hon
  obtain rfl : g = g2 := by rw [e1, e2, hcg]
  exact .direct (q_tload_after hp hX hFw hR hI hB hT hatT he2 hq ⟨aT, true, hiT, hcvT⟩ hc2)

variable (hN : DequantInputs L X) (hBar : BarRows P L X) (hO : OutRows P L X)
include hN hBar hO

/-- **A write of a dequantized tile's byte and another access of it are ordered.** -/
private theorem writer_pair {e f : AsyncCopy.Ref} {a b : Acc} {wf : Bool} {c : Nat} {r : Fin 2}
    {l : Loc} (hne : e ≠ f) (hIe : X.Intent e a true) (ha : a.Covers l)
    (hIf : X.Intent f b wf) (hb : b.Covers l) (hl : MemRow.LocIn L c (.dequant r) l)
    (ce : DqRef L X c r l e true) (cf : DqRef L X c r l f wf) :
    ByteCausality L X l e f ∨ ByteCausality L X l f e := by
  have hls := hl.1
  cases ce with
  | dq hW1 hat1 hcov1 hc1 =>
    cases cf with
    | dq hW2 hat2 hcov2 hc2 =>
      exact dq_ww hp hX hFw hW1 hat1 hW2 hat2 hcov1 hcov2 (fun hh => hne (by rw [hh]))
    | stage hS hatS hr hst hcovS hc2 =>
      exact .inl (dq_stage hp hX hFw hR hI hB hN hW1 hat1 hcov1 hls (hc1.trans hc2.symm)
        hS hatS hst hcovS)
    | mma hx hatm hf hc2 =>
      exact dq_mma hp hX hFw hR hI hB hN hW1 hat1 hcov1 hx hatm hf (by rw [hc2]; exact hl)
    | cp hr hC hatC hf hc2 =>
      exact .inr (.direct (q_cp_dq hp hX hFw hR hI hB hC hatC hf hls hW1 hat1 hcov1
        (hc1.trans hc2.symm)))
    | tload hr hT hatT hrl hc2 =>
      subst hr
      exact .inr (q_tload_dq hp hX hFw hR hI hB hT hatT hIf hb (by rw [hc2]; exact hl) hW1 hat1
        hcov1 (hc1.trans hc2.symm))
    | tstore hr hT hatT hrl hc2 =>
      exact .inl (dq_store hp hX hFw hR hI hB hN hW1 hat1 hcov1 hls (hc1.trans hc2.symm) hT
        hatT hrl ⟨b, .inl ⟨false, hIf⟩, hb⟩)
  | stage hS1 hatS1 hr1 hst1 hcov1 hc1 =>
    cases cf with
    | dq hW2 hat2 hcov2 hc2 =>
      exact .inr (dq_stage hp hX hFw hR hI hB hN hW2 hat2 hcov2 hls (hc2.trans hc1.symm)
        hS1 hatS1 hst1 hcov1)
    | stage hS2 hatS2 hr2 hst2 hcov2 hc2 =>
      obtain ⟨rfl, rfl⟩ := wg0_stage_once hp hX hFw hatS1.1 hatS2.1 hS1 hS2 hst1 hst2 hcov1
        hcov2
      exact absurd rfl hne
    | mma hx hatm hf hc2 =>
      exact .inr (mma_stage hp hX hFw hR hI hB hN hx hatm hf (by rw [hc2]; exact hl)
        (hc1.trans hc2.symm) hS1 hatS1 hst1 hcov1)
    | cp hr2 hC hatC hf hc2 => exact absurd (hr1.symm.trans hr2) (by decide)
    | tload hr2 hT hatT hrl hc2 => exact absurd (hr1.symm.trans hr2) (by decide)
    | tstore hr2 hT hatT hrl hc2 =>
      subst hr2
      exact .inl (stage_store_order hp hX hFw hBar hO hT hrl hS1 hatS1 hst1 hcov1
        (by rw [hc2]; exact hl))
  | tload hr1 hT1 hatT1 hrl1 hc1 =>
    cases cf with
    | dq hW2 hat2 hcov2 hc2 =>
      subst hr1
      exact .inl (q_tload_dq hp hX hFw hR hI hB hT1 hatT1 hIe ha (by rw [hc1]; exact hl) hW2 hat2
        hcov2 (hc2.trans hc1.symm))
    | stage hS2 hatS2 hr2 hst2 hcov2 hc2 => exact absurd (hr1.symm.trans hr2) (by decide)
    | mma hx hatm hf hc2 =>
      have h1853 := (mma_dqUse hp hX hFw hx hatm hf (h0 := r) (by rw [hc2]; exact hl)).1
      exact .inl (tload_after hp hX hFw hR hI hB hT1 hatT1 hIe ha hx ⟨hatm, h1853⟩
        (mma_mma_qWait hp hX hFw hx hatm) (fp_cov hf) (hc1.trans hc2.symm)
        (fun _ hh => by cases hh))
    | cp hr2 hC hatC hf hc2 =>
      exact .inl (tload_after hp hX hFw hR hI hB hT1 hatT1 hIe ha hC
        ⟨hatC, mma_cp_on hp hX hFw hC hatC⟩ (mma_cp_qWait hp hX hFw hC hatC) (fp_cov hf)
        (hc1.trans hc2.symm) (fun _ hh => by cases hh))
    | tload hr2 hT2 hatT2 hrl2 hc2 =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := q_tload_ww hp hX hFw hT1 hatT1 hrl1 hT2 hatT2 hrl2
        (hc1.trans hc2.symm)
      exact absurd rfl hne
    | tstore hr2 hT hatT hrl hc2 => exact absurd (hr1.symm.trans hr2) (by decide)

/-- **The dequantized tiles are ordered**: conflicting accesses of a byte of a dequantized tile of
any CTA are ordered (the dequant lanes' chunk stores, warpgroup 0's staging stores, the MMA lane's
operand reads, the query load and the output tensor stores). -/
theorem dequant_ordered (r : Fin 2) : RegionOrdered L X (.dequant r) := by
  rintro e f a b l ⟨hne, we, wf, hIe, hIf, hw, -⟩ ha hb ⟨c, hl⟩ -
  have ce := dq_classify hp hX hFw hIe ha hl
  have cf := dq_classify hp hX hFw hIf hb hl
  rcases hw with rfl | rfl
  · exact writer_pair hp hX hFw hR hI hB hN hBar hO hne hIe ha hIf hb hl ce cf
  · exact (writer_pair hp hX hFw hR hI hB hN hBar hO hne.symm hIf hb hIe ha hl cf ce).symm

end

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- domain: consistent
public section

/-! # A dequantized-tile byte an MMA reads has a covering write before the read

The QK and PV MMAs read the dequantized tile `b` of their CTA as B. A byte of the tile lies in the
chunk `(r, q)` of one dequant lane `a` (`dqCol` is a bijection of the 128 lanes onto the 16-byte
columns of 2048 bytes, `dqChunk_cover`). The MMA's poll of `dequantReady b` observes the arrival
of lane `a` of the use (`dequantReady_observes`), which follows the lane's chunk store `(r, q)` of
the use (`dequant_chunks`), so the store is before the MMA's read (`dq_before`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow PTX.AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The 128 lanes' columns are the 128 sixteen-byte columns of 2048 bytes. -/
private theorem dqCol_onto : ∀ c < 128, ∃ i < 128, MemRow.dqCol i = 16 * c := by
  decide +kernel

/-- **Every byte of a dequantized tile is in a chunk of a lane's.** -/
theorem dqChunk_cover {t : Nat} (ht : t < 65536) :
    ∃ i r s, i < 128 ∧ r < 4 ∧ s < 8 ∧ MemRow.dqChunk i r s ≤ t ∧
      t < MemRow.dqChunk i r s + 16 := by
  obtain ⟨i, hi, hc⟩ := dqCol_onto (t % 2048 / 16) (by omega)
  refine ⟨i, t % 8192 / 2048, t / 8192, hi, by omega, by omega, ?_, ?_⟩ <;>
    simp only [MemRow.dqChunk, hc] <;> omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **A byte of the dequantized tile an MMA reads has a covering write before the read**: a chunk
store of a dequant lane of the CTA. -/
theorem dq_visible {g i pc bb idx : Nat} {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {isB : Bool} {l : Loc} {b0 : Fin 2}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb sp acc mask)⟩) (hatm : MbarRow.MmaAt L g pc)
    (hf : X.MmaFootprint (g, i) isB idx l) (hl : MemRow.LocIn L (g / L.block) (.dequant b0) l) :
    ∃ w a bs, X.MemWrites w a bs ∧ a.Covers l ∧
      ByteCausality L X l w (.async (g, i) (.mmaRead isB idx)) := by
  obtain ⟨hpcm, u, hpm, -⟩ := mma_dqUse hp hX hFw hx hatm hf hl
  have hon : MmaOn L g pc := ⟨hatm, hpcm⟩
  have hg : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
  obtain ⟨hls, hlcm, hlo, hhi⟩ := id hl
  obtain ⟨i0, r0, q0, hi0, hr0, hq0, hc1, hc2⟩ := dqChunk_cover
    (t := l.addr - L.sharedBase - (Region.dequant b0).lo) (by
      simp only [Region.lo, Region.size] at hlo hhi ⊢
      omega)
  generalize hcd : g / L.block = c at *
  subst hg
  obtain ⟨jw, pcp, p, acq, sc, hjw, hget, hq⟩ := UnitHandoff.exists_poll
    (m := mbarLoc L c (.dequantReady b0)) (h := mmaLane L X c) (f := i) (c := u) hpm.ge
  obtain ⟨-, hall⟩ := dequantReady_observes hp hX hFw hR hI hB hN hget
  obtain ⟨ia, pca, sca, hga, hca, -⟩ := hall ⟨i0, hi0⟩
  obtain ⟨j, hj, pcw, ac, bs, hW, hat, hws, hcnt⟩ := dequant_chunks hp hX hFw
    (deqLane_warp hp c ⟨i0, hi0⟩) hga ⟨r0, hr0⟩ ⟨q0, hq0⟩
  have hlane : deqLane L c ⟨i0, hi0⟩ % 128 = i0 := by
    simp only [deqLane, hp.block]
    omega
  rw [deqLane_cta hp c ⟨i0, hi0⟩, hlane] at hws
  have hcov : ac.Covers l := by
    obtain ⟨hw1, hw2⟩ := hws
    rw [Acc.Covers, hw1, hw2]
    simp only [Loc.InRange, wsLoc, Region.lo, Region.size, MemRow.dqChunk] at hc1 hc2 hlo hhi ⊢
    refine ⟨hls, hlcm, ?_, ?_⟩ <;> omega
  refine ⟨.thread (deqLane L c ⟨i0, hi0⟩, j), ac, bs, Or.inl ⟨pcw, hW⟩, hcov, .direct ?_⟩
  refine dq_before hp hX hFw hR hI hB hN (s := b0) (u := u) hW ?_ hx ?_ hf hls hlcm hcd
  · rw [hcnt, hca, hq]
  · omega

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

end

section

public section

/-! # The bytes a query copy reads

Each of the 4096 source bytes of a copy of the MMA lane is a byte of the dequantized tile 0 of its
CTA (`copy_foot`), the byte of one of the lane's eight query tensor loads. The lane's poll of
`qTma` before the copy observes that load, which is notified (`q_tload_finished`) and so has
written the byte (zero fill, `memWrites_of_notified_zero`): it is the source. Every other write of
the byte is that load again (`q_tload_ww`) or a dequant lane's chunk store, after the copy's read
(`q_cp_dq`); the other kinds of `dq_classify` write tile 1 only (`cp_bytes`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **A query load covering a byte of the tile has its write in the model**: after the lane's
poll of `qTma`, the byte `l` of the tile (CTA `c`) is written by the load that has `a` earlier
loads to `qTma`, a notified load with a memory write of the byte. -/
theorem q_tload_write {c jw pcw p : Nat} {acq : Bool} {sc : MbarScope} {l : Loc}
    (hpoll : X.get (mmaLane L X c, jw) =
      some ⟨pcw, .wait (mbarLoc L c .qTma) p true acq sc⟩)
    (hw4 : warp L (mmaLane L X c) = 4) (hmc : mmaLane L X c / L.block = c)
    (hl : MemRow.LocIn L c (.dequant 0) l) :
    ∃ iT pc al x y j : Nat, ∃ s : TensorCopy.Spec, ∃ b,
      X.get (mmaLane L X c, iT) = some ⟨pc, .tensorIssue al s⟩ ∧
      TensorCopy.writeLoc s x y j = some l ∧
      X.MemWrites (.async (mmaLane L X c, iT) (.write (.load x y j)))
        { loc := l, size := 1 } [b] := by
  obtain ⟨hls, hlc, hlo, hhi⟩ := hl
  simp only [Region.lo, Region.size, Fin.val_zero, Nat.mul_zero, Nat.add_zero] at hlo hhi
  obtain ⟨-, -, -, hall⟩ := qTma_observes hp hX hFw hR hI hB (mmaOne hp hX hFw) (c := c)
    (by simpa only [loc, hmc] using mma_issues_le hp hX hFw hw4)
    (by simpa only [loc, hmc] using mma_arrivals_le hp hX hFw hw4 (mbarLoc L c .qTma)) hpoll
  obtain ⟨iT, pc, al, s, hget, -, hcnt, -⟩ := hall ⟨(l.addr - L.sharedBase) / 8192, by omega⟩
  obtain ⟨a', -, hcnt', honto⟩ := mma_qLoad_onto hp hX hFw hw4 hget
  have haa : a' = (l.addr - L.sharedBase) / 8192 := by
    simp only [loc, hmc] at hcnt hcnt'
    omega
  obtain ⟨x, y, j, hwl⟩ := honto hls (by rw [hlc, hmc]) (by omega) (by omega)
  have hpoll' : X.get (mmaLane L X c, jw) = some ⟨pcw, .wait
      (mbarLoc L (mmaLane L X c / L.block) .qTma) p true acq sc⟩ := by rw [hmc]; exact hpoll
  have hfin := q_tload_finished hp hX hFw hR hI hB (x := x) (yy := y) (j := j) hget
    (mma_qLoad_at hp hX hFw hw4 hget) hpoll'
  obtain ⟨o, ho, hn⟩ := tensor_notified_of_finished hfin
  obtain ⟨⟨addr, pc', hiss⟩, -, -⟩ := hX.tensor _ o ho
  rw [hget] at hiss
  obtain ⟨-, hk⟩ := Event.mk.inj (Option.some.inj hiss)
  obtain ⟨-, rfl⟩ := Kind.tensorIssue.inj hk
  obtain ⟨hz, hf⟩ := mma_qLoad_zero hp hX hFw hw4 hget
  obtain ⟨b, hb⟩ := memWrites_of_notified_zero hX ho hn (hwl) hz hf
  exact ⟨iT, pc, al, x, y, j, _, b, hget, hwl, hb⟩

/-- **A query copy's byte has its source write, and every other write of it is ordered with it**
(the byte half of `CpSourcesT`): the source is the byte's query tensor load; another write is that
load again, or a dequant lane's chunk store after the copy's read. -/
theorem cp_bytes_ordered {g iC : Nat} {c : TcCopy.Spec} (hi : X.CpIssue (g, iC) c)
    {k : Nat} (hk : k < c.ctas.length * c.shape.sourceBytes) :
    ∃ src : MmaSources.ByteSource X, X.MmaFootprint (g, iC) false k src.loc ∧
      modelCausality L X src.loc src.ref (.async (g, iC) (.mmaRead false k)) ∧
      (∃ b, src.bytes = [b] ∧ src.access = { loc := src.loc, size := 1 }) ∧
      ∀ w a bs, X.MemWrites w a bs → a.Covers src.loc →
        w = src.ref ∨ modelCausality L X src.loc w src.ref ∨
          modelCausality L X src.loc (.async (g, iC) (.mmaRead false k)) w := by
  obtain ⟨pc, hC⟩ := hi
  have hat : MmaAt L g pc := cp_mmaAt hp hX hFw hC
  obtain ⟨k16, hsh, hsrc, hct⟩ := mma_cp_spec hp hX hFw hC ⟨hat.2.1, hat.2.2⟩
  have hk4096 : k < 4096 := by
    have := hk
    simp only [hsh, hct, List.length_singleton, TcCpShape.sourceBytes, TcCpShape.rows,
      TcCpShape.rowBytes] at this
    omega
  obtain ⟨l, hbl⟩ := MmaFoot.copy_byteLoc (B := L.sharedBase) (k := k16.val) (cta := g / L.block)
    hk4096
  have hB128 := shared_base_128 hp (L := L)
  obtain ⟨hls, hlc, hlo, hhi⟩ := MmaFoot.copy_foot hB128 k16.isLt hbl
  have hloc : MemRow.LocIn L (g / L.block) (.dequant 0) l :=
    ⟨hls, hlc, by simp only [Region.lo]; omega, by simp only [Region.lo, Region.size]; omega⟩
  have hf : X.MmaFootprint (g, iC) false k l := by
    refine Or.inr ⟨c, 0, g / L.block, ⟨pc, hC⟩, rfl, by rw [hct]; rfl, ?_, ?_⟩
    · rw [hsh]
      simp only [TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]
      omega
    · rw [hsh, hsrc]
      simp only [TcCpShape.sourceBytes, TcCpShape.rows, TcCpShape.rowBytes]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hbl
  have hlane : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hC (fun _ h => by cases h) ⟨hat, mma_cp_on hp hX hFw hC hat⟩
  obtain ⟨jw, pcw, p, acq, sc, hjf, hpoll, -⟩ := UnitHandoff.exists_poll
    (m := mbarLoc L (g / L.block) .qTma) (h := g) (f := iC) (c := 0)
    (mma_cp_qWait hp hX hFw hC hat).ge
  have hw4 : warp L g = 4 := hat.1
  generalize hc : g / L.block = c' at *
  subst hlane
  obtain ⟨iT, pcT, al, x, y, j, s, b, hT, hwl, hW⟩ :=
    q_tload_write hp hX hFw hR hI hB hpoll hw4 hc hloc
  have hatT := mma_qLoad_at hp hX hFw hw4 hT
  have hpoll' : X.get (mmaLane L X c', jw) = some ⟨pcw, .wait
      (mbarLoc L (mmaLane L X c' / L.block) .qTma) p true acq sc⟩ := by rw [hc]; exact hpoll
  have hfin := q_tload_finished hp hX hFw hR hI hB (x := x) (yy := y) (j := j) hT hatT hpoll'
  have hlen : iC < (X.tr (mmaLane L X c')).length := (List.getElem?_eq_some_iff.mp hC).1
  have hbase : baseCausality L X (mmaLane L X c', jw) (mmaLane L X c', iC) :=
    .single (.inl (po_of_source_not_access rfl hjf hlen (by rw [hpoll]; rfl)))
  have hg := V5.Frame.lt_of_get hX hC
  have hcov : Acc.Covers { loc := l, size := 1 } l :=
    Acc.covers_at (k := 0) (show 0 < 1 by decide)
  refine ⟨⟨l, .async (mmaLane L X c', iT) (.write (.load x y j)), _, [b], hW,
    Acc.covers_at (k := 0) (show 0 < 1 by decide)⟩, hf, ⟨.inl ⟨hg, hg, rfl⟩, .direct
      ⟨⟨_, true, hW.intent, hcov⟩, ⟨_, false, ⟨rfl, rfl, hf⟩, hcov⟩, .inl ⟨_, hfin, hbase⟩⟩⟩,
    ⟨b, rfl, rfl⟩, ?_⟩
  intro w a bs hw hcov
  cases hcl : dq_classify hp hX hFw hw.intent hcov hloc with
  | dq hW' hat' hcov' hc' =>
    exact .inr (.inr (q_cp_dq hp hX hFw hR hI hB hC hat hf hls hW' hat' hcov' (hc'.trans hc.symm)))
  | stage _ _ hr _ _ _ => exact absurd hr (by decide)
  | tload _ hT' hatT' hrl hc' =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
      q_tload_ww hp hX hFw hT hatT hwl hT' hatT' hrl (hc.trans hc'.symm)
    exact .inl rfl

/-- **A query copy's byte has its source write, and every other write of it is ordered with it**
(the byte half of `CpSourcesT`). -/
theorem cp_bytes {g iC : Nat} {c : TcCopy.Spec} (hi : X.CpIssue (g, iC) c)
    {k : Nat} (hk : k < c.ctas.length * c.shape.sourceBytes) :
    ∃ src : MmaSources.ByteSource X, X.MmaFootprint (g, iC) false k src.loc ∧
      ∀ w a bs, X.MemWrites w a bs → a.Covers src.loc →
        w = src.ref ∨ modelCausality L X src.loc w src.ref ∨
          modelCausality L X src.loc (.async (g, iC) (.mmaRead false k)) w := by
  obtain ⟨src, hf, -, -, h⟩ := cp_bytes_ordered hp hX hFw hR hI hB hi hk
  exact ⟨src, hf, h⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section

/-! # The words of a done query copy are defined

The copy observed the bytes it reads once it started (`mmaOperands`). Each is the byte of the
query tensor load that wrote it: that load's write is ordered before the copy's read by the lane's
poll of `qTma` (`cp_bytes_ordered`), and every other write of the byte is ordered with it, so the
read has the written byte (`read_byte_of_ordered_reuse`). A copy without decompression
(`mma_cp_fmt`) leaves the four consecutive bytes of each word, so `TcCopy.cpWord` is `some`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **An operand byte of a started query copy is defined.** -/
theorem cp_operand_byte {g iC : Nat} {c : TcCopy.Spec} (hi : X.CpIssue (g, iC) c)
    {operands : MmaOperands} (hop : X.async.mmaOperands (g, iC) = some operands)
    {k : Nat} (hk : k < c.ctas.length * c.shape.sourceBytes) :
    ∃ b, operands.a[k]? = some (some b) := by
  obtain ⟨src, hf, hv, ⟨b, hb, hac⟩, hord⟩ := cp_bytes_ordered hp hX hFw hR hI hB hi hk
  have hlen : operands.a.length = c.ctas.length * c.shape.sourceBytes := by
    obtain ⟨-, ⟨hst, -⟩, -, -⟩ := hX.tma
    have hs : X.async.mmaStarted (g, iC) = true := by simp [Snapshot.mmaStarted, hop]
    obtain ⟨pc, hC⟩ := hi
    rcases hst _ hs with ⟨d, s, acc, mask, ops, ⟨pc', h'⟩, hop', -⟩ |
      ⟨c', ops, ⟨pc', h'⟩, hop', hl, -⟩ | ⟨s, ops, ⟨pc', h'⟩, hop', -⟩ <;>
      rw [hC] at h' <;> simp only [Option.some.injEq, Event.mk.injEq] at h'
    · obtain ⟨-, h⟩ := h'; cases h
    · obtain ⟨-, h⟩ := h'
      obtain rfl := Kind.tc.inj h |> TcKind.cp.inj
      rw [hop] at hop'
      obtain rfl := Option.some.inj hop'
      exact hl
    · obtain ⟨-, h⟩ := h'; cases h
  obtain ⟨o, ho⟩ : ∃ o, operands.a[k]? = some o := ⟨_, List.getElem?_eq_some_iff.2 ⟨by omega, rfl⟩⟩
  obtain ⟨l, ref, access, bytes, hw, hcv⟩ := src
  simp only at hb hac hf hv hord
  subst hb hac
  have hr : X.MemReads (.async (g, iC) (.mmaRead false k)) { loc := l, size := 1 } [o] :=
    ⟨o, ⟨hf, operands, hop, ho⟩, rfl, rfl⟩
  have := read_byte_of_ordered_reuse hX hr (k := 0) Nat.zero_lt_one hw
    (Acc.covers_at Nat.zero_lt_one) (by simpa [Loc.at] using hv)
    (fun w a bs hw' hc => by simpa [Loc.at] using hord w a bs hw' (by simpa [Loc.at] using hc))
  refine ⟨b, ?_⟩
  rw [ho]
  simpa [wbyte, Loc.at] using this

/-- **The words of every done copy are defined** (`TmRace.CpDefined`). -/
theorem cp_defined : TmRace.CpDefined X := by
  intro cp c cell hi hd ⟨c', cta, index, lane, hi', hcta, hidx, hlane, hcell⟩
  obtain ⟨g, iC⟩ := cp
  obtain ⟨pc, hC⟩ := hi
  obtain ⟨pc', hC'⟩ := hi'
  rw [hC] at hC'
  obtain rfl := TcKind.cp.inj (Kind.tc.inj (Event.mk.inj (Option.some.inj hC')).2)
  obtain ⟨-, ⟨-, hdone⟩, -, -⟩ := hX.tma
  have hs := hdone _ hd
  obtain ⟨operands, hop⟩ : ∃ operands, X.async.mmaOperands (g, iC) = some operands := by
    cases h : X.async.mmaOperands (g, iC) with
    | none => simp [Snapshot.mmaStarted, h] at hs
    | some o => exact ⟨o, rfl⟩
  have hat : MmaAt L g pc := cp_mmaAt hp hX hFw hC
  obtain ⟨-, hsh, -, hct⟩ := mma_cp_spec hp hX hFw hC ⟨hat.2.1, hat.2.2⟩
  have hfmt := mma_cp_fmt hp hX hFw hC ⟨hat.2.1, hat.2.2⟩
  have hcl : c.ctas.length = 1 := by rw [hct]; rfl
  have hrb : c.shape.rowBytes = 32 := by rw [hsh]; rfl
  have hrw : c.shape.rows = 128 := by rw [hsh]; rfl
  have hsb : c.shape.sourceBytes = 4096 := by
    simp only [TcCpShape.sourceBytes, hrb, hrw]
  have hk0 : ∀ {k}, c.ctas[k]? = some cta → k = 0 := by
    intro k h
    rw [hct] at h
    cases k with
    | zero => rfl
    | succ k => simp at h
  have hb : ∀ t, t < 4 → ∃ b, operands.a[index / 32 * 32 + 4 * (index % 32 / 4) + t]? =
      some (some b) := by
    intro t ht
    refine cp_operand_byte hp hX hFw hR hI hB ⟨pc, hC⟩ hop ?_
    rw [hcl, hsb]
    rw [hsb] at hidx
    omega
  obtain ⟨b0, h0⟩ := hb 0 (by decide)
  obtain ⟨b1, h1⟩ := hb 1 (by decide)
  obtain ⟨b2, h2⟩ := hb 2 (by decide)
  obtain ⟨b3, h3⟩ := hb 3 (by decide)
  obtain ⟨v, hv⟩ : ∃ v, TcCopy.cpWord c (operands.a.drop (0 * c.shape.sourceBytes))
      (index / 32) (index % 32 / 4) = some v := by
    rw [Nat.add_zero] at h0
    simp [TcCopy.cpWord, hfmt, TcCopy.word, hrb, h0, h1, h2, h3]
  refine ⟨v, c, 0, cta, operands, index / 32, index % 32 / 4, lane, ⟨pc, hC⟩, ?_, hop,
    ?_, ?_, ?_, ?_, hv⟩
  · rw [hct] at hcta ⊢
    simp only [List.mem_singleton] at hcta
    simp [hcta]
  · rw [hrw]; omega
  · rw [hrb]; omega
  · rw [hrb] at hlane; exact hlane
  · rw [hcell, hrb]
    simp only [TcCopy.cell]
    rw [hrb]
    congr 1
    omega

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

end

section

section

-- domain: consistent
public section

/-! # A Tensor Memory load is ordered with every write of its cells

A load `e` of warpgroup 0 and a write `w` of one of its cells are ordered (`ld_ordered`): the
write is before the load, or the load's `tcgen05.wait::ld` (or its pipelined pair with a later
store of its thread) is before the write. By the column class of the cell (`writer_cases`):

* an MMA `x` of the MMA lane, a QK MMA of block `d` (`mma_qkMmaBlock`) or a PV MMA of block `d`
  (`mma_pvBlock`), against a load of block `r` of the loop (`wg0_ldPlace`; the lane's polls of
  `qkDone` and arrivals on `soReady` by the block): the lane's commits to `qkDone (r % 2)`
  and polls of `soReady (r % 2)` before `x` are the uses before a block `t` (`d` for a QK MMA,
  `d + 1` for a PV MMA). For `t ≤ r` the commit of use `r / 2` comes after `x` and the load's poll
  of `qkDone` observes it: `x` is done before the load (`mma_first_obs`). For `r < t` the load's
  `wait::ld` is before the lane's arrival of use `r / 2` on `soReady (r % 2)`, which the MMA lane's
  poll before `x` observes (`soReady_after`): the wait is before `x`;
* the same for an output load of the epilogue, every MMA of which is done before the load, after
  the lane's poll of `svDone` (`done_after_svPoll`);
* a store of warpgroup 0 to the cell is of the loading thread (its lane), so before or after the
  load in the thread's program order: a store pipelined to the load, or the load pipelined to
  the store. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

noncomputable section
set_option maxRecDepth 4000

namespace TmRace

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The uses of a slot before a block `t ≤ r` are at most those before block `r`. -/
private theorem ru_before {r t : Nat} (h : t ≤ r) : ringUses 2 (r % 2) t ≤ r / 2 := by
  unfold ringUses; omega

/-- The uses of a slot before a block `r < t` are at least those up to block `r`. -/
private theorem ru_after {r t : Nat} (h : r < t) : r / 2 + 1 ≤ ringUses 2 (r % 2) t := by
  unfold ringUses; omega

/-- The uses of the slot of block `r` before block `r`. -/
private theorem ru_own (r : Nat) : ringUses 2 (r % 2) r = r / 2 := by
  unfold ringUses; omega

/-- The uses of the slot of block `r` up to block `r`. -/
private theorem ru_own' (r : Nat) : ringUses 2 (r % 2) (r + 1) = r / 2 + 1 := by
  unfold ringUses; omega

/-- **A store of warpgroup 0 and a load of its thread are ordered**: the store is pipelined to a
later load, a load to a later store. -/
theorem ld_st_order {h k y pc a pc' a' : Nat} {vals vals' : List Value} {sh sh' : TcShape}
    (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩)
    (hy : X.get (h, y) = some ⟨pc', .tc (.st a' vals' sh')⟩) :
    TcMma.WriteBefore L X (h, y) (h, k) ∨ TcMma.ReadBefore L X .ld (h, k) (h, y) := by
  have hg : h < L.threads := V5.Frame.lt_of_get hX he
  rcases Nat.lt_trichotomy y k with hlt | heq | hgt
  · exact .inl (.inr (.inl ⟨⟨a', vals', sh', pc', hy⟩, .inr (.inl ⟨TcMma.sameWarp_self hg,
      .inl (TcMma.baseCausality_of_tc_po hy rfl hlt (len_of_get he)), ⟨a', vals', sh', pc', hy⟩,
      ⟨a, vals, sh, pc, he⟩⟩)⟩))
  · subst heq
    rw [he] at hy
    cases hy
  · exact .inr (.inr ⟨TcMma.sameWarp_self hg,
      .inl (TcMma.baseCausality_of_tc_po he rfl hgt (len_of_get hy)), ⟨a, vals, sh, pc, he⟩,
      ⟨a', vals', sh', pc', hy⟩⟩)

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **The load first**: a load of lane `h` with `r / 2` earlier arrivals on `soReady (r % 2)` has
its wait before an event of the MMA lane after its poll of that slot for use `r / 2`. -/
theorem ld_first {g i h k r pc a : Nat} {vals : List Value} {sh : TcShape}
    (hld : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) (hat : Wg0At L h pc)
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hi : i < (X.tr g).length)
    (hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.soReady (slot2 r))) ((X.tr g).take i))
    (harr : arrivals (mbarLoc L (h / L.block) (.soReady (slot2 r))) ((X.tr h).take k) =
      r / 2) :
    TcMma.WaitBefore L X .waitLd (h, k) (g, i) := by
  have hh : h < L.threads := V5.Frame.lt_of_get hX hld
  obtain ⟨ia, pca, hga, hq, hbc⟩ := soReady_after hp hX hFw hR hI hB hh hat.1 hg hc hi hpol
  have hki : k ≤ ia := by
    rcases hq _ le_rfl k harr with h1 | h1
    · exact h1
    · omega
  have hki' : k < ia := by
    rcases Nat.lt_or_eq_of_le hki with h1 | rfl
    · exact h1
    · rw [hld] at hga
      cases hga
  obtain ⟨w, pcw, hkw, hwi, hw⟩ := wg0_ldWaitAt hp hX hFw hld hat hga (fun _ h => by cases h)
    (fun _ h => by cases h) hki'
  exact ⟨(h, w), ⟨pcw, hw⟩, rfl, hkw, .inl (hbc w hwi.le)⟩

/-- **The MMA first**: an MMA of the MMA lane with at most `r / 2` earlier commits to
`qkDone (r % 2)` is done before a load of warpgroup 0 after its poll of that slot for use
`r / 2`. -/
theorem ld_second {g i h k r pc pc' b a : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {vals : List Value} {sh : TcShape}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma b s acc mask)⟩)
    (hld : X.get (h, k) = some ⟨pc', .tc (.ld a vals sh)⟩) (hat : Wg0At L h pc')
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hcm : ((X.tr g).take i).countP
      (V5.Domain.commitsTo (mbarLoc L (h / L.block) (.qkDone (slot2 r)))) ≤ r / 2)
    (hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.qkDone (slot2 r))) ((X.tr h).take k)) :
    TcMma.DoneBefore L X (g, i) (h, k) := by
  obtain ⟨j, -, ws, ho, hs, hb⟩ := mma_first_obs hp hX hFw hR hI hB hx (V5.Frame.lt_of_get hX hld)
    hat.1 (List.getElem?_eq_some_iff.mp hld).1 hg hc hcm hpol
  exact .inl ⟨(h, j), ws, ho, hs, hb⟩

/-- **A load of the loop and an MMA of the MMA lane are ordered**: the lane's commits to
`qkDone (r % 2)` and polls of `soReady (r % 2)` before the MMA are the uses before a block `t`. -/
theorem ld_mma {g i h k r t pc pc' b a : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {vals : List Value} {sh : TcShape}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma b s acc mask)⟩)
    (hld : X.get (h, k) = some ⟨pc', .tc (.ld a vals sh)⟩) (hat : Wg0At L h pc')
    (hg : g = mmaLane L X (h / L.block)) (hc : g / L.block = h / L.block)
    (hcm : ((X.tr g).take i).countP
      (V5.Domain.commitsTo (mbarLoc L (h / L.block) (.qkDone (slot2 r)))) = ringUses 2 (r % 2) t)
    (hso : okPolls (mbarLoc L (h / L.block) (.soReady (slot2 r))) ((X.tr g).take i) =
      ringUses 2 (r % 2) t)
    (hqk : okPolls (mbarLoc L (h / L.block) (.qkDone (slot2 r))) ((X.tr h).take k) =
      ringUses 2 (r % 2) (r + 1))
    (har : arrivals (mbarLoc L (h / L.block) (.soReady (slot2 r))) ((X.tr h).take k) =
      ringUses 2 (r % 2) r) :
    TcMma.DoneBefore L X (g, i) (h, k) ∨ TcMma.WaitBefore L X .waitLd (h, k) (g, i) := by
  by_cases ht : t ≤ r
  · exact .inl (ld_second hp hX hFw hR hI hB hx hld hat hg hc (by rw [hcm]; exact ru_before ht)
      (by rw [hqk, ru_own']))
  · exact .inr (ld_first hp hX hFw hR hI hB hld hat hg hc (List.getElem?_eq_some_iff.mp hx).1
      (by rw [hso]; exact ru_after (by omega)) (by rw [har, ru_own]))

omit hR hI hB in
/-- **A load of warpgroup 0**: a `32x32b` access at a score column (`400 + 32 k`) or at a chunk
column (`64 c`). -/
theorem ld_class {h k pc a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (h, k) = some ⟨pc, .tc (.ld a vals sh)⟩) :
    Wg0At L h pc ∧ sh = .s32x32b ∧ a < 65536 ∧ ((400 ≤ a ∧ a ≤ 432) ∨ a ≤ 192) := by
  have hg := V5.Frame.lt_of_get hX he
  have hT := tmem_rows hp hX hFw
  rcases tc_role hT hg he rfl with ⟨hat, hrow⟩ | ⟨-, hM⟩ | ⟨_, _, _, hc'⟩
  · refine ⟨hat, ?_⟩
    rcases hrow with h1 | h1 | h1 | h1 | ⟨k0, vs, h1⟩ | ⟨c0, vs, h1⟩ | ⟨c0, vs, h1⟩ |
      ⟨-, _, _, h1⟩ <;> try (cases h1; done)
    · simp only [Kind.tc.injEq, TcKind.ld.injEq] at h1
      obtain ⟨rfl, -, rfl⟩ := h1
      have := k0.isLt
      exact ⟨rfl, by omega, .inl ⟨by omega, by omega⟩⟩
    · simp only [Kind.tc.injEq, TcKind.ld.injEq] at h1
      obtain ⟨rfl, -, rfl⟩ := h1
      have := c0.isLt
      exact ⟨rfl, by omega, .inr (by omega)⟩
  · exfalso
    rcases hM with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, _, -, -, h, -⟩ |
      ⟨_, _, _, -, -, h, -⟩ <;> cases h
  · cases hc'

/-- **A load of warpgroup 0 is ordered with every write of its cells.** -/
theorem ld_ordered (hN : DequantInputs L X) {e : EvId} {a : Nat}
    {vals : List Value} {sh : TcShape} {j : Nat} {cell : TcMma.Cell}
    (hld : X.TLd e a vals sh) (hj : j < vals.length) (hc : cell = tcDataCell L e.1 sh a j)
    {w : EvId} (hw : TcMma.TmemWrite L X w cell) :
    TcMma.WriteBefore L X w e ∨ TcMma.ReadBefore L X .ld e w := by
  obtain ⟨h, k⟩ := e
  obtain ⟨gw, iw⟩ := w
  obtain ⟨pc, he⟩ := hld
  have hg := V5.Frame.lt_of_get hX he
  have hT := tmem_rows hp hX hFw
  have hlen := ldLen hp hX he rfl
  obtain ⟨hat, hsh, ha, hcls⟩ := ld_class hp hX hFw he
  subst hsh
  obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat.1 ha (j := j)
  rw [← hc] at hcta hlane hcol
  obtain ⟨hcw, cw⟩ := writer_cases hp hX hT hw
  have hplace := wg0_ldPlace hp hX hFw he hat
  have hMma : ∀ (x : EvId) (pc' b : Nat) (s : TcMma.OperandSpec) (acc : Bool)
      (mask : List Nat) (t : Nat), X.get x = some ⟨pc', .tc (.mma b s acc mask)⟩ →
      MmaOn L x.1 pc' → x.1 / L.block = h / L.block →
      (∀ j : Fin 2, okPolls (mbarLoc L (x.1 / L.block) (.soReady j)) ((X.tr x.1).take x.2) =
          ringUses 2 j t ∧ ((X.tr x.1).take x.2).countP
          (V5.Domain.commitsTo (mbarLoc L (x.1 / L.block) (.qkDone j))) = ringUses 2 j t) →
      TcMma.WriteBefore L X x (h, k) ∨ TcMma.ReadBefore L X .ld (h, k) x := by
    intro x pc' b s acc mask t hx hon hxc hcnt
    obtain ⟨g, i⟩ := x
    dsimp only at hxc hcnt
    rw [hxc] at hcnt
    rcases hplace with ⟨r, -, -, hr⟩ | ⟨-, jw, p, hjw, hpoll⟩
    · have hgl : g = mmaLane L X (h / L.block) := by
        rw [← hxc]
        exact laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
      obtain ⟨hq, har⟩ := hr (slot2 r)
      obtain ⟨hs1, hs2⟩ := hcnt (slot2 r)
      rcases ld_mma hp hX hFw hR hI hB hx he hat hgl hxc hs2 hs1 hq har with hd | hw'
      · exact .inl (.inl (.inl hd))
      · exact .inr (.inl hw')
    · exact .inl (.inl (.inl (done_after_svPoll hp hX hFw hR hI hB hN hx (.inl ⟨b, s, acc, mask,
        rfl⟩) hxc.symm hat.1 hpoll hjw (List.getElem?_eq_some_iff.mp he).1)))
  rcases cw with ⟨k', ⟨pc', s', hk', hgx, hon, hops⟩, h1, h2⟩ |
    ⟨b, ⟨pc', s', a', hgx, hon, hops⟩, hb, hb', h1, h2⟩ | ⟨k', ⟨-, -, hk', -⟩, h1, h2⟩ |
    ⟨⟨pc', a', vals', hgy, -⟩, h1, hl⟩
  · obtain ⟨d, hd⟩ := mma_qkMmaBlock hp hX hFw hgx hon.1
    exact hMma (gw, iw) pc' 400 s' _ _ d hgx hon (hcw.symm.trans hcta) hd
  · obtain ⟨d, hd⟩ := mma_pvBlock hp hX hFw hgx hon.1 (by omega)
    exact hMma (gw, iw) pc' b s' a' _ (d + 1) hgx hon (hcw.symm.trans hcta) hd
  · omega
  · have hb := hp.block
    have hcw' := hcw.symm.trans hcta
    simp only at hl hcw'
    rw [hb] at hcw'
    obtain rfl : gw = h := by omega
    exact ld_st_order hX he hgy

omit hR hI hB in
open Tmem.Pair Tmem.One Tmem.Access in
/-- **The source of a load is live**: the load is waited for before every release of an
allocation covering its cell, every release being a deallocation of the load's CTA. -/
theorem ld_live (hBr : BarRows P L X) (ht : Tmem1Facts L X 0) {source e : EvId}
    {cell : TcMma.Cell} {a : Nat} {vals : List Value} {sh : TcShape} (hld : X.TLd e a vals sh)
    (hc : cell.cta = e.1 / L.block) : TcMma.SourceLive L X source e cell := by
  intro cta r hr hcov rel hrel
  refine .inl ?_
  obtain ⟨⟨pc, grp, a', n, hd⟩, hdc⟩ := release_info hX ht.toTmem1Ops hr hrel
  have hown := covers_owner hcov
  obtain ⟨hlc, -⟩ := record_info hX ht.toTmem1Ops hr
  have hcell : rel.1 / L.block = e.1 / L.block := by rw [hdc, ← hlc, ← hown, hc]
  obtain ⟨pce, hge⟩ := hld
  refine ⟨fun _ => ?_, fun ⟨a', vals', sh', pc', h⟩ => ?_, fun hasync => ?_⟩
  · exact (dealloc_ldst hp hX hFw hBr hd hcell).1 ⟨pce, hge⟩
  · rw [hge] at h
    cases h
  · rcases hasync with ⟨d', s', acc', mask', pc', h⟩ | ⟨c', pc', h⟩ | ⟨s', pc', h⟩ <;>
      rw [hge] at h <;> cases h

/-- **A load of warpgroup 0 with a write before it has a source**: the latest write ordered before
it (`readSourceOfCandidate`), given the order of its cell's writes with the load (`ld_ordered`), its
liveness (`ld_live`) and the order of the writes (`writes_safe`). -/
theorem ld_source (hN : DequantInputs L X) (hBr : BarRows P L X)
    (hPS : PvStoreOrder L X) (hG : SyncGuarded L kernel X)
    (ht : Tmem.One.Tmem1Facts L X 0) {e : EvId}
    {j : Nat} {cell : TcMma.Cell} (hc : TcMma.LoadCell L X e j cell)
    (hcand : ∃ w, TcMma.TmemWrite L X w cell ∧ TcMma.WriteBefore L X w e) :
    ∃ source, TcMma.ReadSource L X .ld source e cell := by
  obtain ⟨a, vals, sh, hld, hj, hcell⟩ := hc
  obtain ⟨w0, hw0, hb0⟩ := hcand
  have hT := tmem_rows hp hX hFw
  have hcta : cell.cta = e.1 / L.block := by
    rw [hcell]
    rfl
  exact TcMma.readSourceOfCandidate hX hG (writes_safe hp hX hFw hT (mmaOne hp hX hFw) hPS)
    (fun w hw => ld_ordered hp hX hFw hR hI hB hN hld hj hcell hw)
    (fun _ _ _ => ld_live hp hX hFw hBr ht hld hcta) hw0 hb0

end

end TmRace

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The source of a load of warpgroup 0 is a done MMA or a store

A register of a load of warpgroup 0 reads a cell of the score columns (`[400, 464)`) or of the
chunk columns (below `256`). Its read source (`ld_src_kind`) is an MMA, which is done: the order
before the load is an observed commit, never a pipelined pair, which starts at an MMA; or a store
(the warpgroup's rescale store). No copy writes these columns (`[256, 392)`) and the kernel fires
no shift. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace
open PTX MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **The source of a load register is a done MMA or a store.** -/
theorem ld_src_kind {e : EvId} {a : Nat} {vals : List Value} {sh : TcShape} {j : Nat}
    {cell : TcMma.Cell} (hld : X.TLd e a vals sh) (hj : j < vals.length)
    (hc : cell = tcDataCell L e.1 sh a j) {src : EvId}
    (hs : TcMma.ReadSource L X .ld src e cell) :
    (X.MmaCell src cell ∧ X.async.mmaDone src = true) ∨ TcMma.StoreCell L X src cell := by
  have hw := hs.2.1
  rcases hw with hm | hst | hcp | ⟨sp, ⟨pc, hsh⟩, -⟩
  · refine .inl ⟨hm, ?_⟩
    obtain ⟨pcl, hl⟩ := hld
    obtain ⟨d0, s0, a0, m0, row, col, ⟨pc0, h0⟩, -⟩ := id hm
    rcases hs.2.2.1 with (hdn | hpl) | ⟨⟨a', vals', sh', ⟨pcs, hst⟩⟩, -⟩ | ⟨-, -, c, d, s, acc,
        mask, -, -, ⟨pc, hy⟩, -⟩
    · exact hdn.done hX.tcCommit
    · obtain ⟨-, -, d, s, acc, mask, d', s', acc', mask', -, ⟨pc, hy⟩, -⟩ := hpl
      cases get_tc_inj hl hy
    · cases get_tc_inj h0 hst
    · cases get_tc_inj hl hy
  · exact .inr hst
  · exfalso
    obtain ⟨h, k⟩ := e
    obtain ⟨pc, he⟩ := hld
    have hT := tmem_rows hp hX hFw
    have hlen := ldLen hp hX he rfl
    obtain ⟨hat, hsh, ha, hcls⟩ := ld_class hp hX hFw he
    subst hsh
    obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat.1 ha (j := j)
    rw [← hc] at hcta hlane hcol
    obtain ⟨-, cw⟩ := writer_cases hp hX hT (.inr (.inr (.inl hcp)))
    obtain ⟨c, cta, index, lane, ⟨pcc, hcg⟩, -⟩ := id hcp
    rcases cw with ⟨k', ⟨pc', s', hk', he', -⟩, -⟩ | ⟨b, ⟨pc', s', acc', he', -⟩, -⟩ |
      ⟨k', ⟨pc', c', hk', he', -⟩, h1, h2⟩ | ⟨⟨pc', a', vals', he', -⟩, -, -⟩
    · cases get_tc_inj hcg he'
    · cases get_tc_inj hcg he'
    · omega
    · cases get_tc_inj hcg he'
  · exact absurd rfl (V5.Cert.no_shift_of_code hX code_noShift hsh sp)

end

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.TmRace

end

section

-- domain: consistent
public section

/-! # A successful `qkDone` poll of warpgroup 0 observes the commit of its block

A warpgroup-0 lane that polled `qkDone (r % 2)` successfully for use `r / 2` (the load of block `r`:
`wg0_ldPlace`) has an MMA-lane commit to that slot, the `r / 2`-th, before which the lane issued
`24 r + 16` MMAs (`mma_qkCommit`): the commit of block `r`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

noncomputable section

namespace TmRace

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **The commit of block `r`**: a lane `h` of warpgroup 0 with `r / 2 + 1` successful polls of
`qkDone (r % 2)` before an event `k` has a commit of the MMA lane to that slot with `r / 2`
earlier commits, `24 r + 16` MMA issues before it, and a QK MMA 15 of the block before it. -/
theorem qk_commit_poll {h k r : Nat}
    (hat : MbarRow.warp L h < 4)
    (hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.qkDone (slot2 r))) ((X.tr h).take k)) :
    ∃ ic pcc sp, X.get (mmaLane L X (h / L.block), ic) = some ⟨pcc, .tc (.commit sp)⟩ ∧
      sp.mbar = mbarLoc L (h / L.block) (.qkDone (slot2 r)) ∧
      ((X.tr (mmaLane L X (h / L.block))).take ic).countP
        (V5.Domain.commitsTo (mbarLoc L (h / L.block) (.qkDone (slot2 r)))) = r / 2 ∧
      r < blocksOf P L (h / L.block) ∧
      mmaIssues ((X.tr (mmaLane L X (h / L.block))).take ic) = 24 * r + 16 ∧
      ∃ x < ic, ∃ pcx sx acc mask, X.get (mmaLane L X (h / L.block), x) =
        some ⟨pcx, .tc (.mma 400 sx acc mask)⟩ ∧ MbarRow.MmaAt L (mmaLane L X (h / L.block)) pcx ∧
        mmaIssues ((X.tr (mmaLane L X (h / L.block))).take x) = 24 * r + 15 := by
  obtain ⟨b', hbq⟩ := wg0_lane hp (pc := 103) ⟨hat, by omega, by omega⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = h / L.block := ⟨_, rfl⟩
  rw [← hcd] at hbq hpol ⊢
  obtain ⟨j, pcp, p, acq, sc, hjk, hget, hq⟩ := UnitHandoff.exists_poll hpol
  have O := qkDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c (slot2 r)
  rw [hbq] at hget hq
  obtain ⟨ic, pcc, sp, rank, hcom, hmb, htg, hcnt, hrank, hobs⟩ :=
    O.observes hX (u := r / 2) (qkReach hp hX hFw hR hI hB c (slot2 r) b') hget hq
  rw [← hbq] at hget hobs
  obtain ⟨rfl, rfl⟩ := mbarWait_cta hX hR hget
  obtain ⟨-, r', hr', hs, hall, hn, x, hxi, hM⟩ := mma_qkCommit hp hX hFw hcom hmb
  simp only [slot2, Fin.mk.injEq] at hs
  have hrr : r' = r := by omega
  subst hrr
  exact ⟨ic, pcc, sp, hcom, hmb, hcnt, hr', hn, x, hxi, hM⟩

end
end TmRace
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # A Tensor Memory load of warpgroup 0 has a write before it

A score load (columns `[400, 464)`, 32 registers) of block `r` polled the commit of block `r` to
`qkDone`, which follows the block's first QK MMA (`mma_qkMmas`); the MMA is done before the
load (`ld_second`). A QK MMA writes every cell of lanes below 128 of these columns
(`qk_writeCell`). A rescale load (block `r ≥ 1`, `wg0_ldPlace`) of columns `[0, 256)` is after the
same commit, which follows both first PV MMAs of block `r - 1`, one per half of the columns
(`pv_writeCell`). An output load polled `svDone` at pc 1184, which observes the lane's last PV
commit, after the same MMAs (`mma_svMmas`, `done_after_svPoll`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

noncomputable section
set_option maxRecDepth 4000

namespace TmRace

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
include hp hX hFw

/-- **A QK MMA writes every cell of the score columns** of its CTA, below lane 128. -/
theorem qk_write_of {y x pcx : Nat} {sx : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {cell : TcMma.Cell}
    (hx : X.get (y, x) = some ⟨pcx, .tc (.mma 400 sx acc mask)⟩) (hcta : cell.cta = y / L.block)
    (hl : cell.lane < 128) (h1 : 400 ≤ cell.column) (h2 : cell.column < 464) :
    TcMma.TmemWrite L X (y, x) cell := by
  have hgx := V5.Frame.lt_of_get hX hx
  rcases tc_role (tmem_rows hp hX hFw) hgx hx rfl with ⟨-, hW⟩ | ⟨-, hMm⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hMm with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, hpc, h, hops⟩ |
        ⟨_, _, k, -, -, h, -, hops⟩
    · cases h
    · cases h
    · cases h
    · obtain ⟨hlo, -⟩ := ops_cta hp hgx (.inl rfl) hops
      simp only [Kind.tc.injEq, TcKind.mma.injEq] at h
      obtain ⟨-, rfl, -, rfl⟩ := h
      obtain ⟨row, col, hw⟩ := TmemRow.qk_writeCell hops (by rw [hlo]; exact hcta) hl h1 h2
      exact .inl ⟨_, _, _, _, row, col, ⟨pcx, hx⟩, hw⟩
    · simp only [Kind.tc.injEq, TcKind.mma.injEq] at h
      have := h.1
      omega
  · cases hc'

/-- **A PV MMA with D at `128 kk` writes every cell of its half of the PV columns** of its CTA,
below lane 128. -/
theorem pv_write_of {y x pcx kk : Nat} {sx : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    {cell : TcMma.Cell} (hkk : kk < 2)
    (hx : X.get (y, x) = some ⟨pcx, .tc (.mma (128 * kk) sx acc mask)⟩)
    (hcta : cell.cta = y / L.block) (hl : cell.lane < 128) (h1 : 128 * kk ≤ cell.column)
    (h2 : cell.column < 128 * kk + 128) : TcMma.TmemWrite L X (y, x) cell := by
  have hgx := V5.Frame.lt_of_get hX hx
  rcases tc_role (tmem_rows hp hX hFw) hgx hx rfl with ⟨-, hW⟩ | ⟨-, hMm⟩ | ⟨_, _, _, hc'⟩
  · rcases hW with h | h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨-, _, _, h⟩ <;> cases h
  · rcases hMm with h | ⟨_, _, -, -, h, -⟩ | ⟨_, h, -⟩ | ⟨_, k, hk, hpc, h, hops⟩ |
        ⟨_, _, k, -, -, h, -, hops⟩
    · cases h
    · cases h
    · cases h
    · simp only [Kind.tc.injEq, TcKind.mma.injEq] at h
      have := h.1
      omega
    · obtain ⟨hlo, -⟩ := ops_cta hp hgx (.inr rfl) hops
      simp only [Kind.tc.injEq, TcKind.mma.injEq] at h
      obtain ⟨-, rfl, -, rfl⟩ := h
      obtain ⟨row, col, hw⟩ := TmemRow.pv_writeCell hops hkk (by rw [hlo]; exact hcta) hl h1 h2
      exact .inl ⟨_, _, _, _, row, col, ⟨pcx, hx⟩, hw⟩
  · cases hc'

section
variable (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
include hp hX hFw hR hI hB

/-- **A load that polled `qkDone` for use `r / 2` saw the commit of that use**: the lane's commit
with `r / 2` earlier commits to the slot. -/
theorem ld_qkCommit {h k r : Nat} (hw : warp L h < 4)
    (hpol : r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.qkDone (slot2 r))) ((X.tr h).take k)) :
    ∃ ic pcc sp, X.get (mmaLane L X (h / L.block), ic) = some ⟨pcc, .tc (.commit sp)⟩ ∧
      sp.mbar = mbarLoc L (h / L.block) (.qkDone (slot2 r)) ∧
      ((X.tr (mmaLane L X (h / L.block))).take ic).countP
        (V5.Domain.commitsTo (mbarLoc L (h / L.block) (.qkDone (slot2 r)))) = r / 2 := by
  obtain ⟨b', hbq⟩ := wg0_lane hp (pc := 103) ⟨hw, by omega, by omega⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = h / L.block := ⟨_, rfl⟩
  rw [← hcd] at hbq hpol ⊢
  obtain ⟨j, pcp, p, acq, sc, hjk, hget, hq⟩ := UnitHandoff.exists_poll hpol
  have O := qkDone_obj hp hX hFw hR hI hB (mmaOne hp hX hFw) c (slot2 r)
  rw [hbq] at hget hq
  obtain ⟨ic, pcc, sp, rank, hcom, hmb, -, hcnt, -, -⟩ :=
    O.observes hX (u := r / 2) (qkReach hp hX hFw hR hI hB c (slot2 r) b') hget hq
  exact ⟨ic, pcc, sp, hcom, hmb, hcnt⟩

/-- **A load of warpgroup 0 has a write of each of its cells before it.** -/
theorem ld_write (hN : DequantInputs L X) {e : EvId} {a : Nat}
    {vals : List Value} {sh : TcShape} {j : Nat} {cell : TcMma.Cell}
    (hld : X.TLd e a vals sh) (hj : j < vals.length) (hc : cell = tcDataCell L e.1 sh a j) :
    ∃ w, TcMma.TmemWrite L X w cell ∧ TcMma.WriteBefore L X w e := by
  obtain ⟨h, k⟩ := e
  obtain ⟨pc, he⟩ := hld
  obtain ⟨hat, hsh, ha, hcls⟩ := ld_class hp hX hFw he
  subst hsh
  have hlen := ldLen hp hX he rfl
  obtain ⟨hcta, hlane, hcol⟩ := dataCell hp hat.1 ha (j := j)
  rw [← hc] at hcta hlane hcol
  have hl128 : cell.lane < 128 := by
    have hw4 := hat.1
    unfold MbarRow.warp at hw4
    rw [tidOf_x_eq hp h] at hw4
    omega
  have hkl : k < (X.tr h).length := (List.getElem?_eq_some_iff.mp he).1
  have hpoll1 : ∀ r, (∀ j : Fin 2, okPolls (mbarLoc L (h / L.block) (.qkDone j))
      ((X.tr h).take k) = ringUses 2 j (r + 1) ∧ arrivals (mbarLoc L (h / L.block) (.soReady j))
        ((X.tr h).take k) = ringUses 2 j r) →
      r / 2 + 1 ≤ okPolls (mbarLoc L (h / L.block) (.qkDone (slot2 r))) ((X.tr h).take k) :=
    fun r hr => by
      have := (hr (slot2 r)).1
      simp only [slot2, ringUses] at this ⊢
      omega
  rcases wg0_ldPlace hp hX hFw he hat with ⟨r, h1r, h32, hr⟩ | ⟨hlt, jw, p, hjw, hpoll⟩
  · have hpol := hpoll1 r hr
    obtain ⟨ic, pcc, sp, hcom, hmb, hcnt⟩ := ld_qkCommit hp hX hFw hR hI hB hat.1 hpol
    obtain ⟨hcy, -⟩ := mma_qkBlock hp hX hFw hcom hmb
    obtain ⟨r', hs, hall, hqk, hpv⟩ := mma_qkMmas hp hX hFw hcom hmb
    have hrr : r = r' := by
      have h1 := congrArg Fin.val hs
      simp only [slot2] at h1
      omega
    subst hrr
    have hmono : ∀ i, i ≤ ic → ((X.tr (mmaLane L X (h / L.block))).take i).countP
        (V5.Domain.commitsTo (mbarLoc L (h / L.block) (.qkDone (slot2 r)))) ≤ r / 2 :=
      fun i hi => hcnt ▸ V5.Core.countP_take_mono _ _ hi
    by_cases hscore : 400 ≤ a
    · obtain ⟨x, hxi, pcx, sx, acc, mask, hx, -⟩ := hqk
      have hlen32 := h32 hscore
      have hcol' : 400 ≤ cell.column ∧ cell.column < 464 := by
        rcases hcls with ⟨h1, h2⟩ | h1
        · omega
        · omega
      refine ⟨_, qk_write_of hp hX hFw hx (hcta.trans hcy) hl128 hcol'.1 hcol'.2, .inl (.inl ?_)⟩
      exact ld_second hp hX hFw hR hI hB hx he hat rfl hcy.symm (hmono x hxi.le) hpol
    · have hr1 := h1r (by omega)
      obtain ⟨x, hxi, pcx, sx, acc, mask, hx, -⟩ :=
        hpv hr1 (cell.column / 128) (by omega)
      refine ⟨_, pv_write_of hp hX hFw (by omega) hx (hcta.trans hcy) hl128 (by omega)
        (by omega), .inl (.inl ?_)⟩
      exact ld_second hp hX hFw hR hI hB hx he hat rfl hcy.symm (hmono x hxi.le) hpol
  · have hy4 := hat.1
    obtain ⟨-, ic, pci, spi, rank, hgc, hmi, -⟩ := svDone_last hp hX hFw hR hI hB hN hy4 hpoll
    obtain ⟨hcy, -⟩ := mma_svBlock hp hX hFw hgc hmi
    obtain ⟨x, hxi, pcx, sx, acc, mask, hx, -⟩ := mma_svMmas hp hX hFw hgc hmi (cell.column / 128)
      (by omega)
    refine ⟨_, pv_write_of hp hX hFw (by omega) hx (hcta.trans hcy) hl128 (by omega)
      (by omega), .inl (.inl ?_)⟩
    exact done_after_svPoll hp hX hFw hR hI hB hN hx (.inl ⟨_, _, _, _, rfl⟩) hcy hat.1
      hpoll hjw hkl

end

end

end TmRace

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

end

section

section
section

-- domain: consistent
public section

/-! # The bytes the TMA lane reads from the coordinate ring

A byte of a coordinate word the TMA lane reads (quad `q`, word `jj`, at use `u` of slot `s`) is
the byte written by the index lane `2 q + jj / 2` for the use: the lane's write of element
`jj % 2` of its block `4 u + s` (`coord_read_byte`). The TMA lane's poll of `coordReady s` with
`u` earlier ones observes the lane's arrival of use `u` (`coordReady_observes`), before which the
lane made `(2 + σ) (4 u + s + 1)` writes (`index_arrCount`), so it made the write whose
prefix count is `(2 + σ) (4 u + s) + jj % 2` (`exists_countP_eq`), the write of that block's
element (`index_wrCount`). The write precedes the read by the ring (`UnitHandoff` with offset 0);
every other write of the byte is one of the same lane, of an earlier use (program order) or of a
later one (the read precedes it by the empty handoff), or the write itself (equal counts), so the
write is the last before the read (`read_byte_of_last_write_ordered`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow PTX.Kit

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)
include hp hX hFw hR hI hB hN

/-- **A byte the TMA lane reads from the coordinate ring is the byte of an index lane's write.** -/
theorem coord_read_byte {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hat : MbarRow.TmaAt L g pc) :
    ∃ (s : Fin 4) (u q jj gw kw pcw : Nat) (aw : Acc) (bsw : List Byte), q < 16 ∧ jj < 4 ∧
      MemRow.WsAcc L (g / L.block) (221728 + 256 * s.val + 16 * q + 4 * jj) 4 a ∧
      gw = g / L.block * L.block + 224 + (2 * q + jj / 2) ∧
      X.get (gw, kw) = some ⟨pcw, .wr aw bsw⟩ ∧ MbarRow.IndexAt L gw pcw ∧
      MemRow.WsAcc L (g / L.block) (221728 + 256 * s.val + 8 * (2 * q + jj / 2) +
        4 * (jj % 2)) 4 aw ∧
      okPolls (mbarLoc L (g / L.block) (.coordReady s)) ((X.tr g).take k) = u + 1 ∧
      arrivals (mbarLoc L (g / L.block) (.coordReady s)) ((X.tr gw).take kw) = u ∧
      ((X.tr gw).take kw).countP idxWr =
        (2 + if (L.tidOf gw).x % 4 = 0 then 1 else 0) * (4 * u + s.val) + jj % 2 ∧
      ∀ i, i < a.size → bs[i]? = some (wbyte aw bsw (a.loc.at i)) := by
  obtain ⟨hpc, s, ⟨q, hq, jj, hjj, hl', hsz⟩, u, hv1, hv2⟩ := tma_rdUse hp hX hFw he hat
  have hg := V5.Frame.lt_of_get hX he
  have hblock := hp.block
  -- the index lane and the quad's word
  obtain ⟨lane, hlane⟩ : ∃ lane : Fin 32, lane.val = 2 * q + jj / 2 := ⟨⟨_, by omega⟩, rfl⟩
  -- the poll of the use and the lane's arrival it observes
  obtain ⟨j', pcj, par, acq, sc, hj', hw', hq'⟩ := UnitHandoff.exists_poll (X := X)
    (m := mbarLoc L (g / L.block) (.coordReady s)) (h := g) (f := k) (c := u) (by omega)
  obtain ⟨-, hall⟩ := coordReady_observes hp hX hFw hR hI hB hN hw'
  obtain ⟨ia, pca, sca, hga, hia, -⟩ := hall lane
  have hwarp : warp L (idxLane L (g / L.block) lane) = 7 := by
    simp only [warp, idxLane, tidOf_x_eq hp, hp.block]; omega
  obtain ⟨hcc, hcount⟩ := index_arrCount hp hX hFw hwarp hga
  have hcta : idxLane L (g / L.block) lane / L.block = g / L.block := by
    simp only [idxLane, hblock]; omega
  have htid : (L.tidOf (idxLane L (g / L.block) lane)).x % 32 = lane.val := by
    simp only [idxLane, tidOf_x_eq hp, hblock]; omega
  have htid4 : (L.tidOf (idxLane L (g / L.block) lane)).x % 4 = lane.val % 4 := by
    simp only [idxLane, tidOf_x_eq hp, hblock]; omega
  rw [hia.trans hq'] at hcount
  set gl := idxLane L (g / L.block) lane with hgl
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : Nat, σ0 = if (L.tidOf gl).x % 4 = 0 then 1 else 0 := ⟨_, rfl⟩
  rw [← hσ0] at hcount
  -- the write of the byte's element
  obtain ⟨kw, ev, hkw, hpw, hcw⟩ := exists_countP_eq idxWr ((X.tr gl).take ia)
    ((2 + σ0) * (4 * u + s.val) + jj % 2) (by
      rw [hcount]
      have : (2 + σ0) * (4 * u + s.val + 1) = (2 + σ0) * (4 * u + s.val) + (2 + σ0) := by ring
      omega)
  have hkia : kw < ia := by
    by_contra hc
    simp [hc] at hkw
  have hget : X.get (gl, kw) = some ev := by
    change (X.tr gl)[kw]? = some ev
    rw [← hkw, List.getElem?_take]; simp [hkia]
  rw [List.take_take, Nat.min_eq_left hkia.le] at hcw
  obtain ⟨pcw, kd⟩ := ev
  obtain ⟨aw, bsw, rfl⟩ : ∃ aw bsw, kd = .wr aw bsw := by
    cases kd <;> first | (simp [idxWr] at hpw; done) | exact ⟨_, _, rfl⟩
  have hpcw : 2332 ≤ pcw ∧ pcw ≤ 2586 := by simpa [idxWr] using hpw
  have hatw : MbarRow.IndexAt L gl pcw := ⟨hwarp, hpcw.1, by omega⟩
  -- the write is the lane's element of the block
  have hσ1 : σ0 ≤ 1 := by rw [hσ0]; split <;> omega
  obtain ⟨s', u', j', hcls, hu', hpl', hcn⟩ := index_wrCount hp hX hFw hget hatw
  rw [hcw, ← hσ0] at hcn
  rw [hcta] at hu' hpl'
  have hj' : j' < 2 + σ0 := by
    rcases hcls with ⟨j'', hj'', hjj'', -⟩ | ⟨hj2, h4, -⟩
    · omega
    · have : σ0 = 1 := by simp only [hσ0, h4, ite_true]
      omega
  have hsu : 4 * u' + s'.val = 4 * u + s.val ∧ j' = jj % 2 := by
    have h1 := s'.isLt
    have h2 := s.isLt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hσ1 with h0 | h0 <;> rw [h0] at hcn hj' <;> omega
  obtain ⟨hsu1, hjj'⟩ := hsu
  obtain rfl : s = s' := Fin.ext (by have := s'.isLt; have := s.isLt; omega)
  obtain rfl : u = u' := by omega
  -- the write's access and the byte's place
  obtain ⟨hawl, hawz⟩ : MemRow.WsAcc L (g / L.block) (221728 + 256 * s.val +
      8 * (2 * q + jj / 2) + 4 * (jj % 2)) 4 aw := by
    rcases hcls with ⟨j'', hj'', hjj'', hws⟩ | ⟨hj2, -⟩
    · rw [hcta, htid] at hws
      have : j'' = jj % 2 := by omega
      rw [this, hlane] at hws
      exact hws
    · omega
  have hbytes : ∀ i, i < a.size → bs[i]? = some (wbyte aw bsw (a.loc.at i)) := by
    intro i hi
    have hl0 : a.loc.at i = wsLoc L (g / L.block) (221728 + 256 * s.val + 16 * q + 4 * jj + i) := by
      rw [hl']; simp only [Loc.at, wsLoc, Loc.mk.injEq, true_and]; omega
    have hia' : i < 4 := by have := hsz; omega
    have hcovr : a.Covers (a.loc.at i) := Acc.covers_at hi
    have hcovw : aw.Covers (a.loc.at i) := by
      rw [hl0]
      simp only [Acc.Covers, Loc.InRange, wsLoc, hawl, hawz, true_and]
      constructor <;> omega
    have hLoc : MemRow.LocIn L (g / L.block) .tmaCoord (a.loc.at i) := by
      rw [hl0]
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [wsLoc, Region.lo, Region.size] <;> omega
    have hrd : X.Access (g, k) a false := Or.inl ⟨bs, ⟨pc, he⟩, rfl⟩
    have hwr : X.Access (gl, kw) aw true := Or.inr (Or.inl ⟨bsw, ⟨pcw, hget⟩, rfl⟩)
    have hIdx : IdxOf L (g / L.block) gl := ⟨V5.Frame.lt_of_get hX hget, lane, rfl⟩
    have hCons : ConsOf L X (g / L.block) g := by
      refine ⟨hg, ⟨128, by omega⟩, ?_⟩
      simp only [coordCons, show ¬ (128 < 128) from by omega, ↓reduceIte]
      exact tma_thread_on hN.tmaOne he (fun _ h => by cases h) ⟨hat, hpc⟩
    have hF := coordReady_handoff hp hX hFw hR hI hB hN (g / L.block) s
    have hE := coordFree_handoff hp hX hFw hR hI hB hN (g / L.block) s
    have hv : ByteCausality L X (a.loc.at i) (.thread (gl, kw)) (.thread (g, k)) :=
      .direct (.of_base L (hF.baseCausality_of_counts (q := u) hCons hIdx hu'.le (by omega)
        hrd.lt))
    have hc0 : (a.loc.at i).cta = g / L.block := by rw [hl0]; rfl
    have hsl : coordSlotOf L (a.loc.at i) = s := by
      rw [hl0]; apply Fin.ext
      simp only [coordSlotOf, wsLoc]
      have := s.isLt
      omega
    have hall : ∀ w' dst' bytes, X.MemWrites w' dst' bytes → dst'.Covers (a.loc.at i) →
        w' = .thread (gl, kw) ∨ ByteCausality L X (a.loc.at i) w' (.thread (gl, kw)) ∨
          ByteCausality L X (a.loc.at i) (.thread (g, k)) w' := by
      intro w' dst' bytes hw'' hc'
      have hint := hw''.intent
      rcases w' with ⟨g'', k''⟩ | ⟨⟨g'', k''⟩, p'⟩
      · obtain rfl : g'' = gl := coord_ww hp hX hFw hN hint hwr hc' hcovw hLoc
        rcases coord_cls hp hX hFw hN hint hc' hLoc with
          ⟨-, -, -, ⟨pc2, bs2, hget2, hat2⟩, u2, h1, h2⟩ | ⟨hfalse, -⟩
        swap
        · cases hfalse
        rw [hsl, hc0] at h1 h2
        obtain ⟨s2, u2', j2, hcls2, har2, hpo2, hcn2⟩ := index_wrCount hp hX hFw hget2 hat2
        rw [← hσ0] at hcn2
        rw [hcta] at har2 hpo2
        obtain ⟨hs2, hj2⟩ : s2 = s ∧ j2 = jj % 2 := by
          rcases hcls2 with ⟨j'', hj'', hjj'', hws⟩ | ⟨hj2, -, hws⟩
          · rw [hcta, htid, hlane] at hws
            obtain ⟨hl2, hz2⟩ := hws
            unfold Acc.Covers at hc'
            rw [hl2, hz2, hl0] at hc'
            simp only [Loc.InRange, wsLoc, true_and] at hc'
            have := s2.isLt
            have := s.isLt
            refine ⟨Fin.ext (by omega), by omega⟩
          · rw [hcta] at hws
            obtain ⟨hl2, hz2⟩ := hws
            unfold Acc.Covers at hc'
            rw [hl2, hz2, hl0] at hc'
            simp only [Loc.InRange, wsLoc, true_and] at hc'
            have := s2.isLt
            have := s.isLt
            have := Nat.div_le_self (lane.val) 4
            have := lane.isLt
            omega
        subst hs2
        subst hj2
        rw [har2] at h1
        subst h1
        have hiw : ∀ (pc' : Nat) (x : Acc) (y : List Byte), 2332 ≤ pc' → pc' ≤ 2586 →
            idxWr ⟨pc', .wr x y⟩ = true := by
          intro pc' x y h1 h2
          simp [idxWr]
          omega
        rcases lt_trichotomy u2' u with hlt | heq | hgt
        · -- an earlier use: program order
          have hk : k'' < kw := by
            by_contra hn
            have h3 : (List.take kw (X.tr gl)).countP idxWr ≤
                (List.take k'' (X.tr gl)).countP idxWr :=
              (List.take_isPrefix_take.mpr (Or.inl (not_lt.mp hn))).countP_le
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hσ1 with h0 | h0 <;>
              rw [h0] at hcn2 hcw <;> omega
          exact .inr (.inl (.direct (.of_base L (.single (.inl
            (po_of_overlap hint hwr rfl hk ⟨a.loc.at i, hc', hcovw⟩))))))
        · subst heq
          rcases lt_trichotomy k'' kw with hk | hk | hk
          · have := countP_take_lt_at idxWr (l := X.tr gl) (k' := kw) hk hget2
              (hiw _ _ _ hat2.2.1 (by have := hat2.2.2; omega))
            omega
          · rw [hk]; exact .inl rfl
          · have := countP_take_lt_at idxWr (l := X.tr gl) (k' := k'') hk hget
              (hiw _ _ _ hpcw.1 hpcw.2)
            omega
        · exact .inr (.inr (.direct (.of_base L (hE.baseCausality_of_counts (q := u) hIdx hCons
            hv2.le (by omega) hint.lt))))
      · exfalso
        obtain ⟨i', hi'⟩ := region_thread hp hX hFw (fun b => by simp) (by simp) (by simp) hint hc'
          hLoc
        cases hi'
    have hmr : X.MemReads (.thread (g, k)) a bs := Or.inl ⟨pc, he⟩
    have hmw : X.MemWrites (.thread (gl, kw)) aw bsw := Or.inl ⟨pcw, hget⟩
    have key := read_byte_of_last_write_ordered hX hmr hi hmw hcovw hv hall
    exact key
  refine ⟨s, u, q, jj, gl, kw, pcw, aw, bsw, hq, hjj, ⟨hl', hsz⟩, ?_, hget, hatw, ⟨hawl, hawz⟩,
    hv1, hu', ?_, hbytes⟩
  · rw [hgl]; simp only [idxLane, hlane]
  · rw [hcw, hσ0]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The coordinate words the TMA lane reads are 32-bit words

Each byte `i` of a coordinate word the TMA lane reads is the byte of an index lane's write of four
bytes (`coord_read_byte`), the bytes of a 32-bit value (`index_wr_bits`), so the word rebuilds
(`rebuild_bits32`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The TMA warp's reads rebuild 32-bit words.** -/
theorem coord_words_bits (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hN : CoordInputs L X) : CoordWordsBits L X := by
  intro g k pc a bs he hat
  obtain ⟨-, s, ⟨q, hq, jj, hjj, hl', hsz⟩, -⟩ := tma_rdUse hp hX hFw he hat
  have hlen : bs.length = a.size := ((hX.rf (.thread (g, k)) a bs (Or.inl ⟨pc, he⟩)).1)
  refine rebuild_bits32 (by omega) fun i hi => ?_
  obtain ⟨s', u, q', jj', gw, kw, pcw, aw, bsw, hq', hjj', ⟨hl2, hs2⟩, -, hget, hatw,
    ⟨hawl, hawz⟩, -, -, -, hbytes⟩ := coord_read_byte hp hX hFw hR hI hB hN he hat
  have hbyte := hbytes i (by omega)
  rcases index_wr_bits hp hX hFw hget hatw with ⟨z, hz, -⟩ | ⟨z, -, h1⟩
  · refine ⟨z, ?_⟩
    rw [hbyte, wbyte, hz]
    have hd : (a.loc.at i).addr - aw.loc.addr = i := by
      rw [hl2, hawl]
      simp only [Loc.at, wsLoc]
      omega
    rw [hd]
    simp [Value.toBytes, Value.bytes, Value.byteAt, hi]
  · omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The word a coordinate read returns is the index lane's stored word

The four bytes a coordinate read of the TMA lane returns are the bytes of one 32-bit write of the
index lane `2 q + jj / 2` (`coord_read_byte` at every byte), so the read's word is the written
word `z` (`coord_read_val`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A coordinate read returns the word of the write it reads.** -/
theorem coord_read_val (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hN : CoordInputs L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hat : MbarRow.TmaAt L g pc) :
    ∃ (s : Fin 4) (u q jj gw kw pcw : Nat) (aw : Acc) (z : BitVec 64), q < 16 ∧ jj < 4 ∧
      MemRow.WsAcc L (g / L.block) (221728 + 256 * s.val + 16 * q + 4 * jj) 4 a ∧
      gw = g / L.block * L.block + 224 + (2 * q + jj / 2) ∧
      X.get (gw, kw) = some ⟨pcw, .wr aw (Value.bits 32 z).toBytes⟩ ∧ MbarRow.IndexAt L gw pcw ∧
      aw.size = 4 ∧
      okPolls (mbarLoc L (g / L.block) (.coordReady s)) ((X.tr g).take k) = u + 1 ∧
      ((X.tr gw).take kw).countP idxWr =
        (2 + if (L.tidOf gw).x % 4 = 0 then 1 else 0) * (4 * u + s.val) + jj % 2 ∧
      rdVal ⟨pc, .rd a bs⟩ = .bits 32 z := by
  obtain ⟨s, u, q, jj, gw, kw, pcw, aw, bsw, hq, hjj, ⟨hl, hsz⟩, hgw, hget, hatw, ⟨hawl, hawz⟩,
    hv1, -, hcnt, hbytes⟩ := coord_read_byte hp hX hFw hR hI hB hN he hat
  have hlen : bs.length = a.size := ((hX.rf (.thread (g, k)) a bs (Or.inl ⟨pc, he⟩)).1)
  rcases index_wr_bits hp hX hFw hget hatw with ⟨z, hz, -⟩ | ⟨z, -, h1⟩
  · have hbs : bs = (Value.bits 32 z).toBytes.map some := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < 4
      · rw [hbytes i (by omega), wbyte, hz]
        have hd : (a.loc.at i).addr - aw.loc.addr = i := by
          rw [hl, hawl]
          simp only [Loc.at, wsLoc]
          omega
        rw [hd, List.getElem?_map, List.getElem?_eq_getElem
          (l := (Value.bits 32 z).toBytes) (by simp [Value.toBytes, Value.bytes, hi])]
        rfl
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
        simp [Value.toBytes, Value.bytes]
        omega
    refine ⟨s, u, q, jj, gw, kw, pcw, aw, z, hq, hjj, ⟨hl, hsz⟩, hgw, ?_, hatw, hawz, hv1, hcnt, ?_⟩
    · rw [← hz]; exact hget
    · simp only [rdVal]
      rw [hbs, PTX.V5.Core.rebuild_scalar (by simp [Value.bytes]) (by simp [Value.byteAt])]
      rfl
  · omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end

section
section

-- domain: valid-rows
public section

/-! # The bytes a gather writes

A notified gather4 load of the TMA lane (`TmaAt`, a tensor issue) has written every slot
`(x, y, z)` of its box with column `x < 132` (`gather_byte`). With the coordinate words good
(`GatherRowsGood`, `Iface/GatherRows.lean`) the byte is the zero fill `(bits 32 0, z)` (row word
`-1`) or byte `4 x + z` of the physical row of a selected slot (`rowBytes`), the byte `Pre`
gives the cache (`kvInput`, `extraKvInput`; no write covers it, `load_source`). The slot's shared
byte is `576 y + 4 x + z` after the box's base (`gather_writeLoc`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX TensorDescriptor GatherBox

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The byte `k` of row `r` of a cache, as the byte the tensor load copies. -/
@[expose]
def rowByte (P : Params) (extra : Bool) (r k : Nat) : Byte :=
  (.bits 8 (BitVec.ofNat 64 (cacheByte P extra r k)), 0)

/-- The length of an extra row is at most `extra_topk`. -/
theorem extraLen_le (hp : Pre P L m) {e : Nat} (he : e < P.b) :
    P.extraTopkLen e ≤ P.extra_topk := by
  have h := hp.paramExtraTopkLen
  cases hb : P.extraTopkLenBase with
  | none => rw [hb] at h; exact (h.2 e he).le
  | some x =>
    rw [hb] at h
    obtain ⟨-, -, hm⟩ := h
    exact (hm e he 0 (by decide)).2 e he

/-- A selected slot's row is a row of its cache, and the cache's rows are non-empty. -/
theorem slotRow_lt (hp : Pre P L m) {e q : Nat} (he : e < P.b) (hq : q < P.s_q) {extra : Bool}
    {j : Nat} (hv : slotValid P e q extra j) :
    slotRow P e q extra j < cacheRows P extra := by
  have rowOf_lt : ∀ {blocks stride page : Nat} {idx : Int}, 0 < page → page ≤ stride / 528 →
      idx.toNat < blocks * page →
      tokenRow page stride idx < blocks * (stride / 528) := by
    intro blocks stride page idx hp0 hpage hidx
    have hblock : idx.toNat / page < blocks := (Nat.div_lt_iff_lt_mul hp0).2 hidx
    have hlocal := Nat.mod_lt idx.toNat hp0
    unfold tokenRow
    calc
      _ < (idx.toNat / page + 1) * (stride / 528) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  cases extra
  · have hr := (hp.idxRange e he q hq j hv).2
    have := hp.pageFits
    simp only [slotRow, cacheRows, Bool.false_eq_true, ↓reduceIte]
    exact rowOf_lt hp.pagePos (by omega) hr
  · have hr := (hp.extraIdxRange e he q hq j hv).2
    have hlen : j < P.extraTopkLen e := hv.1
    have hpos : 0 < P.extra_topk := by have := extraLen_le hp he; omega
    obtain ⟨hp0, -, -, hfit⟩ := hp.extraPos hpos
    simp only [slotRow, cacheRows, ↓reduceIte]
    exact rowOf_lt hp0 (by omega) hr

/-- **The bytes of a notified gather, for one cache's map** (`base`, `blocks`, `stride`): slot
`(x, y, z)`, `x < 132`, is written; its byte is the zero fill when the row word is `-1` and the
cache's byte `4 x + z` of row `r` when the row word is a row of the cache. -/
private theorem byte_core (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) {base blocks stride : Nat} {cls : AllocationClass}
    {cb : Nat → Nat → Nat}
    (hin : ∀ r < blocks * (stride / 528), ∀ byte < 528,
      m ⟨.global, 0, base + r * 528 + byte⟩ =
        some (some (Value.bits 8 (BitVec.ofNat 64 (cb r byte)), 0)))
    {g k a : Nat} {o : TensorCopy.Observation}
    (hiss : X.TensorIssue (g, k) a o.spec) (ho : X.tensor (g, k) = some o)
    (hn : o.effects.notified = true)
    (hD : (⟨o.spec.outer, o.spec.descriptor⟩ : Σ n, Descriptor n) =
      ⟨1, (encodeKv base blocks stride cls).fourRows⟩)
    {ys : Fin 4 → Int} (hr : o.spec.rows = some ys) (h0 : o.spec.origin 0 = 0)
    {x y z : Nat} (hx : x < 132) (hy : y < 4) (hz : z < 4)
    (hgood : ys ⟨y, hy⟩ = -1 ∨ ∃ r : Nat, ys ⟨y, hy⟩ = r ∧ r < blocks * (stride / 528)) :
    ∃ byte, TensorCopy.writeByte o x y z = some byte ∧
      (ys ⟨y, hy⟩ = -1 → byte = (.bits 32 0, z)) ∧
      ∀ r : Nat, ys ⟨y, hy⟩ = r → r < blocks * (stride / 528) →
        byte = (.bits 8 (BitVec.ofNat 64 (cb r (4 * x + z))), 0) := by
  obtain ⟨-, hok, -⟩ := hX.tensor _ o ho
  rcases hgood with h | ⟨r, hrr, hlt⟩
  · obtain ⟨slot, hsl, hsrc⟩ := spec_source_fill hD hr (x := x) (by omega) hy hz h
    obtain ⟨c, hc⟩ := hok.complete hn slot
    have hct : c = .filled .zero .u32 z := by
      have := hok.writes slot c hc
      rw [hsrc] at this
      exact this
    refine ⟨(.bits 32 0, z), ?_, fun _ => rfl, fun r hrr _ => ?_⟩
    · simp only [TensorCopy.writeByte, hsl, Option.bind_some, hc, hct]
      rfl
    · rw [h] at hrr
      omega
  · obtain ⟨slot, hsl, hsrc⟩ := spec_source_global hD hr h0 hx hy hz hrr hlt
    obtain ⟨c, hc⟩ := hok.complete hn slot
    obtain ⟨byte, hread, hct⟩ : ∃ byte, o.effects.read slot = some byte ∧ c = .copied byte := by
      have := hok.writes slot c hc
      rw [hsrc] at this
      exact this
    have hl : TensorCopy.readLoc o.spec x y z =
        some ⟨.global, 0, base + r * 528 + 4 * x + z⟩ := by
      rw [TensorCopy.readLoc_source, hsl]
      simp only [Option.bind_some, hsrc]
    have hrb : TensorCopy.readByte o x y z = some byte := by
      simp only [TensorCopy.readByte, hsl, Option.bind_some, hread]
    obtain ⟨-, hnw⟩ := load_source hp hX hFw hnu hiss hsrc
    have hm := hin r hlt (4 * x + z) (by omega)
    have hv := tensor_readByte_of_initial hX ho hiss hl hrb
      (by simpa only [Nat.add_assoc] using hm) hnw
    have hval : byte = (.bits 8 (BitVec.ofNat 64 (cb r (4 * x + z))), 0) := hv
    refine ⟨byte, ?_, fun h => ?_, fun r' hr' _ => ?_⟩
    · simp only [TensorCopy.writeByte, hsl, Option.bind_some, hc, hct]
      rfl
    · rw [h] at hrr
      omega
    · have : r' = r := by omega
      subst this
      exact hval

/-- The bytes of a notified gather through the main (`extra = false`) or extra cache's map. -/
theorem gather_byte_map (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) (extra : Bool)
    (hex : extra = true → P.extra_topk ≠ 0)
    {g k a : Nat} {o : TensorCopy.Observation}
    (hiss : X.TensorIssue (g, k) a o.spec) (ho : X.tensor (g, k) = some o)
    (hn : o.effects.notified = true)
    (hD : (⟨o.spec.outer, o.spec.descriptor⟩ : Σ n, Descriptor n) = gatherMap P extra)
    {ys : Fin 4 → Int} (hr : o.spec.rows = some ys) (h0 : o.spec.origin 0 = 0)
    {x y z : Nat} (hx : x < 132) (hy : y < 4) (hz : z < 4)
    (hgood : ys ⟨y, hy⟩ = -1 ∨ ∃ r : Nat, ys ⟨y, hy⟩ = r ∧ r < cacheRows P extra) :
    ∃ byte, TensorCopy.writeByte o x y z = some byte ∧
      (ys ⟨y, hy⟩ = -1 → byte = (.bits 32 0, z)) ∧
      ∀ r : Nat, ys ⟨y, hy⟩ = r → r < cacheRows P extra →
        byte = rowByte P extra r (4 * x + z) := by
  cases extra
  · exact byte_core hp hX hFw hnu (cb := fun r b => (P.kvByte r b).val) hp.kvInput hiss ho hn hD
      hr h0 hx hy hz hgood
  · have hne := hex rfl
    exact byte_core hp hX hFw hnu (cb := fun r b => (P.extraKvByte r b).val) hp.extraKvInput hiss
      ho hn hD hr h0 hx hy hz hgood

/-- **A gather reads through a cache map**: its descriptor is the four-row form of the main
cache's map, or of the extra cache's when the extra cache is on. -/
theorem gather_enc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc a : Nat} {s : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue a s⟩) (hat : MbarRow.TmaAt L g pc) :
    (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) = gatherMap P false ∨
      (P.extra_topk ≠ 0 ∧ (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) = gatherMap P true) := by
  obtain ⟨d0, hd, hK⟩ := tma_gather_map hp hX hFw he hat rfl
  have hd' : s.descriptor = d0.fourRows := hd
  rcases hK with h | ⟨hne, h⟩
  · have := congrArg (fun y : Σ n, Descriptor n => (⟨y.1, y.2.fourRows⟩ : Σ n, Descriptor n)) h
    simp only at this
    refine .inl ?_
    rw [hd']
    exact this
  · have := congrArg (fun y : Σ n, Descriptor n => (⟨y.1, y.2.fourRows⟩ : Σ n, Descriptor n)) h
    simp only at this
    refine .inr ⟨hne, ?_⟩
    rw [hd']
    exact this

/-- **The fill of a gather is the `.u32` zero.** -/
theorem gather_fill (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc a : Nat} {s : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue a s⟩) (hat : MbarRow.TmaAt L g pc) :
    s.descriptor.fill = .zero ∧ s.descriptor.format = .u32 := by
  rcases gather_enc hp hX hFw he hat with h | ⟨-, h⟩
  · exact spec_fill (base := P.kvBase) (blocks := P.numBlocks) (stride := P.blockStride)
      (cls := P.kvClass) h
  · exact spec_fill (base := P.extraKvBase) (blocks := P.extraNumBlocks)
      (stride := P.extraBlockStride) (cls := P.extraKvClass) h

/-- **The bytes of a gather** (`GatherRowsGood`): a notified gather of the TMA lane has written
every slot `(x, y, z)` with `x < 132`; the byte is the zero fill `(bits 32 0, z)` or byte
`4 x + z` of the physical row of a selected slot. -/
theorem gather_byte (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : NoUbInner L X) (hG : GatherRowsGood P L X) {g k pc a : Nat}
    {s : TensorCopy.Spec} {o : TensorCopy.Observation}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue a s⟩) (hat : MbarRow.TmaAt L g pc)
    (ho : X.tensor (g, k) = some o) (hn : o.effects.notified = true) {x y z : Nat}
    (hx : x < 132) (hy : y < 4) (hz : z < 4) :
    ∃ byte, TensorCopy.writeByte o x y z = some byte ∧
      (byte = (.bits 32 0, z) ∨ ∃ e < P.b, ∃ q < P.s_q, ∃ extra j, slotValid P e q extra j ∧
        byte = rowByte P extra (slotRow P e q extra j) (4 * x + z)) := by
  have hs : o.spec = s := by
    obtain ⟨⟨addr, pc', hiss⟩, -, -⟩ := hX.tensor _ o ho
    rw [he] at hiss
    obtain ⟨-, hk⟩ := Event.mk.inj (Option.some.inj hiss)
    exact (Kind.tensorIssue.inj hk).2.symm
  obtain ⟨h0, ys, hr, hgood⟩ := hG he hat
  have hmap := gather_enc hp hX hFw he hat
  subst hs
  have hiss : X.TensorIssue (g, k) a o.spec := ⟨pc, he⟩
  rcases hgood ⟨y, hy⟩ with h | ⟨e, he', q, hq, extra, j, hv, hD, hrow⟩
  · obtain ⟨extra, hex, hD⟩ : ∃ extra : Bool, (extra = true → P.extra_topk ≠ 0) ∧
        (⟨o.spec.outer, o.spec.descriptor⟩ : Σ n, Descriptor n) = gatherMap P extra := by
      rcases hmap with h | ⟨hne, h⟩
      · exact ⟨false, (fun h => by cases h), h⟩
      · exact ⟨true, fun _ => hne, h⟩
    obtain ⟨byte, hw, hfill, -⟩ := gather_byte_map hp hX hFw hnu extra hex hiss ho hn hD hr h0 hx hy
      hz
      (.inl h)
    exact ⟨byte, hw, .inl (hfill h)⟩
  · have hex : extra = true → P.extra_topk ≠ 0 := by
      intro hextra
      subst hextra
      have hlen : j < P.extraTopkLen e := hv.1
      have := extraLen_le hp he'
      omega
    have hlt := slotRow_lt hp he' hq hv
    obtain ⟨byte, hw, -, hval⟩ := gather_byte_map hp hX hFw hnu extra hex hiss ho hn hD hr h0 hx hy
      hz
      (.inr ⟨slotRow P e q extra j, hrow, hlt⟩)
    exact ⟨byte, hw, .inr ⟨e, he', q, hq, extra, j, hv, hval _ hrow hlt⟩⟩

/-- **The shared byte of a gather's slot**: `576 y + 4 x + z` after the box's base. -/
theorem gather_writeLoc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc a : Nat} {s : TensorCopy.Spec}
    (he : X.get (g, k) = some ⟨pc, .tensorIssue a s⟩) (hat : MbarRow.TmaAt L g pc) {x y z : Nat}
    (hx : x < 144) (hy : y < 4) (hz : z < 4) :
    TensorCopy.writeLoc s x y z = some (s.sharedBase.at (576 * y + 4 * x + z)) := by
  rcases gather_enc hp hX hFw he hat with h | ⟨-, h⟩
  · exact spec_writeLoc (base := P.kvBase) (blocks := P.numBlocks) (stride := P.blockStride)
      (cls := P.kvClass) h hx hy hz
  · exact spec_writeLoc (base := P.extraKvBase) (blocks := P.extraNumBlocks)
      (stride := P.extraBlockStride) (cls := P.extraKvClass) h hx hy hz

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: consistent
public section

/-! # The slot of every gather row

`gather_slot`: as `gather_rows_good` (the same read of the index lane's coordinate store), but
keeping which slot: row `i` of gather `q` of block `r` is the word of the lane `2 q + i / 2`'s
element `i % 2` of block `r`, the position `64 r + 4 q + i` of the cache's index array, rebased
on the main cache's blocks for an extra block. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow PTX.ClusterTrace PTX.Kit

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem cpc_inj {a b : Nat} (ha : a < 16) (hb : b < 16)
    (h : coordLoadPc a = coordLoadPc b) : a = b := by
  simp only [coordLoadPc] at h
  split_ifs at h <;> omega

private theorem origBlocks_eq (P : Params) (e : Nat) :
    w0OrigBlocks P e = FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen e) := by
  unfold w0OrigBlocks FlashMlaSparseDecodeH64.numOrigBlocks FlashMlaSparseDecodeH64.origPadded
    FlashMlaSparseDecodeH64.ceilToMultiple FlashMlaSparseDecodeH64.topkBlock
  omega

/-- **Every gather's row words name the block's slots.** -/
theorem gather_slot (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hN : CoordInputs L X) : GatherSlot P L X := by
  intro g k pc a s he hat
  have hW : CoordWordsBits L X := coord_words_bits hp hX hFw hR hI hB hN
  obtain ⟨q, hq, hpcq, h0, ys, hys, hyj⟩ := tma_gather_rows hp hX hFw hW he hat
  obtain ⟨q2, hq2, r, hpcg, hcnt, hmain, hextra⟩ :=
    tma_gatherBlk hp hX hFw (e := ⟨pc, .tensorIssue a s⟩) he hat rfl
  have hqq : q2 = q := by
    have h := hpcg.symm.trans hpcq
    simp only [gatherPc] at h
    split_ifs at h <;> omega
  rw [hqq] at hcnt
  have hM := origBlocks_eq P (ctaidY L g)
  have hdesc : (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
      gatherMap P (w0BlockExtra P (ctaidY L g) r) := by
    by_cases hlt : r < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))
    · have : w0BlockExtra P (ctaidY L g) r = false := by
        simp only [w0BlockExtra, hM, decide_eq_false_iff_not]; omega
      rw [this]; exact hmain hlt
    · have : w0BlockExtra P (ctaidY L g) r = true := by
        simp only [w0BlockExtra, hM, decide_eq_true_iff]; omega
      rw [this]; exact hextra (by omega)
  have hq16 : q = q2 := hqq.symm
  refine ⟨q, hq, r, hpcq, hcnt, h0, hdesc, ys, hys, fun i => ?_⟩
  have hlen : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  have hnoub : ∀ i f, i < k → (X.tr g)[i]? = some f → 2165 ≤ f.pc → f.pc ≤ 2330 →
      ∀ fl, f.kind ≠ .ub fl := fun i f hi hf h1 h2 => tma_prefix_noUb hX he hi hf h1 h2
  have hrdE : ∀ (i : Nat) (f : Event), (X.tr g)[i]? = some f → tmaRd f = true →
      ∃ pc' a' bs', f = ⟨pc', .rd a' bs'⟩ ∧ 2165 ≤ pc' ∧ pc' ≤ 2330 := by
    intro i f hf hr
    obtain ⟨pc', kd⟩ := f
    cases kd <;> simp [tmaRd] at hr
    rename_i a' bs'
    exact ⟨pc', a', bs', rfl, hr⟩
  have hwarp := hat.1
  -- the reads of a quadruple of the gather's block
  have hblkOf : ∀ i f, i < k → (X.tr g)[i]? = some f → tmaRd f = true →
      ∃ r' q' j', q' < 16 ∧ j' < 4 ∧ f.pc = coordLoadPc q' ∧
        ((X.tr g).take i).countP tmaRd = 64 * r' + 4 * q' + j' := by
    intro i f hi hf hr
    obtain ⟨pc', a', bs', rfl, h1, h2⟩ := hrdE i f hf hr
    obtain ⟨r', q', j', hq', hj', hpq, hc', -⟩ :=
      tma_rdBlock hp hX hFw (g := g) (k := i) hf ⟨hwarp, by omega, by omega⟩
    exact ⟨r', q', j', hq', hj', hpq, hc'⟩
  have hldRd : ∀ i f, i < k → (X.tr g)[i]? = some f → f.pc = coordLoadPc q → tmaRd f = true := by
    intro i f hi hf hpc
    have hr : 2165 ≤ f.pc ∧ f.pc ≤ 2330 := by
      rw [hpc]; unfold coordLoadPc; split_ifs <;> omega
    exact tma_coordRd hp hX hFw hf hq hpc (hnoub i f hi hf hr.1 hr.2)
  have hbnd : (if q = 15 then 64 else 4 * q + 8) ≥ 4 * q + 4 ∧
      (if q = 15 then 64 else 4 * q + 8) ≤ 64 := by split_ifs <;> omega
  have hrun := lastAt_run (X := X) (g := g) (k := k) (p := coordLoadPc q) (c0 := 64 * r + 4 * q)
    (isR := tmaRd) hlen hldRd ?_ ?_
  rotate_left
  · intro j hj
    obtain ⟨kr, f, hkr, hf, hrd, hc⟩ :=
      exists_occ (X.tr g) tmaRd k (64 * r + 4 * q + j) (by omega)
    obtain ⟨r', q', j', hq', hj', hpq, hc'⟩ := hblkOf kr f hkr hf hrd
    have hqq : q' = q := by omega
    subst hqq
    exact ⟨kr, f, hkr, hf, hpq, hrd, by omega⟩
  · intro i f hi hf hpc
    have hr := hldRd i f hi hf hpc
    obtain ⟨r', q', j', hq', hj', hpq, hc'⟩ := hblkOf i f hi hf hr
    have hqq : q' = q := cpc_inj hq' hq (hpq.symm.trans hpc)
    subst hqq
    have := countP_take_lt_at hi hf hr (p := tmaRd)
    omega
  obtain ⟨kr, f, hkr, hf, hpcf, hrd, hc, hl⟩ := hrun i.val i.isLt
  have hwdv : (coordWords X g k q).getD i.val (.pred false) = rdVal f := by
    simp [coordWords, List.getD_eq_getElem?_getD, List.getElem?_map, hl]
  have hy := hyj i
  rw [hwdv] at hy
  obtain ⟨pc', a', bs', rfl, h1, h2⟩ := hrdE kr f hf hrd
  have hatT : MbarRow.TmaAt L g pc' := ⟨hwarp, by omega, by omega⟩
  obtain ⟨s', u, q', jj, gw, kw, pcw, aw, z, hq', hjj, ⟨hl1, -⟩, hgw, hgetw, hatw, hawz, hv1,
    hcw, hrv⟩ := coord_read_val hp hX hFw hR hI hB hN hf hatT
  obtain ⟨r1, q1, j1, hq1, hj1, hpq1, hc1, ⟨hl2, -⟩, hv2⟩ :=
    tma_rdBlock hp hX hFw hf hatT
  have hqq : q1 = q := cpc_inj hq1 hq (hpq1.symm.trans hpcf)
  subst hqq
  have hrr : r1 = r := by omega
  have hjj1 : j1 = i.val := by omega
  subst hrr hjj1
  -- the read's ring slot and use are the block's
  have hlocE := hl1.symm.trans hl2
  simp only [wsLoc, Loc.mk.injEq, true_and] at hlocE
  have hsl4 : s'.val = r1 % 4 := by omega
  have hq4 : q' = q1 := by omega
  have hjjE : jj = i.val := by omega
  have hsl : s' = MbarRow.slot4 r1 := Fin.ext hsl4
  subst hsl
  have hu : u = r1 / 4 := by omega
  obtain ⟨hpcw, rw_, el, z', helt, hcntw, hbsw, h2471, h2560⟩ :=
    index_coordStore hp hX hFw hgetw hatw hawz
  have hzE : z' = z := by
    have := congrArg (fun l => l[0]?) hbsw
    simp [Value.toBytes, Value.bytes, Value.byteAt] at this
    exact this.symm
  subst hzE
  have hrwE : rw_ = r1 ∧ el = jj % 2 := by
    by_cases hsig : (L.tidOf gw).x % 4 = 0 <;>
      simp only [hsig, ite_true, ite_false] at hcw hcntw <;> omega
  obtain ⟨hrwE, hel2E⟩ := hrwE
  subst hrwE
  have hcta : gw / L.block = g / L.block := by
    rw [hgw, hp.block]; omega
  have hcX : ctaidX L gw = ctaidX L g := by simp only [ctaidX, ctaOf, hcta]
  have hcY : ctaidY L gw = ctaidY L g := by simp only [ctaidY, ctaOf, hcta]
  obtain ⟨hxlt, hylt⟩ := ctaid_lt hp g
  have hy' : ys i = wordInt (.bits 32 z') := by rw [hy, hrv]
  have hlane : tidOf L gw % 32 = 2 * q1 + i.val / 2 := by
    rw [tidOf_eq hp, hgw, hp.block]; omega
  rw [hlane] at h2471 h2560
  have hel2' : el = i.val % 2 := by omega
  subst hel2'
  have hpos : 2 * (2 * q1 + i.val / 2) + i.val % 2 = 4 * q1 + i.val := by omega
  change SlotRowWord P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) rw_)
    (w0BlockSlot P (ctaidY L g) rw_ (4 * q1 + i.val)) (ys i)
  unfold SlotRowWord
  rcases hpcw with rfl | rfl
  · obtain ⟨hlt, hsw⟩ := h2471 rfl
    rw [hcX, hcY] at hsw
    rw [hcY] at hlt
    have hex : w0BlockExtra P (ctaidY L g) rw_ = false := by
      simp only [w0BlockExtra, hM, decide_eq_false_iff_not]; omega
    have hsl : w0BlockSlot P (ctaidY L g) rw_ (4 * q1 + i.val) =
        64 * rw_ + 2 * (2 * q1 + i.val / 2) + i.val % 2 := by
      simp only [w0BlockSlot, hex, Bool.false_eq_true, ↓reduceIte]; omega
    rw [hex, hsl]
    refine ⟨?_, fun hv => hy'.trans (hsw.2 hv)⟩
    rcases hsw.1 with h | ⟨hv, hrow⟩
    · exact .inl (hy'.trans h)
    · exact .inr ⟨hv, hy'.trans hrow⟩
  · obtain ⟨hge, hsw⟩ := h2560 rfl
    rw [hcX, hcY] at hsw
    rw [hcY] at hge
    have hex : w0BlockExtra P (ctaidY L g) rw_ = true := by
      simp only [w0BlockExtra, hM, decide_eq_true_iff]; omega
    have hsl : w0BlockSlot P (ctaidY L g) rw_ (4 * q1 + i.val) =
        64 * (rw_ - FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) +
          2 * (2 * q1 + i.val / 2) + i.val % 2 := by
      simp only [w0BlockSlot, hex, hM, ↓reduceIte]; omega
    rw [hex, hsl]
    refine ⟨?_, fun hv => hy'.trans (hsw.2 hv)⟩
    rcases hsw.1 with h | ⟨hv, hrow⟩
    · exact .inl (hy'.trans h)
    · exact .inr ⟨hv, hy'.trans hrow⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end

section
section

-- domain: valid-rows
public section

/-! # The word a validity read returns is the index lanes' bytes

The four bytes of the validity read at pc 289 of lane `g` in its block `r` are the bytes of four
index lanes' stores (`valid_read_byte`), the bytes of 8-bit words whose bit `c` is the validity of
the slot at position `64 r + 8 o + c` of the main cache (`r` below the main cache's blocks,
`64 (r - M) + 8 o + c` of the extra cache from them on, `index_validByte`), `o = 4 half + jb` the
byte's place. The read's word is the four bytes in little-endian order. -/

/-! # The bytes warpgroup 0 reads from the validity ring

Byte `jb` of the validity read at pc 289 of lane `g` (block `r`, the lane's half `h`) is the byte
`4 h + jb` of slot `r % 4`, the byte written by the index lane `4 (4 h + jb)` of its block `r`
(its store with `3 r + 2` stores before it): the lane's poll of `coordReady` with `r / 4` earlier
ones observes the lane's arrival of the use (`coordReady_observes`), before which the lane made
`3 (r + 1)` stores. The write precedes the read by the ring; every other write of the byte is the
lane's own, of an earlier or later use, or the write itself, so it is the last before the read
(`read_byte_of_last_write_ordered`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow PTX.Kit

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)
include hp hX hFw hR hI hB hN

/-- **A byte the validity read returns is the byte of an index lane's write.** -/
theorem valid_read_byte {g k : Nat} (hal : LaneUbFree X g k) {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨289, .rd a bs⟩) (hat : MbarRow.Wg0At L g 289) {jb : Nat}
    (hjb : jb < 4) :
    ∃ (gl kw pcw : Nat) (aw : Acc) (bsw : List Byte),
      gl = g / L.block * L.block + 224 + 4 * (4 * ((L.tidOf g).x / 32 / 2) + jb) ∧
      X.get (gl, kw) = some ⟨pcw, .wr aw bsw⟩ ∧ MbarRow.IndexAt L gl pcw ∧ aw.size = 1 ∧
      aw.loc = a.loc.at jb ∧
      ((X.tr gl).take kw).countP idxWr = 3 * w0Closed ((X.tr g).take k) + 2 ∧
      bs[jb]? = some (wbyte aw bsw (a.loc.at jb)) := by
  have hat0 := hat
  obtain ⟨s, u, ⟨hl', hsz⟩, hv1, hv2, hcl⟩ := wg0_vmBlk_pre hp hX hFw hal he hat
  have hg := V5.Frame.lt_of_get hX he
  have hblock := hp.block
  obtain ⟨hw4, -⟩ := hat0
  have ht : (L.tidOf g).x < 128 := MemRow.wg0_tid hw4
  have hhalf : (L.tidOf g).x / 32 / 2 < 2 := by omega
  obtain ⟨lane, hlane⟩ : ∃ lane : Fin 32, lane.val = 4 * (4 * ((L.tidOf g).x / 32 / 2) + jb) :=
    ⟨⟨_, by omega⟩, rfl⟩
  obtain ⟨j', pcj, par, acq, sc, hj', hw', hq'⟩ := UnitHandoff.exists_poll (X := X)
    (m := mbarLoc L (g / L.block) (.coordReady s)) (h := g) (f := k) (c := u) (by omega)
  obtain ⟨-, hall⟩ := coordReady_observes hp hX hFw hR hI hB hN hw'
  obtain ⟨ia, pca, sca, hga, hia, -⟩ := hall lane
  have hwarp : warp L (idxLane L (g / L.block) lane) = 7 := by
    simp only [warp, idxLane, tidOf_x_eq hp, hp.block]; omega
  obtain ⟨hcc, hcount⟩ := index_arrCount hp hX hFw hwarp hga
  have hcta : idxLane L (g / L.block) lane / L.block = g / L.block := by
    simp only [idxLane, hblock]; omega
  have htid : (L.tidOf (idxLane L (g / L.block) lane)).x % 32 = lane.val := by
    simp only [idxLane, tidOf_x_eq hp, hblock]; omega
  have htid4 : (L.tidOf (idxLane L (g / L.block) lane)).x % 4 = 0 := by
    simp only [idxLane, tidOf_x_eq hp, hblock]; omega
  rw [hia.trans hq'] at hcount
  simp only [htid4, ↓reduceIte] at hcount
  set gl := idxLane L (g / L.block) lane with hgl
  obtain ⟨kw, pcw, aw, bsw, hkia, hget, hpcw, hcw⟩ :=
    idxWr_event_before (X := X) (gl := gl) (ia := ia) (m := 3 * (4 * u + s.val) + 2)
      (by rw [hcount]; omega)
  have hatw : MbarRow.IndexAt L gl pcw := ⟨hwarp, hpcw.1, by omega⟩
  obtain ⟨s', u', j', hcls, hu', hpl', hcn⟩ := index_wrCount hp hX hFw hget hatw
  rw [hcw] at hcn
  simp only [htid4, ↓reduceIte] at hcn
  rw [hcta] at hu' hpl'
  obtain ⟨hj2, -, hawl, hawz⟩ : j' = 2 ∧ (L.tidOf gl).x % 4 = 0 ∧
      aw.loc = wsLoc L (g / L.block) (221696 + 8 * s'.val + (L.tidOf gl).x % 32 / 4) ∧
      aw.size = 1 := by
    rcases hcls with ⟨j'', hj'', hjj'', -⟩ | ⟨hj2, h4, hws⟩
    · omega
    · rw [hcta] at hws
      exact ⟨hj2, h4, hws⟩
  have hsu : s = s' ∧ u = u' := by
    have h1 := s'.isLt
    have h2 := s.isLt
    refine ⟨Fin.ext (by omega), by omega⟩
  obtain ⟨hs', hu''⟩ := hsu
  subst hs' hu''
  refine ⟨gl, kw, pcw, aw, bsw, ?_, hget, hatw, hawz, ?_, ?_, ?_⟩
  · simp only [hgl, idxLane, hlane]
  · rw [htid] at hawl
    rw [hawl, hl']
    simp only [Loc.at, wsLoc, Loc.mk.injEq, true_and]
    omega
  · rw [hcw, hcl]
  · rw [htid] at hawl
    have hl0 : a.loc.at jb = wsLoc L (g / L.block)
        (221696 + 8 * s.val + 4 * ((L.tidOf g).x / 32 / 2) + jb) := by
      rw [hl']; simp only [Loc.at, wsLoc, Loc.mk.injEq, true_and]; omega
    have hia' : jb < a.size := by omega
    have hcovr : a.Covers (a.loc.at jb) := Acc.covers_at hia'
    have hcovw : aw.Covers (a.loc.at jb) := by
      rw [hl0]
      simp only [Acc.Covers, Loc.InRange, wsLoc, hawl, hawz, true_and]
      constructor <;> omega
    have hLoc : MemRow.LocIn L (g / L.block) .tokenValid (a.loc.at jb) := by
      rw [hl0]
      have := s.isLt
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [wsLoc, Region.lo, Region.size] <;> omega
    have hrd : X.Access (g, k) a false := Or.inl ⟨bs, ⟨289, he⟩, rfl⟩
    have hwr : X.Access (gl, kw) aw true := Or.inr (Or.inl ⟨bsw, ⟨pcw, hget⟩, rfl⟩)
    have hIdx : IdxOf L (g / L.block) gl := ⟨V5.Frame.lt_of_get hX hget, lane, rfl⟩
    have hc0 : (a.loc.at jb).cta = g / L.block := by rw [hl0]; rfl
    obtain ⟨hCons⟩ : Nonempty (ConsOf L X (g / L.block) g) := by
      rcases valid_cls hp hX hFw hN hrd hcovr hLoc with ⟨h, -⟩ | ⟨-, hCons, -⟩
      · cases h
      · rw [hc0] at hCons
        exact ⟨hCons⟩
    have hF := coordReady_handoff hp hX hFw hR hI hB hN (g / L.block) s
    have hE := coordFree_handoff hp hX hFw hR hI hB hN (g / L.block) s
    have hv : ByteCausality L X (a.loc.at jb) (.thread (gl, kw)) (.thread (g, k)) :=
      .direct (.of_base L (hF.baseCausality_of_counts (q := u) hCons hIdx hu'.le (by omega)
        hrd.lt))
    have hsl : validSlotOf L (a.loc.at jb) = s := by
      rw [hl0]; apply Fin.ext
      simp only [validSlotOf, wsLoc]
      have := s.isLt
      omega
    have hall : ∀ w' dst' bytes, X.MemWrites w' dst' bytes → dst'.Covers (a.loc.at jb) →
        w' = .thread (gl, kw) ∨ ByteCausality L X (a.loc.at jb) w' (.thread (gl, kw)) ∨
          ByteCausality L X (a.loc.at jb) (.thread (g, k)) w' := by
      intro w' dst' bytes hw'' hc'
      have hint := hw''.intent
      rcases w' with ⟨g'', k''⟩ | ⟨⟨g'', k''⟩, p'⟩
      · obtain rfl : g'' = gl := valid_ww hp hX hFw hN hint hwr hc' hcovw hLoc
        rcases valid_cls hp hX hFw hN hint hc' hLoc with
          ⟨-, -, -, ⟨pc2, bs2, hget2, hat2⟩, u2, h1, h2⟩ | ⟨hfalse, -⟩
        swap
        · cases hfalse
        rw [hsl, hc0] at h1 h2
        obtain ⟨s2, u2', j2, hcls2, har2, hpo2, hcn2⟩ := index_wrCount hp hX hFw hget2 hat2
        simp only [htid4, ↓reduceIte] at hcn2
        rw [hcta] at har2 hpo2
        obtain ⟨hs2, hj2⟩ : s2 = s ∧ j2 = 2 := by
          rcases hcls2 with ⟨j'', hj'', hjj'', hws⟩ | ⟨hj2, h4, hws⟩
          · rw [hcta] at hws
            obtain ⟨hl2, hz2⟩ := hws
            unfold Acc.Covers at hc'
            rw [hl2, hz2, hl0] at hc'
            simp only [Loc.InRange, wsLoc, true_and] at hc'
            omega
          · rw [hcta, htid] at hws
            obtain ⟨hl2, hz2⟩ := hws
            unfold Acc.Covers at hc'
            rw [hl2, hz2, hl0] at hc'
            simp only [Loc.InRange, wsLoc, true_and] at hc'
            have := s2.isLt
            have := s.isLt
            exact ⟨Fin.ext (by omega), hj2⟩
        subst hs2
        subst hj2
        rw [har2] at h1
        subst h1
        have hiw : ∀ (pc' : Nat) (x : Acc) (y : List Byte), 2332 ≤ pc' → pc' ≤ 2586 →
            idxWr ⟨pc', .wr x y⟩ = true := by
          intro pc' x y h1 h2
          simp [idxWr]
          omega
        rcases lt_trichotomy u2' u with hlt | heq | hgt
        · have hk : k'' < kw := by
            by_contra hn
            have h3 : (List.take kw (X.tr gl)).countP idxWr ≤
                (List.take k'' (X.tr gl)).countP idxWr :=
              (List.take_isPrefix_take.mpr (Or.inl (not_lt.mp hn))).countP_le
            omega
          exact .inr (.inl (.direct (.of_base L (.single (.inl
            (po_of_overlap hint hwr rfl hk ⟨a.loc.at jb, hc', hcovw⟩))))))
        · subst heq
          have hkk : k'' = kw := by
            rcases Nat.lt_or_ge k'' kw with hk | hk
            · have := countP_take_lt_at idxWr (l := X.tr gl) (k' := kw) hk hget2
                (hiw _ _ _ hat2.2.1 (by have := hat2.2.2; omega))
              omega
            · rcases Nat.eq_or_lt_of_le hk with hk | hk
              · exact hk.symm
              · have := countP_take_lt_at idxWr (l := X.tr gl) (k' := k'') hk hget
                  (hiw _ _ _ hpcw.1 hpcw.2)
                omega
          exact .inl (by rw [hkk])
        · refine .inr (.inr (.direct (.of_base L ?_)))
          exact hE.baseCausality_of_counts (q := u) hIdx hCons hv2.le (by omega) hint.lt
      · exfalso
        obtain ⟨i', hi'⟩ := region_thread hp hX hFw (fun b => by simp) (by simp) (by simp) hint hc'
          hLoc
        cases hi'
    have hmr : X.MemReads (.thread (g, k)) a bs := Or.inl ⟨289, he⟩
    have hmw : X.MemWrites (.thread (gl, kw)) aw bsw := Or.inl ⟨pcw, hget⟩
    exact read_byte_of_last_write_ordered hX hmr hia' hmw hcovw hv hall
end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The validity of the slot of byte place `o`, bit `c` of block `r`: the main cache's below the
main cache's blocks, the extra cache's from them on. -/
@[expose]
def maskBit (P : Params) (L : Launch) (g r o c : Nat) : Prop :=
  if r < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g)) then
    slotValid P (ctaidY L g) (ctaidX L g) false (64 * r + 8 * o + c)
  else
    slotValid P (ctaidY L g) (ctaidX L g) true
      (64 * (r - FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) + 8 * o + c)

theorem quad_testBit (a b c d : Nat) (j c' : Nat) (hj : j < 4) (hc : c' < 8) :
    (a % 256 + 256 * (b % 256 + 256 * (c % 256 + 256 * (d % 256)))).testBit (8 * j + c') =
      ([a, b, c, d].getD j 0).testBit c' := by
  interval_cases j <;> interval_cases c' <;>
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega

/-- The four bytes of four 8-bit words rebuild to the little-endian 32-bit word. -/
theorem rebuild_quad (z0 z1 z2 z3 : BitVec 64) :
    ∃ x : BitVec 64, (rebuild 3 [some (Value.bits 8 z0, 0), some (Value.bits 8 z1, 0),
      some (Value.bits 8 z2, 0), some (Value.bits 8 z3, 0)]).toOption.getD (.pred false) =
        .bits 32 x ∧ x.toNat = z0.toNat % 256 + 256 * (z1.toNat % 256 + 256 *
          (z2.toNat % 256 + 256 * (z3.toNat % 256))) := by
  refine ⟨BitVec.ofNat 64 (z0.toNat % 256 + 256 * (z1.toNat % 256 + 256 *
          (z2.toNat % 256 + 256 * (z3.toNat % 256)))), ?_, ?_⟩
  · simp [rebuild, rebuild.halves, rebuildBits, littleEndianBits, byteBits, Value.bitPattern,
      Value.bytes, intByte]
    rfl
  · simp only [BitVec.toNat_ofNat]
    omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)
include hp hX hFw hR hI hB hN

/-- **A byte of the validity read is the byte of the quad's validity bits.** -/
theorem valid_read_bits {g k : Nat} (hal : LaneUbFree X g k) {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨289, .rd a bs⟩) (hat : MbarRow.Wg0At L g 289) {jb : Nat}
    (hjb : jb < 4) :
    ∃ z : BitVec 64, bs[jb]? = some (Value.bits 8 z, 0) ∧
      ∀ c < 8, (z.toNat.testBit c = true ↔
        maskBit P L g (w0Closed ((X.tr g).take k)) (4 * ((L.tidOf g).x / 32 / 2) + jb) c) := by
  have hat0 := hat
  obtain ⟨hw4, -⟩ := hat0
  have ht : (L.tidOf g).x < 128 := MemRow.wg0_tid hw4
  obtain ⟨gl, kw, pcw, aw, bsw, hgl, hget, hatw, hawz, hawl, hcnt, hbyte⟩ :=
    valid_read_byte hp hX hFw hR hI hB hN hal he hat hjb
  obtain ⟨hpc, r', z, hcn, hm4, hbsw, h74, h63⟩ := index_validByte hp hX hFw hget hatw hawz
  have hr' : r' = w0Closed ((X.tr g).take k) := by omega
  subst hr'
  refine ⟨z, ?_, ?_⟩
  · rw [hbyte, hbsw]
    simp only [wbyte, hawl, Nat.sub_self, Value.toBytes, Value.bytes, Value.byteAt]
    simp
  · intro c hc
    have hcta : ctaOf L gl = ctaOf L g := by
      simp only [ctaOf, hgl, hp.block]
      omega
    have ho : tidOf L gl % 32 / 4 = 4 * ((L.tidOf g).x / 32 / 2) + jb := by
      rw [tidOf_eq hp, hgl, hp.block]
      omega
    have hy : ctaidY L gl = ctaidY L g := by simp only [ctaidY, hcta]
    have hx : ctaidX L gl = ctaidX L g := by simp only [ctaidX, hcta]
    rw [hy, hx, ho] at h74 h63
    rcases hpc with h | h
    · obtain ⟨hlt, hb⟩ := h74 h
      simp only [maskBit, hlt, ↓reduceIte]
      exact hb c hc
    · obtain ⟨hge, hb⟩ := h63 h
      simp only [maskBit, show ¬ _ < _ from not_lt.mpr hge, ↓reduceIte]
      exact hb c hc

/-- **The word a validity read returns**: bit `i` is the validity of the slot at position
`64 r + 32 half + i` of the block's cache. -/
theorem valid_read_word {g k : Nat} (hal : LaneUbFree X g k) {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨289, .rd a bs⟩) (hat : MbarRow.Wg0At L g 289) :
    ∃ x : BitVec 64, (rebuild 3 bs).toOption.getD (.pred false) = .bits 32 x ∧
      x.toNat < 2 ^ 32 ∧ ∀ i < 32, (x.toNat.testBit i = true ↔
        maskBit P L g (w0Closed ((X.tr g).take k)) (4 * ((L.tidOf g).x / 32 / 2) + i / 8)
          (i % 8)) := by
  obtain ⟨s, u, ⟨-, hsz⟩, -⟩ := wg0_vmBlk_pre hp hX hFw hal he hat
  have hlen : bs.length = a.size := (hX.rf (.thread (g, k)) a bs (Or.inl ⟨289, he⟩)).1
  rw [hsz] at hlen
  obtain ⟨z0, h0, b0⟩ := valid_read_bits hp hX hFw hR hI hB hN hal he hat (jb := 0) (by omega)
  obtain ⟨z1, h1, b1⟩ := valid_read_bits hp hX hFw hR hI hB hN hal he hat (jb := 1) (by omega)
  obtain ⟨z2, h2, b2⟩ := valid_read_bits hp hX hFw hR hI hB hN hal he hat (jb := 2) (by omega)
  obtain ⟨z3, h3, b3⟩ := valid_read_bits hp hX hFw hR hI hB hN hal he hat (jb := 3) (by omega)
  rcases bs with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, ys⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  subst h0 h1 h2 h3
  obtain ⟨x, hx, hxn⟩ := rebuild_quad z0 z1 z2 z3
  refine ⟨x, hx, by omega, fun i hi => ?_⟩
  have hj : i / 8 < 4 := by omega
  have hc : i % 8 < 8 := by omega
  have e := quad_testBit z0.toNat z1.toNat z2.toNat z3.toNat (i / 8) (i % 8) hj hc
  rw [show 8 * (i / 8) + i % 8 = i by omega, ← hxn] at e
  rw [e]
  have hb : ∀ j < 4, ∀ c < 8,
      (([z0.toNat, z1.toNat, z2.toNat, z3.toNat].getD j 0).testBit c = true ↔
      maskBit P L g (w0Closed ((X.tr g).take k)) (4 * ((L.tidOf g).x / 32 / 2) + j) c) := by
    intro j hj c hc
    interval_cases j
    · simpa using b0 c hc
    · simpa using b1 c hc
    · simpa using b2 c hc
    · simpa using b3 c hc
  exact hb (i / 8) hj (i % 8) hc

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The masks a lane of warpgroup 0 read (valid rows)

`mask_read`: the mask word of every finished block `t` of a lane at its epilogue is its last
validity read at pc 289 (`W0Ok.mask`: a 32-bit word, so the block has one), and that read is made
with `t` blocks closed (the block is the `t`-th closed, `w0Fin_block_of_close`), so its word's bit
`i` is the validity of the slot `32 half + i` of the block `t` (`valid_read_word`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem w0OrigBlocks_numOrig (P : Params) (e : Nat) :
    w0OrigBlocks P e = FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen e) := by
  unfold w0OrigBlocks FlashMlaSparseDecodeH64.numOrigBlocks FlashMlaSparseDecodeH64.origPadded
    FlashMlaSparseDecodeH64.ceilToMultiple FlashMlaSparseDecodeH64.topkBlock
  omega

/-- **The masks a lane read** (valid rows). -/
theorem mask_read (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hN : CoordInputs L X) (hnu : ¬ HasUb X) (hV : W0Rows P L X) : MaskRead P L X hV := by
  intro g k e hg he hpc t seg hseg i hi
  have hw : warp L g < 4 := wg0_warp_of_pc hp hX hFw hnu he (by omega)
  have hv : W0Trace P X g := hV g hg (by simp only [warp] at hw; omega)
  have hk : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hno := w0_noEarly hp hX hFw hnu hw k
  have hW := (hv.1 k hk.le).1 seg (List.mem_of_getElem? hseg)
  obtain ⟨n, hn, hmw⟩ := hW.mask
  -- the last validity read of the block
  obtain ⟨v, hlast⟩ : ∃ v, w0Last w0RdVal [289] seg = some v := by
    cases hl : w0Last w0RdVal [289] seg with
    | some v => exact ⟨v, rfl⟩
    | none => simp [w0Words, hl] at hmw
  have hmwv : (w0Words seg).mw = v := by simp [w0Words, hlast]
  obtain ⟨f, hfseg, hf289, hfv⟩ : ∃ f ∈ seg, f.pc = 289 ∧ w0RdVal f = some v := by
    unfold w0Last at hlast
    have hmem := List.mem_of_getLast? hlast
    obtain ⟨f, hf, hfe⟩ := List.mem_filterMap.mp hmem
    refine ⟨f, hf, ?_, ?_⟩
    · by_contra hne
      simp [hne] at hfe
    · simpa [show f.pc = 289 by by_contra hne; simp [hne] at hfe] using hfe
  -- the block's closing event and the read's index
  obtain ⟨K0, c0, hc0, hpc0, hK0lt, hlen0, rfl, hev⟩ := w0_seg_events hp hX hFw hw hseg hnu
  obtain ⟨j, hjK, hgetj, hclj⟩ := hev f hfseg
  obtain ⟨pcf, kdf⟩ := f
  simp only at hf289
  subst hf289
  obtain ⟨a, bs, rfl⟩ : ∃ a bs, kdf = .rd a bs := by
    cases kdf <;> simp [w0RdVal] at hfv ⊢
  have hatf : MbarRow.Wg0At L g 289 := ⟨hw, by omega, by omega⟩
  obtain ⟨x, hx, -, hbits⟩ := valid_read_word hp hX hFw hR hI hB hN
    (noUbBefore_of_noUb hnu) hgetj hatf
  have hvx : v = .bits 32 x := by
    simp only [w0RdVal, Option.some.injEq] at hfv
    rw [← hfv]
    exact hx
  rw [hmwv, hvx]
  rw [hclj] at hbits
  have hb := hbits i hi
  simp only [w0Bit]
  rw [hb]
  have hbat : w0Batch L g = ctaidY L g := rfl
  have hq : w0Query L g = ctaidX L g := rfl
  have hh : 32 * w0Half L g = 8 * (4 * ((L.tidOf g).x / 32 / 2)) := by
    simp only [w0Half]
    omega
  simp only [maskBit, w0BlockExtra, w0BlockSlot, hbat, hq, w0OrigBlocks_numOrig, hh]
  by_cases hlt : t < FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))
  · simp only [hlt, ↓reduceIte, not_le.mpr hlt, decide_false, Bool.false_eq_true]
    have : 64 * t + 8 * (4 * ((L.tidOf g).x / 32 / 2) + i / 8) + i % 8 =
        t * 64 + (8 * (4 * ((L.tidOf g).x / 32 / 2)) + i) := by omega
    rw [this]
  · simp only [hlt, ↓reduceIte, decide_eq_true (not_lt.mp hlt)]
    have : 64 * (t - FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) +
        8 * (4 * ((L.tidOf g).x / 32 / 2) + i / 8) + i % 8 =
        (t - FlashMlaSparseDecodeH64.numOrigBlocks (P.topkLen (ctaidY L g))) * 64 +
          (8 * (4 * ((L.tidOf g).x / 32 / 2)) + i) := by omega
    rw [this]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The validity read keeps warpgroup 0's trace valid

The read at pc 289 sets the mask word of the block in progress to a 32-bit word (`valid_read_word`).
No vote has happened in the block yet (`w0_boundSeen`), so the words of the block are early-valid
with the new mask word. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : CoordInputs L X)

include hp hX hFw hR hI hB hN in
/-- **The validity read's payload** (pc 289): a 32-bit word, from the lane's own events before
the read (no undefined behaviour elsewhere is assumed). -/
theorem w0_pay_mask {g k : Nat} {a : Acc} {bs : List (Option Byte)}
    (hal : LaneUbFree X g k) (he : X.get (g, k) = some ⟨289, .rd a bs⟩) (hw : warp L g < 4) :
    ∃ n < 2 ^ 32, rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 n)) := by
  have hat : MbarRow.Wg0At L g 289 := ⟨hw, by norm_num, by norm_num⟩
  obtain ⟨x, hx, hlt, -⟩ := valid_read_word hp hX hFw hR hI hB hN hal he hat
  have hr : rebuild 3 bs = .ok (.bits 32 x) := by
    cases hrb : rebuild 3 bs with
    | error f => simp [hrb, Except.toOption] at hx
    | ok v => simp [hrb] at hx; subst hx; rfl
  exact ⟨x.toNat, hlt, by rw [hr]; simp⟩

include hp hX hFw hR hI hB hN

/-- **The validity read keeps the trace valid** (pc 289). -/
theorem w0Valid_snoc_mask {g k : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨289, .rd a bs⟩) (hw : warp L g < 4)
    (h : W0Valid P.scale ((X.tr g).take k)) : W0Valid P.scale ((X.tr g).take (k + 1)) := by
  rw [trace_take_succ he]
  obtain ⟨hb, -, -⟩ := w0_boundSeen hp hX hFw hw he (fun f hf => by cases hf)
    (by show 103 ≤ 289; omega) h
  exact w0Core_mask hp.scalePos rfl rfl hb
    (w0_pay_mask hp hX hFw hR hI hB hN (noUbBefore_of_get hX he) he hw) h

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end

section
-- domain: consistent
public section

/-! # The bytes a dequant lane loads from a raw tile

A byte a dequant lane loads from raw tile `b` at use `v` is the byte written by the TMA gather of
that use that covers it (`raw_read_byte`): the lane's poll of `rawReady b` with `v` earlier ones
observes the completion of the sixteen gathers of the use (`rawReady_observes`), the gather `q`
whose 2304 bytes hold the byte is finished at the poll (`raw_finished`), so it wrote the byte
(`memWrites_of_notified_zero`) before the read; every other write of the byte is a gather of
another use, ordered with this one by the ring (`AsyncRing.rw_use`, `AsyncRing.ww_use`; two
gathers of one use at a byte are one, `raw_ww`), so the gather is the last write before the read
(`read_byte_of_last_write_ordered`). The gather writes slot `(x, y, z)` of its box, `x < 132`
(the load's column is below the row's 528 bytes, `dequant_rd`; a raw word's below 512, a scale
element's from 512); the slot's byte is
`gather_byte`'s (`Protocol/Values/GatherBytes.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing PTX.AsyncCopy MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
include hp hX hFw hR hI hB hN

/-- **A byte a dequant lane loads from a raw tile is the byte its use's gather wrote.** -/
theorem raw_read_byte (hnu : NoUbInner L X) {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hat : MbarRow.DequantAt L g pc) {i : Nat}
    (hi : i < a.size) :
    ∃ gi ki pcg al : Nat, ∃ s : TensorCopy.Spec, ∃ o : TensorCopy.Observation,
      ∃ x y z : Nat, ∃ byte : Byte,
      X.get (gi, ki) = some ⟨pcg, .tensorIssue al s⟩ ∧ MbarRow.TmaAt L gi pcg ∧
      X.tensor (gi, ki) = some o ∧ o.effects.notified = true ∧ x < 132 ∧ y < 4 ∧ z < 4 ∧
      (a.size = 8 → 4 * x + z < 512) ∧ (a.size = 4 → 512 ≤ 4 * x + z) ∧
      TensorCopy.writeLoc s x y z = some (a.loc.at i) ∧
      TensorCopy.writeByte o x y z = some byte ∧ bs[i]? = some (some byte) ∧
      ∃ (b : Fin 2) (v q R c0 : Nat), q < 16 ∧ MemRow.SharedIn L (g / L.block) (.raw b) a ∧
        a.loc.addr = L.sharedBase + (Region.raw b).lo + (576 * R + c0) ∧ c0 + a.size ≤ 528 ∧
        (a.size = 8 → c0 + 8 ≤ 512) ∧ (a.size = 4 → 512 ≤ c0) ∧
        okPolls (mbarLoc L (g / L.block) (.rawReady b)) ((X.tr g).take k) = v + 1 ∧
        ((X.tr gi).take ki).countP (issuesTo (mbarLoc L (g / L.block) (.rawReady b))) =
          16 * v + q := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨b, hsh, ⟨R, c0, haddr, hc0, hr8, hr4⟩, v, hv1, hv2⟩ := dequant_rd hp hX hFw he hat
  have hcov : a.Covers (a.loc.at i) := Acc.covers_at hi
  have hLoc := MemRow.SharedIn.locIn hsh hcov
  have ring := raw_ring hp hX hFw hR hI hB hN hnu b
  obtain ⟨hls, hlc, hlo, hhi⟩ := id hLoc
  simp only [Region.lo, Region.size, Loc.at] at hlo hhi haddr
  -- the slot of the byte in its gather
  obtain ⟨q, hqd⟩ : ∃ q, q = (576 * R + c0 + i) / 2304 := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = (576 * R + c0 + i) % 2304 / 576 := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x, x = (c0 + i) / 4 := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z, z = (c0 + i) % 4 := ⟨_, rfl⟩
  have hq16 : q < 16 := by omega
  have hx132 : x < 132 := by omega
  have hy4 : y < 4 := by omega
  have hz4 : z < 4 := by omega
  have hoff : 576 * R + c0 + i = 2304 * q + (576 * y + 4 * x + z) := by omega
  generalize hcd : g / L.block = c at *
  -- the poll of the use and the gathers it observes
  obtain ⟨j', pcj, par, acq, sc, hj', hw', hq⟩ := UnitHandoff.exists_poll (X := X)
    (m := mbarLoc L c (.rawReady b)) (h := g) (f := k) (c := v) (by omega)
  obtain ⟨⟨y0, hdeq⟩, -, hall⟩ := rawReady_observes hp hX hFw hR hI hB hN hw'
  obtain ⟨ig, pcg, alg, spg, hget, hmb, -, hcnt, -⟩ := hall ⟨q, hq16⟩
  rw [hq] at hcnt
  have hgT : tmaThread L X c < L.threads := V5.Frame.lt_of_get hX hget
  have hT : RawTma L X c (tmaThread L X c) := ⟨hgT, rfl⟩
  have hat' : MbarRow.TmaAt L (tmaThread L X c) pcg := by
    rcases rawReady_use hR hgT hget hmb with ⟨n, hk⟩ | ⟨hat', -, -, -⟩ | ⟨-, -, ⟨ok, hk⟩⟩
    · cases hk
    · exact hat'
    · cases hk
  obtain ⟨-, b', q', hq', u', hmb', hsb, -, -, hcnt', hfree⟩ :=
    tma_gatherUse hp hX hFw hget hat' rfl
  have hcT : tmaThread L X c / L.block = c := rawTma_cta hp hT
  simp only [hcT] at hmb' hsb hcnt' hfree
  obtain ⟨-, hfam⟩ := fam_eq (hmb.symm.trans hmb')
  obtain rfl : b = b' := by simpa using hfam
  have h2 : 16 * v + q = 16 * u' + q' := hcnt.symm.trans hcnt'
  obtain ⟨rfl, rfl⟩ : v = u' ∧ q = q' := by omega
  -- the gather finished at the poll wrote the byte
  have hfin := raw_finished hp hX hFw hR hI hB hN (x := x) (y := y) (j' := z) hq16 hT
    ⟨hg, y0, hdeq⟩ hget hmb hcnt hw' hq
  obtain ⟨o, ho, hn⟩ := tensor_notified_of_finished hfin
  have hos : o.spec = spg := by
    obtain ⟨⟨addr, pc', hiss⟩, -, -⟩ := hX.tensor _ o ho
    rw [hget] at hiss
    obtain ⟨-, hk⟩ := Event.mk.inj (Option.some.inj hiss)
    exact (Kind.tensorIssue.inj hk).2.symm
  have hwl : TensorCopy.writeLoc spg x y z = some (a.loc.at i) := by
    rw [gather_writeLoc hp hX hFw hget hat' (by omega) hy4 hz4, hsb]
    congr 1
    simp only [Loc.at, Loc.mk.injEq]
    exact ⟨hls.symm, hlc.symm, by omega⟩
  obtain ⟨hz0, hf32⟩ := gather_fill hp hX hFw hget hat'
  have hwl' : TensorCopy.writeLoc o.spec x y z = some (a.loc.at i) := by rw [hos]; exact hwl
  have hz' : o.spec.descriptor.fill = .zero := by rw [hos]; exact hz0
  have hf' : o.spec.descriptor.format ≠ .f64 := by rw [hos, hf32]; decide
  obtain ⟨byte, hwb⟩ := writeByte_of_notified_zero hX ho hn hwl' hz' hf'
  obtain ⟨⟨addr, hIssue⟩, -, -⟩ := hX.tensor (tmaThread L X c, ig) o ho
  have hw0 : X.MemWrites (.async (tmaThread L X c, ig) (.write (.load x y z)))
      { loc := a.loc.at i, size := 1 } [byte] :=
    ⟨o, addr, byte, ho, hIssue, hwl', hwb, rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- the write is the last one before the read
  have hlr : ∃ c', MemRow.LocIn L c' (.raw b) (a.loc.at i) := ⟨c, hLoc⟩
  have hr : X.Access (g, k) a false := Or.inl ⟨bs, ⟨pc, he⟩, rfl⟩
  have hca : ({ loc := a.loc.at i, size := 1 } : Acc).Covers (a.loc.at i) :=
    Acc.covers_at (k := 0) (show 0 < 1 by decide)
  have hv1' : okPolls (mbarLoc L (a.loc.at i).cta (.rawReady b)) ((X.tr g).take k) = v + 1 := by
    rw [hlc]; exact hv1
  have hu1' : okPolls (mbarLoc L (a.loc.at i).cta (.rawFree b)) ((X.tr (tmaThread L X c)).take ig) =
      v + 1 := by
    rw [hlc]; exact hfree
  have hv : ByteCausality L X (a.loc.at i) (.async (tmaThread L X c, ig) (.write (.load x y z)))
      (.thread (g, k)) :=
    (ring.rw_use hr hw0.intent hcov hca hlr hv1' hu1').1 le_rfl
  have hall : ∀ w' dst' bytes, X.MemWrites w' dst' bytes → dst'.Covers (a.loc.at i) →
      w' = .async (tmaThread L X c, ig) (.write (.load x y z)) ∨
        ByteCausality L X (a.loc.at i) w'
          (.async (tmaThread L X c, ig) (.write (.load x y z))) ∨
        ByteCausality L X (a.loc.at i) (.thread (g, k)) w' := by
    intro w' dst' bytes hw' hc'
    have hint := hw'.intent
    rcases w' with ⟨g', k'⟩ | ⟨⟨g', k'⟩, p'⟩
    · exfalso
      obtain ⟨hfalse, -⟩ := ring.hrd g' k' dst' true _ hint hc' hlr
      cases hfalse
    · obtain ⟨-, ⟨t, rfl⟩, -, -, u', hu', -⟩ := ring.hwr g' k' _ dst' true _ hint hc' hlr
      rcases lt_trichotomy u' v with h | h | h
      · exact .inr (.inl (ring.ww_use hint hw0.intent hc' hca hlr
          (by simpa only [hlc] using hu') hu1' h))
      · subst h
        obtain ⟨rfl, rfl, hpp⟩ := ring.hww g' k' _ (tmaThread L X c) ig _ dst' _ _ hint
          hw0.intent hc' hca hlr (by simpa only [hlc] using hu'.trans hu1'.symm)
        obtain rfl := Part.write.inj hpp
        exact .inl rfl
      · exact .inr (.inr ((ring.rw_use hr hint hcov hc' hlr hv1'
          (by simpa only [hlc] using hu')).2 h))
  have hmr : X.MemReads (.thread (g, k)) a bs := Or.inl ⟨pc, he⟩
  have key := read_byte_of_last_write_ordered hX hmr hi hw0 hca hv hall
  refine ⟨tmaThread L X c, ig, pcg, alg, spg, o, x, y, z, byte, hget, hat', ho, hn, hx132, hy4,
    hz4, fun h8 => by have := hr8 h8; omega, fun h4 => by have := hr4 h4; omega, hwl, hwb, ?_⟩
  refine ⟨?_, b, v, q, R, c0, hq16, hsh, haddr, hc0, hr8, hr4, hv1, ?_⟩
  · simpa only [wbyte, Nat.sub_self, List.getElem?_cons_zero] using key
  · exact hcnt

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
section

-- domain: valid-rows
public section

/-! # The B elements an MMA reads from a dequantized tile are numbers

The two bytes `2 m`, `2 m + 1` of a 16-bit B element of an MMA that reads the tile `b0` are
adjacent bytes of one 16-byte chunk (`byteLoc_pair`), written by one chunk store (`dq_b_store`
for each byte; the store of the use is the last one covering either byte), whose bytes are those
of `dequantChunk x b` (`dq_store_value`, valid data), so they are the two bytes of one bf16 number
(`dq_b_elem`). -/

/-! # The B byte of an MMA is the byte of the last chunk store of its use

A byte of the dequantized tile `b0` an MMA reads as B, when the MMA has `u' + 1` polls of
`dequantReady b0`, is the byte of the lane's last chunk store covering it with `u'` earlier
arrivals (`dq_b_store`): the lane is the one that stores the byte (`dq_same_lane`); its stores of
the use are ordered by program order, those of earlier uses are before that store, those of later
uses are after the read (`dq_use_split`), the query load is before it (`q_tload_dq`) and the
staging stores after the read (`mma_stage`). -/

/-! # A chunk store and an MMA read of its use, split by the use

A dequant lane's chunk store `W` with `u` earlier arrivals on `dequantReady b0` and an MMA read of
tile `b0` with `u' + 1` polls of it: for `u ≤ u'` the store is before the read (`dq_before`,
a model path), for `u' < u` the read is before the store (`dq_after`). Both facts of `dq_mma`,
split by the uses (`dq_use_split`); and a chunk store of the use `u'` covering the byte exists
(`dq_use_store`, the body of `dq_visible`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow PTX.AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **A chunk store and an MMA read, ordered by their uses.** -/
theorem dq_use_split {h k g i pcw pc bb idx u u' : Nat} {ac : Acc} {bs : List Byte}
    {sp : TcMma.OperandSpec} {acc : Bool} {mask : List Nat} {isB : Bool} {l : Loc} {b0 : Fin 2}
    (hW : X.get (h, k) = some ⟨pcw, .wr ac bs⟩) (hat : MbarRow.DequantAt L h pcw)
    (hcov : ac.Covers l) (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb sp acc mask)⟩)
    (hatm : MbarRow.MmaAt L g pc) (hf : X.MmaFootprint (g, i) isB idx l)
    (hlg : MemRow.LocIn L (g / L.block) (.dequant b0) l)
    (hwu : arrivals (mbarLoc L (h / L.block) (.dequantReady b0)) ((X.tr h).take k) = u)
    (hmu : okPolls (mbarLoc L (g / L.block) (.dequantReady b0)) ((X.tr g).take i) = u' + 1) :
    (u ≤ u' → modelCausality L X l (.thread (h, k)) (.async (g, i) (.mmaRead isB idx))) ∧
      (u' < u → ByteCausality L X l (.async (g, i) (.mmaRead isB idx)) (.thread (h, k))) := by
  obtain ⟨bw, r, s', u0, hws, hpol, harr, -⟩ := dequant_wrUse hp hX hFw hW hat
  have hlt := MemRow.dqChunk_lt (i := h % 128) (Nat.mod_lt _ (by decide)) r.isLt s'.isLt
  have hlw : MemRow.LocIn L (h / L.block) (.dequant bw) l :=
    (MemRow.wsAcc_in hws (Nat.le_add_right _ _) (by simp only [Region.size]; omega)).locIn hcov
  obtain ⟨hcc, hb⟩ := locIn_eq hlw hlg
  obtain rfl : bw = b0 := by injection hb
  obtain ⟨a, ha⟩ := deq_lane hp hat
  obtain ⟨hpcm, u1, hpm, hcmm⟩ := mma_dqUse hp hX hFw hx hatm hf hlg
  have hon : MmaOn L g pc := ⟨hatm, hpcm⟩
  have hg : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
  have hu0 : u0 = u := by rw [← harr, hwu]
  have hu1 : u1 = u' := by omega
  subst hu0 hu1
  generalize hcd : h / L.block = c at *
  subst ha
  rw [← hcc] at hg
  subst hg
  obtain ⟨hls, hlcm, -, -⟩ := id hlg
  have hmc : mmaLane L X c / L.block = c := hcc.symm
  rw [hmc] at hpm hcmm
  have hlc : l.cta = c := by rw [hlcm, hmc]
  exact ⟨fun hle => dq_before hp hX hFw hR hI hB hN hW harr hx (by omega) hf hls hlc hmc,
    fun hlt' => dq_after hp hX hFw hR hI hB hN hW hpol hx hmc (by omega) hf hls ⟨pcw, hW⟩ hcov⟩

/-- **A chunk store of the MMA's use covers each byte of its tile**: of lane `a` of the CTA, with
`u'` earlier arrivals on `dequantReady b0` when the MMA has `u' + 1` polls of it. -/
theorem dq_use_store {g i pc bb idx u' : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {isB : Bool} {l : Loc} {b0 : Fin 2}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb sp acc mask)⟩) (hatm : MbarRow.MmaAt L g pc)
    (hf : X.MmaFootprint (g, i) isB idx l) (hl : MemRow.LocIn L (g / L.block) (.dequant b0) l)
    (hmu : okPolls (mbarLoc L (g / L.block) (.dequantReady b0)) ((X.tr g).take i) = u' + 1) :
    ∃ h k pcw ac bs, X.get (h, k) = some ⟨pcw, .wr ac bs⟩ ∧ MbarRow.DequantAt L h pcw ∧
      ac.Covers l ∧ h / L.block = g / L.block ∧
      arrivals (mbarLoc L (g / L.block) (.dequantReady b0)) ((X.tr h).take k) = u' := by
  obtain ⟨hpcm, u, hpm, -⟩ := mma_dqUse hp hX hFw hx hatm hf hl
  have hon : MmaOn L g pc := ⟨hatm, hpcm⟩
  have hg : g = mmaLane L X (g / L.block) :=
    laneOn_eq (mmaOne hp hX hFw) hx (fun _ h => by cases h) hon
  obtain ⟨hls, hlcm, hlo, hhi⟩ := id hl
  obtain ⟨i0, r0, q0, hi0, hr0, hq0, hc1, hc2⟩ := dqChunk_cover
    (t := l.addr - L.sharedBase - (Region.dequant b0).lo) (by
      simp only [Region.lo, Region.size] at hlo hhi ⊢
      omega)
  have hu : u = u' := by omega
  subst hu
  generalize hcd : g / L.block = c at *
  have hlane : deqLane L c ⟨i0, hi0⟩ % 128 = i0 := by
    simp only [deqLane, hp.block]
    omega
  subst hg
  obtain ⟨jw, pcp, p, acq, sc, hjw, hget, hq⟩ := UnitHandoff.exists_poll
    (m := mbarLoc L c (.dequantReady b0)) (h := mmaLane L X c) (f := i) (c := u) hpm.ge
  have hobs := dequantReady_observes hp hX hFw hR hI hB hN hget
  obtain ⟨ia, pca, sca, hga, hca, -⟩ := hobs.2 ⟨i0, hi0⟩
  obtain ⟨j, hj, pcw, ac, bs, hW, hat, hws, hcnt⟩ := dequant_chunks hp hX hFw
    (deqLane_warp hp c ⟨i0, hi0⟩) hga ⟨r0, hr0⟩ ⟨q0, hq0⟩
  rw [deqLane_cta hp c ⟨i0, hi0⟩, hlane] at hws
  have hcov : ac.Covers l := by
    obtain ⟨hw1, hw2⟩ := hws
    rw [Acc.Covers, hw1, hw2]
    simp only [Loc.InRange, wsLoc, Region.lo, Region.size, MemRow.dqChunk] at hc1 hc2 hlo hhi ⊢
    refine ⟨hls, hlcm, ?_, ?_⟩ <;> omega
  exact ⟨deqLane L c ⟨i0, hi0⟩, j, pcw, ac, bs, hW, hat, hcov, by rw [deqLane_cta hp c ⟨i0, hi0⟩],
    by rw [hcnt, hca, hq]⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow PTX.AsyncCopy

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Two chunk stores of one lane covering a byte are ordered by program order. -/
private theorem dq_po {h k k' pcw pcw' : Nat} {ac ac' : Acc} {bs bs' : List Byte} {l : Loc}
    (hW : X.get (h, k') = some ⟨pcw', .wr ac' bs'⟩) (hW' : X.get (h, k) = some ⟨pcw, .wr ac bs⟩)
    (hc' : ac'.Covers l) (hc : ac.Covers l) (hlt : k' < k) :
    ByteCausality L X l (.thread (h, k')) (.thread (h, k)) :=
  .direct (.of_base L (.single (.inl (po_of_overlap (we := true) (wf := true)
    (Or.inr (Or.inl ⟨bs', ⟨pcw', hW⟩, rfl⟩)) (Or.inr (Or.inl ⟨bs, ⟨pcw, hW'⟩, rfl⟩)) rfl hlt
    ⟨l, hc', hc⟩))))

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
include hp hX hFw hR hI hB hN

/-- **The B byte an MMA reads from a dequantized tile** is the byte of a chunk store of use `u'`:
the store `(h, k)` covers the byte, has `u'` earlier arrivals on `dequantReady b0`, and the byte
the MMA observed is its byte. -/
theorem dq_b_store {g i pc bb idx u' : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {l : Loc} {b0 : Fin 2} {ops : MmaOperands}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb sp acc mask)⟩) (hatm : MbarRow.MmaAt L g pc)
    (hops : X.async.mmaOperands (g, i) = some ops) (hl : sp.byteLoc .b idx = some l)
    (hlg : MemRow.LocIn L (g / L.block) (.dequant b0) l)
    (hmu : okPolls (mbarLoc L (g / L.block) (.dequantReady b0)) ((X.tr g).take i) = u' + 1) :
    ∃ h k pcw ac bs, X.get (h, k) = some ⟨pcw, .wr ac bs⟩ ∧ MbarRow.DequantAt L h pcw ∧
      ac.Covers l ∧ h / L.block = g / L.block ∧
      arrivals (mbarLoc L (g / L.block) (.dequantReady b0)) ((X.tr h).take k) = u' ∧
      ops.b[idx]? = some (wbyte ac bs l) ∧
      ∀ k', (∃ pcw' ac' bs', X.get (h, k') = some ⟨pcw', .wr ac' bs'⟩ ∧
        MbarRow.DequantAt L h pcw' ∧ ac'.Covers l ∧
        arrivals (mbarLoc L (g / L.block) (.dequantReady b0)) ((X.tr h).take k') = u') →
        k' ≤ k := by
  classical
  obtain ⟨obs, hread, hobs⟩ := hX.mma_read_exists (isB := true) ⟨pc, hx⟩ hops hl
  have hf : X.MmaFootprint (g, i) true idx l := hread.1
  obtain ⟨h0, k0, pcw0, ac0, bs0, hW0, hat0, hcov0, hc0, hu0⟩ :=
    dq_use_store hp hX hFw hR hI hB hN hx hatm hf hlg hmu
  let Q : Nat → Prop := fun j => ∃ pcw ac bs, X.get (h0, j) = some ⟨pcw, .wr ac bs⟩ ∧
    MbarRow.DequantAt L h0 pcw ∧ ac.Covers l ∧
    arrivals (mbarLoc L (g / L.block) (.dequantReady b0)) ((X.tr h0).take j) = u'
  have hlen : ∀ {j pc' kd}, X.get (h0, j) = some ⟨pc', kd⟩ → j ≤ (X.tr h0).length :=
    fun h => (List.getElem?_eq_some_iff.mp h).1.le
  have hQ0 : Q k0 := ⟨pcw0, ac0, bs0, hW0, hat0, hcov0, hu0⟩
  have hQm := Nat.findGreatest_spec (P := Q) (hlen hW0) hQ0
  obtain ⟨pcw, ac, bs, hW, hat, hcov, hu⟩ := hQm
  have hle : ∀ j, Q j → j ≤ Nat.findGreatest Q (X.tr h0).length := by
    intro j hj
    obtain ⟨_, _, _, hg, -⟩ := id hj
    exact Nat.le_findGreatest (hlen hg) hj
  generalize hkm : Nat.findGreatest Q (X.tr h0).length = km at *
  have hv : ByteCausality L X l (.thread (h0, km)) (.async (g, i) (.mmaRead true idx)) :=
    .direct ((dq_use_split hp hX hFw hR hI hB hN hW hat hcov hx hatm hf hlg
      (by rw [hc0]; exact hu) hmu).1 le_rfl)
  have hrd : X.MemReads (.async (g, i) (.mmaRead true idx)) { loc := l, size := 1 } [obs] :=
    ⟨obs, hread, rfl, rfl⟩
  have hall : ∀ w' dst' bytes, X.MemWrites w' dst' bytes →
      dst'.Covers (({ loc := l, size := 1 } : Acc).loc.at 0) →
      w' = .thread (h0, km) ∨ ByteCausality L X (({ loc := l, size := 1 } : Acc).loc.at 0) w'
        (.thread (h0, km)) ∨ ByteCausality L X (({ loc := l, size := 1 } : Acc).loc.at 0)
        (.async (g, i) (.mmaRead true idx)) w' := by
    intro w' dst' bytes hw' hcw'
    have hcw : dst'.Covers l := by simpa [Loc.at] using hcw'
    by_cases hwe : w' = .thread (h0, km)
    · exact .inl hwe
    right
    simp only [Loc.at, Nat.add_zero]
    cases hcl : dq_classify hp hX hFw hw'.intent hcw hlg with
    | dq hW' hat' hcov' hc' =>
      rename_i h' k' pcw' ac' bs'
      obtain rfl : h' = h0 := dq_same_lane hp hX hFw hW' hat' hW hat hcov' hcov
      obtain ⟨bw, r, s', u'', hws, hpol, harr, -⟩ := dequant_wrUse hp hX hFw hW' hat'
      have hlt := MemRow.dqChunk_lt (i := h' % 128) (Nat.mod_lt _ (by decide)) r.isLt s'.isLt
      have hlw : MemRow.LocIn L (h' / L.block) (.dequant bw) l :=
        (MemRow.wsAcc_in hws (Nat.le_add_right _ _)
          (by simp only [Region.size]; omega)).locIn hcov'
      obtain ⟨-, hb⟩ := locIn_eq hlw hlg
      obtain rfl : b0 = bw := by injection hb.symm
      rw [hc0] at harr
      rcases Nat.lt_trichotomy u'' u' with hlt1 | heq | hgt
      · refine .inl (dq_po hW' hW hcov' hcov ?_)
        by_contra hnl
        have hk : km ≤ k' := by omega
        have := V5.Core.countP_take_mono (arrivesOn (mbarLoc L (g / L.block) (.dequantReady b0)))
          (X.tr h') hk
        simp only [arrivals] at harr hu
        omega
      · have hQ' : Q k' := ⟨pcw', ac', bs', hW', hat', hcov', by rw [← heq]; exact harr⟩
        have hk := hle k' hQ'
        refine .inl (dq_po hW' hW hcov' hcov ?_)
        by_contra hnl
        exact hwe (by rw [show k' = km by omega])
      · exact .inr ((dq_use_split hp hX hFw hR hI hB hN hW' hat' hcov' hx hatm hf hlg
          (by rw [hc0]; exact harr) hmu).2 hgt)
    | stage hS hatS hr hst hcovS hc' =>
      exact .inr (mma_stage hp hX hFw hR hI hB hN hx hatm hf hlg hc' hS hatS hst hcovS)
    | tload hr hT hatT hrl hc' =>
      have hl0 : MemRow.LocIn L (g / L.block) (.dequant 0) l := hr ▸ hlg
      exact .inl (q_tload_dq hp hX hFw hR hI hB hT hatT hw'.intent hcw (by rw [hc']; exact hl0)
        hW hat hcov
        (by rw [hc0, hc']))
  have hrb := read_byte_of_last_write_ordered hX hrd (k := 0) Nat.zero_lt_one
    (show X.MemWrites (.thread (h0, km)) ac bs from .inl ⟨pcw, hW⟩)
    (by simpa [Loc.at] using hcov) (by simpa [Loc.at] using hv) hall
  have hbo : obs = wbyte ac bs l := by simpa [wbyte, Loc.at] using hrb
  exact ⟨h0, km, pcw, ac, bs, hW, hat, hcov, hc0, hu, by rw [← hbo]; simpa using hobs, hle⟩

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow PTX.AsyncCopy
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Numeric.Dequant

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- A chunk store's access is 16-byte aligned and 16 bytes. -/
private theorem wsAcc_al {c r s h : Nat} {b : Fin 2} {ac : Acc} (hSB : L.sharedBase % 16 = 0)
    (hws : MemRow.WsAcc L c ((Region.dequant b).lo + MemRow.dqChunk (h % 128) r s) 16 ac) :
    ac.loc.addr % 16 = 0 ∧ ac.size = 16 := by
  obtain ⟨hl, hs⟩ := hws
  have := MemRow.dqChunk_al (i := h % 128) (r := r) (s := s) (Nat.mod_lt _ (by decide))
  refine ⟨?_, hs⟩
  rw [hl]
  simp only [wsLoc, Region.lo]
  omega

/-- A byte pair of an even address in a 16-byte chunk covers both bytes or neither. -/
private theorem covers_succ {ac : Acc} (h16 : ac.loc.addr % 16 = 0) (hs : ac.size = 16) {l : Loc}
    (hev : l.addr % 2 = 0) :
    (ac.Covers l → ac.Covers ⟨l.space, l.cta, l.addr + 1⟩) ∧
      (ac.Covers ⟨l.space, l.cta, l.addr + 1⟩ → ac.Covers l) := by
  unfold Acc.Covers Loc.InRange
  rw [hs]
  constructor <;> intro h <;> refine ⟨h.1, h.2.1, ?_, ?_⟩ <;> dsimp only at h ⊢ <;> omega

private theorem flat8 (e : Nat → ℝ) (q : Nat) (hq : q < 8) :
    ((List.range 8).flatMap fun i => (Value.float .bf16 (e i)).toBytes)[2 * q]? =
        some ((Value.float .bf16 (e q)).byteAt 0) ∧
      ((List.range 8).flatMap fun i => (Value.float .bf16 (e i)).toBytes)[2 * q + 1]? =
        some ((Value.float .bf16 (e q)).byteAt 1) := by
  interval_cases q <;> exact ⟨rfl, rfl⟩

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : DequantInputs L X)
  (hv : ∀ h k, NoUbBefore X h k → DqValid X h k)
include hp hX hFw hR hI hB hN hv

/-- **A B element of an MMA that reads a dequantized tile is a bf16 number** (valid data): the two
bytes `2 m`, `2 m + 1` of the operand are the bytes of the bf16 number
`e4m3Val x * ue8m0Val b` of the chunk store of the use. -/
theorem dq_b_elem {g i pc bb u' : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} {l : Loc} {b0 : Fin 2} {ops : MmaOperands}
    (hx : X.get (g, i) = some ⟨pc, .tc (.mma bb sp acc mask)⟩) (hatm : MbarRow.MmaAt L g pc)
    (hops : X.async.mmaOperands (g, i) = some ops) {n : Nat}
    (hk : sp.descriptor.kind = .f16 .bf16 .f32)
    (hd : sp.b.start % 2 = 0 ∧ sp.b.leading % 2 = 0 ∧ sp.b.stride % 2 = 0)
    (hl : sp.byteLoc .b (2 * n) = some l)
    (hlg : MemRow.LocIn L (g / L.block) (.dequant b0) l)
    (hmu : okPolls (mbarLoc L (g / L.block) (.dequantReady b0)) ((X.tr g).take i) = u' + 1) :
    ∃ x : ℝ, (ops.b.drop (2 * n)).take 2 = (Value.float .bf16 x).toBytes.map some ∧
      ∃ (h k pcw : Nat) (ac : Acc) (bs : List Byte) (bw : Fin 2) (r : Fin 4) (s : Fin 8) (j : Nat),
        X.get (h, k) = some ⟨pcw, .wr ac bs⟩ ∧ pcw = dqStorePc r s ∧
        h / L.block = g / L.block ∧
        MemRow.WsAcc L (h / L.block) ((Region.dequant bw).lo + MemRow.dqChunk (h % 128) r s) 16 ac ∧
        arrivals (mbarLoc L (g / L.block) (.dequantReady b0)) ((X.tr h).take k) = u' ∧
        ac.Covers l ∧ j < 8 ∧ l.addr = ac.loc.addr + 2 * j ∧
        x = e4m3Val (Numeric.Dequant.byteAt (rawWordOf (lastAt X h k (dqRawPc r s) 1)) j) *
          ue8m0Val (Numeric.Dequant.byteAt (scaleWordOf (lastAt X h k (dqScalePc r) 4))
            (2 * s + if h % 8 < 4 then 0 else 1)) := by
  have hSB : L.sharedBase % 16 = 0 := by
    have := hp.sharedAlignment
    rw [← hp.sharedBase] at this
    omega
  obtain ⟨hl', hev⟩ := MmaFoot.byteLoc_pair (op := .b) hk hd hl
  have hlg' : MemRow.LocIn L (g / L.block) (.dequant b0)
      (⟨l.space, l.cta, l.addr + 1⟩ : Loc) := by
    obtain ⟨h1, h2, h3, h4⟩ := hlg
    refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [Region.lo, Region.size] at h3 h4 ⊢ <;>
      omega
  obtain ⟨h, k, pcw, ac, bs, hW, hat, hcov, hc, hu, hob, hmax⟩ :=
    dq_b_store hp hX hFw hR hI hB hN hx hatm hops hl hlg hmu
  obtain ⟨h', k', pcw', ac', bs', hW', hat', hcov', hc', hu', hob', hmax'⟩ :=
    dq_b_store hp hX hFw hR hI hB hN hx hatm hops hl' hlg' hmu
  obtain ⟨bw, r, s, hpc, hws⟩ := dequant_wrSite hp hX hFw hW hat
  obtain ⟨h16, hs16⟩ := wsAcc_al hSB hws
  have hcov2 : ac.Covers ⟨l.space, l.cta, l.addr + 1⟩ := (covers_succ h16 hs16 hev).1 hcov
  obtain rfl : h = h' := (dq_same_lane hp hX hFw hW' hat' hW hat hcov' hcov2).symm
  obtain ⟨bw', r', s', hpc', hws'⟩ := dequant_wrSite hp hX hFw hW' hat'
  obtain ⟨h16', hs16'⟩ := wsAcc_al hSB hws'
  have hcov1' : ac'.Covers l := (covers_succ h16' hs16' hev).2 hcov'
  have hkk : k = k' := le_antisymm
    (hmax' k ⟨pcw, ac, bs, hW, hat, hcov2, hu⟩) (hmax k' ⟨pcw', ac', bs', hW', hat', hcov1', hu'⟩)
  subst hkk
  rw [hW] at hW'
  obtain ⟨rfl, rfl, rfl⟩ : pcw = pcw' ∧ ac = ac' ∧ bs = bs' := by
    obtain ⟨h1, h2⟩ := Event.mk.inj (Option.some.inj hW')
    obtain ⟨h3, h4⟩ := Kind.wr.inj h2
    exact ⟨h1, h3, h4⟩
  have hval := dq_store_value hp hX hFw ⟨hat.1, hat.2.1⟩ hW r.isLt s.isLt hpc
    (hv h k (noUbBefore_of_get hX hW)) ac bs rfl
  have hbyte := flat8 (fun i => e4m3Val (byteAt (rawWordOf (lastAt X h k (dqRawPc r s) 1)) i) *
    ue8m0Val (byteAt (scaleWordOf (lastAt X h k (dqScalePc r) 4))
      (2 * s + if h % 8 < 4 then 0 else 1))) ((l.addr - ac.loc.addr) / 2) (by
    obtain ⟨-, -, hlo, hhi⟩ := hcov
    omega)
  rw [dequantChunk_toBytes] at hval
  have hcov0 := hcov
  obtain ⟨-, -, hlo, hhi⟩ := hcov
  have hq : 2 * ((l.addr - ac.loc.addr) / 2) = l.addr - ac.loc.addr := by omega
  rw [hq] at hbyte
  have e1 : l.addr + 1 - ac.loc.addr = l.addr - ac.loc.addr + 1 := by omega
  refine ⟨e4m3Val (byteAt (rawWordOf (lastAt X h k (dqRawPc r s) 1))
    ((l.addr - ac.loc.addr) / 2)) * ue8m0Val (byteAt (scaleWordOf (lastAt X h k (dqScalePc r) 4))
      (2 * s + if h % 8 < 4 then 0 else 1)), ?_, h, k, pcw, ac, bs, bw, r, s,
    (l.addr - ac.loc.addr) / 2, hW, hpc, hc, hws, hu, hcov0, by omega, by omega, rfl⟩
  simp only [wbyte, e1, hval, hbyte.1, hbyte.2] at hob hob'
  rw [TcMma.take_two hob hob']
  rfl

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The dequantizer's data is valid

`dq_valid`: every raw word and scale element a lane of warps 8-11 loads is valid data
(`DqValid`, `Iface/Coord.lean`): the raw word's eight bytes are e4m3 bytes other than NaN and
the scale element's four bytes are below 255. Each byte a load reads is the byte its use's
gather wrote (`raw_read_byte`), which is the zero fill (value `0`) or byte `4 x + z` of the
physical row of a selected slot (`gather_byte`, with `GatherRowsGood`), a byte of the cache
that `Pre` makes e4m3 (`e4m3Ok`, columns below 512) or ue8m0 (`ue8m0Ok`, columns 512 to 527)
valid. The eight (four) bytes assemble to the word of their values (`rebuild_ints`). -/

/-! # The rows of every gather are good

`gather_rows_good` is the weak form of `gather_slot` (`GatherSlotProof.lean`): a row word that is
`-1` or the row of the selected slot of the block names a selected slot of the gather's cache, of
the lane's CTA. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every gather's coordinate words are good.** -/
theorem gather_rows_good (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hN : CoordInputs L X) : GatherRowsGood P L X := by
  intro g k pc a s he hat
  obtain ⟨q, -, r, -, -, h0, hmap, ys, hys, hys'⟩ :=
    gather_slot hp hX hFw hR hI hB hN he hat
  obtain ⟨hxlt, hylt⟩ := ctaid_lt hp g
  refine ⟨h0, ys, hys, fun i => ?_⟩
  rcases (hys' i).1 with h | ⟨hv, hrow⟩
  · exact .inl h
  · exact .inr ⟨ctaidY L g, hylt, ctaidX L g, hxlt, _, _, hv, hmap, hrow⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow PTX.Kit

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The word a load of `n` integer bytes reads is the word of their values. -/
theorem readWord_ints {n : Nat} (hn : n = 4 ∨ n = 8) {pc : Nat} {a : Acc}
    {bs : List (Option Byte)} {c : Nat → Nat} (hl : bs.length = n)
    (h : ∀ i < n, ∃ o, bs[i]? = some o ∧ c i < 256 ∧ IntClass o (c i)) :
    ∃ y, readWord (8 * n) ⟨pc, .rd a bs⟩ = some y ∧ ∀ i < n, y / 256 ^ i % 256 = c i := by
  obtain ⟨y, hr, hlt, hdig⟩ := rebuild_ints hn hl h
  refine ⟨y, ?_, hdig⟩
  rcases hn with rfl | rfl
  · norm_num at hlt
    simp only [readWord, hr, Except.toOption, Option.bind_some, bitsWord, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by norm_num; omega)]
    simp only [Nat.reduceMul, true_and, ite_eq_left_iff, not_lt]
    intro h; omega
  · norm_num at hlt
    simp only [readWord, hr, Except.toOption, Option.bind_some, bitsWord, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by norm_num; omega)]
    simp only [Nat.reduceMul, true_and, ite_eq_left_iff, not_lt]
    intro h; omega

/-- **The value of a byte a dequantizer load reads**: a cache byte of a selected slot, or the zero
fill. -/
private theorem byte_value (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X)
    (hN : RawInputs L X) (hnu : NoUbInner L X) (hNc : CoordInputs L X) {g k pc : Nat} {a : Acc}
    {bs : List (Option Byte)} (he : X.get (g, k) = some ⟨pc, .rd a bs⟩)
    (hat : MbarRow.DequantAt L g pc) {i : Nat} (hi : i < a.size) :
    ∃ c < 256, (∃ o, bs[i]? = some o ∧ IntClass o c) ∧
      (a.size = 8 → c ≠ 127 ∧ c ≠ 255) ∧ (a.size = 4 → c < 255) := by
  have hG : GatherRowsGood P L X := gather_rows_good hp hX hFw hR hI hB hNc
  obtain ⟨gi, ki, pcg, al, s, o, x, y, z, byte, hget, hat', ho, hn, hx, hy, hz, h8, h4, -, hwb,
    hbs, -⟩ := raw_read_byte hp hX hFw hR hI hB hN hnu he hat hi
  obtain ⟨byte', hwb', hcls⟩ := gather_byte hp hX hFw hnu hG hget hat' ho hn hx hy hz
  obtain rfl : byte' = byte := by rw [hwb] at hwb'; exact (Option.some.inj hwb').symm
  rcases hcls with rfl | ⟨e, he', q, hq, extra, j, hv, rfl⟩
  · exact ⟨0, by omega, ⟨_, hbs, .inr ⟨rfl, z, hz, rfl⟩⟩, fun _ => ⟨by omega, by omega⟩,
      fun _ => by omega⟩
  · have hlt : cacheByte P extra (slotRow P e q extra j) (4 * x + z) < 256 := by
      cases extra
      · exact (P.kvByte _ _).isLt
      · exact (P.extraKvByte _ _).isLt
    have hrb : rowBytes P e q extra j (4 * x + z) =
        cacheByte P extra (slotRow P e q extra j) (4 * x + z) := by cases extra <;> rfl
    refine ⟨_, hlt, ⟨_, hbs, .inl rfl⟩, fun h => ?_, fun h => ?_⟩
    · have := hp.e4m3Ok e he' q hq extra j hv (4 * x + z) (h8 h)
      rw [hrb] at this
      omega
    · have := hp.ue8m0Ok e he' q hq extra j hv (32 * (4 * x + z - 512)) (by have := h4 h; omega)
      have hdiv : 512 + 32 * (4 * x + z - 512) / 32 = 4 * x + z := by have := h4 h; omega
      rw [hdiv, hrb] at this
      omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
  (hnu : NoUbInner L X) (hNc : CoordInputs L X)
include hp hX hFw hR hI hB hN hnu hNc

/-- **Valid data**: every raw word and scale element a dequantizer lane reads before its event
`k` is valid (`DqValid`), when no event of lane `g` before `k` and no event of warps 0 to 3 is
undefined behaviour. -/
theorem dq_valid (g k : Nat) (hk : NoUbBefore X g k) : DqValid X g k := by
  intro j hj e he
  obtain ⟨pc, kind⟩ := e
  have hub : ∀ f, kind ≠ .ub f := hk.ne hj he
  constructor
  · intro r s hr hs hpc
    obtain ⟨hat, a, bs, hk, hsz⟩ := dequant_raw_load hp hX hFw he hub hr hs hpc
    subst hk
    have hlen : bs.length = 8 := by
      have := (hX.rf (.thread (g, j)) a bs (Or.inl ⟨pc, he⟩)).1
      omega
    choose! c hc using fun i (hi : i < 8) =>
      byte_value hp hX hFw hR hI hB hN hnu hNc he hat (i := i) (by omega)
    obtain ⟨y, hy, hdig⟩ := readWord_ints (n := 8) (Or.inr rfl) (pc := pc) (a := a) hlen
      fun i hi => by
        obtain ⟨hlt, ⟨o, ho, hcl⟩, -, -⟩ := hc i hi
        exact ⟨o, ho, hlt, hcl⟩
    refine ⟨y, hy, fun i hi => ?_⟩
    rw [hdig i hi]
    obtain ⟨-, -, h8, -⟩ := hc i hi
    exact h8 hsz
  · intro r hr hpc
    obtain ⟨hat, a, bs, hk, hsz⟩ := dequant_scale_load hp hX hFw he hub hr hpc
    subst hk
    have hlen : bs.length = 4 := by
      have := (hX.rf (.thread (g, j)) a bs (Or.inl ⟨pc, he⟩)).1
      omega
    choose! c hc using fun i (hi : i < 4) =>
      byte_value hp hX hFw hR hI hB hN hnu hNc he hat (i := i) (by omega)
    obtain ⟨y, hy, hdig⟩ := readWord_ints (n := 4) (Or.inl rfl) (pc := pc) (a := a) hlen
      fun i hi => by
        obtain ⟨hlt, ⟨o, ho, hcl⟩, -, -⟩ := hc i hi
        exact ⟨o, ho, hlt, hcl⟩
    refine ⟨y, hy, fun i hi => ?_⟩
    rw [hdig i hi]
    obtain ⟨-, -, -, h4⟩ := hc i hi
    exact h4 hsz

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

-- domain: valid-rows
public section

/-! # The value a chunk store dequantizes

`dq_store_slot`: the number `e4m3Val (byte j of the raw word) * ue8m0Val (scale byte 2 s + hi)` a
chunk store `(r, s)` of lane `h` into tile `bw` at use `u` computes (`dq_b_elem`) is, when the slot
at position `R = h % 128 / 8 + 16 r` of block `2 u + bw` is valid, the dequantized value
`e4m3Val (row F) * ue8m0Val (row (512 + F / 32))` of feature `F = 64 s + 8 (h % 8) + j` of that
slot's cache row (the last raw load and the last four scale loads are the store's block's:
`dequant_store_loads`; their words' digits are the row's bytes: `dq_load_digits`). -/

/-! # The word a dequantizer load reads is the row's bytes

A raw load (eight bytes) or a scale element load (four bytes) of a dequantizer lane reads a word
`y` (`readWord`) whose digit `i` is byte `c0 + i` of the cache row of the slot at position `R` of
the block `2 v + b` (`rowBytes`), when that slot is valid (`dq_load_digits`): each byte is the
slot's cache byte (`raw_byte_slot`), the digits of the rebuilt word are the bytes' values
(`rebuild_ints`). -/

/-! # The slot a raw byte belongs to

A byte a dequantizer lane loads from raw tile `b` at use `v`, tile row `R`, tile column `c0 + i`
(`dequant_rd`), is a byte of the gather `R / 4` of block `r = 2 v + b`, row `R % 4` of its box
(`raw_read_byte`, `tma_gatherBlkUse`: the shared byte is `2304 (R / 4) + 576 (R % 4) + 36864 b`
above the raw region). With `GatherSlot` the row word of that row is `-1` (the byte is the zero
fill) or the row of the selected slot at position `R` of block `r` (`w0BlockSlot`), the byte
`c0 + i` of that cache row (`raw_byte_slot`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow TensorDescriptor

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem gpc_inj {a b : Nat} (_ha : a < 16) (_hb : b < 16)
    (h : gatherPc a = gatherPc b) : a = b := by
  simp only [gatherPc] at h
  split_ifs at h <;> omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
  (hnu : NoUbInner L X) (hNc : CoordInputs L X)
include hp hX hFw hR hI hB hN hnu hNc

/-- **The slot of a byte a dequantizer lane loads from a raw tile**: block `r = 2 v + b`, the
tile row `R` is position `R` of the block; the byte is byte `c0 + i` of the row of the slot
when it is selected, and the zero fill (`z = (c0 + i) % 4`) when it is not. -/
theorem raw_byte_slot {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hat : MbarRow.DequantAt L g pc) {i : Nat}
    (hi : i < a.size) :
    ∃ (b : Fin 2) (v R c0 : Nat) (byte : Byte), R < 64 ∧
      a.loc.addr = L.sharedBase + (Region.raw b).lo + (576 * R + c0) ∧ c0 + a.size ≤ 528 ∧
      (a.size = 8 → c0 + 8 ≤ 512) ∧ (a.size = 4 → 512 ≤ c0) ∧
      okPolls (mbarLoc L (g / L.block) (.rawReady b)) ((X.tr g).take k) = v + 1 ∧
      bs[i]? = some (some byte) ∧
      (slotValid P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
          (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R) →
        byte = rowByte P (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
          (slotRow P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
            (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R)) (c0 + i)) ∧
      (¬ slotValid P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
          (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R) →
        byte = (.bits 32 0, (c0 + i) % 4)) := by
  obtain ⟨gi, ki, pcg, al, s, o, x, y, z, byte, hget, hat', ho, hn, hx, hy, hz, -, -, hwl, hwb,
    hbs, b, v, q, R, c0, hq, hsh, haddr, hc0, hr8, hr4, hv1, hcnt⟩ :=
    raw_read_byte hp hX hFw hR hI hB hN hnu he hat hi
  obtain ⟨hls, hlc, hlo, hhi⟩ := MemRow.SharedIn.locIn hsh (Acc.covers_at hi)
  obtain ⟨q1, hq1, r, hpc1, hcnt1, hmb1, hsb, hiss⟩ :=
    tma_gatherBlkUse hp hX hFw hget hat' (a := al) (s := s) rfl
  have hgw := gather_writeLoc hp hX hFw hget hat' (x := x) (y := y) (z := z) (by omega) hy hz
  rw [hsb] at hgw
  have hloc := Option.some.inj (hgw.symm.trans hwl)
  simp only [Loc.at, Loc.mk.injEq] at hloc
  simp only [Region.lo, Region.size, Loc.at] at hlo hhi haddr
  obtain ⟨-, hlcg, hladd⟩ := hloc
  have hcta : gi / L.block = g / L.block := by
    exact hlcg.trans hlc
  rw [hcta] at hmb1 hiss
  obtain ⟨q2, hq2, r2, hpc2, hcnt2, h0, hmap, ys, hys, hys'⟩ :=
    gather_slot hp hX hFw hR hI hB hNc hget hat'
  have hqq : q2 = q1 := gpc_inj hq2 hq1 (hpc2.symm.trans hpc1)
  subst hqq
  have hrr : r2 = r := by split_ifs at hcnt1 hcnt2 <;> omega
  subst hrr
  -- the address equations: the tile, the row and the column
  have hb2 : b.val = (MbarRow.slot2 r2).val := by
    simp only [MbarRow.slot2] at hladd ⊢
    omega
  have hRq : R = 4 * q2 + y := by omega
  have hbb : b = MbarRow.slot2 r2 := Fin.ext hb2
  have hcol : 4 * x + z = c0 + i := by omega
  have hu : ringUses 2 (MbarRow.slot2 r2).val r2 = r2 / 2 :=
    ringUses_here (by simp [MbarRow.slot2]) (MbarRow.slot2 r2).isLt
  subst hbb
  rw [hu] at hiss
  have hvq : v = r2 / 2 := by omega
  have hr2 : r2 = 2 * v + (MbarRow.slot2 r2).val := by simp only [MbarRow.slot2]; omega
  refine ⟨MbarRow.slot2 r2, v, R, c0, byte, by omega, haddr, hc0, hr8, hr4, hv1, hbs, ?_⟩
  rw [← hr2, hRq]
  have hcy : ctaidY L gi = ctaidY L g := by simp only [ctaidY, ctaOf, hcta]
  have hcx : ctaidX L gi = ctaidX L g := by simp only [ctaidX, ctaOf, hcta]
  change ∀ j : Fin 4, SlotRowWord P (ctaidY L gi) (ctaidX L gi)
    (w0BlockExtra P (ctaidY L gi) r2) (w0BlockSlot P (ctaidY L gi) r2 (4 * q2 + j.val))
    (ys j) at hys'
  change _ = gatherMap P (w0BlockExtra P (ctaidY L gi) r2) at hmap
  rw [hcy, hcx] at hys'
  rw [hcy] at hmap
  obtain ⟨hw1, hw2⟩ := hys' ⟨y, hy⟩
  obtain rfl : o.spec = s := by
    obtain ⟨⟨addr, pc', hiss'⟩, -, -⟩ := hX.tensor _ o ho
    rw [hget] at hiss'
    obtain ⟨-, hk⟩ := Event.mk.inj (Option.some.inj hiss')
    exact (Kind.tensorIssue.inj hk).2.symm
  have hiss' : X.TensorIssue (gi, ki) al o.spec := ⟨pcg, hget⟩
  obtain ⟨hxlt, hylt⟩ := ctaid_lt hp g
  refine ⟨fun hv => ?_, fun hnv => ?_⟩
  · have hrow := hw2 hv
    have hex : w0BlockExtra P (ctaidY L g) r2 = true → P.extra_topk ≠ 0 := by
      intro hextra
      rw [hextra] at hv
      have hlen : _ < P.extraTopkLen (ctaidY L g) := hv.1
      have := extraLen_le hp hylt (e := ctaidY L g)
      omega
    have hlt := slotRow_lt hp hylt hxlt hv
    obtain ⟨byte', hw, -, hval⟩ := gather_byte_map hp hX hFw hnu _ hex hiss' ho hn hmap hys h0
      hx hy hz (.inr ⟨_, hrow, hlt⟩)
    obtain rfl : byte' = byte := Option.some.inj (hw.symm.trans hwb)
    rw [hval _ hrow hlt, hcol]
  · have h : ys ⟨y, hy⟩ = -1 := by
      rcases hw1 with h | ⟨hv, -⟩
      · exact h
      · exact absurd hv hnv
    obtain ⟨extra, hex, hD⟩ : ∃ extra : Bool, (extra = true → P.extra_topk ≠ 0) ∧
        (⟨o.spec.outer, o.spec.descriptor⟩ : Σ n, Descriptor n) = gatherMap P extra := by
      rcases gather_enc hp hX hFw hget hat' with h' | ⟨hne, h'⟩
      · exact ⟨false, (fun h => by cases h), h'⟩
      · exact ⟨true, fun _ => hne, h'⟩
    obtain ⟨byte', hw, hfill, -⟩ := gather_byte_map hp hX hFw hnu extra hex hiss' ho hn hD hys h0
      hx hy hz (.inl h)
    obtain rfl : byte' = byte := Option.some.inj (hw.symm.trans hwb)
    rw [hfill h]
    simp only [Prod.mk.injEq, true_and]
    omega

end
end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow PTX.Kit

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem raw_addr_inj {base : Nat} {bA bB : Fin 2} {RA RB cA cB sz : Nat}
    (h : base + (Region.raw bA).lo + (576 * RA + cA) = base + (Region.raw bB).lo + (576 * RB + cB))
    (hRA : RA < 64) (hRB : RB < 64) (hcA : cA + sz ≤ 528) (hcB : cB + sz ≤ 528) :
    bA = bB ∧ RA = RB ∧ cA = cB := by
  simp only [Region.lo] at h
  have h1 := bA.isLt
  have h2 := bB.isLt
  refine ⟨Fin.ext ?_, ?_, ?_⟩ <;> omega

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
  (hnu : NoUbInner L X) (hNc : CoordInputs L X)
include hp hX hFw hR hI hB hN hnu hNc

open Classical in
/-- **The word a dequantizer load reads** (raw word or scale element): at tile row `R`, column `c0`
of raw tile `b` at use `v`, and a word `y` whose digit `i` is byte `c0 + i` of the row of the
slot at position `R` of block `2 v + b` when that slot is valid. -/
theorem dq_load_digits {g k pc : Nat} {a : Acc} {bs : List (Option Byte)}
    (he : X.get (g, k) = some ⟨pc, .rd a bs⟩) (hat : MbarRow.DequantAt L g pc)
    (hn : a.size = 4 ∨ a.size = 8) :
    ∃ (b : Fin 2) (v R c0 y : Nat), R < 64 ∧
      a.loc.addr = L.sharedBase + (Region.raw b).lo + (576 * R + c0) ∧ c0 + a.size ≤ 528 ∧
      okPolls (mbarLoc L (g / L.block) (.rawReady b)) ((X.tr g).take k) = v + 1 ∧
      readWord (8 * a.size) ⟨pc, .rd a bs⟩ = some y ∧
      (slotValid P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
          (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R) →
        ∀ i < a.size, y / 256 ^ i % 256 =
          rowBytes P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
            (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R) (c0 + i)) := by
  have hpos : 0 < a.size := by omega
  obtain ⟨b, v, R, c0, byte0, hR64, haddr, hc0, -, -, hpl, -⟩ :=
    raw_byte_slot hp hX hFw hR hI hB hN hnu hNc he hat (i := 0) hpos
  have hlen : bs.length = a.size := by
    have := (hX.rf (.thread (g, k)) a bs (Or.inl ⟨pc, he⟩)).1
    omega
  have hall : ∀ i < a.size, ∃ o, bs[i]? = some o ∧
      (if slotValid P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
          (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R) then
        rowBytes P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
          (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R) (c0 + i) else 0) < 256 ∧
      IntClass o (if slotValid P (ctaidY L g) (ctaidX L g)
          (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
          (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R) then
        rowBytes P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
          (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R) (c0 + i) else 0) := by
    intro i hi
    obtain ⟨b', v', R', c0', byte, hR', haddr', hc0', -, -, hpl', hbs, hval, hinv⟩ :=
      raw_byte_slot hp hX hFw hR hI hB hN hnu hNc he hat hi
    obtain ⟨rfl, rfl, rfl⟩ := raw_addr_inj (sz := a.size) (haddr.symm.trans haddr') hR64 hR' hc0
      hc0'
    obtain rfl : v = v' := by omega
    refine ⟨some byte, hbs, ?_⟩
    by_cases hv : slotValid P (ctaidY L g) (ctaidX L g)
        (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
        (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R)
    · have hrb : rowBytes P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
          (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R) (c0 + i) =
          cacheByte P (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
            (slotRow P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
              (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R)) (c0 + i) := by
        cases w0BlockExtra P (ctaidY L g) (2 * v + b.val) <;> rfl
      have hlt : cacheByte P (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
          (slotRow P (ctaidY L g) (ctaidX L g) (w0BlockExtra P (ctaidY L g) (2 * v + b.val))
            (w0BlockSlot P (ctaidY L g) (2 * v + b.val) R)) (c0 + i) < 256 := by
        unfold cacheByte
        split_ifs
        · exact (P.extraKvByte _ _).isLt
        · exact (P.kvByte _ _).isLt
      simp only [hv, ↓reduceIte]
      rw [hrb]
      refine ⟨hlt, .inl ?_⟩
      rw [hval hv]
      rfl
    · simp only [hv, ↓reduceIte]
      obtain ⟨hz, -⟩ : byte = (.bits 32 0, (c0 + i) % 4) ∧ True := ⟨hinv hv, trivial⟩
      exact ⟨by omega, .inr ⟨rfl, (c0 + i) % 4, by omega, by rw [hz]⟩⟩
  obtain ⟨y, hy, hdig⟩ := readWord_ints (n := a.size) hn (pc := pc) (a := a) hlen hall
  refine ⟨b, v, R, c0, y, hR64, haddr, hc0, hpl, hy, fun hv i hi => ?_⟩
  rw [hdig i hi]
  simp only [hv, ↓reduceIte]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.MbarRing MbarRow Numeric.Dequant

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

section
variable (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hFw : Follow P L X)
  (hR : MbarRows P L X) (hI : InitRows L X) (hB : Bar0Rows L X) (hN : RawInputs L X)
  (hnu : NoUbInner L X) (hNc : CoordInputs L X)
include hp hX hFw hR hI hB hN hnu hNc

/-- **The number a chunk store computes is the slot's dequantized value** (valid data). -/
theorem dq_store_slot {h k u : Nat} {a : Acc} {bs : List Byte} {r s : Nat} (hr : r < 4)
    (hs : s < 8) (he : X.get (h, k) = some ⟨dqStorePc r s, .wr a bs⟩) (hv : DqValid X h k)
    {bw : Fin 2}
    (hws : MemRow.WsAcc L (h / L.block) ((Region.dequant bw).lo + MemRow.dqChunk (h % 128) r s)
      16 a)
    (hu : arrivals (mbarLoc L (h / L.block) (.dequantReady bw)) ((X.tr h).take k) = u) {j : Nat}
    (hj : j < 8) :
    slotValid P (ctaidY L h) (ctaidX L h) (w0BlockExtra P (ctaidY L h) (2 * u + bw.val))
        (w0BlockSlot P (ctaidY L h) (2 * u + bw.val) (h % 128 / 8 + 16 * r)) →
      e4m3Val (byteAt (rawWordOf (lastAt X h k (dqRawPc r s) 1)) j) *
          ue8m0Val (byteAt (scaleWordOf (lastAt X h k (dqScalePc r) 4))
            (2 * s + if h % 8 < 4 then 0 else 1)) =
        slotValue P (ctaidY L h) (ctaidX L h) (w0BlockExtra P (ctaidY L h) (2 * u + bw.val))
          (w0BlockSlot P (ctaidY L h) (2 * u + bw.val) (h % 128 / 8 + 16 * r))
          (64 * s + 8 * (h % 8) + j) := by
  intro hval
  obtain ⟨u0, hu0, hrp, ⟨kr, ar, bsr, hkr, hgr, hlast, hsz, haddr, hpl⟩, hlen4, hsc⟩ :=
    dequant_store_loads hp hX hFw hr hs he hv hws
  have hu0u : u0 = u := hu0.symm.trans hu
  subst hu0u
  have hr15 : h % 128 / 8 ≤ 15 := by omega
  have hh8 : h % 8 * 8 ≤ 56 := by omega
  -- the raw word
  have hubr : ∀ f, (⟨dqRawPc r s, .rd ar bsr⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
  obtain ⟨hatr, -⟩ := dequant_raw_load hp hX hFw hgr hubr hr hs rfl
  obtain ⟨b, v, R, c0, y, hR64, haddr', hc0, hpl', hy, hdig⟩ :=
    dq_load_digits hp hX hFw hR hI hB hN hnu hNc hgr hatr (Or.inr hsz)
  obtain ⟨hb, hRR, hcc⟩ := raw_addr_inj (sz := 8) (haddr'.symm.trans haddr) hR64
    (by omega) (by omega) (by omega)
  have hvu : v = u0 := by rw [hb] at hpl'; omega
  rw [hb, hvu, hRR, hcc] at hdig
  have hy' : readWord 64 ⟨dqRawPc r s, .rd ar bsr⟩ = some y := by rw [hsz] at hy; exact hy
  have hraw : rawWordOf (lastAt X h k (dqRawPc r s) 1) = y := by
    rw [hlast]; simp only [rawWordOf, hy', Option.getD_some]
  have hrawd := hdig hval j (by omega)
  -- the four scale words
  have scale_dig : ∀ jj < 4, ∀ kj aj bsj, X.get (h, kj) = some ⟨dqScalePc r, .rd aj bsj⟩ →
      aj.size = 4 → aj.loc.addr = L.sharedBase + (Region.raw bw).lo +
        (576 * (h % 128 / 8 + 16 * r) + (512 + 4 * jj)) →
      okPolls (mbarLoc L (h / L.block) (.rawReady bw)) ((X.tr h).take kj) = u0 + 1 →
      ∃ y, readWord 32 ⟨dqScalePc r, .rd aj bsj⟩ = some y ∧ y < 2 ^ 32 ∧
        (slotValid P (ctaidY L h) (ctaidX L h) (w0BlockExtra P (ctaidY L h) (2 * u0 + bw.val))
          (w0BlockSlot P (ctaidY L h) (2 * u0 + bw.val) (h % 128 / 8 + 16 * r)) →
          ∀ i < 4, y / 256 ^ i % 256 =
            rowBytes P (ctaidY L h) (ctaidX L h) (w0BlockExtra P (ctaidY L h) (2 * u0 + bw.val))
              (w0BlockSlot P (ctaidY L h) (2 * u0 + bw.val) (h % 128 / 8 + 16 * r))
              (512 + 4 * jj + i)) := by
    intro jj hjj kj aj bsj hg hsz4 hadr hp4
    have hubj : ∀ f, (⟨dqScalePc r, .rd aj bsj⟩ : Event).kind ≠ .ub f := fun _ h => by cases h
    obtain ⟨hatj, -⟩ := dequant_scale_load hp hX hFw hg hubj hr rfl
    obtain ⟨b', v', R', c0', y', hR64', haddr2, hc02, hpl2, hy2, hdig2⟩ :=
      dq_load_digits hp hX hFw hR hI hB hN hnu hNc hg hatj (Or.inl hsz4)
    obtain ⟨hb2, hRR2, hcc2⟩ := raw_addr_inj (sz := 4) (haddr2.symm.trans hadr) hR64'
      (by omega) (by omega) (by omega)
    have hvu2 : v' = u0 := by rw [hb2] at hpl2; omega
    rw [hb2, hvu2, hRR2, hcc2] at hdig2
    rw [hsz4] at hy2 hdig2
    refine ⟨y', hy2, ?_, hdig2⟩
    exact readWord_lt32 hy2
  obtain ⟨k0, a0, bs0, hk0, hg0, hn0, hs0, hd0, hp0⟩ := hsc 0 (by omega)
  obtain ⟨k1, a1, bs1, hk1, hg1, hn1, hs1, hd1, hp1⟩ := hsc 1 (by omega)
  obtain ⟨k2, a2, bs2, hk2, hg2, hn2, hs2, hd2, hp2⟩ := hsc 2 (by omega)
  obtain ⟨k3, a3, bs3, hk3, hg3, hn3, hs3, hd3, hp3⟩ := hsc 3 (by omega)
  obtain ⟨y0, hy0, l0, hq0⟩ := scale_dig 0 (by omega) k0 a0 bs0 hg0 hs0 hd0 hp0
  obtain ⟨y1, hy1, l1, hq1⟩ := scale_dig 1 (by omega) k1 a1 bs1 hg1 hs1 hd1 hp1
  obtain ⟨y2, hy2, l2, hq2⟩ := scale_dig 2 (by omega) k2 a2 bs2 hg2 hs2 hd2 hp2
  obtain ⟨y3, hy3, l3, hq3⟩ := scale_dig 3 (by omega) k3 a3 bs3 hg3 hs3 hd3 hp3
  have hL : lastAt X h k (dqScalePc r) 4 = [⟨dqScalePc r, .rd a0 bs0⟩, ⟨dqScalePc r, .rd a1 bs1⟩,
      ⟨dqScalePc r, .rd a2 bs2⟩, ⟨dqScalePc r, .rd a3 bs3⟩] := by
    rcases hL : lastAt X h k (dqScalePc r) 4 with
      _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, l⟩⟩⟩⟩⟩ <;>
      simp only [hL, List.length_nil, List.length_cons, List.getElem?_cons_zero,
        List.getElem?_cons_succ] at hlen4 hn0 hn1 hn2 hn3 <;> try omega
    simp only [Option.some.injEq] at hn0 hn1 hn2 hn3
    rw [hn0, hn1, hn2, hn3]
  obtain ⟨wi, bi, hwi, hbi, hB⟩ : ∃ wi bi, wi < 4 ∧ bi < 4 ∧
      2 * s + (if h % 8 < 4 then 0 else 1) = 4 * wi + bi :=
    ⟨(2 * s + if h % 8 < 4 then 0 else 1) / 4, (2 * s + if h % 8 < 4 then 0 else 1) % 4,
      by split_ifs <;> omega, by omega, by omega⟩
  have hsc' : byteAt (scaleWordOf (lastAt X h k (dqScalePc r) 4)) (4 * wi + bi) =
      rowBytes P (ctaidY L h) (ctaidX L h) (w0BlockExtra P (ctaidY L h) (2 * u0 + bw.val))
        (w0BlockSlot P (ctaidY L h) (2 * u0 + bw.val) (h % 128 / 8 + 16 * r))
        (512 + 4 * wi + bi) := by
    rw [hL, scaleWordOf_byte hy0 hy1 hy2 hy3 hwi hbi]
    interval_cases wi
    · exact hq0 hval bi hbi
    · exact hq1 hval bi hbi
    · exact hq2 hval bi hbi
    · exact hq3 hval bi hbi
  rw [hraw, hB]
  unfold slotValue dequant
  have hc8 : 8 * (h % 8) + j < 64 := by omega
  have hidx : 512 + (64 * s + 8 * (h % 8) + j) / 32 = 512 + 4 * wi + bi := by
    have : (64 * s + 8 * (h % 8) + j) / 32 = 2 * s + (if h % 8 < 4 then 0 else 1) := by
      split_ifs <;> omega
    omega
  rw [hidx, ← hsc']
  have hrj : rowBytes P (ctaidY L h) (ctaidX L h) (w0BlockExtra P (ctaidY L h) (2 * u0 + bw.val))
      (w0BlockSlot P (ctaidY L h) (2 * u0 + bw.val) (h % 128 / 8 + 16 * r))
      (64 * s + 8 * (h % 8) + j) = y / 256 ^ j % 256 := by
    rw [hrawd]; congr 1; omega
  rw [hrj]
  rfl

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end
end
end
end

end

end
