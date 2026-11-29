-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.BarRows.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Base
public import Lemmas.CtaBarrier.CtaBarrierIdSourceCount
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.W0Value
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.UbBefore
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.NcApart
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView.Wg0
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Bar
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RegTime
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.BarPlace
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.SuccRst
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Mem
import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Export.Nc

public section
-- Merged from Bar.lean
/-! # Warpgroup 0's named-barrier row

`barRow_wg0`: a barrier event of a lane of warps 0–3 at a pc of warpgroup 0's code is fired from a
warpgroup-0 state (`wg0_at`) whose site is a barrier site (`Wg0.evK_bar`): barrier 9 of 128
threads at the eight `wg0_sync` pcs, the warp pair's barrier `10 + warp % 2` of 64 threads at 475
(`Wg0.barW_warp`), barrier 12 without a count at 1835. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `BarRow.Wg0`**: a barrier event of a lane of warpgroup 0 is one of `Wg0Use`. -/
theorem barRow_wg0 (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Wg0 P L X := by
  intro g k e _ he hat hb
  have hub : ∀ f, e.kind ≠ .ub f := by
    intro f hk
    obtain ⟨pc, kd⟩ := e
    simp only at hk
    subst hk
    simp [Execution.isBar] at hb
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, -, ⟨hpc, hk⟩, -⟩ := wg0_at hp hX hFw he hub hr
  unfold BarRow.Wg0Use BarRow.wg0NineSites BarRow.Sync BarRow.Everyone
  rw [hpc, ← Wg0.barW_warp hp]
  exact Wg0.evK_bar hub hk hb

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Bar1.lean
/-! # The event at pc 475 is the warp pair's barrier

The code's site at pc 475 is the pair barrier (`bar1`), a barrier site, so its event is a barrier
event (`evK_barSite`), and the barrier row gives its id `10 + warp % 2`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem site_bar1 (s : Wg0.Site) (h : s.pc = 475) : s = .bar1 := by
  revert h
  cases s
  all_goals repeat' (rename_i x; fin_cases x)
  all_goals decide

/-- **The event at pc 475 is a barrier event of the warp pair's barrier.** -/
theorem wg0_bar1_of_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {h : Nat} (hwh : MbarRow.warp L h < 4) {j : Nat}
    {e : Event} (he : X.get (h, j) = some e) (hub : ∀ u, e.kind ≠ .ub u) (hpc : e.pc = 475) :
    Execution.isBarId (10 + MbarRow.warp L h % 2) e = true := by
  obtain ⟨d, -, ⟨hpc', hk⟩, -⟩ := wg0_at hp hX hFw he hub (by omega)
  have hb : Execution.isBar e = true :=
    Wg0.evK_barSite (by rw [site_bar1 d.site (hpc'.symm.trans hpc)]; rfl) hub hk
  have hat : MbarRow.Wg0At L h e.pc := ⟨hwh, by omega, by omega⟩
  rcases barRow_wg0 hp hX hFw (Frame.lt_of_get hX he) he hat hb with ⟨hm, -⟩ | ⟨-, hs⟩ | ⟨h5, -⟩
  · simp only [BarRow.wg0NineSites, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  · obtain ⟨pc, kd⟩ := e
    simp only [BarRow.Sync] at hs
    simp [Execution.isBarId, hs]
  · omega

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from OfPc.lean
/-! # An event at a pc of warpgroup 0's code is a lane of warpgroup 0's

A trace event at a pc in `[103, 1842)` is fired by a thread of warps 0 to 3 (`wg0_at`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The lane of an event at a pc of warpgroup 0's code is in warps 0 to 3.** -/
theorem wg0_warp_of_pc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (hnu : ¬ HasUb X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hr : 103 ≤ e.pc ∧ e.pc < 1842) : MbarRow.warp L g < 4 := by
  obtain ⟨-, -, -, hw⟩ := wg0_at hp hX hFw he (noUb_kind hnu he) hr
  exact hw

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from VmKind.lean
/-! # The event at the validity read

An event of a lane of warpgroup 0 at pc 289 is a read (`wg0_vmKind`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The validity read's event** is a generic read. -/
theorem wg0_vmKind (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc = 289) :
    ∃ (a : Acc) (bs : List (Option Byte)), e.kind = .rd a bs := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc' (by omega)
  have hs : d.site = .vm := Wg0.site_pc_inj (by rw [show d.site.pc = e.pc from hpc'.symm, hpc]; rfl)
  have hE2 := hE.2
  unfold Wg0.EvK at hE2
  rw [hs] at hE2
  rcases hE2 with ⟨a, bs, hk, -⟩ | ⟨f, hf⟩
  · exact ⟨a, bs, hk⟩
  · exact absurd hf (hub f)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from OpcKind.lean
/-! # The events at the accumulator loads' pcs

An event of a lane of warpgroup 0 at a pc of `w0OPcs` is a `32x32b` Tensor Memory load at the
column `64 c` of the chunk `c`: of the rescale arm (pcs 716, 817, 918, 1019) or of the epilogue
(pcs 1201, 1361, 1519, 1676). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem site_opc (s : Wg0.Site) (h : s.pc ∈ w0OPcs) :
    (∃ c, s = .rld c) ∨ ∃ c, s = .old c := by
  revert h
  cases s <;> (try (rename_i x; fin_cases x)) <;> (try (rename_i y; fin_cases y)) <;>
    first | (intro; exact Or.inl ⟨_, rfl⟩) | (intro; exact Or.inr ⟨_, rfl⟩) |
      (intro h; exfalso; revert h; decide)

/-- **An accumulator load's event**: a `32x32b` load at the column `64 c`. -/
theorem wg0_opcKind_hub (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hub : ∀ f, e.kind ≠ .ub f) (hpc : e.pc ∈ w0OPcs) :
    ∃ (a : Nat) (vals : List Value) (c : Fin 4), e.kind = .tc (.ld a vals .s32x32b) ∧
      a = 64 * c.val ∧ (e.pc = [716, 817, 918, 1019].getD c.val 0 ∨
        e.pc = [1201, 1361, 1519, 1676].getD c.val 0) := by
  have hr : 103 ≤ e.pc ∧ e.pc < 1842 := by
    simp only [w0OPcs, List.mem_cons, List.not_mem_nil, or_false] at hpc
    omega
  obtain ⟨σ, hσ, hJ, hi, hev, hpc'⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -⟩ := wg0_state hJ hi hev hpc' hr
  have hE2 := hE.2
  have hsp : d.site.pc = e.pc := hpc'.symm
  have hs := site_opc d.site (by rw [hsp]; exact hpc)
  unfold Wg0.EvK at hE2
  rcases hs with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hc] at hE2 hsp <;> unfold Wg0.TcLdEv at hE2 <;>
    rcases hE2 with ⟨vs, hv⟩ | ⟨f, hf⟩
  · exact ⟨_, vs, c, hv, rfl, Or.inl (by simpa [Wg0.Site.pc] using hsp.symm)⟩
  · exact absurd hf (hub f)
  · exact ⟨_, vs, c, hv, rfl, Or.inr (by simpa [Wg0.Site.pc] using hsp.symm)⟩
  · exact absurd hf (hub f)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from NcPay.lean
/-! # The length loads of warpgroup 0 read words

The `.nc` reads at pcs 168 and 181 return the four bytes of the lane's row of the top-k length
array and of the extra length array (`Pre.paramTopkLen`, `paramExtraTopkLen`: the bytes are the
launch content), so they rebuild to a word. Only the lane's events before the read are assumed
to be no undefined behaviour. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A length load's bytes rebuild to a word** (pcs 168 and 181). -/
theorem wg0_len_word_pre (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} (hal : LaneUbFree X g k) {e : Event}
    (he : X.get (g, k) = some e) (hat : Wg0At L g e.pc) (hpc : e.pc = 168 ∨ e.pc = 181)
    {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs) :
    ∃ v, rebuild 3 bs = .ok v := by
  have hrow := (ctaid_lt hp g).2
  rcases wg0_nc_reads_pre hp hX hFw hal he hat hk with
    ⟨x, hx, h156, hr⟩ | ⟨x, hx, -, hr⟩ | ⟨x, hx, -, hr⟩
  · omega
  · have hm := hp.paramTopkLen
    rw [hx] at hm
    obtain ⟨-, -, hmem⟩ := hm
    exact ⟨_, rebuild_word hX he hr fun j hj => (hmem _ hrow j hj).1⟩
  · have hm := hp.paramExtraTopkLen
    rw [hx] at hm
    obtain ⟨-, -, hmem⟩ := hm
    exact ⟨_, rebuild_word hX he hr fun j hj => (hmem _ hrow j hj).1⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
