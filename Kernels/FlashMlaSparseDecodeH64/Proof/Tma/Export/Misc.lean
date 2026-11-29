-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.BarRows.Tma
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Elect.Tma
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Tma
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.NcApart
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.TmemRows.Quiet
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.RoleView.Tma
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Lemmas.Kernel.ElectSource
import Lemmas.Flow.ElectActor
import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.NcRead
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.LenAlloc

public section
-- Merged from Bar.lean
/-! # The TMA lane's named barrier

The only named-barrier event of the TMA code is the CTA barrier `barrier.sync 12` at pc 2330,
after the block loop, without a thread count (the count operand is the CTA's 384 threads, which
the template records as none): `tma_bar`, and the row `barRow_tma`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A barrier event at a TMA pc is `barrier.sync 12` at pc 2330.** -/
theorem tma_bar (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k pc b : Nat} {cnt : Option Nat} {mode : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar b cnt mode⟩) (hr : 2162 ≤ pc ∧ pc < 2332) :
    pc = 2330 ∧ b = 12 ∧ cnt = none ∧ mode = .sync := by
  obtain ⟨d, -, -, ⟨hpc, hk⟩, hl, -⟩ := tma_at hp hX hFw he (fun _ h => by cases h) hr
  tma_state d
  cases s <;> simp [Tma.EvK, Tma.Poll, RdAt] at hk
  case outBar => exact ⟨hpc, hk⟩
  case leave i => exact absurd rfl (hl i)

/-- **Row `BarRow.Tma`**: a barrier event of a lane of the role is `everyone_sync` at 2330. -/
theorem barRow_tma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : BarRow.Tma P L X := by
  intro g k e _ he hat hb
  obtain ⟨pc, kd⟩ := e
  cases kd with
  | bar b cnt mode =>
    obtain ⟨-, hr⟩ := hat
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tma_bar hp hX hFw he hr
    exact ⟨rfl, rfl⟩
  | _ => simp [Execution.isBar] at hb

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Elect.lean
/-! # One TMA lane per CTA

`tmaOne`: two lanes of one CTA with events at TMA pcs after the election are lanes of warp 5
that each won the election at pc 2165 with the full mask (`tma_won`, `Common/TmaWon.lean`), so
they have one lane index (`elect_winner`) and are one lane. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow RoleView

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **`TmaOne`**: one TMA lane per CTA. -/
theorem tmaOne (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmaOne L X := by
  intro g g' k k' e e' he he' hu hu' hon hon' hc
  obtain ⟨⟨hw, -, hr⟩, hlo⟩ := hon
  obtain ⟨⟨hw', -, hr'⟩, hlo'⟩ := hon'
  obtain ⟨j, -, inst, hj⟩ := tma_won hp hX hFw he hu ⟨hlo, hr⟩
  obtain ⟨j', -, inst', hj'⟩ := tma_won hp hX hFw he' hu' ⟨hlo', hr'⟩
  have hx := tidOf_x_eq hp g
  have hx' := tidOf_x_eq hp g'
  simp only [MbarRow.warp] at hw hw'
  have hs : SameWarp L g g' :=
    ⟨⟨Frame.lt_of_get hX he, Frame.lt_of_get hX he', hc⟩, by rw [hp.block]; omega⟩
  exact sameWarp_eq_of_lane_eq hs (elect_winner hX (e := (g, j)) (f := (g', j')) hj hj' hs)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Nc.lean
/-! # The TMA warp's `.nc` reads are allocated

The TMA warp's two `.nc` reads are its length loads (pcs 2181 and 2191), whose pointers are set:
each reads the four bytes of its row of the array (`Tma.topk_read`, `Tma.extra_read`), which
`Pre` allocates (`paramTopkLen`, `paramExtraTopkLen`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow MbarRow

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The TMA warp's `.nc` read covers allocated bytes only.** -/
theorem tma_ncAlloc (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {g k : Nat} {e : Event} (he : X.get (g, k) = some e)
    (hat : TmaAt L g e.pc) {a : Acc} {bs : List (Option Byte)} (hk : e.kind = .nc a bs)
    (l : Loc) (hc : a.Covers l) : NcRead P m l := by
  have hub : ∀ f, e.kind ≠ .ub f := fun f h => by rw [hk] at h; cases h
  obtain ⟨-, hlo, hhi⟩ := hat
  obtain ⟨d, hso, ⟨-, hK⟩, hl, t, ins, o, hat', hc', hf⟩ :=
    RoleView.tma_fired_at hp hX hFw he hub ⟨hlo, hhi⟩
  have hs : d.site = .loadTopk ∨ d.site = .loadExtra := by
    unfold Tma.EvK at hK
    revert hK hl
    generalize d.site = s
    intro hK hl
    cases s <;> simp [Tma.Poll, RdAt, hk] at hK ⊢
    all_goals exact absurd rfl (hl _)
  rcases hs with hs | hs
  · obtain ⟨x, hx⟩ := len_ptr (hso.1 hs)
    obtain ⟨bs', hr⟩ := Tma.topk_read hp hx hs hat' hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_topk hp (ctaid_lt hp g).2 hx hk hr l hc
  · obtain ⟨x, hx⟩ := len_ptr (hso.2.1 hs)
    obtain ⟨bs', hr⟩ := Tma.extra_read hp hx hs hat' hc' hf
    obtain ⟨-, rfl⟩ := Kind.nc.inj (hk.symm.trans hr.1)
    exact len_alloc_extra hp (ctaid_lt hp g).2 hx hk hr l hc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end

public section
-- Merged from Tmem.lean
/-! # The TMA lane fires no `tcgen05` event

`tmemRow_tma`: no event of the TMA lane's shape table (`Tma/Ev.lean`, through `tma_at`) is a
`tcgen05` event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof PTX.Flow RoleView

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Row `TmemRow.Tma`**. -/
theorem tmemRow_tma (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) : TmemRow.Tma P L X := by
  intro g k e c _ he hat hk
  obtain ⟨-, hr⟩ := hat
  obtain ⟨d, -, -, ⟨-, hE⟩, hl, -⟩ := tma_at hp hX hFw he (fun _ h => by rw [hk] at h; cases h) hr
  tma_state d
  cases s <;> simp [Tma.EvK, Tma.Poll, RdAt, hk] at hE
  case leave i => exact absurd rfl (hl i)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
