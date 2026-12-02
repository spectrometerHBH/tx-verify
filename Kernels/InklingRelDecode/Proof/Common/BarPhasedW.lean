-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.V5.Progress.BarPhased
public import Lemmas.V5.Frame
public import Lemmas.V5.Kernel.Next
public import Lemmas.V5.Domain.Trace
import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
import Lemmas.Hw.Step.Issue
public import Lemmas.V5.Cert.StaticSafe
public import Tactics.KernelRfl
public import Lemmas.V5.Glue
import Mathlib.Tactic.FinCases
public import Lemmas.V5.Core.Exec
import Lemmas.V5.Arith
public import Lemmas.V5.Machine
public import Lemmas.V5.Progress.Warp
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions

/-! ## Common.BarCount0 -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

variable {X : Execution} {g : Nat}

/-- The barrier-0 count of a thread before position `k`. -/
abbrev c0 (X : Execution) (g k : Nat) : Nat := ((X.tr g).take k).countP (Execution.isBarId 0)

theorem c0_mono {k j : Nat} (h : k ≤ j) : c0 X g k ≤ c0 X g j :=
  (List.take_sublist_take_left h).countP_le

theorem c0_succ {k : Nat} {e : Event} (he : (X.tr g)[k]? = some e) :
    c0 X g (k + 1) = c0 X g k + if Execution.isBarId 0 e then 1 else 0 := by
  unfold c0
  rw [List.take_add_one, he, Option.toList_some, List.countP_append]
  by_cases hb : Execution.isBarId 0 e <;> simp [hb]

end PTX.Kernels.InklingRelDecode.Proof

end
end

/-! ## Common.BarPhasedW -/

section

public section

/-! # Progress at a blocked `bar.sync` of a phased named barrier, under in-order assumptions

`V5.Descent.barPhased_steps` and `V5.Descent.barFinal_steps` with assumptions whose constraints
survive the extensions (`Assumption.WfStep`) in place of assumptions without constraints
(`Assumption.WfFree`): the kernel's assumptions constrain the commits. -/

namespace PTX.Kernels.InklingRelDecode.Proof

open PTX PTX.V5 Classical
open PTX.V5.Descent (BarFinalArr)

noncomputable section

variable {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
  {ι : Sort _} {Obl : Execution → ι → Prop} {rank : Execution → ι → Nat} {o : ι}

/-- **A blocked `bar.sync` of a phased barrier steps** when its group `p` is the loop group or its
ordinal is below `start`: a participant lane that has made at most as many arrivals on the barrier
as the thread before its event is below `o` (`hlow`); otherwise every participant has its arrival
of the thread's ordinal (of the thread's count, `hcnt`), and an execution with the same traces
releases the thread (`hrelY`). -/
theorem barPhased_stepsW [Fact K.NoBarArrive]
    (hwf : Assumption.WfStep (fun _ => true) L K mem0 A)
    (hf : ∀ Y, Consistent L K A mem0 Y → ¬ CtaBarFault L Y)
    {D : Finset Nat} {cD : Option Nat} {start nD : Nat}
    (hD : D ⊆ Finset.range (CtaBarrier.warps L.block)) (hcard : D.card = nD)
    (hnD : nD ≠ CtaBarrier.warps L.block) (hcD : CtaBarrier.target L.block cD = .ok nD)
    {id : Nat} (hS : NamedBar.PhSources L X D cD start id) {count : Option Nat}
    {p : Finset Nat} (hG : NamedBar.Shape L count p id) (hmax : Maximal L K A mem0 X)
    {g pc : Nat} (hg : g < L.threads)
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) id count pc)
    (hgp : g % L.block / 32 ∈ p)
    (hgw : ∀ w ∈ p, w ∈ D ∨
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) < start)
    (hcnt : ∀ y j pc' cnt' m, y < L.threads → y / L.block = g / L.block →
      y % L.block / 32 ∈ p → X.get (y, j) = some ⟨pc', .bar id cnt' m⟩ →
      ((X.tr y).take j).countP (Execution.isBarId id) =
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) → cnt' = count)
    (hlow : ∀ y, y < L.threads → y / L.block = g / L.block → y % L.block / 32 ∈ p →
      (X.tr y).countP (Execution.isBarId id) ≤
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) →
      ∃ o', Obl X o' ∧ rank X o' < rank X o)
    (hrelY : ∀ Y, Maximal L K A mem0 Y → Y.tr = X.tr → Step.Released L Y g →
      ∃ o', Obl Y o' ∧ rank Y o' < rank X o) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hc := NamedBar.cta_lt hg
  by_cases hlag : ∃ y, y < L.block ∧ y / 32 ∈ p ∧
      (X.tr (g / L.block * L.block + y)).countP (Execution.isBarId id) ≤
        ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id)
  · obtain ⟨y, hy, hyp, hle⟩ := hlag
    obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
    obtain ⟨o', hobl, hlt⟩ := hlow _ (NamedBar.cta_thread_lt hc hy) hdiv
      (by rw [hmod]; exact hyp) hle
    exact .inr ⟨X, o', hmax, hobl, hlt⟩
  · push Not at hlag
    obtain ⟨Y, hY, htr, hrel⟩ := NamedBar.sync_release_phased hmax
      hwf hf hD hcard hnD hcD hS hG hg hgp hlast hgw
      (fun y hy hyp => by
        obtain ⟨j, ev, hj, hq, hjo⟩ :=
          NamedBar.exists_ordinal (Execution.isBarId id) _ (hlag y hy hyp)
        obtain ⟨pcj, cntj, mj, rfl⟩ := NamedBar.isBarId_form hq
        have hget : X.get (g / L.block * L.block + y, j) = some ⟨pcj, .bar id cntj mj⟩ := hj
        obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
        have hcj := hcnt _ j pcj cntj mj (NamedBar.cta_thread_lt hc hy) hdiv
          (by rw [hmod]; exact hyp) hget hjo
        subst hcj
        exact ⟨j, pcj, mj, hget, hjo⟩)
    obtain ⟨o', hobl, hlt⟩ := hrelY Y hY htr hrel
    exact .inr ⟨Y, o', hY, hobl, hlt⟩

/-- **A blocked `bar.sync` of the last generation steps.** A lane of the CTA without a
last-generation arrival is below `o` (`hlow`); otherwise every lane has one, the lanes of a warp
agree on its ordinal (`hlock`), the thread's lane has only the one it blocks on (`hone`), and an
execution with the same traces releases the thread (`hrelY`). -/
theorem barFinal_stepsW [Fact K.NoBarArrive]
    (hwf : Assumption.WfStep (fun _ => true) L K mem0 A)
    (hf : ∀ Y, Consistent L K A mem0 Y → ¬ CtaBarFault L Y)
    {D : Finset Nat} {cD : Option Nat} {start nD id : Nat}
    (hD : D ⊆ Finset.range (CtaBarrier.warps L.block)) (hcard : D.card = nD)
    (hnD : nD ≠ CtaBarrier.warps L.block) (hcD : CtaBarrier.target L.block cD = .ok nD)
    (hS : NamedBar.PhSources L X D cD start id)
    (hG : NamedBar.Shape L none (Finset.range (CtaBarrier.warps L.block)) id)
    (hmax : Maximal L K A mem0 X) {g pc : Nat} (hg : g < L.threads)
    (hlast : X.IsBarrier (g, (X.tr g).length - 1) id none pc)
    (hstartG : start ≤ ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id))
    (hone : ∀ j, BarFinalArr X id start g j → j = (X.tr g).length - 1)
    (hlock : ∀ y y' j j', y < L.threads → y' < L.threads → y / L.block = g / L.block →
      y' / L.block = g / L.block → y % L.block / 32 = y' % L.block / 32 →
      BarFinalArr X id start y j → BarFinalArr X id start y' j' →
      ((X.tr y).take j).countP (Execution.isBarId id) =
        ((X.tr y').take j').countP (Execution.isBarId id))
    (hlow : ∀ y, y < L.threads → y / L.block = g / L.block →
      (∀ j, ¬ BarFinalArr X id start y j) → ∃ o', Obl X o' ∧ rank X o' < rank X o)
    (hrelY : ∀ Y, Maximal L K A mem0 Y → Y.tr = X.tr → Step.Released L Y g →
      ∃ o', Obl Y o' ∧ rank Y o' < rank X o) :
    V5.Descent.Steps L K A mem0 Obl rank X o := by
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  have hc := NamedBar.cta_lt hg
  by_cases hlag : ∃ y, y < L.block ∧ ∀ j, ¬ BarFinalArr X id start (g / L.block * L.block + y) j
  · obtain ⟨y, hy, hno⟩ := hlag
    obtain ⟨o', hobl, hlt⟩ := hlow _ (NamedBar.cta_thread_lt hc hy)
      (NamedBar.lane_cta (c := g / L.block) hb hy).1 hno
    exact .inr ⟨X, o', hmax, hobl, hlt⟩
  push Not at hlag
  -- every lane has a last-generation arrival; the lanes of a warp agree on its ordinal
  let Gw : Nat → Nat := fun w =>
    if h : ∃ j, BarFinalArr X id start (g / L.block * L.block + w * 32) j then
      ((X.tr (g / L.block * L.block + w * 32)).take h.choose).countP (Execution.isBarId id)
    else 0
  have hGw : ∀ w (hex : ∃ j, BarFinalArr X id start (g / L.block * L.block + w * 32) j),
      Gw w = ((X.tr (g / L.block * L.block + w * 32)).take hex.choose).countP
        (Execution.isBarId id) := fun w hex => by
    simp only [Gw, hex, ↓reduceDIte]
  have hlane : ∀ y, y < L.block → ∃ j pc m,
      X.get (g / L.block * L.block + y, j) = some ⟨pc, .bar id none m⟩ ∧
      ((X.tr (g / L.block * L.block + y)).take j).countP (Execution.isBarId id) =
        Gw (y / 32) := by
    intro y hy
    obtain ⟨j, pcj, mj, hget, hord0⟩ := hlag y hy
    have hr : y / 32 * 32 < L.block := by omega
    have hex := hlag _ hr
    refine ⟨j, pcj, mj, hget, ?_⟩
    rw [hGw _ hex]
    obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
    obtain ⟨hdivr, hmodr⟩ := NamedBar.lane_cta (c := g / L.block) hb hr
    exact hlock _ _ _ _ (NamedBar.cta_thread_lt hc hy) (NamedBar.cta_thread_lt hc hr) hdiv hdivr
      (by rw [hmod, hmodr]; omega) ⟨pcj, mj, hget, hord0⟩ hex.choose_spec
  have hgl : g % L.block < L.block := Nat.mod_lt _ hb
  have hFg : BarFinalArr X id start g ((X.tr g).length - 1) := ⟨pc, .sync, hlast, hstartG⟩
  have hGg : Gw (g % L.block / 32) =
      ((X.tr g).take ((X.tr g).length - 1)).countP (Execution.isBarId id) := by
    have hr : g % L.block / 32 * 32 < L.block := by omega
    have hex := hlag _ hr
    rw [hGw _ hex]
    obtain ⟨hdivr, hmodr⟩ := NamedBar.lane_cta (c := g / L.block) hb hr
    exact hlock _ _ _ _ (NamedBar.cta_thread_lt hc hr) hg hdivr rfl (by rw [hmodr]; omega)
      hex.choose_spec hFg
  have hstart : ∀ w ∈ Finset.range (CtaBarrier.warps L.block), start ≤ Gw w := by
    intro w hw
    have hr : w * 32 < L.block := by have := hG.bound w hw; omega
    have hex := hlag _ hr
    rw [hGw _ hex]
    obtain ⟨-, -, -, h2⟩ := hex.choose_spec
    exact h2
  obtain ⟨Y, hY, htr, hrel⟩ := NamedBar.sync_release_final hmax
    hwf hf hD hcard hnD hcD hS hG hg hlast hGg hstart hlane
    (fun j pc' m h1 h2 => hone j ⟨pc', m, h1, h2⟩)
  obtain ⟨o', hobl, hlt⟩ := hrelY Y hY htr hrel
  exact .inr ⟨Y, o', hY, hobl, hlt⟩

end

end PTX.Kernels.InklingRelDecode.Proof

end
end
