-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Bars
public import Kernels.FlashAttn4Fwd.Proof.Contracts
public import Kernels.FlashAttn4Fwd.Proof.Glue
import Kernels.FlashAttn4Fwd.Proof.GlueProgress
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.StepsPolls
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Progress.Steps
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Handoffs
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Lifetime
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Rings
public import Kernels.FlashAttn4Fwd.Proof.Protocol.Sources
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionTrace
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsBase
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsCorrMma
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsLags
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsMmaCover
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsMmaEv
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsPollColl
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsRoles
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSchedRoles
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSchedSoft
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftAccept
import Kernels.FlashAttn4Fwd.Proof.Ref.FactsSoftRegs
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsStoreCorr
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsWarps
import Kernels.FlashAttn4Fwd.Proof.Ref.Follow
import Kernels.FlashAttn4Fwd.Proof.Polls.All
import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionV5
import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderMmaTrace
import Kernels.FlashAttn4Fwd.Proof.Ref.PrologueV5
import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxV5
public import Kernels.FlashAttn4Fwd.Proof.Ref.SoftmaxStoreTrace
public import Kernels.FlashAttn4Fwd.Proof.Ref.Thread
public import Kernels.FlashAttn4Fwd.Proof.Result.All
public import Kernels.FlashAttn4Fwd.Proof.Safety.Kernel
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Kernels.FlashAttn4Fwd.Spec
public import Lemmas.Kernel.Goals
public import Lemmas.Protocol.NamedBarArrive
public import Lemmas.Tcgen05.MmaBytePair

public section

/-! # The `Cross.*` premises, by role

Each `Cross.*` premise of the cross-warp theorems is a statement of every thread; the role
packages prove it for their warps. Here each premise is assembled by cases on the thread's warp
from the role parts. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- `Cross.LowAccessLow`: the softmax, correction and MMA parts. -/
theorem Cross.lowAccessLow : Cross.LowAccessLow L X := by
  intro g k a w l h13 ha hc
  have ht := tracked hpre hX
  by_cases h8 : warpOf L g < 8
  · exact Cross.lowAccessLow_soft hpre hX ht h8 ha hc
  by_cases h12 : warpOf L g < 12
  · exact Cross.lowAccessLow_corr hpre hX ht (by omega) h12 ha hc
  · exact Cross.LowAccessLow_mma hpre hX ht (by omega) ha hc

/-- `Cross.BaseFree`: the softmax and correction parts. -/
theorem Cross.baseFree : Cross.BaseFree L X := by
  intro g k a w l h12 ha hc h1 h2
  have ht := tracked hpre hX
  by_cases h8 : warpOf L g < 8
  · exact Cross.baseFree_soft hpre hX ht h8 ha hc h1 h2
  · exact Cross.baseFree_corr hpre hX ht (by omega) h12 ha hc h1 h2

/-- `Cross.NextStopsAtExitOrBadRead`: by the state's role. -/
theorem Cross.nextStops : Cross.NextStopsAtExitOrBadRead L X := by
  intro g i d e hg hσ he hn
  rcases d with p | r
  · exact .inl (Cross.NextStops_pro hpre hX hσ he hn)
  cases r with
  | softmax s => exact Cross.NextStops_soft hpre hX (tracked hpre hX) hσ he hn
  | mma s => exact Cross.NextStops_mma hpre hX hg hσ he hn
  | loader s => exact .inl (Cross.NextStops_loader hpre hX hσ he hn)
  | store s => exact .inl (Cross.NextStops_store hpre hX hσ he hn)
  | idle s => exact .inl (Cross.NextStops_idle hpre hX hσ he hn)
  | corr s => exact Cross.NextStops_corr hpre hX (tracked hpre hX) hg hσ he hn

/-- `Cross.CommitTargets`: the field `ExitFacts.commit_target` (MMA package). -/
theorem Cross.commitTargets : Cross.CommitTargets L X :=
  ExitFacts_commit_target hpre hX (tracked hpre hX)

/-- `Cross.CommitCluster`: the field `InitFacts.commit_cluster`. -/
theorem Cross.commitCluster : Cross.CommitCluster L X :=
  (initFacts' hpre hX).commit_cluster

/-- `Cross.SyncNamed`: by warp. -/
theorem Cross.syncNamed : Cross.SyncNamed L X := by
  intro g k pc m kd hg he hk
  have ht := tracked hpre hX
  by_cases h8 : warpOf L g < 8
  · exact Cross.syncNamed_soft hpre hX ht h8 he hk
  by_cases h12 : warpOf L g < 12
  · exact Cross.syncNamed_corr hpre hX ht (by omega) h12 he hk
  by_cases h12' : warpOf L g = 12
  · exact Cross.SyncNamed_mma hpre hX ht hg h12' he hk
  by_cases h14 : warpOf L g = 14
  · exact Cross.SyncNamed_loader hpre hX ht hg h14 he hk
  · exact Cross.SyncNamed_hi hpre hX ht hg (by have := warpOf_lt hpre g; omega) he hk

/-- `Cross.PeerBar2High`: by warp. -/
theorem Cross.peerBar2High : Cross.PeerBar2High L X := by
  intro g k ev hg h12 he hp
  have ht := tracked hpre hX
  by_cases h12' : warpOf L g = 12
  · exact Cross.PeerBar2High_mma hpre hX ht hg h12' he hp
  by_cases h14 : warpOf L g = 14
  · exact absurd hp (Cross.PeerBar2High_loader hpre hX ht hg h14 he)
  · exact absurd hp
      (Cross.PeerBar2High_hi hpre hX ht hg (by have := warpOf_lt hpre g; omega) he)

/-- `Cross.PollAgreeRest`: by warp (the idle warp has no poll). -/
theorem Cross.pollAgreeRest : Cross.PollAgreeRest L X := by
  intro g h k k' pc p p' m m' ok ok' acq acq' sc sc' d d' h12 h14 hw hσ hσ' he he' hr
  have ht := tracked hpre hX
  by_cases h8 : warpOf L g < 8
  · exact Cross.PollAgree_soft hpre hX ht h8 hw he he' hr
  by_cases h11 : warpOf L g < 12
  · exact Cross.pollAgree_corr hpre hX ht (by omega) h11 hw he he' hr
  by_cases h13 : warpOf L g = 13
  · exact Cross.pollAgree_store hpre hX ht h13 hw he he' hr
  · exact Cross.PollAgree_idle hpre hX ht (by have := warpOf_lt hpre g; omega) he

/-- `Cross.PollRest`: the softmax, correction, MMA, loader and idle parts and the store warp's
exempt polls. -/
theorem Cross.pollRest (hgrp : StatsGroup L X) : Cross.PollRest L X := by
  refine Cross.pollRest_of_rest hpre hX (tracked hpre hX) ?_
  intro g h k k' pc m m' p p' ok ok' acq acq' sc sc' h13 hg hh hne hw he he' hb hu hm hr
  by_cases h8 : warpOf L g < 8
  · exact Cross.PollRest_soft hpre hX (tracked hpre hX) hg hh h8 hw he he' hr
  by_cases h14 : warpOf L g = 14
  · exact absurd hr (Cross.PollRest_loader hpre hX (tracked hpre hX) h14 hw he' hu)
  by_cases h15 : warpOf L g = 15
  · exact absurd he (Cross.idle_no_wait hpre hX (tracked hpre hX) h15)
  by_cases h12 : warpOf L g < 12
  · exact Cross.PollRest_corr hpre hX (tracked hpre hX) hgrp (by dsimp only; omega) h12 hw he he'
      hr
  · exact absurd hr (Cross.PollRest_mma hpre hX (tracked hpre hX)
      (by have := warpOf_lt hpre g; omega) hw he' hb hu)

/-- `Cross.TcAgree`: by warp (the MMA part given the base word's reads). -/
theorem Cross.tcAgree (hbr : TmemAlloc.BaseRead L X) : Cross.TcAgree L X := by
  intro g h k k' pc pc' n kd kd' d d' hw hσ hσ' he he' hn hn'
  have ht := tracked hpre hX
  by_cases h8 : warpOf L g < 8
  · exact Cross.TcAgree_soft hpre hX ht h8 hw he he' hn hn'
  by_cases h11 : warpOf L g < 12
  · exact Cross.TcAgree_corr hpre hX ht (by omega) h11 hw he he' hn hn'
  by_cases h12 : warpOf L g = 12
  · exact Cross.TcAgree_mma hpre hX ht hbr hw h12 hσ hσ' he he' hn hn'
  by_cases h14 : warpOf L g = 14
  · exact Cross.TcAgree_loader hpre hX ht h14 hw hσ hσ' he he' hn hn'
  · exact Cross.TcAgree_hi hpre hX ht (by have := warpOf_lt hpre g; omega) he

/-- `Cross.TcExitAgree`: by warp. -/
theorem Cross.tcExitAgree : Cross.TcExitAgree L X := by
  intro g h k k' pc pc' d d' hw hσ hσ' he he'
  have ht := tracked hpre hX
  by_cases h8 : warpOf L g < 8
  · exact Cross.TcExitAgree_soft hpre hX ht h8 hw he he'
  by_cases h11 : warpOf L g < 12
  · exact Cross.TcExitAgree_corr hpre hX ht (by omega) h11 hw he he'
  by_cases h12 : warpOf L g = 12
  · exact Cross.TcExitAgree_mma hpre hX ht hw h12 hσ hσ' he he'
  by_cases h14 : warpOf L g = 14
  · exact Cross.TcExitAgree_loader hpre hX ht h14 hw hσ hσ' he he'
  · exact Cross.TcExitAgree_hi hpre hX ht (by have := warpOf_lt hpre g; omega) hw

/-- `Cross.TcExitAbove`: by warp. -/
theorem Cross.tcExitAbove : Cross.TcExitAbove L X := by
  intro g h k k' pc n d d' hw hσ hσ' he hn
  have ht := tracked hpre hX
  by_cases h8 : warpOf L g < 8
  · exact Cross.TcExitAbove_soft hpre hX ht h8 hw he hn
  by_cases h11 : warpOf L g < 12
  · exact Cross.TcExitAbove_corr hpre hX ht (by omega) h11 hw he hn
  by_cases h12 : warpOf L g = 12
  · exact Cross.TcExitAbove_mma hpre hX ht hw h12 hσ hσ' he hn
  by_cases h14 : warpOf L g = 14
  · exact Cross.TcExitAbove_loader hpre hX ht h14 hw hσ hσ' he hn
  · exact Cross.TcExitAbove_hi hpre hX ht (by have := warpOf_lt hpre g; omega) hn

/-- `Cross.BarAgree`: by warp. -/
theorem Cross.barAgree : Cross.BarAgree L X := by
  intro g h i j x y hw hx hy hbx hby hc
  have ht := tracked hpre hX
  by_cases h8 : warpOf L g < 8
  · exact Cross.BarAgree_soft hpre hX ht h8 hw hx hy hbx hby hc
  by_cases h11 : warpOf L g < 12
  · exact Cross.barAgree_corr hpre hX ht (by omega) h11 hw hx hy hbx hby hc
  by_cases h12 : warpOf L g = 12
  · exact Cross.BarAgree_mma hpre hX ht hw h12 hx hy hbx hby hc
  by_cases h14 : warpOf L g = 14
  · exact Cross.BarAgree_loader hpre hX ht h14 hw hx hy hbx hby hc
  · exact Cross.BarAgree_hi hpre hX ht (by omega) hx hbx

/-- `Cross.TcStepUp`: `Sched.tcStepUp`. -/
theorem Cross.tcStepUp : Cross.TcStepUp L X :=
  Sched.tcStepUp hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre)

/-- `Cross.BarStepUp`: `Sched.barStepUp`. -/
theorem Cross.barStepUp : Cross.BarStepUp L X :=
  Sched.barStepUp hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre)

end

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # Barrier 2's sites and generations

The field `bar2ArriveLast` of `ThreadInputs`.

* **The events** (`bar2_event`). An event on barrier 2 is a thread's of warps 0-12
  (`Cross.bar_warp13`). The MMA warp's are its `bar.sync 2, 416` at its sites `bar0` (PTX 544, no
  earlier event on barrier 2) and `bar1` (PTX 1117, one earlier; `Mma.bar2_site`,
  `Mma.Counts.bar2`). A softmax or correction thread's are its `bar.sync 2, 416` at its site
  `bar0` (PTX 1207 or 3755, none earlier) and its `bar.arrive 2, 416` at its site `barEnd` (PTX
  3749 or 4895, one earlier; its `Ev`, with the counts `bar2Sync`, `bar2Arrive`).
* **Last arrival** (`bar2ArriveLast`). A later event of the thread on barrier 2 would have at least
  two earlier ones (`Stats.barOrd_lt`), which no barrier-2 event has. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Bar2

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- A softmax or correction thread's event that does not end it fires at a role state, with the
role's counts, the event of its site and the site's position. -/
theorem sc_event {g k : Nat} {e : Event} (hw : warpOf L g < 12)
    (he : X.get (g, k) = some e) (hend : ¬ EventEnds e) :
    ((∀ x ∈ (X.tr g).take k, Prologue.ProKind x.kind) ∧ Prologue.ProKind e.kind) ∨
    (∃ d, Softmax.Counts L g d ((X.tr g).take k) ∧ Softmax.Ev L g d e ∧ e.pc = d.site.pc) ∨
    (∃ d, Correction.Counts L g d ((X.tr g).take k) ∧ Correction.Ev L g d e ∧
      e.pc = d.site.pc) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, t, ins, u, hσ, hJ, hat, hi, hc, hf⟩ :=
    Cross.event_cont hpre hX (tracked hpre hX) (fun g hg => roleJ_run hpre hg) he hend
  have hpc := fires_pc hf
  rcases d with p | r
  · have hat' : Prologue.AtD L g p t := hat
    rcases Prologue.event_cases hpre hat' hc hf with h | ⟨⟨f, hf'⟩, -⟩
    · exact .inl ⟨hJ.1, h.proKind⟩
    · exact absurd (.inl ⟨f, hf'⟩) hend
  have hk := Cross.role_of_state hpre hX hg hσ
  cases r with
  | softmax s => exact .inr (.inl ⟨s, hJ, Softmax.site_event hpre hg hat hi hc hf, hpc⟩)
  | corr c => exact .inr (.inr ⟨c, hJ, Correction.site_event hpre hg hat hi hc hf, hpc⟩)
  | _ => simp only [Role.kind, RoleKind.Warp] at hk; omega

/-- **An event on barrier 2**: a first `bar.sync` at PTX 544, 1207 or 3755, the MMA warp's second
`bar.sync` at PTX 1117, or a second-event `bar.arrive` at PTX 3749 or 4895. -/
theorem bar2_event {g k pc : Nat} {cnt : Option Nat} {m : BarMode}
    (he : X.get (g, k) = some ⟨pc, .bar 2 cnt m⟩) :
    (m = .sync ∧ pc ∈ [544, 1207, 3755] ∧ barOrd X g k 2 = 0) ∨
    (m = .sync ∧ pc = 1117 ∧ barOrd X g k 2 = 1) ∨
    (m = .arrive ∧ pc ∈ [3749, 4895] ∧ barOrd X g k 2 = 1) := by
  have ht := tracked hpre hX
  have hlen : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  have hend : ¬ EventEnds ⟨pc, .bar 2 cnt m⟩ := by rintro (⟨f, hf⟩ | hf) <;> cases hf
  have h13 := Cross.bar_warp13 hpre hX ht he
  by_cases h12 : warpOf L g = 12
  · obtain ⟨d, t, ins, u, -, hJ, -, -, -, -, hc, hf⟩ :=
      mma_state_cont hpre hX ht he h12 (by simp [Prologue.ProKind]) hend
    obtain ⟨hb, hk⟩ := Mma.bar2_site hpre hc hf
    have hid : Execution.isBarId 2 ⟨pc, .bar 2 cnt m⟩ = true := by simp [Execution.isBarId]
    have hkind := hk hid
    simp only [Kind.bar.injEq] at hkind
    obtain ⟨-, rfl, rfl⟩ := hkind
    have hpc := fires_pc hf
    have hord : barOrd X g k 2 = Mma.bar2A d.site := hJ.bar2
    rw [hid] at hb
    simp only at hpc
    obtain ⟨site, i, tt, base⟩ := d
    cases site <;> simp [Mma.bar2Ev] at hb
    · exact .inl ⟨rfl, by rw [hpc]; exact (by decide : Mma.Site.bar0.pc ∈ [544, 1207, 3755]),
        by rw [hord]; rfl⟩
    · exact .inr (.inl ⟨rfl, by rw [hpc]; rfl, by rw [hord]; rfl⟩)
  have hw : warpOf L g < 12 := by omega
  have hsplit := Cross.barOrd_split hpre hX ht hw hlen
  rcases sc_event hpre hX hw he hend with ⟨-, hp⟩ | ⟨d, hJ, hev, hpc⟩ | ⟨d, hJ, hev, hpc⟩
  · simp [Prologue.ProKind] at hp
  · have hb := hJ.bar2
    simp only at hpc
    unfold Softmax.Ev at hev
    have hne : Softmax.kOf L g + 3 + 4 * Softmax.stOf L g ≠ 2 := by omega
    cases hs : d.site <;> simp only [hs] at hev hpc <;>
      simp only [Softmax.bar2Sync, Softmax.bar2Arrive, hs] at hb <;>
      simp only [Kind.bar.injEq, reduceCtorEq, exists_false] at hev
    case bar0 =>
      obtain ⟨-, -, rfl⟩ := hev
      exact .inl ⟨rfl, by rw [hpc]; decide, by omega⟩
    case gen => exact absurd hev.1.symm hne
    case barEnd =>
      obtain ⟨-, -, rfl⟩ := hev
      exact .inr (.inr ⟨rfl, by rw [hpc]; decide, by omega⟩)
  · have hb := hJ.bar2
    simp only at hpc
    obtain ⟨-, hev⟩ := hev
    have hne : ∀ st : Fin 2, Correction.kOf L g + 3 + 4 * st.val ≠ 2 := fun _ => by omega
    cases hs : d.site <;> simp only [hs] at hev hpc <;>
      simp only [Correction.bar2Sync, Correction.bar2Arrive, hs] at hb <;>
      simp only [Kind.bar.injEq, reduceCtorEq, false_and, exists_false] at hev
    case bar0 =>
      obtain ⟨-, -, rfl⟩ := hev
      exact .inl ⟨rfl, by rw [hpc]; decide, by omega⟩
    case sync st _ => exact absurd hev.1.symm (hne st)
    case barEnd =>
      obtain ⟨-, -, rfl⟩ := hev
      exact .inr (.inr ⟨rfl, by rw [hpc]; decide, by omega⟩)

/-- **Barrier 2's `bar.arrive` is its thread's last event on barrier 2.** -/
theorem bar2ArriveLast : Stats.Bar2ArriveLast X := by
  intro g i j pc cnt ev hi hij hj
  by_contra hb
  rw [Bool.not_eq_false] at hb
  obtain ⟨evpc, evk⟩ := ev
  obtain ⟨c', m', rfl⟩ : ∃ c' m', evk = .bar 2 c' m' := by
    cases evk <;> simp_all [Execution.isBarId]
  have hlt := Stats.barOrd_lt hi hij
  rcases bar2_event hpre hX hi with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h1⟩
  · cases h
  · cases h
  rcases bar2_event hpre hX hj with ⟨-, -, h2⟩ | ⟨-, -, h2⟩ | ⟨-, -, h2⟩ <;> omega

end

end Bar2

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The placement of the accesses and the tensor stores' boxes

The fields `storeBoxes`, `sharedPlaced`, `globalPlaced` and `globalWrites` of `ThreadInputs`, from
the thread layer's structures:

* **Boxes** (`storeBoxes`). Every tensor store is the store of an O map box at column `64 hh`
  (`StoreFacts.spec`), which starts 16-byte aligned (`Safety.tile_aligned`).
* **No non-coherent read** (`no_nc`). The kernel's assumptions allow no non-coherent load, so no
  event is one (`fires_not_nc`).
* **Shared bytes** (`sharedPlaced`). An access covering a shared byte is a thread's access, an MMA
  operand read, a tensor store's source read or a tensor load's write (`Execution.shared_intent`;
  the kernel has no CLC request and no bulk copy). A thread's access is of its own CTA
  (`AsyncFacts.access_own`), by a softmax thread to the statistics words
  (`Cross.soft_access_range`), by a correction thread to the statistics words or the staging
  buffers (`Cross.corr_access_range`), or by the MMA warp to the base word (`mma_access`); no other
  warp accesses memory (`Cross.access_warp13`). An MMA operand read is in a ring region of a CTA
  of its issuer's pair (`MmaReadsRings`, `RingFacts.read`); a tensor store reads a staging buffer
  of its CTA (`StoreSrc`); a tensor load writes a ring region of its CTA (`RingFacts.write`).
* **Global bytes** (`globalPlaced`, `globalWrites`). A thread accesses shared memory only
  (`OlderFacts.access_shared`). A tensor load reads an element byte of Q, K or V
  (`SmemElements.copy_readLoc`); a tensor store writes an element byte of O (as
  `Result.slot_write`). The other asynchronous accesses are of shared memory, or are absent from
  the kernel (no reduction, prefetch, CLC request or bulk copy). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof AsyncCopy PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Placed

/-- A footprint slot's indices are the slot's coordinates. -/
theorem slotAt_val {outer : Nat} {d : TensorDescriptor.Descriptor outer} {x y k : Nat}
    {slot : TensorTransfer.Slot d} (h : TensorTransfer.slotAt d x y k = some slot) :
    slot.1.val = x ∧ slot.2.1.val = y ∧ slot.2.2.val = k := by
  unfold TensorTransfer.slotAt at h
  split_ifs at h
  cases h
  exact ⟨rfl, rfl, rfl⟩

/-- **An element byte of a tensor lies in the tensor.** -/
theorem element_inTensor {base rows batch head row d k : Nat} (hb : batch < P.b)
    (hh : head < P.h) (hr : row < rows) (hd : d < 128) (hk : k < 2) :
    Safety.InTensor P base rows ((elementLoc P base rows batch head row d).at k) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [elementLoc, Loc.at]
    omega
  simp only [elementLoc, Loc.at, tensorBytes]
  have h1 : ((batch * rows + row) * P.h + head) * 128 + d < P.b * rows * P.h * 128 := by
    have e1 : batch * rows + row < P.b * rows := by
      calc batch * rows + row < batch * rows + rows := by omega
        _ = (batch + 1) * rows := by ring
        _ ≤ P.b * rows := Nat.mul_le_mul_right _ hb
    have e2 : (batch * rows + row) * P.h + head < P.b * rows * P.h := by
      calc (batch * rows + row) * P.h + head < (batch * rows + row) * P.h + P.h := by omega
        _ = (batch * rows + row + 1) * P.h := by ring
        _ ≤ P.b * rows * P.h := Nat.mul_le_mul_right _ e1
    omega
  have e3 : 256 * P.b * P.h * rows = P.b * rows * P.h * 128 * 2 := by ring
  omega

/-- A ring region is in the Q ring or the KV ring. -/
theorem region_rings {c : Nat} {b : FBar} {l : Loc} (hb : b.isFull) (h : InRegion L c b l) :
    Safety.InQRing L l ∨ Safety.InKvRing L l := by
  obtain ⟨hs, -, h1, h2⟩ := h
  cases b with
  | qFull st =>
    have := st.isLt
    simp only [FBar.regionOff, FBar.regionSize] at h1 h2
    exact .inl ⟨hs, by omega, by omega⟩
  | kvFull s =>
    have := s.isLt
    simp only [FBar.regionOff, FBar.regionSize] at h1 h2
    exact .inr ⟨hs, by omega, by simp only [sharedBytes]; omega⟩
  | _ => cases hb

/-- The thread of an access is launched. -/
theorem access_lt (hX : Consistent L kernel asms mem0 X) {g k : Nat} {a : Acc} {w : Bool}
    (h : X.Access (g, k) a w) : g < L.threads := by
  rcases h with ⟨bs, ⟨pc, he⟩, -⟩ | ⟨bs, ⟨pc, he⟩, -⟩ | ⟨old, new, pc, he⟩ <;>
    exact V5.Frame.lt_of_get hX he

/-- The kernel's assumptions allow no non-coherent load. -/
theorem asms_noNc (pc : Nat) : asms.any (·.ncLoads pc) = false := by
  simp [asms, Assumptions.all, Assumptions.idealArith, Assumptions.clusterMbar,
    Assumptions.approx, Assumptions.swExp2, Assumptions.peerBit, Assumptions.tcLd,
    Assumptions.commitOrder, Assumptions.pollAgree, Assumption.idealReal,
    Assumption.clusterScopeMbarAt, Assumption.approxExact, Assumption.segmentExact,
    Assumption.pairEvenAt, Assumption.tcLdDataflowAt, Assumption.commitOrderAt,
    Assumption.pollAgreeAt]

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- **No event is a non-coherent read.** -/
theorem no_nc {i : EvId} {a : Acc} {bs : List (Option Byte)} : ¬ X.NcReads i a bs := by
  rintro ⟨pc, he⟩
  obtain ⟨d, t, ins, o, -, -, -, -, -, hf⟩ :=
    event_origin hpre hX (tracked hpre hX) (J := fun _ _ _ => True)
      (fun g _ => Cross.trueJ_run L g) he nofun
  exact fires_not_nc (asms_noNc _) hf rfl

omit hpre in
/-- **The tensor stores' boxes start aligned.** -/
theorem storeBoxes (hs : StoreFacts P L X) : Safety.StoreBoxes X := by
  rintro ⟨g, k⟩ addr s ⟨pc, he⟩
  obtain ⟨st, hh, -, -, -, -, -, hspec⟩ := hs.spec (V5.Frame.lt_of_get hX he) he
  subst hspec
  simp only [oSpec, oOrigin]
  exact Safety.tile_aligned rfl _ _ _ _

/-- A tensor store's write of a global byte is a byte of O. -/
theorem store_write (hs : StoreFacts P L X) {i : EvId} {x y k : Nat} {a : Acc} {l : Loc}
    (hf : X.AsyncFootprint i (.write (.store x y k)) a) (hc : a.Covers l) :
    Safety.InTensor P P.oBase P.sq l := by
  obtain ⟨s, addr, ⟨pc, hget⟩, hloc, hsz⟩ := hf
  have hco := itemCoords hpre
  have hg := V5.Frame.lt_of_get hX hget
  obtain ⟨st, hh, -, -, -, -, hj, hspec⟩ := hs.spec hg hget
  rw [hspec] at hloc
  obtain ⟨hx, hy, hk⟩ := Result.oSpec_slot hloc
  obtain ⟨hb, hhd, -⟩ := Result.tile_lt hpre hco hj
  have hrow := Result.row_lt hpre hco hj st.isLt hy
  rw [Result.oSpec_writeLoc hx hy hk hh.isLt hrow hhd hb] at hloc
  rw [← Rings.covers_one hc hsz, ← Option.some.inj hloc]
  exact element_inTensor hb hhd hrow (by omega) hk

/-- A tensor load's read of a global byte is a byte of Q, K or V. -/
theorem load_read (hr : RingFacts L X) (hcp : RingCopies P L X) (ha : AsyncFacts P L X)
    {i : EvId} {x y k : Nat} {a : Acc} {l : Loc}
    (hf : X.AsyncFootprint i (.read (.load x y k)) a) (hc : a.Covers l) :
    Safety.InTensor P P.qBase P.sq l ∨ Safety.InTensor P P.kBase P.sk l ∨
      Safety.InTensor P P.vBase P.sk l := by
  obtain ⟨sp, addr, ⟨pc, hget⟩, hloc, hsz⟩ := hf
  obtain ⟨g, j⟩ := i
  have hg := V5.Frame.lt_of_get hX hget
  obtain ⟨b, hfull, hm, hsp⟩ := Safety.load_source hX hr hcp ha hget
  have hw := ha.copy_started hg hget hm hfull
  set cnt := ((X.tr g).take j).countP (issuesTo (b.loc L (pairBase L g)))
  subst hsp
  rw [TensorCopy.readLoc_source] at hloc
  obtain ⟨slot, hslot, -⟩ := Option.bind_eq_some_iff.mp hloc
  obtain ⟨rfl, rfl, rfl⟩ := slotAt_val hslot
  obtain ⟨hx, hy, hz⟩ := copy_slot hfull cnt slot
  obtain ⟨hbt, hhd, hrw, hd, hl⟩ := SmemElements.copy_readLoc hpre hfull cnt hw hx hy hz
  rw [TensorCopy.readLoc_source, hloc] at hl
  rw [← Rings.covers_one hc hsz, Option.some.inj hl]
  have hin := element_inTensor (base := SmemElements.inputBase P b) hbt hhd hrw hd hz
  cases b with
  | qFull st => exact .inl hin
  | kvFull s =>
    by_cases hs : s.val % 2 = 0
    · simp only [SmemElements.inputBase, SmemElements.inputRows, hs, ↓reduceIte] at hin ⊢
      exact .inr (.inl hin)
    · simp only [SmemElements.inputBase, SmemElements.inputRows, hs, ↓reduceIte] at hin ⊢
      exact .inr (.inr hin)
  | _ => cases hfull

/-- **Every global write is of O.** -/
theorem globalWrites (hs : StoreFacts P L X) (ho : OlderFacts P L X) (hr : RingFacts L X)
    (htm : TmemFacts L X) : Safety.GlobalWrites P X := by
  intro e a l hI hc hsp
  have hsa : a.loc.space ≠ .shared := fun h => hsp (hc.1.trans h)
  rcases e with ⟨g, k⟩ | ⟨i, p⟩
  · exact absurd (ho.access_shared hI) hsa
  obtain ⟨hw, hf⟩ := hI
  cases p with
  | writeStore x y k => exact store_write hpre hX hs hf hc
  | writeLoad x y k =>
    obtain ⟨pc', a', sp, b, -, -, -, hreg⟩ := hr.write (g := i.1) (k := i.2) ⟨a, true, ⟨hw, hf⟩, hc⟩
    exact absurd hreg.1 hsp
  | writeCta c =>
    obtain ⟨s, tg, ⟨pc, hci⟩, -⟩ := hf
    exact (htm.no_clc hci).elim
  | writeCopy =>
    obtain ⟨s, ⟨pc, hb⟩, -⟩ := hf
    exact (htm.no_bulk hb).elim
  | writeElem j =>
    obtain ⟨s, ⟨pc, hb⟩, -⟩ := hf
    exact (htm.no_bulk hb).elim
  | writePrefetch x y k => exact hf.elim
  | _ => simp [Part.writes] at hw

/-- **Every touched global byte is in a tensor.** -/
theorem globalPlaced (hs : StoreFacts P L X) (ho : OlderFacts P L X) (hr : RingFacts L X)
    (hcp : RingCopies P L X) (ha : AsyncFacts P L X) (htm : TmemFacts L X) (hsc : ScoreFacts L X)
    (hout : OutputFacts L X) : Safety.GlobalPlaced P X := by
  intro e a l ht hc hsp
  have hsa : a.loc.space ≠ .shared := fun h => hsp (hc.1.trans h)
  rcases ht with ⟨w, hI⟩ | ⟨i, bs, rfl, hnc⟩
  swap
  · exact (no_nc hpre hX hnc).elim
  rcases e with ⟨g, k⟩ | ⟨i, p⟩
  · exact absurd (ho.access_shared hI) hsa
  obtain ⟨hw, hf⟩ := hI
  cases p with
  | writeStore x y k => exact .inr (.inr (.inr (store_write hpre hX hs hf hc)))
  | writeLoad x y k =>
    obtain ⟨pc', a', sp, b, -, -, -, hreg⟩ := hr.write (g := i.1) (k := i.2) ⟨a, w, ⟨hw, hf⟩, hc⟩
    exact absurd hreg.1 hsp
  | writeCta c =>
    obtain ⟨s, tg, ⟨pc, hci⟩, -⟩ := hf
    exact (htm.no_clc hci).elim
  | writeCopy =>
    obtain ⟨s, ⟨pc, hb⟩, -⟩ := hf
    exact (htm.no_bulk hb).elim
  | writeElem j =>
    obtain ⟨s, ⟨pc, hb⟩, -⟩ := hf
    exact (htm.no_bulk hb).elim
  | readLoad x y k =>
    rcases load_read hpre hX hr hcp ha hf hc with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  | readStore x y k =>
    obtain ⟨s, addr, ⟨pc, hget⟩, hloc, -⟩ := hf
    obtain ⟨-, st, -, hsrc⟩ := hout.store_tma (V5.Frame.lt_of_get hX hget) hget
    exact absurd (hsrc.2.1 x y k a.loc hloc).1 hsa
  | readPrefetch x y k =>
    obtain ⟨s, addr, ⟨pc, hget⟩, -⟩ := hf
    exact (ha.no_prefetch hget).elim
  | readCopy =>
    rcases hf with ⟨s, ⟨pc, hb⟩, -⟩ | ⟨pc, hpf⟩
    · exact (htm.no_bulk hb).elim
    · exact (htm.no_prefetch hpf).elim
  | oldElem j =>
    obtain ⟨s, r, ⟨pc, hb⟩, -⟩ := hf
    exact (htm.no_bulk hb).elim
  | oldStore x y k =>
    obtain ⟨s, addr, ⟨pc, hget⟩, hred, -⟩ := hf
    obtain ⟨-, st, -, hsrc⟩ := hout.store_tma (V5.Frame.lt_of_get hX hget) hget
    rw [hsrc.1] at hred
    cases hred
  | mmaRead isB idx =>
    obtain ⟨-, ⟨d, s, acc, mask, -, hbl⟩ | ⟨c, -, -, ⟨pc, hci⟩, -⟩⟩ := hf
    · exact absurd (TcMma.OperandSpec.byteLoc_shared hbl) hsa
    · exact (hsc.no_cp _ _ ⟨pc, hci⟩).elim
  | _ => exact hf.elim

/-- **Every touched shared byte is in a region of a launched CTA.** -/
theorem sharedPlaced (ho : OlderFacts P L X) (hr : RingFacts L X) (ha : AsyncFacts P L X)
    (htm : TmemFacts L X) (hout : OutputFacts L X) (hmma : MmaReadsRings L X) :
    Safety.SharedPlaced L X := by
  have ht := tracked hpre hX
  have hgr := hpre.grid
  intro e a l hT hc hs
  rcases hT with ⟨w, hI⟩ | ⟨i, bs, rfl, hnc⟩
  swap
  · exact (no_nc hpre hX hnc).elim
  rcases Execution.shared_intent hI hc hs with ⟨⟨g, k⟩, rfl, hA⟩ | ⟨i, isB, idx, rfl⟩ |
    ⟨i, x, y, k, rfl⟩ | ⟨i, x, y, k, rfl⟩ | ⟨i, c, s, tg, -, ⟨pc, hci⟩, -⟩ |
    ⟨i, q, s, -, ⟨pc, hb⟩⟩ | ⟨i, -, ⟨pc, hpf⟩⟩
  · have hg := access_lt hX hA
    have hown := ha.access_own hA (ho.access_shared hA)
    refine ⟨by rw [hc.2.1, hown]; exact cta_lt hg, ?_⟩
    have h13 := Cross.access_warp13 hpre hX ht hA
    by_cases h8 : warpOf L g < 8
    · obtain ⟨h1, h2⟩ := Cross.soft_access_range hpre hX ht h8 hA hc
      exact .inr (.inl ⟨hs, h1, h2⟩)
    by_cases h12 : warpOf L g < 12
    · rcases Cross.corr_access_range hpre hX ht (by omega) h12 hA hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inr (.inl ⟨hs, h1, h2⟩)
      · exact .inr (.inr (.inl ⟨hs, h1, h2⟩))
    · obtain ⟨hloc, hsz⟩ := mma_access hpre hX ht (by omega) hA
      obtain ⟨-, -, h1, h2⟩ := hc
      rw [hloc] at h1 h2
      rw [hsz] at h2
      simp only [Mma.baseAt] at h1 h2
      exact .inl ⟨hs, by omega, by omega⟩
  · obtain ⟨c, b, hb, hreg⟩ := hmma i isB idx l ⟨a, w, hI, hc⟩ hs
    obtain ⟨-, -, hcta, -⟩ := hr.read (g := i.1) (k := i.2) ⟨a, w, hI, hc⟩ hb hreg
    obtain ⟨-, ⟨d, s, acc, mask, ⟨pc, hget⟩, -⟩ | ⟨c, k, cta, ⟨pc, hci⟩, -⟩⟩ := hI.2
    · have hg := cta_lt (V5.Frame.lt_of_get hX hget)
      refine ⟨by rw [hreg.2.1]; omega, .inr (.inr (.inr (region_rings hb hreg)))⟩
    · have hg := cta_lt (V5.Frame.lt_of_get hX hci)
      refine ⟨by rw [hreg.2.1]; omega, .inr (.inr (.inr (region_rings hb hreg)))⟩
  · obtain ⟨-, sp, addr, ⟨pc, hget⟩, hloc, hsz⟩ := hI
    have hg := V5.Frame.lt_of_get hX hget
    obtain ⟨-, st, hst, hsrc⟩ := hout.store_tma hg hget
    have hl := hsrc.2.1 x y k a.loc hloc
    rw [Rings.covers_one hc hsz] at hl
    obtain ⟨h1, h2, h3, h4⟩ := hl
    exact ⟨by rw [h2]; exact cta_lt hg, .inr (.inr (.inl ⟨h1, by omega, by omega⟩))⟩
  · obtain ⟨pc, a', sp, b, hget, hb, -, hreg⟩ := hr.write (g := i.1) (k := i.2) ⟨a, w, hI, hc⟩
    exact ⟨by rw [hreg.2.1]; exact cta_lt (V5.Frame.lt_of_get hX hget),
      .inr (.inr (.inr (region_rings hb hreg)))⟩
  · exact (htm.no_clc hci).elim
  · exact (htm.no_bulk hb).elim
  · exact (htm.no_prefetch hpf).elim

end

end Placed

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The thread layer's interface structures (I): the safety inputs

Each structure of the thread layer's interface that `safe_goal` takes (`ThreadInputs`), for
every consistent execution, from its field theorems (`Ref/Facts*.lean`). A field proved
role by role is assembled by cases on the thread's warp. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace FactsAll

theorem writes (hX : Consistent L kernel asms mem0 X) : WriteFacts L X where
  global := WriteFacts_global hX
  started := WriteFacts_started hX

/-- A successful wait is in a canonical spin. -/
theorem spin (hX : Consistent L kernel asms mem0 X) :
    ∀ w pc m q acq sc, X.get w = some ⟨pc, .wait m q true acq sc⟩ →
      ∃ exit, kernel.CanonicalSpin pc exit :=
  fun _ _ _ _ _ _ he => kernel_spins hX he

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

theorem cluster : ClusterFacts L X where
  arrive := ClusterFacts_arrive hpre hX (tracked hpre hX)
  wait := ClusterFacts_wait hpre hX (tracked hpre hX)
  cl_only := ClusterFacts_cl_only hpre hX (tracked hpre hX)
  post := ClusterFacts_post hpre hX (tracked hpre hX)
  shfl0 := ClusterFacts_shfl0 hpre hX (tracked hpre hX)
  fence := ClusterFacts_fence hpre hX (tracked hpre hX)
  init_site := ClusterFacts_init_site hpre hX (tracked hpre hX)

theorem ringCopies : RingCopies P L X where
  copy := RingCopies_copy hpre hX (tracked hpre hX)

theorem score : ScoreFacts L X where
  no_cp := ScoreFacts_no_cp hX
  no_shift := ScoreFacts_no_shift hX
  mma_cells := ScoreFacts_mma_cells hpre hX (tracked hpre hX)
  tc_one := ScoreFacts_tc_one hpre hX (tracked hpre hX)
  mma_acc := ScoreFacts_mma_acc' hpre hX (tracked hpre hX)
  qk_polls := ScoreFacts_qk_polls hpre hX (tracked hpre hX)
  pv_polls := ScoreFacts_pv_polls hpre hX (tracked hpre hX)
  pv_qk := ScoreFacts_pv_qk hpre hX (tracked hpre hX)
  tc_role := ScoreFacts_tc_role hpre hX (tracked hpre hX)
  tc_shape := ScoreFacts_tc_shape hpre hX (tracked hpre hX)
  soft_ld := ScoreFacts_soft_ld hpre hX (tracked hpre hX)
  soft_st := ScoreFacts_soft_st hpre hX (tracked hpre hX)
  soft_ld_st := ScoreFacts_soft_ld_st hpre hX (tracked hpre hX)
  soft_st_one := ScoreFacts_soft_st_one hpre hX (tracked hpre hX)

theorem route : RouteFacts L X where
  soft_p := RouteFacts_soft_p hpre hX (tracked hpre hX)
  soft_gen := RouteFacts_soft_gen hpre hX (tracked hpre hX)
  corr_p := RouteFacts_corr_p hpre hX (tracked hpre hX)
  corr_ld := RouteFacts_corr_ld hpre hX (tracked hpre hX)
  mma_commit := RouteFacts_mma_commit hpre hX (tracked hpre hX)
  mma_elect := RouteFacts_mma_elect hpre hX (tracked hpre hX)
  mma_pv := RouteFacts_mma_pv hpre hX (tracked hpre hX)

theorem tcmma : TcMmaThreadFacts L X where
  mma_desc := TcMmaThreadFacts_mma_desc hpre hX (tracked hpre hX)
  qk_acc := TcMmaThreadFacts_qk_acc hpre hX (tracked hpre hX)
  pv_acc := TcMmaThreadFacts_pv_acc hpre hX (tracked hpre hX)
  soft_f16 := TcMmaThreadFacts_soft_f16 hpre hX (tracked hpre hX)
  corr_f32 := TcMmaThreadFacts_corr_f32 hpre hX (tracked hpre hX)
  soft_low := TcMmaThreadFacts_soft_low hpre hX (tracked hpre hX)
  soft_high := TcMmaThreadFacts_soft_high hpre hX (tracked hpre hX)
  mma_collector := TcMmaThreadFacts_mma_collector hpre hX (tracked hpre hX)

theorem store : StoreFacts P L X where
  spec := StoreFacts_spec hpre hX (tracked hpre hX)
  issued := StoreFacts_issued hpre hX (tracked hpre hX)

theorem thread : ThreadFacts L X where
  toPrologueFacts := prologueFacts hpre hX
  tracked := tracked hpre hX
  init_site := ThreadFacts_init_site hpre hX (tracked hpre hX)
  cluster_ops := ThreadFacts_cluster_ops hpre hX (tracked hpre hX)

/-- Every MMA operand read is in a ring region (`mmaReadsRings`). -/
theorem mmaReads : MmaReadsRings L X :=
  SmemElements.mmaReadsRings hpre (score hpre hX) (tcmma hpre hX)
    (mmaSmemFacts hpre hX (tracked hpre hX))

theorem older : OlderFacts P L X where
  access_shared := OlderFacts_access_shared hpre hX (tracked hpre hX)
  access_low := OlderFacts_access_low hpre hX (tracked hpre hX) (Cross.lowAccessLow hpre hX)
  base_write := OlderFacts_base_write hpre hX (tracked hpre hX) (Cross.baseFree hpre hX)
    (Cross.MmaBaseWrite_mma hpre hX (tracked hpre hX))
  base_written := OlderFacts_base_written hpre hX (tracked hpre hX)
  base_read := OlderFacts_base_read hpre hX (tracked hpre hX) (Cross.baseFree hpre hX)
    (Cross.MmaBaseRead_mma hpre hX (tracked hpre hX))
  soft_stats_exit := OlderFacts_soft_stats_exit hpre hX (tracked hpre hX)
  corr_stats_sync := OlderFacts_corr_stats_sync hpre hX (tracked hpre hX)

theorem tmem : TmemFacts L X where
  event := TmemFacts_event hpre hX (tracked hpre hX)
  exit := TmemFacts_exit hpre hX (tracked hpre hX)
  dealloc_base := TmemFacts_dealloc_base hpre hX (tracked hpre hX)
  hs_arrive := by
    intro g k pc tx c cta m rel sc hg he hm
    by_cases h12 : warpOf L g = 12
    · exact TmemFacts_hs_arrive_mma hpre hX (tracked hpre hX) hg h12 he hm
    · exact TmemFacts_hs_arrive_other hpre hX (tracked hpre hX) hg h12 he hm
  hs_wait := by
    intro g k pc p cta m ok acq sc hg he hm
    by_cases h12 : warpOf L g = 12
    · exact TmemFacts_hs_wait_mma hpre hX (tracked hpre hX) hg h12 he hm
    · exact TmemFacts_hs_wait_other hpre hX (tracked hpre hX) hg h12 he hm
  hs_tensor := TmemFacts_hs_tensor hpre hX (tracked hpre hX)
  hs_commit := TmemFacts_hs_commit hpre hX (tracked hpre hX)
  no_bulk := TmemFacts_no_bulk hX
  no_arriveOn := TmemFacts_no_arriveOn hX
  no_prefetch := TmemFacts_no_prefetch hX
  no_rmw := TmemFacts_no_rmw hX
  no_clc := TmemFacts_no_clc hX
  no_inval := TmemFacts_no_inval hX

theorem rings : RingFacts L X where
  poll := by
    intro g k pc p c b ok acq sc hg he hb
    by_cases h12 : warpOf L g = 12
    · exact RingFacts_poll_mma hpre hX (tracked hpre hX) hg h12 he hb
    by_cases h14 : warpOf L g = 14
    · exact RingFacts_poll_loader hpre hX (tracked hpre hX) hg h14 he hb
    · exact RingFacts_poll_other hpre hX (tracked hpre hX) hg h12 h14 he hb
  spins := RingFacts_spins hX
  arrive := by
    intro g k pc tx cnt c b rel sc hg he hb
    by_cases h14 : warpOf L g = 14
    · exact RingFacts_arrive_loader hpre hX (tracked hpre hX) hg h14 he hb
    · exact RingFacts_arrive_other hpre hX (tracked hpre hX) hg h14 he hb
  issue := RingFacts_issue hpre hX (tracked hpre hX)
  issue_use := RingFacts_issue_use hpre hX (tracked hpre hX)
  commit := RingFacts_commit hpre hX (tracked hpre hX)
  write := RingFacts_write hpre hX (tracked hpre hX)
  only_copies := RingFacts_only_copies hpre hX (tracked hpre hX) (Cross.lowAccessLow hpre hX)
  read := RingFacts_read hpre hX (tracked hpre hX)
  cover := RingFacts_cover hpre hX (tracked hpre hX)
  drain := RingFacts_drain hpre hX (tracked hpre hX)
  init := RingFacts_init hpre hX (tracked hpre hX)
  init_done := RingFacts_init_done hpre hX (tracked hpre hX)

theorem async : AsyncFacts P L X where
  mbar_pair := AsyncFacts_mbar_pair hpre hX (tracked hpre hX) (Cross.syncNamed hpre hX)
    (Cross.commitTargets hpre hX) (Cross.commitCluster hpre hX)
  copy_ring := AsyncFacts_copy_ring hpre hX (tracked hpre hX)
  access_own := AsyncFacts_access_own hpre hX (tracked hpre hX)
  mma_pair := AsyncFacts_mma_pair hpre hX (tracked hpre hX)
  store_base := AsyncFacts_store_base hX
  copy_started := AsyncFacts_copy_started hpre hX (tracked hpre hX)
  store_bounds := AsyncFacts_store_bounds hpre hX (tracked hpre hX)
  no_prefetch := AsyncFacts_no_prefetch hX

theorem stats : StatsFacts L X where
  bar_form := by
    intro g i pc id cnt m hg he
    by_cases h8 : warpOf L g < 8
    · exact Facts.Soft.bar_form hpre hX (tracked hpre hX) h8 he
    by_cases h12 : warpOf L g < 12
    · exact Facts.Corr.bar_form hpre hX (tracked hpre hX) (by omega) h12 he
    · exact StatsFacts_bar_form_high hpre hX (tracked hpre hX) hg (by omega) he
  bar_warp := StatsFacts_bar_warp hpre hX (tracked hpre hX) (Cross.barAgree hpre hX)
  soft_credit := StatsFacts_soft_credit hpre hX (tracked hpre hX)
  corr_credit := StatsFacts_corr_credit hpre hX (tracked hpre hX)
  credit_arrive := by
    intro g i pc tx cnt c st rel sc hg hst he
    by_cases hc : 8 ≤ warpOf L g ∧ warpOf L g < 12
    · exact Facts.Corr.credit_arrive hpre hX (tracked hpre hX) hc.1 hc.2 hst he
    · exact StatsFacts_credit_arrive_other hpre hX (tracked hpre hX) hg hc hst he
  credit_poll := StatsFacts_credit_poll hpre hX (tracked hpre hX)
  credit_tensor := StatsFacts_credit_tensor hpre hX (tracked hpre hX)
  credit_commit := StatsFacts_credit_commit hpre hX (tracked hpre hX)
  stats_access := by
    intro g i a w l hg ha hc hin
    by_cases h8 : warpOf L g < 8
    · exact Facts.Soft.stats_access hpre hX (tracked hpre hX) h8 ha hc hin
    by_cases h12 : warpOf L g < 12
    · exact Facts.Corr.stats_access hpre hX (tracked hpre hX) (by omega) h12 ha hc hin
    · exact StatsFacts_stats_access_high hpre hX (tracked hpre hX) hg (by omega) ha hc hin

/-- The correction warps' statistics barriers with their senders (`Cross.StatsGroup`, from
`Stats.shape` and `Stats.sources`). -/
theorem statsGroup : StatsGroup L X := fun k hk =>
  ⟨Stats.pair 0 k, Stats.shape hpre (by decide) hk, Stats.sources (stats hpre hX) hk,
    by simp [Stats.pair]⟩

theorem output : OutputFacts L X where
  staging_access := by
    intro g i a w l hg ha hc hin
    by_cases hw : 8 ≤ warpOf L g ∧ warpOf L g < 12
    · exact Facts.Corr.staging_access hpre hX (tracked hpre hX) hw.1 hw.2 ha hc hin
    · exact OutputFacts_staging_access_other hpre hX (tracked hpre hX) hg hw ha hc hin
  store_tma := OutputFacts_store_tma hpre hX (tracked hpre hX)
  staged_arrive := by
    intro g i pc tx cnt c st rel sc hg hst he
    by_cases hw : 8 ≤ warpOf L g ∧ warpOf L g < 12
    · exact Facts.Corr.staged_arrive hpre hX (tracked hpre hX) hw.1 hw.2 hst he
    · exact OutputFacts_staged_arrive_other hpre hX (tracked hpre hX) hg hw hst he
  staged_poll := OutputFacts_staged_poll hpre hX (tracked hpre hX)
  free_arrive := OutputFacts_free_arrive hpre hX (tracked hpre hX)
  free_poll := by
    intro g i pc p c st ok acq sc hg hst he
    by_cases hw : 8 ≤ warpOf L g ∧ warpOf L g < 12
    · exact Facts.Corr.free_poll hpre hX (tracked hpre hX) hw.1 hw.2 hst he
    · exact OutputFacts_free_poll_other hpre hX (tracked hpre hX) hg hw hst he
  stage_tensor := OutputFacts_stage_tensor hpre hX (tracked hpre hX)
  stage_commit := OutputFacts_stage_commit hpre hX (tracked hpre hX)
  corr_cover := OutputFacts_corr_cover hpre hX (tracked hpre hX)

theorem pready : PReadyFacts L X where
  p_arrive := by
    intro g i pc tx cnt c st rel sc hg hst he
    by_cases h8 : warpOf L g < 8
    · exact Facts.Soft.p_arrive hpre hX (tracked hpre hX) h8 hst he
    by_cases h12 : warpOf L g < 12
    · exact Facts.Corr.p_arrive hpre hX (tracked hpre hX) (by omega) h12 hst he
    · exact PReadyFacts_p_arrive_other hpre hX (tracked hpre hX) hg (by omega) hst he
  p_poll := by
    intro g i pc p c st ok acq sc hg hst he
    by_cases h12 : warpOf L g = 12
    · exact PReadyFacts_p_poll_mma hpre hX (tracked hpre hX) hg h12 hst he
    · exact PReadyFacts_p_poll_other hpre hX (tracked hpre hX) hg h12 hst he
  p_tensor := PReadyFacts_p_tensor hpre hX (tracked hpre hX)
  p_commit := PReadyFacts_p_commit hpre hX (tracked hpre hX)

theorem sfull : SFullFacts L X where
  s_arrive := SFullFacts_s_arrive hpre hX (tracked hpre hX)
  s_tensor := SFullFacts_s_tensor hpre hX (tracked hpre hX)
  s_poll := SFullFacts_s_poll hpre hX (tracked hpre hX)
  s_commit := SFullFacts_s_commit hpre hX (tracked hpre hX)

theorem ofull : OFullFacts L X where
  o_arrive := OFullFacts_o_arrive hpre hX (tracked hpre hX)
  o_tensor := OFullFacts_o_tensor hpre hX (tracked hpre hX)
  o_poll := by
    intro g i pc p c st ok acq sc hg hst he
    by_cases hw : 8 ≤ warpOf L g ∧ warpOf L g < 12
    · exact Facts.Corr.o_poll hpre hX (tracked hpre hX) hw.1 hw.2 hst he
    · exact OFullFacts_o_poll_other hpre hX (tracked hpre hX) hg hw hst he
  o_commit := OFullFacts_o_commit hpre hX (tracked hpre hX)

theorem p2 : P2Facts L X where
  p2_arrive := P2Facts_p2_arrive hpre hX (tracked hpre hX)
  p2_poll := by
    intro g i pc p c st ok acq sc hg hst he
    by_cases h12 : warpOf L g = 12
    · exact P2Facts_p2_poll_mma hpre hX (tracked hpre hX) hg h12 hst he
    · exact P2Facts_p2_poll_other hpre hX (tracked hpre hX) hg h12 hst he
  p2_tensor := P2Facts_p2_tensor hpre hX (tracked hpre hX)
  p2_commit := P2Facts_p2_commit hpre hX (tracked hpre hX)
  soft_warpBar := P2Facts_soft_warpBar hpre hX (tracked hpre hX)

theorem oacc : OAccFacts L X where
  corr_ld := OAccFacts_corr_ld hpre hX (tracked hpre hX)
  corr_st := OAccFacts_corr_st hpre hX (tracked hpre hX)
  corr_ld_st := OAccFacts_corr_ld_st hpre hX (tracked hpre hX)
  corr_st_one := OAccFacts_corr_st_one hpre hX (tracked hpre hX)

theorem floats : FloatFacts L X where
  mma_kind := FloatFacts_mma_kind hpre hX (tracked hpre hX)
  corr_rd := FloatFacts_corr_rd hpre hX (tracked hpre hX)
  soft_store_f32 := FloatFacts_soft_store_f32 hpre hX (tracked hpre hX)
  soft_store_one := FloatFacts_soft_store_one hpre hX (tracked hpre hX)
  soft_arrive_store := FloatFacts_soft_arrive_store hpre hX (tracked hpre hX)
  shfl_form := FloatFacts_shfl_form hpre hX (tracked hpre hX)
  shfl_uniform := FloatFacts_shfl_uniform hpre hX (tracked hpre hX)
  shfl_live := FloatFacts_shfl_live hpre hX (tracked hpre hX)

theorem tmemLife : TmemLifeFacts L X where
  bar2_warp := TmemLifeFacts_bar2_warp hpre hX (tracked hpre hX)
  bar2_alloc := TmemLifeFacts_bar2_alloc hpre hX (tracked hpre hX)
  exit_bar2 := TmemLifeFacts_exit_bar2 hpre hX (tracked hpre hX)
    (Cross.MmaExitBar2_mma hpre hX (tracked hpre hX))
  tc_sync := TmemLifeFacts_tc_sync hpre hX (tracked hpre hX)
  mma_sync := TmemLifeFacts_mma_sync hpre hX (tracked hpre hX)
  wait_bar2 := TmemLifeFacts_wait_bar2 hpre hX (tracked hpre hX)
  corr_items := TmemLifeFacts_corr_items hpre hX (tracked hpre hX)
  mma_item := TmemLifeFacts_mma_item hpre hX (tracked hpre hX)
  dealloc_sync := TmemLifeFacts_dealloc_sync hpre hX (tracked hpre hX)
  dealloc_wait := TmemLifeFacts_dealloc_wait hpre hX (tracked hpre hX)
  hs_release := by
    intro g y pc tx c cta rel sc hg he
    by_cases h12 : warpOf L g = 12
    · exact TmemLifeFacts_hs_release_mma hpre hX (tracked hpre hX) hg h12 he
    · exact TmemLifeFacts_hs_release_other hpre hX (tracked hpre hX) hg h12 he

theorem exit : ExitFacts P L X where
  bar2_warp := ExitFacts_bar2_warp hpre hX (tracked hpre hX)
  bar2_exit := ExitFacts_bar2_exit hpre hX (tracked hpre hX)
    (Cross.MmaExitBar2_mma hpre hX (tracked hpre hX))
  wait_own := ExitFacts_wait_own hpre hX (tracked hpre hX)
  peer_bar2 := ExitFacts_peer_bar2 hpre hX (tracked hpre hX) (Cross.peerBar2High hpre hX)
  hs_arrive := by
    intro g k pc tx cnt cta rel sc hg he
    by_cases h12 : warpOf L g = 12
    · exact ExitFacts_hs_arrive_mma hpre hX (tracked hpre hX) hg h12 he
    · exact ExitFacts_hs_arrive_other hpre hX (tracked hpre hX) hg h12 he
  hs_wait := by
    intro g k pc p cta acq sc hg he
    by_cases h12 : warpOf L g = 12
    · exact ExitFacts_hs_wait_mma hpre hX (tracked hpre hX) hg h12 he
    · exact ExitFacts_hs_wait_other hpre hX (tracked hpre hX) hg h12 he
  mma_exit := ExitFacts_mma_exit hpre hX (tracked hpre hX)
  mma_full := ExitFacts_mma_full hpre hX (tracked hpre hX)
  soft_exit := ExitFacts_soft_exit hpre hX (tracked hpre hX)
  corr_exit := ExitFacts_corr_exit hpre hX (tracked hpre hX)
  mma_ofull := ExitFacts_mma_ofull hpre hX (tracked hpre hX)
  sfull_commit := ExitFacts_sfull_commit hpre hX (tracked hpre hX)
  ofull_commit := ExitFacts_ofull_commit hpre hX (tracked hpre hX)
  commit_target := ExitFacts_commit_target hpre hX (tracked hpre hX)
  loader_q := ExitFacts_loader_q hpre hX (tracked hpre hX)
  q_next := ExitFacts_q_next hpre hX (tracked hpre hX)

/-- The base word's reads are ordered (`BaseWord.baseRead`, from the structures above). -/
theorem baseRead : TmemAlloc.BaseRead L X :=
  BaseWord.baseRead hpre hX (stats hpre hX) (tmem hpre hX) (tmemLife hpre hX)
    (async hpre hX) (older hpre hX) (rings hpre hX) (output hpre hX) (mmaReads hpre hX)
    (baseOrdered' hpre hX (rings hpre hX) (output hpre hX) (tmem hpre hX) (mmaReads hpre hX)
      (stats hpre hX) (tmemLife hpre hX) (async hpre hX) (older hpre hX))

end

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

theorem tc : TcFacts L X where
  commit_spec := TcFacts_commit_spec hpre hX (tracked hpre hX)
  init_done := TcFacts_init_done hpre hX (tracked hpre hX)
  mma_reads := TcFacts_mma_reads hpre hX (tracked hpre hX)
  mma_cell := TcFacts_mma_cell hpre hX (tracked hpre hX)
  qk_smem := TcFacts_qk_smem' hpre hX (tracked hpre hX)
  mma_shape := TcFacts_mma_shape hpre hX (tracked hpre hX)
  ub_stop := TcFacts_ub_stop hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre)
  stop_cause := TcFacts_stop_cause hpre hX (tracked hpre hX)
    (Cross.nextStops hpre hX)

theorem warp : WarpSyncFacts L X where
  poll_round := WarpSyncFacts_poll_round hpre hX (tracked hpre hX)
    (Cross.pollAgree_of_rest hpre hX (tracked hpre hX) (Cross.pollAgreeRest hpre hX))
  poll_order := WarpSyncFacts_poll_order hpre hX (tracked hpre hX)
    (Cross.pollColl hpre hX (tracked hpre hX)) (Cross.pollRest hpre hX (statsGroup hpre hX))
  tc_seq := WarpSyncFacts_tc_seq hpre hX (tracked hpre hX)
    (Cross.tcAgree hpre hX (baseRead hpre hX))
  tc_count := WarpSyncFacts_tc_count hpre hX (tracked hpre hX)
    (Cross.tcExitAgree hpre hX) (Cross.tcExitAbove hpre hX)

/-- **`ThreadInputs`**: the thread layer's exports `safe_goal` takes. -/
theorem threadInputs : ThreadInputs P L X :=
  { cluster := cluster hpre hX
    tmem := tmem hpre hX
    stats := stats hpre hX
    output := output hpre hX
    rings := rings hpre hX
    score := score hpre hX
    reg := RegFacts_holds hpre hX (tracked hpre hX)
    async := async hpre hX
    ringCopies := ringCopies hpre hX
    init := initFacts' hpre hX
    oacc := oacc hpre hX
    tc := tc hpre hX
    thread := thread hpre hX
    route := route hpre hX
    pready := pready hpre hX
    p2 := p2 hpre hX
    sfull := sfull hpre hX
    ofull := ofull hpre hX
    floats := floats hpre hX
    tmemLife := tmemLife hpre hX
    tcmma := tcmma hpre hX
    warp := warp hpre hX
    exit := exit hpre hX
    older := older hpre hX
    store := store hpre hX
    cover := coverFacts hpre hX (tracked hpre hX)
    spare := SpareUnused_holds hpre hX (tracked hpre hX) (Cross.syncNamed hpre hX)
      (Cross.commitTargets hpre hX)
    noRelease := ProgressAsyncFacts_no_release hpre hX (tracked hpre hX)
    spin := spin hX
    bar2ArriveLast := Bar2.bar2ArriveLast hpre hX
    storeBoxes := Placed.storeBoxes hX (store hpre hX)
    sharedPlaced := Placed.sharedPlaced hpre hX (older hpre hX) (rings hpre hX) (async hpre hX)
      (tmem hpre hX) (output hpre hX) (mmaReads hpre hX)
    globalPlaced := Placed.globalPlaced hpre hX (store hpre hX) (older hpre hX) (rings hpre hX)
      (ringCopies hpre hX) (async hpre hX) (tmem hpre hX) (score hpre hX) (output hpre hX)
    globalWrites := Placed.globalWrites hpre hX (store hpre hX) (older hpre hX) (rings hpre hX)
      (tmem hpre hX)
    mmaReads := mmaReads hpre hX }

end

end FactsAll

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The thread layer's interface structures (II): the progress, result and value inputs

The bundles `Progress.Remaining` takes (`NextFacts`, `ProgressPolls`, `PollInputs`,
`WarpCollFacts`, `WaitInputs`, `AsyncInputs`), `ResultInputs` and `ValueFacts`, for every
consistent execution, from their field theorems. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace FactsAll

theorem pollInputs (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) :
    PollInputs P L X where
  route := route hpre hX
  pready := pready hpre hX
  p2 := p2 hpre hX
  sfull := sfull hpre hX
  ofull := ofull hpre hX
  older := older hpre hX

/-- FA4's code has no `cp.async` group wait. -/
theorem kernel_noAsyncWait : kernel.code.all (fun ins => !asyncWaitOp ins.op) = true := by
  decide +kernel

/-- **FA4 makes no `cp.async` group wait.** -/
theorem no_asyncWait (hX : Consistent L kernel asms mem0 X) {i : EvId} {pc n : Nat} :
    X.get i ≠ some ⟨pc, .asyncWait n⟩ := fun he =>
  no_kind_of_code hX asyncWaitOp (fun k => ∃ n, k = .asyncWait n)
    (fun _ ⟨_, h⟩ => by cases h) (fun hf ⟨_, hk⟩ => Flow.fires_asyncWait_op hf hk)
    kernel_noAsyncWait he ⟨_, rfl⟩

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

theorem next : NextFacts L X where
  fire := NextFacts_fire hpre
  alloc_next := NextFacts_alloc_next hpre hX
  alloc_result_event := Cross.alloc_result_event hpre hX (tracked hpre hX)
  reg_entry := NextFacts_reg_entry hpre hX noRegReentry_all

theorem polls : ProgressPolls L X where
  loader :=
    { poll := LoaderPollFacts_poll hpre hX (tracked hpre hX)
      started := LoaderPollFacts_started hpre hX (tracked hpre hX)
      lane := LoaderPollFacts_lane hpre hX (tracked hpre hX)
      lag := LoaderPollFacts_lag hpre hX (tracked hpre hX) }
  mmaRing :=
    { poll := MmaRingPollFacts_poll hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre)
      commits := MmaRingPollFacts_commits hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre)
      arrive := MmaRingPollFacts_arrive hpre hX (tracked hpre hX)
      copies := MmaRingPollFacts_copies hpre hX (tracked hpre hX) }
  pReady :=
    { poll := PReadyPollFacts_poll hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre)
      lag_soft := PReadyPollFacts_lag_soft hpre hX (tracked hpre hX)
      lag_corr := PReadyPollFacts_lag_corr hpre hX (tracked hpre hX) }
  p2 :=
    { poll := P2PollFacts_poll hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre)
      lag_soft := P2PollFacts_lag_soft hpre hX (tracked hpre hX) }
  handshake :=
    { poll := HandshakePollFacts_poll hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre)
      lag := HandshakePollFacts_lag hpre hX (tracked hpre hX) }
  sFull :=
    { poll := SFullPollFacts_poll hpre hX (tracked hpre hX)
      lag := SFullPollFacts_lag hpre hX (tracked hpre hX) }
  credit :=
    { poll := CreditPollFacts_poll hpre hX (tracked hpre hX)
      lag := CreditPollFacts_lag hpre hX (tracked hpre hX) }
  oFull :=
    { poll := OFullPollFacts_poll hpre hX (tracked hpre hX)
      lag := OFullPollFacts_lag hpre hX (tracked hpre hX) }
  free :=
    { poll := FreePollFacts_poll hpre hX (tracked hpre hX)
      lag := FreePollFacts_lag hpre hX (tracked hpre hX) }
  staged :=
    { poll := StagedPollFacts_poll hpre hX (tracked hpre hX)
      lag := StagedPollFacts_lag hpre hX (tracked hpre hX) }

theorem warpColl : WarpCollFacts L X :=
  have ⟨_, hs⟩ := Sched.warpSched_all hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre)
  { shape := WarpCollFacts_shape hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre) hs
    last := WarpCollFacts_last hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre) hs
    exit := WarpCollFacts_exit
      (Sched.warpExitAgree_all hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre))
      (Sched.warpExitAbove_all hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre))
    lag := WarpCollFacts_lag hs (Sched.warpLagPos hpre hX (Cross.sitesTmplOk hpre)) }

theorem waits : Progress.WaitInputs L X :=
  { cluster := cluster hpre hX
    tmem := tmem hpre hX
    stats := stats hpre hX
    tmemLife := tmemLife hpre hX
    regMatch := regMatch_of (RegFacts_holds hpre hX (tracked hpre hX))
    regExit := regExit_of (RegFacts_holds hpre hX (tracked hpre hX))
    waits :=
      { reg :=
          { before := RegWaitFacts_before hpre hX (tracked hpre hX)
            after := RegWaitFacts_after hpre hX (tracked hpre hX) }
        tc := tcWaitFacts
          (Sched.tcSched_all hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre))
          (Cross.tcStepUp hpre hX)
        tmem := tmemWaitFacts (Sched.tmemSched hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre))
          fun hg he => ((tmem hpre hX).event hg he).1
        cluster :=
          { state_time := ClusterWaitFacts_state_time hpre hX (tracked hpre hX)
            end_time := ClusterWaitFacts_end_time hpre hX (tracked hpre hX)
            live := ClusterWaitFacts_live hpre hX (tracked hpre hX)
            arrive_pc := ClusterWaitFacts_arrive_pc hpre hX (tracked hpre hX)
            wait_pc := ClusterWaitFacts_wait_pc hpre hX (tracked hpre hX) }
        bar := barWaitFacts (Sched.barSched hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre))
          (Sched.barMember hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre))
          (Sched.barNoExit hpre hX (tracked hpre hX) (Cross.sitesTmplOk hpre))
          (Cross.barStepUp hpre hX) }
    no_asyncWait := no_asyncWait hX }

theorem asyncInputs {P' : Params} (hpre' : Pre P' L mem0) : AsyncInputs P' L X :=
  { cluster := cluster hpre hX
    init := initFacts' hpre hX
    tmem := tmem hpre hX
    rings := rings hpre hX
    ringCopies := ringCopies hpre' hX
    async := async hpre' hX
    output := output hpre hX
    store := store hpre' hX
    writes := writes hX
    score := score hpre hX
    tc := tc hpre hX
    tcmma := tcmma hpre hX
    progress :=
      { copy_route := ProgressAsyncFacts_copy_route hpre hX (tracked hpre hX)
        store_valid := ProgressAsyncFacts_store_valid hpre hX (tracked hpre hX)
        write_length := ProgressAsyncFacts_write_length hpre hX (tracked hpre hX)
        no_release := ProgressAsyncFacts_no_release hpre hX (tracked hpre hX)
        mma_reads := mmaReads hpre hX } }

/-- **`ResultInputs`**: the thread layer's exports `result_goal_of` takes. -/
theorem resultInputs : ResultInputs P L X :=
  { output := output hpre hX
    tmem := tmem hpre hX
    rings := rings hpre hX
    mmaReads := mmaReads hpre hX
    outputInit := InitFirst.outputInit hpre hX (cluster hpre hX) (tmem hpre hX)
      (initFacts' hpre hX) (output hpre hX)
    spin := spin hX
    store := store hpre hX
    writes := writes hX }

/-- **`ValueFacts`**: the threads' computations. -/
theorem values : ValueFacts P L X where
  soft := ValueFacts_soft hpre hX (tracked hpre hX)
  corr := ValueFacts_corr hpre hX (tracked hpre hX)

end

/-- **`Progress.Remaining`**, from the thread facts. -/
theorem progressRemaining (hpre : Pre P L mem0) :
    Progress.Remaining L mem0 where
  commit_mask X hX i sp := by
    rintro ⟨pc, he⟩
    obtain ⟨-, -, b, -, rfl⟩ := (tc hpre hX).commit_spec (V5.Frame.lt_of_get hX he) he
    exact ⟨rfl, rfl⟩
  next X hX := next hpre hX
  polls X hX := polls hpre hX
  pollInputs _ X hpre' hX := pollInputs hpre' hX
  warpColl X hX := warpColl hpre hX
  waits X hX := waits hpre hX
  async _ X hpre' hX := asyncInputs hpre hX hpre'

end FactsAll

end
end PTX.Kernels.FlashAttn4Fwd.Proof

/-! # The protocol premises of the safety and value goals

For every consistent execution, from the thread layer's exports (`FactsAll.threadInputs`): the
shared operands of the MMAs are FP16 values (`SmemElements.smemElements_of_descs`, with the
inputs unwritten by `Result.frame`), and, for a complete execution, the value links between the
roles (`ValuesScore.scoreLoads`, `Floats.stats_reads`, `ValuesPv.pvChain`), from the context of
the values (`ValuesOps.Ctx`) assembled from the handoffs as in `safe_goal`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Flow PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace FactsAll

/-- No write covers a global byte outside O (`Result.frame`). -/
theorem inputsUnwritten (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X) :
    SmemElements.InputsUnwritten P X :=
  fun _ hs hout => Result.frame
    (Result.writes_within_output hpre (itemCoords hpre) hX (store hpre hX) (writes hX)) hs hout

section
variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- The rings' barriers are initialized first (`InitFirst.ringInit`). -/
theorem ringInit : Rings.RingInit L X :=
  have hi := threadInputs hpre hX
  InitFirst.ringInit hpre hX hi.cluster hi.tmem hi.init hi.rings

/-- **An MMA's operands read from shared memory are FP16 values.** -/
theorem smemElements : TcMmaSources.SmemElements X :=
  have hi := threadInputs hpre hX
  SmemElements.smemElements_of_descs hpre hX hi.rings hi.tmem (ringInit hpre hX)
    hi.ringCopies hi.async (inputsUnwritten hpre hX) hi.score hi.tc hi.tcmma
    (mmaSmemFacts hpre hX (tracked hpre hX))

/-- The softmax warps' arrivals on the statistics barriers (`Stats.softArrives`). -/
theorem softArrives : Stats.SoftArrives L X :=
  have hi := threadInputs hpre hX
  Stats.softArrives hpre hX hi.stats hi.older

/-- The context of the routes (`routeCtx`). -/
theorem routeCtx' : Score.RouteCtx P L mem0 kernel asms X :=
  have hi := threadInputs hpre hX
  routeCtx hpre hX hi.route hi.pready hi.p2 hi.sfull hi.ofull hi.stats hi.tmem hi.init hi.cluster
    (softArrives hpre hX) hi.spin

/-- Every handoff (`handoffs`). -/
theorem handoffs' : Handoffs L X :=
  handoffs (routeCtx' hpre hX) (threadInputs hpre hX).score

/-- **The context of the values** (`ValuesOps.Ctx`). -/
theorem valuesCtx : ValuesOps.Ctx P L mem0 X :=
  have hi := threadInputs hpre hX
  have hh := handoffs' hpre hX
  { base := valueCtx_of hpre hX hi ⟨smemElements hpre hX⟩
    steps := mmaStepFacts hpre hX (tracked hpre hX)
    inputs := ValuesInputs.smemInputs hpre hX hi.rings hi.tmem (ringInit hpre hX)
      hi.ringCopies hi.async (inputsUnwritten hpre hX) hi.score hi.tc hi.tcmma
      (mmaStepFacts hpre hX (tracked hpre hX)) (mmaUseFacts hpre hX (tracked hpre hX))
    softCover := Cover.softCoverLast hpre hi.score hi.tc hi.tcmma hi.cover hh.sFull
    corrCover := Cover.corrCoverLast (routeCtx' hpre hX) hi.score hi.oacc hi.tc hi.tcmma
      hi.cover hh.sFull hh.oFull }

/-- **The correction warps' loads of the statistics return the softmax rows' values.** -/
theorem statsReads : StatsReads L X :=
  have hi := threadInputs hpre hX
  have hin := InitFirst.statsInit hpre hX hi.cluster hi.tmem hi.init hi.stats
  have hsoft : Stats.SoftArrives L X := softArrives hpre hX
  Floats.stats_reads hpre hX hi.stats hi.floats hi.tmem
    (Stats.statsCredit hpre hX hi.stats hi.tmem hin hsoft hi.spin) hsoft
    (statsAsync hX hi.rings hi.output hi.tmem hi.mmaReads)
    fun hg hw hld => TcMmaSources.softLoads_f32 (valueCtx_of hpre hX hi ⟨smemElements hpre hX⟩)
      hg hw hld

/-- **The premises of the output values** (`ValueInputs`). -/
theorem valueInputs : ValueInputs P L X where
  facts := values hpre hX
  scores := ValuesScore.scoreLoads (valuesCtx hpre hX)
  stats := statsReads hpre hX
  pv := ValuesPv.pvChain (valuesCtx hpre hX)
  loads := loadFloats_of hpre hX (threadInputs hpre hX) ⟨smemElements hpre hX⟩
  statsReads := statsFloats_of hpre hX (threadInputs hpre hX) ⟨smemElements hpre hX⟩

end

end FactsAll

end
end PTX.Kernels.FlashAttn4Fwd.Proof
