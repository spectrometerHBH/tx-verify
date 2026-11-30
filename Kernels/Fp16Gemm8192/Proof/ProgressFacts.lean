-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Progress.Clc
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Support
public import Kernels.Fp16Gemm8192.Proof.Progress.Cluster
public import Kernels.Fp16Gemm8192.Spec
public import Kernels.Fp16Gemm8192.Assumptions
public import Lemmas.Kernel.Goals
public import Kernels.Fp16Gemm8192.Proof.Progress.Tmem
public import Kernels.Fp16Gemm8192.Proof.Progress.Input
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Ack
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Observes
import Kernels.Fp16Gemm8192.Proof.Region
import Kernels.Fp16Gemm8192.Proof.Ref.Facts
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Sources
import Kernels.Fp16Gemm8192.Proof.SafeFacts
import Lemmas.Kernel.Correct
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Tasks
import Kernels.Fp16Gemm8192.Proof.Bound
import Kernels.Fp16Gemm8192.Proof.Safety.Sync
import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Blocker
import Kernels.Fp16Gemm8192.Proof.Protocol.Core
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Cover
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Ring
import Kernels.Fp16Gemm8192.Proof.Progress.Output
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Blocker
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Sources
import Kernels.Fp16Gemm8192.Proof.Ref.MmaCounts
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueTrace
import Kernels.Fp16Gemm8192.Proof.Protocol.OutputRing.Values

public section

section
/-! # The acknowledgement blocker and the acknowledging threads' rank are instantiated

This file sits at the top of the proof tree, outside the layer order (as `ClcBlockedFacts.lean`
does): the progress layer sees the acknowledgement wait only through `AckBlocked` and the `ackRank`
field of `ClcWaitFacts`. The blocker comes from the protocol theorem `ack_blocked_proved`, with the
thread facts (`threadFacts`), the CLC readers' agreement (`ClcRing.allResponsesAgree`, from the
region layer's response writers) and the absence of undefined behaviour; the rank from
`Progress.ack_rank_of`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- **The acknowledgement blocker** (`AckBlocked`), for every consistent execution. -/
theorem ack_blocked_all {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hub : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ¬ HasUb Y) :
    ∀ Y : Execution, Consistent L kernel Prod mem0 Y → AckBlocked L Y := by
  intro Y hY
  have ht := threadFacts hpre hY
  exact ack_blocked_proved hpre hY ht (fun g k pc f h => hub Y hY ⟨(g, k), pc, f, h⟩)
    (ClcRing.allResponsesAgree hpre hY ht (Region.responseWriters hpre hY ht))

/-- **The acknowledging threads' rank** (the `ackRank` field of `ClcWaitFacts`), for every
consistent execution. -/
theorem ack_rank_all {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hub : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ¬ HasUb Y) :
    ∀ Y, Consistent L kernel Prod mem0 Y → ∀ (b : Nat) (d : ThreadD), b < L.threads →
      (∃ f : Fin 10, ClcRing.consumerSel L (b / L.block / 2) f b = true) →
      V5.Frame.stateAt (code L) Y b (Y.tr b).length = some (some d) → d.exitOff = none →
      d.vtime L b (Y.tr b) + 1 <
        blockAt (arrivals (Bar.loc L (2 * (b / L.block / 2)) ⟨.clc, 0, false⟩) (Y.tr b) + 1) :=
  fun Y hY _ _ hb hsel hσ hex =>
    Progress.ack_rank_of (threadFacts hpre hY) (fun g k pc f h => hub Y hY ⟨(g, k), pc, f, h⟩) hb
      hsel hσ hex

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The MMA and tensor-load obligations of a maximal execution

This file sits at the top of the proof tree, outside the layer order (as `ProgressFacts.lean` does):
it supplies the progress layer's `mma_steps` with the input ring's operand sources
(`InputRing.operandSources`), from the thread facts and the input stages' accessors
(`Region.inputAccessors`),
and `tensor_steps` with the tensor loads' fixed global sources (`InputRing.tensorSources`), from the
thread facts alone. So a maximal execution has no open MMA obligation (`mma_obl`) and no open
tensor-load obligation (`tensor_obl`): the `mmaObl` and `tensorObl` classes of
`Progress.ClassFacts`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.V5 PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **A maximal execution has completed every MMA.** -/
theorem mma_obl (hpre : Pre P L mem0) :
    ∀ X, Maximal L kernel Prod mem0 X → Descent.Obl L X .mma →
      V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (Progress.rank L) X .mma :=
  fun _ hmax ho => Progress.mma_steps hmax (sync_guarded hpre hmax.1)
    (InputRing.operandSources hpre hmax.1 (threadFacts hpre hmax.1)
      (Region.inputAccessors hpre hmax.1 (threadFacts hpre hmax.1))) ho

/-- **A maximal execution has completed every tensor load.** -/
theorem tensor_obl (hpre : Pre P L mem0) :
    ∀ X, Maximal L kernel Prod mem0 X → Descent.Obl L X .tensor →
      V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (Progress.rank L) X .tensor :=
  fun _ hmax ho => Progress.tensor_steps hmax
    (InputRing.tensorSources hpre hmax.1 (threadFacts hpre hmax.1)) ho

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # `BoundGoal`

A thread's counted events are at most `2002 + resetBudget` per successful poll of its CTA's
response barrier (`Bound.counted_work`), and it polls that barrier successfully at most once per
request of its cluster, at most `513` times (`ClcRing.polls_le`, from the thread facts and the CLC
responses `readerValues`). The asynchronous stages and the records each counted event creates are
bounded by the counted events (`terminates_of_count`; the kernel issues no linear copy, so no copy
exceeds its size bound), so every consistent execution has bounded size. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **Every thread's counted events are bounded**, uniformly over consistent executions. -/
private theorem counted_le {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X)
    {g : Nat} (hg : g < L.threads) :
    (X.tr g).countP Event.counts ≤ 2002 + Bound.resetBudget * 513 := by
  have ht := threadFacts hpre hX
  have hv := ClcRing.readerValues hpre hX ht (Region.responseWriters hpre hX ht)
  have hw := Bound.counted_work hX ht hg
  have hp := ClcRing.polls_le hpre hX ht hv g
  exact hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hp) _)

/-- **`BoundGoal`**: consistent executions have bounded size. -/
theorem bound_goal (hpre : Pre P L mem0) : BoundGoal kernel Prod L mem0 :=
  terminates_of_count (2002 + Bound.resetBudget * 513) (fun _ hX _ hg => counted_le hpre hX hg)
    fun _ hX _ _ hc => (Safety.no_copy hX (threadFacts hpre hX) hc).elim

end
end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The CLC response blocker is instantiated

This file sits at the top of the proof tree, outside the layer order (as `MmaFullFacts.lean` does):
the progress layer sees the CLC response blocker only through `ClcBlocked`, and this file proves it
from the protocol theorem `ClcRing.clc_blocked_of`. The thread facts (`threadFacts`) and the
cluster's exit (`clusterExitAll`) are proved; the CLC readers' values and agreement
(`ClcRing.readerValues`, `ClcRing.allResponsesAgree`) take the region layer's response writers
(`Region.responseWriters`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- **The CLC response blocker** (`ClcBlocked`), for every consistent execution. -/
theorem clc_blocked_proved {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ClcBlocked L Y := by
  intro Y hY g pc p acq sc before dg hg hσg hdg hlast hstate hpar
  have ht := threadFacts hpre hY
  have hrw := Region.responseWriters hpre hY ht
  exact ClcRing.clc_blocked_of hpre hY ht (ClcRing.readerValues hpre hY ht hrw)
    (ClcRing.allResponsesAgree hpre hY ht hrw) (clusterExitAll hpre hY ht) hg hσg hdg hlast
    hstate hpar

/-- **The CLC wait facts, with the response blocker proved.** The acknowledgement blocker and the
acknowledging threads' rank are the remaining premises. -/
theorem clc_wait_facts_of {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hub : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ¬ HasUb Y)
    (hack : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → AckBlocked L Y)
    (hrank : ∀ Y, Consistent L kernel Prod mem0 Y → ∀ (b : Nat) (d : ThreadD), b < L.threads →
      (∃ f : Fin 10, ClcRing.consumerSel L (b / L.block / 2) f b = true) →
      V5.Frame.stateAt (code L) Y b (Y.tr b).length = some (some d) → d.exitOff = none →
      d.vtime L b (Y.tr b) + 1 <
        blockAt (arrivals (Bar.loc L (2 * (b / L.block / 2)) ⟨.clc, 0, false⟩) (Y.tr b) + 1)) :
    Progress.ClcWaitFacts L mem0 where
  ub := hub
  thread := fun _ hY => threadFacts hpre hY
  clcBlocked := clc_blocked_proved hpre
  ackBlocked := hack
  ackRank := hrank

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The consumer's accumulator-full blocker is proved

This file sits at the top of the proof tree, outside the layer order: the conclusion layers see the
lower layers only through `Interface.lean` (`tests/test_proof_lint.py`), so the protocol export is
instantiated here, where both the protocol and the progress layer are visible.

`ConsAccBlocked` (`Progress/AccWaits.lean`) follows from the protocol export `ConsAccBlockedX`
(`Protocol/TmemRing/ConsExport.lean`), whose CLC reader facts (`readerValues`) take the region
layer's response writers (`Region.responseWriters`). The thread facts and the no-UB premise are the
same as the accumulator wait classes take. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

private theorem cons_acc_blocked_of_export {L : Launch} {mem0 : Mem0}
    (hub : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ∀ g k pc f,
      Y.get (g, k) ≠ some ⟨pc, .ub f⟩)
    (hE : ∀ Y : Execution, Consistent L kernel Prod mem0 Y →
      (∀ g k pc f, Y.get (g, k) ≠ some ⟨pc, .ub f⟩) → ConsAccBlockedX L Y) :
    Progress.ConsAccBlocked L mem0 := by
  intro Y g c pc sc before hmax hg hσ hs hlast hstate hpar
  rcases hE Y hmax.1 (hub Y hmax.1) g c pc sc before hg hσ hs hlast hstate hpar with
    ⟨i, s, r, m, hcom, htg, hnot⟩ |
    ⟨h, hh, hhc, hhw, htr, hne, d, hd, hx, hbound⟩ |
    ⟨h, hh, hhc, hhw, htr, hnex, hstopped⟩
  · refine ⟨.commit, ?_, ?_⟩
    · show ¬ ∀ i' s' r' m', Y.Commit i' s' → TcCommit.target s' r' = some m' →
        r' ∈ Y.tcNotified i'
      exact fun hall => hnot (hall i s r m hcom htg)
    · show 2 < blockAt (consCount L g (Y.tr g)) + 4200
      unfold blockAt blockSpan
      omega
  · refine ⟨.thread h, ⟨hh, fun hc => htr hc.1, hne⟩, ?_⟩
    have hT := Progress.threadTime_of hd hx
    simp only [Progress.rank, hT]
    split_ifs <;> omega
  · refine ⟨.thread h, ⟨hh, fun hc => htr hc.1, hstopped⟩, ?_⟩
    have hT : Progress.threadTime L Y h = 0 := by simp only [Progress.threadTime, hnex]
    simp only [Progress.rank, hT]
    split_ifs <;> (unfold blockAt blockSpan; omega)

/-- **The consumer's accumulator-full blocker** (`ConsAccBlocked`). -/
theorem cons_acc_blocked_proved {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hF : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ThreadFacts L Y)
    (hub : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ∀ g k pc f,
      Y.get (g, k) ≠ some ⟨pc, .ub f⟩) :
    Progress.ConsAccBlocked L mem0 :=
  cons_acc_blocked_of_export hub fun Y hY hub' =>
    TmemRing.cons_acc_blocked_x hpre hY (hF Y hY)
      (ClcRing.readerValues hpre hY (hF Y hY) (Region.responseWriters hpre hY (hF Y hY))) hub'

end
end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The MMA full blocker's facts are instantiated

This file sits at the top of the proof tree, outside the layer order (as `ConsAccBlocked.lean`
does): the progress layer sees the protocol exports only through `MmaFullFacts`, and this file
instantiates it with the proved exports. The thread facts (`threadFacts`), the input-full blocker
(`InputRing.inputFullBlocked`), the cluster's exit (`clusterExitAll`) are proved; the CLC readers'
agreement (`ClcRing.allResponsesAgree`) takes the region layer's response writers, and the no-UB
premise is the safety fact. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- **The MMA full blocker's per-execution facts, instantiated.** -/
theorem mma_full_facts_proved {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (hub : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ¬ HasUb Y) :
    Progress.MmaFullFacts L mem0 where
  ub := hub
  thread := fun _ hY => threadFacts hpre hY
  inputFull := fun _ hY => InputRing.inputFullBlocked hpre hY (threadFacts hpre hY)
  agree := fun _ hY => ClcRing.allResponsesAgree hpre hY (threadFacts hpre hY)
    (Region.responseWriters hpre hY (threadFacts hpre hY))
  clusterAll := fun _ hY => clusterExitAll hpre hY (threadFacts hpre hY)

end

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # ProgressGoal from the safety goal

This file sits at the top of the proof tree, outside the layer order (as `MmaFullFacts.lean` does):
it instantiates the progress assembly's `Progress.ClassFacts` with the thread facts, the protocol
exports and the blocker lemmas, and two static facts of the machines (`cons_clc_init`,
`live_after`). Then `progress_goal` needs only the safety goal. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0}

/-- **A consumer at its CLC response wait finds its CTA's response barrier initialized.** Its
last event was fired from a role state: the prologue enters the consumers at their register
request (`Prologue.next_cons`), not at the response wait. -/
private theorem cons_clc_init (hpre : Pre P L mem0) {Y : Execution}
    (hY : Consistent L kernel Prod mem0 Y) {g : Nat} {c : Consumer.D} (hg : g < L.threads)
    (hub : ¬ HasUb Y) (hσ : V5.Frame.stateAt (code L) Y g (Y.tr g).length =
      some (some (.inr (.cons c))))
    (hs : c.site = .clcWait) :
    ∃ pc, Y.get (g / L.block * L.block, (⟨.clc, 0, true⟩ : Bar).initIndex) =
      some ⟨pc, .mbInit (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (⟨.clc, 0, true⟩ : Bar).count⟩ :=
        by
  have ht := threadFacts hpre hY
  have hne := Progress.trace_ne_nil_of_role hσ
  have hl : 0 < (Y.tr g).length := List.length_pos_of_ne_nil hne
  obtain ⟨e, he⟩ : ∃ e, (Y.tr g)[(Y.tr g).length - 1]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hget : Y.get (g, (Y.tr g).length - 1) = some e := he
  obtain ⟨d0, hd0⟩ := V5.Frame.state_of_noUb ht.sound hY ht.tracked hub hget
  have hsucc := V5.Frame.stateAt_succ (C := code L) he
  rw [Nat.sub_add_cancel hl, hd0, hσ] at hsucc
  rcases d0 with p | r
  · have hn : Prologue.next L g p e = some (some (.inr (.cons c))) := hsucc.symm
    have := Prologue.next_cons hn
    subst this
    simp [Prologue.consStart] at hs
  · have hb : L.block = 384 := hpre.block
    have hgrid : g / L.block < L.grid := (Nat.div_lt_iff_lt_mul (by omega)).mpr hg
    obtain ⟨pc, hi, -⟩ := ht.ring_initialized (b := ⟨.clc, 0, true⟩) hg hget hd0
      (by simp [Bar.Valid, Ring.slots]) hgrid rfl
    exact ⟨pc, hi⟩

/-- **The machine does not stop after a cluster operation, a named barrier arrival or a bulk-group
wait**: every cluster site, named barrier site and drain site has a successor state. -/
private theorem live_after (hpre : Pre P L mem0) {Y : Execution}
    (hY : Consistent L kernel Prod mem0 Y)
    {g : Nat} (hg : g < L.threads) (hub : ¬ HasUb Y) (hl : 0 < (Y.tr g).length)
    (hk : (∃ pc op, Y.get (g, (Y.tr g).length - 1) = some ⟨pc, .cluster op⟩) ∨
      (∃ pc id cnt, Y.get (g, (Y.tr g).length - 1) = some ⟨pc, .bar id cnt⟩) ∨
      ∃ pc m n, Y.get (g, (Y.tr g).length - 1) = some ⟨pc, .bulkWait m n⟩) :
    V5.Frame.stateAt (code L) Y g (Y.tr g).length ≠ none := by
  have ht := threadFacts hpre hY
  obtain ⟨e, he⟩ : ∃ e, (Y.tr g)[(Y.tr g).length - 1]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hget : Y.get (g, (Y.tr g).length - 1) = some e := he
  obtain ⟨d0, hd0⟩ := V5.Frame.state_of_noUb ht.sound hY ht.tracked hub hget
  have hsucc := V5.Frame.stateAt_succ (C := code L) he
  rw [Nat.sub_add_cancel hl, hd0] at hsucc
  rw [hsucc]
  show (code L g).next d0 e ≠ none
  rcases hk with ⟨pc, op, hc⟩ | ⟨pc, id, cnt, hc⟩ | ⟨pc, m, n, hc⟩
  · rw [hget] at hc
    cases hc
    have hat := (((ht.cl_ops hg hd0).2 _ hget).1 rfl).2
    rcases d0 with ⟨s, w, col⟩ | (⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩ | ⟨⟨s⟩⟩) <;>
      simp only [ThreadD.AtCluster] at hat <;>
      rcases hat with rfl | rfl <;>
      simp [code, Prologue.next, Loader.next, Mma.next, Scheduler.next, Consumer.next] <;>
      split_ifs <;> simp
  · rw [hget] at hc
    cases hc
    obtain ⟨c0, rfl⟩ := ht.bar_role hg hget hd0 rfl
    rcases (ht.cons_out hg hget hd0).2.2.2.2.1 id cnt rfl with
      ⟨hs, -⟩ | ⟨⟨k, hs | hs⟩, -⟩ <;>
      simp [code, Consumer.next, hs] <;> split_ifs <;> simp
  · rw [hget] at hc
    cases hc
    obtain ⟨c0, rfl⟩ := ht.bulk_role hg hget hd0 rfl
    rcases (ht.cons_out hg hget hd0).2.2.2.1 m n rfl with
      ⟨k, hs, -⟩ | ⟨hs, -⟩ <;>
      simp [code, Consumer.next, hs]

/-- **The proved classes' facts**, from the safety goal. -/
private theorem class_facts (hpre : Pre P L mem0) (hs : SafeGoal kernel Prod L mem0) :
    Progress.ClassFacts L mem0 := by
  have hub : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ¬ HasUb Y :=
    fun Y hY => Progress.noUb_of_safe (hs.2 Y hY)
  have hub' : ∀ Y : Execution, Consistent L kernel Prod mem0 Y → ∀ g k pc f,
      Y.get (g, k) ≠ some ⟨pc, .ub f⟩ := fun Y hY g k pc f h => hub Y hY ⟨(g, k), pc, f, h⟩
  have hagree : ∀ Y, Consistent L kernel Prod mem0 Y → AllResponsesAgree L Y :=
    fun Y hY => ClcRing.allResponsesAgree hpre hY (threadFacts hpre hY)
      (Region.responseWriters hpre hY (threadFacts hpre hY))
  exact {
    safe := hs.2
    thread := fun _ hY => threadFacts hpre hY
    guard := fun _ hY => sync_guarded hpre hY
    agree := hagree
    clusterAll := fun _ hY => clusterExitAll hpre hY (threadFacts hpre hY)
    words := fun _ hY => TmemRing.tmemWords hY (threadFacts hpre hY)
    loader := {
      ub := hub
      thread := fun _ hY => threadFacts hpre hY
      blocked := fun _ hY => InputRing.inputBlocked hpre hY (threadFacts hpre hY)
      agree := hagree
      commits := fun _ hY => InputRing.commitsCounted hY (threadFacts hpre hY) }
    drain := {
      ub := hub
      thread := fun _ hY => threadFacts hpre hY
      blocked := fun _ hY => InputRing.drainBlocked hpre hY (threadFacts hpre hY)
      agree := hagree
      commits := fun _ hY => InputRing.commitsCounted hY (threadFacts hpre hY) }
    mmaObl := mma_obl hpre
    tensorObl := tensor_obl hpre
    store := {
      ub := hub
      thread := fun _ hY => threadFacts hpre hY
      sources := fun _ hY => OutputRing.outputSources hpre hY (threadFacts hpre hY)
        (hagree _ hY)
        (Region.stagingAccessors hpre hY (threadFacts hpre hY)) (hub' _ hY) }
    mmaFull := mma_full_facts_proved hpre hub
    acc := {
      ub := hub
      thread := fun _ hY => threadFacts hpre hY
      witness := fun _ hY => accEmptyWitness hpre hY (threadFacts hpre hY) (hub _ hY)
        (hagree _ hY) (mma_working_claims (threadFacts hpre hY)) }
    consAcc := cons_acc_blocked_proved hpre (fun _ hY => threadFacts hpre hY) hub'
    clc := clc_wait_facts_of hpre hub (ack_blocked_all hpre hub) (ack_rank_all hpre hub)
    consClcInit := fun _ _ _ hY hg hσ hs' => cons_clc_init hpre hY hg (hub _ hY) hσ hs'
    live := fun _ _ hY hg hl hk => live_after hpre hY hg (hub _ hY) hl hk }

/-- **ProgressGoal.** Every maximal execution is complete, given the safety goal. -/
theorem progress_goal (hpre : Pre P L mem0)
    (hs : SafeGoal kernel Prod L mem0) : ProgressGoal kernel Prod L mem0 :=
  Progress.progress_of_classes (class_facts hpre hs) hpre

end

end PTX.Kernels.Fp16Gemm8192.Proof
end
