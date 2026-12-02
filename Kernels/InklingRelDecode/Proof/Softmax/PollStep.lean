-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Lemmas.V5.Machine
import Lemmas.V5.Core.Tmpl
import Mathlib.Tactic.IntervalCases
import Lemmas.Hw.Register.EventRegFrame
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Core.Exec
public import Lemmas.V5.Cert.SymExec
import Tactics.KernelRfl
public import Lemmas.Exec.Execution.EventFrameSource
public import Kernels.InklingRelDecode.Spec
public import Kernels.InklingRelDecode.Assumptions

/-! ## Softmax.PollStep -/

section

public section

/-! # The round of the score poll along one event

The count of successful polls at pc 1257 grows by one at a successful poll and stays at any other
event. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax
open PTX

theorem poll_step {X : Execution} {g k : Nat} {ev : Event} (he : X.get (g, k) = some ev) :
    V5.pollRound 1257 ((X.tr g).take (k + 1)) =
      V5.pollRound 1257 ((X.tr g).take k) + (if V5.okPollAt 1257 ev = true then 1 else 0) := by
  have h : (X.tr g)[k]? = some ev := he
  rw [V5.pollRound, V5.pollRound, List.take_add_one, h, List.countP_append]
  simp

theorem poll_same {X : Execution} {g k : Nat} {ev : Event} (he : X.get (g, k) = some ev)
    (ne : ev.pc ≠ 1257) :
    V5.pollRound 1257 ((X.tr g).take (k + 1)) = V5.pollRound 1257 ((X.tr g).take k) := by
  rw [poll_step he]
  obtain ⟨p, kd⟩ := ev
  have : V5.okPollAt 1257 ⟨p, kd⟩ = false := by
    cases kd <;> simp only [V5.okPollAt]
    rename_i a b ok c d
    cases ok <;> simp
    exact fun h => ne h
  simp [this]

theorem poll_mono {X : Execution} {g k k' : Nat} (h : k ≤ k') :
    V5.pollRound 1257 ((X.tr g).take k) ≤ V5.pollRound 1257 ((X.tr g).take k') :=
  by
  have : (X.tr g).take k = ((X.tr g).take k').take k := by rw [List.take_take, Nat.min_eq_left h]
  rw [V5.pollRound, V5.pollRound, this]
  exact (List.take_sublist _ _).countP_le

end PTX.Kernels.InklingRelDecode.Proof.Softmax

end
end

/-! ## Softmax.Export.PollKeep -/

section

/-! # An event that is not a score poll keeps the lane's round -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open PTX

/-- **An event of another pc leaves the count of successful score polls unchanged.** -/
public theorem poll_keep {X : Execution} {g k : Nat} {ev : Event} (he : X.get (g, k) = some ev)
    (ne : ev.pc ≠ 1257) :
    V5.pollRound 1257 ((X.tr g).take (k + 1)) = V5.pollRound 1257 ((X.tr g).take k) :=
  poll_same he ne

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
