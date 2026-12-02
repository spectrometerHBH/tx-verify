-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Spec
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
import Lemmas.V5.NotEvent
import Lemmas.V5.Domain.Trace

public section

/-! # Certified mbarrier poll sites and spin loops -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.PollV5
open PTX PTX.V5 PTX.V5.Domain
open Shard0 Shard2 Shard3 Shard4 Shard5

variable {l : Launch} {m : Mem0} {A : List Assumption} {X : Execution}

private def pollPcs : List Nat :=
  [pc_mbarWait_0, pc_mbarWait_1] ++
  [pc_mbarWait_2, pc_mbarWait_3] ++
  [pc_mbarWait_4, pc_mbarWait_5] ++
  [pc_mbarWait_6, pc_mbarWait_7] ++
  [pc_mbarWait_8, pc_mbarWait_9] ++
  [pc_mbarWait_10, pc_mbarWait_11] ++
  [pc_mbarWait_12, pc_mbarWait_13] ++
  [pc_mbarWait_14, pc_mbarWait_15]

set_option maxRecDepth 100000 in
private theorem pollSites : OpPcsFast kernel.code pollOp pollPcs = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem waitLoops0 : waitLoopPcs kernel [pc_mbarWait_0, pc_mbarWait_1] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem waitLoops1 : waitLoopPcs kernel [pc_mbarWait_2, pc_mbarWait_3] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem waitLoops2 : waitLoopPcs kernel [pc_mbarWait_4, pc_mbarWait_5] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem waitLoops3 : waitLoopPcs kernel [pc_mbarWait_6, pc_mbarWait_7] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem waitLoops4 : waitLoopPcs kernel [pc_mbarWait_8, pc_mbarWait_9] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem waitLoops5 : waitLoopPcs kernel [pc_mbarWait_10, pc_mbarWait_11] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem waitLoops6 : waitLoopPcs kernel [pc_mbarWait_12, pc_mbarWait_13] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem waitLoops7 : waitLoopPcs kernel [pc_mbarWait_14, pc_mbarWait_15] = true := by
  decide +kernel

private theorem waitLoopPcs_append (a b : List Nat) :
    waitLoopPcs kernel (a ++ b) = (waitLoopPcs kernel a && waitLoopPcs kernel b) := by
  simp only [waitLoopPcs, List.all_append]

private theorem waitLoops : waitLoopPcs kernel pollPcs = true := by
  simp only [pollPcs, waitLoopPcs_append, waitLoops0, waitLoops1, waitLoops2, waitLoops3,
    waitLoops4, waitLoops5, waitLoops6, waitLoops7, Bool.and_self]

private theorem poll_source (hX : Consistent l kernel A m X) {i : EvId} {site parity : Nat}
    {b : Loc} {ok acquire : Bool} {scope : MbarScope}
    (he : X.get i = some ⟨site, .wait b parity ok acquire scope⟩) :
    ∃ ins, kernel.code[site]? = some ins ∧ ∃ q base off par acq sc,
      ins.op = .mbarWait q base off par acq sc := by
  rcases PTX.V5.Core.get_source hX he with ⟨_, hf⟩ | ⟨_, ins, _, _, hc, hf⟩
  · cases hf
  have hclass : opEventClass ins.op = .wait := by
    have h := fires_eventClass hf
    generalize opEventClass ins.op = c at h ⊢
    cases c <;> first | rfl | cases h
  cases hi : ins.op <;> simp only [hi, opEventClass] at hclass
  all_goals try contradiction
  all_goals try (split at hclass <;> contradiction)
  exact ⟨ins, hc, _, _, _, _, _, _, hi⟩

/-- Every mbarrier poll belongs to a canonical spin. -/
theorem poll_canonical (hX : Consistent l kernel A m X) {i : EvId} {site parity : Nat}
    {b : Loc} {ok acquire : Bool} {scope : MbarScope}
    (he : X.get i = some ⟨site, .wait b parity ok acquire scope⟩) :
    ∃ exit, kernel.CanonicalSpin site exit := by
  obtain ⟨_, hc, _, _, _, _, _, _, hop⟩ := poll_source hX he
  exact canonicalSpin_of_waitLoopPcs pollSites waitLoops hc hop

/-- A polling event comes from one of the sixteen mbarrier waits. -/
theorem poll_pcs (hX : Consistent l kernel A m X) {i : EvId} {site parity : Nat}
    {b : Loc} {ok acquire : Bool} {scope : MbarScope}
    (he : X.get i = some ⟨site, .wait b parity ok acquire scope⟩) :
    site ∈ [264, 272, 1184, 1931, 1983, 2012, 2107, 2205, 2209, 2234, 2245, 2446, 2534, 2644,
      2677, 2684] := by
  obtain ⟨_, hc, _, _, _, _, _, _, hop⟩ := poll_source hX he
  exact OpPcsFast.mem pollSites hc (by rw [hop]; rfl)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.PollV5
