-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.V5.Step.Matrix
public import Kernels.InklingRelDecode.Proof.Lib.TcWarpShape

/-! ## Lib.Block -/

section

public section

/-! # The events that can block, and the ones that precede a warp collective

`blockPcs`: every instruction whose event the progress layer may find unreleased (barrier, register
request, paired Tensor Memory operation, collective `tcgen05` data event). `pairs`: the ones that
directly precede a warp collective (pc 14, 15 before the startup shuffle, the prologue's
barriers, the Softmax's `wait::ld` and barrier, the MMA warp's first barrier). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX
open PTX.V5 (EventClass EventInClass fires_eventClass opEventClass)
open PTX.V5.Domain (isTcData)

private def pairClass : EventClass → Bool
  | .barSync | .barArrive | .tcAlloc | .tcResource | .tcLd | .tcWaitLd | .tcSt | .tcWaitSt =>
    true
  | _ => false

private def blockClass : EventClass → Bool
  | .setMaxReg | .bulkWait | .cluster | .asyncWait => true
  | c => pairClass c

private def blockOp (op : Op) : Bool := blockClass (opEventClass op)

@[expose]
def blockPcs : List Nat := [11, 12, 14, 15, 27, 180, 192, 201, 212, 222, 227, 236, 243, 254, 264,
  269, 278, 285, 296, 306, 311, 573, 574, 575, 999, 1009, 1010, 1012, 1265, 1298, 2241, 2251, 2260,
  2261, 2326, 2328, 2329, 2333, 2334, 2335, 2336, 2337, 2338, 2344, 2346, 2419, 2420, 2422, 2424,
  2554, 2555, 2557, 2558, 2607, 2608, 2846, 2847, 2849, 2850, 2851, 2853, 2854]

/-- The blocking events that directly precede a warp collective, with the collective's pc. -/
@[expose]
def pairs : List (Nat × Nat) := [(14, 17), (15, 17), (201, 202), (212, 213), (222, 223), (227, 228),
  (243, 244), (254, 255), (264, 265), (269, 270), (285, 286), (296, 297), (306, 307), (311, 312),
  (1298, 1838), (2241, 2242), (2424, 2461), (2424, 2509), (2424, 2550)]

private theorem kernel_block_pcs : V5.Domain.OpPcsFast kernel.code blockOp blockPcs = true := by
  decide +kernel

/-- **A fault-free event that may block is at one of the blocking positions.** -/
theorem blocked_pc {L m X i e} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get i = some e) (hu : ∀ f, e.kind ≠ .ub f) (hb : ¬ V5.Progress.Unblocking e.kind) :
    e.pc ∈ blockPcs := by
  obtain ⟨_, bad⟩ | ⟨t, ins, o, hpc, code, fire⟩ := V5.Core.get_source hX he
  · exact absurd bad (hu _)
  refine V5.Domain.OpPcsFast.mem kernel_block_pcs code ?_
  have hc := fires_eventClass fire
  obtain ⟨pc, kd⟩ := e
  change EventInClass (opEventClass ins.op) kd at hc
  cases kd <;> simp only [V5.Progress.Unblocking, not_true_eq_false] at hb
  case bar id cnt md =>
    cases md <;> cases h : opEventClass ins.op <;>
      simp [h, EventInClass, blockOp, blockClass, pairClass] at hc ⊢
  case tc tk =>
    cases tk <;> simp [isTcColl] at hb
    all_goals cases h : opEventClass ins.op <;>
      simp [h, EventInClass, blockOp, blockClass, pairClass] at hc ⊢
  all_goals cases h : opEventClass ins.op <;>
    simp [h, EventInClass, blockOp, blockClass] at hc ⊢

/-- No blocking instruction is a warp instruction. -/
theorem blockPcs_not_warp : ∀ pc ∈ blockPcs,
    (kernel.code[pc]?.any fun ins => isWarpInstruction ins.op) = false := by
  decide +kernel

/-- The instructions that directly precede a warp collective are barriers, paired Tensor Memory
operations and collective `tcgen05` data instructions. -/
private def pairOp (op : Op) : Bool := pairClass (opEventClass op)

private theorem pairs_op : ∀ pc ∈ pairs.map Prod.fst,
    (kernel.code[pc]?.any fun ins => pairOp ins.op) = true := by
  decide +kernel

/-- **A blocking event before a warp collective is a barrier, a paired Tensor Memory operation or
a `tcgen05` data event.** -/
theorem pairs_kind {L m X i e c} (hX : Consistent L kernel Assumptions.all m X)
    (he : X.get i = some e) (hu : ∀ f, e.kind ≠ .ub f) (hb : ¬ V5.Progress.Unblocking e.kind)
    (hp : (e.pc, c) ∈ pairs) :
    (∃ id cnt md, e.kind = .bar id cnt md) ∨
      (∃ grp dst act, e.kind = .tc (.resource grp dst act)) ∨ isTcData e = true := by
  obtain ⟨_, bad⟩ | ⟨t, ins, o, hpc, code, fire⟩ := V5.Core.get_source hX he
  · exact absurd bad (hu _)
  have hop := pairs_op e.pc (List.mem_map.mpr ⟨_, hp, rfl⟩)
  rw [code] at hop
  simp only [Option.any_some] at hop
  have hc := fires_eventClass fire
  obtain ⟨pc, kd⟩ := e
  change EventInClass (opEventClass ins.op) kd at hc
  cases kd <;> simp only [V5.Progress.Unblocking, not_true_eq_false] at hb
  case bar => exact .inl ⟨_, _, _, rfl⟩
  case tc tk =>
    cases tk <;> simp [isTcColl] at hb
    case resource => exact .inr (.inl ⟨_, _, _, rfl⟩)
    all_goals exact .inr (.inr rfl)
  all_goals cases h : opEventClass ins.op <;> simp [h, EventInClass, pairOp, pairClass] at hc hop

/-- A lane's machine is at a state with the property `P` before its `j`-th event. -/
@[expose] def StateAt {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
    (C : (g : Nat) → V5.SiteMachine mode K A L g) (X : Execution) (g j : Nat)
    (P : (C g).D → Prop) : Prop :=
  ∃ σ, V5.Frame.stateAt C X g j = some (some σ) ∧ P σ

/-- A lane's machine has stopped by its `j`-th event. -/
@[expose] def StateGone {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
    (C : (g : Nat) → V5.SiteMachine mode K A L g) (X : Execution) (g j : Nat) : Prop :=
  V5.Frame.stateAt C X g j = none

/-- What follows the blocking event `e` of lane `g` at its `k`-th place: the machine was not at a
collective, has not stopped, and is at a collective only after the events of `pairs`. -/
@[expose] def BlockFacts {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
    (C : (g : Nat) → V5.SiteMachine mode K A L g) (AtColl : ∀ g, (C g).D → Prop) (X : Execution)
    (g k : Nat) (e : Event) : Prop :=
  StateAt C X g k (fun σ0 => ¬ AtColl g σ0) ∧ ¬ StateGone C X g (k + 1) ∧
    ∀ c, StateAt C X g (k + 1) (fun σ' => AtColl g σ' ∧ (C g).pc σ' = c) → (e.pc, c) ∈ pairs

/-- The facts of a blocking event from the states before and after it. -/
theorem BlockFacts.of_step {mode : V5.SafetyMode} {K : Kernel} {A : List Assumption} {L : Launch}
    {C : (g : Nat) → V5.SiteMachine mode K A L g} {AtColl : ∀ g, (C g).D → Prop} {X : Execution}
    {g k : Nat} {e : Event} {σ0 σ' : (C g).D}
    (h0 : V5.Frame.stateAt C X g k = some (some σ0))
    (hn : ¬ AtColl g σ0) (h1 : V5.Frame.stateAt C X g (k + 1) = some (some σ'))
    (hp : AtColl g σ' → (e.pc, (C g).pc σ') ∈ pairs) : BlockFacts C AtColl X g k e := by
  refine ⟨⟨_, h0, hn⟩, fun h => ?_, fun c ⟨_, h2, hcc, e'⟩ => ?_⟩
  · unfold StateGone at h; rw [h1] at h; cases h
  · rw [h1] at h2; cases h2
    exact e' ▸ hp hcc

end PTX.Kernels.InklingRelDecode.Proof.Lib

end
end
