-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.Register.RegisterFrame
public import Lemmas.Flow.Havoc
public import Kernels.InklingRelDecode.Proof.Lib.Segments
public import Lemmas.Flow.SegCtl
public import Lemmas.Flow.BranchJoinU
public import Lemmas.Flow.CtlStepsU
import Lemmas.Flow.SegFree

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof PTX.Assumption

variable {L : Launch} {g : Nat}

/-- A step that writes one destination of the instruction and continues at the next position
keeps the frame. -/
private theorem frame_next_setReg {op : Op} {t : TState} {d : Nat} {v : Value}
    (hpc : nextPc op t.pc = t.pc + 1) (hd : d ∈ writesRegs op) :
    LocalFrame op t (next (setReg t d v)) :=
  ⟨.inl hpc.symm, rfl, rfl, rfl, fun r hr =>
    Function.update_of_ne (fun e => hr (by subst e; exact hd)) _ _⟩

/-- Closes the frame of a kernel-local reading: one destination of a floating instruction or a
conversion, continuing at the next position. -/
local macro "rule_frame" : tactic => `(tactic| (
  repeat' (first | split_ifs at * | split at * | (simp only [bindRead] at *))
  all_goals first
    | (cases ‹_ = _›; done)
    | (simp only [Option.some.injEq, Except.ok.injEq, pure, Except.pure] at *
       subst_vars
       exact frame_next_setReg rfl (by simp_all [writesRegs]))
    | (simp_all; done)))

private theorem lg2_frame {t t' : TState} {op : Op}
    (h : Assumptions.lg2Exact.localRule L g t op = some (.ok t')) : LocalFrame op t t' := by
  simp only [Assumptions.lg2Exact] at h
  rule_frame

private theorem divFull_frame {t t' : TState} {op : Op}
    (h : Assumptions.divFullExact.localRule L g t op = some (.ok t')) : LocalFrame op t t' := by
  simp only [Assumptions.divFullExact] at h
  rule_frame

private theorem neg_frame {t t' : TState} {op : Op}
    (h : Assumptions.negExact.localRule L g t op = some (.ok t')) : LocalFrame op t t' := by
  simp only [Assumptions.negExact] at h
  rule_frame

private theorem bf16_frame {t t' : TState} {op : Op}
    (h : Assumptions.bf16Exact.localRule L g t op = some (.ok t')) : LocalFrame op t t' := by
  simp only [Assumptions.bf16Exact] at h
  rule_frame

/-- **Every local rule of the kernel's assumptions writes only its instruction's registers.** -/
theorem rulesFrame : RulesFrame Assumptions.all := by
  intro a ha
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · intro _ _ _ _ _ h; cases h
  · exact fun _ _ _ _ _ => idealReal_frame
  · exact fun _ _ _ _ _ => approxExact_frame
  · intro _ _ _ _ _ h; cases h
  · exact fun _ _ _ _ _ => lg2_frame
  · exact fun _ _ _ _ _ => divFull_frame
  · exact fun _ _ _ _ _ => neg_frame
  · exact fun _ _ _ _ _ => bf16_frame
  all_goals intro _ _ _ _ _ h; cases h

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

@[expose] public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof PTX.Assumption

/-- The template assignment determines the clobber set even when the input faults. -/
def hooks (pc : Nat) : Option Havoc.Hook := do
  guard (Assumptions.emuSites.contains pc)
  let asg ← Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop pc) []
  return ⟨pc + 11, Assumptions.emuWrites.map (Assumptions.emuReg asg)⟩

private theorem execEmu_spec {t u : TState} {asg : List (Assumptions.EmuSlot × Nat)}
    (h : Assumptions.execEmu asg t = some (.ok u)) :
    u.pc = t.pc + 11 ∧ u.sub = 0 ∧ u.acc = [] ∧ u.fault = t.fault ∧
      ∀ r, r ∉ Assumptions.emuWrites.map (Assumptions.emuReg asg) →
      u.regs r = t.regs r := by
  unfold Assumptions.execEmu bindRead at h
  split at h
  · cases h
  · cases h
  · simp only [Option.some.injEq] at h
    split_ifs at h
    all_goals cases h
    all_goals
      refine ⟨rfl,rfl,rfl,rfl,fun r hr => ?_⟩
      have hy : r ≠ Assumptions.emuReg asg .y := fun he => hr (List.mem_map.mpr
        ⟨.y, by simp [Assumptions.emuWrites], he.symm⟩)
      simp only
      rw [Function.update_of_ne hy]
      exact foldl_update_other (f := Assumptions.emuReg asg) (v := fun _ => none) _
        (fun s hs he => hr (List.mem_map.mpr ⟨s, hs, he⟩))

theorem hooks_ok {L : Launch} {g : Nat} : Havoc.Hooks Assumptions.all L g hooks := by
  intro t a u hs ha hm h
  simp only [Assumptions.all,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try cases h
  change (if Assumptions.emuSites.contains t.pc ∧ t.sub = 0 ∧ t.acc.isEmpty then
    (Assumptions.matchEmu Assumptions.emuBody (kernel.code.drop t.pc) []).bind
      (Assumptions.execEmu · t) else none) = some (.ok u) at h
  split at h
  · rename_i active
    obtain ⟨asg,hm,he⟩ := Option.bind_eq_some_iff.mp h
    have hin : t.pc ∈ Assumptions.emuSites := by simpa using active.1
    exact ⟨⟨t.pc+11,Assumptions.emuWrites.map (Assumptions.emuReg asg)⟩,
      by simp [hooks,guard,hin,hm],
      execEmu_spec he⟩
  · cases h

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

@[expose] public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

theorem bra_rule {L : Launch} {g target : Nat} {uni : Bool} (t : TState) (a : Assumption)
    (ha : a ∈ Assumptions.all) : a.localRule L g t (.bra target uni) = none := by
  simp only [Assumptions.all,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
  all_goals simp [Assumptions.lg2Exact,Assumptions.divFullExact,Assumptions.negExact]

macro "ink_ctl" : tactic => `(tactic| seg_ctl rulesFrame, hooks_ok)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

@[expose] public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow PTX.Proof

/-- Only the control facts live at the destination need to survive a silent instruction run. -/
noncomputable def spanCheck (live : Nat → List Nat) (p start stop : Nat) : Bool :=
  (start≤stop && stop≤2856) && (live stop).isSublist (live p) &&
    Havoc.check hooks (live stop) start stop ((kernel.code.drop start).take (stop-start))

theorem control_span {L g live p start stop V} (h : spanCheck live p start stop = true) :
    SegU kernel Assumptions.all L g start (factsFrom (live p) V)
      stop (factsFrom (live stop) V) := by
  obtain ⟨⟨⟨ord,bound⟩,sub⟩,ok⟩ := (by
    simpa only [spanCheck,Bool.and_eq_true,decide_eq_true_eq] using h :
    ((start≤stop ∧ stop≤2856) ∧ (live stop).isSublist (live p) = true) ∧ _)
  apply SegU.of_havoc rulesFrame hooks_ok ord (le_trans bound (by decide +kernel))
  · rwa [factsFrom_keys]
  · intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact mem_factsFrom ((List.isSublist_iff_sublist.mp sub).subset hr)

end PTX.Kernels.InklingRelDecode.Proof.Lib
end
