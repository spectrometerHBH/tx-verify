-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Hw.Register.EventRegFrame

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
open PTX PTX.Proof PTX.EventFrame PTX.V5 PTX.V5.Core

variable {A : List Assumption} {L : Launch} {g : Nat}

/-! ## Where an event leaves the thread -/

theorem localSreg_frame_at {t : TState} {r : RuleId} {op : Op}
    (hop : (∃ i, op = .int i) ∨ (∃ m, op = .move m) ∨ ∃ c, op = .cvt c)
    (hloc : ∀ op u, execLocalA A L g t op = .ok u → LocalFrame op t u) :
    ReturnedFrame t.pc (localSregTmpl A L g t r op) := by
  cases r <;> simp only [localSregTmpl] <;> first
    | exact True.intro
    | (unfold sregTmpl
       intro vs
       dsimp only
       cases h : execLocalA A L g t (op.withSregValues vs) with
       | error f => exact Or.inl rfl
       | ok u =>
         rcases (hloc _ _ h).pc with hpc | hpc
         · rcases hop with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, rfl⟩ <;>
             exact Or.inr (by simpa [Op.withSregValues, nextPc] using hpc)
         · rcases hop with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, rfl⟩ <;>
             exact absurd hpc (by simp [Op.withSregValues, BrxTarget]))

/-- Every returning callback of an event leaves the thread at its position or the next one, when
the local rules at the thread's state keep their frame. -/
theorem eventTmpl_return_frame_at {t : TState} {op : Op}
    (hloc : ∀ op u, execLocalA A L g t op = .ok u → LocalFrame op t u) :
    ReturnedFrame t.pc (eventTmpl A L g t op) := by
  cases op <;> simp only [eventTmpl]
  case mem => exact mem_frame
  case warp => exact warp_frame
  case matrix => exact matrix_frame
  case barSync | barSyncN | barArrive => exact bar_frame
  case cluster => exact Or.inr rfl
  case setMaxReg => exact setMaxNReg_frame
  case cpTensor => exact tensor_frame
  case prefetchTensor | prefetchBulk => exact tensorPrefetch_frame
  case cpAsync | cpAsyncCommit | cpAsyncWait | cpAsyncArrive => exact cpAsync_frame
  case asyncStore => exact asyncStore_frame
  case cpTensorStore | bulkCommit | bulkWait => exact tensorStore_frame
  case clcTryCancel | clcQuery => exact clc_frame
  case fence => exact fence_frame
  case mbarInit | mbarInval | fenceMbarInit | mbarArrive | mbarWait | cpBulk =>
    exact widen_frame tma_frame
  case tcCommit => exact tcCommit_frame
  case tcLd => exact tcLd_frame
  case tcSt => exact tcSt_frame
  case tcAlloc | tcDealloc | tcRelinquish | tcMma | tcFenceBefore | tcFenceAfter |
      tcWaitLd | tcWaitSt | tcCp | tcShift => exact tc_frame
  case int i =>
    simp only [Op.rule]
    split <;> first | exact True.intro | exact localSreg_frame_at (.inl ⟨i, rfl⟩) hloc
  case move m =>
    simp only [Op.rule]
    split <;> first | exact True.intro | exact localSreg_frame_at (.inr (.inl ⟨m, rfl⟩)) hloc
  case cvt c =>
    simp only [Op.rule]
    split <;> first | exact True.intro | exact localSreg_frame_at (.inr (.inr ⟨c, rfl⟩)) hloc
  all_goals exact True.intro

/-- The registers of an event's instruction it may write, and the local rules' frame at an event
of a changing special register. -/
theorem eventTmpl_kept_at {t : TState} {op : Op}
    (hloc : ∀ op u, execLocalA A L g t op = .ok u → LocalFrame op t u) :
    CallbackFrame (RegsKept (eventWrites op) t) (eventTmpl A L g t op) :=
  eventTmpl_regsKept fun hop vs u h => by
    have fr := hloc _ _ h
    intro r hr
    refine fr.regs r fun hm => hr ?_
    rcases hop with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, rfl⟩ <;>
      simpa [eventWrites, writesRegs, Op.withSregValues] using hm

end PTX.Kernels.InklingRelDecode.Proof.Ref.PrologueVals
