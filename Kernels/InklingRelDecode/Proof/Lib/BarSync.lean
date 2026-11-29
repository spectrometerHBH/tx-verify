-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.Flow.ElectMask
public import Lemmas.Flow.NotShfl
public import Lemmas.Order.ElectOrdinal
public import Kernels.InklingRelDecode.Spec
public import Lemmas.Protocol.NamedBarPhaseKeys

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib

/-- The two alternatives for a thread's final full-CTA rendezvous. -/
@[expose] def finalSync (pc : Nat) : Bool := pc == 2850 || pc == 2853

/-- After that rendezvous a thread can only deallocate and return. -/
@[expose] def afterFinal (pc : Nat) : Nat := if pc=2851 ∨ pc=2854 ∨ pc=2855 then 1 else 0

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Lib
open PTX PTX.Flow

@[expose] noncomputable def canElect (pc : Nat) := kernel.code[pc]?.any (fun ins => electOp ins.op)
@[expose] noncomputable def canShuffle (pc : Nat) := kernel.code[pc]?.any (fun ins => ins.op.isShfl)

structure CollectiveAt (pc : Nat) (ev : Event) : Prop where
  pc_eq : ev.pc=pc
  election : canElect pc=false → isElectEv ev=false
  shuffle : canShuffle pc=false → Execution.isShfl ev=false

theorem collective_at {L g pc t ins ev o} (fetch : kernel.code[pc]?=some ins)
    (fire : Fires pc (eventTmpl Assumptions.all L g t ins.op) ev o) : CollectiveAt pc ev := by
  refine ⟨EventFrame.fires_source_pc fire,?_,?_⟩
  · intro off
    simp only [canElect,fetch,Option.any_some] at off
    obtain ⟨p,k⟩ := ev
    cases k <;> try rfl
    exact False.elim (fires_notElect (eventTmpl_notElect off) fire _ _ _ rfl)
  · intro off
    simp only [canShuffle,fetch,Option.any_some] at off
    cases yes : Execution.isShfl ev
    · rfl
    · exact Bool.noConfusion (off.symm.trans (fires_shfl_op fire yes))

end PTX.Kernels.InklingRelDecode.Proof.Lib
end

public section
namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

set_option maxRecDepth 100000 in
/-- The kernel has no `bar.arrive`. -/
theorem noBarArrive : kernel.NoBarArrive := by
  unfold Kernel.NoBarArrive
  decide +kernel

@[expose] instance : Fact kernel.NoBarArrive := ⟨noBarArrive⟩

end PTX.Kernels.InklingRelDecode.Proof
end
