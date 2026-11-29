-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Assumptions
public import Kernels.FlashKdaFwd.Proof.Protocol.Export
import Kernels.FlashKdaFwd.Proof.Ref.Assembly_FactsA
import Kernels.FlashKdaFwd.Proof.Ref.Assembly_FactsBBase
import Kernels.FlashKdaFwd.Proof.Ref.Compute_ExportsProtocol

public section

/-!
# Assembly, group B: the rings and the state copy

Four of the seven contracts of the protocol layer (`Proof/Protocol/Export.lean: Facts`), for
every consistent execution of the kernel under the precondition:

    theorem loadFacts     (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
        Protocol.LoadFacts L X
    theorem storeFacts    (hpre) (hX) : Protocol.StoreFacts L X
    theorem stateFacts    (hpre) (hX) : Protocol.StateFacts L X
    theorem stateAccFacts (hpre) (hX) : Protocol.StateAccFacts L X

and the seven together, with the three theorems of `FactsA.lean` (`barFacts`, `initFacts`,
`lifeFacts`: barrier events, mbarrier initialization, exits):

    theorem facts (hpre) (hX) : Protocol.Facts P L X

No other hypothesis remains.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

private theorem computeOwesB (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) : FactsB.ComputeOwes P L X where
  kinds _ _ _ _ hs hI he := Compute.Proto.kinds_compute hpre hX hs hI he
  poll _ _ _ _ hs hI he := by
    obtain ⟨hacq, -, -, t, -, ⟨-, -, hm, hq, hp⟩ | ⟨-, -, hm, hq, hp⟩⟩ :=
      Compute.Proto.wait_compute hpre hX hs hI he
    · exact ⟨hacq, .inr ⟨Compute.stage2 t, hm, by rw [hp, hq]; omega⟩⟩
    · exact ⟨hacq, .inl ⟨Compute.stage3 t, hm, by rw [hp, hq]; omega⟩⟩
  arrive _ _ _ _ hs hI he := by
    obtain ⟨h1, h2, h3, -, -, t, -, ⟨-, -, hm, ha, hp⟩ | ⟨-, -, hm, ha, hp⟩⟩ :=
      Compute.Proto.arrive_compute hpre hX hs hI he
    · exact ⟨h1, h2, h3, .inr ⟨Compute.stage2 t, hm, by rw [ha, hp]⟩⟩
    · exact ⟨h1, h2, h3, .inl ⟨Compute.stage3 t, hm, by rw [ha, hp]⟩⟩
  in_fence hg _ h0 hin hs hI he hacc _ _ hie :=
    Compute.Proto.in_fence hpre hX hg h0 hin hs hI hacc hie he
  out_fence hg _ h0 hin hs hI he hacc _ _ hie :=
    Compute.Proto.out_fence hpre hX hg h0 hin hs hI hacc hie he
  acc_phase _ _ _ _ hs hI hacc hcov hl :=
    let ⟨h1, h2, _⟩ := Compute.Proto.stateAcc_own hpre hX hs hI hacc hcov hl
    ⟨h1, h2⟩
  acc_owner _ _ _ _ hs hI _ _ _ _ hs' hI' ha hb _ hca hcb hl :=
    Compute.Proto.stateAcc_owner hpre hX hs hI hs' hI' ha hb hca hcb hl

/-- **The contract of the load pipeline** (three stages; per stage a "full" mbarrier fed by the
load leader's arrival and 70 tensor loads, and an "empty" mbarrier fed by the 128 compute
threads) for every consistent execution. -/
theorem loadFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    LoadFacts L X :=
  FactsB.loadFacts_of hpre hX (computeOwesB hpre hX)

/-- **The contract of the store pipeline** (two stages; per stage a "full" mbarrier fed by the
128 compute threads and an "empty" mbarrier fed by the store leader) for every consistent
execution. -/
theorem storeFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    StoreFacts L X :=
  FactsB.storeFacts_of hpre hX (computeOwesB hpre hX)

/-- **The contract of the state mbarrier** (the one-shot barrier of the sixteen tensor loads of
the initial state) for every consistent execution. -/
theorem stateFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    StateFacts L X :=
  FactsB.stateFacts_of hpre hX (computeOwesB hpre hX)

/-- **The contract on the accesses of the bfloat16 state copy `state_acc`** (only threads
touch it; in the conversion loop and in the tile loop; each byte by one thread per phase) for
every consistent execution. -/
theorem stateAccFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    StateAccFacts L X :=
  FactsB.stateAccFacts_of hpre hX (computeOwesB hpre hX)

/-- **The contract of the exports layer** (`Protocol.Facts`: the seven structures of thread
facts of the protocol layer) for every consistent execution: the three structures of group A
(`FactsA.lean`) and the four above. -/
theorem facts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    Facts P L X :=
  FactsB.facts_of hpre hX (computeOwesB hpre hX) (barFacts hpre hX) (initFacts hpre hX)
    (lifeFacts hpre hX)

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
