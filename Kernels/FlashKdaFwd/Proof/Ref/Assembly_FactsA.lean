-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Assumptions
public import Kernels.FlashKdaFwd.Proof.Protocol.Export
import Kernels.FlashKdaFwd.Proof.Ref.Assembly_FactsABase
import Kernels.FlashKdaFwd.Proof.Ref.Compute_ExportsProtocol
import Kernels.FlashKdaFwd.Proof.Ref.Store_Exports

public section

/-!
# Assembly, group A: barriers, mbarrier initialization, lifetimes

Three of the seven contracts of the protocol layer (`Proof/Protocol/Export.lean: Facts`), for
every consistent execution of the kernel under the precondition:

    theorem barFacts  (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
        Protocol.BarFacts L X (ctaTiles P)
    theorem initFacts (hpre) (hX) : Protocol.InitFacts L X
    theorem lifeFacts (hpre) (hX) : Protocol.LifeFacts L X (ctaTiles P)

No other hypothesis remains. `ctaTiles P c` is the number of 16-token tiles of thread block
`c`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Protocol

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

private theorem computeOwesA (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) : FactsA.ComputeOwes P L X where
  bar8 hs hI he hpc := by
    obtain ⟨-, hm, ⟨hA, -⟩ | ⟨t, -, h1, h2, -, -, h8, ht⟩⟩ :=
      Compute.Proto.bar_compute hpre hX hs hI he
    · have hsite : _ = Site.bar 5 := hA.1.site
      rw [hsite] at hpc
      exact absurd hpc (by decide)
    · exact ⟨h1, h2, hm, by rw [h8]; exact ht⟩
  mbar hs hI he hm := Compute.Proto.mbar_own hpre hX hs hI he hm

private theorem storeOwesA (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) : FactsA.StoreOwes P L X where
  mbar hs hI he hm := by
    obtain ⟨b, hb, -⟩ := Store.use_ev_store hpre hX (Frame.lt_of_get hX he) he hs hI hm
    exact ⟨b, hb⟩
  store_wait h0 hin hk0 he hs hI hsj ho :=
    (Store.store_wait_left hpre hX (Frame.lt_of_get hX he) ⟨_, h0, hin⟩ hk0 he hs hI hsj ho).2

/-- **The barrier contract** (`bar.sync 0` and the named barrier `bar.sync 8, 128`) for every
consistent execution. -/
theorem barFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    BarFacts L X (ctaTiles P) :=
  FactsA.barFacts_of hpre hX (computeOwesA hpre hX)

/-- **The contract on the initialization and the use of the eleven mbarriers** for every
consistent execution. -/
theorem initFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    InitFacts L X :=
  FactsA.initFacts_of hpre hX (computeOwesA hpre hX) (storeOwesA hpre hX)

/-- **The lifetime contract** (asynchronous uses of shared memory end before the block exits)
for every consistent execution. -/
theorem lifeFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X) :
    LifeFacts L X (ctaTiles P) :=
  FactsA.lifeFacts_of hpre hX (storeOwesA hpre hX)

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Assembly
