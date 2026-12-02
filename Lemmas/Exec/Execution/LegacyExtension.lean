-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Hw.Tmem.TmemPairCompletionGrowth
public import Lemmas.Hw.Tcgen05.MmaCompletionGrowth
public import Lemmas.Exec.Execution.Legacy
public import Lemmas.Hw.Tmem.TmemPairHistory
public import Lemmas.Exec.Snoc.SnocResourceWaiting
public import Lemmas.Exec.Snoc.Collectives
public import Lemmas.Hw.CtaBarrier.CtaBarrierExecution
public import Lemmas.Hw.Cluster.ClusterBarrierExecution
public import Lemmas.Hw.Tcgen05.MmaOperandObservations
public import Lemmas.Hw.Tcgen05.TcMmaReadMono
public import Lemmas.Hw.Clc.ClcExecution

@[expose] public section

namespace PTX
noncomputable section

theorem Execution.Legacy.snoc {X : Execution} {g : Nat} {e : Event}
    {r : Nat → Option AsyncCopy.Ref} (hx : X.Legacy) (hk : e.kind.Legacy) :
    (X.snoc g e r).Legacy := by
  intro i pc kind hp
  rw [snoc_get] at hp
  split_ifs at hp
  · cases e
    cases hp
    exact hk
  · exact hx _ _ _ hp

end
end PTX
