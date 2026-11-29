-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Lib.Slots
public import Kernels.InklingRelDecode.Proof.Lib.Rounds
public import Lemmas.Flow.PollRounds
import Kernels.InklingRelDecode.Proof.Common.RoleView.Mma

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.Flow PTX.Sched

/-- Both waits have an outstanding block. The PV consumes block r in iteration r+1. -/
public theorem wait_time {Q L m X g p l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨p,.wait l q ok ac sc⟩)
    (pcs : p=2462 ∨ p=2510) :
    let r := pollRound p (X.tr g)
    r < Lib.blocksOf Q L (g/L.block) ∧ threadTime (schedule Q L) X g =
      (if p=2462 then Lib.Slots.readyWait r else Lib.Slots.probWait r) :=
  Common.RoleView.mma_next_wait_time hp hf hn pcs

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export
