-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Lib.Slots
public import Kernels.InklingRelDecode.Proof.Lib.Rounds
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Lemmas.Flow.PollRounds
import Kernels.InklingRelDecode.Proof.Common.RoleView.Loader

namespace PTX.Kernels.InklingRelDecode.Proof.Loader.Export
open PTX PTX.Flow PTX.Sched

/-- Each next empty wait is for a recurrent block that the loader still owes.
The bound is strict even when the preload exhausts the assigned split. -/
public theorem empty_wait_time {Q L m X g l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2374,.wait l q ok ac sc⟩) :
    let block := Iface.preloadCount Q L (g/L.block) + pollRound 2374 (X.tr g)
    block < Lib.blocksOf Q L (g/L.block) ∧
      threadTime (schedule Q L) X g = Lib.Slots.emptyWait block :=
  Common.RoleView.loader_next_empty_wait hp hf hn

end PTX.Kernels.InklingRelDecode.Proof.Loader.Export
