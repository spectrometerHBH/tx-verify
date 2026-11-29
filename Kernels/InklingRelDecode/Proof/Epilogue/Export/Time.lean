-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Time
public import Kernels.InklingRelDecode.Proof.Lib.Slots
import Kernels.InklingRelDecode.Proof.Common.RoleView.Epilogue

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX PTX.Sched

public theorem final_wait_time {Q L m X g l q ok ac sc} (hp : Pre Q L m) (hf : Follow Q L X)
    (hn : NextEv L kernel Assumptions.all m X g ⟨2565,.wait l q ok ac sc⟩) :
    threadTime (schedule Q L) X g = Lib.Slots.finalWait := by
  obtain ⟨⟨site, v⟩, pc, ht⟩ := Common.RoleView.epilogue_next_wait_time hp hf hn
  rw [ht]
  have only (s : Site) : 2565=s.pc → s=.wait := by
    cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)
  obtain rfl := only site pc
  exact Epilogue.final_wait_time v

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
