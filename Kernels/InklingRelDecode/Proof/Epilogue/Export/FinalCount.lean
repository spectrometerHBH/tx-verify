-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Common.ReadFacts
public import Lemmas.Flow.PollRounds
import Kernels.InklingRelDecode.Proof.Common.RoleView.Epilogue
import Kernels.InklingRelDecode.Proof.Epilogue.Ledger

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX PTX.Flow PTX.Frame

/-- A waiting epilogue lane has never passed the final poll, even if it already tried it. -/
public theorem final_first {Q L m X g k obj p ok ac sc} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (words : RoleBytes L X)
    (get : X.get (g,k)=some ⟨2565,.wait obj p ok ac sc⟩) :
    pollRound 2565 ((X.tr g).take k)=0 :=
  Common.RoleView.epilogue_final_first hp hX hf words get final_only

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
