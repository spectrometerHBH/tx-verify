-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
public import Kernels.InklingRelDecode.Proof.Common.ControlSound
import Kernels.InklingRelDecode.Proof.Cert.Shard2
import Kernels.InklingRelDecode.Proof.Cert.Shard5

/-! ## Common.ShuffleShape -/

section

public section

/-! # The warp-index broadcasts are index shuffles of lane zero

A data thread broadcasts its warp index twice: in each Softmax round before the S load (pc 1261)
and once in the epilogue before the O load (pc 2603). Both are `shfl.sync.idx` with source lane 0
and clamp 31. -/

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX

/-- A shuffle event at a state whose site is one of the two broadcasts has mode `idx`, lane
operand 0 and clamp 31. -/
theorem bcast_shape {Q L m X g k s ev mode a b c recv ok} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (get : X.get (g,k) = some ev)
    (hs : V5.Frame.stateAt (thread Q L) X g k = some (some s))
    (pc : (thread Q L g).pc s = 1261 ∨ (thread Q L g).pc s = 2603)
    (kind : ev.kind = .shfl mode a b c recv ok) : mode = .idx ∧ b = 0 ∧ c = 31 := by
  obtain ⟨t,ins,o,ht,_,hc,fire⟩ := Frame5.fired_siteU (fun g hg => thread_sound hp hg) hX get hs
    (fun _ h => by rw [kind] at h; cases h)
  rcases pc with pc | pc
  · rw [pc] at hc fire
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 1261))
    obtain ⟨-, mode', bval, cval⟩ := Lib.shfl_operand (n := 0) rfl rfl fire kind
    exact ⟨mode', bval, cval⟩
  · rw [pc] at hc fire
    obtain rfl := Option.some.inj (hc.symm.trans (code_at% 2603))
    obtain ⟨-, mode', bval, cval⟩ := Lib.shfl_operand (n := 0) rfl rfl fire kind
    exact ⟨mode', bval, cval⟩

end PTX.Kernels.InklingRelDecode.Proof

end
end
