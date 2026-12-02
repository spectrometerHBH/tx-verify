-- SPDX-License-Identifier: Apache-2.0
module

import Lemmas.Protocol.MbarRowKind
import Lemmas.Protocol.MbarRowSource

/-! # Classifying mbarrier events from a checked instruction table

The two sites in the region may only poll or commit. Every event in the region naming
an mbarrier is classified by the table and must be one of those two kinds. -/

namespace PTX.Tests.TableUse
open PTX MbarRow

private def sites : List Site :=
  [⟨0, none, .wait (.imm 0)⟩, ⟨1, none, .commit⟩]

private def code : List Instr :=
  [⟨none, .mbarWait 1 2 0 (.imm 0) true .cta⟩, ⟨none, .tcCommit .one 2 0 none⟩]

example : regionOk code 0 2 sites = true := by decide

example {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0} {X : Execution}
    (hX : Consistent L K A mem0 X) (hc : K.code = code)
    {g k : Nat} {e : Event} {l : Loc} (he : X.get (g, k) = some e)
    (hm : Frame.MbarOf e l) (hr : e.pc < 2) : Emits (.wait (.imm 0)) e ∨ Emits .commit e := by
  have check : regionOk K.code 0 2 sites = true := by rw [hc]; decide
  obtain ⟨s, hs, _, t, ins, u, ht, _, hok, hf⟩ :=
    region_source check hX he hm (Nat.zero_le _) hr
  rw [← ht] at hf
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact .inl (emits_wait hok hf)
  · exact .inr (emits_commit hok hf)

end PTX.Tests.TableUse
