-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
public import Lemmas.V5.Step.OutRun
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

/-! ## Softmax.Data.Machine -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Data
open PTX PTX.Proof Control

noncomputable section

/-- **The data facts** of a site, with the words of the state. -/
@[expose] def dFS (L : Launch) (s : Site) (v : Vals) : List (Nat × Value) :=
  match s with
  | .setMaxReg | .bar0 => [entryFact L]
  | .pre _ => [entryFact L, (498, scaleW L)]
  | .epilogue => []
  | .waitLdO => Ref.SoftmaxVals.rsFacts0 (rsV L v)
  | .bar24 | .stO => Ref.SoftmaxVals.rsFacts2 (rsV L v)
  | s => [(498, scaleW L), (1914, v.m)] ++ if inRound s then alphaFacts L v else []

theorem dFS_congr (L : Launch) (s : Site) {v w : Vals} (h : v.main w) :
    dFS L s v = dFS L s w := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : rsV L v = rsV L w := by funext r; simp only [rsV, h1, h2, h3]
  cases s <;> simp only [dFS, alphaFacts, hr, h1, h2]

/-- **The data facts** of a state. -/
@[expose] def dF (L : Launch) (d : D) : List (Nat × Value) := dFS L d.c.site d.v

/-- The data facts are those of the native value machine (`Ref/SoftmaxVals.lean`). -/
theorem dFS_native (L : Launch) (s : Site) (v : Vals) :
    dFS L s v = Ref.SoftmaxVals.dFS L s v := by
  cases s <;> rfl

theorem dF_native (L : Launch) (d : D) : dF L d = Ref.SoftmaxVals.dF L d :=
  dFS_native L _ _

end
end PTX.Kernels.InklingRelDecode.Proof.Softmax.Data

end
end
