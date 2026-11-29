-- SPDX-License-Identifier: Apache-2.0
module

public import Core.Assembly.Correctness

@[expose] public section

/-! # Contract-first dependency inversion for kernel correctness

`Protocol/`, `Progress/`, `Top/`, and `Math/` never import `Ref/` or `Cert/`: they are
parameterized over state-free contract structures stated purely in terms of `Core.Execution`
and `Spec` parameters. `Assembly/` privately imports `Ref/*/Export` to construct `CorrectBundle`,
and `Correct.lean` invokes `CorrectBundle.correct` to discharge `PTX.Correct`. -/

namespace PTX.V5
open PTX

/-- Minimal state-free contract bundle that directly implies `PTX.Correct`. -/
structure CorrectBundle (K : Kernel) (A : List Assumption) (L : Launch) (mem0 : Mem0)
    (post : FinalMem → Prop) : Prop where
  tcGroup : L.Valid K → K.TcGroupUniform
  safe : L.Valid K → ∀ X, Consistent L K A mem0 X → ¬ Unsafe L K A mem0 X
  progress : L.Valid K → ∀ X, Maximal L K A mem0 X → Complete L X
  terminates : L.Valid K → ∃ N, ∀ X, Consistent L K A mem0 X → X.size L ≤ N
  result : L.Valid K → ∀ X m, Consistent L K A mem0 X → Complete L X → IsFinal L mem0 X m → post m

theorem CorrectBundle.toCorrect {K : Kernel} {A : List Assumption} {L : Launch} {mem0 : Mem0}
    {post : FinalMem → Prop} (B : CorrectBundle K A L mem0 post) :
    Correct K A L mem0 post where
  safe hv := ⟨B.tcGroup hv, B.safe hv⟩
  progress := B.progress
  terminates := B.terminates
  result := B.result

end PTX.V5
