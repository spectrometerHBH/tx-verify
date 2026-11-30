-- SPDX-License-Identifier: Apache-2.0
module

public meta import Lean

@[expose] public section

/-! # The `pcc_arith` simp set

Declared on its own because a simp attribute cannot tag lemmas in the module that registers it.
The lemmas live in `Lemmas.V5.Arith`. -/

/-- Canonical Pure-PCC V5 normal forms for `truncBits`, `BitVec 64` word arithmetic, `PTX.compare`,
pointer offsets and special-register values (`Lemmas.V5.Arith`). -/
register_simp_attr pcc_arith
