-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Values
public import Kernels.TmlFa4Fwd.Proof.Iface.Thread

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Values
open PTX PTX.Kernels.TmlFa4Fwd.Proof.Iface

/-- **The Bias reads of a valid row** (`BiasReads` with the first round's causal-mask guard: a
first-round word whose lower key is masked may hold another key's Bias, for a short stage 0). -/
@[expose] def BiasReadsG (p : Params) (L : Launch) (X : Execution) (t : Tile) (h : Nat) : Prop :=
  ∀ i pc a bs u w, At X h i ⟨pc, .rd a bs⟩ →
    a.loc = biasLoc L (cta L h) (softStage L h) (row L h) w →
    polls L X h i (.sFull ⟨softStage L h % 2, Nat.mod_lt _ (by decide)⟩) = u + 1 →
    (u ≠ 0 ∨ t.key u (2 * w) < p.keyCount t.batch (t.rowOf (softStage L h) (row L h))) →
    bs = ((biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
        (t.key u (2 * w)))).toBytes ++
      (biasValue (biasRd p t.batch t.head (t.rowOf (softStage L h) (row L h))
        (t.key u (2 * w + 1)))).toBytes).map some

end PTX.Kernels.TmlFa4Fwd.Proof.Values
