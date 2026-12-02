-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.OutRoute
public import Kernels.TmlFa4Fwd.Proof.Protocol.Values.PvFinal
public import Kernels.TmlFa4Fwd.Proof.Top.Safety
import Kernels.TmlFa4Fwd.Proof.Protocol.RingsTmemReach

public section

/-! # The kernel's result

A complete execution leaves the specified output (`ResultGoal … (Post p m)`): the value chain of
`Protocol/Values/*` from the contract's tile map and value facts.

* the operand elements of the completed MMAs are the tile's inputs (`Values.operandVals`);
* so every valid row's softmax lane loads the specification's scores (`Values.scoresOf`);
* the statistics reads return the softmax lanes' factors and row sums (`Values.factor_reads`,
  `Values.sum_read`), so the final staging stores hold the rows' attention (`Values.finalVals`);
* the output and LSE writes then give `Post` (`Values.post_of_values`).

`ValueOpen` supplies the load rings' operand reads (`Values.OperandExtra`) and the bias reads
(`Values.BiasReads`). The result shares the staging orders and Tensor Memory protocol with
the safety proof. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Top
open PTX
open PTX.Kernels.TmlFa4Fwd.Proof.Iface
open PTX.Kernels.TmlFa4Fwd.Proof.Protocol
open PTX.Kernels.TmlFa4Fwd.Proof.Values

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The facts the value chain needs beyond the contract**, per consistent execution and tile
map. -/
structure ValueOpen (p : Params) (L : Launch) (X : Execution) (T : TileMap) :
    Prop where
  operand : OperandExtra p L X T
  bias : ∀ c t st ρ, T c = some t → st < 2 → ρ < 128 → t.Valid p st ρ →
    BiasReads p L X t (softLane L c st ρ)

/-- **The output of a complete execution**, from the value facts. -/
theorem post_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hl : LocalSafety L m X) (ha : AsyncFacts L m X)
    (he : MemEvents p L X) (hq : TmemProto L X) (hx : TcExtra L X) {T : TileMap}
    {D : Nat → RowData}
    (hT : TileCover p L T) (hv : ValueFacts p L X T D)
    (hs : StagingOrders L X) (ho : ValueOpen p L X T) (hd : Complete L X) {out : FinalMem}
    (hf : IsFinal L m X out) : Post p m out := by
  have hlive : AccessLive L X := accessLive hp hX ht (tmemFacts ht) hq
  have hm := memFacts ht he
  have hh := tcHandoffs hp hX ht ha.spin
  have htc : TcThread L X := tcThread hX ht hx
  obtain ⟨I, hI, hIn⟩ := operandVals hp hX ha hT hv.ld hv.tile ht ho.operand
  have hS := scoresOf hp hX htc hh hlive ht.mma hI ht hT hIn
  have hfac : FactorReads L X T D := fun hg hc hst hTc hr hb hu1 hut =>
    factor_reads hp hX ht hm ha.spin hv hg hc hst hTc hr hb hu1 hut
  have hsum : SumReads L X T D := fun hg hc hst hTc hr hb hf =>
    sum_read hp hX ht hm ha.spin hv hT hg hc hst hTc hr hb hf
  have hF : FinalVals p L X T := finalVals hp hX htc hh hlive hI ht hv (corrCommit_of hX htc ht hh)
    hfac hsum hT hIn ho.bias (maxStoredR_of hp hX ht hv.stats)
  exact post_of_values hp hX ht hl hm hT hv hs ha.spin hd hF hS ho.bias hf

/-- **The result goal from the contract**, given the open value facts of every consistent
execution. -/
theorem result_of_open (hp : Pre p L m) {T : TileMap} (hc : Contract p L m T)
    (hq : ∀ X, Consistent L kernel Assumptions.all m X → TmemProto L X)
    (hx : ∀ X, Consistent L kernel Assumptions.all m X → TcExtra L X)
    (hs : ∀ X, Consistent L kernel Assumptions.all m X → StagingOrders L X)
    (ho : ∀ X, Consistent L kernel Assumptions.all m X → ValueOpen p L X T) :
    ResultGoal kernel Assumptions.all L m (Post p m) := by
  intro X out hX hd hf
  obtain ⟨hT, hTv⟩ := hc.tiles
  obtain ⟨D, hv⟩ := hTv X hX
  exact post_of hp hX (hc.facts X hX) (hc.locals X hX) (hc.async X hX) (hc.mem X hX)
    (hq X hX) (hx X hX) hT hv (hs X hX) (ho X hX) hd hf

end
end PTX.Kernels.TmlFa4Fwd.Proof.Top
