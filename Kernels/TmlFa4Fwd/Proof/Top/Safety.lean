-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Protocol.Global
public import Kernels.TmlFa4Fwd.Proof.Protocol.Mbar
public import Kernels.TmlFa4Fwd.Proof.Protocol.Shared
public import Kernels.TmlFa4Fwd.Proof.Protocol.SharedLife
public import Kernels.TmlFa4Fwd.Proof.Protocol.Tmem
public import Kernels.TmlFa4Fwd.Proof.Protocol.TmemOrder
public import Lemmas.Kernel.Goals
import Kernels.TmlFa4Fwd.Proof.Lib.Static
import Kernels.TmlFa4Fwd.Proof.Protocol.MbarSafe
import Kernels.TmlFa4Fwd.Proof.Protocol.RingsTmemReach

public section

/-! # Safety by class, from the contract (milestone 2)

`SafeGoal` for every consistent execution, split by the classes of Core's `Unsafe`:

* the classes one thread or one warp decides come from the thread layer (`Contract.locals`,
  `Iface.LocalSafety`);
* ERR-MBAR-UNINITIALIZED (`Protocol/Mbar.lean`, `noUninit`) and ERR-OBJECT-LIFETIME
  (`Protocol/MbarSafe.lean`, `noTma`);
* the Tensor Memory classes: the allocation's protocol (`Protocol/Tmem.lean`) and the orders of
  the accesses (`Protocol/TmemOrder.lean`); the allocation's liveness (`accessLive`) is the
  completion part of `Tmem.Access.no_access_unsafe`;
* shared, local and global memory (`Protocol/Shared.lean`), shared-memory lifetimes
  (`Protocol/SharedLife.lean`), and the CTA barriers and register requests
  (`Protocol/Global.lean`).

The facts the current `Iface.Contract` does not give yet are collected in `OpenFacts` (change
requests `WP8-*` in `/tmp/tml_v5_iface_cr.md`, WP7's ring lemmas, WP9's MMA values). Once those
are interface fields or upper theorems, `safe_of_open` becomes `safe_of`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Top
open PTX PTX.V5 PTX.Kernels.TmlFa4Fwd.Proof.Iface PTX.Kernels.TmlFa4Fwd.Proof.Protocol

noncomputable section

variable {p : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The facts the safety proof needs beyond the contract**, per consistent execution. -/
structure OpenFacts (p : Params) (L : Launch) (m : Mem0) (X : Execution) : Prop where
  /-- Tensor Memory access facts (change request `WP8-tmemorder`). -/
  tc : TcExtra L X
  /-- Memory orders. -/
  orders : Orders p L X
  /-- Ring observations at CTA exit. -/
  lifeObs : LifeObs L X

/-- **Every Tensor Memory access completes before each release of a covering allocation**: the
completion part of `Tmem.Access.no_access_unsafe`. -/
theorem accessLive (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hf : TmemFacts L X) (hq : TmemProto L X) : AccessLive L X := by
  intro e cell ha cta r hr hcov d hrel
  have h1 := tmem1Facts hp hX ht hf hq
  have hl := life hp hX ht hf
  obtain ⟨hacc, hno_cp, hno_shift⟩ := accessInfo hp hX ht hf
  obtain ⟨-, hc, -, -⟩ := hacc ha
  obtain ⟨⟨pc, grp, a, n, hd⟩, hdc⟩ := Tmem.Access.release_info hX h1.toTmem1Ops hr hrel
  have hown := Tmem.Access.covers_owner hcov
  obtain ⟨hlc, -⟩ := Tmem.One.record_info hX h1.toTmem1Ops hr
  have hcell : d.1 / L.block = e.1 / L.block := by rw [hdc, ← hlc, ← hown, hc]
  refine ⟨fun ⟨a', vals, sh, hld⟩ => ?_, fun ⟨a', vals, sh, hst⟩ => ?_, fun hasync => ?_⟩
  · exact (hl.ldst_before_dealloc hd hcell).1 hld
  · exact (hl.ldst_before_dealloc hd hcell).2 hst
  · rcases hasync with hm | ⟨c, hcp⟩ | ⟨s, hsh⟩
    · exact mmaDone hp hX ht hf hq hm hd hcell
    · exact (hno_cp _ _ hcp).elim
    · exact (hno_shift _ _ hsh).elim

/-- **No consistent execution is unsafe**, given the contract and the open facts. -/
theorem unsafe_of (hp : Pre p L m) (hX : Consistent L kernel Assumptions.all m X)
    (ht : ThreadFacts L X) (hl : LocalSafety L m X) (ha : AsyncFacts L m X)
    (he : MemEvents p L X) (hq : TmemProto L X) (ho : OpenFacts p L m X)
    (hv : ∀ i d s acc mask, X.MmaIssue i d s acc mask →
      TcMma.CompletedValues L Assumptions.all X i) :
    ¬ Unsafe L kernel Assumptions.all m X := by
  have hT := tmemFacts ht
  have hm := memFacts ht he
  have hh := tcHandoffs hp hX ht ha.spin
  have hlive : AccessLive L X := accessLive hp hX ht hT hq
  have hA : ¬ ∃ a ∈ Assumptions.all, a.ub L m X := fun ⟨a, ha, hu⟩ => hl.noAssume a ha hu
  simp only [Unsafe, hl.noUb, hl.noUnalloc, noRace hp hX ht hl hm ho.orders,
    noMixed hp hX ht hl hm ho.orders, noBarMismatch hp hX ht hl,
    noTma hp hX ht ha hm (loadExtra ht), noSource hp hX ht hl ho.tc hh hlive hv,
    hA, hl.noAligned, noSharedLifetime hp hX ht hl (lifeCr ht hl) ho.lifeObs,
    hl.noClc, hl.noTensor, hl.noTensorStore, hl.noTensorAllocation,
    noResource hp hX ht hl hT hq, noRelease hp hX ht hl hT hq, hl.noPollShape,
    noAccess hp hX ht hl hT hq, hl.noTcCommit,
    noWrites hp hX ht hl ho.tc hh, noInstruction_of hp hX ht hl ho.tc hv,
    noReads hp hX ht hl ho.tc hh, noRegister hp hX ht hl,
    noCtaBar hp hX ht hl (barFacts hp hX ht ha), hl.noCluster, hl.noWarpDivergent, hl.noMatrix,
    noUninit hp hX ht, or_self, not_false_eq_true]

/-- **Safety from the contract**, given the open facts of every consistent execution. -/
theorem safe_of_open (hp : Pre p L m) {T : TileMap} (hc : Contract p L m T)
    (hq : ∀ X, Consistent L kernel Assumptions.all m X → TmemProto L X)
    (ho : ∀ X, Consistent L kernel Assumptions.all m X → OpenFacts p L m X)
    (hv : ∀ X, Consistent L kernel Assumptions.all m X → ∀ i d s acc mask,
      X.MmaIssue i d s acc mask → TcMma.CompletedValues L Assumptions.all X i) :
    SafeGoal kernel Assumptions.all L m :=
  ⟨tcGroupUniform, fun X hX =>
    unsafe_of hp hX (hc.facts X hX) (hc.locals X hX) (hc.async X hX) (hc.mem X hX)
      (hq X hX) (ho X hX) (hv X hX)⟩

end
end PTX.Kernels.TmlFa4Fwd.Proof.Top
