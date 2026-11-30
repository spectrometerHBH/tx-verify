-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
import Kernels.Fp16Gemm8192.Proof.Support.Cluster

public section

/-! # The loader's sites are not undefined behaviour

At every site of the loader, the instruction's event is not undefined behaviour: its operands
evaluate to the barriers, buffers, map and coordinates of the site (`Loader.tmpl_ok`, re-exported
from `Ref.LoaderV5`). `copy_tmpl` and `copy_ok` are shared helpers for TMA tile loads. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}

/-- A box of two-byte elements at coordinates `(x1, x2)` with `x1` a multiple of 8 below
`2 ^ 31` starts on a 16-byte boundary. -/
theorem boxAligned_coords {d : TensorDescriptor.Descriptor 1} (hf : d.format.bytes = 2)
    {x1 x2 : Nat} (hx1 : x1 % 8 = 0) (hx1' : x1 < 2 ^ 31) :
    TensorDescriptor.BoxAligned d (fun axis => (BitVec.ofNat 32
      ([truncBits 32 (BitVec.ofNat 64 x1), truncBits 32 (BitVec.ofNat 64 x2)].getD axis.val
        0).toNat).toInt) := by
  have h0 : (BitVec.ofNat 32 x1).toInt = x1 := by
    rw [BitVec.toInt_ofNat', Int.bmod_def]
    have h1 : ((x1 : Int) % (2 ^ 32 : Nat)) = x1 := by
      rw [Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
    push_cast at h1 ⊢
    rw [h1]
    split_ifs <;> omega
  simp only [TensorDescriptor.BoxAligned, List.getD_cons_zero, Fin.val_zero, truncBits,
    BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt (show x1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show x1 < 2 ^ 32 by omega), h0, hf]
  omega

/-- A tile load of the A or B map, through its parameter, into a 128-aligned shared address of the
CTA, completing on a barrier of the cluster's leader CTA: the copy of the map's box at the
coordinates' origin. -/
theorem copy_tmpl (hpre : Pre P L mem0) (hg : g < L.threads) {dst mb r c1 c2 : Nat}
    {name : String} (hr0 : t.regs r = some (.ptr 64 true (.param name) 0))
    (hn : name = "gemm_kernel_param_0" ∨ name = "gemm_kernel_param_1")
    {st a x1 x2 : Nat} (hd : t.regs dst = some (PTX.V5.Core.b32 st)) (hst : st < 2 ^ 32)
    (h128 : st % 128 = 0)
    (hmb : t.regs mb = some (.ptr 32 false (.shared (g / L.block) (2 *
      (g / L.block / 2))) (BitVec.ofNat 64 a)))
    (ha : a < 2 ^ 32) (h8 : a % 8 = 0)
    (hc1 : t.regs c1 = some (PTX.V5.Core.b32 x1)) (hc2 : t.regs c2 = some (PTX.V5.Core.b32 x2))
    (hx1 : x1 % 8 = 0)
    (hx1' : x1 < 2 ^ 31) :
    ∃ M base cls, L.tensorMaps M = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧
      eventTmpl Prod L g t (.cpTensor true true dst 0 (.reg r) [.reg c1, .reg c2] mb 0 none .tile) =
        .tensorIssue M ⟨⟨1, Fp16Gemm8192.mapA base cls, fun axis => (BitVec.ofNat 32
          ([truncBits 32 (BitVec.ofNat 64 x1), truncBits 32 (BitVec.ofNat 64 x2)].getD axis.val
            0).toNat).toInt, ⟨.shared, g / L.block, st⟩, none⟩,
          ⟨.shared, 2 * (g / L.block / 2), a⟩, true, .two⟩ (PTX.next t) := by
  obtain ⟨M, base, cls, hpar, h1, h2, hD, hal⟩ : ∃ M base cls,
      L.paramObjects name = some (mapParam name, M) ∧ M % 128 = 0 ∧ M + 128 ≤ 2 ^ 64 ∧
      L.tensorMaps M = some ⟨1, Fp16Gemm8192.mapA base cls⟩ ∧ base % 16 = 0 := by
    rcases hn with rfl | rfl
    · exact ⟨_, _, _, hpre.paramA, hpre.mapAlignment.1, hpre.mapRange.1, hpre.mapA,
        hpre.inputAlignment.1⟩
    · exact ⟨_, _, _, hpre.paramB, hpre.mapAlignment.2.1, hpre.mapRange.2.1, hpre.mapB,
        hpre.inputAlignment.2.1⟩
  have hcta : g / L.block < L.grid := by
    have := hpre.block
    simp only [Launch.threads] at hg
    rw [this] at hg ⊢
    omega
  have hgrid := hpre.grid
  have hcl := hpre.cluster
  have hm : tensorMap L g t (.reg r) [.reg c1, .reg c2] .tile =
      .ok (M, ⟨1, Fp16Gemm8192.mapA base cls⟩) := by
    have h64 : M % 64 = 0 := by omega
    have h2' : M ≤ 18446744073709551488 := by omega
    simp [tensorMap, tensorMapAddress, readValue, readReg, hr0, hpar, mapParam,
      ParamObjectDecl.bytes, h1, h2', h64, hD, Fp16Gemm8192.mapA_valid hal, TensorMode.coordinates,
      bind, Except.bind, pure, Except.pure]
  have hdl : sharedEffAddr L g t true dst 0 = .ok ⟨.shared, g / L.block, st⟩ := by
    have h64 : st < 18446744073709551616 := by omega
    have h32 : st < 4294967296 := hst
    simp [sharedEffAddr, readReg, hd, PTX.V5.Core.b32, readBits, truncBits, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32, bind, Except.bind, pure, Except.pure]
  have hml := mbarClusterLoc_ptr (L := L) (g := g) hmb hg (by omega)
    (by simp only [clusterOfCta_eq hpre]; omega) ha h8
  refine ⟨M, base, cls, hD, cpTensor_tmpl hm hdl h128 hml (vs := [truncBits 32 (BitVec.ofNat 64 x1),
    truncBits 32 (BitVec.ofNat 64 x2)]) ?_ ?_ ?_⟩
  · simp [readBits, readReg, hc1, hc2, PTX.V5.Core.b32, bind, Except.bind, pure, Except.pure]
  · exact boxAligned_coords (by simp [Fp16Gemm8192.mapA, encodeTiled]; rfl) hx1 hx1'
  · simp only [TensorRoute, CtaInCluster, SameCtaGroup, Launch.ctaGroupRanks,
      clusterOfCta_eq hpre, rankOfCta_eq hpre, hgrid, CtaGroup.size]
    refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, ?_⟩
    and_intros <;> first | decide | omega | (intro h; cases h) | simp

/-- A tile load of the A or B map, through its parameter, into a 128-aligned shared address of the
CTA, completing on a barrier of the cluster's leader CTA, is not undefined behaviour. -/
theorem copy_ok (hpre : Pre P L mem0) (hg : g < L.threads) {dst mb r c1 c2 : Nat}
    {name : String} (hr0 : t.regs r = some (.ptr 64 true (.param name) 0))
    (hn : name = "gemm_kernel_param_0" ∨ name = "gemm_kernel_param_1")
    {st a x1 x2 : Nat} (hd : t.regs dst = some (PTX.V5.Core.b32 st)) (hst : st < 2 ^ 32)
    (h128 : st % 128 = 0)
    (hmb : t.regs mb = some (.ptr 32 false (.shared (g / L.block) (2 *
      (g / L.block / 2))) (BitVec.ofNat 64 a)))
    (ha : a < 2 ^ 32) (h8 : a % 8 = 0)
    (hc1 : t.regs c1 = some (PTX.V5.Core.b32 x1)) (hc2 : t.regs c2 = some (PTX.V5.Core.b32 x2))
    (hx1 : x1 % 8 = 0)
    (hx1' : x1 < 2 ^ 31) (f : Fault) :
    eventTmpl Prod L g t (.cpTensor true true dst 0 (.reg r) [.reg c1, .reg c2] mb 0 none .tile) ≠
      .ub f := by
  obtain ⟨M, base, cls, -, h⟩ := copy_tmpl hpre hg hr0 hn hd hst h128 hmb ha h8 hc1 hc2 hx1 hx1'
  rw [h]
  simp

end

end PTX.Kernels.Fp16Gemm8192.Proof
