-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.ClcTrace
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerOut
public import Kernels.Fp16Gemm8192.Proof.Ref.Loader
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Ref.PrologueTrace
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.V5.Frame
import Kernels.Fp16Gemm8192.Proof.Cert.Shard0
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard3
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerTmem
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Entry
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Epilogue
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Load
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
import Kernels.Fp16Gemm8192.Proof.Ref.MmaCounts
import Kernels.Fp16Gemm8192.Proof.Ref.MmaV5
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueV5
import Kernels.Fp16Gemm8192.Proof.Ref.RingTrace
import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerV5

public section

/-! ## UbLoader -/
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

/-! ## UbPro -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
namespace Prologue
/-- **No site of the prologue has an undefined-behaviour template.** -/
theorem tmpl_ok (hpre : Pre P L mem0) {d : D} {ins : Instr}
    (hat : (code L g).AtD (.inl d) t) (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl Prod L g t ins.op ≠ .ub f := by
  intro hub
  obtain ⟨s, w⟩ := d
  have hnl : ins.op.isLocal = false := by
    cases s with
    | shfl => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_shfl_0); rfl
    | elect => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_0); rfl
    | init i => obtain rfl := Option.some.inj (hc.symm.trans (code_init i)); rfl
    | alloc => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0); rfl
    | allocWrite => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0); rfl
    | warpBar => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_0); rfl
    | fence => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_fence_0); rfl
    | fenceInit => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_fence_1); rfl
    | arrive => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_1); rfl
    | wait => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_bar_2); rfl
    | setMaxReg => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_setMaxReg_0); rfl
    | roleElect => obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_1); rfl
  have hout : out kernel Prod L g t = .ev (.ub f) := by
    rw [PTX.V5.Core.out_event (Prologue.atD_fault hat) (by rw [Prologue.atD_pc hat]; exact hc)
      (Prologue.guardOk hat hc) hnl, hub]
  exact Prologue.no_ub hpre hat f hout
end Prologue
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## UbCons -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
namespace Consumer
/-- The values a state holds for its queries and its deallocation: any response at the status
query, a cancelling one at the first-CTA query, an integer base at the deallocation. -/
@[expose]
def Held (d : D) : Prop :=
  (d.site = .clcStatus → ∃ r, d.resp = .clc r) ∧
    (d.site = .clcFirst → ∃ r, d.resp = .clc r ∧ r.firstCta.isSome) ∧
    (d.site = .dealloc → ∃ w x, d.base = .bits w x)

/-- The epilogue's staging stores are not undefined behaviour. -/
theorem store_ok (hpre : Pre P L mem0) {d : D} {ins : Instr} (htid : tidOf L g < 256) {k : Fin 8}
    {i el : Fin 4} (hs : d.site = .store k i el) (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl Prod L g t ins.op ≠ .ub f := by
  rw [tmpl_store k i el hpre htid hs hat hc]
  simp

/-- A tile store of the output map, through its parameter, from a 128-aligned shared buffer of the
CTA, at coordinates below `2 ^ 31`, with a 64-bit cache policy: the store of the map's box at the
coordinates' origin. -/
theorem tmaStore_tmpl (hpre : Pre P L mem0) {r src c1 c2 p : Nat}
    (hr0 : t.regs r = some (.ptr 64 true (.param "gemm_kernel_param_2") 0))
    {st x1 x2 y : Nat} (hs : t.regs src = some (Core.b32 st)) (hst : st < 2 ^ 32)
    (h128 : st % 128 = 0)
    (hc1 : t.regs c1 = some (Core.b32 x1)) (hx1 : x1 < 2 ^ 31)
    (hc2 : t.regs c2 = some (Core.b32 x2)) (hx2 : x2 < 2 ^ 31)
    (hp : t.regs p = some (Core.b64 y)) (hx18 : x1 % 8 = 0) :
    eventTmpl Prod L g t (.cpTensorStore (.reg r) [.reg c1, .reg c2] src 0 (some (.reg p)) .tile
      none) = .tensorStore P.dMap ⟨⟨1, Fp16Gemm8192.mapD P.dBase P.dClass, fun axis =>
        (BitVec.ofNat 32 ([truncBits 32 (BitVec.ofNat 64 x1),
          truncBits 32 (BitVec.ofNat 64 x2)].getD
          axis.val 0).toNat).toInt, ⟨.shared, g / L.block, st⟩, none⟩, none⟩ (PTX.next t) := by
  have h1 := hpre.mapAlignment.2.2
  have h2 := hpre.mapRange.2.2
  have hm : tensorMap L g t (.reg r) [.reg c1, .reg c2] .tile =
      .ok (P.dMap, ⟨1, Fp16Gemm8192.mapD P.dBase P.dClass⟩) := by
    have h64 : P.dMap % 64 = 0 := by omega
    have h2' : P.dMap ≤ 18446744073709551488 := by omega
    simp [tensorMap, tensorMapAddress, readValue, readReg, hr0, hpre.paramD, mapParam,
      ParamObjectDecl.bytes, h1, h2', h64, hpre.mapD,
      Fp16Gemm8192.mapD_valid hpre.inputAlignment.2.2, TensorMode.coordinates, bind, Except.bind,
      pure, Except.pure]
  let vs := [truncBits 32 (BitVec.ofNat 64 x1), truncBits 32 (BitVec.ofNat 64 x2)]
  let origin : Fin 2 → Int := fun axis => (BitVec.ofNat 32 (vs.getD axis.val 0).toNat).toInt
  have hcoords : ([.reg c1, .reg c2] : List Opnd).mapM (readBits L g t 32) = .ok vs := by
    simp [vs, readBits, readReg, hc1, hc2, Core.b32, bind, Except.bind, pure, Except.pure]
  have hnn : ∀ v ∈ vs, v.toNat < 2 ^ 31 := by
    intro v hv
    simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp [truncBits, BitVec.toNat_ofNat] <;> omega
  have hnonneg : ∀ axis, 0 ≤ origin axis := by
    intro axis
    unfold origin
    have hv : (vs.getD axis.val 0).toNat < 2 ^ 31 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : vs[axis.val]? with
      | none => simp
      | some v => exact hnn v (List.mem_of_getElem? h)
    rw [Core.toInt_ofNat_lt32 hv]
    exact Int.natCast_nonneg _
  have hbox : requireBoxAligned (Fp16Gemm8192.mapD P.dBase P.dClass) origin = .ok () :=
    (requireBoxAligned_eq_ok _ _).2
      (boxAligned_coords (by simp [Fp16Gemm8192.mapD, encodeTiled]; rfl) hx18 hx1)
  have hpolicy : cachePolicyRead L g t (some (.reg p)) = .ok () := by
    simp [cachePolicyRead, readBits, readReg, hp, Core.b64, bind, Except.bind, pure, Except.pure]
  simp only [origin] at hnonneg hbox
  simp only [eventTmpl, tensorStoreTmpl, tensorStoreSpec, hm, sharedEffAddr_b32 hs hst, h128,
    hcoords, bind, Except.bind, pure, Except.pure, hnonneg, hpolicy, Option.all_none, true_or,
    ↓reduceIte, TensorMode.transfer, TensorMode.rowCoordinates, hbox, ofExec]
  rfl

/-- A tile store of the output map, through its parameter, from a 128-aligned shared buffer of the
CTA, at coordinates below `2 ^ 31`, with a 64-bit cache policy, is not undefined behaviour. -/
theorem tmaStore_ok (hpre : Pre P L mem0) {r src c1 c2 p : Nat}
    (hr0 : t.regs r = some (.ptr 64 true (.param "gemm_kernel_param_2") 0))
    {st x1 x2 y : Nat} (hs : t.regs src = some (Core.b32 st)) (hst : st < 2 ^ 32)
    (h128 : st % 128 = 0)
    (hc1 : t.regs c1 = some (Core.b32 x1)) (hx1 : x1 < 2 ^ 31)
    (hc2 : t.regs c2 = some (Core.b32 x2)) (hx2 : x2 < 2 ^ 31)
    (hp : t.regs p = some (Core.b64 y)) (hx18 : x1 % 8 = 0) (f : Fault) :
    eventTmpl Prod L g t (.cpTensorStore (.reg r) [.reg c1, .reg c2] src 0 (some (.reg p)) .tile
      none) ≠ .ub f := by
  rw [tmaStore_tmpl hpre hr0 hs hst h128 hc1 hx1 hc2 hx2 hp hx18]
  simp

/-- The epilogue's TMA stores are not undefined behaviour. -/
theorem tma_ok (hpre : Pre P L mem0) {d : D} {ins : Instr} (hi : Inv d) (htid : tidOf L g < 256)
    {k : Fin 8} (hs : d.site = .tma k) (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl Prod L g t ins.op ≠ .ub f := by
  rw [tmpl_tma k hpre hi htid hs hat hc]
  simp

/-- The Tensor Memory loads are not undefined behaviour. -/
theorem load_ok (hpre : Pre P L mem0) {d : D} {ins : Instr} (htid : tidOf L g < 256) {j : Fin 16}
    (hs : d.site = .load j) (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins) (f : Fault) :
    eventTmpl Prod L g t ins.op ≠ .ub f := by
  obtain ⟨k, hk⟩ := tmpl_load j hpre htid hs hat hc
  rw [hk]
  simp
end Consumer
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## UbConsSites -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
namespace Consumer
/-- **No site of a consumer has an undefined-behaviour template**, given the values its state
holds (`Held`). -/
theorem tmpl_ok (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {ins : Instr} (hi : Inv d)
    (htid : tidOf L g < 256) (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[d.site.pc]? = some ins) (hh : Held d) (f : Fault) :
    eventTmpl Prod L g t ins.op ≠ .ub f := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site with
  | setMaxReg => rw [tmpl_setMaxReg hc]; simp
  | clcWait => exact not_ub_of_fires (pc := Site.clcWait.pc) (fun f hf => by
      obtain ⟨_, _, _, _, -, he⟩ := clcWait_event hpre rfl hat hc hf; cases he) f
  | clcLoad => exact not_ub_of_fires (pc := Site.clcLoad.pc) (fun f hf => by
      obtain ⟨_, _, he, -⟩ := clcLoad_read hpre rfl hat hc hf; cases he) f
  | clcStatus =>
    obtain ⟨rr, hr⟩ := hh.1 rfl
    obtain ⟨_, htm⟩ := tmpl_clcStatus rfl hr hat hc
    rw [htm]; simp
  | clcFirst =>
    obtain ⟨rr, hr, hs⟩ := hh.2.1 rfl
    obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨_, htm⟩ := tmpl_clcFirst rfl hr hc' hat hc
    rw [htm]; simp
  | clcFence => rw [tmpl_clcFence hc]; simp
  | clcBar => exact not_ub_of_fires (pc := Site.clcBar.pc) (fun f hf => by
      cases clcBar_event hpre hat hc hf rfl) f
  | ack => exact not_ub_of_fires (pc := Site.ack.pc) (fun f hf => by
      obtain ⟨_, _, _, _, he⟩ := ack_arrive hpre hg rfl hat hc hf; cases he) f
  | accWait => exact not_ub_of_fires (pc := Site.accWait.pc) (fun f hf => by
      obtain ⟨_, _, _, he⟩ := accWait_event hpre rfl hi hat hc hf; cases he) f
  | load j => exact load_ok hpre htid rfl hat hc f
  | loadWait j => rw [tmpl_loadWait j hpre rfl hc]; simp
  | accArrive => exact not_ub_of_fires (pc := Site.accArrive.pc) (fun f hf => by
      obtain ⟨_, _, he⟩ := accArrive_event hpre hg rfl hat hc hf; cases he) f
  | drain k => rw [tmpl_drain k hc]; simp
  | barA k => rw [tmpl_barA k hpre htid rfl hat hc]; simp
  | store k i el => exact store_ok hpre htid rfl hat hc f
  | barB k => rw [tmpl_barB k hpre htid rfl hat hc]; simp
  | fence k => rw [tmpl_fence k hc]; simp
  | tma k => exact tma_ok hpre hi htid rfl hat hc f
  | commit k => rw [tmpl_commit k hc]; simp
  | finalDrain => rw [tmpl_finalDrain hc]; simp
  | exitArrive => rw [tmpl_exitArrive hc]; simp
  | exitWait => rw [tmpl_exitWait hc]; simp
  | relinquish => rw [tmpl_relinquish hpre hc]; simp
  | ldBase => obtain ⟨k, hk⟩ := tmpl_ldBase hpre rfl hat hc; rw [hk]; simp
  | dealloc =>
    obtain ⟨w, bv, hb⟩ := hh.2.2 rfl
    rw [tmpl_dealloc hpre rfl hb hat hc]; simp
  | exit => rw [tmpl_exit hc]; simp
end Consumer
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## UbPred -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {L : Launch} {g : Nat}
theorem Loader.next_first {d d' : Loader.D} {e : Event} (hn : Loader.next L g d e = some (some d'))
    (h3 : d'.site = .clcFirst) : d.site = .clcStatus ∧ d'.resp = d.resp ∧
      ∃ q r, e.kind = .clcQuery q r ∧ r.firstCta.isSome = true := by
  obtain ⟨site, m, n, q, cp, r, x⟩ := d
  cases site
  all_goals simp only [Loader.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals (try obtain ⟨_, -, rfl⟩ := hn)
  all_goals (try (unfold Loader.endOfTrip at h3; split_ifs at h3))
  all_goals simp_all

theorem Mma.next_first {d d' : Mma.D} {e : Event} (hn : Mma.next L g d e = some (some d'))
    (h3 : d'.site = .clcFirst) : d.site = .clcStatus ∧ d'.resp = d.resp ∧
      ∃ q r, e.kind = .clcQuery q r ∧ r.firstCta.isSome = true := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  cases site
  all_goals simp only [Mma.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals (try obtain ⟨_, -, rfl⟩ := hn)
  all_goals (try (unfold Mma.endOfTrip at h3; split_ifs at h3))
  all_goals simp_all

theorem Scheduler.next_first {d d' : Scheduler.D} {e : Event}
    (hn : Scheduler.next L g d e = some (some d')) (h3 : d'.site = .clcFirst) :
    d.site = .clcStatus ∧ d'.resp = d.resp ∧
      ∃ q r, e.kind = .clcQuery q r ∧ r.firstCta.isSome = true := by
  obtain ⟨site, ap, cp, r, x⟩ := d
  cases site
  all_goals simp only [Scheduler.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals (try obtain ⟨_, -, rfl⟩ := hn)
  all_goals (try (unfold Scheduler.loopHead at h3; split_ifs at h3))
  all_goals simp_all

theorem Consumer.next_first {d d' : Consumer.D} {e : Event}
    (hn : Consumer.next L g d e = some (some d')) (h3 : d'.site = .clcFirst) :
    d.site = .clcStatus ∧ d'.resp = d.resp ∧
      ∃ q r, e.kind = .clcQuery q r ∧ r.firstCta.isSome = true := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  all_goals simp only [Consumer.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals (try obtain ⟨_, -, rfl⟩ := hn)
  all_goals simp_all

theorem Consumer.next_dealloc {d d' : Consumer.D} {e : Event}
    (hn : Consumer.next L g d e = some (some d')) (h3 : d'.site = .dealloc) :
    d.site = .ldBase ∧ ∃ a bs, e.kind = .rd a bs ∧ rebuild 3 bs = .ok d'.base := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  all_goals simp only [Consumer.next] at hn
  all_goals (repeat' split at hn)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff] at hn)
  all_goals (try obtain ⟨_, -, rfl⟩ := hn)
  all_goals simp_all
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## UbSite -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
/-- The state before a reached state, with the event between them. -/
theorem state_pred (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads)
    {k : Nat} {d' : ThreadD} (hk : k + 1 ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g (k + 1) = some (some d')) :
    ∃ e d, X.get (g, k) = some e ∧ V5.Frame.stateAt (code L) X g k = some (some d) ∧
      (code L g).next d e = some (some d') := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [V5.Frame.stateAt_succ he] at hσ
  cases hs : V5.Frame.stateAt (code L) X g k with
  | none => rw [hs] at hσ; cases hσ
  | some σ =>
    rw [hs] at hσ
    cases σ with
    | none => exact absurd hs (tracked hpre hX g k hg)
    | some d => exact ⟨e, d, he, rfl, hσ⟩

/-- A role's query on a response register reports that response. -/
theorem role_query {d : Prologue.Role} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD (.inr d) t) (hc : kernel.code[(code L g).pc (.inr d)]? = some ins)
    (hf : Fires ((code L g).pc (.inr d)) (eventTmpl Prod L g t ins.op) e o) {q : ClcQuery}
    {rr : ClcResponse} (hk : e.kind = .clcQuery q rr) : ∀ r0, d.resp = .clc r0 → rr = r0 := by
  rcases d with l | m | sd | cs
  · exact (Loader.query_site hat hc hf hk).2
  · exact (Mma.query_site hat hc hf hk).2
  · exact (Scheduler.query_site hat hc hf hk).2
  · exact (Consumer.query_site hat hc hf hk).2

/-- A role's step into its first-CTA query is from its status query, by a query of a cancelling
response, keeping the response it holds. -/
theorem role_next_first {d : ThreadD} {r : Prologue.Role} {e : Event}
    (hn : (code L g).next d e = some (some (.inr r))) (h3 : r.clcStage = 3) :
    ∃ r0, d = .inr r0 ∧ r0.clcStage = 2 ∧ r.resp = r0.resp ∧
      ∃ q rr, e.kind = .clcQuery q rr ∧ rr.firstCta.isSome = true := by
  rcases d with p | (l | m | sd | cs)
  · change Prologue.next L g p e = some (some (.inr r)) at hn
    rw [Prologue.clc_stage_start hn] at h3
    cases h3
  · obtain ⟨l', hl, he⟩ := next_of_loader hn
    cases he
    have hs : l'.site = .clcFirst := by
      simp only [Prologue.Role.clcStage, Loader.D.clcStage] at h3; split at h3 <;> simp_all
    obtain ⟨h1, h2, h3'⟩ := Loader.next_first hl hs
    exact ⟨_, rfl, by simp [Prologue.Role.clcStage, Loader.D.clcStage, h1], h2, h3'⟩
  · obtain ⟨m', hm, he⟩ := next_of_mma hn
    cases he
    have hs : m'.site = .clcFirst := by
      simp only [Prologue.Role.clcStage, Mma.D.clcStage] at h3; split at h3 <;> simp_all
    obtain ⟨h1, h2, h3'⟩ := Mma.next_first hm hs
    exact ⟨_, rfl, by simp [Prologue.Role.clcStage, Mma.D.clcStage, h1], h2, h3'⟩
  · obtain ⟨s', hs', he⟩ := next_of_sched hn
    cases he
    have hs : s'.site = .clcFirst := by
      simp only [Prologue.Role.clcStage, Scheduler.D.clcStage] at h3; split at h3 <;> simp_all
    obtain ⟨h1, h2, h3'⟩ := Scheduler.next_first hs' hs
    exact ⟨_, rfl, by simp [Prologue.Role.clcStage, Scheduler.D.clcStage, h1], h2, h3'⟩
  · obtain ⟨c', hc', he⟩ := next_of_cons hn
    cases he
    have hs : c'.site = .clcFirst := by
      simp only [Prologue.Role.clcStage, Consumer.D.clcStage] at h3; split at h3 <;> simp_all
    obtain ⟨h1, h2, h3'⟩ := Consumer.next_first hc' hs
    exact ⟨_, rfl, by simp [Prologue.Role.clcStage, Consumer.D.clcStage, h1], h2, h3'⟩

/-- **A reached role state holds a response at its status query and a cancelling response at its
first-CTA query.** -/
theorem role_held (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads)
    {k : Nat} {r : Prologue.Role} (hk : k ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr r))) :
    (r.clcStage = 2 → ∃ rr, r.resp = .clc rr) ∧
      (r.clcStage = 3 → ∃ rr, r.resp = .clc rr ∧ rr.firstCta.isSome = true) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hrel : QueryRel L g r.clcStage r.resp ((X.tr g).take k) := queryInv hpre hg htr k _ hσ
  refine ⟨fun h2 => ?_, fun h3 => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, rr, -, -, -, -, -, -, hv⟩ := hrel.2 (by omega)
    exact ⟨rr, hv⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
      cases k with
      | zero => simp [stateAt_zero] at hσ
      | succ k' => exact ⟨k', rfl⟩
    obtain ⟨e, d, he, hd, hn⟩ := state_pred hpre hX hg hk hσ
    obtain ⟨r0, rfl, h2, hresp, q, rr, hq, hsome⟩ := role_next_first hn h3
    have hrel0 : QueryRel L g r0.clcStage r0.resp ((X.tr g).take k') :=
      queryInv hpre hg htr k' _ hd
    obtain ⟨-, -, -, -, -, -, -, -, rr0, -, -, -, -, -, -, hv⟩ := hrel0.2 (by omega)
    obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
      V5.Frame.fired_site (fun _ => sound hpre) hX he hd (.inl rfl)
    have hrr := role_query hat hc hfire hq rr0 hv
    subst hrr
    exact ⟨rr, hresp.trans hv, hsome⟩

/-- A consumer at its deallocation got there from its load of the base word, holding what the
bytes it read rebuild to. -/
theorem dealloc_pred (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g <
    L.threads)
    {k : Nat} {c : Consumer.D} (hk : k ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) (hs : c.site = .dealloc) :
    0 < k ∧ ∃ pcr a bs, X.get (g, k - 1) = some ⟨pcr, .rd a bs⟩ ∧
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∧ a.size = 4 ∧ rebuild 3 bs = .ok c.base := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => simp [stateAt_zero] at hσ
    | succ k' => exact ⟨k', rfl⟩
  obtain ⟨e, d, he, hd, hn⟩ := state_pred hpre hX hg hk hσ
  refine ⟨by omega, ?_⟩
  simp only [Nat.add_sub_cancel]
  rcases d with p | (l | m | sd | c0)
  · change Prologue.next L g p e = some (some (.inr (.cons c))) at hn
    rw [Prologue.next_cons hn] at hs
    cases hs
  · obtain ⟨_, -, he'⟩ := next_of_loader hn; cases he'
  · obtain ⟨_, -, he'⟩ := next_of_mma hn; cases he'
  · obtain ⟨_, -, he'⟩ := next_of_sched hn; cases he'
  · obtain ⟨c', hc', he'⟩ := next_of_cons hn
    cases he'
    obtain ⟨h0, a, bs, hk', hrb⟩ := Consumer.next_dealloc hc' hs
    have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
    obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
      V5.Frame.fired_site (fun _ => sound hpre) hX he hd (.inl rfl)
    obtain ⟨epc, ek⟩ := e
    simp only at hk'
    subst hk'
    obtain ⟨hloc, hsz⟩ := Consumer.ldBase_read hpre h0 hat hc hfire a bs rfl
    exact ⟨epc, a, bs, he, hloc, hsz, hrb⟩

/-- **Undefined behaviour fires after the machine stopped**, or at a deallocation right after a
read of the base word whose bytes do not rebuild to an integer. -/
theorem ub_site_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k pc : Nat} {f : Fault} (he : X.get (g, k) = some ⟨pc, .ub f⟩) :
    V5.Frame.stateAt (code L) X g k = none ∨
      (0 < k ∧ ∃ pcr a bs, X.get (g, k - 1) = some ⟨pcr, .rd a bs⟩ ∧
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∧ a.size = 4 ∧
        ∀ w x, rebuild 3 bs ≠ .ok (.bits w x)) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hklt : k < (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1
  rcases htr.fired he with ⟨τ, o, ha, hf⟩ | ⟨ha, -⟩
  · cases τ with
    | none => exact absurd ha (tracked hpre hX g k hg)
    | some d =>
      have hσ : V5.Frame.stateAt (code L) X g k = some (some d) := ha
      obtain ⟨t, ins, hat, hinv, hc, hfire⟩ := SiteMachine.fired_site (sound hpre hg) hf (.inl rfl)
      have hT := fires_ub hfire rfl
      rcases d with p | (l | m | sd | cs)
      · exact absurd hT (Prologue.tmpl_ok hpre hat hc f)
      · have hh := role_held hpre hX hg hklt.le hσ
        exact absurd hT (Loader.tmpl_ok hpre hg hinv.1 hat hc
          ⟨fun hs => hh.1 (by simp [Prologue.Role.clcStage, Loader.D.clcStage, hs]),
            fun hs => hh.2 (by simp [Prologue.Role.clcStage, Loader.D.clcStage, hs])⟩ f)
      · have hh := role_held hpre hX hg hklt.le hσ
        exact absurd hT (Mma.tmpl_ok hpre hg hinv.1 hat hc
          ⟨fun hs => hh.1 (by simp [Prologue.Role.clcStage, Mma.D.clcStage, hs]),
            fun hs => hh.2 (by simp [Prologue.Role.clcStage, Mma.D.clcStage, hs])⟩ f)
      · have hh := role_held hpre hX hg hklt.le hσ
        exact absurd hT (Scheduler.tmpl_ok hpre hg hinv.1 hat hc
          ⟨fun hs => hh.1 (by simp [Prologue.Role.clcStage, Scheduler.D.clcStage, hs]),
            fun hs => hh.2 (by simp [Prologue.Role.clcStage, Scheduler.D.clcStage, hs])⟩ f)
      · by_cases hbad : cs.site = .dealloc ∧ ∀ w x, cs.base ≠ .bits w x
        · obtain ⟨hk0, pcr, a, bs, hrd, hloc, hsz, hrb⟩ :=
            dealloc_pred hpre hX hg hklt.le hσ hbad.1
          exact .inr ⟨hk0, pcr, a, bs, hrd, hloc, hsz, fun w x h => hbad.2 w x (by
            rw [hrb] at h; exact Except.ok.inj h)⟩
        · have hh := role_held hpre hX hg hklt.le hσ
          refine absurd hT (Consumer.tmpl_ok hpre hg hinv.1 hinv.2.1 hat hc
            ⟨fun hs => hh.1 (by simp [Prologue.Role.clcStage, Consumer.D.clcStage, hs]),
              fun hs => hh.2 (by simp [Prologue.Role.clcStage, Consumer.D.clcStage, hs]),
              fun hs => ?_⟩ f)
          by_contra hn
          exact hbad ⟨hs, fun w x h => hn ⟨w, x, h⟩⟩
  · exact .inl ha
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## UbStopRead -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState}
private theorem clcQuery_event {A : List Assumption} {q : ClcQuery} {dst pc : Nat}
    {src : Opnd} {e : Event}
    (hf : Fires pc (eventTmpl A L g t (.clcQuery q dst src)) e (some u)) :
    ∃ q' r, e = ⟨pc, .clcQuery q' r⟩ := by
  rcases eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) (.clcQuery q dst src) with
    ⟨f, ht⟩ | ⟨q', r, v, ht⟩
  · rw [ht] at hf
    cases hf.2
  · rw [ht] at hf
    exact ⟨q', r, hf.1⟩

private theorem continuing_elect_event {A : List Assumption} {w : WarpInstr} {pc : Nat} {e : Event}
    (hw : w.kind = .elect) (hf : Fires pc (eventTmpl A L g t (.warp w)) e (some u)) :
    ∃ mask inst leader, e = ⟨pc, .elect mask inst leader⟩ := by
  rcases eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) (.warp w) with ⟨f, ht⟩ | ht
  · rw [ht] at hf
    cases hf.2
  · simp only [OpEv, hw] at ht
    obtain ⟨mask, _, ht⟩ := ht
    rw [ht] at hf
    obtain ⟨inst, leader, he, _⟩ := hf
    exact ⟨mask, inst, leader, he⟩

theorem Loader.next_none (hpre : Pre P L mem0) {d : Loader.D} {ins : Instr} {e : Event}
    (h : Loader.AtD L g d t) (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hn : Loader.next L g d e = none) :
    d.site = .clcLoad ∧ ∃ a bs, e.kind = .rd a bs ∧ responseOf bs = none := by
  obtain ⟨site, m, n, q, cp, r, x⟩ := d
  cases site with
  | wait b =>
    obtain ⟨_, _, _, rfl⟩ := Loader.wait_event hpre b rfl h hc hf
    simp [Loader.next] at hn
  | clcWait =>
    obtain ⟨_, _, _, _, -, rfl⟩ := Loader.clcWait_event hpre rfl h hc hf
    simp [Loader.next] at hn
  | drain i =>
    obtain ⟨_, _, _, rfl⟩ := Loader.drain_event hpre i rfl h hc hf
    revert hn
    simp only [Loader.next]
    split_ifs <;> simp
  | clcLoad =>
    obtain ⟨a, bs, hk, -⟩ := Loader.clcLoad_read hpre rfl h hc hf
    refine ⟨rfl, a, bs, hk, ?_⟩
    simpa [Loader.next, hk] using hn
  | clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_clc_0)
    obtain ⟨_, _, rfl⟩ := clcQuery_event hf
    simp [Loader.next] at hn
  | clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_clc_1)
    obtain ⟨_, _, rfl⟩ := clcQuery_event hf
    simp [Loader.next] at hn
  | exit =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_exit_0)
    simp [Cert.Shard4.instr_exit_0, eventTmpl, Fires] at hf
  | _ =>
    revert hn
    simp only [Loader.next]
    try split_ifs
    all_goals simp

theorem Mma.next_none (hpre : Pre P L mem0) {d : Mma.D} {ins : Instr} {e : Event} (hi : Mma.Inv d)
    (h : Mma.AtD L g d t) (hc : kernel.code[Ref.refPcs.mmaPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.mmaPc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hn : Mma.next L g d e = none) :
    d.site = .clcLoad ∧ ∃ a bs, e.kind = .rd a bs ∧ responseOf bs = none := by
  obtain ⟨site, w, q, fp, ap, cp, r, x⟩ := d
  cases site with
  | elect =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_elect_3)
    obtain ⟨_, _, _, rfl⟩ := continuing_elect_event rfl hf
    revert hn
    simp only [Mma.next]
    split_ifs <;> simp
  | clcWait =>
    obtain ⟨_, _, _, _, -, rfl⟩ := Mma.clcWait_event hpre rfl h hc hf
    simp [Mma.next] at hn
  | accWait =>
    obtain ⟨_, _, _, rfl⟩ := Mma.accWait_event hpre rfl hi h hc hf
    simp [Mma.next] at hn
  | full s =>
    obtain ⟨_, _, _, rfl⟩ := Mma.full_event hpre s rfl hi h hc hf
    simp [Mma.next] at hn
  | clcLoad =>
    obtain ⟨a, bs, hk, -⟩ := Mma.clcLoad_read hpre rfl h hc hf
    refine ⟨rfl, a, bs, hk, ?_⟩
    simpa [Mma.next, hk] using hn
  | clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_clc_5)
    obtain ⟨_, _, rfl⟩ := clcQuery_event hf
    simp [Mma.next] at hn
  | clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard3.code_clc_6)
    obtain ⟨_, _, rfl⟩ := clcQuery_event hf
    simp [Mma.next] at hn
  | exit =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_exit_0)
    simp [Cert.Shard4.instr_exit_0, eventTmpl, Fires] at hf
  | _ =>
    revert hn
    simp only [Mma.next]
    try split_ifs
    all_goals simp

theorem Scheduler.next_none (hpre : Pre P L mem0) {d : Scheduler.D} {ins : Instr} {e : Event}
    (hi : Scheduler.Inv d) (h : Scheduler.AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hn : Scheduler.next L g d e = none) :
    d.site = .clcLoad ∧ ∃ a bs, e.kind = .rd a bs ∧ responseOf bs = none := by
  obtain ⟨site, ap, cp, r, x⟩ := d
  cases site with
  | elect =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_elect_2)
    obtain ⟨_, _, _, rfl⟩ := continuing_elect_event rfl hf
    revert hn
    simp only [Scheduler.next]
    split_ifs <;> simp
  | ackWait =>
    obtain ⟨_, _, _, rfl⟩ := Scheduler.ackWait_event hpre hi rfl h hc hf
    revert hn
    simp only [Scheduler.next]
    split_ifs <;> simp
  | clcWait =>
    obtain ⟨_, _, _, rfl⟩ := Scheduler.clcWait_event hpre hi rfl h hc hf
    revert hn
    simp only [Scheduler.next]
    split_ifs <;> simp
  | clcLoad =>
    obtain ⟨a, bs, hk, -⟩ := Scheduler.clcLoad_read hpre rfl h hc hf
    refine ⟨rfl, a, bs, hk, ?_⟩
    simpa [Scheduler.next, hk] using hn
  | clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_clc_3)
    obtain ⟨_, _, rfl⟩ := clcQuery_event hf
    simp [Scheduler.next] at hn
  | clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard2.code_clc_4)
    obtain ⟨_, _, rfl⟩ := clcQuery_event hf
    simp [Scheduler.next] at hn
  | exit =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_exit_0)
    simp [Cert.Shard4.instr_exit_0, eventTmpl, Fires] at hf
  | _ =>
    revert hn
    simp only [Scheduler.next]
    try split_ifs
    all_goals simp

theorem Consumer.next_none (hpre : Pre P L mem0) {d : Consumer.D} {ins : Instr} {e : Event}
    (hi : Consumer.Inv d) (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hn : Consumer.next L g d e = none) :
    (d.site = .clcLoad ∧ ∃ a bs, e.kind = .rd a bs ∧ responseOf bs = none) ∨
      (d.site = .ldBase ∧ ∃ a bs f, e.kind = .rd a bs ∧ rebuild 3 bs = .error f) ∨
      ∃ j, d.site = .loadWait j := by
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site with
  | clcWait =>
    obtain ⟨k, sc, htm⟩ := Consumer.tmpl_clcWait hpre rfl hi hat hc
    rw [htm] at hf; obtain ⟨ok, rfl, -⟩ := hf
    simp [Consumer.next] at hn
  | accWait =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_mbarWait_22)
    rcases eventTmpl_opTmpl (A := Prod) (L := L) (g := g) (t := t)
        Cert.Shard4.instr_mbarWait_22.op with ⟨f, ht⟩ | ⟨m, p, k, acq, sc, ht⟩
    · rw [ht] at hf
      cases hf.2
    · rw [ht] at hf
      obtain ⟨ok, rfl, -⟩ := hf
      simp [Consumer.next] at hn
  | clcLoad =>
    obtain ⟨a, bs, hk, -⟩ := Consumer.clcLoad_read hpre rfl hat hc hf
    refine .inl ⟨rfl, a, bs, hk, ?_⟩
    simpa [Consumer.next, hk] using hn
  | clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_clc_7)
    obtain ⟨_, _, rfl⟩ := clcQuery_event hf
    simp [Consumer.next] at hn
  | clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_clc_8)
    obtain ⟨_, _, rfl⟩ := clcQuery_event hf
    simp [Consumer.next] at hn
  | load j =>
    change kernel.code[Ref.refPcs.consPc (.load j)]? = some ins at hc
    obtain ⟨ds, ta, -, hcl⟩ := Consumer.code_load_spec j
    rw [hcl] at hc
    cases hc
    obtain ⟨_, _, -, rfl, -⟩ := fires_tcLd (fun _ h => by cases h) hf rfl
    simp [Consumer.next] at hn
  | loadWait j => exact .inr (.inr ⟨j, rfl⟩)
  | ldBase =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_load_4)
    rcases eventTmpl_opTmpl (A := Prod) (L := L) (g := g) (t := t)
        Cert.Shard4.instr_load_4.op with ⟨f, ht⟩ | ht
    · rw [ht] at hf
      cases hf.2
    obtain ⟨a, _, ht, -⟩ := ht
    rw [ht] at hf
    obtain ⟨bs, _, rfl, -⟩ := hf
    refine .inr (.inl ⟨rfl, a, bs, ?_⟩)
    revert hn
    simp only [Consumer.next]
    cases hr : rebuild 3 bs with
    | ok v => simp
    | error f => exact fun _ => ⟨f, by simp⟩
  | exit =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_exit_0)
    simp [Cert.Shard4.instr_exit_0, eventTmpl, Fires] at hf
  | _ =>
    revert hn
    simp only [Consumer.next]
    try split_ifs
    all_goals simp

theorem Prologue.next_none {d : Prologue.D} {ins : Instr} {e : Event}
    (hat : (code L g).AtD (.inl d) t) (hc : kernel.code[Ref.refPcs.proPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.proPc d.site) (eventTmpl Prod L g t ins.op) e (some u))
    (hn : Prologue.next L g d e = none) : False := by
  obtain ⟨site, w⟩ := d
  cases site with
  | alloc =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0)
    obtain ⟨_, _, rfl, -⟩ := fires_tcAlloc hat.2.1 hf
    revert hn
    simp only [Prologue.next]
    split_ifs <;> simp
  | roleElect =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_elect_1)
    obtain ⟨_, _, _, rfl⟩ := continuing_elect_event rfl hf
    revert hn
    simp only [Prologue.next]
    split_ifs <;> simp
  | _ =>
    revert hn
    simp only [Prologue.next]
    try split_ifs
    all_goals (try split)
    all_goals (try split_ifs)
    all_goals simp

variable {X : Execution}
/-- A role at its read of the response buffer has just polled its response barrier
successfully. -/
theorem poll_before (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {r : Prologue.Role} (hk : k ≤ (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr r))) (h1 : r.clcStage = 1) :
    0 < k ∧ ∃ pc p acq sc, X.get (g, k - 1) =
      some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hrel : QueryRel L g r.clcStage r.resp ((X.tr g).take k) := queryInv hpre hg htr k _ hσ
  obtain ⟨pc, p, acq, sc, hl⟩ := hrel.1 h1
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hk] at hl
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hl
    · exact h
  refine ⟨hk0, pc, p, acq, sc, ?_⟩
  rw [List.getElem?_take_of_lt (by omega)] at hl
  exact hl

/-- **Where a followed thread's machine stops**: after a read of its CTA's response buffer whose
bytes are no response, after a read of the base word whose bytes do not rebuild to a value, or
after a Tensor Memory data event. -/
theorem stop_read_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} {d : ThreadD} (he : X.get (g, k) = some e)
    (hk : k + 1 < (X.tr g).length) (hσ : V5.Frame.stateAt (code L) X g k = some (some d))
    (hn : V5.Frame.stateAt (code L) X g (k + 1) = none) :
    (∃ a bs, e.kind = .rd a bs ∧ a.loc = ⟨.shared, g / L.block, L.sharedBase + 144⟩ ∧
        a.size = 16 ∧ responseOf bs = none ∧ 0 < k ∧ ∃ pc p acq sc, X.get (g, k - 1) =
          some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩) ∨
      (∃ a bs f, e.kind = .rd a bs ∧ a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∧
        a.size = 4 ∧ rebuild 3 bs = .error f) ∨
      isTcData e = true := by
  have hkl : k ≤ (X.tr g).length := by omega
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨u, rfl⟩ : ∃ u, o = some u := by
    cases o with
    | none =>
      obtain ⟨_, hr⟩ := hX.thr g hg
      exact (Nat.ne_of_lt hk (run_end_last hr he (fires_none_ends hfire))).elim
    | some u => exact ⟨u, rfl⟩
  have hnext : (code L g).next d e = none := by
    rw [V5.Frame.stateAt_succ he, hσ] at hn
    exact hn
  rcases d with p | (l | m | sd | cs)
  · exact (Prologue.next_none hat hc hfire hnext).elim
  · have hl : Loader.next L g l e = none := by
      simpa [code] using hnext
    obtain ⟨hs, a, bs, hk', hr⟩ := Loader.next_none hpre hat hc hfire hl
    obtain ⟨a', bs', hk'', hloc, hsz⟩ := Loader.clcLoad_read hpre hs hat hc hfire
    rw [hk'] at hk''
    cases hk''
    exact .inl ⟨a, bs, hk', hloc, hsz, hr, poll_before hpre hX hg hkl hσ
      (by simp [Prologue.Role.clcStage, Loader.D.clcStage, hs])⟩
  · have hl : Mma.next L g m e = none := by
      simpa [code] using hnext
    obtain ⟨hs, a, bs, hk', hr⟩ := Mma.next_none hpre hinv.1 hat hc hfire hl
    obtain ⟨a', bs', hk'', hloc, hsz⟩ := Mma.clcLoad_read hpre hs hat hc hfire
    rw [hk'] at hk''
    cases hk''
    exact .inl ⟨a, bs, hk', hloc, hsz, hr, poll_before hpre hX hg hkl hσ
      (by simp [Prologue.Role.clcStage, Mma.D.clcStage, hs])⟩
  · have hl : Scheduler.next L g sd e = none := by
      simpa [code] using hnext
    obtain ⟨hs, a, bs, hk', hr⟩ := Scheduler.next_none hpre hinv.1 hat hc hfire hl
    obtain ⟨a', bs', hk'', hloc, hsz⟩ := Scheduler.clcLoad_read hpre hs hat hc hfire
    rw [hk'] at hk''
    cases hk''
    exact .inl ⟨a, bs, hk', hloc, hsz, hr, poll_before hpre hX hg hkl hσ
      (by simp [Prologue.Role.clcStage, Scheduler.D.clcStage, hs])⟩
  · have hl : Consumer.next L g cs e = none := by
      simpa [code] using hnext
    rcases Consumer.next_none hpre hinv.1 hat hc hfire hl with
      ⟨hs, a, bs, hk', hr⟩ | ⟨hs, a, bs, f, hk', hr⟩ | ⟨j, hs⟩
    · obtain ⟨a', bs', hk'', hloc, hsz⟩ := Consumer.clcLoad_read hpre hs hat hc hfire
      rw [hk'] at hk''
      cases hk''
      exact .inl ⟨a, bs, hk', hloc, hsz, hr, poll_before hpre hX hg hkl hσ
        (by simp [Prologue.Role.clcStage, Consumer.D.clcStage, hs])⟩
    · obtain ⟨hloc, hsz⟩ := Consumer.ldBase_read hpre hs hat hc hfire a bs hk'
      exact .inr (.inl ⟨a, bs, f, hk', hloc, hsz, hr⟩)
    · refine .inr (.inr ?_)
      rw [Consumer.tmpl_loadWait j hpre hs hc] at hfire
      rw [hfire.1]
      rfl
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## TensorAligned -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Consumer
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The first coordinate of an origin read from a register holding a multiple of eight. -/
theorem origin_mod8 {v : Nat} (h8 : v % 8 = 0) {bits : BitVec 64}
    (hb : bits = truncBits 32 (BitVec.ofNat 64 v)) :
    ((BitVec.ofNat 32 bits.toNat).toInt) % 8 = 0 := by
  subst hb
  have h1 : (truncBits 32 (BitVec.ofNat 64 v)).toNat = v % 2 ^ 32 := by
    simp only [truncBits, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 32 ∣ 2 ^ 64)]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))
  rw [h1]
  unfold BitVec.toInt
  simp only [BitVec.toNat_ofNat]
  have h2 : v % 2 ^ 32 % 2 ^ 32 = v % 2 ^ 32 := Nat.mod_mod _ _
  rw [h2]
  split_ifs <;> omega

/-- **A slice's TMA store has an aligned box.** -/
theorem tma_aligned (hpre : Pre P L mem0) {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (code L g).AtD (.inr (.cons d)) t) (hinv : Inv d)
    (htid : tidOf L g < 256) (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {k : Fin 8} (hs : d.site = .tma k) :
    ∀ a s, e.kind = .tensorStore a s → TensorDescriptor.BoxAligned s.descriptor s.origin := by
  intro a s hk
  rw [tmpl_tma k hpre hinv htid hs hat hc] at hf
  obtain ⟨rfl, -⟩ := hf
  simp only [Kind.tensorStore.injEq] at hk
  obtain ⟨-, rfl⟩ := hk
  unfold TensorDescriptor.BoxAligned
  simp only [Fp16Gemm8192.mapD, Fp16Gemm8192.encodeTiled, TensorDescriptor.Format.bytes,
    List.getD, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some]
  have h8 := origin_mod8 (v := 256 * d.n + 32 * k.val) (by omega) rfl
  omega
end Consumer

namespace Loader
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t u : TState} {e : Event} {ins : Instr}
/-- **A load's box is aligned.** -/
theorem load_aligned (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} (hi : Inv d)
    (b : Fin 8) (j : Fin 3) (hs : d.site = .load b j) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e (some u)) :
    ∀ a sp, e.kind = .tensorIssue a sp →
      TensorDescriptor.BoxAligned sp.descriptor sp.origin := by
  intro a sp hk
  obtain ⟨M, base, cls, -, -, htm⟩ := load_tmpl hpre hg hi b j hs h hc
  rw [htm] at hf
  obtain ⟨rfl, -⟩ := hf
  simp only [Kind.tensorIssue.injEq] at hk
  obtain ⟨-, rfl⟩ := hk
  unfold TensorDescriptor.BoxAligned
  simp only [Fp16Gemm8192.mapA, Fp16Gemm8192.encodeTiled, TensorDescriptor.Format.bytes,
    List.getD, Fin.val_zero, List.getElem?_cons_zero, Option.getD_some]
  have h8 := Consumer.origin_mod8 (v := 64 * (d.q + b.val)) (by omega) rfl
  omega
end Loader

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **The boxes of the tensor loads are aligned.** -/
theorem tensor_aligned_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {d : ThreadD} {a : Nat} {sp : TensorCopy.Spec} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tensorIssue a sp) : TensorDescriptor.BoxAligned sp.descriptor sp.origin := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hop : tensorOp ins.op = true := by
    cases h : tensorOp ins.op
    · exact absurd hk (notTensor_of_tensorOp h hfire a sp)
    · rfl
  obtain ⟨l, b, j, rfl, hs⟩ := load_state (OpPcsFast.mem kernel_load_pcs hc hop)
  cases o with
  | none => exact absurd hk (fires_none_notTensor hfire a sp)
  | some u => exact Loader.load_aligned hpre hg hinv.1 b j hs hat hc hfire a sp hk

/-- **The TMA stores read their CTA's staging buffer, with aligned boxes.** -/
theorem store_box_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {d : ThreadD} {a : Nat} {sp : TensorStore.Spec} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tensorStore a sp) :
    sp.sharedBase.cta = g / L.block ∧ TensorDescriptor.BoxAligned sp.descriptor sp.origin := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨c, s, rfl, hs⟩ :=
    store_state (OpPcsFast.mem kernel_store_pcs hc (fires_tensorStore_op hfire hk))
  refine ⟨?_, Consumer.tma_aligned hpre hat hinv.1 hinv.2.1 hc hfire hs a sp hk⟩
  obtain ⟨-, -, hsh⟩ := Consumer.tma_event hpre hat hinv.2.1 hc hfire hs a sp hk
  rw [hsh]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## TensorBounds -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain TensorDescriptor
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
/-- The origin a two-coordinate tensor instruction records from 32-bit integer coordinates below
`2 ^ 31`. -/
theorem origin_b32 {x1 x2 : Nat} (h1 : x1 < 2 ^ 31) (h2 : x2 < 2 ^ 31) :
    (fun axis : Fin 2 => (BitVec.ofNat 32 ([truncBits 32 (BitVec.ofNat 64 x1),
      truncBits 32 (BitVec.ofNat 64 x2)].getD axis.val 0).toNat).toInt) = tensorOrigin x1 x2 := by
  have e : ∀ x : Nat, x < 2 ^ 31 →
      (BitVec.ofNat 32 (truncBits 32 (BitVec.ofNat 64 x)).toNat).toInt = x := by
    intro x hx
    have h64 : x < 18446744073709551616 := by omega
    have h32 : x < 4294967296 := by omega
    simp [truncBits, BitVec.toInt_eq_toNat_cond, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32]
    omega
  funext axis
  fin_cases axis
  · exact e x1 h1
  · exact e x2 h2

/-- Every slot of a tiled FP16 box of an 8192 x 8192 matrix whose origin leaves room for the box is
inside the matrix. -/
theorem tile_in_bounds {base bi bo ox oy : Nat} {sw : TensorSwizzle.Mode} {cls : AllocationClass}
    (hx : ox + bi ≤ 8192) (hy : oy + bo ≤ 8192) :
    ¬ TensorHasOob (encodeTiled .f16 base 8192 8192 16384 bi bo sw cls) (tensorOrigin ox oy)
      none := by
  rintro ⟨slot, hn⟩
  apply hn
  have hcolumn : slot.1.val < bi := by
    simpa [encodeTiled, TensorTile.count, TensorTile.step] using slot.1.isLt
  have hrow : slot.2.1.val < bo := by
    simpa [encodeTiled, TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step] using
      slot.2.1.isLt
  have hindex : TensorTransfer.index slot = (fun axis : Fin 2 =>
      if axis.val = 0 then slot.1.val else slot.2.1.val) := by
    funext axis
    fin_cases axis <;> rfl
  intro axis
  simp only [TensorTransfer.coord, hindex]
  fin_cases axis <;>
    simp [geometry, encodeTiled, TensorTile.coord, TensorTile.step, tensorOrigin]
  all_goals omega

namespace Loader
/-- **The loader's loads read their map's box inside the matrix.** -/
theorem load_bounds (hpre : Pre P L mem0) (hg : g < L.threads) {d : D} {ins : Instr} (b : Fin 8)
    (j : Fin 3) (hs : d.site = .load b j) (hi : Inv d) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.loaderPc d.site]? = some ins) {e : Event} {o : Option TState}
    (hf : Fires (Ref.refPcs.loaderPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {a : Nat} {sp : TensorCopy.Spec}
    (hk : e.kind = .tensorIssue a sp) : ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  obtain ⟨M, base, cls, -, -, htm⟩ := load_tmpl hpre hg hi b j hs h hc
  rw [htm] at hf
  obtain ⟨rfl, -⟩ := hf
  simp only [Kind.tensorIssue.injEq] at hk
  obtain ⟨-, rfl⟩ := hk
  dsimp only
  have hm := hi.m; have hn := hi.n; have hq := hi.q; have hq8 := hi.q8
  have hb8 := b.isLt; have hj3 := j.isLt
  have hr : g / L.block % 2 < 2 := Nat.mod_lt _ (by decide)
  have hrow : loadRow d.m d.n (g / L.block % 2) j.val + 128 ≤ 8192 := by
    unfold loadRow outputRow
    split_ifs <;> omega
  rw [origin_b32 (by omega) (by omega)]
  exact tile_in_bounds (by omega) hrow
end Loader

namespace Consumer
/-- **The epilogue's TMA stores write their map's box inside the matrix.** -/
theorem tma_bounds (hpre : Pre P L mem0) {d : D} {ins : Instr} (hi : Inv d) (htid : tidOf L g < 256)
    {k : Fin 8} (hs : d.site = .tma k) (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins) {e : Event} {o : Option TState}
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {a : Nat} {sp : TensorStore.Spec}
    (hk : e.kind = .tensorStore a sp) : ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  rw [tmpl_tma k hpre hi htid hs hat hc] at hf
  obtain ⟨rfl, -⟩ := hf
  simp only [Kind.tensorStore.injEq] at hk
  obtain ⟨-, rfl⟩ := hk
  dsimp only
  have hm := hi.m; have hn := hi.n; have hk8 := k.isLt
  have hw : tidOf L g / 32 / 4 < 2 := by omega
  have hr : g / L.block % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [origin_b32 (by omega) (by omega)]
  exact tile_in_bounds (by omega) (by omega)
end Consumer

variable {X : Execution}
/-- **A tensor load reads its map's box inside the matrix.** -/
theorem tensor_bounds_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {k : Nat} {e : Event} {d : ThreadD} {a : Nat} {sp : TensorCopy.Spec} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tensorIssue a sp) : ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hop : tensorOp ins.op = true := by
    cases h : tensorOp ins.op
    · exact absurd hk (notTensor_of_tensorOp h hfire a sp)
    · rfl
  obtain ⟨l, b, j, rfl, hs⟩ := load_state (OpPcsFast.mem kernel_load_pcs hc hop)
  exact Loader.load_bounds hpre hg b j hs hinv.1 hat hc hfire hk

/-- **A tensor store writes its map's box inside the matrix.** -/
theorem store_bounds_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {k : Nat} {e : Event} {d : ThreadD} {a : Nat} {sp : TensorStore.Spec} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tensorStore a sp) : ¬ TensorHasOob sp.descriptor sp.origin sp.rows := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨c, s, rfl, hs⟩ := store_state
    (OpPcsFast.mem kernel_store_pcs hc (fires_tensorStore_op hfire hk))
  exact Consumer.tma_bounds hpre hinv.1 hinv.2.1 hs hat hc hfire hk
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## BaseValue -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A prologue state of CTA thread 0 at its event 20 is its allocation, at event 21 its write. -/
theorem first_site {g k : Nat} {p : Prologue.D} (hf : Prologue.first L g = true)
    (hidx : k = Prologue.index L g p) (hw : p.w = Prologue.warpOf L g) :
    (k = 20 → p.site = .alloc) ∧ (k = 21 → p.site = .allocWrite) := by
  have hw0 := Prologue.warpOf_of_first hf
  obtain ⟨site, w⟩ := p
  simp only at hw ⊢
  cases site <;> simp only [Prologue.index, Prologue.fenceIdx, hf, hw, hw0, ↓reduceIte] at hidx
  all_goals constructor <;> intro h <;> first | rfl | omega

/-- **CTA thread 0's allocation request and address store.** -/
theorem first_alloc (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) (hf0 : g % L.block = 0) (hlen : 21 < (X.tr g).length) :
    ∃ col, X.get (g, 20) = some ⟨Ref.refPcs.proPc .alloc, .tc (.resource .two
        (some ⟨.shared, g / L.block, L.sharedBase⟩) (.alloc 512))⟩ ∧
      X.get (g, 21) = some ⟨Ref.refPcs.proPc .alloc, .wr
        ⟨⟨.shared, g / L.block, L.sharedBase⟩, 4, false, false, .cta, 0, false⟩
        (PTX.V5.Core.b32 col).toBytes⟩ ∧ col < 2 ^ 16 := by
  have hf : Prologue.first L g = true := (Prologue.first_iff L g).2 hf0
  have hl0 : laneOf L g = 0 := Prologue.laneOf_of_first hf
  have hci := Prologue.clusterIndex_first hf
  obtain ⟨p20, h20⟩ := Prologue.prologue_state hpre hX hg 20 (by omega) (by omega) (by omega)
  obtain ⟨hidx, hwp, -⟩ := (onPath_all hpre hX hg 20 (by omega)).1 p20 h20
  have hs20 := (first_site hf hidx (hwp (by omega))).1 rfl
  obtain ⟨e20, he20⟩ : ∃ e, (X.tr g)[20]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he20 h20 (.inl rfl)
  obtain ⟨s, w⟩ := p20
  simp only at hs20
  subst hs20
  obtain ⟨rfl, -⟩ := Prologue.event_alloc hpre rfl hat hc hfire
  -- the write at 21
  have h21 : V5.Frame.stateAt (code L) X g 21 = some (some (.inl ⟨.allocWrite, w⟩)) := by
    rw [stateAt_succ_inl he20 h20]
    simp [Prologue.next, hl0]
  obtain ⟨e21, he21⟩ : ∃ e, (X.tr g)[21]? = some e := ⟨_, List.getElem?_eq_getElem hlen⟩
  obtain ⟨t', ins', o', hat', -, hc', hfire'⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he21 h21 (.inl rfl)
  obtain ⟨col, hcol, rfl, -⟩ := Prologue.event_allocWrite hpre rfl hat' hc' hfire'
  exact ⟨col, he20, he21, hcol⟩

/-- **The base word is written before every role event.** A role event of a thread follows its
CTA thread 0's allocation request (event 20) and its store of the address (event 21). -/
theorem base_written_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    {ev : Event} {r : Prologue.Role} (hg : g < L.threads) (he : X.get (g, k) = some ev)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr r))) :
    ∃ pca pcw col, X.get (g / L.block * L.block, 20) = some ⟨pca, .tc (.resource .two
        (some ⟨.shared, g / L.block, L.sharedBase⟩) (.alloc 512))⟩ ∧
      X.get (g / L.block * L.block, 21) = some ⟨pcw, .wr
        ⟨⟨.shared, g / L.block, L.sharedBase⟩, 4, false, false, .cta, 0, false⟩
        (PTX.V5.Core.b32 col).toBytes⟩ ∧
      col < 2 ^ 16 ∧ baseCausality L X (g / L.block * L.block, 21) (g, k) := by
  have hblock : 0 < L.block := by rw [hpre.block]; norm_num
  have hg0 : g / L.block * L.block < L.threads := lt_of_le_of_lt (Nat.div_mul_le_self g L.block) hg
  have hf0 : g / L.block * L.block % L.block = 0 := Nat.mul_mod_left _ _
  have hc0 : g / L.block * L.block / L.block = g / L.block := Nat.mul_div_cancel _ hblock
  have hfirst : Prologue.first L (g / L.block * L.block) = true := (Prologue.first_iff L _).2 hf0
  have hcl : SameCluster L (g / L.block * L.block) g := ⟨hg0, hg, by rw [hc0]⟩
  have hj := Prologue.post_cluster hpre hX (len_of_get he).le hσ
  have hsync := clusterSync_of_post_event hX hblock hpre.oneDimLaunch.1
    (Prologue.cluster_before hpre hX)
    (Prologue.cluster_arrive hpre hX) (Prologue.cluster_wait hpre hX) hcl he hj (i := 21)
    (by rw [Prologue.clusterIndex_first hfirst]; omega)
  obtain ⟨-, i, j, -, hi, h21, -, -⟩ := id hsync
  obtain ⟨col, h20, h21', hcol⟩ :=
    first_alloc hpre hX hg0 hf0 (by simp only at hi h21; omega)
  rw [hc0] at h20 h21'
  exact ⟨_, _, col, h20, h21', hcol, .single (.inr (.inr (.inr (.inl hsync))))⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## TmemAt -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
/-- A thread's paired operations before one of its events count its state's. -/
theorem tmem_ops_at (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {d : ThreadD} (hk : k < (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) :
    tmemOps ((X.tr g).take k) = d.tmemOps (decide (g % L.block / 32 = 0)) ∧
      d.TmemWarp (decide (g % L.block / 32 = 0)) := by
  have hi := (clusterInv hpre hg (V5.Frame.trace (fun _ => sound hpre) hX hg) k _ hσ).2.2.2.2
  obtain ⟨o, hrun⟩ := hX.thr g hg
  exact ⟨hi.1 (run_noUb_take hrun k hk), hi.2⟩

/-- **A paired operation is warp 0's `n`-th, of its shape**, at every event. -/
theorem tmem_event_at (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k pc : Nat}
    {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request}
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst act)⟩) :
    g % L.block / 32 = 0 ∧ grp = .two ∧ pc = tmemPc (tmemOps ((X.tr g).take k)) ∧
      TmemShape (tmemOps ((X.tr g).take k)) act ∧
      ∃ d, V5.Frame.stateAt (code L) X g (k + 1) = some (some d) ∧
        TmemAfter (tmemOps ((X.tr g).take k)) d := by
  have hlen : k < (X.tr g).length := len_of_get he
  have he' : (X.tr g)[k]? = some ⟨pc, .tc (.resource grp dst act)⟩ := he
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨σ, hσ⟩ : ∃ σ, V5.Frame.stateAt (code L) X g k = some σ := by
    rcases htr.fired he with ⟨τ, -, ha, -⟩ | ⟨-, hub⟩
    · exact ⟨τ, ha⟩
    · obtain ⟨pc', f, h⟩ := hub
      cases h
  obtain ⟨d, rfl⟩ : ∃ d, σ = some d := by
    cases σ with
    | none => exact absurd hσ (tracked hpre hX g k hg)
    | some d => exact ⟨d, rfl⟩
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hsite := tmem_site hat hc hfire (e := ⟨pc, .tc (.resource grp dst act)⟩) rfl
  have hpc : pc = (code L g).pc d := by
    rcases fires_tmemTmpl (tmem_tmpl hat hsite hc) hfire with ⟨f, h⟩ | ⟨dst', act', h⟩ <;>
      simp only [Event.mk.injEq] at h <;> exact h.1
  obtain ⟨hops, hw⟩ := tmem_ops_at hpre hX hg hlen hσ
  rw [hops]
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  · change site = .alloc at hsite
    subst hsite
    have hw0 : w = 0 := hw (.inl rfl)
    have hW : w = g % L.block / 32 := prologue_w hpre hX hg hlen.le hσ (by simp)
    change kernel.code[Cert.Shard0.pc_tc_0]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0)
    obtain ⟨-, hgrp, n, hn, hact⟩ := fires_tcAlloc_resource hfire rfl
    rw [alloc_cols hat rfl] at hn
    obtain rfl := (Except.ok.inj hn).symm
    show g % L.block / 32 = 0 ∧ grp = .two ∧ pc = tmemPc 0 ∧ TmemShape 0 act ∧
      ∃ d, V5.Frame.stateAt (code L) X g (k + 1) = some (some d) ∧ TmemAfter 0 d
    subst hact
    refine ⟨by omega, hgrp, hpc, by rw [toNat_512]; rfl, ?_⟩
    rw [stateAt_succ_inl he' hσ]
    simp only [Prologue.next]
    split_ifs
    · refine ⟨_, rfl, ?_⟩
      exact ⟨_, rfl, .inl rfl⟩
    · refine ⟨_, rfl, ?_⟩
      exact ⟨_, rfl, .inr rfl⟩
  · exact hsite.elim
  · exact hsite.elim
  · exact hsite.elim
  · obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
    have hsucc : V5.Frame.stateAt (code L) X g (k + 1) =
      (Consumer.next L g ⟨site, m, n, m', n', cp, ap, resp, x,
        acc, base⟩ ⟨pc, .tc (.resource grp dst act)⟩).map (Option.map (.inr ∘ .cons)) := by
      rw [V5.Frame.stateAt_succ he', hσ]
      rfl
    rcases hsite with h | h <;> simp only at h <;> subst h
    · have hw0 : decide (g % L.block / 32 = 0) = true := hw (by simp)
      have h0 : g % L.block / 32 = 0 := by simpa using hw0
      rw [hw0]
      change kernel.code[Cert.Shard4.pc_tc_38]? = some ins at hc
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_38)
      obtain ⟨hgrp, -, hact⟩ := fires_tcRelinquish_resource hfire rfl
      show g % L.block / 32 = 0 ∧ grp = .two ∧ pc = tmemPc 1 ∧ TmemShape 1 act ∧
        ∃ d, V5.Frame.stateAt (code L) X g (k + 1) = some (some d) ∧ TmemAfter 1 d
      refine ⟨h0, hgrp, hpc, hact, ?_⟩
      rw [hsucc]
      exact ⟨_, rfl, _, rfl, rfl⟩
    · have hw0 : decide (g % L.block / 32 = 0) = true := hw (by simp)
      have h0 : g % L.block / 32 = 0 := by simpa using hw0
      rw [hw0]
      change kernel.code[Cert.Shard4.pc_tc_39]? = some ins at hc
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_39)
      obtain ⟨hgrp, -, n'', a, hn, hact⟩ := fires_tcDealloc_resource hfire rfl
      rw [dealloc_cols hat rfl] at hn
      obtain rfl := (Except.ok.inj hn).symm
      show g % L.block / 32 = 0 ∧ grp = .two ∧ pc = tmemPc 2 ∧ TmemShape 2 act ∧
        ∃ d, V5.Frame.stateAt (code L) X g (k + 1) = some (some d) ∧ TmemAfter 2 d
      refine ⟨h0, hgrp, hpc, ⟨a, by rw [hact, toNat_512]⟩, ?_⟩
      rw [hsucc]
      exact ⟨_, rfl, _, rfl, rfl⟩

/-- **A thread of warp 0 exits after its three operations**, at every exit. -/
theorem tmem_exit_at (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads)
    (h0 : g % L.block / 32 = 0) {k pc : Nat} (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    tmemOps ((X.tr g).take k) = 3 := by
  have hlen : k < (X.tr g).length := len_of_get he
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨d, hσ, -⟩ := exit_event_state' hpre hX hg he
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hp := ret_pc hc (fires_exit_op hfire rfl)
  obtain ⟨hops, -⟩ := tmem_ops_at hpre hX hg hlen hσ
  rw [hops]
  have hw0 : decide (g % L.block / 32 = 0) = true := by simpa using h0
  rw [hw0]
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  · change site.pc ∈ _ at hp
    exfalso
    cases site <;> (clear * - hp; revert hp; decide +revert)
  · have := role_warp hpre hX hg _ hlen.le _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · have := role_warp hpre hX hg _ hlen.le _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · have := role_warp hpre hX hg _ hlen.le _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
    change site.pc ∈ _ at hp
    cases site
    case exit => rfl
    all_goals (exfalso; clear * - hp; revert hp; decide +revert)

/-- **A deallocation frees the base its thread read** from its CTA's base word right before it: the
column the read's bytes hold, as a 32-bit integer. -/
theorem dealloc_base_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k pc : Nat} {grp : CtaGroup} {dst : Option Loc} {a n : Nat}
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩) :
    0 < k ∧ ∃ pcr ra bs, X.get (g, k - 1) = some ⟨pcr, .rd ra bs⟩ ∧
      ra.loc = ⟨.shared, g / L.block, L.sharedBase⟩ ∧ ra.size = 4 ∧
      ∀ col, bs = (PTX.V5.Core.b32 col).toBytes.map some → a = col % 2 ^ 32 := by
  have hlen : k < (X.tr g).length := len_of_get he
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨σ, hσ⟩ : ∃ σ, V5.Frame.stateAt (code L) X g k = some σ := by
    rcases htr.fired he with ⟨τ, -, ha, -⟩ | ⟨-, hub⟩
    · exact ⟨τ, ha⟩
    · obtain ⟨pc', f, h⟩ := hub
      cases h
  obtain ⟨d, rfl⟩ : ∃ d, σ = some d := by
    cases σ with
    | none => exact absurd hσ (tracked hpre hX g k hg)
    | some d => exact ⟨d, rfl⟩
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hsite := tmem_site hat hc hfire (e := ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩) rfl
  rcases d with p | (l | m | s | c)
  · exfalso
    change p.site = .alloc at hsite
    obtain ⟨site, w⟩ := p
    simp only at hsite
    subst hsite
    change kernel.code[Cert.Shard0.pc_tc_0]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0)
    exact absurd (fires_tcAlloc_resource hfire rfl).2.2 (by rintro ⟨n, -, h⟩; cases h)
  · exact hsite.elim
  · exact hsite.elim
  · exact hsite.elim
  · obtain ⟨site, mm, nn, m', n', cp, ap, resp, x, acc, base⟩ := c
    rcases hsite with hs | hs <;> simp only at hs <;> subst hs
    · exfalso
      change kernel.code[Cert.Shard4.pc_tc_38]? = some ins at hc
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_38)
      obtain ⟨-, -, h⟩ := fires_tcRelinquish_resource hfire rfl
      cases h
    · obtain ⟨hk0, pcr, ra, bs, hrd, hloc, hsz, hrb⟩ := dealloc_pred hpre hX hg hlen.le hσ rfl
      refine ⟨hk0, pcr, ra, bs, hrd, hloc, hsz, fun col hbs => ?_⟩
      rw [hbs, rebuild_b32] at hrb
      simp only [Except.ok.injEq] at hrb
      change kernel.code[Cert.Shard4.pc_tc_39]? = some ins at hc
      obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_39)
      have hr : t.regs 874 = some (PTX.V5.Core.b32 col) := by
        have hreg : Consumer.rBaseVal = 874 := by
          simp [Consumer.rBaseVal, Consumer.regAt, Consumer.memDstReg,
            Ref.refPcs, Cert.Shard4.code_load_4, Cert.Shard4.instr_load_4]
        rw [← hreg, hrb]
        exact hat.2.2.2.2.2.1
      have hr29 : t.regs 875 = some (PTX.V5.Core.b32 512) := by
        have hreg : Consumer.rDeallocCols = 875 := by
          simp [Consumer.rDeallocCols, Consumer.regAt, Consumer.tcDeallocColsReg,
            Consumer.opndReg, Ref.refPcs, Cert.Shard4.code_tc_39, Cert.Shard4.instr_tc_39]
        rw [← hreg]
        exact hat.2.2.2.2.2.2
      have hb : L.block % 32 = 0 := by rw [hpre.block]
      change Fires _ (eventTmpl Prod L g t (.tcDealloc .two (.reg 874) (.reg 875))) _ o at hfire
      have hcols := readBits_b32 (L := L) (g := g) hr29 (by decide)
      have haddr : readBits L g t 32 (.reg 874) =
          .ok (truncBits 32 (BitVec.ofNat 64 col)) := by
        simp [readBits, readReg, hr, PTX.V5.Core.b32, bind, Except.bind, pure, Except.pure]
      simp only [eventTmpl, tcTmpl, haddr, hcols, hb, bind, Except.bind, pure, Except.pure] at hfire
      rw [show (BitVec.ofNat 64 512).toNat = 512 by decide] at hfire
      simp [Tmem.validColumns, ofExec, Fires] at hfire
      obtain ⟨⟨-, -, -, rfl, -⟩, -⟩ := hfire
      simp [truncBits]
      omega
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## TcColl -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
/-- A warp-collective event is a Tensor Memory data event or a paired operation. -/
theorem isTcColl_cases {e : Event} (h : isTcColl e = true) :
    isTcData e = true ∨ isTmemOp e = true := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp [isTcColl] at h
  rename_i kd
  cases kd <;> simp_all [isTcData, isTmemOp]

/-- The counts at a consumer's state, from its run invariants. -/
theorem cons_counts (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {c : Consumer.D} (hk : k < (X.tr g).length)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c)))) :
    g % L.block / 32 < 8 ∧
      tmemOps ((X.tr g).take k) =
        ThreadD.tmemOps (decide (g % L.block / 32 = 0)) (.inr (.cons c)) ∧
      dataOps ((X.tr g).take k) =
        32 * arrivals (Consumer.accEmpty L g (Consumer.accIdx L g)) ((X.tr g).take k) + c.tcPos ∧
      respPolls L g ((X.tr g).take k) =
        arrivals (Consumer.accEmpty L g (Consumer.accIdx L g)) ((X.tr g).take k) +
          Consumer.tileOpen c ∧
      NcLast L g ((X.tr g).take k) ∧ (c.doomed → NcRead L g ((X.tr g).take k)) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hw := role_warp hpre hX hg k hk.le _ hσ
  simp only [roleWarp] at hw
  have hops := (tmem_ops_at hpre hX hg hk hσ).1
  have hI := consInv hpre hg htr k _ hσ
  have hT : Consumer.TcTile L g c ((X.tr g).take k) := hI.2.2.2.2.2.2.1
  have hP := (clcPoll_inv hpre hg htr k _ hσ).2.1
  have hR : Consumer.ReadInv L g c ((X.tr g).take k) := Consumer.readInv_of hpre hX hg hσ
  have hlast : NcLast L g ((X.tr g).take k) := by
    rintro j rr ⟨pc, p, acq, sc, pcr, src, bs, h1, h2, ⟨h3, h4⟩, h5⟩ hnc
    exact (hR.1.1 j pc p acq sc pcr src bs rr h1 h2 h3 h4 h5 hnc).1
  refine ⟨hw, hops, hT, hP, hlast, fun hd => ?_⟩
  obtain ⟨j, pc, p, acq, sc, pcr, src, bs, rr, h1, h2, h3, h4, h5, h6⟩ := hI.2.2.1 hd
  exact ⟨j, rr, ⟨pc, p, acq, sc, pcr, src, bs, h1, h2, ⟨h3, h4⟩, h5⟩,
    hlast j rr ⟨pc, p, acq, sc, pcr, src, bs, h1, h2, ⟨h3, h4⟩, h5⟩ h6, h6⟩

private theorem tc_ret_pcs :
    OpPcs kernel.code (fun op => match op with | .ret | .exit => true | _ => false)
      [Ref.refPcs.loaderPc .exit] = true :=
  OpPcsFast.opPcs (by decide +kernel)

/-- A state at an event of a thread. -/
theorem state_at (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads)
    {k : Nat} {e : Event} (he : X.get (g, k) = some e) (hne : ∀ pc f, e ≠ ⟨pc, .ub f⟩) :
    ∃ d, V5.Frame.stateAt (code L) X g k = some (some d) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨σ, hσ⟩ : ∃ σ, V5.Frame.stateAt (code L) X g k = some σ := by
    rcases htr.fired he with ⟨τ, -, ha, -⟩ | ⟨-, hub⟩
    · exact ⟨τ, ha⟩
    · obtain ⟨pc', f, h⟩ := hub
      exact absurd h (hne pc' f)
  cases σ with
  | none => exact absurd hσ (tracked hpre hX g k hg)
  | some d => exact ⟨d, hσ⟩

/-- **A collective event is at a position of its warp's sequence** that its count before it, with
the thread's response polls, determines. -/
theorem tc_coll_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k pc : Nat} {kd : TcKind} (he : X.get (g, k) = some ⟨pc, .tc kd⟩)
    (hcoll : isTcColl ⟨pc, .tc kd⟩ = true) :
    g % L.block / 32 < 8 ∧ ∃ p, pc = tcCollPc p ∧ TcCollKind L g p kd ∧
      TcCollAt L g p ((X.tr g).take k) := by
  have hlen : k < (X.tr g).length := len_of_get he
  have he' : (X.tr g)[k]? = some ⟨pc, .tc kd⟩ := he
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  obtain ⟨d, hσ⟩ := state_at hpre hX hg he (by intro _ _ h; cases h)
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hcount := tcColl_count ((X.tr g).take k)
  rcases isTcColl_cases hcoll with hd | htm
  · -- a data event: a consumer's load or its wait
    obtain ⟨c, rfl, hs⟩ := data_role hpre hX hg he hσ hd
    obtain ⟨hw, hops, hT, hP, hlast, -⟩ := cons_counts hpre hX hg hlen hσ
    change kernel.code[Ref.refPcs.consPc c.site]? = some ins at hc
    change Fires (Ref.refPcs.consPc c.site) (eventTmpl Prod L g t ins.op) _ o at hfire
    have hops' : tmemOps ((X.tr g).take k) = if g % L.block / 32 = 0 then 1 else 0 := by
      rw [hops]
      rcases hs with ⟨j, hj⟩ | ⟨j, hj⟩ <;> by_cases h0 : g % L.block / 32 = 0 <;>
        simp [ThreadD.tmemOps, hj, h0]
    have hR := hcount
    rw [hops'] at hR
    rcases hs with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨k', htm⟩ := Consumer.tmpl_load j hpre (by simp only [Consumer.tidOf]; omega)
        hj hat hc
      rw [htm] at hfire
      obtain ⟨vals, -, hev, -⟩ := hfire
      simp only [Event.mk.injEq, Kind.tc.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      have hpos : c.tcPos = 2 * j.val := by simp [Consumer.D.tcPos, hj]
      have hopen : Consumer.tileOpen c = 1 := by simp [Consumer.tileOpen, hj]
      have hj16 := j.isLt
      refine ⟨hw, 2 * j.val, ?_, ?_, ?_⟩
      · simp only [tcCollPc, show 2 * j.val < 32 by omega, ↓reduceIte, Nat.mul_mod_right,
          show 2 * j.val / 2 = j.val by omega, hj16, ↓reduceDIte, Fin.eta]
        rw [hj]; rfl
      · simp only [TcCollKind, show 2 * j.val < 32 by omega, ↓reduceIte, Nat.mul_mod_right,
          show 2 * j.val / 2 = j.val by omega]
        exact ⟨vals, rfl⟩
      · refine ⟨fun _ => ⟨by omega, by omega⟩, fun h => by omega, fun h => by omega,
          fun h => absurd h (by omega), fun _ => hlast⟩
    · rw [Consumer.tmpl_loadWait j hpre hj hc] at hfire
      obtain ⟨hev, -⟩ := hfire
      simp only [Event.mk.injEq, Kind.tc.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      have hpos : c.tcPos = 2 * j.val + 1 := by simp [Consumer.D.tcPos, hj]
      have hopen : Consumer.tileOpen c = 1 := by simp [Consumer.tileOpen, hj]
      have hj16 := j.isLt
      refine ⟨hw, 2 * j.val + 1, ?_, ?_, ?_⟩
      · simp only [tcCollPc, show 2 * j.val + 1 < 32 by omega, ↓reduceIte,
          show (2 * j.val + 1) % 2 = 1 by omega, show (2 * j.val + 1) / 2 = j.val by omega,
            Nat.one_ne_zero, hj16, ↓reduceDIte, Fin.eta]
        rw [hj]; rfl
      · simp only [TcCollKind, show 2 * j.val + 1 < 32 by omega, ↓reduceIte,
          show (2 * j.val + 1) % 2 = 1 by omega, Nat.one_ne_zero]
      · refine ⟨fun _ => ⟨by omega, by omega⟩, fun h => by omega, fun h => by omega,
          fun h => absurd h (by omega), fun _ => hlast⟩
  · -- a paired operation: warp 0's allocation, relinquishment or deallocation
    obtain ⟨grp, dst, act, rfl⟩ : ∃ grp dst act, kd = .resource grp dst act := by
      cases kd <;> simp_all [isTmemOp]
    obtain ⟨hw0, hgrp, hpc, hshape, -⟩ := tmem_event_at hpre hX hg he
    subst hgrp
    have hsite := tmem_site hat hc hfire htm
    obtain ⟨hops, hTW⟩ := tmem_ops_at hpre hX hg hlen hσ
    have hw0' : decide (g % L.block / 32 = 0) = true := by simpa using hw0
    rw [hw0'] at hops hTW
    rcases d with ⟨site, w⟩ | (l | m | sd | c)
    · change site = .alloc at hsite
      subst hsite
      have hdata : dataOps ((X.tr g).take k) = 0 :=
        (consInv hpre hg htr k _ hσ).2.2.2.1
      simp only [ThreadD.tmemOps] at hops
      rw [hops] at hpc hshape
      obtain ⟨hev, -⟩ := Prologue.event_alloc hpre rfl hat hc hfire
      simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hev
      obtain ⟨-, -, rfl, rfl⟩ := hev
      refine ⟨by omega, 32, by simpa [tcCollPc] using hpc, ?_, ?_⟩
      · simp only [TcCollKind, show ¬ (32 < 32) by omega, ↓reduceIte]
      · refine ⟨fun h => absurd h (by omega), fun _ => hw0, fun _ => by omega,
          fun h => absurd h (by omega), fun h => absurd rfl h⟩
    · exact hsite.elim
    · exact hsite.elim
    · exact hsite.elim
    · obtain ⟨hw, hops', hT, hP, hlast, hread⟩ := cons_counts hpre hX hg hlen hσ
      have hR := hcount
      rcases hsite with hs | hs
      · simp only [ThreadD.tmemOps, ↓reduceIte, hs] at hops
        rw [hops] at hpc hshape hR
        change kernel.code[Ref.refPcs.consPc c.site]? = some ins at hc
        change Fires (Ref.refPcs.consPc c.site) (eventTmpl Prod L g t ins.op) _ o at hfire
        rw [hs] at hc hfire
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_38)
        obtain ⟨-, rfl, -⟩ := fires_tcRelinquish_resource hfire rfl
        have hpos : c.tcPos = 0 := by simp [Consumer.D.tcPos, hs]
        have hopen : Consumer.tileOpen c = 0 := by simp [Consumer.tileOpen, hs]
        have hdoom : c.doomed := by simp [Consumer.D.doomed, hs]
        refine ⟨hw, 33, by simpa [tcCollPc] using hpc, ?_, ?_⟩
        · simp only [TcCollKind, show ¬ (33 < 32) by omega, ↓reduceIte]
          simp only [TmemShape] at hshape
          simp [hshape]
        · refine ⟨fun h => absurd h (by omega), fun _ => hw0, fun h => absurd h (by omega),
            fun _ => ⟨by omega, hread hdoom⟩, fun _ => hlast⟩
      · simp only [ThreadD.tmemOps, ↓reduceIte, hs] at hops
        rw [hops] at hpc hshape hR
        change kernel.code[Ref.refPcs.consPc c.site]? = some ins at hc
        change Fires (Ref.refPcs.consPc c.site) (eventTmpl Prod L g t ins.op) _ o at hfire
        rw [hs] at hc hfire
        obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_tc_39)
        obtain ⟨-, rfl, -⟩ := fires_tcDealloc_resource hfire rfl
        have hpos : c.tcPos = 0 := by simp [Consumer.D.tcPos, hs]
        have hopen : Consumer.tileOpen c = 0 := by simp [Consumer.tileOpen, hs]
        have hdoom : c.doomed := by simp [Consumer.D.doomed, hs]
        refine ⟨hw, 34, by simpa [tcCollPc] using hpc, ?_, ?_⟩
        · simp only [TcCollKind, show ¬ (34 < 32) by omega, ↓reduceIte]
          simp only [TmemShape] at hshape
          simpa using hshape
        · refine ⟨fun h => absurd h (by omega), fun _ => hw0, fun h => absurd h (by omega),
            fun _ => ⟨by omega, hread hdoom⟩, fun _ => hlast⟩

/-- **A consumer exits after all of its collective events**: every tile's, and warp 0's three
operations, its latest response read claiming no CTA. -/
theorem tc_exit_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) (hw : g % L.block / 32 < 8) {k pc : Nat}
    (he : X.get (g, k) = some ⟨pc, .exit⟩) : TcExitAt L g ((X.tr g).take k) := by
  have hlen : k < (X.tr g).length := len_of_get he
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨d, hσ, -⟩ := exit_event_state' hpre hX hg he
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hexit : ins.op = .ret ∨ ins.op = .exit := by
    have hcls := fires_eventClass hfire
    have hok : opEventClass ins.op = .exit := by
      cases hc' : opEventClass ins.op <;> simp [hc', EventInClass] at hcls ⊢
    cases hop : ins.op with
    | ret => exact .inl rfl
    | exit => exact .inr rfl
    | mem a => rw [hop] at hok; cases hk : a.kind <;> simp [opEventClass, hk] at hok
    | warp w => rw [hop] at hok; cases hk : w.kind with
      | vote m _ => cases m <;> simp [opEventClass, hk] at hok
      | _ => simp [opEventClass, hk] at hok
    | fence f => rw [hop] at hok; cases f <;> simp [opEventClass] at hok
    | _ => rw [hop] at hok; simp [opEventClass] at hok
  have hp : (code L g).pc d ∈ [Ref.refPcs.loaderPc .exit] :=
    OpPcs.mem tc_ret_pcs hc (by rcases hexit with h | h <;> simp [h])
  rcases d with ⟨site, w⟩ | (l | m | s | c)
  · change Ref.refPcs.proPc site ∈ [Ref.refPcs.loaderPc .exit] at hp
    exfalso
    cases site <;> (clear * - hp; revert hp; decide +revert)
  · have := role_warp hpre hX hg _ hlen.le _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · have := role_warp hpre hX hg _ hlen.le _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · have := role_warp hpre hX hg _ hlen.le _ hσ
    simp [roleWarp, Prologue.warpOf] at this
    omega
  · have hs : c.site = .exit := by
      obtain ⟨site, m, n, m', n', cp, ap, resp, x, acc, base⟩ := c
      change Ref.refPcs.consPc site ∈ [Ref.refPcs.loaderPc .exit] at hp
      cases site
      case exit => rfl
      all_goals (exfalso; clear * - hp; revert hp; decide +revert)
    obtain ⟨-, hops, hT, hP, -, hread⟩ := cons_counts hpre hX hg hlen hσ
    have hcount := tcColl_count ((X.tr g).take k)
    have hpos : c.tcPos = 0 := by simp [Consumer.D.tcPos, hs]
    have hopen : Consumer.tileOpen c = 0 := by simp [Consumer.tileOpen, hs]
    have hdoom : c.doomed := by simp [Consumer.D.doomed, hs]
    refine ⟨?_, hread hdoom⟩
    by_cases h0 : g % L.block / 32 = 0 <;> simp [ThreadD.tmemOps, hs, h0] at hops <;>
      simp only [h0, ↓reduceIte] <;> omega
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## TcSources -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {X : Execution}
/-- **A Tensor Memory load returns sixteen words.** -/
theorem ld_len_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k pc a : Nat} {vals : List Value}
    (he : X.get (g, k) = some ⟨pc, .tc (.ld a vals .s32x32b)⟩) : vals.length = 16 := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨d, hσ⟩ := state_at hpre hX hg he (by intro _ _ h; cases h)
  have hd : isTcData ⟨pc, .tc (.ld a vals .s32x32b)⟩ = true := rfl
  obtain ⟨c, rfl, hs⟩ := data_role hpre hX hg he hσ hd
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  change kernel.code[c.site.pc]? = some ins at hc
  change Fires c.site.pc (eventTmpl Prod L g t ins.op) _ o at hfire
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  rcases hs with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj] at hc hfire
    obtain ⟨ds, ta, hlen, hcl⟩ := Consumer.code_load_spec j
    obtain rfl := Option.some.inj (hc.symm.trans hcl)
    rcases o with _ | u
    · rw [eventTmpl_tcLd_noWait rfl] at hfire
      simp only [tcTmpl, Fires] at hfire
      revert hfire
      cases readBits L g t 32 (.reg ta) <;>
        simp [ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] <;> split_ifs <;> simp
    · obtain ⟨_, _, hvl, hev, -⟩ := fires_tcLd (fun _ h => by cases h) hfire rfl
      simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.ld.injEq] at hev
      obtain ⟨-, -, rfl, -⟩ := hev
      exact hvl.trans hlen
  · rw [hj] at hc hfire
    obtain rfl := Option.some.inj (hc.symm.trans (Consumer.code_wait j))
    simp only [eventTmpl, tcTmpl, hb, ↓reduceIte, Fires] at hfire
    cases hfire.1

/-- **Every Tensor Memory load is a `.32x32b` load**: the consumer's load instruction has the
default shape. -/
theorem ld_shape_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k pc a : Nat} {vals : List Value} {sh : TcShape}
    (he : X.get (g, k) = some ⟨pc, .tc (.ld a vals sh)⟩) : sh = .s32x32b := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨d, hσ⟩ := state_at hpre hX hg he (by intro _ _ h; cases h)
  have hd : isTcData ⟨pc, .tc (.ld a vals sh)⟩ = true := rfl
  obtain ⟨c, rfl, hs⟩ := data_role hpre hX hg he hσ hd
  obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  change kernel.code[c.site.pc]? = some ins at hc
  change Fires c.site.pc (eventTmpl Prod L g t ins.op) _ o at hfire
  have hb : L.block % 32 = 0 := by rw [hpre.block]
  rcases hs with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj] at hc hfire
    obtain ⟨ds, ta, -, hcl⟩ := Consumer.code_load_spec j
    obtain rfl := Option.some.inj (hc.symm.trans hcl)
    obtain ⟨_, _, he'⟩ := fires_tcLd_data hfire hd
    simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.ld.injEq] at he'
    exact he'.2.2.2
  · rw [hj] at hc hfire
    obtain rfl := Option.some.inj (hc.symm.trans (Consumer.code_wait j))
    simp only [eventTmpl, tcTmpl, hb, ↓reduceIte, Fires] at hfire
    cases hfire.1

/-- **An accumulator commit follows an MMA of its thread.** -/
theorem acc_commit_mma_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} {d : ThreadD} {sp : TcCommit.Spec}
    (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tc (.commit sp))
    (hm : sp.mbar = Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, true⟩) :
    ∃ k' pc dst sp' acc mask, k' < k ∧
      X.get (g, k') = some ⟨pc, .tc (.mma dst sp' acc mask)⟩ := by
  obtain ⟨m, rfl, -, hsite⟩ := commit_spec_fact hpre hX hg he hσ hk
  have hmacc : m.site = .accCommit := by
    rcases hsite with ⟨s, -, rfl⟩ | ⟨hs, -⟩
    · simp only [Bar.loc, Bar.off, Loc.mk.injEq, true_and] at hm
      omega
    · exact hs
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨hrank, hcond⟩ := mma_counts hpre hg htr (k := k) hσ
  rw [hmacc] at hcond
  have h0 := hrank 0
  have hpos : 0 < ((X.tr g).take k).countP
    (commitsTo (inputEmpty L (g / L.block) ((0 : Fin 4) : Nat))) := by
    rw [h0]; omega
  obtain ⟨ec, hmem, hec⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hmem
  rw [List.length_take] at hi
  have hik : i < k := by omega
  have hgi' : X.get (g, i) = some ec := by
    show (X.tr g)[i]? = some ec
    rw [← hgi, List.getElem?_eq_getElem (by omega), List.getElem_take]
  obtain ⟨di, hσi⟩ := state_at hpre hX hg hgi' (by
    intro pc f h; subst h; simp [commitsTo] at hec)
  obtain ⟨spc, hkc⟩ : ∃ spc, ec.kind = .tc (.commit spc) := by
    obtain ⟨pc, kd⟩ := ec
    unfold commitsTo at hec
    split at hec
    · exact ⟨_, by assumption⟩
    · cases hec
  have hmc : spc.mbar = emptyAt L g 0 := by
    rw [commitsTo_of_kind hkc] at hec
    have := of_decide_eq_true hec
    rw [this, ← inputEmpty_emptyAt]
  obtain ⟨mi, rfl, -⟩ := commit_spec_fact hpre hX hg hgi' hσi hkc
  obtain ⟨h4, hb⟩ := mma_batch_fact hpre hX hg hgi' hσi hkc hmc
  obtain ⟨pc, dst, acc, mask, hget, -⟩ := hb 0
  exact ⟨i - 4 + 0, pc, dst, _, acc, mask, by omega, hget⟩
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## TmemAccess -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **The allocation before the roles.** Thread 0 of a CTA of a role event's cluster allocates at
its event 20, has events past it, and the allocation happens before the role event. -/
theorem alloc_before_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {h j T : Nat} {ev : Event} {r : Prologue.Role} (he : X.get (h, j) = some ev)
    (hr : V5.Frame.stateAt (code L) X h j = some (some (.inr r))) (hT : T < L.grid)
    (hcl : L.clusterOfCta T = L.clusterOfCta (h / L.block)) :
    (∃ pc grp dst n, X.get (T * L.block, 20) =
      some ⟨pc, .tc (.resource grp dst (.alloc n))⟩) ∧
    21 < (X.tr (T * L.block)).length ∧ baseCausality L X (T * L.block, 20) (h, j) := by
  have hblock : 0 < L.block := by rw [hpre.block]; norm_num
  have hg0 : T * L.block < L.threads := by
    change _ < L.grid * L.block
    exact Nat.mul_lt_mul_of_pos_right hT hblock
  have hh : h < L.threads := V5.Frame.lt_of_get hX he
  have hf0 : Prologue.first L (T * L.block) = true :=
    (Prologue.first_iff L _).2 (Nat.mul_mod_left _ _)
  have hdiv : T * L.block / L.block = T := Nat.mul_div_cancel _ hblock
  have hscl : SameCluster L (T * L.block) h := ⟨hg0, hh, by rw [hdiv]; exact hcl⟩
  have hj := Prologue.post_cluster hpre hX (len_of_get he).le hr
  have hsync := clusterSync_of_post_event hX hblock hpre.oneDimLaunch.1
    (Prologue.cluster_before hpre hX)
    (Prologue.cluster_arrive hpre hX) (Prologue.cluster_wait hpre hX) hscl he hj
    (i := 20) (by rw [Prologue.clusterIndex_first hf0]; omega)
  have hlen : 21 < (X.tr (T * L.block)).length := by
    obtain ⟨-, i, -, -, hi, h20, -⟩ := hsync
    simp only at hi h20
    omega
  refine ⟨?_, hlen, .single (.inr (.inr (.inr (.inl hsync))))⟩
  -- the state at event 20 is the allocation, which continues to a prologue state
  obtain ⟨p, hp⟩ := Prologue.prologue_state hpre hX hg0 20 (by norm_num)
    (by rw [Prologue.clusterIndex_first hf0]; norm_num) (by omega)
  obtain ⟨p', hp'⟩ := Prologue.prologue_state hpre hX hg0 21 (by norm_num)
    (by rw [Prologue.clusterIndex_first hf0]; norm_num) (by omega)
  have hidx := (stateAt_prologue hpre hX hg0 (by omega) hp).1
  obtain ⟨e, he20⟩ : ∃ e, (X.tr (T * L.block))[20]? = some e :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hs := stateAt_succ_inl he20 hp
  rw [hp'] at hs
  obtain ⟨s, w⟩ := p
  have hsite : s = .alloc := by
    cases s with
    | alloc => rfl
    | init i => simp only [Prologue.index] at hidx; have := i.isLt; omega
    | _ => simp only [Prologue.index, hf0, Prologue.fenceIdx, ↓reduceIte] at hidx
           (try split_ifs at hidx) <;> omega
  subst hsite
  obtain ⟨epc, ek⟩ := e
  simp only [Prologue.next] at hs
  split at hs
  · exact ⟨epc, _, _, _, by simp only at *; exact he20⟩
  · simp at hs

/-- **A deallocation is made past the thread's exit wait.** -/
theorem dealloc_waited_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k pc : Nat} {grp : CtaGroup} {dst : Option Loc} {a n : Nat} (hg : g < L.threads)
    (he : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩) :
    ExitWaited ((X.tr g).take k) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨d, hσ⟩ := state_at hpre hX hg he (by intro _ _ h; cases h)
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hsite := tmem_site hat hc hfire rfl
  have hI := clusterInv hpre hg htr k _ hσ
  refine hI.2.1 ?_
  rcases d with ⟨site, w⟩ | (l | m | sd | c)
  · exfalso
    change site = .alloc at hsite
    subst hsite
    change kernel.code[Cert.Shard0.pc_tc_0]? = some ins at hc
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard0.code_tc_0)
    obtain ⟨-, -, n', -, hact⟩ := fires_tcAlloc_resource hfire rfl
    cases hact
  · exact hsite.elim
  · exact hsite.elim
  · exact hsite.elim
  · change c.site = .relinquish ∨ c.site = .dealloc at hsite
    change c.site = .relinquish ∨ c.site = .ldBase ∨ c.site = .dealloc ∨ c.site = .exit
    rcases hsite with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))

/-- **A Tensor Memory data event is a consumer's in its task loop**, and a load returns sixteen
words. -/
theorem data_loop_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hd : isTcData e = true) :
    ∃ c, V5.Frame.stateAt (code L) X g k = some (some (.inr (.cons c))) ∧ Consumer.exitOff c =
      none ∧
      ∀ pc a vals, e = ⟨pc, .tc (.ld a vals .s32x32b)⟩ → vals.length = 16 := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨d, hσ⟩ := state_at hpre hX hg he (by intro _ _ h; subst h; simp [isTcData] at hd)
  obtain ⟨c, rfl, hs⟩ := data_role hpre hX hg he hσ hd
  refine ⟨c, hσ, ?_, fun pc a vals hev => ?_⟩
  · rcases hs with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp [Consumer.exitOff, hj]
  · subst hev
    obtain ⟨t, ins, o, -, -, hc, hfire⟩ :=
      V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
    change kernel.code[c.site.pc]? = some ins at hc
    change Fires c.site.pc (eventTmpl Prod L g t ins.op) _ o at hfire
    have hb : L.block % 32 = 0 := by rw [hpre.block]
    rcases hs with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [hj] at hc hfire
      obtain ⟨ds, ta, hlen_ds, hcl⟩ := Consumer.code_load_spec j
      obtain rfl := Option.some.inj (hc.symm.trans hcl)
      rcases o with _ | u
      · rw [eventTmpl_tcLd_noWait (by v5_hooks_off)] at hfire
        simp only [tcTmpl, Fires] at hfire
        revert hfire
        cases readBits L g t 32 (.reg ta) <;>
          simp [ofExec, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw] <;> split_ifs <;> simp
      · obtain ⟨a', vals', hlen, hev, -⟩ := fires_tcLd (fun _ h => by cases h) hfire rfl
        simp only [Event.mk.injEq, Kind.tc.injEq, TcKind.ld.injEq] at hev
        obtain ⟨-, -, rfl, -⟩ := hev
        rw [hlen, hlen_ds]
    · rw [hj] at hc hfire
      obtain rfl := Option.some.inj (hc.symm.trans (Consumer.code_wait j))
      simp only [eventTmpl, tcTmpl, hb, ↓reduceIte, Fires] at hfire
      cases hfire.1

/-- **An MMA's batch is below the thread's response polls.** Its accumulator commits before it are
fewer than its successful response polls, and a successful response poll that is not its latest
is followed by a read of a response that claims a CTA. -/
theorem mma_tile_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {d : ThreadD} {dst : Nat} {sp : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hg : g < L.threads) (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some d)) (hk : e.kind = .tc (.mma dst sp acc
      mask)) :
    ((X.tr g).take k).countP
        (commitsTo (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, true⟩)) <
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) ∧
    ∀ j pc p acq sc, X.get (g, j) =
        some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ →
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take j) + 1 <
        okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) →
      ∃ pcr, ∃ a : Acc, ∃ bs rr, X.get (g, j + 1) = some ⟨pcr, .rd a bs⟩ ∧
        a.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
            false⟩ ∧
        responseOf bs = some rr ∧ Loader.claims rr := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨m, s, j, rfl, hs, -, -, -⟩ := mma_issue_fact hpre hX hg he hσ hk
  have hk' : k ≤ (X.tr g).length := (len_of_get he).le
  have hrw := role_warp hpre hX hg k hk' _ hσ
  simp only [roleWarp] at hrw
  have c : Mma.Counts L g m ((X.tr g).take k) := threadCounts_run hpre hg htr k _ hσ
  refine ⟨?_, mma_reads_claim hpre hX hg hσ⟩
  · have hacc := c.accRound
    have ht := c.task
    have hcd := c.cond
    simp only [Mma.taskPos, Mma.taskStarted, hs] at ht
    simp only [MmaCond, hs] at hcd
    simp only [hs, show Mma.Site.mma s j ≠ Mma.Site.accCommit from by simp, ↓reduceIte,
      add_zero] at hacc
    rw [hrw.1] at hacc
    change _ < okPolls (Mma.respBar L g) _
    change _ = mcount L g _ / 128 at hacc
    rw [show Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, true⟩ =
      Mma.accBar L g (g % L.block / 32 % 2) true from rfl, hacc]
    have h128 : (m.q + s.val) < 128 := by
      have := Nat.mod_lt (mcount L g ((X.tr g).take k)) (show 0 < 128 by decide)
      omega
    have hlt : mcount L g ((X.tr g).take k) < 128 * okPolls (Mma.respBar L g) ((X.tr g).take k) :=
      by
      omega
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [Nat.mul_comm]; exact hlt)
end
end PTX.Kernels.Fp16Gemm8192.Proof
