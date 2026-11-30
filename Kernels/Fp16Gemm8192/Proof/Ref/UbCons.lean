-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.ClcQuery
import Kernels.Fp16Gemm8192.Proof.Ref.UbLoader
public import Kernels.Fp16Gemm8192.Proof.Ref.ClcCount
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerAcc
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerOut
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerOutEvents
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Load
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Epilogue
import Kernels.Fp16Gemm8192.Proof.Ref.RingUsers
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst

public section

/-! # The consumer's sites are not undefined behaviour

At every site of a consumer thread, the instruction's event is not undefined behaviour
(`Consumer.tmpl_ok`): the Tensor Memory loads address the warp's lanes of its accumulator, the
staging stores write packed halves at aligned staging addresses, the TMA stores read a 128-aligned
staging buffer through the output map at nonnegative coordinates, the base word is an aligned
word, the deallocation frees the 512 columns at the base the thread read, and the queries hold a
response, a cancelling one for the first-CTA query (`Consumer.Held`). -/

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
