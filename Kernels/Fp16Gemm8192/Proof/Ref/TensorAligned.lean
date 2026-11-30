-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerOutFacts
import Kernels.Fp16Gemm8192.Proof.Ref.GlobalWrites
import Kernels.Fp16Gemm8192.Proof.Ref.InputIssues
import Kernels.Fp16Gemm8192.Proof.Ref.InputOps
import Kernels.Fp16Gemm8192.Proof.Ref.RingUsers
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Epilogue
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst

public section

/-! # The boxes of the kernel's tensor copies are aligned

A slice's TMA store starts its box at the slice's column `256 n + 32 k`, and the loader's load of
block `b` at the K coordinate `64 (q + b)`, so the box's first coordinate, in bytes, is a multiple
of sixteen (`Consumer.tma_aligned`, `Loader.load_aligned`). -/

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
    (he : X.get (g, k) = some e) (hσ : Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tensorIssue a sp) : TensorDescriptor.BoxAligned sp.descriptor sp.origin := by
  have htr := Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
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
    (he : X.get (g, k) = some e) (hσ : Frame.stateAt (code L) X g k = some (some d))
    (hk : e.kind = .tensorStore a sp) :
    sp.sharedBase.cta = g / L.block ∧ TensorDescriptor.BoxAligned sp.descriptor sp.origin := by
  have htr := Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  obtain ⟨c, s, rfl, hs⟩ :=
    store_state (OpPcsFast.mem kernel_store_pcs hc (fires_tensorStore_op hfire hk))
  refine ⟨?_, Consumer.tma_aligned hpre hat hinv.1 hinv.2.1 hc hfire hs a sp hk⟩
  obtain ⟨-, -, hsh⟩ := Consumer.tma_event hpre hat hinv.2.1 hc hfire hs a sp hk
  rw [hsh]

end
end PTX.Kernels.Fp16Gemm8192.Proof
