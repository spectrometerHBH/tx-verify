-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Flow.StoreBytes
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerOutEvents
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Epilogue

public section

/-! # The bytes of a consumer's staging stores

Element `el` of chunk `i` of slice `k`'s stores writes the packed register holding the halves of the
accumulator values `32 k + 8 i + 2 el` (low half) and `32 k + 8 i + 2 el + 1` (high half)
(`store_bytes`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.Flow

noncomputable section

namespace Consumer

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-- **A staging store writes its packed halves.** -/
theorem store_bytes {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : (code L g).AtD (.inr (.cons d)) t) (htid : tidOf L g < 256) (hpre : Pre P L mem0)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) {k : Fin 8} {i el : Fin 4}
    (hs : d.site = .store k i el) :
    ∀ a bs, e.kind = .wr a bs → bs = (storeWord d.acc k i el).toBytes := by
  intro a bs hk
  rw [tmpl_store k i el hpre htid hs hat hc] at hf
  obtain ⟨rfl, -⟩ := hf
  cases hk
  rfl

end Consumer

end

end PTX.Kernels.Fp16Gemm8192.Proof
