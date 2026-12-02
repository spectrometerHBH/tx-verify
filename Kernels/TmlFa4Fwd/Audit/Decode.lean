-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Audit.DecodePrepared
public import Kernels.TmlFa4Fwd.Audit.DecodeCode0
public import Kernels.TmlFa4Fwd.Audit.DecodeCode1
public import Kernels.TmlFa4Fwd.Audit.DecodeCode2
public import Kernels.TmlFa4Fwd.Audit.DecodeCode3
public import Kernels.TmlFa4Fwd.Audit.DecodeCode4
public import Kernels.TmlFa4Fwd.Audit.DecodeCode5

public section

/-! The frozen PTX decodes to the exact 9,206-instruction program `Decoded.kernel`.
The audit checks scope resolution and instruction decoding in slices, then composes the
equalities for the original Core decoder. -/

namespace PTX.Kernels.TmlFa4Fwd.DecodeAudit
open PTX PTX.Decode

set_option maxRecDepth 100000

/-- Decoding a concatenation decodes the first part and then the second part, whose first
instruction has the index after the first part. -/
private theorem code_append_ok {env : Env} {pc : Nat} {xs ys : List SourceInstr} {r s : List Instr}
    (h1 : code env pc xs = .ok r) (h2 : code env (pc + xs.length) ys = .ok s) :
    code env pc (xs ++ ys) = .ok (r ++ s) := by
  simp only [code, List.zipIdx_append, List.mapM_append] at h1 h2 ⊢
  rw [h1, h2]
  rfl

/-- One chunk step: the slice of `n` instructions from index `a` and the rest from `a + n`
decode to the matching slices of `R`, so the rest from `a` decodes to the rest of `R`. -/
private theorem code_chunk {env : Env} {l : List SourceInstr} {R : List Instr} {a n : Nat}
    (h1 : code env a ((l.drop a).take n) = .ok ((R.drop a).take n))
    (h2 : code env (a + n) (l.drop (a + n)) = .ok (R.drop (a + n))) :
    code env a (l.drop a) = .ok (R.drop a) := by
  rw [← List.take_append_drop n (l.drop a), ← List.take_append_drop n (R.drop a)]
  apply code_append_ok h1
  by_cases hn : n ≤ (l.drop a).length
  · have hl : ((l.drop a).take n).length = n := by
      simp only [List.length_drop] at hn; simp only [List.length_take, List.length_drop]; omega
    rw [hl, List.drop_drop, List.drop_drop]
    exact h2
  · have hd : l.drop (a + n) = [] := List.drop_eq_nil_iff.mpr (by simp at hn; omega)
    have hd' : (l.drop a).drop n = [] := by rw [List.drop_drop]; exact hd
    rw [hd] at h2
    have hR : R.drop (a + n) = [] := by
      simp only [code, List.zipIdx_nil, List.mapM_nil] at h2
      exact (Except.ok.inj h2).symm
    rw [hd', List.drop_drop, hR]
    rfl


theorem code_eq : code env 0 instrs = .ok Decoded.kernel.code := by
  simpa only [List.drop_zero] using
    (code_chunk code_0
    (code_chunk code_1
    (code_chunk code_2
    (code_chunk code_3
    (code_chunk code_4
    (code_chunk code_5
    (code_chunk code_6
    (code_chunk code_7
    (code_chunk code_8
    (code_chunk code_9
    (code_chunk code_10
    (code_chunk code_11
    (code_chunk code_12
    (code_chunk code_13
    (code_chunk code_14
    (code_chunk code_15
    (code_chunk code_16
    (code_chunk code_17
    (code_chunk code_18
    (code_chunk code_19
    (code_chunk code_20
    (code_chunk code_21
    (code_chunk code_22
    (code_chunk code_23
    (code_chunk code_24
    (code_chunk code_25
    (code_chunk code_26
    (code_chunk code_27
    (code_chunk code_28
    (code_chunk code_29
    (code_chunk code_30
    (code_chunk code_31
    (code_chunk code_32
    (code_chunk code_33
    (code_chunk code_34
      code_35)))))))))))))))))))))))))))))))))))

private theorem decode_prepared {globals : List (List String)} {f : Syntax.Function}
    {e : Env} {i : List SourceInstr} {k : Kernel}
    (hp : prepare globals f = .ok ⟨e, i, { k with code := [] }⟩)
    (hc : code e 0 i = .ok k.code) :
    kernelIn globals f = .ok k := by
  cases k
  simp only [kernelIn, hp, bind, Except.bind, hc, pure, Except.pure]

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

namespace PTX.Kernels.TmlFa4Fwd
open PTX PTX.Decode DecodeAudit

set_option linter.style.longLine false

theorem decode_eq : Decode.kernelIn Generated.TmlFa4Fwd.module.globals
    Generated.TmlFa4Fwd.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16o1i64div8_0 =
    .ok Decoded.kernel :=
  decode_prepared prepare_eq code_eq

end PTX.Kernels.TmlFa4Fwd
