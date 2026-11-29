-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Code0
import Kernels.FlashAttn4Fwd.Proof.Cert.Code1
import Kernels.FlashAttn4Fwd.Proof.Cert.Code2
import Kernels.FlashAttn4Fwd.Proof.Cert.Code3
import Kernels.FlashAttn4Fwd.Proof.Cert.Code4
import Kernels.FlashAttn4Fwd.Proof.Cert.Code5
import Kernels.FlashAttn4Fwd.Proof.Cert.Code6
import Kernels.FlashAttn4Fwd.Proof.Cert.Code7
import Kernels.FlashAttn4Fwd.Proof.Cert.Code8
import Kernels.FlashAttn4Fwd.Proof.Cert.Code9
public import Kernels.FlashAttn4Fwd.Proof.Ref.CorrectionStepEntryF

public section

/-! # Stage 0's staging addresses (chunks 1 to 4)

The swizzled address of chunk `c` of the thread's row: the address of chunk `c - 2^k`
(bit `k` of `c` the highest set) plus the selected `±16 · 2^k` (`stage_flip`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

private theorem entry_s0a_s0 (hpre : Pre P L mem0) (aw : Value) (a : ℝ) (o : List Value) :
    Seg kernel asms L g 1 3823
      (factsX L g 3823 (dS aw a o)
        [(2721, b32 (trips L)), (2723, b32 0), (2727, b32 (selN (bit2 L g) 64 4294967232)),
          (2729, b32 (selN (bit1 L g) 32 4294967264)),
          (2731, b32 (selN (bit0 L g) 4294967280 16))]) 3824
      (factsX L g 3824 (dS aw a o)
        [(2721, b32 (trips L)), (2723, b32 0), (2727, b32 (selN (bit2 L g) 64 4294967232)),
          (2729, b32 (selN (bit1 L g) 32 4294967264)),
          (2731, b32 (selN (bit0 L g) 4294967280 16))]) := by
  intro t h
  stage_facts hpre L g 0
  corr_segx h hpre [selN]

private theorem entry_s0a_s1 (hpre : Pre P L mem0) (aw : Value) (a : ℝ) (o : List Value) :
    Seg kernel asms L g 1 3824
      (factsX L g 3824 (dS aw a o)
        [(2721, b32 (trips L)), (2723, b32 0), (2727, b32 (selN (bit2 L g) 64 4294967232)),
          (2729, b32 (selN (bit1 L g) 32 4294967264)),
          (2731, b32 (selN (bit0 L g) 4294967280 16))]) 3825
      (factsX L g 3825 (dS aw a o)
        [(2721, b32 (trips L)), (2723, b32 0), (2727, b32 (selN (bit2 L g) 64 4294967232)),
          (2729, b32 (selN (bit1 L g) 32 4294967264)),
          (2731, b32 (selN (bit0 L g) 4294967280 16))]) := by
  intro t h
  stage_facts hpre L g 0
  corr_segx h hpre [selN]

private theorem entry_s0a_s2 (hpre : Pre P L mem0) (aw : Value) (a : ℝ) (o : List Value) :
    Seg kernel asms L g 1 3825
      (factsX L g 3825 (dS aw a o)
        [(2721, b32 (trips L)), (2723, b32 0), (2727, b32 (selN (bit2 L g) 64 4294967232)),
          (2729, b32 (selN (bit1 L g) 32 4294967264)),
          (2731, b32 (selN (bit0 L g) 4294967280 16))]) 3826
      (factsX L g 3826 (dS aw a o)
        [(2721, b32 (trips L)), (2723, b32 0), (2727, b32 (selN (bit2 L g) 64 4294967232)),
          (2729, b32 (selN (bit1 L g) 32 4294967264)),
          (2731, b32 (selN (bit0 L g) 4294967280 16))]) := by
  intro t h
  stage_facts hpre L g 0
  corr_segx h hpre [selN]

private theorem entry_s0a_s3 (hpre : Pre P L mem0) (aw : Value) (a : ℝ) (o : List Value) :
    Seg kernel asms L g 1 3826
      (factsX L g 3826 (dS aw a o)
        [(2721, b32 (trips L)), (2723, b32 0), (2727, b32 (selN (bit2 L g) 64 4294967232)),
          (2729, b32 (selN (bit1 L g) 32 4294967264)),
          (2731, b32 (selN (bit0 L g) 4294967280 16))]) 3827
      (factsX L g 3827 (dS aw a o)
        [(2721, b32 (trips L)), (2723, b32 0), (2727, b32 (selN (bit2 L g) 64 4294967232)),
          (2729, b32 (selN (bit1 L g) 32 4294967264)),
          (2731, b32 (selN (bit0 L g) 4294967280 16))]) := by
  intro t h
  stage_facts hpre L g 0
  corr_segx h hpre [selN]

theorem entry_s0a (hpre : Pre P L mem0) (aw : Value) (a : ℝ) (o : List Value) :
    Seg kernel asms L g 4 3823
      (factsX L g 3823 (dS aw a o)
        [(2721, b32 (trips L)), (2723, b32 0), (2727, b32 (selN (bit2 L g) 64 4294967232)),
          (2729, b32 (selN (bit1 L g) 32 4294967264)),
          (2731, b32 (selN (bit0 L g) 4294967280 16))]) 3827
      (factsX L g 3827 (dS aw a o)
        [(2721, b32 (trips L)), (2723, b32 0), (2727, b32 (selN (bit2 L g) 64 4294967232)),
          (2729, b32 (selN (bit1 L g) 32 4294967264)),
          (2731, b32 (selN (bit0 L g) 4294967280 16))]) :=
  Seg.comp (entry_s0a_s0 hpre aw a o)
    (Seg.comp (entry_s0a_s1 hpre aw a o)
    (Seg.comp (entry_s0a_s2 hpre aw a o) (entry_s0a_s3 hpre aw a o)))

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Correction
