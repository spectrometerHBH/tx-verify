-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Isa.Tmpl
public import Kernels.Fp16Gemm8192.Proof.Ref.Loader
public import Lemmas.Flow.Footprint
public import Lemmas.Flow.RoundTrip
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Ref.Live
import Kernels.Fp16Gemm8192.Proof.Cert.Sites
import Kernels.Fp16Gemm8192.Proof.Cert.SiteAliases

public section

/-! # The CLC scheduler as abstract states

The elected lane of warp 10 runs the task loop of its CTA. On the cluster's leader CTA it
waits until every consumer of the previous response has released it (the acknowledgement
barrier) and issues the next cancellation request, multicast to both CTAs. Each CTA's
scheduler then arrives on its own CLC barrier expecting the 16-byte response, waits for it,
reads it, queries it and releases it; with no claimed CTA it leaves.

An abstract state is the next event with the acknowledgement and CLC parities (`ap`,
`cp`), the response read and the claimed first CTA `x`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Scheduler
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

@[expose]
def values (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  [(48, b32 10), (629, b32 0), (630, b32 4294967295),
   (636, b32 L.sharedBase), (632, b32 (L.sharedBase + 128)), (633, b32 10000000),
   (880, b32 d.cp), (881, b32 d.ap),
   (634, b32 (L.sharedBase + 144)), (635, b32 (L.sharedBase + 104)),
   (647, b32 L.sharedBase), (637, b32 (L.sharedBase + 104)), (638, b32 16),
   (639, b32 10000000), (640, b32 (L.sharedBase + 144)), (971, d.resp),
   (998, .pred (decide (d.site = .clcFirst))), (641, b32 d.x),
   (999, .pred true),
   (645, .ptr 32 false (.shared (g / L.block) (2 *
     ((g / L.block) / 2))) (BitVec.ofNat 64 (L.sharedBase + 128))),
   (42, .pred true)]

@[expose]
def valueOf (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  ((values L g d).lookup r).getD (b32 0)

@[expose]
def factsAt (L : Launch) (g pc : Nat) (d : D) : List (Nat × Value) :=
  Flow.factsFrom (Ref.refLive pc) (valueOf L g d)

abbrev facts (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
    factsAt L g (Ref.refPcs.schedPc d.site) d

/-- The value-table reduction used after evaluating a segment. -/
macro "sched_values" : tactic =>
  `(tactic| simp only [valueOf, PTX.Flow.lookupLit, Option.getD_some, Option.getD_none])

/-- Evaluate a scheduler segment from `h` and close the facts of its end state. -/
syntax "sched_seg" term:max term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sched_seg $h $hpre $[[$extra,*]]?) => do
    let extra := (extra.map (·.getElems)).getD #[]
    `(tactic| (
      have hbase := ($hpre).sharedRange
      unfold sharedBytes at hbase
      seg_fp $h using
        try sched_values
        all_goals seg_close [Launch.oneDim_ctaidOf ($hpre).oneDimLaunch.1,
          Launch.oneDim_clusterCtaidOf ($hpre).oneDimLaunch.1,
          Launch.oneDim_rankOfCta ($hpre).oneDimLaunch.1, Dim3.get, ($hpre).cluster,
          Loader.none32, $extra,*]))

end
end PTX.Kernels.Fp16Gemm8192.Proof.Scheduler
