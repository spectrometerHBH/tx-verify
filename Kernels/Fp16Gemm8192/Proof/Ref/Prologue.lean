-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Isa.Tmpl
public import Kernels.Fp16Gemm8192.Proof.Ref.Loader
public import Kernels.Fp16Gemm8192.Proof.Ref.Mma
public import Kernels.Fp16Gemm8192.Proof.Ref.Scheduler
public import Kernels.Fp16Gemm8192.Proof.Ref.Consumer
public import Lemmas.Flow.Footprint
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Ref.Live
import Kernels.Fp16Gemm8192.Proof.Cert.Sites
import Kernels.Fp16Gemm8192.Proof.Cert.SiteAliases

public section

/-! # The common prologue as abstract states

Every thread broadcasts its warp index with a shuffle and branches on the value it receives
(`w`). Warp 0 elects a lane that prefetches the tensor maps; thread 0 initializes the
eighteen mbarriers; warp 0 allocates Tensor Memory (lane 0 then stores the returned address
to shared memory) and synchronizes. Every thread then fences, arrives on and waits at the
cluster barrier, and goes to its role: warps 8 to 11 first lower their register count; in
warp 11 one elected lane becomes the loader while the others leave, warp 10 goes to the
scheduler's election, and warps 8 and 9 go to the MMA election on the cluster's leader CTA
and leave on the other CTA; warps 0 to 7 go to the consumers' register increase.

That `w` is the warp index is a fact about the shuffle collective (`Warp.lean`); here the
role is selected by `w` as the code selects it, and a consumer only when `w` is the thread's
warp index, which its first state relies on. A received value that is
not a warp index of the block (a 32-bit integer below 12) is not followed further; along an
execution the shuffle returns the thread's warp index, so this never happens (`tracked`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Prologue
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

/-- The prologue's register values. -/
@[expose]
def values (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  [(47, b32 (g % L.block)), (55, b32 (g % L.block / 32)),
   (894, .ptr 64 false (.param "gemm_kernel_param_2") 0),
   (895, .ptr 64 false (.param "gemm_kernel_param_1") 0),
   (896, .ptr 64 false (.param "gemm_kernel_param_0") 0),
   (48, b32 d.w), (56, b32 0), (57, b32 4294967295),
   (2, .pred (decide (d.w ≠ 0))), (4, .pred (decide (g % L.block ≠ 0))),
   (5, .pred (decide (d.w ≠ 0))), (6, .pred (decide (d.w / 4 ≠ 2))),
   (20, .pred (decide (d.w = 10))), (21, .pred (decide (d.w ≠ 11))),
   (87, b32 L.sharedBase), (66, b32 1), (71, b32 2), (78, b32 256),
   (84, b32 10),
   (65, b32 (L.sharedBase + 8)), (67, b32 (L.sharedBase + 16)),
   (68, b32 (L.sharedBase + 24)), (69, b32 (L.sharedBase + 32)),
   (70, b32 (L.sharedBase + 40)), (72, b32 (L.sharedBase + 48)),
   (73, b32 (L.sharedBase + 56)), (74, b32 (L.sharedBase + 64)),
   (75, b32 (L.sharedBase + 72)), (76, b32 (L.sharedBase + 80)),
   (77, b32 (L.sharedBase + 88)), (79, b32 (L.sharedBase + 96)),
   (80, b32 (L.sharedBase + 104)), (81, b32 (L.sharedBase + 112)),
   (82, b32 (L.sharedBase + 120)), (83, b32 (L.sharedBase + 128)),
   (85, b32 (L.sharedBase + 160)), (86, b32 (L.sharedBase + 168)),
   (903, b64 L.sharedBase),
   (904, .ptr 64 true (.shared (g / L.block) (g / L.block)) (BitVec.ofNat 64 L.sharedBase)),
   (902, .ptr 64 true (.shared (g / L.block) (g / L.block)) (BitVec.ofNat 64 (L.sharedBase + 8))),
   (88, b32 0),
   (926, .ptr 64 true (.shared (g / L.block) (2 * ((g / L.block) / 2)))
       (BitVec.ofNat 64 (L.sharedBase +
     8))),
   (90, b32 L.sharedBase), (91, b32 512),
   (648, b32 0), (649, b32 4294967295),
   (899, .ptr 64 true (.param "gemm_kernel_param_0") 0),
   (900, .ptr 64 true (.param "gemm_kernel_param_1") 0),
   (901, .ptr 64 true (.param "gemm_kernel_param_2") 0),
   (650, b32 (g / L.block)), (878, b32 (Loader.claimN (g / L.block))),
   (834, b32 ((g / L.block) % 2)), (38, .pred (decide ((g / L.block) % 2 ≠ 0))),
   (925, .ptr 64 false (.shared (g / L.block) (2 *
     ((g / L.block) / 2))) (BitVec.ofNat 64 (L.sharedBase + 8)))]

@[expose]
def valueOf (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  ((values L g d).lookup r).getD (b32 0)

@[expose]
def factsAt (L : Launch) (g pc : Nat) (d : D) : List (Nat × Value) :=
  Flow.factsFrom (Ref.refLive pc) (valueOf L g d)

abbrev facts (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
    factsAt L g (Ref.refPcs.proPc d.site) d

/-- The value-table reduction used after evaluating a segment. -/
macro "pro_values" : tactic =>
  `(tactic| simp only [valueOf, PTX.Flow.lookupLit, Option.getD_some, Option.getD_none])

/-- Evaluate a prologue segment from `h` and close the facts of its end state (as
`Loader.loader_seg`, with the prologue's value table). -/
syntax "pro_seg" term:max term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| pro_seg $h $hpre $[[$extra,*]]?) => do
    let extra := (extra.map (·.getElems)).getD #[]
    `(tactic| (
      have hbase := ($hpre).sharedRange
      unfold sharedBytes at hbase
      seg_fp $h using
        try pro_values
        all_goals seg_close [Launch.oneDim_ctaidOf ($hpre).oneDimLaunch.1,
          Launch.oneDim_clusterCtaidOf ($hpre).oneDimLaunch.1,
          Launch.oneDim_rankOfCta ($hpre).oneDimLaunch.1, Dim3.get, ($hpre).cluster, $extra,*]))

end
end PTX.Kernels.Fp16Gemm8192.Proof.Prologue
