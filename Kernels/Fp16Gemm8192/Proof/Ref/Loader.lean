-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.Isa.Tmpl
import Kernels.Fp16Gemm8192.Proof.Cert.Sites
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderValues
public import Lemmas.Flow.Code
public import Lemmas.Flow.RoundTrip
public import Lemmas.Flow.Facts
public import Lemmas.Flow.Next
import Kernels.Fp16Gemm8192.Proof.Cert.SiteAliases
public import Lemmas.Flow.Bits
public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Lemmas.Flow.Footprint
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.Pcs
public import Kernels.Fp16Gemm8192.Proof.Ref.Live

public section

/-! # The loader as abstract states

The loader (the elected lane of warp 11) loops over tasks. For each task it runs the K loop:
sixteen trips of eight K blocks, each block waiting for its input slot to be empty, issuing
three tensor loads and, on the cluster's leader CTA, arriving on the slot's full barrier.
At the end of a task it polls the CLC response, reads it, queries it, releases it with an
arrival on the leader CTA's acknowledgement barrier and either continues with the claimed
tile or drains the four empty slots and leaves through the common exit.

An abstract state is the loader's next event with the data that determines the registers
it carries: the tile `(m, n)`, the first K block `q` of the trip, the CLC phase `cp`, the
response value read and the claimed first CTA `x`. The registers are the live registers of
the site (`Ref.refLive`), valued by `valueOf`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

/-- Registers outside the K-loop table. `%r2` holds the warp index the opening shuffle
returned; the loader is the thread whose shuffle returned 11. -/
@[expose]
def extra (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  [(48, b32 11), (876, b32 d.cp), (878, b32 d.n), (879, b32 d.m),
    (821, b32 L.sharedBase), (812, b32 (L.sharedBase + 104)), (813, b32 10000000),
    (814, b32 (L.sharedBase + 144)), (817, b32 (L.sharedBase + 128)), (818, b32 0), (973, d.resp),
    (815, b32 d.x),
    (988, .pred (decide (d.site = .clcFirst))),
    (989, .pred true),
    (819, .ptr 32 false (.shared (g / L.block) (2 *
    ((g / L.block) / 2))) (BitVec.ofNat 64 (L.sharedBase + 128))),
    (833, b32 L.sharedBase), (827, b32 (L.sharedBase + 40)), (828, b32 1),
    (829, b32 10000000), (830, b32 (L.sharedBase + 48)),
    (831, b32 (L.sharedBase + 56)), (832, b32 (L.sharedBase + 64)),
    (42, .pred true), (34, .pred (decide (d.q ≠ 128))),
    (35, .pred (decide (d.x = none32))), (36, .pred (decide (d.x > 1023))),
    (37, .pred (decide (d.x ≠ none32)))]

@[expose]
def valueOf (L : Launch) (g : Nat) (d : D) (r : Nat) : Value :=
  ((extra L g d).lookup r).getD (value L g d.m d.n d.q r)

/-- The registers live at `pc`, with their values in state `d`. -/
@[expose]
def factsAt (L : Launch) (g : Nat) (pc : Nat) (d : D) : List (Nat × Value) :=
  Flow.factsFrom (Ref.refLive pc) (valueOf L g d)

/-- The live registers of the site, with their values. -/
abbrev facts (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
    factsAt L g (Ref.refPcs.loaderPc d.site) d

/-- The value-table reduction used after evaluating a segment. -/
macro "loader_values" : tactic => `(tactic| simp only [valueOf, value, PTX.Flow.lookupLit,
  Option.getD_some, Option.getD_none])

/-- Evaluate a loader segment from `h` and close the facts of its end state: syntactically,
by deciding a closed fact, by rebuilding a split value, or by `close_fact` with the given
rewrites (equations for the code's bit arithmetic on bounded values). -/
syntax "loader_seg" term:max term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| loader_seg $h $hpre $[[$extra,*]]?) => do
    let extra := (extra.map (·.getElems)).getD #[]
    `(tactic| (
      have hbase := ($hpre).sharedRange
      unfold sharedBytes at hbase
      seg_fp $h using
        try loader_values
        all_goals seg_close [Launch.oneDim_clusterCtaidOf ($hpre).oneDimLaunch.1,
          Launch.oneDim_rankOfCta ($hpre).oneDimLaunch.1, ($hpre).cluster, Dim3.get, outputRow,
          none32, $extra,*]))

end
end PTX.Kernels.Fp16Gemm8192.Proof.Loader
