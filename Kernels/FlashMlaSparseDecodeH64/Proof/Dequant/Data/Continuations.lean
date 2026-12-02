-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs

public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Trace
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Tactics.KernelRfl
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard6
public import Lemmas.Kernel.FailCounts
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard7

section

-- domain: valid-rows
public section

/-! Exact continuations of the dequantizer’s data events, with successor register facts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open Numeric.Dequant

noncomputable section

/-- Row 0, the scale load (pc 2695), strict: the scale-byte extraction to raw load 0,
with the control facts of the successor. -/
theorem seg_2695 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .scale 0)
    (w0 w1 w2 w3 : Nat) (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32)
    (h3 : w3 < 2 ^ 32) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.scale 0).pc + 1)
      ([2797, 2798, 2799, 2800].zip (words [w0, w1, w2, w3]) ++ Control.facts P L g c) 2729
      (Control.facts P L g { c with site := .raw 0 0, el := 0, ac := [] } ++
        scaleFacts (scBase 0) (scWord w0 w1 w2 w3)) := by
  have hseg := scaleLoadSeg (L := L) (g := g) 0 w0 w1 w2 w3 h0 h1 h2 h3
    (Control.r2338W L g c.sb) (Control.r59W L g)
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2729).filter fun r => !([2817] : List Nat).contains r)
      (Control.valueOf P L g c)) rulesFrame
    (SegD.of_seg hseg) rfl (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc)
    trivial ?_ ?_
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨e0, e1, e2, e3, -⟩, hC⟩ := hR
    have hbase : R 2796 = some (Control.valueOf P L g c 2796) :=
      holds_mem hC (mem_factsFrom (show 2796 ∈ Control.ctlLive c.site.pc by
        rw [hc]; decide +kernel))
    have hoff : R 517 = some (Control.valueOf P L g c 517) :=
      holds_mem hC (mem_factsFrom (show 517 ∈ Control.ctlLive c.site.pc by
        rw [hc]; decide +kernel))
    exact (holds_append _ _ _).mpr ⟨⟨e0, e1, e2, e3, hbase, hoff, trivial⟩,
      holds_sub hC (ctl_sub hc (by decide +kernel))⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hSc⟩, hH⟩ := hR
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2817]) hH ?_, hSc⟩
    intro j hj
    have he : j = 2817 := by simpa using hj
    subst j
    exact hA

/-- Row 0, raw load 0 (pc 2729), strict: the certified halfword split to raw load 1. -/
theorem seg_2729 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 0 0)
    (sc x : Nat) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 0 0).pc + 1)
      ((rawReg 0 0, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ scaleFacts (scBase 0) sc)) 2737
      (Control.facts P L g { c with site := .raw 0 1 } ++
        (scaleFacts (scBase 0) sc ++ halfFacts 0 0 x)) := by
  have h := rawSplit (L := L) (g := g) 0 0
    (H := Control.facts P L g { c with site := .raw 0 1 } ++
      scaleFacts (scBase 0) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append] at hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 0 1).pc) (val := Control.valueOf P L g c) hR.1
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hR.2⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 0, store 0 (pc 2752), strict: the certified halfword split of word 1 to raw load 2. -/
theorem seg_2752 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 0 0)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 0 0).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 0) sc ++
        [(rawReg 0 1, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 0 0, ch)])) 2760
      (Control.facts P L g { c with site := .raw 0 2 } ++
        (scaleFacts (scBase 0) sc ++ halfFacts 0 1 x)) := by
  have h := rawSplit (L := L) (g := g) 0 1
    (H := Control.facts P L g { c with site := .raw 0 2 } ++
      scaleFacts (scBase 0) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 0 2).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 0, store 1 (pc 2776), strict: the certified halfword split of word 2 to raw load 3. -/
theorem seg_2776 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 0 1)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 0 1).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 0) sc ++
        [(rawReg 0 2, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 0 1, ch)])) 2784
      (Control.facts P L g { c with site := .raw 0 3 } ++
        (scaleFacts (scBase 0) sc ++ halfFacts 0 2 x)) := by
  have h := rawSplit (L := L) (g := g) 0 2
    (H := Control.facts P L g { c with site := .raw 0 3 } ++
      scaleFacts (scBase 0) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 0 3).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 0, store 2 (pc 2800), strict: the certified halfword split of word 3 to raw load 4. -/
theorem seg_2800 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 0 2)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 0 2).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 0) sc ++
        [(rawReg 0 3, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 0 2, ch)])) 2808
      (Control.facts P L g { c with site := .raw 0 4 } ++
        (scaleFacts (scBase 0) sc ++ halfFacts 0 3 x)) := by
  have h := rawSplit (L := L) (g := g) 0 3
    (H := Control.facts P L g { c with site := .raw 0 4 } ++
      scaleFacts (scBase 0) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 0 4).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 0, store 3 (pc 2824), strict: the certified halfword split of word 4 to raw load 5. -/
theorem seg_2824 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 0 3)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 0 3).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 0) sc ++
        [(rawReg 0 4, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 0 3, ch)])) 2832
      (Control.facts P L g { c with site := .raw 0 5 } ++
        (scaleFacts (scBase 0) sc ++ halfFacts 0 4 x)) := by
  have h := rawSplit (L := L) (g := g) 0 4
    (H := Control.facts P L g { c with site := .raw 0 5 } ++
      scaleFacts (scBase 0) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 0 5).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 0, store 4 (pc 2848), strict: the certified halfword split of word 5 to raw load 6. -/
theorem seg_2848 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 0 4)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 0 4).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 0) sc ++
        [(rawReg 0 5, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 0 4, ch)])) 2856
      (Control.facts P L g { c with site := .raw 0 6 } ++
        (scaleFacts (scBase 0) sc ++ halfFacts 0 5 x)) := by
  have h := rawSplit (L := L) (g := g) 0 5
    (H := Control.facts P L g { c with site := .raw 0 6 } ++
      scaleFacts (scBase 0) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 0 6).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 0, store 5 (pc 2872), strict: the certified halfword split of word 6 to raw load 7. -/
theorem seg_2872 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 0 5)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 0 5).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 0) sc ++
        [(rawReg 0 6, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 0 5, ch)])) 2880
      (Control.facts P L g { c with site := .raw 0 7 } ++
        (scaleFacts (scBase 0) sc ++ halfFacts 0 6 x)) := by
  have h := rawSplit (L := L) (g := g) 0 6
    (H := Control.facts P L g { c with site := .raw 0 7 } ++
      scaleFacts (scBase 0) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 0 7).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 0, raw load 1 (pc 2737), strict: the chunk run of step 0 to store 0. -/
theorem seg_2737 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 0 1)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 0 1).pc + 1)
      ((rawReg 0 1, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 0) sc ++ halfFacts 0 0 y))) 2752
      (Control.facts P L g { c with site := .store 0 0 } ++
        ((scaleFacts (scBase 0) sc ++ [(rawReg 0 1, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 0 0, dequantChunk y (selByte L g sc 0))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2752).filter fun r => !([] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 0) sc ++
      [(rawReg 0 1, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 0 0 (hiSel L g) hy (hsc 0 (by decide))
      (hsc 1 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 367 = some (bits16 (byteAt sc 0)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 368 = some (bits16 (byteAt sc 1)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := []) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    exact absurd hr (by simp)

/-- Row 0, raw load 2 (pc 2760), strict: the chunk run of step 1 to store 1. -/
theorem seg_2760 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 0 2)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 0 2).pc + 1)
      ((rawReg 0 2, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 0) sc ++ halfFacts 0 1 y))) 2776
      (Control.facts P L g { c with site := .store 0 1 } ++
        ((scaleFacts (scBase 0) sc ++ [(rawReg 0 2, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 0 1, dequantChunk y (selByte L g sc 1))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2776).filter fun r => !([2482] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 0) sc ++
      [(rawReg 0 2, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 0 1 (hiSel L g) hy (hsc 2 (by decide))
      (hsc 3 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 365 = some (bits16 (byteAt sc 2)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 366 = some (bits16 (byteAt sc 3)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2482]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 0, raw load 3 (pc 2784), strict: the chunk run of step 2 to store 2. -/
theorem seg_2784 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 0 3)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 0 3).pc + 1)
      ((rawReg 0 3, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 0) sc ++ halfFacts 0 2 y))) 2800
      (Control.facts P L g { c with site := .store 0 2 } ++
        ((scaleFacts (scBase 0) sc ++ [(rawReg 0 3, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 0 2, dequantChunk y (selByte L g sc 2))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2800).filter fun r => !([2492] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 0) sc ++
      [(rawReg 0 3, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 0 2 (hiSel L g) hy (hsc 4 (by decide))
      (hsc 5 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 363 = some (bits16 (byteAt sc 4)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 364 = some (bits16 (byteAt sc 5)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2492]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 0, raw load 4 (pc 2808), strict: the chunk run of step 3 to store 3. -/
theorem seg_2808 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 0 4)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 0 4).pc + 1)
      ((rawReg 0 4, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 0) sc ++ halfFacts 0 3 y))) 2824
      (Control.facts P L g { c with site := .store 0 3 } ++
        ((scaleFacts (scBase 0) sc ++ [(rawReg 0 4, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 0 3, dequantChunk y (selByte L g sc 3))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2824).filter fun r => !([2502] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 0) sc ++
      [(rawReg 0 4, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 0 3 (hiSel L g) hy (hsc 6 (by decide))
      (hsc 7 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 361 = some (bits16 (byteAt sc 6)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 362 = some (bits16 (byteAt sc 7)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2502]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 0, raw load 5 (pc 2832), strict: the chunk run of step 4 to store 4. -/
theorem seg_2832 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 0 5)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 0 5).pc + 1)
      ((rawReg 0 5, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 0) sc ++ halfFacts 0 4 y))) 2848
      (Control.facts P L g { c with site := .store 0 4 } ++
        ((scaleFacts (scBase 0) sc ++ [(rawReg 0 5, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 0 4, dequantChunk y (selByte L g sc 4))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2848).filter fun r => !([2512] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 0) sc ++
      [(rawReg 0 5, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 0 4 (hiSel L g) hy (hsc 8 (by decide))
      (hsc 9 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 359 = some (bits16 (byteAt sc 8)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 360 = some (bits16 (byteAt sc 9)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2512]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 0, raw load 6 (pc 2856), strict: the chunk run of step 5 to store 5. -/
theorem seg_2856 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 0 6)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 0 6).pc + 1)
      ((rawReg 0 6, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 0) sc ++ halfFacts 0 5 y))) 2872
      (Control.facts P L g { c with site := .store 0 5 } ++
        ((scaleFacts (scBase 0) sc ++ [(rawReg 0 6, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 0 5, dequantChunk y (selByte L g sc 5))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2872).filter fun r => !([2522] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 0) sc ++
      [(rawReg 0 6, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 0 5 (hiSel L g) hy (hsc 10 (by decide))
      (hsc 11 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 357 = some (bits16 (byteAt sc 10)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 358 = some (bits16 (byteAt sc 11)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2522]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 0, raw load 7 (pc 2880), strict: the chunk run of step 6 to store 6. -/
theorem seg_2880 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 0 7)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 0 7).pc + 1)
      ((rawReg 0 7, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 0) sc ++ halfFacts 0 6 y))) 2896
      (Control.facts P L g { c with site := .store 0 6 } ++
        ((scaleFacts (scBase 0) sc ++ [(rawReg 0 7, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 0 6, dequantChunk y (selByte L g sc 6))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2896).filter fun r => !([2532] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 0) sc ++
      [(rawReg 0 7, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 0 6 (hiSel L g) hy (hsc 12 (by decide))
      (hsc 13 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 355 = some (bits16 (byteAt sc 12)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 356 = some (bits16 (byteAt sc 13)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2532]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 0, store 6 (pc 2896), strict: the certified halfword split of word 7, then the chunk run of
step 7 to store 7. -/
theorem seg_2896 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 0 6)
    (sc : Nat) (hsc : ScOk sc) (x : Nat) (hx : WordOk x) (ch : Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 0 6).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 0) sc ++
        [(rawReg 0 7, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 0 6, ch)])) 2919
      (Control.facts P L g { c with site := .store 0 7 } ++
        [(chunkReg 0 7, dequantChunk x (selByte L g sc 7))]) := by
  have hsplit := rawSplit (L := L) (g := g) 0 7
    (H := scaleFacts (scBase 0) sc ++
      [(Regs.dequantScaleHigh, .pred (hiSel L g)),
        (Regs.reg_store_51_addr, Control.valueOf P L g c Regs.reg_store_51_addr)]) hx.2 (by
        simp only [scaleFacts, List.map_append, List.map_cons, List.map_nil]
        decide +kernel)
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2919).filter fun r => !([2542] : List Nat).contains r)
        (Control.valueOf P L g c)) rulesFrame
    (SegD.of_seg ((hsplit.weaken_end ?_).comp
      (chunkSeg (L := L) (g := g) 0 7 (hiSel L g) hx.1 (hsc 14 (by decide))
        (hsc 15 (by decide))
        (Control.r2014W L g c.sb))))
    rfl (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    rw [holds_append, holds_append] at hR
    obtain ⟨h1, hS, hp, ha, -⟩ := hR
    obtain ⟨e0, e1, e2, e3, -⟩ := h1
    exact ⟨hp, e0, e1, e2, e3, holds_mem hS (by simp [scaleFacts, scBase, scaleLo]),
      holds_mem hS (by simp [scaleFacts, scBase, scaleLo]), ha, trivial⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hCtl
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hCtl
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    exact (holds_append _ _ _).mpr ⟨⟨h0,
      (holds_append _ _ _).mpr ⟨hS, hp, ha, trivial⟩⟩,
      holds_sub hCtl (ctl_sub hc (by decide +kernel))⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hFR⟩ := hR
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2542]) hFR ?_, hch, trivial⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 1, the scale load (pc 2920), strict: the scale-byte extraction to raw load 0,
with the control facts of the successor. -/
theorem seg_2920 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .scale 1)
    (w0 w1 w2 w3 : Nat) (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32)
    (h3 : w3 < 2 ^ 32) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.scale 1).pc + 1)
      ([2818, 2819, 2820, 2821].zip (words [w0, w1, w2, w3]) ++ Control.facts P L g c) 2954
      (Control.facts P L g { c with site := .raw 1 0, el := 0, ac := [] } ++
        scaleFacts (scBase 1) (scWord w0 w1 w2 w3)) := by
  have hseg := scaleLoadSeg (L := L) (g := g) 1 w0 w1 w2 w3 h0 h1 h2 h3
    (Control.r2014W L g c.sb) 0
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2954).filter fun r => !([2552] : List Nat).contains r)
      (Control.valueOf P L g c)) rulesFrame
    (SegD.of_seg hseg) rfl (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc)
    trivial ?_ ?_
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨e0, e1, e2, e3, -⟩, hC⟩ := hR
    have hbase : R 2472 = some (Control.valueOf P L g c 2472) :=
      holds_mem hC (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by
        rw [hc]; decide +kernel))
    exact (holds_append _ _ _).mpr ⟨⟨e0, e1, e2, e3, hbase, trivial⟩,
      holds_sub hC (ctl_sub hc (by decide +kernel))⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hSc⟩, hH⟩ := hR
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2552]) hH ?_, hSc⟩
    intro j hj
    have he : j = 2552 := by simpa using hj
    subst j
    exact hA

/-- Row 1, raw load 0 (pc 2954), strict: the certified halfword split to raw load 1. -/
theorem seg_2954 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 1 0)
    (sc x : Nat) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 1 0).pc + 1)
      ((rawReg 1 0, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ scaleFacts (scBase 1) sc)) 2962
      (Control.facts P L g { c with site := .raw 1 1 } ++
        (scaleFacts (scBase 1) sc ++ halfFacts 1 0 x)) := by
  have h := rawSplit (L := L) (g := g) 1 0
    (H := Control.facts P L g { c with site := .raw 1 1 } ++
      scaleFacts (scBase 1) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append] at hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 1 1).pc) (val := Control.valueOf P L g c) hR.1
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hR.2⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 1, store 0 (pc 2977), strict: the certified halfword split of word 1 to raw load 2. -/
theorem seg_2977 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 1 0)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 1 0).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 1) sc ++
        [(rawReg 1 1, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 1 0, ch)])) 2985
      (Control.facts P L g { c with site := .raw 1 2 } ++
        (scaleFacts (scBase 1) sc ++ halfFacts 1 1 x)) := by
  have h := rawSplit (L := L) (g := g) 1 1
    (H := Control.facts P L g { c with site := .raw 1 2 } ++
      scaleFacts (scBase 1) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 1 2).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 1, store 1 (pc 3001), strict: the certified halfword split of word 2 to raw load 3. -/
theorem seg_3001 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 1 1)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 1 1).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 1) sc ++
        [(rawReg 1 2, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 1 1, ch)])) 3009
      (Control.facts P L g { c with site := .raw 1 3 } ++
        (scaleFacts (scBase 1) sc ++ halfFacts 1 2 x)) := by
  have h := rawSplit (L := L) (g := g) 1 2
    (H := Control.facts P L g { c with site := .raw 1 3 } ++
      scaleFacts (scBase 1) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 1 3).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 1, store 2 (pc 3025), strict: the certified halfword split of word 3 to raw load 4. -/
theorem seg_3025 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 1 2)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 1 2).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 1) sc ++
        [(rawReg 1 3, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 1 2, ch)])) 3033
      (Control.facts P L g { c with site := .raw 1 4 } ++
        (scaleFacts (scBase 1) sc ++ halfFacts 1 3 x)) := by
  have h := rawSplit (L := L) (g := g) 1 3
    (H := Control.facts P L g { c with site := .raw 1 4 } ++
      scaleFacts (scBase 1) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 1 4).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 1, store 3 (pc 3049), strict: the certified halfword split of word 4 to raw load 5. -/
theorem seg_3049 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 1 3)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 1 3).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 1) sc ++
        [(rawReg 1 4, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 1 3, ch)])) 3057
      (Control.facts P L g { c with site := .raw 1 5 } ++
        (scaleFacts (scBase 1) sc ++ halfFacts 1 4 x)) := by
  have h := rawSplit (L := L) (g := g) 1 4
    (H := Control.facts P L g { c with site := .raw 1 5 } ++
      scaleFacts (scBase 1) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 1 5).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 1, store 4 (pc 3073), strict: the certified halfword split of word 5 to raw load 6. -/
theorem seg_3073 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 1 4)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 1 4).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 1) sc ++
        [(rawReg 1 5, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 1 4, ch)])) 3081
      (Control.facts P L g { c with site := .raw 1 6 } ++
        (scaleFacts (scBase 1) sc ++ halfFacts 1 5 x)) := by
  have h := rawSplit (L := L) (g := g) 1 5
    (H := Control.facts P L g { c with site := .raw 1 6 } ++
      scaleFacts (scBase 1) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 1 6).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 1, store 5 (pc 3097), strict: the certified halfword split of word 6 to raw load 7. -/
theorem seg_3097 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 1 5)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 1 5).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 1) sc ++
        [(rawReg 1 6, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 1 5, ch)])) 3105
      (Control.facts P L g { c with site := .raw 1 7 } ++
        (scaleFacts (scBase 1) sc ++ halfFacts 1 6 x)) := by
  have h := rawSplit (L := L) (g := g) 1 6
    (H := Control.facts P L g { c with site := .raw 1 7 } ++
      scaleFacts (scBase 1) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 1 7).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 1, raw load 1 (pc 2962), strict: the chunk run of step 0 to store 0. -/
theorem seg_2962 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 1 1)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 1 1).pc + 1)
      ((rawReg 1 1, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 1) sc ++ halfFacts 1 0 y))) 2977
      (Control.facts P L g { c with site := .store 1 0 } ++
        ((scaleFacts (scBase 1) sc ++ [(rawReg 1 1, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 1 0, dequantChunk y (selByte L g sc 0))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 2977).filter fun r => !([] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 1) sc ++
      [(rawReg 1 1, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 1 0 (hiSel L g) hy (hsc 0 (by decide))
      (hsc 1 (by decide)) (Word.addi (Control.r2014W L g c.sb) 2048))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2552 = some (Control.valueOf P L g c 2552) := holds_mem hC
      (mem_factsFrom (show 2552 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 391 = some (bits16 (byteAt sc 0)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 392 = some (bits16 (byteAt sc 1)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := []) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    exact absurd hr (by simp)

/-- Row 1, raw load 2 (pc 2985), strict: the chunk run of step 1 to store 1. -/
theorem seg_2985 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 1 2)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 1 2).pc + 1)
      ((rawReg 1 2, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 1) sc ++ halfFacts 1 1 y))) 3001
      (Control.facts P L g { c with site := .store 1 1 } ++
        ((scaleFacts (scBase 1) sc ++ [(rawReg 1 2, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 1 1, dequantChunk y (selByte L g sc 1))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3001).filter fun r => !([2562] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 1) sc ++
      [(rawReg 1 2, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 1 1 (hiSel L g) hy (hsc 2 (by decide))
      (hsc 3 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 389 = some (bits16 (byteAt sc 2)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 390 = some (bits16 (byteAt sc 3)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2562]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 1, raw load 3 (pc 3009), strict: the chunk run of step 2 to store 2. -/
theorem seg_3009 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 1 3)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 1 3).pc + 1)
      ((rawReg 1 3, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 1) sc ++ halfFacts 1 2 y))) 3025
      (Control.facts P L g { c with site := .store 1 2 } ++
        ((scaleFacts (scBase 1) sc ++ [(rawReg 1 3, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 1 2, dequantChunk y (selByte L g sc 2))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3025).filter fun r => !([2572] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 1) sc ++
      [(rawReg 1 3, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 1 2 (hiSel L g) hy (hsc 4 (by decide))
      (hsc 5 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 387 = some (bits16 (byteAt sc 4)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 388 = some (bits16 (byteAt sc 5)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2572]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 1, raw load 4 (pc 3033), strict: the chunk run of step 3 to store 3. -/
theorem seg_3033 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 1 4)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 1 4).pc + 1)
      ((rawReg 1 4, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 1) sc ++ halfFacts 1 3 y))) 3049
      (Control.facts P L g { c with site := .store 1 3 } ++
        ((scaleFacts (scBase 1) sc ++ [(rawReg 1 4, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 1 3, dequantChunk y (selByte L g sc 3))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3049).filter fun r => !([2582] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 1) sc ++
      [(rawReg 1 4, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 1 3 (hiSel L g) hy (hsc 6 (by decide))
      (hsc 7 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 385 = some (bits16 (byteAt sc 6)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 386 = some (bits16 (byteAt sc 7)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2582]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 1, raw load 5 (pc 3057), strict: the chunk run of step 4 to store 4. -/
theorem seg_3057 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 1 5)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 1 5).pc + 1)
      ((rawReg 1 5, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 1) sc ++ halfFacts 1 4 y))) 3073
      (Control.facts P L g { c with site := .store 1 4 } ++
        ((scaleFacts (scBase 1) sc ++ [(rawReg 1 5, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 1 4, dequantChunk y (selByte L g sc 4))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3073).filter fun r => !([2592] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 1) sc ++
      [(rawReg 1 5, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 1 4 (hiSel L g) hy (hsc 8 (by decide))
      (hsc 9 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 383 = some (bits16 (byteAt sc 8)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 384 = some (bits16 (byteAt sc 9)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2592]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 1, raw load 6 (pc 3081), strict: the chunk run of step 5 to store 5. -/
theorem seg_3081 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 1 6)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 1 6).pc + 1)
      ((rawReg 1 6, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 1) sc ++ halfFacts 1 5 y))) 3097
      (Control.facts P L g { c with site := .store 1 5 } ++
        ((scaleFacts (scBase 1) sc ++ [(rawReg 1 6, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 1 5, dequantChunk y (selByte L g sc 5))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3097).filter fun r => !([2602] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 1) sc ++
      [(rawReg 1 6, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 1 5 (hiSel L g) hy (hsc 10 (by decide))
      (hsc 11 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 381 = some (bits16 (byteAt sc 10)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 382 = some (bits16 (byteAt sc 11)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2602]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 1, raw load 7 (pc 3105), strict: the chunk run of step 6 to store 6. -/
theorem seg_3105 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 1 7)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 1 7).pc + 1)
      ((rawReg 1 7, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 1) sc ++ halfFacts 1 6 y))) 3121
      (Control.facts P L g { c with site := .store 1 6 } ++
        ((scaleFacts (scBase 1) sc ++ [(rawReg 1 7, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 1 6, dequantChunk y (selByte L g sc 6))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3121).filter fun r => !([2612] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 1) sc ++
      [(rawReg 1 7, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 1 6 (hiSel L g) hy (hsc 12 (by decide))
      (hsc 13 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 379 = some (bits16 (byteAt sc 12)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 380 = some (bits16 (byteAt sc 13)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2612]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 1, store 6 (pc 3121), strict: the certified halfword split of word 7, then the chunk run of
step 7 to store 7. -/
theorem seg_3121 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 1 6)
    (sc : Nat) (hsc : ScOk sc) (x : Nat) (hx : WordOk x) (ch : Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 1 6).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 1) sc ++
        [(rawReg 1 7, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 1 6, ch)])) 3144
      (Control.facts P L g { c with site := .store 1 7 } ++
        [(chunkReg 1 7, dequantChunk x (selByte L g sc 7))]) := by
  have hsplit := rawSplit (L := L) (g := g) 1 7
    (H := scaleFacts (scBase 1) sc ++
      [(Regs.dequantScaleHigh, .pred (hiSel L g)),
        (Regs.reg_store_51_addr, Control.valueOf P L g c Regs.reg_store_51_addr)]) hx.2 (by
        simp only [scaleFacts, List.map_append, List.map_cons, List.map_nil]
        decide +kernel)
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3144).filter fun r => !([2622] : List Nat).contains r)
        (Control.valueOf P L g c)) rulesFrame
    (SegD.of_seg ((hsplit.weaken_end ?_).comp
      (chunkSeg (L := L) (g := g) 1 7 (hiSel L g) hx.1 (hsc 14 (by decide))
        (hsc 15 (by decide))
        (Control.r2014W L g c.sb))))
    rfl (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    rw [holds_append, holds_append] at hR
    obtain ⟨h1, hS, hp, ha, -⟩ := hR
    obtain ⟨e0, e1, e2, e3, -⟩ := h1
    exact ⟨hp, e0, e1, e2, e3, holds_mem hS (by simp [scaleFacts, scBase, scaleLo]),
      holds_mem hS (by simp [scaleFacts, scBase, scaleLo]), ha, trivial⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hCtl
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hCtl
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    exact (holds_append _ _ _).mpr ⟨⟨h0,
      (holds_append _ _ _).mpr ⟨hS, hp, ha, trivial⟩⟩,
      holds_sub hCtl (ctl_sub hc (by decide +kernel))⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hFR⟩ := hR
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2622]) hFR ?_, hch, trivial⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 2, the scale load (pc 3145), strict: the scale-byte extraction to raw load 0,
with the control facts of the successor. -/
theorem seg_3145 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .scale 2)
    (w0 w1 w2 w3 : Nat) (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32)
    (h3 : w3 < 2 ^ 32) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.scale 2).pc + 1)
      ([2838, 2839, 2840, 2841].zip (words [w0, w1, w2, w3]) ++ Control.facts P L g c) 3179
      (Control.facts P L g { c with site := .raw 2 0, el := 0, ac := [] } ++
        scaleFacts (scBase 2) (scWord w0 w1 w2 w3)) := by
  have hseg := scaleLoadSeg (L := L) (g := g) 2 w0 w1 w2 w3 h0 h1 h2 h3
    (Control.r2014W L g c.sb) 0
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3179).filter fun r => !([2632] : List Nat).contains r)
      (Control.valueOf P L g c)) rulesFrame
    (SegD.of_seg hseg) rfl (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc)
    trivial ?_ ?_
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨e0, e1, e2, e3, -⟩, hC⟩ := hR
    have hbase : R 2472 = some (Control.valueOf P L g c 2472) :=
      holds_mem hC (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by
        rw [hc]; decide +kernel))
    exact (holds_append _ _ _).mpr ⟨⟨e0, e1, e2, e3, hbase, trivial⟩,
      holds_sub hC (ctl_sub hc (by decide +kernel))⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hSc⟩, hH⟩ := hR
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2632]) hH ?_, hSc⟩
    intro j hj
    have he : j = 2632 := by simpa using hj
    subst j
    exact hA

/-- Row 2, raw load 0 (pc 3179), strict: the certified halfword split to raw load 1. -/
theorem seg_3179 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 2 0)
    (sc x : Nat) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 2 0).pc + 1)
      ((rawReg 2 0, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ scaleFacts (scBase 2) sc)) 3187
      (Control.facts P L g { c with site := .raw 2 1 } ++
        (scaleFacts (scBase 2) sc ++ halfFacts 2 0 x)) := by
  have h := rawSplit (L := L) (g := g) 2 0
    (H := Control.facts P L g { c with site := .raw 2 1 } ++
      scaleFacts (scBase 2) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append] at hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 2 1).pc) (val := Control.valueOf P L g c) hR.1
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hR.2⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 2, store 0 (pc 3202), strict: the certified halfword split of word 1 to raw load 2. -/
theorem seg_3202 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 2 0)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 2 0).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 2) sc ++
        [(rawReg 2 1, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 2 0, ch)])) 3210
      (Control.facts P L g { c with site := .raw 2 2 } ++
        (scaleFacts (scBase 2) sc ++ halfFacts 2 1 x)) := by
  have h := rawSplit (L := L) (g := g) 2 1
    (H := Control.facts P L g { c with site := .raw 2 2 } ++
      scaleFacts (scBase 2) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 2 2).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 2, store 1 (pc 3226), strict: the certified halfword split of word 2 to raw load 3. -/
theorem seg_3226 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 2 1)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 2 1).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 2) sc ++
        [(rawReg 2 2, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 2 1, ch)])) 3234
      (Control.facts P L g { c with site := .raw 2 3 } ++
        (scaleFacts (scBase 2) sc ++ halfFacts 2 2 x)) := by
  have h := rawSplit (L := L) (g := g) 2 2
    (H := Control.facts P L g { c with site := .raw 2 3 } ++
      scaleFacts (scBase 2) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 2 3).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 2, store 2 (pc 3250), strict: the certified halfword split of word 3 to raw load 4. -/
theorem seg_3250 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 2 2)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 2 2).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 2) sc ++
        [(rawReg 2 3, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 2 2, ch)])) 3258
      (Control.facts P L g { c with site := .raw 2 4 } ++
        (scaleFacts (scBase 2) sc ++ halfFacts 2 3 x)) := by
  have h := rawSplit (L := L) (g := g) 2 3
    (H := Control.facts P L g { c with site := .raw 2 4 } ++
      scaleFacts (scBase 2) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 2 4).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 2, store 3 (pc 3274), strict: the certified halfword split of word 4 to raw load 5. -/
theorem seg_3274 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 2 3)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 2 3).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 2) sc ++
        [(rawReg 2 4, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 2 3, ch)])) 3282
      (Control.facts P L g { c with site := .raw 2 5 } ++
        (scaleFacts (scBase 2) sc ++ halfFacts 2 4 x)) := by
  have h := rawSplit (L := L) (g := g) 2 4
    (H := Control.facts P L g { c with site := .raw 2 5 } ++
      scaleFacts (scBase 2) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 2 5).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 2, store 4 (pc 3298), strict: the certified halfword split of word 5 to raw load 6. -/
theorem seg_3298 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 2 4)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 2 4).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 2) sc ++
        [(rawReg 2 5, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 2 4, ch)])) 3306
      (Control.facts P L g { c with site := .raw 2 6 } ++
        (scaleFacts (scBase 2) sc ++ halfFacts 2 5 x)) := by
  have h := rawSplit (L := L) (g := g) 2 5
    (H := Control.facts P L g { c with site := .raw 2 6 } ++
      scaleFacts (scBase 2) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 2 6).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 2, store 5 (pc 3322), strict: the certified halfword split of word 6 to raw load 7. -/
theorem seg_3322 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 2 5)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 2 5).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 2) sc ++
        [(rawReg 2 6, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 2 5, ch)])) 3330
      (Control.facts P L g { c with site := .raw 2 7 } ++
        (scaleFacts (scBase 2) sc ++ halfFacts 2 6 x)) := by
  have h := rawSplit (L := L) (g := g) 2 6
    (H := Control.facts P L g { c with site := .raw 2 7 } ++
      scaleFacts (scBase 2) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 2 7).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 2, raw load 1 (pc 3187), strict: the chunk run of step 0 to store 0. -/
theorem seg_3187 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 2 1)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 2 1).pc + 1)
      ((rawReg 2 1, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 2) sc ++ halfFacts 2 0 y))) 3202
      (Control.facts P L g { c with site := .store 2 0 } ++
        ((scaleFacts (scBase 2) sc ++ [(rawReg 2 1, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 2 0, dequantChunk y (selByte L g sc 0))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3202).filter fun r => !([] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 2) sc ++
      [(rawReg 2 1, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 2 0 (hiSel L g) hy (hsc 0 (by decide))
      (hsc 1 (by decide)) (Word.addi (Control.r2014W L g c.sb) 4096))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2632 = some (Control.valueOf P L g c 2632) := holds_mem hC
      (mem_factsFrom (show 2632 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 415 = some (bits16 (byteAt sc 0)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 416 = some (bits16 (byteAt sc 1)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := []) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    exact absurd hr (by simp)

/-- Row 2, raw load 2 (pc 3210), strict: the chunk run of step 1 to store 1. -/
theorem seg_3210 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 2 2)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 2 2).pc + 1)
      ((rawReg 2 2, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 2) sc ++ halfFacts 2 1 y))) 3226
      (Control.facts P L g { c with site := .store 2 1 } ++
        ((scaleFacts (scBase 2) sc ++ [(rawReg 2 2, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 2 1, dequantChunk y (selByte L g sc 1))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3226).filter fun r => !([2642] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 2) sc ++
      [(rawReg 2 2, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 2 1 (hiSel L g) hy (hsc 2 (by decide))
      (hsc 3 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 413 = some (bits16 (byteAt sc 2)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 414 = some (bits16 (byteAt sc 3)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2642]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 2, raw load 3 (pc 3234), strict: the chunk run of step 2 to store 2. -/
theorem seg_3234 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 2 3)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 2 3).pc + 1)
      ((rawReg 2 3, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 2) sc ++ halfFacts 2 2 y))) 3250
      (Control.facts P L g { c with site := .store 2 2 } ++
        ((scaleFacts (scBase 2) sc ++ [(rawReg 2 3, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 2 2, dequantChunk y (selByte L g sc 2))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3250).filter fun r => !([2652] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 2) sc ++
      [(rawReg 2 3, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 2 2 (hiSel L g) hy (hsc 4 (by decide))
      (hsc 5 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 411 = some (bits16 (byteAt sc 4)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 412 = some (bits16 (byteAt sc 5)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2652]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 2, raw load 4 (pc 3258), strict: the chunk run of step 3 to store 3. -/
theorem seg_3258 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 2 4)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 2 4).pc + 1)
      ((rawReg 2 4, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 2) sc ++ halfFacts 2 3 y))) 3274
      (Control.facts P L g { c with site := .store 2 3 } ++
        ((scaleFacts (scBase 2) sc ++ [(rawReg 2 4, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 2 3, dequantChunk y (selByte L g sc 3))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3274).filter fun r => !([2662] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 2) sc ++
      [(rawReg 2 4, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 2 3 (hiSel L g) hy (hsc 6 (by decide))
      (hsc 7 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 409 = some (bits16 (byteAt sc 6)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 410 = some (bits16 (byteAt sc 7)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2662]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 2, raw load 5 (pc 3282), strict: the chunk run of step 4 to store 4. -/
theorem seg_3282 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 2 5)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 2 5).pc + 1)
      ((rawReg 2 5, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 2) sc ++ halfFacts 2 4 y))) 3298
      (Control.facts P L g { c with site := .store 2 4 } ++
        ((scaleFacts (scBase 2) sc ++ [(rawReg 2 5, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 2 4, dequantChunk y (selByte L g sc 4))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3298).filter fun r => !([2672] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 2) sc ++
      [(rawReg 2 5, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 2 4 (hiSel L g) hy (hsc 8 (by decide))
      (hsc 9 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 407 = some (bits16 (byteAt sc 8)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 408 = some (bits16 (byteAt sc 9)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2672]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 2, raw load 6 (pc 3306), strict: the chunk run of step 5 to store 5. -/
theorem seg_3306 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 2 6)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 2 6).pc + 1)
      ((rawReg 2 6, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 2) sc ++ halfFacts 2 5 y))) 3322
      (Control.facts P L g { c with site := .store 2 5 } ++
        ((scaleFacts (scBase 2) sc ++ [(rawReg 2 6, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 2 5, dequantChunk y (selByte L g sc 5))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3322).filter fun r => !([2682] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 2) sc ++
      [(rawReg 2 6, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 2 5 (hiSel L g) hy (hsc 10 (by decide))
      (hsc 11 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 405 = some (bits16 (byteAt sc 10)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 406 = some (bits16 (byteAt sc 11)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2682]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 2, raw load 7 (pc 3330), strict: the chunk run of step 6 to store 6. -/
theorem seg_3330 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 2 7)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 2 7).pc + 1)
      ((rawReg 2 7, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 2) sc ++ halfFacts 2 6 y))) 3346
      (Control.facts P L g { c with site := .store 2 6 } ++
        ((scaleFacts (scBase 2) sc ++ [(rawReg 2 7, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 2 6, dequantChunk y (selByte L g sc 6))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3346).filter fun r => !([2692] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 2) sc ++
      [(rawReg 2 7, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 2 6 (hiSel L g) hy (hsc 12 (by decide))
      (hsc 13 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 403 = some (bits16 (byteAt sc 12)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 404 = some (bits16 (byteAt sc 13)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2692]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 2, store 6 (pc 3346), strict: the certified halfword split of word 7, then the chunk run of
step 7 to store 7. -/
theorem seg_3346 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 2 6)
    (sc : Nat) (hsc : ScOk sc) (x : Nat) (hx : WordOk x) (ch : Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 2 6).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 2) sc ++
        [(rawReg 2 7, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 2 6, ch)])) 3369
      (Control.facts P L g { c with site := .store 2 7 } ++
        [(chunkReg 2 7, dequantChunk x (selByte L g sc 7))]) := by
  have hsplit := rawSplit (L := L) (g := g) 2 7
    (H := scaleFacts (scBase 2) sc ++
      [(Regs.dequantScaleHigh, .pred (hiSel L g)),
        (Regs.reg_store_51_addr, Control.valueOf P L g c Regs.reg_store_51_addr)]) hx.2 (by
        simp only [scaleFacts, List.map_append, List.map_cons, List.map_nil]
        decide +kernel)
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3369).filter fun r => !([2702] : List Nat).contains r)
        (Control.valueOf P L g c)) rulesFrame
    (SegD.of_seg ((hsplit.weaken_end ?_).comp
      (chunkSeg (L := L) (g := g) 2 7 (hiSel L g) hx.1 (hsc 14 (by decide))
        (hsc 15 (by decide))
        (Control.r2014W L g c.sb))))
    rfl (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    rw [holds_append, holds_append] at hR
    obtain ⟨h1, hS, hp, ha, -⟩ := hR
    obtain ⟨e0, e1, e2, e3, -⟩ := h1
    exact ⟨hp, e0, e1, e2, e3, holds_mem hS (by simp [scaleFacts, scBase, scaleLo]),
      holds_mem hS (by simp [scaleFacts, scBase, scaleLo]), ha, trivial⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hCtl
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hCtl
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    exact (holds_append _ _ _).mpr ⟨⟨h0,
      (holds_append _ _ _).mpr ⟨hS, hp, ha, trivial⟩⟩,
      holds_sub hCtl (ctl_sub hc (by decide +kernel))⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hFR⟩ := hR
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2702]) hFR ?_, hch, trivial⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 3, the scale load (pc 3370), strict: the scale-byte extraction to raw load 0,
with the control facts of the successor. -/
theorem seg_3370 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .scale 3)
    (w0 w1 w2 w3 : Nat) (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32)
    (h3 : w3 < 2 ^ 32) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.scale 3).pc + 1)
      ([2858, 2859, 2860, 2861].zip (words [w0, w1, w2, w3]) ++ Control.facts P L g c) 3404
      (Control.facts P L g { c with site := .raw 3 0, el := 0, ac := [] } ++
        scaleFacts (scBase 3) (scWord w0 w1 w2 w3)) := by
  have hseg := scaleLoadSeg (L := L) (g := g) 3 w0 w1 w2 w3 h0 h1 h2 h3
    (Control.r2014W L g c.sb) 0
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3404).filter fun r => !([2712] : List Nat).contains r)
      (Control.valueOf P L g c)) rulesFrame
    (SegD.of_seg hseg) rfl (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc)
    trivial ?_ ?_
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨e0, e1, e2, e3, -⟩, hC⟩ := hR
    have hbase : R 2472 = some (Control.valueOf P L g c 2472) :=
      holds_mem hC (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by
        rw [hc]; decide +kernel))
    exact (holds_append _ _ _).mpr ⟨⟨e0, e1, e2, e3, hbase, trivial⟩,
      holds_sub hC (ctl_sub hc (by decide +kernel))⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hSc⟩, hH⟩ := hR
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2712]) hH ?_, hSc⟩
    intro j hj
    have he : j = 2712 := by simpa using hj
    subst j
    exact hA

/-- Row 3, raw load 0 (pc 3404), strict: the certified halfword split to raw load 1. -/
theorem seg_3404 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 3 0)
    (sc x : Nat) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 3 0).pc + 1)
      ((rawReg 3 0, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ scaleFacts (scBase 3) sc)) 3412
      (Control.facts P L g { c with site := .raw 3 1 } ++
        (scaleFacts (scBase 3) sc ++ halfFacts 3 0 x)) := by
  have h := rawSplit (L := L) (g := g) 3 0
    (H := Control.facts P L g { c with site := .raw 3 1 } ++
      scaleFacts (scBase 3) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append] at hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 3 1).pc) (val := Control.valueOf P L g c) hR.1
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hR.2⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 3, store 0 (pc 3427), strict: the certified halfword split of word 1 to raw load 2. -/
theorem seg_3427 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 3 0)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 3 0).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 3) sc ++
        [(rawReg 3 1, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 3 0, ch)])) 3435
      (Control.facts P L g { c with site := .raw 3 2 } ++
        (scaleFacts (scBase 3) sc ++ halfFacts 3 1 x)) := by
  have h := rawSplit (L := L) (g := g) 3 1
    (H := Control.facts P L g { c with site := .raw 3 2 } ++
      scaleFacts (scBase 3) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 3 2).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 3, store 1 (pc 3451), strict: the certified halfword split of word 2 to raw load 3. -/
theorem seg_3451 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 3 1)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 3 1).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 3) sc ++
        [(rawReg 3 2, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 3 1, ch)])) 3459
      (Control.facts P L g { c with site := .raw 3 3 } ++
        (scaleFacts (scBase 3) sc ++ halfFacts 3 2 x)) := by
  have h := rawSplit (L := L) (g := g) 3 2
    (H := Control.facts P L g { c with site := .raw 3 3 } ++
      scaleFacts (scBase 3) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 3 3).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 3, store 2 (pc 3475), strict: the certified halfword split of word 3 to raw load 4. -/
theorem seg_3475 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 3 2)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 3 2).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 3) sc ++
        [(rawReg 3 3, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 3 2, ch)])) 3483
      (Control.facts P L g { c with site := .raw 3 4 } ++
        (scaleFacts (scBase 3) sc ++ halfFacts 3 3 x)) := by
  have h := rawSplit (L := L) (g := g) 3 3
    (H := Control.facts P L g { c with site := .raw 3 4 } ++
      scaleFacts (scBase 3) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 3 4).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 3, store 3 (pc 3499), strict: the certified halfword split of word 4 to raw load 5. -/
theorem seg_3499 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 3 3)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 3 3).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 3) sc ++
        [(rawReg 3 4, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 3 3, ch)])) 3507
      (Control.facts P L g { c with site := .raw 3 5 } ++
        (scaleFacts (scBase 3) sc ++ halfFacts 3 4 x)) := by
  have h := rawSplit (L := L) (g := g) 3 4
    (H := Control.facts P L g { c with site := .raw 3 5 } ++
      scaleFacts (scBase 3) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 3 5).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 3, store 4 (pc 3523), strict: the certified halfword split of word 5 to raw load 6. -/
theorem seg_3523 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 3 4)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 3 4).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 3) sc ++
        [(rawReg 3 5, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 3 4, ch)])) 3531
      (Control.facts P L g { c with site := .raw 3 6 } ++
        (scaleFacts (scBase 3) sc ++ halfFacts 3 5 x)) := by
  have h := rawSplit (L := L) (g := g) 3 5
    (H := Control.facts P L g { c with site := .raw 3 6 } ++
      scaleFacts (scBase 3) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 3 6).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 3, store 5 (pc 3547), strict: the certified halfword split of word 6 to raw load 7. -/
theorem seg_3547 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 3 5)
    (sc x : Nat) (ch : Value) (hx : x < 2 ^ 64) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 3 5).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 3) sc ++
        [(rawReg 3 6, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 3 5, ch)])) 3555
      (Control.facts P L g { c with site := .raw 3 7 } ++
        (scaleFacts (scBase 3) sc ++ halfFacts 3 6 x)) := by
  have h := rawSplit (L := L) (g := g) 3 6
    (H := Control.facts P L g { c with site := .raw 3 7 } ++
      scaleFacts (scBase 3) sc) hx (by
        simp only [factsFrom, scaleFacts, List.map_append, List.map_map, Function.comp_def,
          List.map_cons, List.map_nil]
        decide +kernel)
  refine ⟨7, (h.weaken_start ?_).weaken_end ?_⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hCtl' := holds_factsFrom_mono (live := Control.ctlLive c.site.pc)
      (live' := Control.ctlLive (Site.raw 3 7).pc) (val := Control.valueOf P L g c) hCtl
      (by rw [hc]; decide +kernel)
    exact ⟨h0, (holds_append _ _ _).mpr ⟨hCtl', hS⟩⟩
  · intro R hR
    rw [holds_append, holds_append] at hR ⊢
    exact ⟨hR.2.1, hR.2.2, hR.1⟩

/-- Row 3, raw load 1 (pc 3412), strict: the chunk run of step 0 to store 0. -/
theorem seg_3412 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 3 1)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 3 1).pc + 1)
      ((rawReg 3 1, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 3) sc ++ halfFacts 3 0 y))) 3427
      (Control.facts P L g { c with site := .store 3 0 } ++
        ((scaleFacts (scBase 3) sc ++ [(rawReg 3 1, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 3 0, dequantChunk y (selByte L g sc 0))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3427).filter fun r => !([] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 3) sc ++
      [(rawReg 3 1, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 3 0 (hiSel L g) hy (hsc 0 (by decide))
      (hsc 1 (by decide)) (Word.addi (Control.r2014W L g c.sb) 6144))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2712 = some (Control.valueOf P L g c 2712) := holds_mem hC
      (mem_factsFrom (show 2712 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 439 = some (bits16 (byteAt sc 0)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 440 = some (bits16 (byteAt sc 1)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := []) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    exact absurd hr (by simp)

/-- Row 3, raw load 2 (pc 3435), strict: the chunk run of step 1 to store 1. -/
theorem seg_3435 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 3 2)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 3 2).pc + 1)
      ((rawReg 3 2, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 3) sc ++ halfFacts 3 1 y))) 3451
      (Control.facts P L g { c with site := .store 3 1 } ++
        ((scaleFacts (scBase 3) sc ++ [(rawReg 3 2, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 3 1, dequantChunk y (selByte L g sc 1))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3451).filter fun r => !([2722] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 3) sc ++
      [(rawReg 3 2, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 3 1 (hiSel L g) hy (hsc 2 (by decide))
      (hsc 3 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 437 = some (bits16 (byteAt sc 2)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 438 = some (bits16 (byteAt sc 3)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2722]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 3, raw load 3 (pc 3459), strict: the chunk run of step 2 to store 2. -/
theorem seg_3459 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 3 3)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 3 3).pc + 1)
      ((rawReg 3 3, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 3) sc ++ halfFacts 3 2 y))) 3475
      (Control.facts P L g { c with site := .store 3 2 } ++
        ((scaleFacts (scBase 3) sc ++ [(rawReg 3 3, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 3 2, dequantChunk y (selByte L g sc 2))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3475).filter fun r => !([2732] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 3) sc ++
      [(rawReg 3 3, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 3 2 (hiSel L g) hy (hsc 4 (by decide))
      (hsc 5 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 435 = some (bits16 (byteAt sc 4)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 436 = some (bits16 (byteAt sc 5)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2732]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 3, raw load 4 (pc 3483), strict: the chunk run of step 3 to store 3. -/
theorem seg_3483 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 3 4)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 3 4).pc + 1)
      ((rawReg 3 4, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 3) sc ++ halfFacts 3 3 y))) 3499
      (Control.facts P L g { c with site := .store 3 3 } ++
        ((scaleFacts (scBase 3) sc ++ [(rawReg 3 4, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 3 3, dequantChunk y (selByte L g sc 3))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3499).filter fun r => !([2742] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 3) sc ++
      [(rawReg 3 4, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 3 3 (hiSel L g) hy (hsc 6 (by decide))
      (hsc 7 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 433 = some (bits16 (byteAt sc 6)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 434 = some (bits16 (byteAt sc 7)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2742]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 3, raw load 5 (pc 3507), strict: the chunk run of step 4 to store 4. -/
theorem seg_3507 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 3 5)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 3 5).pc + 1)
      ((rawReg 3 5, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 3) sc ++ halfFacts 3 4 y))) 3523
      (Control.facts P L g { c with site := .store 3 4 } ++
        ((scaleFacts (scBase 3) sc ++ [(rawReg 3 5, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 3 4, dequantChunk y (selByte L g sc 4))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3523).filter fun r => !([2752] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 3) sc ++
      [(rawReg 3 5, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 3 4 (hiSel L g) hy (hsc 8 (by decide))
      (hsc 9 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 431 = some (bits16 (byteAt sc 8)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 432 = some (bits16 (byteAt sc 9)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2752]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 3, raw load 6 (pc 3531), strict: the chunk run of step 5 to store 5. -/
theorem seg_3531 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 3 6)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 3 6).pc + 1)
      ((rawReg 3 6, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 3) sc ++ halfFacts 3 5 y))) 3547
      (Control.facts P L g { c with site := .store 3 5 } ++
        ((scaleFacts (scBase 3) sc ++ [(rawReg 3 6, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 3 5, dequantChunk y (selByte L g sc 5))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3547).filter fun r => !([2762] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 3) sc ++
      [(rawReg 3 6, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 3 5 (hiSel L g) hy (hsc 10 (by decide))
      (hsc 11 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 429 = some (bits16 (byteAt sc 10)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 430 = some (bits16 (byteAt sc 11)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2762]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 3, raw load 7 (pc 3555), strict: the chunk run of step 6 to store 6. -/
theorem seg_3555 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .raw 3 7)
    (sc : Nat) (hsc : ScOk sc) (y : Nat) (hy : RawOk y) (x : Nat) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.raw 3 7).pc + 1)
      ((rawReg 3 7, .bits 64 (BitVec.ofNat 64 x)) ::
        (Control.facts P L g c ++ (scaleFacts (scBase 3) sc ++ halfFacts 3 6 y))) 3571
      (Control.facts P L g { c with site := .store 3 6 } ++
        ((scaleFacts (scBase 3) sc ++ [(rawReg 3 7, .bits 64 (BitVec.ofNat 64 x))]) ++
          [(chunkReg 3 6, dequantChunk y (selByte L g sc 6))])) := by
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3571).filter fun r => !([2772] : List Nat).contains r)
        (Control.valueOf P L g c) ++ (scaleFacts (scBase 3) sc ++
      [(rawReg 3 7, .bits 64 (BitVec.ofNat 64 x))])) rulesFrame
    (SegD.of_seg (chunkSeg (L := L) (g := g) 3 6 (hiSel L g) hy (hsc 12 (by decide))
      (hsc 13 (by decide)) (Control.r2014W L g c.sb))) rfl
    (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    obtain ⟨h0, hR⟩ := hR
    rw [holds_append, holds_append] at hR
    obtain ⟨hC, hS, e0, e1, e2, e3, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hC
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hC
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have hl : R 427 = some (bits16 (byteAt sc 12)) := holds_mem hS (by simp [scaleFacts, scBase])
    have hh : R 428 = some (bits16 (byteAt sc 13)) := holds_mem hS (by simp [scaleFacts, scBase])
    exact (holds_append _ _ _).mpr ⟨⟨hp, e0, e1, e2, e3, hl, hh, ha, trivial⟩,
      (holds_append _ _ _).mpr ⟨holds_sub hC (ctl_sub hc (by decide +kernel)),
        (holds_append _ _ _).mpr ⟨hS, h0, trivial⟩⟩⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hH⟩ := hR
    rw [holds_append] at hH
    obtain ⟨hFR, hSR⟩ := hH
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2772]) hFR ?_,
      (holds_append _ _ _).mpr ⟨hSR, hch, trivial⟩⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

/-- Row 3, store 6 (pc 3571), strict: the certified halfword split of word 7, then the chunk run of
step 7 to store 7. -/
theorem seg_3571 (P : Params) (L : Launch) (g : Nat) (c : Control.D) (hc : c.site = .store 3 6)
    (sc : Nat) (hsc : ScOk sc) (x : Nat) (hx : WordOk x) (ch : Value) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.store 3 6).pc + 1)
      (Control.facts P L g c ++ ((scaleFacts (scBase 3) sc ++
        [(rawReg 3 7, .bits 64 (BitVec.ofNat 64 x))]) ++ [(chunkReg 3 6, ch)])) 3594
      (Control.facts P L g { c with site := .store 3 7 } ++
        [(chunkReg 3 7, dequantChunk x (selByte L g sc 7))]) := by
  have hsplit := rawSplit (L := L) (g := g) 3 7
    (H := scaleFacts (scBase 3) sc ++
      [(Regs.dequantScaleHigh, .pred (hiSel L g)),
        (Regs.reg_store_51_addr, Control.valueOf P L g c Regs.reg_store_51_addr)]) hx.2 (by
        simp only [scaleFacts, List.map_append, List.map_cons, List.map_nil]
        decide +kernel)
  refine SegD.strict (frameLocalSegment
    (H := factsFrom ((Control.ctlLive 3594).filter fun r => !([2782] : List Nat).contains r)
        (Control.valueOf P L g c)) rulesFrame
    (SegD.of_seg ((hsplit.weaken_end ?_).comp
      (chunkSeg (L := L) (g := g) 3 7 (hiSel L g) hx.1 (hsc 14 (by decide))
        (hsc 15 (by decide))
        (Control.r2014W L g c.sb))))
    rfl (by kernel_rfl) (by kernel_rfl) fun _ _ => noSegments.segFreePc) trivial ?_ ?_
  · intro R hR
    rw [holds_append, holds_append] at hR
    obtain ⟨h1, hS, hp, ha, -⟩ := hR
    obtain ⟨e0, e1, e2, e3, -⟩ := h1
    exact ⟨hp, e0, e1, e2, e3, holds_mem hS (by simp [scaleFacts, scBase, scaleLo]),
      holds_mem hS (by simp [scaleFacts, scBase, scaleLo]), ha, trivial⟩
  · intro R hR
    rw [holds_append, holds_append, holds_append] at hR
    obtain ⟨hCtl, ⟨hS, h0, -⟩, -⟩ := hR
    have hp : R 134 = some (.pred (hiSel L g)) := holds_mem hCtl
      (mem_factsFrom (show 134 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    have ha : R 2472 = some (Control.valueOf P L g c 2472) := holds_mem hCtl
      (mem_factsFrom (show 2472 ∈ Control.ctlLive c.site.pc by rw [hc]; decide +kernel))
    exact (holds_append _ _ _).mpr ⟨⟨h0,
      (holds_append _ _ _).mpr ⟨hS, hp, ha, trivial⟩⟩,
      holds_sub hCtl (ctl_sub hc (by decide +kernel))⟩
  · intro R hR
    rw [holds_append] at hR
    obtain ⟨⟨hA, hch, -⟩, hFR⟩ := hR
    refine (holds_append _ _ _).mpr ⟨holds_ctl_split (W := [2782]) hFR ?_, hch, trivial⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    exact hA

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

section

public section

/-! # Warpgroup 2's block counter

The block count of a padded total of at least 64 (`blocks_pos`: between `1` and `2 ^ 26`, and the
counter's first word `-R`), and the counter after block `i` (`cnt_next`): the next block's word,
and the back-edge's test is `i + 1 ≠ R`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- A 32-bit word whose signed value is at least 64 is a word in `[64, 2 ^ 31)`. -/
theorem word_ge64 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) (h : scmpi .lt .s x 64 = false) :
    64 ≤ x.toNat ∧ x.toNat < 2 ^ 31 := by
  simp only [scmpi, PTX.compare, r32, truncBits, i32, toSigned, BitVec.toNat_ofNat,
    BitVec.toNat_ofInt, decide_eq_false_iff_not] at h
  split_ifs at h <;> omega

/-- **The block count** of a padded total of at least 64, and the counter's first word. -/
theorem blocks_pos {l0 l1 : BitVec 64} (h : scmpi .lt .s (r57 l0 l1) 64 = false) :
    1 ≤ rounds l0 l1 ∧ rounds l0 l1 < 2 ^ 26 ∧
      neg32 (nblk l0 l1) = W ((2 ^ 32 - rounds l0 l1 + 0) % 2 ^ 32) := by
  have hx : (r57 l0 l1).toNat < 2 ^ 32 := by
    simp only [r57, add32, truncBits, BitVec.toNat_ofNat]; omega
  obtain ⟨h1, h2⟩ := word_ge64 hx h
  have hn : nblk l0 l1 = W ((r57 l0 l1).toNat / 64) := by
    unfold nblk
    rw [show r57 l0 l1 = W (r57 l0 l1).toNat by simp [W]]
    w32_norm
  simp only [rounds, h, Bool.false_eq_true, ↓reduceIte, hn]
  rw [toNat_W (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [neg32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_neg]
  omega

/-- **The counter after block `i`** of `R`: block `i + 1`'s word, and the back-edge is taken
exactly when `i + 1 ≠ R`. -/
theorem cnt_next {i R : Nat} (hr : i < R) (hR : R < 2 ^ 26) :
    addi (W ((2 ^ 32 - R + i) % 2 ^ 32)) 1 = W ((2 ^ 32 - R + (i + 1)) % 2 ^ 32) ∧
      scmpi .ne .b (addi (W ((2 ^ 32 - R + i) % 2 ^ 32)) 1) 0 = decide (i + 1 ≠ R) := by
  have ha : addi (W ((2 ^ 32 - R + i) % 2 ^ 32)) 1 = W ((2 ^ 32 - R + (i + 1)) % 2 ^ 32) := by
    rw [addi_Wm (by omega) (by omega)]
    congr 1
    simp only [Int.toNat_one]
    omega
  refine ⟨ha, ?_⟩
  rw [ha, scmpi_ne_b_W (by omega) (by omega) (by omega)]
  simp only [Int.toNat_zero, decide_eq_decide]
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

-- domain: valid-rows
public section

/-! # The strict step at the sites whose successors have no data facts

`quiet_stepFor`: the set-up, the polls, the fence, the arrivals, the barrier and the last store of
a row take the strict step of the control machine at the erased state (`stepAt_<site>S`,
`Over.stepFor_quiet`). `stepFor_el0`: a site that is no scale load has its only element. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- A state of a site that is no scale load has element `0`. -/
theorem el_zero {d : D} (hs : ∀ r, d.c.site ≠ .scale r) (hi : (sites P L g w).inv d) :
    d.c.el = 0 := by
  have h : d.c.el < Control.elems d.c.site := hi
  have h1 : Control.elems d.c.site = 1 := by
    unfold Control.elems
    split
    · rename_i r hr; exact absurd hr (hs r)
    · rfl
  omega

/-- The strict step of a site with one element from its step at element `0`. -/
theorem stepFor_el0 {d : D} {e : Event} (hs : ∀ r, d.c.site ≠ .scale r)
    (h : d.c.el = 0 → (sites P L g w).StepFor d e) : (sites P L g w).StepFor d e :=
  fun {_ _} ins hat hi hc hf =>
    h (el_zero (P := P) (L := L) (g := g) (w := w) hs hi) ins hat hi hc hf

section
open PTX.V5

variable {mode : SafetyMode} {K : Kernel} {A : List Assumption}
  {C' C : SiteMachine mode K A L g} {er : C'.D → C.D} {DataAt : C'.D → TState → Prop}

/-- A strict control step lifts when the data predicate holds unconditionally at the successor. -/
private theorem quiet_stepFor_of_over (hO : V5.SiteMachine.Over C' C er DataAt)
    {d : C'.D} {e : Event}
    (hS : C.inv (er d) → C.StepFor (er d) e)
    (hq : ∀ d' t, C'.next d e = some (some d') → DataAt d' t) : C'.StepFor d e := by
  intro t u ins ha hi hc hf
  have hic := (hO.inv d).mp hi
  have hat := ((hO.atD d t).mp ha).1
  rw [hO.pc] at hc hf
  rcases hS hic ins hat hic hc hf with (hy | ⟨c', t', hy, hl, hat', hi'⟩) | ⟨hy, hd⟩
  · rcases hn : C'.next d e with _ | _ | d'
    · rw [hO.stop hn] at hy
      cases hy
    · exact .inl (.inl rfl)
    · rw [hO.next hn] at hy
      cases hy
  · rcases hn : C'.next d e with _ | _ | d'
    · rw [hO.stop hn] at hy
      cases hy
    · exact .inl (.inl rfl)
    · rw [hO.next hn] at hy
      obtain rfl := Option.some.inj (Option.some.inj hy)
      exact .inl (.inr ⟨d', t', rfl, hl, (hO.atD d' t').mpr ⟨hat', hq d' t' hn⟩,
        (hO.inv d').mpr hi'⟩)
  · rcases hn : C'.next d e with _ | _ | d'
    · exact .inr ⟨rfl, hd⟩
    · exact .inl (.inl rfl)
    · rw [hO.next hn] at hy
      cases hy

end

/-- **The strict step at a quiet site.** -/
theorem quiet_stepFor (hp : Pre P L m) (d : D) (hq : QuietSrc d.c.site) (e : Event) :
    (sites P L g w).StepFor d e := by
  have hqs : ∀ e d', (sites P L g w).next d e = some (some d') → dF L g d' = [] := by
    intro e d' hn
    obtain ⟨c', hc', hd⟩ := next_ctl hn
    exact dF_quiet (dataNext_c hd ▸ quiet_succ hc' hq)
  have key : ((Control.sites P L g w).inv d.c → (Control.sites P L g w).toInline.StepAt d.c) →
      (sites P L g w).StepFor d e := fun hS =>
    quiet_stepFor_of_over (siteOver P L g w)
      (fun h {t u} ins ha hi hc hf => (hS h).step ins ha hi hc hf)
      (fun d' _ hn => by
        rw [hqs e d' hn]
        trivial)
  have el0 : ∀ {s : Site}, d.c.site = s → (∀ r, s ≠ .scale r) →
      (Control.sites P L g w).inv d.c → d.c.el = 0 :=
    fun hs hn hi => el_zero (P := P) (L := L) (g := g) (w := w) (fun r h => hn r (hs ▸ h)) hi
  cases hs : d.c.site with
  | smr => apply key; intro hi; exact Control.stepAt_smrS hp d.c hs (el0 hs (by simp) hi)
  | lenA => apply key; intro hi; exact Control.stepAt_lenAS d.c hs (el0 hs (by simp) hi)
  | lenB => apply key; intro hi; exact Control.stepAt_lenBS d.c hs (el0 hs (by simp) hi)
  | wq => apply key; intro hi; exact Control.stepAt_wqS d.c hs (el0 hs (by simp) hi)
  | wraw => apply key; intro hi; exact Control.stepAt_wrawS d.c hs (el0 hs (by simp) hi)
  | wsv => apply key; intro hi; exact Control.stepAt_wsvS d.c hs (el0 hs (by simp) hi)
  | fpx => apply key; intro hi; exact Control.stepAt_fpxS d.c hs (el0 hs (by simp) hi)
  | arrD => apply key; intro hi; exact Control.stepAt_arrDS d.c hs (el0 hs (by simp) hi)
  | arrF => apply key; intro hi; exact Control.stepAt_arrFS d.c hs (el0 hs (by simp) hi)
  | bar => apply key; intro hi; exact Control.stepAt_barS d.c hs (el0 hs (by simp) hi)
  | exit => apply key; intro _; exact Control.stepAt_exitS d.c hs
  | scale r => exfalso; exact absurd hq (by simp [hs, QuietSrc])
  | raw r s => exfalso; exact absurd hq (by simp [hs, QuietSrc])
  | store r s =>
    obtain rfl : s = 7 := Fin.ext (by simpa [QuietSrc, hs] using hq)
    apply key; intro hi; exact Control.stepAt_store7S r d.c hs (el0 hs (by simp) hi)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

public section

/-! # Warpgroup 2's reference invariant is kept by every step

`ref_step`: from a state with `Ref`, an event of the state's shape that the machine follows leads
to a state with `Ref` for the bumped counts (an undefined-behaviour event bumps the class `ub`,
after which `Ref` asks nothing). `ref_init`: the first state with no counts. The set-up's events
count nothing on the slots' barriers; in the loop the successful polls and the arrivals count one
on the slot's barrier (`bump_of`), which is the slot's next use (`uses_succ`), and the back-edge
starts block `i + 1` with the flipped slot and parity bits. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

theorem loc_inj {f f' : MbarFam} (h : MbarRow.loc L g f = MbarRow.loc L g f') : f = f' := by
  simp only [MbarRow.loc, mbarLoc, Loc.mk.injEq, Nat.add_left_cancel_iff, true_and] at h
  exact MbarFam.off_inj h

/-- The counts after an event of the role in class `c0` only. -/
theorem bump_of {e : Event} {c0 : Cnt} (hin : inRole e = true) (hk : kindOf e = some c0)
    (n : Cnt → Nat) : V5.SiteMachine.bump cls n e = fun c => n c + if c = c0 then 1 else 0 := by
  funext c
  simp only [V5.SiteMachine.bump, cls, hin, hk, Bool.true_and, Option.some.injEq, decide_eq_true_eq]
  by_cases h : c = c0
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The counts after an event in no class. -/
theorem bump_none {e : Event} (hk : kindOf e = none) (n : Cnt → Nat) :
    V5.SiteMachine.bump cls n e = n := by
  funext c
  simp [V5.SiteMachine.bump, cls, hk]

/-- Block `i` uses slot `i % 2` once more. -/
theorem uses_succ (b : Fin 2) (i : Nat) :
    uses b (i + 1) = uses b i + if b = MbarRow.slot2 i then 1 else 0 := by
  fin_cases b <;> simp [uses, MbarRow.slot2, Fin.ext_iff] <;> split_ifs <;> omega

/-- A set-up state's invariant from the set-up's counts. -/
theorem ref_setup {d : D} {n : Cnt → Nat} (hq : n (.acq (MbarRow.loc L g .qUtccp)) = 0)
    (hs : ∀ b, SlotCounts L g n b 0 0 0 0)
    (hd : d.site = .lenA ∨ d.site = .lenB ∨ d.site = .wq) : Ref L g d n := by
  intro _
  rcases hd with h | h | h <;> rw [h]
  · exact ⟨hq, hs⟩
  · exact ⟨hq, hs⟩
  · exact ⟨hq, hs⟩

/-- A loop state's invariant from its block words and counts at block `i`. -/
theorem ref_loop {d : D} {n : Cnt → Nat} {i : Nat} (hw : LoopWords d i) (h : LoopCounts L g d n i)
    (hd : d.site ≠ .smr ∧ d.site ≠ .lenA ∧ d.site ≠ .lenB ∧ d.site ≠ .wq ∧ d.site ≠ .bar ∧
      d.site ≠ .exit) : Ref L g d n := by
  intro _
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  cases site <;> first | exact ⟨i, hw, h⟩ | contradiction

/-- The closing barrier's invariant: every slot count is its uses among all blocks. -/
theorem ref_bar {d : D} {n : Cnt → Nat} (hd : d.site = .bar)
    (h : ∀ b, SlotCounts L g n b (uses b (rounds d.l0 d.l1)) (uses b (rounds d.l0 d.l1))
      (uses b (rounds d.l0 d.l1)) (uses b (rounds d.l0 d.l1))) : Ref L g d n := by
  intro _
  rw [hd]
  exact h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Warpgroup 2's local time

The role's states in the order of its events (`place`): the set-up's sites at `0`–`3` (the Q poll
`wq` at `3`), block `i`'s sites at `deqBlk0 + stride * i + idx` (`Site.idx`: the raw-ready poll `0`,
the SV-done poll `1`, row `r`'s scale load at `2 + 20 r` plus its element (at most `3`), its raw
loads and stores in program order from `6 + 20 r`, the fence `82`, the arrivals `83` and `84`), the
closing barrier at glued `endSlot` (`Lib/Slots.lean`) and the exit after it. The block of a loop
state is read off its counter (`blk`: `cnt + R` modulo `2 ^ 32`; `blk_eq`: block `i` under the block
words). The glued table (`Common/Time.lean`) places the role at `idleBase + 29 + place`, so the Q
poll is at `qUtccpSlot`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- A raw load's place in its row after the scale load. -/
@[expose]
def rawI (s : Fin 8) : Nat := if s.val = 0 then 0 else 2 * s.val - 1
/-- A store's place in its row after the scale load. -/
@[expose]
def storeI (s : Fin 8) : Nat := if s.val = 7 then 15 else 2 * s.val + 2

/-- A loop site's place in its block. -/
@[expose]
def Site.idx : Site → Nat
  | .wraw => 0
  | .wsv => 1
  | .scale r => 2 + 20 * r.val
  | .raw r s => 6 + 20 * r.val + rawI s
  | .store r s => 6 + 20 * r.val + storeI s
  | .fpx => 82
  | .arrD => 83
  | .arrF => 84
  | _ => 0

/-- A loop site (not a set-up site, the barrier or the exit). -/
@[expose]
def Site.inLoop : Site → Bool
  | .smr | .lenA | .lenB | .wq | .bar | .exit => false
  | _ => true

/-- The element of a scale load read so far (at most `3`); `0` elsewhere. -/
@[expose]
def elOff (d : D) : Nat :=
  match d.site with
  | .scale _ => min d.el 3
  | _ => 0

/-- The block of a loop state: its counter plus the block count, modulo `2 ^ 32`. -/
@[expose]
def blk (d : D) : Nat := (d.cnt.toNat + rounds d.l0 d.l1) % 2 ^ 32

/-- The local place of the closing barrier: glued `endSlot`. -/
@[expose]
def endPlace : Nat := endSlot - deqOrg

/-- **The place of a state** in the role's order. -/
@[expose]
def place (d : D) : Nat :=
  match d.site with
  | .smr => 0
  | .lenA => 1
  | .lenB => 2
  | .wq => 3
  | .bar => endPlace
  | .exit => endPlace + 1
  | _ => deqBlk0 + stride * blk d + d.site.idx + elOff d

/-- **The local time of a state**: its place. -/
@[expose]
def time (d : D) : Nat := place d

theorem idx_le (s : Site) : s.idx ≤ 84 := by
  cases s with
  | raw r s => have := r.isLt; have := s.isLt; simp only [Site.idx, rawI]; split_ifs <;> omega
  | store r s => have := r.isLt; have := s.isLt; simp only [Site.idx, storeI]; split_ifs <;> omega
  | scale r => have := r.isLt; simp only [Site.idx]; omega
  | _ => simp only [Site.idx]; omega

theorem elOff_le (d : D) : elOff d ≤ 3 := by
  unfold elOff; split <;> omega

/-- **A loop site's place in its block is before the arrivals** (`deqArrD = 83`). -/
theorem idx_el_le (d : D) (hD : d.site ≠ .arrD) (hF : d.site ≠ .arrF) :
    d.site.idx + elOff d ≤ 82 := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases s with
  | arrD => exact absurd rfl hD
  | arrF => exact absurd rfl hF
  | raw r s =>
    have := r.isLt; have := s.isLt
    simp only [Site.idx, rawI, elOff]; split_ifs <;> omega
  | store r s =>
    have := r.isLt; have := s.isLt
    simp only [Site.idx, storeI, elOff]; split_ifs <;> omega
  | scale r => have := r.isLt; simp only [Site.idx, elOff]; omega
  | _ => simp only [Site.idx, elOff]; omega

/-- The place of a loop state. -/
theorem place_loop {d : D} (h : d.site.inLoop = true) :
    place d = deqBlk0 + stride * blk d + d.site.idx + elOff d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases s <;> first | rfl | cases h

/-- **Block `i`'s counter is read as block `i`.** -/
theorem blk_eq {d : D} {i : Nat} (hw : LoopWords d i) : blk d = i := by
  obtain ⟨hi, hR, hc⟩ := hw
  unfold blk
  rw [hc, toNat_W (by omega)]
  omega

/-- The block count is below `2 ^ 26`. -/
theorem rounds_lt (l0 l1 : BitVec 64) : rounds l0 l1 < 2 ^ 26 := by
  cases h : scmpi .lt .s (r57 l0 l1) 64
  · exact (blocks_pos h).2.1
  · simp [rounds, h]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Every state of warpgroup 2's control machine steps

`stepAt`: the obligation of every state, by its site, under `Pre` (the set-up's parameter
loads). -/

/-! # Warpgroup 2's obligations in row 0 of a block (pcs 2695–2919)

The scale load (`scale 0`, four elements), the eight raw-word loads (`raw 0 s`, any payload
continues) and the eight chunk stores (`store 0 s`); the float runs between them write data
registers only and are havocked, the chunk addresses are stepped exactly. -/

/-! # Warpgroup 2's obligations in row 2 of a block (pcs 3145–3369)

The scale load (`scale 2`, four elements), the eight raw-word loads (`raw 2 s`, any payload
continues) and the eight chunk stores (`store 2 s`); the float runs between them write data
registers only and are havocked, the chunk addresses are stepped exactly. -/

/-! # Warpgroup 2's obligations in row 1 of a block (pcs 2920–3144)

The scale load (`scale 1`, four elements), the eight raw-word loads (`raw 1 s`, any payload
continues) and the eight chunk stores (`store 1 s`); the float runs between them write data
registers only and are havocked, the chunk addresses are stepped exactly. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The scale load of row 1, element by element. -/
theorem stepAt_scale1 (d : D) (hs : d.site = .scale 1) : (sites P L g w).StepAt d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  dsimp only at hs; subst hs
  refine scaleAt rfl (by rfl) Shard5.code_load_54 rfl rfl rfl rfl rfl (by decide +kernel) ?_
  dq_seg

/-- The raw-word loads of row 1. -/
theorem stepAt_raw1 (d : D) (s : Fin 8) (hs : d.site = .raw 1 s) :
    (sites P L g w).StepAt d := by
  dq_site
  fin_cases s
  · raw_at Shard5.code_load_55
  · raw_at Shard5.code_load_56
  · raw_at Shard5.code_load_57
  · raw_at Shard5.code_load_58
  · raw_at Shard5.code_load_59
  · raw_at Shard5.code_load_60
  · raw_at Shard6.code_load_61
  · raw_at Shard6.code_load_62

/-- The chunk stores of row 1. -/
theorem stepAt_store1 (d : D) (s : Fin 8) (hs : d.site = .store 1 s) :
    (sites P L g w).StepAt d := by
  dq_site
  fin_cases s
  · st_at Shard5.code_store_59
  · st_at Shard5.code_store_60
  · st_at Shard5.code_store_61
  · st_at Shard5.code_store_62
  · st_at Shard6.code_store_63
  · st_at Shard6.code_store_64
  · st_at Shard6.code_store_65
  · st_at Shard6.code_store_66

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The scale load of row 2, element by element. -/
theorem stepAt_scale2 (d : D) (hs : d.site = .scale 2) : (sites P L g w).StepAt d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  dsimp only at hs; subst hs
  refine scaleAt rfl (by rfl) Shard6.code_load_63 rfl rfl rfl rfl rfl (by decide +kernel) ?_
  dq_seg

/-- The raw-word loads of row 2. -/
theorem stepAt_raw2 (d : D) (s : Fin 8) (hs : d.site = .raw 2 s) :
    (sites P L g w).StepAt d := by
  dq_site
  fin_cases s
  · raw_at Shard6.code_load_64
  · raw_at Shard6.code_load_65
  · raw_at Shard6.code_load_66
  · raw_at Shard6.code_load_67
  · raw_at Shard6.code_load_68
  · raw_at Shard6.code_load_69
  · raw_at Shard6.code_load_70
  · raw_at Shard6.code_load_71

/-- The chunk stores of row 2. -/
theorem stepAt_store2 (d : D) (s : Fin 8) (hs : d.site = .store 2 s) :
    (sites P L g w).StepAt d := by
  dq_site
  fin_cases s
  · st_at Shard6.code_store_67
  · st_at Shard6.code_store_68
  · st_at Shard6.code_store_69
  · st_at Shard6.code_store_70
  · st_at Shard6.code_store_71
  · st_at Shard6.code_store_72
  · st_at Shard6.code_store_73
  · st_at Shard6.code_store_74

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The scale load of row 0, element by element. -/
theorem stepAt_scale0 (d : D) (hs : d.site = .scale 0) : (sites P L g w).StepAt d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  dsimp only at hs; subst hs
  refine scaleAt rfl (by rfl) Shard5.code_load_45 rfl rfl rfl rfl rfl (by decide +kernel) ?_
  dq_seg

/-- The raw-word loads of row 0. -/
theorem stepAt_raw0 (d : D) (s : Fin 8) (hs : d.site = .raw 0 s) :
    (sites P L g w).StepAt d := by
  dq_site
  fin_cases s
  · raw_at Shard5.code_load_46
  · raw_at Shard5.code_load_47
  · raw_at Shard5.code_load_48
  · raw_at Shard5.code_load_49
  · raw_at Shard5.code_load_50
  · raw_at Shard5.code_load_51
  · raw_at Shard5.code_load_52
  · raw_at Shard5.code_load_53

/-- The chunk stores of row 0. -/
theorem stepAt_store0 (d : D) (s : Fin 8) (hs : d.site = .store 0 s) :
    (sites P L g w).StepAt d := by
  dq_site
  fin_cases s
  · st_at Shard5.code_store_51
  · st_at Shard5.code_store_52
  · st_at Shard5.code_store_53
  · st_at Shard5.code_store_54
  · st_at Shard5.code_store_55
  · st_at Shard5.code_store_56
  · st_at Shard5.code_store_57
  · st_at Shard5.code_store_58

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control
open PTX PTX.Proof

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- The control steps of the V5 dequantization machine. -/
theorem siteSteps (hp : Pre P L m) (d : D) : (sites P L g w).StepAt d := by
  cases hs : d.site with
  | smr =>
    refine one_el (by rw [hs]; rfl) ?_
    exact (stepAt_smrS (w := w) hp { d with el := 0 } hs rfl).toDeferred
  | lenA =>
    exact one_el (by rw [hs]; rfl) ((stepAt_lenAS (w := w) { d with el := 0 } hs rfl).toDeferred)
  | lenB =>
    exact one_el (by rw [hs]; rfl) ((stepAt_lenBS (w := w) { d with el := 0 } hs rfl).toDeferred)
  | wq =>
    exact one_el (by rw [hs]; rfl) ((stepAt_wqS (w := w) { d with el := 0 } hs rfl).toDeferred)
  | wraw =>
    exact one_el (by rw [hs]; rfl) ((stepAt_wrawS (w := w) { d with el := 0 } hs rfl).toDeferred)
  | wsv =>
    exact one_el (by rw [hs]; rfl) ((stepAt_wsvS (w := w) { d with el := 0 } hs rfl).toDeferred)
  | scale r =>
    fin_cases r
    · exact stepAt_scale0 d hs
    · exact stepAt_scale1 d hs
    · exact stepAt_scale2 d hs
    · exact stepAt_scale3 d hs
  | raw r s =>
    fin_cases r
    · exact stepAt_raw0 d s hs
    · exact stepAt_raw1 d s hs
    · exact stepAt_raw2 d s hs
    · exact stepAt_raw3 d s hs
  | store r s =>
    fin_cases r
    · exact stepAt_store0 d s hs
    · exact stepAt_store1 d s hs
    · exact stepAt_store2 d s hs
    · exact stepAt_store3 d s hs
  | fpx =>
    exact one_el (by rw [hs]; rfl) ((stepAt_fpxS (w := w) { d with el := 0 } hs rfl).toDeferred)
  | arrD =>
    exact one_el (by rw [hs]; rfl) ((stepAt_arrDS (w := w) { d with el := 0 } hs rfl).toDeferred)
  | arrF =>
    exact one_el (by rw [hs]; rfl) ((stepAt_arrFS (w := w) { d with el := 0 } hs rfl).toDeferred)
  | bar =>
    exact one_el (by rw [hs]; rfl) ((stepAt_barS (w := w) { d with el := 0 } hs rfl).toDeferred)
  | exit => exact (stepAt_exitS (w := w) d hs).toDeferred

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control

end

section

public section

/-! # Warpgroup 2's termination measure

The measure of a state is its place capped at `top` (`measure`, at most `top`). Every step the
machine follows from a state with the reference invariant stays (a failed poll) or moves to a
later place (`place_next`); under the reference invariant every place is at most `top`
(`place_le`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

attribute [local simp] deqBlk0 endPlace endSlot deqOrg loopBase deqOff stride blockCap

/-- The largest place: the exit. -/
@[expose]
def top : Nat := endPlace + 1

/-- **Warpgroup 2's measure.** -/
@[expose]
def measure (d : D) : Nat := min (place d) top

theorem measure_le (d : D) : measure d ≤ top := Nat.min_le_right _ _

/-- A lower bound of the place by the site: the set-up's order, `4` after it. -/
@[expose]
def Site.lo : Site → Nat
  | .smr => 0
  | .lenA => 1
  | .lenB => 2
  | .wq => 3
  | _ => 4

theorem place_ge (d : D) : d.site.lo ≤ place d := by
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases s <;> simp only [place, Site.lo, deqBlk0, endPlace, endSlot, deqOrg, loopBase, deqOff,
    stride, blockCap] <;> omega

/-- **Every place is at most `top`** at a state with the reference invariant. -/
theorem place_le {d : D} {n : Cnt → Nat} (hJ : Ref L g d n) (h0 : n .ub = 0) : place d ≤ top := by
  have hR := rounds_lt d.l0 d.l1
  have hi := idx_le d.site
  have he := elOff_le d
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  have hJ' := hJ h0
  unfold top
  cases s <;> simp only [place, deqBlk0, endPlace, endSlot, deqOrg, loopBase, deqOff, stride,
    blockCap] at hR hi he ⊢ <;> try omega
  all_goals
    obtain ⟨i, hw, -⟩ := hJ'
    have hb := blk_eq hw
    obtain ⟨hlt, -⟩ := hw
    simp only at hb hlt hR ⊢
    rw [hb]
    omega

/-- A step between loop states of the same block. -/
theorem body_lt {d d' : D} (h : d.site.inLoop = true) (h' : d'.site.inLoop = true)
    (hl : d'.l0 = d.l0 ∧ d'.l1 = d.l1 ∧ d'.cnt = d.cnt)
    (hlt : d.site.idx + elOff d < d'.site.idx + elOff d') : place d < place d' := by
  obtain ⟨h0, h1, hc⟩ := hl
  rw [place_loop h, place_loop h']
  have hb : blk d' = blk d := by simp only [blk, h0, h1, hc]
  rw [hb]
  omega

/-- A raw load's and a store's successor are later loop sites of the row (or the fence). -/
theorem rawNext_lt (r : Fin 4) (s : Fin 8) :
    (Site.raw r s).idx < (rawNext r s).idx ∧ (rawNext r s).inLoop = true := by
  fin_cases r <;> fin_cases s <;> decide

theorem storeNext_lt (r : Fin 4) (s : Fin 8) :
    (Site.store r s).idx < (storeNext r s).idx ∧ (storeNext r s).inLoop = true := by
  fin_cases r <;> fin_cases s <;> decide

set_option hygiene false in
/-- A step inside the block: the two places by `body_lt`. -/
local macro "body" : tactic => `(tactic| (
  refine .inr (body_lt rfl ?_ ⟨rfl, rfl, rfl⟩ ?_) <;>
    simp only [Site.idx, elOff, rawI, storeI, Site.inLoop] <;> omega))

/-- **Every step the machine follows** stays at a failed poll or moves to a later place. -/
theorem place_next {d d' : D} {n : Cnt → Nat} {e : Event} (hJ : Ref L g d n) (h0 : n .ub = 0)
    (hn : succ P L g d e = some (some d')) : (d' = d ∧ e.counts = false) ∨ place d < place d' := by
  have hJ' := hJ h0
  obtain ⟨s, el, ac, l0, l1, cnt, sb, pb⟩ := d
  cases s with
  | smr =>
    have hge := place_ge d'
    simp only [succ, Option.some.injEq] at hn
    subst hn
    refine .inr (lt_of_lt_of_le ?_ hge)
    unfold afterSmr afterA
    split_ifs <;> simp [place, Site.lo]
  | lenA | lenB =>
    have hge := place_ge d'
    simp only [succ] at hn
    split at hn
    · unfold ncWordNext at hn
      split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        refine .inr (lt_of_lt_of_le ?_ hge)
        try unfold afterA
        try split_ifs
        all_goals simp [place, Site.lo]
      · simp at hn
      · simp at hn
    · simp at hn
  | wq =>
    simp only [succ] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs
      · refine .inr (lt_of_lt_of_le ?_ (place_ge _))
        unfold loopEntry
        split_ifs <;> simp [place, Site.lo]
      · exact .inl ⟨rfl, Event.counts_of_fail (by assumption) (by assumption)⟩
    · simp at hn
  | wraw | wsv =>
    simp only [succ, poll] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      split_ifs
      · body
      · exact .inl ⟨rfl, Event.counts_of_fail (by assumption) (by assumption)⟩
    · simp at hn
  | scale r =>
    simp only [succ] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      unfold scaleNext
      split_ifs with hel
      · refine .inr (body_lt rfl rfl ⟨rfl, rfl, rfl⟩ ?_)
        simp only [Site.idx, elOff]
        simp only at hel
        omega
      · body
    · simp at hn
  | raw r s =>
    simp only [succ, dataRd] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      obtain ⟨h1, h2⟩ := rawNext_lt r s
      exact .inr (body_lt rfl h2 ⟨rfl, rfl, rfl⟩ (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)))
    · simp at hn
  | store r s =>
    simp only [succ, Option.some.injEq] at hn
    subst hn
    obtain ⟨h1, h2⟩ := storeNext_lt r s
    exact .inr (body_lt rfl h2 ⟨rfl, rfl, rfl⟩ (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)))
  | fpx | arrD =>
    simp only [succ, Option.some.injEq] at hn
    subst hn
    body
  | arrF =>
    simp only [succ, Option.some.injEq] at hn
    subst hn
    obtain ⟨i, hw, -⟩ := hJ'
    have hb := blk_eq hw
    obtain ⟨hi, hR, hcnt⟩ := hw
    obtain ⟨c1, c2⟩ := cnt_next hi hR
    simp only at hi hR hcnt hb
    refine .inr ?_
    rw [place_loop rfl, hb]
    simp only [Site.idx, elOff]
    dsimp only [advance]
    rw [hcnt, c2]
    split_ifs with hlast
    · rw [place_loop rfl]
      have hb' : blk ⟨.wraw, el, ac, l0, l1, addi (W ((2 ^ 32 - rounds l0 l1 + i) % 2 ^ 32)) 1,
          !sb, pb != sb⟩ = i + 1 :=
        blk_eq ⟨by dsimp only; simp at hlast; omega, hR, by simp only [c1]⟩
      rw [hb']
      simp only [Site.idx, elOff, stride]
      omega
    · simp only [place, deqBlk0, endPlace, endSlot, deqOrg, loopBase, deqOff, stride, blockCap]
      simp at hlast
      omega
  | bar =>
    simp only [succ, Option.some.injEq] at hn
    subst hn
    exact .inr (by simp only [place]; omega)
  | exit => simp [succ] at hn

/-- **The measure along a step** between states with the reference invariant (no undefined
behaviour): it never falls and a counted event raises it. -/
theorem measure_step {d d' : D} {n n' : Cnt → Nat} {e : Event} (hJ : Ref L g d n) (h0 : n .ub = 0)
    (hJ' : Ref L g d' n') (h0' : n' .ub = 0) (hn : succ P L g d e = some (some d')) :
    measure d ≤ measure d' ∧ (e.counts = true → measure d < measure d') := by
  have hle := place_le hJ' h0'
  rcases place_next hJ h0 hn with ⟨rfl, hc⟩ | hlt
  · exact ⟨Nat.le_refl _, fun h => by rw [hc] at h; cases h⟩
  · unfold measure
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

public section

/-! # Warpgroup 2's reference invariant is kept by every step

`ref_step`: from a state with `Ref`, an event of the state's shape that the machine follows leads
to a state with `Ref` for the bumped counts; `ref_init`: the first state with no counts. -/

/-! # Warpgroup 2's reference invariant: the loop's barrier steps

The successful polls of the raw-ready and SV-done barriers and the two arrivals count one use of
the slot's barrier: block `i`'s counts with the site's increments go to those of the next site
(`use_rawReady`, `use_svDone`, `use_ready`, `use_free`); the raw-free arrival's next block starts
at `i + 1` (`use_free`). -/

/-! # Warpgroup 2's reference invariant: the step

`ref_step`, by the site: the set-up's events and the rows' reads, stores and fence leave the
slots' barrier counts alone; the four barrier sites of the loop each count one use of the slot's
barrier; the back-edge starts the next block. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- Counts that agree on the polls and arrivals have the same slot counts. -/
theorem slot_congr {n n' : Cnt → Nat} (h : ∀ l, n' (.acq l) = n (.acq l) ∧
    n' (.arrive l) = n (.arrive l)) {b : Fin 2} {a s r f : Nat} :
    SlotCounts L g n b a s r f → SlotCounts L g n' b a s r f := by
  rintro ⟨h1, h2, h3, h4⟩
  exact ⟨(h _).1.trans h1, (h _).1.trans h2, (h _).2.trans h3, (h _).2.trans h4⟩

/-- A site of a row's body (after the polls, before the arrivals). -/
@[expose]
def Site.body : Site → Bool
  | .scale _ | .raw _ _ | .store _ _ | .fpx | .arrD => true
  | _ => false

theorem body_inc {s : Site} (h : s.body = true) :
    incR s = 1 ∧ incS s = 1 ∧ incD s = 0 ∧ incF s = 0 := by
  cases s <;> simp_all [Site.body, incR, incS, incD, incF]

theorem body_ne {s : Site} (h : s.body = true) :
    s ≠ .smr ∧ s ≠ .lenA ∧ s ≠ .lenB ∧ s ≠ .wq ∧ s ≠ .bar ∧ s ≠ .exit := by
  cases s <;> simp_all [Site.body]

theorem rawNext_body (r : Fin 4) (s : Fin 8) : (rawNext r s).body = true := by
  fin_cases r <;> fin_cases s <;> decide

theorem storeNext_body (r : Fin 4) (s : Fin 8) : (storeNext r s).body = true := by
  fin_cases r <;> fin_cases s <;> decide

/-- A step from a body site to a body site with the same ring bits and unchanged barrier
counts keeps the loop's counts. -/
theorem body_step {d d' : D} {n n' : Cnt → Nat} {i : Nat} (hw : LoopWords d' i)
    (h : LoopCounts L g d n i)
    (hd : d.site.body = true) (hd' : d'.site.body = true) (hsb : d'.sb = d.sb) (hpb : d'.pb = d.pb)
    (hc : ∀ l, n' (.acq l) = n (.acq l) ∧ n' (.arrive l) = n (.arrive l)) : Ref L g d' n' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨r1, s1, d1, f1⟩ := body_inc hd
  obtain ⟨r2, s2, d2, f2⟩ := body_inc hd'
  refine ref_loop (i := i) hw ⟨hsb.trans h1, hpb.trans h2, fun b => ?_⟩ (body_ne hd')
  have := slot_congr (L := L) (g := g) hc (h3 b)
  rw [r1, s1, d1, f1] at this
  rw [r2, s2, d2, f2]
  exact this

theorem loc_eq_iff {f f' : MbarFam} : MbarRow.loc L g f = MbarRow.loc L g f' ↔ f = f' :=
  ⟨loc_inj, fun h => h ▸ rfl⟩

/-- The ring bits of block `i + 1`. -/
theorem bits_succ (i : Nat) : (!decide (i % 2 = 1)) = decide ((i + 1) % 2 = 1) ∧
    (decide (i / 2 % 2 = 1) != decide (i % 2 = 1)) = decide ((i + 1) / 2 % 2 = 1) := by
  constructor <;> by_cases h1 : i % 2 = 1 <;> by_cases h2 : i / 2 % 2 = 1 <;>
    simp [h1, h2] <;> omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control

noncomputable section

variable {L : Launch} {g : Nat}

set_option hygiene false in
/-- Close one slot count after a use: unfold the increments, resolve the class test. -/
local macro "use_close" : tactic => `(tactic| (
  simp only [incR, incS, incD, incF, Nat.add_zero, Cnt.acq.injEq, Cnt.arrive.injEq,
    reduceCtorEq, loc_eq_iff, MbarFam.rawReady.injEq, MbarFam.svDone.injEq,
    MbarFam.dequantReady.injEq, MbarFam.rawFree.injEq, ↓reduceIte, Nat.add_zero, uses_succ,
    Nat.zero_add, Nat.add_zero]))

theorem use_rawReady {n : Cnt → Nat} {i : Nat} (h : ∀ b, SlotCounts L g n b (uses b (i + 0))
    (uses b (i + 0)) (uses b (i + 0)) (uses b (i + 0))) (b : Fin 2) :
    SlotCounts L g (fun c => n c + if c = .acq (MbarRow.loc L g (.rawReady (MbarRow.slot2 i)))
      then 1 else 0) b (uses b (i + 1)) (uses b (i + 0)) (uses b (i + 0)) (uses b (i + 0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h1, h2, h3, h4] <;> use_close

theorem use_svDone {n : Cnt → Nat} {i : Nat} (h : ∀ b, SlotCounts L g n b (uses b (i + 1))
    (uses b (i + 0)) (uses b (i + 0)) (uses b (i + 0))) (b : Fin 2) :
    SlotCounts L g (fun c => n c + if c = .acq (MbarRow.loc L g (.svDone (MbarRow.slot2 i)))
      then 1 else 0) b (uses b (i + 1)) (uses b (i + 1)) (uses b (i + 0)) (uses b (i + 0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h1, h2, h3, h4] <;> use_close

theorem use_ready {n : Cnt → Nat} {i : Nat} (h : ∀ b, SlotCounts L g n b (uses b (i + 1))
    (uses b (i + 1)) (uses b (i + 0)) (uses b (i + 0))) (b : Fin 2) :
    SlotCounts L g (fun c => n c +
      if c = .arrive (MbarRow.loc L g (.dequantReady (MbarRow.slot2 i))) then 1 else 0) b
      (uses b (i + 1)) (uses b (i + 1)) (uses b (i + 1)) (uses b (i + 0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h1, h2, h3, h4] <;> use_close

theorem use_free {n : Cnt → Nat} {i : Nat} (h : ∀ b, SlotCounts L g n b (uses b (i + 1))
    (uses b (i + 1)) (uses b (i + 1)) (uses b (i + 0))) (b : Fin 2) :
    SlotCounts L g (fun c => n c +
      if c = .arrive (MbarRow.loc L g (.rawFree (MbarRow.slot2 i))) then 1 else 0) b
      (uses b (i + 1 + 0)) (uses b (i + 1 + 0)) (uses b (i + 1 + 0)) (uses b (i + 1 + 0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h b
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [h1, h2, h3, h4] <;> use_close

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant
open PTX PTX.Proof Control
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

theorem ref_init : Ref L g { site := .smr } (fun _ => 0) :=
  fun _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The step of a set-up site (no barrier counted). -/
theorem setup_next (hp : Pre P L m) {d d' : D} {n : Cnt → Nat}
    (hq : n (.acq (MbarRow.loc L g .qUtccp)) = 0)
    (hs : ∀ b, SlotCounts L g n b 0 0 0 0) {e : Event}
    (hd : d.site = .smr ∨ d.site = .lenA ∨ d.site = .lenB)
    (hn : succ P L g d e = some (some d')) : Ref L g d' n := by
  refine ref_setup hq hs ?_
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  rcases hd with rfl | rfl | rfl
  · simp only [succ, afterSmr, batch_in hp g, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at hn
    subst hn
    unfold afterA
    split_ifs <;> simp
  · simp only [succ] at hn
    split at hn
    · unfold ncWordNext at hn
      split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        unfold afterA
        split_ifs <;> simp
      · simp at hn
      · simp at hn
    · simp at hn
  · simp only [succ] at hn
    split at hn
    · unfold ncWordNext at hn
      split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        simp
      · simp at hn
      · simp at hn
    · simp at hn

set_option hygiene false in
/-- Open a loop state's counts: block `i`, its bits `hsb`, `hpb` and slot counts `hc`. -/
local macro "loop_open" : tactic => `(tactic| (
  obtain ⟨i, hw, hsb, hpb, hc⟩ := hJ'
  dsimp only [incR, incS, incD, incF] at hsb hpb hc))

/-- **The reference invariant is kept by every step** the machine follows. -/
theorem ref_step (hp : Pre P L m) {d d' : D} {n : Cnt → Nat} {e : Event} (hJ : Ref L g d n)
    (hev : Ev L g d e) (hn : succ P L g d e = some (some d')) :
    Ref L g d' (V5.SiteMachine.bump cls n e) := by
  obtain ⟨hpc, hk⟩ := hev
  have hx : d.site ≠ .exit := by intro h; simp [succ, h] at hn
  have hin : inRole e = true := by
    have h1 := (Site.pc_range d.site).1
    have h2 := Site.pc_lt d.site hx
    simp only [inRole, decide_eq_true_eq]
    omega
  by_cases hu : ∃ f, e.kind = .ub f
  · obtain ⟨f, hf⟩ := hu
    intro h0
    simp [V5.SiteMachine.bump, cls, hin, kindOf, hf] at h0
  have hu' : ∀ f, e.kind ≠ .ub f := fun f h => hu ⟨f, h⟩
  suffices key : n .ub = 0 → Ref L g d' (V5.SiteMachine.bump cls n e) by
    intro h0
    exact key (by simp only [V5.SiteMachine.bump] at h0; omega) h0
  intro hn0
  have hJ' := hJ hn0
  obtain ⟨site, el, ac, l0, l1, cnt, sb, pb⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hk hpc hu' hin ⊢
  cases site with
  | smr =>
    obtain ⟨inst, rfl⟩ := hk
    rw [bump_none rfl]
    exact setup_next hp hJ'.1 hJ'.2 (.inl rfl) hn
  | lenA | lenB =>
    rcases hk with ⟨a, bs, rfl⟩ | ⟨f, rfl⟩
    · rw [bump_none rfl]
      first
        | exact setup_next hp hJ'.1 hJ'.2 (.inr (.inl rfl)) hn
        | exact setup_next hp hJ'.1 hJ'.2 (.inr (.inr rfl)) hn
    · exact absurd rfl (hu' f)
  | wq =>
    rcases hk with ⟨ok, rfl⟩ | ⟨f, rfl⟩
    · cases ok
      · rw [bump_none rfl]
        simp only [succ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
        subst hn
        exact ref_setup hJ'.1 hJ'.2 (.inr (.inr rfl))
      · rw [bump_of hin rfl, q_loc hp]
        simp only [succ, ↓reduceIte, Option.some.injEq] at hn
        subst hn
        unfold loopEntry
        split_ifs with hlt
        · refine ref_bar rfl fun b => ?_
          obtain ⟨h1, h2, h3, h4⟩ := hJ'.2 b
          have hb := b.isLt
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simp [h1, h2, h3, h4, loc_eq_iff, uses, rounds, hlt] <;> omega
        · obtain ⟨h1R, hR, hc0⟩ := blocks_pos (Bool.eq_false_iff.mpr hlt)
          refine ref_loop (i := 0) ⟨h1R, hR, hc0⟩ ⟨rfl, rfl, fun b => ?_⟩ (by simp)
          obtain ⟨h1, h2, h3, h4⟩ := hJ'.2 b
          have hb := b.isLt
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simp [h1, h2, h3, h4, loc_eq_iff, uses, incR, incS, incD, incF] <;> omega
    · exact absurd rfl (hu' f)
  | wraw =>
    loop_open
    rcases hk with ⟨ok, rfl⟩ | ⟨f, rfl⟩
    · cases ok
      · rw [bump_none rfl]
        simp only [succ, poll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
        subst hn
        exact ref_loop (i := i) hw ⟨hsb, hpb, hc⟩ (by simp)
      · rw [bump_of hin rfl, raw_loc hp, hsb, slotF_slot2]
        simp only [succ, poll, ↓reduceIte, Option.some.injEq] at hn
        subst hn
        exact ref_loop (i := i) hw ⟨hsb, hpb, use_rawReady hc⟩ (by simp)
    · exact absurd rfl (hu' f)
  | wsv =>
    loop_open
    rcases hk with ⟨ok, rfl⟩ | ⟨f, rfl⟩
    · cases ok
      · rw [bump_none rfl]
        simp only [succ, poll, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
        subst hn
        exact ref_loop (i := i) hw ⟨hsb, hpb, hc⟩ (by simp)
      · rw [bump_of hin rfl, sv_loc hp, hsb, slotF_slot2]
        simp only [succ, poll, ↓reduceIte, Option.some.injEq] at hn
        subst hn
        exact ref_loop (i := i) hw ⟨hsb, hpb, use_svDone hc⟩ (by simp)
    · exact absurd rfl (hu' f)
  | arrD =>
    loop_open
    simp only [EvK] at hk
    subst hk
    rw [bump_of hin rfl, ready_loc hp, hsb, slotF_slot2]
    simp only [succ, Option.some.injEq] at hn
    subst hn
    exact ref_loop (i := i) hw ⟨hsb, hpb, use_ready hc⟩ (by simp)
  | arrF =>
    loop_open
    simp only [EvK] at hk
    subst hk
    rw [bump_of hin rfl, free_loc hp, hsb, slotF_slot2]
    simp only [succ, Option.some.injEq] at hn
    subst hn
    obtain ⟨b1, b2⟩ := bits_succ i
    obtain ⟨hi, hR, hcnt⟩ := hw
    obtain ⟨c1, c2⟩ := cnt_next hi hR
    dsimp only at hi hR hcnt
    dsimp only [advance]
    rw [hcnt, c2]
    split_ifs with hlast
    · refine ref_loop (i := i + 1) ⟨by dsimp only; simp at hlast; omega, hR, by simp only [c1]⟩
        ⟨?_, ?_, use_free hc⟩ (by simp)
      · simp only [hsb, b1]
      · simp only [hsb, hpb, b2]
    · refine ref_bar rfl fun b => ?_
      have hl : i + 1 = rounds l0 l1 := by simpa using hlast
      rw [← hl]
      exact use_free hc b
  | bar =>
    simp only [succ, Option.some.injEq] at hn
    subst hn
    simp only [EvK] at hk
    subst hk
    intro _ b
    obtain ⟨h1, h2, h3, h4⟩ := hJ' b
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [V5.SiteMachine.bump, cls, kindOf, h1, h2, h3, h4]
  | exit => exact absurd rfl hx
  | scale r =>
    loop_open
    rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩
    · rw [bump_none rfl]
      simp only [succ, Option.some.injEq] at hn
      subst hn
      unfold scaleNext
      split_ifs
      · exact body_step (i := i) hw ⟨hsb, hpb, hc⟩ rfl rfl rfl rfl fun _ => ⟨rfl, rfl⟩
      · exact body_step (i := i) hw ⟨hsb, hpb, hc⟩ rfl rfl rfl rfl fun _ => ⟨rfl, rfl⟩
    · exact absurd rfl (hu' f)
  | raw r j =>
    loop_open
    rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩
    · rw [bump_none rfl]
      simp only [succ, dataRd, Option.some.injEq] at hn
      subst hn
      exact body_step (d := ⟨.raw r j, el, ac, l0, l1, cnt, sb, pb⟩) (i := i) hw ⟨hsb, hpb, hc⟩ rfl
        (rawNext_body r j) rfl rfl fun _ => ⟨rfl, rfl⟩
    · exact absurd rfl (hu' f)
  | store r j =>
    loop_open
    rcases hk with ⟨a, bs, rfl, -⟩ | ⟨f, rfl⟩
    · rw [bump_of hin rfl]
      simp only [succ, Option.some.injEq] at hn
      subst hn
      exact body_step (d := ⟨.store r j, el, ac, l0, l1, cnt, sb, pb⟩) (i := i) hw ⟨hsb, hpb, hc⟩
        rfl (storeNext_body r j) rfl rfl fun _ => ⟨by simp, by simp⟩
    · exact absurd rfl (hu' f)
  | fpx =>
    loop_open
    simp only [EvK] at hk
    subst hk
    rw [bump_none rfl]
    simp only [succ, Option.some.injEq] at hn
    subst hn
    exact body_step (i := i) hw ⟨hsb, hpb, hc⟩ rfl rfl rfl rfl fun _ => ⟨rfl, rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant

end

section

-- domain: valid-rows
public section

/-! Strict data-event steps using the shared exact continuations. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open Numeric.Dequant

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

private theorem dsS_2695 {d : D} (hs : d.c.site = .scale 0) (e : Event) (hwf : WfE e) :
    (sites P L g w).StepFor d e := by
  by_cases hm : d.c.el + 1 < 4
  · exact sk_scale_mid hs hm Shard5.code_load_45 rfl rfl rfl rfl
      (fun x bs h => hwf x bs (by rw [h]))
  · exact sk_scale_last (rs := [2797, 2798, 2799, 2800]) hs hm Shard5.code_load_45 rfl rfl rfl rfl
      (by decide) (by decide +kernel) rfl rfl
      (fun w0 w1 w2 w3 h0 h1 h2 h3 => seg_2695 P L g d.c hs w0 w1 w2 w3 h0 h1 h2 h3) e

private theorem dsS_2729 {d : D} (hs : d.c.site = .raw 0 0) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw0 hs he0 Shard5.code_load_46 rfl rfl rfl rfl (by decide +kernel) rfl
    (fun x hx => seg_2729 P L g d.c hs d.sc x hx) e

private theorem dsS_2737 {d : D} (hs : d.c.site = .raw 0 1) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 0) hs he0 rfl rfl Shard5.code_load_47 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_2737 P L g d.c hs d.sc d.scOk (d.ws 0) (d.wsOk 0).1 x) e

private theorem dsS_2760 {d : D} (hs : d.c.site = .raw 0 2) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 1) hs he0 rfl rfl Shard5.code_load_48 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_2760 P L g d.c hs d.sc d.scOk (d.ws 1) (d.wsOk 1).1 x) e

private theorem dsS_2784 {d : D} (hs : d.c.site = .raw 0 3) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 2) hs he0 rfl rfl Shard5.code_load_49 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_2784 P L g d.c hs d.sc d.scOk (d.ws 2) (d.wsOk 2).1 x) e

private theorem dsS_2808 {d : D} (hs : d.c.site = .raw 0 4) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 3) hs he0 rfl rfl Shard5.code_load_50 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_2808 P L g d.c hs d.sc d.scOk (d.ws 3) (d.wsOk 3).1 x) e

private theorem dsS_2832 {d : D} (hs : d.c.site = .raw 0 5) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 4) hs he0 rfl rfl Shard5.code_load_51 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_2832 P L g d.c hs d.sc d.scOk (d.ws 4) (d.wsOk 4).1 x) e

private theorem dsS_2856 {d : D} (hs : d.c.site = .raw 0 6) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 5) hs he0 rfl rfl Shard5.code_load_52 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_2856 P L g d.c hs d.sc d.scOk (d.ws 5) (d.wsOk 5).1 x) e

private theorem dsS_2880 {d : D} (hs : d.c.site = .raw 0 7) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 6) hs he0 rfl rfl Shard5.code_load_53 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_2880 P L g d.c hs d.sc d.scOk (d.ws 6) (d.wsOk 6).1 x) e

private theorem dsS_2752 {d : D} (hs : d.c.site = .store 0 0) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 2) hs he0 rfl rfl Shard5.code_store_51 rfl rfl rfl
    (seg_2752 P L g d.c hs d.sc (d.ws 1) _ (d.wsOk 1).2) e

private theorem dsS_2776 {d : D} (hs : d.c.site = .store 0 1) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 3) hs he0 rfl rfl Shard5.code_store_52 rfl rfl rfl
    (seg_2776 P L g d.c hs d.sc (d.ws 2) _ (d.wsOk 2).2) e

private theorem dsS_2800 {d : D} (hs : d.c.site = .store 0 2) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 4) hs he0 rfl rfl Shard5.code_store_53 rfl rfl rfl
    (seg_2800 P L g d.c hs d.sc (d.ws 3) _ (d.wsOk 3).2) e

private theorem dsS_2824 {d : D} (hs : d.c.site = .store 0 3) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 5) hs he0 rfl rfl Shard5.code_store_54 rfl rfl rfl
    (seg_2824 P L g d.c hs d.sc (d.ws 4) _ (d.wsOk 4).2) e

private theorem dsS_2848 {d : D} (hs : d.c.site = .store 0 4) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 6) hs he0 rfl rfl Shard5.code_store_55 rfl rfl rfl
    (seg_2848 P L g d.c hs d.sc (d.ws 5) _ (d.wsOk 5).2) e

private theorem dsS_2872 {d : D} (hs : d.c.site = .store 0 5) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 7) hs he0 rfl rfl Shard5.code_store_56 rfl rfl rfl
    (seg_2872 P L g d.c hs d.sc (d.ws 6) _ (d.wsOk 6).2) e

private theorem dsS_2896 {d : D} (hs : d.c.site = .store 0 6) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store6 hs he0 Shard5.code_store_57 rfl rfl rfl
    (seg_2896 P L g d.c hs d.sc d.scOk (d.ws 7) (d.wsOk 7) _) e

private theorem dsS_2920 {d : D} (hs : d.c.site = .scale 1) (e : Event) (hwf : WfE e) :
    (sites P L g w).StepFor d e := by
  by_cases hm : d.c.el + 1 < 4
  · exact sk_scale_mid hs hm Shard5.code_load_54 rfl rfl rfl rfl
      (fun x bs h => hwf x bs (by rw [h]))
  · exact sk_scale_last (rs := [2818, 2819, 2820, 2821]) hs hm Shard5.code_load_54 rfl rfl rfl rfl
      (by decide) (by decide +kernel) rfl rfl
      (fun w0 w1 w2 w3 h0 h1 h2 h3 => seg_2920 P L g d.c hs w0 w1 w2 w3 h0 h1 h2 h3) e

private theorem dsS_2954 {d : D} (hs : d.c.site = .raw 1 0) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw0 hs he0 Shard5.code_load_55 rfl rfl rfl rfl (by decide +kernel) rfl
    (fun x hx => seg_2954 P L g d.c hs d.sc x hx) e

private theorem dsS_2962 {d : D} (hs : d.c.site = .raw 1 1) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 0) hs he0 rfl rfl Shard5.code_load_56 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_2962 P L g d.c hs d.sc d.scOk (d.ws 0) (d.wsOk 0).1 x) e

private theorem dsS_2985 {d : D} (hs : d.c.site = .raw 1 2) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 1) hs he0 rfl rfl Shard5.code_load_57 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_2985 P L g d.c hs d.sc d.scOk (d.ws 1) (d.wsOk 1).1 x) e

private theorem dsS_3009 {d : D} (hs : d.c.site = .raw 1 3) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 2) hs he0 rfl rfl Shard5.code_load_58 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3009 P L g d.c hs d.sc d.scOk (d.ws 2) (d.wsOk 2).1 x) e

private theorem dsS_3033 {d : D} (hs : d.c.site = .raw 1 4) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 3) hs he0 rfl rfl Shard5.code_load_59 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3033 P L g d.c hs d.sc d.scOk (d.ws 3) (d.wsOk 3).1 x) e

private theorem dsS_3057 {d : D} (hs : d.c.site = .raw 1 5) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 4) hs he0 rfl rfl Shard5.code_load_60 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3057 P L g d.c hs d.sc d.scOk (d.ws 4) (d.wsOk 4).1 x) e

private theorem dsS_3081 {d : D} (hs : d.c.site = .raw 1 6) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 5) hs he0 rfl rfl Shard6.code_load_61 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3081 P L g d.c hs d.sc d.scOk (d.ws 5) (d.wsOk 5).1 x) e

private theorem dsS_3105 {d : D} (hs : d.c.site = .raw 1 7) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 6) hs he0 rfl rfl Shard6.code_load_62 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3105 P L g d.c hs d.sc d.scOk (d.ws 6) (d.wsOk 6).1 x) e

private theorem dsS_2977 {d : D} (hs : d.c.site = .store 1 0) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 2) hs he0 rfl rfl Shard5.code_store_59 rfl rfl rfl
    (seg_2977 P L g d.c hs d.sc (d.ws 1) _ (d.wsOk 1).2) e

private theorem dsS_3001 {d : D} (hs : d.c.site = .store 1 1) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 3) hs he0 rfl rfl Shard5.code_store_60 rfl rfl rfl
    (seg_3001 P L g d.c hs d.sc (d.ws 2) _ (d.wsOk 2).2) e

private theorem dsS_3025 {d : D} (hs : d.c.site = .store 1 2) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 4) hs he0 rfl rfl Shard5.code_store_61 rfl rfl rfl
    (seg_3025 P L g d.c hs d.sc (d.ws 3) _ (d.wsOk 3).2) e

private theorem dsS_3049 {d : D} (hs : d.c.site = .store 1 3) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 5) hs he0 rfl rfl Shard5.code_store_62 rfl rfl rfl
    (seg_3049 P L g d.c hs d.sc (d.ws 4) _ (d.wsOk 4).2) e

private theorem dsS_3073 {d : D} (hs : d.c.site = .store 1 4) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 6) hs he0 rfl rfl Shard6.code_store_63 rfl rfl rfl
    (seg_3073 P L g d.c hs d.sc (d.ws 5) _ (d.wsOk 5).2) e

private theorem dsS_3097 {d : D} (hs : d.c.site = .store 1 5) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 7) hs he0 rfl rfl Shard6.code_store_64 rfl rfl rfl
    (seg_3097 P L g d.c hs d.sc (d.ws 6) _ (d.wsOk 6).2) e

private theorem dsS_3121 {d : D} (hs : d.c.site = .store 1 6) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store6 hs he0 Shard6.code_store_65 rfl rfl rfl
    (seg_3121 P L g d.c hs d.sc d.scOk (d.ws 7) (d.wsOk 7) _) e

private theorem dsS_3145 {d : D} (hs : d.c.site = .scale 2) (e : Event) (hwf : WfE e) :
    (sites P L g w).StepFor d e := by
  by_cases hm : d.c.el + 1 < 4
  · exact sk_scale_mid hs hm Shard6.code_load_63 rfl rfl rfl rfl
      (fun x bs h => hwf x bs (by rw [h]))
  · exact sk_scale_last (rs := [2838, 2839, 2840, 2841]) hs hm Shard6.code_load_63 rfl rfl rfl rfl
      (by decide) (by decide +kernel) rfl rfl
      (fun w0 w1 w2 w3 h0 h1 h2 h3 => seg_3145 P L g d.c hs w0 w1 w2 w3 h0 h1 h2 h3) e

private theorem dsS_3179 {d : D} (hs : d.c.site = .raw 2 0) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw0 hs he0 Shard6.code_load_64 rfl rfl rfl rfl (by decide +kernel) rfl
    (fun x hx => seg_3179 P L g d.c hs d.sc x hx) e

private theorem dsS_3187 {d : D} (hs : d.c.site = .raw 2 1) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 0) hs he0 rfl rfl Shard6.code_load_65 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3187 P L g d.c hs d.sc d.scOk (d.ws 0) (d.wsOk 0).1 x) e

private theorem dsS_3210 {d : D} (hs : d.c.site = .raw 2 2) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 1) hs he0 rfl rfl Shard6.code_load_66 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3210 P L g d.c hs d.sc d.scOk (d.ws 1) (d.wsOk 1).1 x) e

private theorem dsS_3234 {d : D} (hs : d.c.site = .raw 2 3) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 2) hs he0 rfl rfl Shard6.code_load_67 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3234 P L g d.c hs d.sc d.scOk (d.ws 2) (d.wsOk 2).1 x) e

private theorem dsS_3258 {d : D} (hs : d.c.site = .raw 2 4) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 3) hs he0 rfl rfl Shard6.code_load_68 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3258 P L g d.c hs d.sc d.scOk (d.ws 3) (d.wsOk 3).1 x) e

private theorem dsS_3282 {d : D} (hs : d.c.site = .raw 2 5) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 4) hs he0 rfl rfl Shard6.code_load_69 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3282 P L g d.c hs d.sc d.scOk (d.ws 4) (d.wsOk 4).1 x) e

private theorem dsS_3306 {d : D} (hs : d.c.site = .raw 2 6) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 5) hs he0 rfl rfl Shard6.code_load_70 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3306 P L g d.c hs d.sc d.scOk (d.ws 5) (d.wsOk 5).1 x) e

private theorem dsS_3330 {d : D} (hs : d.c.site = .raw 2 7) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 6) hs he0 rfl rfl Shard6.code_load_71 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3330 P L g d.c hs d.sc d.scOk (d.ws 6) (d.wsOk 6).1 x) e

private theorem dsS_3202 {d : D} (hs : d.c.site = .store 2 0) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 2) hs he0 rfl rfl Shard6.code_store_67 rfl rfl rfl
    (seg_3202 P L g d.c hs d.sc (d.ws 1) _ (d.wsOk 1).2) e

private theorem dsS_3226 {d : D} (hs : d.c.site = .store 2 1) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 3) hs he0 rfl rfl Shard6.code_store_68 rfl rfl rfl
    (seg_3226 P L g d.c hs d.sc (d.ws 2) _ (d.wsOk 2).2) e

private theorem dsS_3250 {d : D} (hs : d.c.site = .store 2 2) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 4) hs he0 rfl rfl Shard6.code_store_69 rfl rfl rfl
    (seg_3250 P L g d.c hs d.sc (d.ws 3) _ (d.wsOk 3).2) e

private theorem dsS_3274 {d : D} (hs : d.c.site = .store 2 3) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 5) hs he0 rfl rfl Shard6.code_store_70 rfl rfl rfl
    (seg_3274 P L g d.c hs d.sc (d.ws 4) _ (d.wsOk 4).2) e

private theorem dsS_3298 {d : D} (hs : d.c.site = .store 2 4) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 6) hs he0 rfl rfl Shard6.code_store_71 rfl rfl rfl
    (seg_3298 P L g d.c hs d.sc (d.ws 5) _ (d.wsOk 5).2) e

private theorem dsS_3322 {d : D} (hs : d.c.site = .store 2 5) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 7) hs he0 rfl rfl Shard6.code_store_72 rfl rfl rfl
    (seg_3322 P L g d.c hs d.sc (d.ws 6) _ (d.wsOk 6).2) e

private theorem dsS_3346 {d : D} (hs : d.c.site = .store 2 6) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store6 hs he0 Shard6.code_store_73 rfl rfl rfl
    (seg_3346 P L g d.c hs d.sc d.scOk (d.ws 7) (d.wsOk 7) _) e

private theorem dsS_3370 {d : D} (hs : d.c.site = .scale 3) (e : Event) (hwf : WfE e) :
    (sites P L g w).StepFor d e := by
  by_cases hm : d.c.el + 1 < 4
  · exact sk_scale_mid hs hm Shard6.code_load_72 rfl rfl rfl rfl
      (fun x bs h => hwf x bs (by rw [h]))
  · exact sk_scale_last (rs := [2858, 2859, 2860, 2861]) hs hm Shard6.code_load_72 rfl rfl rfl rfl
      (by decide) (by decide +kernel) rfl rfl
      (fun w0 w1 w2 w3 h0 h1 h2 h3 => seg_3370 P L g d.c hs w0 w1 w2 w3 h0 h1 h2 h3) e

private theorem dsS_3404 {d : D} (hs : d.c.site = .raw 3 0) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw0 hs he0 Shard6.code_load_73 rfl rfl rfl rfl (by decide +kernel) rfl
    (fun x hx => seg_3404 P L g d.c hs d.sc x hx) e

private theorem dsS_3412 {d : D} (hs : d.c.site = .raw 3 1) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 0) hs he0 rfl rfl Shard6.code_load_74 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3412 P L g d.c hs d.sc d.scOk (d.ws 0) (d.wsOk 0).1 x) e

private theorem dsS_3435 {d : D} (hs : d.c.site = .raw 3 2) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 1) hs he0 rfl rfl Shard6.code_load_75 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3435 P L g d.c hs d.sc d.scOk (d.ws 1) (d.wsOk 1).1 x) e

private theorem dsS_3459 {d : D} (hs : d.c.site = .raw 3 3) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 2) hs he0 rfl rfl Shard6.code_load_76 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3459 P L g d.c hs d.sc d.scOk (d.ws 2) (d.wsOk 2).1 x) e

private theorem dsS_3483 {d : D} (hs : d.c.site = .raw 3 4) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 3) hs he0 rfl rfl Shard6.code_load_77 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3483 P L g d.c hs d.sc d.scOk (d.ws 3) (d.wsOk 3).1 x) e

private theorem dsS_3507 {d : D} (hs : d.c.site = .raw 3 5) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 4) hs he0 rfl rfl Shard6.code_load_78 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3507 P L g d.c hs d.sc d.scOk (d.ws 4) (d.wsOk 4).1 x) e

private theorem dsS_3531 {d : D} (hs : d.c.site = .raw 3 6) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 5) hs he0 rfl rfl Shard6.code_load_79 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3531 P L g d.c hs d.sc d.scOk (d.ws 5) (d.wsOk 5).1 x) e

private theorem dsS_3555 {d : D} (hs : d.c.site = .raw 3 7) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_raw (s := 6) hs he0 rfl rfl Shard6.code_load_80 rfl rfl rfl rfl
    (by decide +kernel) rfl
    (fun x _ => seg_3555 P L g d.c hs d.sc d.scOk (d.ws 6) (d.wsOk 6).1 x) e

private theorem dsS_3427 {d : D} (hs : d.c.site = .store 3 0) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 2) hs he0 rfl rfl Shard6.code_store_75 rfl rfl rfl
    (seg_3427 P L g d.c hs d.sc (d.ws 1) _ (d.wsOk 1).2) e

private theorem dsS_3451 {d : D} (hs : d.c.site = .store 3 1) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 3) hs he0 rfl rfl Shard6.code_store_76 rfl rfl rfl
    (seg_3451 P L g d.c hs d.sc (d.ws 2) _ (d.wsOk 2).2) e

private theorem dsS_3475 {d : D} (hs : d.c.site = .store 3 2) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 4) hs he0 rfl rfl Shard6.code_store_77 rfl rfl rfl
    (seg_3475 P L g d.c hs d.sc (d.ws 3) _ (d.wsOk 3).2) e

private theorem dsS_3499 {d : D} (hs : d.c.site = .store 3 3) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 5) hs he0 rfl rfl Shard6.code_store_78 rfl rfl rfl
    (seg_3499 P L g d.c hs d.sc (d.ws 4) _ (d.wsOk 4).2) e

private theorem dsS_3523 {d : D} (hs : d.c.site = .store 3 4) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 6) hs he0 rfl rfl Shard6.code_store_79 rfl rfl rfl
    (seg_3523 P L g d.c hs d.sc (d.ws 5) _ (d.wsOk 5).2) e

private theorem dsS_3547 {d : D} (hs : d.c.site = .store 3 5) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store (s2 := 7) hs he0 rfl rfl Shard6.code_store_80 rfl rfl rfl
    (seg_3547 P L g d.c hs d.sc (d.ws 6) _ (d.wsOk 6).2) e

private theorem dsS_3571 {d : D} (hs : d.c.site = .store 3 6) (e : Event) (he0 : d.c.el = 0) :
    (sites P L g w).StepFor d e := by
  exact sk_store6 hs he0 Shard6.code_store_81 rfl rfl rfl
    (seg_3571 P L g d.c hs d.sc d.scOk (d.ws 7) (d.wsOk 7) _) e

/-- **The strict step at every state** (for an event with readable bytes). -/
theorem dataStepFor_all (hp : Pre P L m) (d : D) (e : Event)
    (hwf : (∃ r, d.c.site = .scale r) → WfE e) :
    (sites P L g w).StepFor d e := by
  cases hs : d.c.site with
  | scale r =>
    fin_cases r
    · exact dsS_2695 hs e (hwf ⟨_, hs⟩)
    · exact dsS_2920 hs e (hwf ⟨_, hs⟩)
    · exact dsS_3145 hs e (hwf ⟨_, hs⟩)
    · exact dsS_3370 hs e (hwf ⟨_, hs⟩)
  | raw r s =>
    fin_cases r <;> fin_cases s
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2729 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2737 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2760 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2784 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2808 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2832 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2856 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2880 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2954 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2962 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2985 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3009 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3033 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3057 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3081 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3105 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3179 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3187 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3210 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3234 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3258 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3282 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3306 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3330 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3404 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3412 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3435 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3459 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3483 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3507 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3531 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3555 hs e he0
  | store r s =>
    fin_cases r <;> fin_cases s
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2752 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2776 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2800 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2824 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2848 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2872 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2896 hs e he0
    · exact quiet_stepFor hp d (by simp [hs, QuietSrc]) e
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_2977 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3001 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3025 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3049 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3073 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3097 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3121 hs e he0
    · exact quiet_stepFor hp d (by simp [hs, QuietSrc]) e
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3202 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3226 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3250 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3274 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3298 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3322 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3346 hs e he0
    · exact quiet_stepFor hp d (by simp [hs, QuietSrc]) e
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3427 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3451 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3475 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3499 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3523 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3547 hs e he0
    · exact stepFor_el0 (by simp [hs]) fun he0 => dsS_3571 hs e he0
    · exact quiet_stepFor hp d (by simp [hs, QuietSrc]) e
  | _ => exact quiet_stepFor hp d (by simp [hs, QuietSrc]) e

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

section

-- domain: valid-rows
public section

/-! Data facts at the next event, obtained from the shared exact continuations. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open Numeric.Dequant

noncomputable section

private theorem reachContinuation {L : Launch} {g pc stop : Nat} {F H G : List (Nat × Value)}
    {ins : Instr} (h : ∃ n, Seg kernel Assumptions.all L g n pc F stop (H ++ G))
    (hc : kernel.code[stop]? = some ins) (hl : ins.op.isLocal = false)
    (hg : V5.Cert.SiteGuardTrue (H ++ G) ins.guard := by trivial) :
    LocalReach kernel Assumptions.all L g pc F G := by
  obtain ⟨_, hs⟩ := h
  exact pathToEvent (SegD.of_seg hs) hc hg hl (fun _ R hR => ((holds_append R H G).mp hR).2)

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

private theorem ds_2695 {d : D} (hs : d.c.site = .scale 0) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_scale hs Shard5.code_load_45 rfl rfl rfl rfl (by decide)
    (hoff_scale hs (by decide +kernel))
  intro w0 w1 w2 w3 h0 h1 h2 h3
  exact reachContinuation (seg_2695 P L g d.c hs w0 w1 w2 w3 h0 h1 h2 h3)
    Shard5.code_load_46 rfl

private theorem ds_2729 {d : D} (hs : d.c.site = .raw 0 0) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw0 hs Shard5.code_load_46 rfl rfl rfl rfl (hoff_raw0 hs (by decide +kernel))
  exact fun x hx => reachContinuation (seg_2729 P L g d.c hs d.sc x hx)
    Shard5.code_load_47 rfl

private theorem ds_2737 {d : D} (hs : d.c.site = .raw 0 1) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 0) hs rfl rfl Shard5.code_load_47 rfl rfl rfl rfl
    (hoff_raw hs 0 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_2737 P L g d.c hs d.sc d.scOk (d.ws 0) (d.wsOk 0).1 x)
    Shard5.code_store_51 rfl

private theorem ds_2760 {d : D} (hs : d.c.site = .raw 0 2) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 1) hs rfl rfl Shard5.code_load_48 rfl rfl rfl rfl
    (hoff_raw hs 1 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_2760 P L g d.c hs d.sc d.scOk (d.ws 1) (d.wsOk 1).1 x)
    Shard5.code_store_52 rfl

private theorem ds_2784 {d : D} (hs : d.c.site = .raw 0 3) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 2) hs rfl rfl Shard5.code_load_49 rfl rfl rfl rfl
    (hoff_raw hs 2 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_2784 P L g d.c hs d.sc d.scOk (d.ws 2) (d.wsOk 2).1 x)
    Shard5.code_store_53 rfl

private theorem ds_2808 {d : D} (hs : d.c.site = .raw 0 4) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 3) hs rfl rfl Shard5.code_load_50 rfl rfl rfl rfl
    (hoff_raw hs 3 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_2808 P L g d.c hs d.sc d.scOk (d.ws 3) (d.wsOk 3).1 x)
    Shard5.code_store_54 rfl

private theorem ds_2832 {d : D} (hs : d.c.site = .raw 0 5) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 4) hs rfl rfl Shard5.code_load_51 rfl rfl rfl rfl
    (hoff_raw hs 4 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_2832 P L g d.c hs d.sc d.scOk (d.ws 4) (d.wsOk 4).1 x)
    Shard5.code_store_55 rfl

private theorem ds_2856 {d : D} (hs : d.c.site = .raw 0 6) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 5) hs rfl rfl Shard5.code_load_52 rfl rfl rfl rfl
    (hoff_raw hs 5 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_2856 P L g d.c hs d.sc d.scOk (d.ws 5) (d.wsOk 5).1 x)
    Shard5.code_store_56 rfl

private theorem ds_2880 {d : D} (hs : d.c.site = .raw 0 7) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 6) hs rfl rfl Shard5.code_load_53 rfl rfl rfl rfl
    (hoff_raw hs 6 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_2880 P L g d.c hs d.sc d.scOk (d.ws 6) (d.wsOk 6).1 x)
    Shard5.code_store_57 rfl

private theorem ds_2752 {d : D} (hs : d.c.site = .store 0 0) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 2) hs rfl rfl Shard5.code_store_51 rfl rfl
  exact reachContinuation (seg_2752 P L g d.c hs d.sc (d.ws 1) _ (d.wsOk 1).2)
    Shard5.code_load_48 rfl

private theorem ds_2776 {d : D} (hs : d.c.site = .store 0 1) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 3) hs rfl rfl Shard5.code_store_52 rfl rfl
  exact reachContinuation (seg_2776 P L g d.c hs d.sc (d.ws 2) _ (d.wsOk 2).2)
    Shard5.code_load_49 rfl

private theorem ds_2800 {d : D} (hs : d.c.site = .store 0 2) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 4) hs rfl rfl Shard5.code_store_53 rfl rfl
  exact reachContinuation (seg_2800 P L g d.c hs d.sc (d.ws 3) _ (d.wsOk 3).2)
    Shard5.code_load_50 rfl

private theorem ds_2824 {d : D} (hs : d.c.site = .store 0 3) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 5) hs rfl rfl Shard5.code_store_54 rfl rfl
  exact reachContinuation (seg_2824 P L g d.c hs d.sc (d.ws 4) _ (d.wsOk 4).2)
    Shard5.code_load_51 rfl

private theorem ds_2848 {d : D} (hs : d.c.site = .store 0 4) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 6) hs rfl rfl Shard5.code_store_55 rfl rfl
  exact reachContinuation (seg_2848 P L g d.c hs d.sc (d.ws 5) _ (d.wsOk 5).2)
    Shard5.code_load_52 rfl

private theorem ds_2872 {d : D} (hs : d.c.site = .store 0 5) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 7) hs rfl rfl Shard5.code_store_56 rfl rfl
  exact reachContinuation (seg_2872 P L g d.c hs d.sc (d.ws 6) _ (d.wsOk 6).2)
    Shard5.code_load_53 rfl

private theorem ds_2896 {d : D} (hs : d.c.site = .store 0 6) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store6 hs Shard5.code_store_57 rfl rfl
  exact reachContinuation (seg_2896 P L g d.c hs d.sc d.scOk (d.ws 7) (d.wsOk 7) _)
    Shard5.code_store_58 rfl

private theorem ds_2919 {d : D} (hs : d.c.site = .store 0 7) :
    ValueStep (P := P) (w := w) L g d := by
  apply @ds_quiet P L g w d fun _ _ h => quiet_succ h (by rw [hs]; rfl)

private theorem ds_2920 {d : D} (hs : d.c.site = .scale 1) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_scale hs Shard5.code_load_54 rfl rfl rfl rfl (by decide)
    (hoff_scale hs (by decide +kernel))
  intro w0 w1 w2 w3 h0 h1 h2 h3
  exact reachContinuation (seg_2920 P L g d.c hs w0 w1 w2 w3 h0 h1 h2 h3)
    Shard5.code_load_55 rfl

private theorem ds_2954 {d : D} (hs : d.c.site = .raw 1 0) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw0 hs Shard5.code_load_55 rfl rfl rfl rfl (hoff_raw0 hs (by decide +kernel))
  exact fun x hx => reachContinuation (seg_2954 P L g d.c hs d.sc x hx)
    Shard5.code_load_56 rfl

private theorem ds_2962 {d : D} (hs : d.c.site = .raw 1 1) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 0) hs rfl rfl Shard5.code_load_56 rfl rfl rfl rfl
    (hoff_raw hs 0 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_2962 P L g d.c hs d.sc d.scOk (d.ws 0) (d.wsOk 0).1 x)
    Shard5.code_store_59 rfl

private theorem ds_2985 {d : D} (hs : d.c.site = .raw 1 2) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 1) hs rfl rfl Shard5.code_load_57 rfl rfl rfl rfl
    (hoff_raw hs 1 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_2985 P L g d.c hs d.sc d.scOk (d.ws 1) (d.wsOk 1).1 x)
    Shard5.code_store_60 rfl

private theorem ds_3009 {d : D} (hs : d.c.site = .raw 1 3) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 2) hs rfl rfl Shard5.code_load_58 rfl rfl rfl rfl
    (hoff_raw hs 2 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3009 P L g d.c hs d.sc d.scOk (d.ws 2) (d.wsOk 2).1 x)
    Shard5.code_store_61 rfl

private theorem ds_3033 {d : D} (hs : d.c.site = .raw 1 4) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 3) hs rfl rfl Shard5.code_load_59 rfl rfl rfl rfl
    (hoff_raw hs 3 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3033 P L g d.c hs d.sc d.scOk (d.ws 3) (d.wsOk 3).1 x)
    Shard5.code_store_62 rfl

private theorem ds_3057 {d : D} (hs : d.c.site = .raw 1 5) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 4) hs rfl rfl Shard5.code_load_60 rfl rfl rfl rfl
    (hoff_raw hs 4 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3057 P L g d.c hs d.sc d.scOk (d.ws 4) (d.wsOk 4).1 x)
    Shard6.code_store_63 rfl

private theorem ds_3081 {d : D} (hs : d.c.site = .raw 1 6) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 5) hs rfl rfl Shard6.code_load_61 rfl rfl rfl rfl
    (hoff_raw hs 5 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3081 P L g d.c hs d.sc d.scOk (d.ws 5) (d.wsOk 5).1 x)
    Shard6.code_store_64 rfl

private theorem ds_3105 {d : D} (hs : d.c.site = .raw 1 7) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 6) hs rfl rfl Shard6.code_load_62 rfl rfl rfl rfl
    (hoff_raw hs 6 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3105 P L g d.c hs d.sc d.scOk (d.ws 6) (d.wsOk 6).1 x)
    Shard6.code_store_65 rfl

private theorem ds_2977 {d : D} (hs : d.c.site = .store 1 0) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 2) hs rfl rfl Shard5.code_store_59 rfl rfl
  exact reachContinuation (seg_2977 P L g d.c hs d.sc (d.ws 1) _ (d.wsOk 1).2)
    Shard5.code_load_57 rfl

private theorem ds_3001 {d : D} (hs : d.c.site = .store 1 1) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 3) hs rfl rfl Shard5.code_store_60 rfl rfl
  exact reachContinuation (seg_3001 P L g d.c hs d.sc (d.ws 2) _ (d.wsOk 2).2)
    Shard5.code_load_58 rfl

private theorem ds_3025 {d : D} (hs : d.c.site = .store 1 2) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 4) hs rfl rfl Shard5.code_store_61 rfl rfl
  exact reachContinuation (seg_3025 P L g d.c hs d.sc (d.ws 3) _ (d.wsOk 3).2)
    Shard5.code_load_59 rfl

private theorem ds_3049 {d : D} (hs : d.c.site = .store 1 3) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 5) hs rfl rfl Shard5.code_store_62 rfl rfl
  exact reachContinuation (seg_3049 P L g d.c hs d.sc (d.ws 4) _ (d.wsOk 4).2)
    Shard5.code_load_60 rfl

private theorem ds_3073 {d : D} (hs : d.c.site = .store 1 4) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 6) hs rfl rfl Shard6.code_store_63 rfl rfl
  exact reachContinuation (seg_3073 P L g d.c hs d.sc (d.ws 5) _ (d.wsOk 5).2)
    Shard6.code_load_61 rfl

private theorem ds_3097 {d : D} (hs : d.c.site = .store 1 5) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 7) hs rfl rfl Shard6.code_store_64 rfl rfl
  exact reachContinuation (seg_3097 P L g d.c hs d.sc (d.ws 6) _ (d.wsOk 6).2)
    Shard6.code_load_62 rfl

private theorem ds_3121 {d : D} (hs : d.c.site = .store 1 6) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store6 hs Shard6.code_store_65 rfl rfl
  exact reachContinuation (seg_3121 P L g d.c hs d.sc d.scOk (d.ws 7) (d.wsOk 7) _)
    Shard6.code_store_66 rfl

private theorem ds_3144 {d : D} (hs : d.c.site = .store 1 7) :
    ValueStep (P := P) (w := w) L g d := by
  apply @ds_quiet P L g w d fun _ _ h => quiet_succ h (by rw [hs]; rfl)

private theorem ds_3145 {d : D} (hs : d.c.site = .scale 2) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_scale hs Shard6.code_load_63 rfl rfl rfl rfl (by decide)
    (hoff_scale hs (by decide +kernel))
  intro w0 w1 w2 w3 h0 h1 h2 h3
  exact reachContinuation (seg_3145 P L g d.c hs w0 w1 w2 w3 h0 h1 h2 h3)
    Shard6.code_load_64 rfl

private theorem ds_3179 {d : D} (hs : d.c.site = .raw 2 0) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw0 hs Shard6.code_load_64 rfl rfl rfl rfl (hoff_raw0 hs (by decide +kernel))
  exact fun x hx => reachContinuation (seg_3179 P L g d.c hs d.sc x hx)
    Shard6.code_load_65 rfl

private theorem ds_3187 {d : D} (hs : d.c.site = .raw 2 1) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 0) hs rfl rfl Shard6.code_load_65 rfl rfl rfl rfl
    (hoff_raw hs 0 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3187 P L g d.c hs d.sc d.scOk (d.ws 0) (d.wsOk 0).1 x)
    Shard6.code_store_67 rfl

private theorem ds_3210 {d : D} (hs : d.c.site = .raw 2 2) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 1) hs rfl rfl Shard6.code_load_66 rfl rfl rfl rfl
    (hoff_raw hs 1 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3210 P L g d.c hs d.sc d.scOk (d.ws 1) (d.wsOk 1).1 x)
    Shard6.code_store_68 rfl

private theorem ds_3234 {d : D} (hs : d.c.site = .raw 2 3) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 2) hs rfl rfl Shard6.code_load_67 rfl rfl rfl rfl
    (hoff_raw hs 2 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3234 P L g d.c hs d.sc d.scOk (d.ws 2) (d.wsOk 2).1 x)
    Shard6.code_store_69 rfl

private theorem ds_3258 {d : D} (hs : d.c.site = .raw 2 4) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 3) hs rfl rfl Shard6.code_load_68 rfl rfl rfl rfl
    (hoff_raw hs 3 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3258 P L g d.c hs d.sc d.scOk (d.ws 3) (d.wsOk 3).1 x)
    Shard6.code_store_70 rfl

private theorem ds_3282 {d : D} (hs : d.c.site = .raw 2 5) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 4) hs rfl rfl Shard6.code_load_69 rfl rfl rfl rfl
    (hoff_raw hs 4 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3282 P L g d.c hs d.sc d.scOk (d.ws 4) (d.wsOk 4).1 x)
    Shard6.code_store_71 rfl

private theorem ds_3306 {d : D} (hs : d.c.site = .raw 2 6) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 5) hs rfl rfl Shard6.code_load_70 rfl rfl rfl rfl
    (hoff_raw hs 5 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3306 P L g d.c hs d.sc d.scOk (d.ws 5) (d.wsOk 5).1 x)
    Shard6.code_store_72 rfl

private theorem ds_3330 {d : D} (hs : d.c.site = .raw 2 7) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 6) hs rfl rfl Shard6.code_load_71 rfl rfl rfl rfl
    (hoff_raw hs 6 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3330 P L g d.c hs d.sc d.scOk (d.ws 6) (d.wsOk 6).1 x)
    Shard6.code_store_73 rfl

private theorem ds_3202 {d : D} (hs : d.c.site = .store 2 0) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 2) hs rfl rfl Shard6.code_store_67 rfl rfl
  exact reachContinuation (seg_3202 P L g d.c hs d.sc (d.ws 1) _ (d.wsOk 1).2)
    Shard6.code_load_66 rfl

private theorem ds_3226 {d : D} (hs : d.c.site = .store 2 1) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 3) hs rfl rfl Shard6.code_store_68 rfl rfl
  exact reachContinuation (seg_3226 P L g d.c hs d.sc (d.ws 2) _ (d.wsOk 2).2)
    Shard6.code_load_67 rfl

private theorem ds_3250 {d : D} (hs : d.c.site = .store 2 2) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 4) hs rfl rfl Shard6.code_store_69 rfl rfl
  exact reachContinuation (seg_3250 P L g d.c hs d.sc (d.ws 3) _ (d.wsOk 3).2)
    Shard6.code_load_68 rfl

private theorem ds_3274 {d : D} (hs : d.c.site = .store 2 3) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 5) hs rfl rfl Shard6.code_store_70 rfl rfl
  exact reachContinuation (seg_3274 P L g d.c hs d.sc (d.ws 4) _ (d.wsOk 4).2)
    Shard6.code_load_69 rfl

private theorem ds_3298 {d : D} (hs : d.c.site = .store 2 4) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 6) hs rfl rfl Shard6.code_store_71 rfl rfl
  exact reachContinuation (seg_3298 P L g d.c hs d.sc (d.ws 5) _ (d.wsOk 5).2)
    Shard6.code_load_70 rfl

private theorem ds_3322 {d : D} (hs : d.c.site = .store 2 5) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 7) hs rfl rfl Shard6.code_store_72 rfl rfl
  exact reachContinuation (seg_3322 P L g d.c hs d.sc (d.ws 6) _ (d.wsOk 6).2)
    Shard6.code_load_71 rfl

private theorem ds_3346 {d : D} (hs : d.c.site = .store 2 6) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store6 hs Shard6.code_store_73 rfl rfl
  exact reachContinuation (seg_3346 P L g d.c hs d.sc d.scOk (d.ws 7) (d.wsOk 7) _)
    Shard6.code_store_74 rfl

private theorem ds_3369 {d : D} (hs : d.c.site = .store 2 7) :
    ValueStep (P := P) (w := w) L g d := by
  apply @ds_quiet P L g w d fun _ _ h => quiet_succ h (by rw [hs]; rfl)

private theorem ds_3370 {d : D} (hs : d.c.site = .scale 3) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_scale hs Shard6.code_load_72 rfl rfl rfl rfl (by decide)
    (hoff_scale hs (by decide +kernel))
  intro w0 w1 w2 w3 h0 h1 h2 h3
  exact reachContinuation (seg_3370 P L g d.c hs w0 w1 w2 w3 h0 h1 h2 h3)
    Shard6.code_load_73 rfl

private theorem ds_3404 {d : D} (hs : d.c.site = .raw 3 0) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw0 hs Shard6.code_load_73 rfl rfl rfl rfl (hoff_raw0 hs (by decide +kernel))
  exact fun x hx => reachContinuation (seg_3404 P L g d.c hs d.sc x hx)
    Shard6.code_load_74 rfl

private theorem ds_3412 {d : D} (hs : d.c.site = .raw 3 1) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 0) hs rfl rfl Shard6.code_load_74 rfl rfl rfl rfl
    (hoff_raw hs 0 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3412 P L g d.c hs d.sc d.scOk (d.ws 0) (d.wsOk 0).1 x)
    Shard6.code_store_75 rfl

private theorem ds_3435 {d : D} (hs : d.c.site = .raw 3 2) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 1) hs rfl rfl Shard6.code_load_75 rfl rfl rfl rfl
    (hoff_raw hs 1 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3435 P L g d.c hs d.sc d.scOk (d.ws 1) (d.wsOk 1).1 x)
    Shard6.code_store_76 rfl

private theorem ds_3459 {d : D} (hs : d.c.site = .raw 3 3) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 2) hs rfl rfl Shard6.code_load_76 rfl rfl rfl rfl
    (hoff_raw hs 2 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3459 P L g d.c hs d.sc d.scOk (d.ws 2) (d.wsOk 2).1 x)
    Shard6.code_store_77 rfl

private theorem ds_3483 {d : D} (hs : d.c.site = .raw 3 4) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 3) hs rfl rfl Shard6.code_load_77 rfl rfl rfl rfl
    (hoff_raw hs 3 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3483 P L g d.c hs d.sc d.scOk (d.ws 3) (d.wsOk 3).1 x)
    Shard6.code_store_78 rfl

private theorem ds_3507 {d : D} (hs : d.c.site = .raw 3 5) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 4) hs rfl rfl Shard6.code_load_78 rfl rfl rfl rfl
    (hoff_raw hs 4 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3507 P L g d.c hs d.sc d.scOk (d.ws 4) (d.wsOk 4).1 x)
    Shard6.code_store_79 rfl

private theorem ds_3531 {d : D} (hs : d.c.site = .raw 3 6) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 5) hs rfl rfl Shard6.code_load_79 rfl rfl rfl rfl
    (hoff_raw hs 5 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3531 P L g d.c hs d.sc d.scOk (d.ws 5) (d.wsOk 5).1 x)
    Shard6.code_store_80 rfl

private theorem ds_3555 {d : D} (hs : d.c.site = .raw 3 7) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_raw (s := 6) hs rfl rfl Shard6.code_load_80 rfl rfl rfl rfl
    (hoff_raw hs 6 _ (by decide +kernel))
  exact fun x _ => reachContinuation (seg_3555 P L g d.c hs d.sc d.scOk (d.ws 6) (d.wsOk 6).1 x)
    Shard6.code_store_81 rfl

private theorem ds_3427 {d : D} (hs : d.c.site = .store 3 0) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 2) hs rfl rfl Shard6.code_store_75 rfl rfl
  exact reachContinuation (seg_3427 P L g d.c hs d.sc (d.ws 1) _ (d.wsOk 1).2)
    Shard6.code_load_75 rfl

private theorem ds_3451 {d : D} (hs : d.c.site = .store 3 1) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 3) hs rfl rfl Shard6.code_store_76 rfl rfl
  exact reachContinuation (seg_3451 P L g d.c hs d.sc (d.ws 2) _ (d.wsOk 2).2)
    Shard6.code_load_76 rfl

private theorem ds_3475 {d : D} (hs : d.c.site = .store 3 2) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 4) hs rfl rfl Shard6.code_store_77 rfl rfl
  exact reachContinuation (seg_3475 P L g d.c hs d.sc (d.ws 3) _ (d.wsOk 3).2)
    Shard6.code_load_77 rfl

private theorem ds_3499 {d : D} (hs : d.c.site = .store 3 3) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 5) hs rfl rfl Shard6.code_store_78 rfl rfl
  exact reachContinuation (seg_3499 P L g d.c hs d.sc (d.ws 4) _ (d.wsOk 4).2)
    Shard6.code_load_78 rfl

private theorem ds_3523 {d : D} (hs : d.c.site = .store 3 4) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 6) hs rfl rfl Shard6.code_store_79 rfl rfl
  exact reachContinuation (seg_3523 P L g d.c hs d.sc (d.ws 5) _ (d.wsOk 5).2)
    Shard6.code_load_79 rfl

private theorem ds_3547 {d : D} (hs : d.c.site = .store 3 5) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store (s2 := 7) hs rfl rfl Shard6.code_store_80 rfl rfl
  exact reachContinuation (seg_3547 P L g d.c hs d.sc (d.ws 6) _ (d.wsOk 6).2)
    Shard6.code_load_80 rfl

private theorem ds_3571 {d : D} (hs : d.c.site = .store 3 6) :
    ValueStep (P := P) (w := w) L g d := by
  apply ds_store6 hs Shard6.code_store_81 rfl rfl
  exact reachContinuation (seg_3571 P L g d.c hs d.sc d.scOk (d.ws 7) (d.wsOk 7) _)
    Shard7.code_store_82 rfl

private theorem ds_3594 {d : D} (hs : d.c.site = .store 3 7) :
    ValueStep (P := P) (w := w) L g d := by
  apply @ds_quiet P L g w d fun _ _ h => quiet_succ h (by rw [hs]; rfl)

/-- **The data step at every state.** -/
theorem dataStep_all (d : D) : ValueStep (P := P) (w := w) L g d := by
  cases hs : d.c.site with
  | scale r =>
    fin_cases r
    · exact @ds_2695 P L g w d hs
    · exact @ds_2920 P L g w d hs
    · exact @ds_3145 P L g w d hs
    · exact @ds_3370 P L g w d hs
  | raw r s =>
    fin_cases r <;> fin_cases s
    · exact @ds_2729 P L g w d hs
    · exact @ds_2737 P L g w d hs
    · exact @ds_2760 P L g w d hs
    · exact @ds_2784 P L g w d hs
    · exact @ds_2808 P L g w d hs
    · exact @ds_2832 P L g w d hs
    · exact @ds_2856 P L g w d hs
    · exact @ds_2880 P L g w d hs
    · exact @ds_2954 P L g w d hs
    · exact @ds_2962 P L g w d hs
    · exact @ds_2985 P L g w d hs
    · exact @ds_3009 P L g w d hs
    · exact @ds_3033 P L g w d hs
    · exact @ds_3057 P L g w d hs
    · exact @ds_3081 P L g w d hs
    · exact @ds_3105 P L g w d hs
    · exact @ds_3179 P L g w d hs
    · exact @ds_3187 P L g w d hs
    · exact @ds_3210 P L g w d hs
    · exact @ds_3234 P L g w d hs
    · exact @ds_3258 P L g w d hs
    · exact @ds_3282 P L g w d hs
    · exact @ds_3306 P L g w d hs
    · exact @ds_3330 P L g w d hs
    · exact @ds_3404 P L g w d hs
    · exact @ds_3412 P L g w d hs
    · exact @ds_3435 P L g w d hs
    · exact @ds_3459 P L g w d hs
    · exact @ds_3483 P L g w d hs
    · exact @ds_3507 P L g w d hs
    · exact @ds_3531 P L g w d hs
    · exact @ds_3555 P L g w d hs
  | store r s =>
    fin_cases r <;> fin_cases s
    · exact @ds_2752 P L g w d hs
    · exact @ds_2776 P L g w d hs
    · exact @ds_2800 P L g w d hs
    · exact @ds_2824 P L g w d hs
    · exact @ds_2848 P L g w d hs
    · exact @ds_2872 P L g w d hs
    · exact @ds_2896 P L g w d hs
    · exact @ds_2919 P L g w d hs
    · exact @ds_2977 P L g w d hs
    · exact @ds_3001 P L g w d hs
    · exact @ds_3025 P L g w d hs
    · exact @ds_3049 P L g w d hs
    · exact @ds_3073 P L g w d hs
    · exact @ds_3097 P L g w d hs
    · exact @ds_3121 P L g w d hs
    · exact @ds_3144 P L g w d hs
    · exact @ds_3202 P L g w d hs
    · exact @ds_3226 P L g w d hs
    · exact @ds_3250 P L g w d hs
    · exact @ds_3274 P L g w d hs
    · exact @ds_3298 P L g w d hs
    · exact @ds_3322 P L g w d hs
    · exact @ds_3346 P L g w d hs
    · exact @ds_3369 P L g w d hs
    · exact @ds_3427 P L g w d hs
    · exact @ds_3451 P L g w d hs
    · exact @ds_3475 P L g w d hs
    · exact @ds_3499 P L g w d hs
    · exact @ds_3523 P L g w d hs
    · exact @ds_3547 P L g w d hs
    · exact @ds_3571 P L g w d hs
    · exact @ds_3594 P L g w d hs
  | _ =>
    exact @ds_quiet P L g w d fun _ _ h => quiet_succ h (by rw [hs]; exact .intro)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data

end

end
