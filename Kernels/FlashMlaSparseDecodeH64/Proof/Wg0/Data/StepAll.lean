-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.NumBlockFull
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.StepLd2
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.StrictSmr
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.OutputChunk
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg0V5
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.Kinds
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Wg0
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.MaskWindow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.NoUbMem
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
import Lemmas.V5.SiteStep.Sync
import Tactics.KernelRfl
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Lemmas.V5.Core.Values

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

-- domain: consistent
public section

/-! # The sink word along the trace

`InvSk l d`: the sink word of a state (`%r2422`, register 2880) is the word the trace's last
`setmaxnreg` (pc 103: `-inf`) or sink load (pc 156) left, as the events deliver it. The loop never
writes it, so a block's end carries it on (`w0_block_sk`). -/

/-! # The sink word passes through a block

The facts at the probability stores of a block (`f_ost`) carry the sink word of the block's start
(register 2880) unchanged: the loop never writes it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

theorem w0_block_sk (x : BitVec 64) (b : Blk) : blkOst x b 2880 = b.sk := by
  unfold blkOst f_ost
  rw [lk_frame (K := w0KeepOst) (r := 2880) (by decide)
    (by simp only [pw_facts4, List.map_cons, List.map_nil]; decide) (by decide)]
  rw [w0c_fr_join 2880 (by decide), w0c_fr_vh 2880 (by decide)]
  unfold f_vote
  rw [lk_frame (K := [2880]) (r := 2880) (by decide)
    (by simp only [mld_facts1, List.map_cons, List.map_nil]; decide) (by decide)]
  rw [w0c_sc_mld 2880 (by decide), w0c_vm_car x b.m b.l b.mx b.sk b.lo b.hi b.mw 2880 (by decide)]
  simp [lookupD, f_car, List.lookup]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

structure InvSk (l : List Event) (d : D) : Prop where
  sk : d.b.sk = w0SkWord l

theorem site_pc_103 {s : Site} (h : s.pc = 103) : s = .smr := by
  cases s
  all_goals first
    | rfl
    | (exfalso; revert h; simp [Site.pc]; done)
    | (rename_i k; fin_cases k <;> (exfalso; revert h; simp [Site.pc]; done))
    | (rename_i a k; fin_cases a <;> fin_cases k <;> (exfalso; revert h; simp [Site.pc, ost2Base]))

theorem site_pc_156 {s : Site} (h : s.pc = 156) : s = .sink := by
  cases s
  all_goals first
    | rfl
    | (exfalso; revert h; simp [Site.pc]; done)
    | (rename_i k; fin_cases k <;> (exfalso; revert h; simp [Site.pc]; done))
    | (rename_i a k; fin_cases a <;> fin_cases k <;> (exfalso; revert h; simp [Site.pc, ost2Base]))

theorem w0SkWord_snoc (l : List Event) (e : Event) :
    w0SkWord (l ++ [e]) = (w0SkOf e).getD (w0SkWord l) := by
  unfold w0SkWord
  rw [List.filterMap_append]
  cases h : w0SkOf e <;> simp [h, List.filterMap]

theorem invSk_step {l : List Event} {d : D} {c' : Control.D} {e : Event} (hI : InvSk l d)
    (hpc : e.pc = d.c.site.pc) : InvSk (l ++ [e]) (dataNext L d c' e) := by
  by_cases hA : d.c.site = .arrS
  · refine ⟨?_⟩
    have h1 : e.pc ≠ 103 ∧ e.pc ≠ 156 := by rw [hpc, hA]; simp [Site.pc]
    have e1 : lookupD (wF (scX L) .arrS d.b) 2880 = blkOst (scX L) d.b 2880 := by
      unfold wF wcls
      exact lookupD_factsFrom (by decide)
    rw [w0SkWord_snoc, w0SkOf]
    simp only [h1.1, h1.2, ↓reduceIte, Option.getD_none]
    simp only [dataNext, hA]
    rw [e1, w0_block_sk, hI.sk]
  · refine ⟨?_⟩
    rw [dataNext_eq hA]
    dsimp only
    rw [w0SkWord_snoc]
    by_cases hs : d.c.site = .smr
    · have hp : e.pc = 103 := by rw [hpc, hs]; rfl
      simp [record, hs, w0SkOf, hp]
      rfl
    by_cases hk : d.c.site = .sink
    · have hp : e.pc = 156 := by rw [hpc, hk]; rfl
      have hn : e.pc ≠ 103 := by omega
      rw [w0SkOf]
      simp only [hp, ↓reduceIte]
      cases hek : e.kind with
      | nc a bs =>
        simp [record, hk, hek, loadVal]
      | _ => simp [record, hk, hek, hI.sk]
    · have h1 : e.pc ≠ 103 := fun h => hs (site_pc_103 (hpc ▸ h))
      have h2 : e.pc ≠ 156 := fun h => hk (site_pc_156 (hpc ▸ h))
      rw [w0SkOf]
      simp only [h1, h2, ↓reduceIte]
      simp only [Option.getD_none]
      have : (record d.c e d.b).sk = d.b.sk := by
        unfold record
        split <;> (try split) <;> first | rfl | (exfalso; simp_all)
      rw [this, hI.sk]

theorem invSk_pre {l : List Event} (h : ∀ f ∈ l, f.pc < 103) :
    InvSk l (sites P L g w).init := by
  refine ⟨?_⟩
  have : l.filterMap w0SkOf = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    have := h x hx
    have h1 : x.pc ≠ 103 := by omega
    have h2 : x.pc ≠ 156 := by omega
    simp [w0SkOf, h1, h2]
  show (sites P L g w).init.b.sk = _
  rw [w0SkWord, this]; rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The strict step of the softmax-ready arrival (pc 1122)

The block ends: the block's end values become the carried statistics of the next block
(`dataNext` at `arrS`), and the stretch to the next head is exact (`arrSWinA`, `arrSWinB`). -/

/-! # The control stretch after the softmax-ready arrival (pcs 1123 to 255), exactly

The counter test (pc 1123), the rings' advance (pcs 1125-1142, three `selp`s on the parity tests),
the counters (pcs 1143-1144), and the test of the last block (pcs 1145-1146); then the loop's
head (pcs 253-255) or the epilogue's masked moves (pc 1147). The pieces with a `selp` end in
explicit lists, which the symbolic walk needs to restate the conditional values. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The registers the stretch reads. -/
@[expose]
def arrSIn : List Nat := [2884, 2883, 2953, 452, 451, 2952, 465]

/-- Live registers at the stretch's cuts. The handoff carries the rings, counters and warp word. -/
@[expose]
def arrSPathRegs (pc : Nat) : List Nat :=
  bif pc == 1146 then [452, 451, 2953, 2952, 2884, 2883, 117, Regs.reg_shfl_1_dst]
  else Regs.liveBefore pc

/-- The ring registers' values after the advance (pcs 1125-1142) with the counters (1143-1146). -/
@[expose]
def arrSLitB (d : Control.D) : List (Nat × Value) :=
  factsFrom (arrSPathRegs 1146) fun
    | 452 => .bits 16 (sel (psc d.sl d.ps) (i16 1) (i16 0))
    | 451 => .bits 16 (sel (pvc d.vs d.pv) (i16 1) (i16 0))
    | 2953 => w32 (andi (not32 d.sl) 1)
    | 2952 => w32 (nvs d.vs)
    | 2884 => w32 (addi d.cnt 1)
    | 2883 => w32 (addi d.bi 1)
    | 117 => .pred (scmpi .ne .b (addi d.cnt 1) 1)
    | _ => w32 w

private abbrev arrSProgress (d : Control.D) :=
  [(2952, w32 d.vs), (2884, w32 d.cnt), (2883, w32 d.bi), (465, w32 w)]

private abbrev arrSBeforeScore (d : Control.D) :=
  (114, Value.pred (psc d.sl d.ps)) :: (1718, w32 (not32 d.sl)) ::
    (451, .bits 16 d.pv) :: arrSProgress (w := w) d

private abbrev arrSBeforeSlot (d : Control.D) :=
  (115, Value.pred (scmpi .eq .b d.vs 3)) ::
    (452, .bits 16 (nps d.sl d.ps)) :: (2953, w32 (andi (not32 d.sl) 1)) ::
    (451, .bits 16 d.pv) :: arrSProgress (w := w) d

private abbrev arrSBeforeValue (d : Control.D) :=
  (116, Value.pred (pvc d.vs d.pv)) ::
    (452, .bits 16 (nps d.sl d.ps)) :: (2953, w32 (andi (not32 d.sl) 1)) ::
    arrSProgress (w := w) d

private abbrev arrSAfterWrap (d : Control.D) :=
  [(451, Value.bits 16 (npv d.vs d.pv)), (452, .bits 16 (nps d.sl d.ps)),
    (2953, w32 (andi (not32 d.sl) 1)), (2952, w32 (nvs d.vs)),
    (2884, w32 d.cnt), (2883, w32 d.bi), (465, w32 w)]

theorem arrSSegB (d : Control.D) :
    ∃ n, Seg kernel Assumptions.all L g n 1125
      ((Regs.w0FirstBlock, .pred false) :: factsFrom arrSIn (valueOf P L g w d)) 1146
          (arrSLitB (w := w) d) := by
  refine certThen (q := 1130) (H := arrSBeforeScore (w := w) d) ⟨5, ?_⟩ ?_
  · intro t ht
    cert_path_frame ht
  · refine certThen (q := 1133) (H := arrSBeforeSlot (w := w) d) ⟨3, ?_⟩ ?_
    · intro t ht
      cert_path_frame ht
    · refine certThen (q := 1136) (H := arrSBeforeValue (w := w) d) ⟨3, ?_⟩ ?_
      · intro t ht
        cert_path_frame ht
      · refine certThen (q := 1143) (H := arrSAfterWrap (w := w) d) ⟨7, ?_⟩ ⟨3, ?_⟩
        · intro t ht
          cert_path_frame ht
        · unfold arrSLitB
          intro t ht
          cert_path_frame ht

/-- The counter test (pc 1123). -/
theorem arrSSeg0 (d : Control.D) :
    ∃ n, Seg kernel Assumptions.all L g n 1123 (factsFrom arrSIn (valueOf P L g w d)) 1124
      ((Regs.w0FirstBlock, .pred (scmpi .eq .b d.cnt 0)) :: factsFrom arrSIn
          (valueOf P L g w d)) := by
  exact ⟨1, by wg0_cert_seg⟩

/-- The loop's head set-up (pcs 253-255), the facts of the stretch kept. -/
theorem arrSSegT (d : Control.D) :
    ∃ n, Seg kernel Assumptions.all L g n 253 (arrSLitB (w := w) d) 256
      ((Regs.w0ScoreWarp, .pred (scmpi .gt .s w 1)) :: (972, w32 9) :: (973, w32 128) ::
        arrSLitB (w := w) d) := by
  unfold arrSLitB
  exact ⟨3, by wg0_cert_seg⟩

/-- **The stretch with the rings' advance, to the loop's head** (pcs 1123 to 255). -/
theorem arrSCoreB (d : Control.D) (h0 : scmpi .eq .b d.cnt 0 = false)
    (h117 : scmpi .ne .b (addi d.cnt 1) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1123 (factsFrom arrSIn (valueOf P L g w d)) 256
      ((Regs.w0ScoreWarp, .pred (scmpi .gt .s w 1)) :: (972, w32 9) :: (973, w32 128) ::
        arrSLitB (w := w) d) := by
  obtain ⟨n1, h1⟩ := arrSSeg0 (P := P) (L := L) (g := g) (w := w) d
  rw [h0] at h1
  have hb := exactBranch (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    false (mla_code% 1124)
    (F := (Regs.w0FirstBlock, .pred false) :: factsFrom arrSIn (valueOf P L g w d))
    bra_rule noSegments.segFreePc (List.mem_cons_self ..)
  obtain ⟨n2, h2⟩ := arrSSegB (P := P) (L := L) (g := g) (w := w) d
  have hb2 := exactBranch (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    true (mla_code% 1146) (F := arrSLitB (w := w) d)
    bra_rule noSegments.segFreePc (by simp [arrSLitB, arrSPathRegs, factsFrom, h117])
  obtain ⟨n3, h3⟩ := arrSSegT (L := L) (g := g) (w := w) d
  exact ⟨_, h1.comp (hb.comp (h2.comp (hb2.comp h3)))⟩

/-- The facts after the counters when the block is the last (no ring advance). -/
@[expose]
def arrSLitA (d : Control.D) : List (Nat × Value) :=
  (2884, w32 (addi d.cnt 1)) :: (2883, w32 (addi d.bi 1)) ::
    (Regs.w0MoreBlocks, .pred (scmpi .ne .b (addi d.cnt 1) 1)) ::
    factsFrom [2953, 452, 451, 2952, 465] (valueOf P L g w d)

theorem arrSSegA (d : Control.D) :
    ∃ n, Seg kernel Assumptions.all L g n 1143
      ((Regs.w0FirstBlock, .pred true) :: factsFrom arrSIn (valueOf P L g w d)) 1146
      (arrSLitA (P := P) (L := L) (g := g) (w := w) d) := by
  unfold arrSLitA
  exact ⟨3, by wg0_cert_seg⟩

theorem arrSSegTA (d : Control.D) :
    ∃ n, Seg kernel Assumptions.all L g n 253 (arrSLitA (P := P) (L := L) (g := g) (w := w) d) 256
      ((Regs.w0ScoreWarp, .pred (scmpi .gt .s w 1)) :: (972, w32 9) :: (973, w32 128) ::
        arrSLitA (P := P) (L := L) (g := g) (w := w) d) := by
  unfold arrSLitA
  exact ⟨3, by wg0_cert_seg⟩

/-- The head of the stretch when the block is the last (the counter is zero). -/
theorem arrSHeadA (d : Control.D) (h0 : scmpi .eq .b d.cnt 0 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1123 (factsFrom arrSIn (valueOf P L g w d)) 1146
      (arrSLitA (P := P) (L := L) (g := g) (w := w) d) := by
  obtain ⟨n1, h1⟩ := arrSSeg0 (P := P) (L := L) (g := g) (w := w) d
  rw [h0] at h1
  have hb := exactBranch (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    true (mla_code% 1124)
    (F := (Regs.w0FirstBlock, .pred true) :: factsFrom arrSIn (valueOf P L g w d))
    bra_rule noSegments.segFreePc (List.mem_cons_self ..)
  obtain ⟨n2, h2⟩ := arrSSegA (P := P) (L := L) (g := g) (w := w) d
  exact ⟨_, h1.comp (hb.comp h2)⟩

theorem arrSCoreA (d : Control.D) (h0 : scmpi .eq .b d.cnt 0 = true)
    (h117 : scmpi .ne .b (addi d.cnt 1) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1123 (factsFrom arrSIn (valueOf P L g w d)) 256
      ((Regs.w0ScoreWarp, .pred (scmpi .gt .s w 1)) :: (972, w32 9) :: (973, w32 128) ::
        arrSLitA (P := P) (L := L) (g := g) (w := w) d) := by
  obtain ⟨n1, h1⟩ := arrSHeadA (P := P) (L := L) (g := g) (w := w) d h0
  have hb2 := exactBranch (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    true (mla_code% 1146) (F := arrSLitA (P := P) (L := L) (g := g) (w := w) d)
    bra_rule noSegments.segFreePc (by simp only [arrSLitA, h117]; simp)
  obtain ⟨n3, h3⟩ := arrSSegTA (P := P) (L := L) (g := g) (w := w) d
  exact ⟨_, h1.comp (hb2.comp h3)⟩

/-- The exit: the stretch of the last block to the epilogue's masked moves (pc 1147). -/
theorem arrSCoreE (d : Control.D) (h0 : scmpi .eq .b d.cnt 0 = true)
    (h117 : scmpi .ne .b (addi d.cnt 1) 1 = false) :
    ∃ n, Seg kernel Assumptions.all L g n 1123 (factsFrom arrSIn (valueOf P L g w d)) 1147
      (arrSLitA (P := P) (L := L) (g := g) (w := w) d) := by
  obtain ⟨n1, h1⟩ := arrSHeadA (P := P) (L := L) (g := g) (w := w) d h0
  have hb2 := exactBranch (K := kernel) (A := Assumptions.all) (L := L) (g := g)
    false (mla_code% 1146) (F := arrSLitA (P := P) (L := L) (g := g) (w := w) d)
    bra_rule noSegments.segFreePc (by simp only [arrSLitA, h117]; simp)
  exact ⟨_, h1.comp hb2⟩

/-- The registers the stretch leaves alone, of the control table. -/
@[expose]
def arrSKeep : List Nat :=
  [459, 460, 463, 465, 469, 471, 472, 474, 475, 476, 988, 989, 990, 991, 992, 993, 994, 995, 996,
    2991, 2992, 2993, 2994, 2995, 2996, 2997, 2998, 2999, 3001]

/-- The positions of the stretch (the epilogue's masked moves included). -/
@[expose]
def arrSS : List Nat := [253, 254, 255] ++ List.range' 1123 31

theorem arrS_keep_eq (d d' : Control.D) : ∀ r ∈ arrSKeep,
    Control.valueOf P L g w d r = Control.valueOf P L g w d' r := by
  intro r hr
  simp only [arrSKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;>
  exact arrL_valueOf_off (by simp [Control.valuesLen]) (by simp [Control.valuesLoop])
    (by simp [Control.valuesLen]) (by simp [Control.valuesLoop])

/-- A window over the kept registers framed. -/
theorem arrS_frame {E : List (Nat × Value)} {pc : Nat} (d : Control.D)
    (h : ∃ n, Seg kernel Assumptions.all L g n 1123 (factsFrom arrSIn (valueOf P L g w d)) pc E) :
    ∃ n, Seg kernel Assumptions.all L g n 1123 (factsFrom (ctlLive 1123) (valueOf P L g w d)) pc
      (E ++ factsFrom arrSKeep (valueOf P L g w d)) := by
  obtain ⟨n, h⟩ := h
  have hf := Control.frameControl (H := factsFrom arrSKeep (valueOf P L g w d)) (S := arrSS)
    (by rw [factsFrom_keys]; kernel_rfl) (by kernel_rfl) h
  exact ⟨n, hf.weaken_start fun R hR =>
    (holds_append _ _ _).mpr ⟨holds_factsFrom_mono hR (by decide +kernel),
      holds_factsFrom_mono hR (by decide +kernel)⟩⟩

/-- Facts that hold register by register hold as a table. -/
theorem arrS_cover {R : Nat → Option Value} {F : List (Nat × Value)} {T : List Nat}
    {V : Nat → Value} (h : Holds R F) (hm : ∀ r ∈ T, ∃ v, (r, v) ∈ F ∧ v = V r) :
    Holds R (factsFrom T V) :=
  holds_of_pointwise fun r hr => by
    obtain ⟨v, hv, rfl⟩ := hm r hr
    exact holds_mem h hv

/-- **The stretch to the loop's head, with the rings' advance** on the control table. -/
theorem arrSWinB (d : Control.D) (h0 : scmpi .eq .b d.cnt 0 = false)
    (h117 : scmpi .ne .b (addi d.cnt 1) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1123
      (factsFrom (ctlLive 1123) (valueOf P L g w d)) 256
      (factsFrom (ctlLive 256) (valueOf P L g w { advance d with site := .bar0 })) := by
  obtain ⟨n, h⟩ := arrS_frame (P := P) (L := L) (g := g) (w := w) d
    (arrSCoreB (P := P) (L := L) (g := g) (w := w) d h0 h117)
  refine ⟨n, h.weaken_end fun R hR => ?_⟩
  have hs : ∀ r ∈ ctlLive 256, r ∉ arrSKeep →
      r ∈ [76, 451, 452, 972, 973, 2883, 2884, 2952, 2953] := by decide +kernel
  refine arrS_cover hR fun r hr => ?_
  by_cases hk : r ∈ arrSKeep
  · exact ⟨_, List.mem_append_right _ (mem_factsFrom hk), arrS_keep_eq d _ r hk⟩
  · have hr' := hs r hr hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    simp only [advance, h0, Bool.false_eq_true, ↓reduceIte]
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.pred (scmpi .gt .s w 1), by simp, rfl⟩
    · exact ⟨.bits 16 (sel (pvc d.vs d.pv) (i16 1) (i16 0)),
        by simp [arrSLitB, arrSPathRegs, factsFrom], rfl⟩
    · exact ⟨.bits 16 (sel (psc d.sl d.ps) (i16 1) (i16 0)),
        by simp [arrSLitB, arrSPathRegs, factsFrom], rfl⟩
    · exact ⟨w32 9, by simp, rfl⟩
    · exact ⟨w32 128, by simp, rfl⟩
    · exact ⟨w32 (addi d.bi 1), by simp [arrSLitB, arrSPathRegs, factsFrom], rfl⟩
    · exact ⟨w32 (addi d.cnt 1), by simp [arrSLitB, arrSPathRegs, factsFrom], rfl⟩
    · exact ⟨w32 (nvs d.vs), by simp [arrSLitB, arrSPathRegs, factsFrom], rfl⟩
    · exact ⟨w32 (andi (not32 d.sl) 1), by simp [arrSLitB, arrSPathRegs, factsFrom], rfl⟩

/-- The counters' advance leaves the ring registers' values alone. -/
theorem arrS_ring_eq (d : Control.D) (s : Site) (c b : BitVec 64) :
    ∀ r ∈ [451, 452, 2952, 2953, 465],
      Control.valueOf P L g w { d with site := s, cnt := c, bi := b } r =
        Control.valueOf P L g w d r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Control.valueOf, Control.values, List.append_assoc]
    rw [arrL_lookup_off (a := Control.valuesLen d) (by simp [Control.valuesLen]),
      arrL_lookup_off (a := Control.valuesLen { d with site := s, cnt := c, bi := b })
        (by simp [Control.valuesLen])]
    rfl

/-- **The stretch of the last block** (no ring advance), to the loop's head: the facts. -/
theorem arrSWinA (d : Control.D) (h0 : scmpi .eq .b d.cnt 0 = true)
    (h117 : scmpi .ne .b (addi d.cnt 1) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1123
      (factsFrom (ctlLive 1123) (valueOf P L g w d)) 256
      (factsFrom (ctlLive 256) (valueOf P L g w { advance d with site := .bar0 })) := by
  obtain ⟨n, h⟩ := arrS_frame (P := P) (L := L) (g := g) (w := w) d
    (arrSCoreA (P := P) (L := L) (g := g) (w := w) d h0 h117)
  refine ⟨n, h.weaken_end fun R hR => ?_⟩
  have hs : ∀ r ∈ ctlLive 256, r ∉ arrSKeep →
      r ∈ [76, 451, 452, 972, 973, 2883, 2884, 2952, 2953] := by decide +kernel
  refine arrS_cover hR fun r hr => ?_
  by_cases hk : r ∈ arrSKeep
  · exact ⟨_, List.mem_append_right _ (mem_factsFrom hk), arrS_keep_eq d _ r hk⟩
  · have hr' := hs r hr hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    simp only [advance, h0, ↓reduceIte]
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.pred (scmpi .gt .s w 1), by simp, rfl⟩
    · exact ⟨valueOf P L g w d 451, by simp [arrSLitA, factsFrom],
        (arrS_ring_eq d _ _ _ 451 (by simp)).symm⟩
    · exact ⟨valueOf P L g w d 452, by simp [arrSLitA, factsFrom],
        (arrS_ring_eq d _ _ _ 452 (by simp)).symm⟩
    · exact ⟨w32 9, by simp, rfl⟩
    · exact ⟨w32 128, by simp, rfl⟩
    · exact ⟨w32 (addi d.bi 1), by simp [arrSLitA], rfl⟩
    · exact ⟨w32 (addi d.cnt 1), by simp [arrSLitA], rfl⟩
    · exact ⟨valueOf P L g w d 2952, by simp [arrSLitA, factsFrom],
        (arrS_ring_eq d _ _ _ 2952 (by simp)).symm⟩
    · exact ⟨valueOf P L g w d 2953, by simp [arrSLitA, factsFrom],
        (arrS_ring_eq d _ _ _ 2953 (by simp)).symm⟩

/-- **The stretch of the last block to the epilogue's masked moves** (pc 1147). -/
theorem arrSWinE (d : Control.D) (h0 : scmpi .eq .b d.cnt 0 = true)
    (h117 : scmpi .ne .b (addi d.cnt 1) 1 = false) :
    ∃ n, Seg kernel Assumptions.all L g n 1123
      (factsFrom (ctlLive 1123) (valueOf P L g w d)) 1147
      (factsFrom (ctlLive 1147) (valueOf P L g w { advance d with site := .ebar0 })) := by
  obtain ⟨n, h⟩ := arrS_frame (P := P) (L := L) (g := g) (w := w) d
    (arrSCoreE (P := P) (L := L) (g := g) (w := w) d h0 h117)
  refine ⟨n, h.weaken_end fun R hR => ?_⟩
  have hs : ∀ r ∈ ctlLive 1147, r ∉ arrSKeep → r ∈ [452, 2953] := by decide +kernel
  refine arrS_cover hR fun r hr => ?_
  by_cases hk : r ∈ arrSKeep
  · exact ⟨_, List.mem_append_right _ (mem_factsFrom hk), arrS_keep_eq d _ r hk⟩
  · have hr' := hs r hr hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    simp only [advance, h0, ↓reduceIte]
    rcases hr' with rfl | rfl
    · exact ⟨valueOf P L g w d 452, by simp [arrSLitA, factsFrom],
        (arrS_ring_eq d _ _ _ 452 (by simp)).symm⟩
    · exact ⟨valueOf P L g w d 2953, by simp [arrSLitA, factsFrom],
        (arrS_ring_eq d _ _ _ 2953 (by simp)).symm⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- The carried statistics after the block: its end values. -/
@[expose]
def arrNext (L : Launch) (b : Blk) : Blk :=
  { m := lookupD (wF (scX L) .arrS b) 2950, l := lookupD (wF (scX L) .arrS b) 2955,
    mx := lookupD (wF (scX L) .arrS b) 2885, sk := lookupD (wF (scX L) .arrS b) 2880 }

/-- **An event at the arrival** that continues at the next instruction, to the successor `c'`. -/
theorem skW_arr {d : D} {c' : Control.D} {ins0 : Instr} {pc pc' : Nat}
    (hs : d.c.site = .arrS) (hp : d.c.site.pc = pc) (hp' : c'.site.pc = pc')
    (hc : kernel.code[d.c.site.pc]? = some ins0)
    (hadv : ∀ {t e u}, Fires d.c.site.pc (eventTmpl Assumptions.all L g t ins0.op) e (some u) →
      u = PTX.next t)
    (hel1 : Control.elems d.c.site = 1) (hok : d.ok = true)
    (hsucc : ∀ e, Control.succ P L g w d.c e = some (some c'))
    (he1 : d.c.el = 0 → c'.el = 0)
    (hel : d.c.el = 0 → c'.el < Control.elems c'.site)
    (hseg : ∃ n, Seg kernel Assumptions.all L g n (pc + 1)
      (Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) pc'
      (Control.facts P L g w c' ++ wF (scX L) c'.site (arrNext L d.b))) (e : Event) :
    (sites P L g w).StepFor d e := by
  have hn : ∀ e, (sites P L g w).next d e =
      some (some ⟨c', arrNext L d.b, d.hist ++ [d.b], true⟩) := by
    intro e
    show (Control.succ P L g w d.c e).map _ = _
    rw [hsucc e]
    show some (some (dataNext L d c' e)) = _
    simp only [dataNext, hs, hok, arrNext]
  refine fun {t u} ins hat hi hc' hf => ?_
  have he0 := el0_of_one hel1 hi
  let dst : D := ⟨c', arrNext L d.b, d.hist ++ [d.b], true⟩
  refine advanceStrictFor (C := sites P L g w) (d := d) (dn := dst)
    (F := stateFacts P L g w d) (G := stateFacts P L g w dst)
    hc hadv (hn e) ?_ ?_ (hel he0) ?_ ins hat hi hc' hf
  · intro v hv
    exact ⟨hv.1, hv.2.1.trans he0, hv.2.2.1.trans (by simp [Control.D.acc, he0]), hv.2.2.2⟩
  · intro v hv
    exact ⟨hv.1, hv.2.1.trans (he1 he0).symm,
      hv.2.2.1.trans (by simp [dst, Control.D.acc, he1 he0]), hv.2.2.2⟩
  · show ∃ n, Seg _ _ _ _ _ (d.c.site.pc + 1) _ c'.site.pc _
    rw [hp, hp']
    have hf0 : stateFacts P L g w d =
        Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b := facts_ok hok
    have hf1 : stateFacts P L g w ⟨c', arrNext L d.b, d.hist ++ [d.b], true⟩ =
        Control.facts P L g w c' ++ wF (scX L) c'.site (arrNext L d.b) := facts_ok rfl
    rw [hf0, hf1]
    exact hseg

/-- The carried facts of the next block, from the block's end facts. -/
theorem arrS_carry {R : Nat → Option Value} {d : D}
    (h : Holds R (wF (scX L) .arrS d.b)) :
    Holds R (wF (scX L) .bar0 (arrNext L d.b)) :=
  holds_lookupD (live := [467, 3243, 2950, 2955, 2885, 2880]) h (by kernel_rfl)

/-- **The window of the arrival to the next block's head**, over the control table and the
carried facts. -/
theorem arrS_bar (d : D) (hs : d.c.site = .arrS)
    (h117 : scmpi .ne .b (addi d.c.cnt 1) 1 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 1123
      (Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) 256
      (Control.facts P L g w { Control.advance d.c with site := .bar0 } ++
        wF (scX L) .bar0 (arrNext L d.b)) := by
  have hp : d.c.site.pc = 1122 := by rw [hs]; rfl
  obtain ⟨n, h⟩ : ∃ n, Seg kernel Assumptions.all L g n 1123
      (factsFrom (Control.ctlLive 1123) (Control.valueOf P L g w d.c)) 256
      (factsFrom (Control.ctlLive 256) (Control.valueOf P L g w
        { Control.advance d.c with site := .bar0 })) := by
    cases h0 : scmpi .eq .b d.c.cnt 0
    · exact arrSWinB d.c h0 h117
    · exact arrSWinA d.c h0 h117
  have hf := Control.frameControl (H := wF (scX L) .bar0 (arrNext L d.b)) (S := arrSS)
    (by kernel_rfl)
    (by kernel_rfl) h
  refine ⟨n, (hf.weaken_start fun R hR => ?_).weaken_end fun R hR => ?_⟩
  · obtain ⟨hc, hd⟩ := (holds_append _ _ _).mp hR
    rw [hs] at hd
    unfold Control.facts at hc
    rw [hp] at hc
    exact (holds_append _ _ _).mpr ⟨holds_factsFrom_mono hc (by decide +kernel),
      arrS_carry hd⟩
  · exact hR

theorem advance_el (c : Control.D) : (Control.advance c).el = c.el := by
  unfold Control.advance; split <;> rfl

/-- **The strict step at pc 1122**, when the block is not the last. -/
theorem sk_1122b (d : D) (hs : d.c.site = .arrS) (hok : d.ok = true)
    (h117 : scmpi .ne .b (Control.advance d.c).cnt 1 = true) (e : Event) :
    (sites P L g w).StepFor d e := by
  have h117' : scmpi .ne .b (addi d.c.cnt 1) 1 = true := by
    have : (Control.advance d.c).cnt = addi d.c.cnt 1 := by
      unfold Control.advance; split <;> rfl
    rwa [this] at h117
  have key : ∀ e, (sites P L g w).StepFor d e := by
    refine skW_arr (pc := 1122) (pc' := 256) (c' := { Control.advance d.c with site := .bar0 })
      hs (by rw [hs]; rfl) rfl (by rw [hs]; exact Shard2.code_mbarArrive_2)
      (fun {t e u} hf => by rw [hs] at hf; exact mbarArriveContinues hf) (by rw [hs]; rfl) hok
      (fun e => by simp [Control.succ, hs, h117]) (fun h => by simpa [advance_el] using h)
      (fun h => by simp [advance_el, h, Control.elems]) ?_
    have := arrS_bar (P := P) (L := L) (g := g) (w := w) d hs h117'
    exact this
  exact fun {t u} => key e

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The strict window of the loop's exit (pcs 1147 to 1153)

The epilogue's first run (`Gen.e1_run`) with the control constants it writes kept: the barrier's
operands (registers 1725 and 1726) and the ring parity's low byte (register 2954). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The first run of the epilogue, with the control constants it writes among its facts. -/
theorem e1S (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 7 1147 (Gen.e1_facts0 V) 1154
      ((1725, Gen.e1_v1152 V) :: (1726, Gen.e1_v1153 V) :: (2954, Gen.e1_v1149 V) ::
        Gen.e1_facts1 V) (Gen.e1_cond V) :=
  certifiedWindow (items := Gen.e1_items0)
    (V5.Cert.checkCodeTable_of_slice_extractAt Shard2.shardCode_ok
      (pcs := List.range' 1147 7) (by kernel_rfl))
    ⟨⟨w0SegFree 1147,
          rule_w0 1147 rfl⟩,
     ⟨w0SegFree 1148, rule_coreCvtInt 1148 rfl Gen.e1_op1148 rfl rfl rfl rfl rfl⟩,
     ⟨w0SegFree 1149, rule_coreAnd 1149 rfl rfl⟩,
     ⟨w0SegFree 1150,
         rule_move 1150 rfl⟩,
     ⟨w0SegFree 1151,
         rule_move 1151 rfl⟩,
     ⟨w0SegFree 1152, rule_coreMov 1152 rfl rfl⟩,
     ⟨w0SegFree 1153, rule_coreMov 1153 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-- The ring parity register's value is the table's field. -/
theorem arrS_v452 (d : Control.D) :
    Control.valueOf P L g w d 452 = .bits 16 d.ps := by
  simp only [Control.valueOf, Control.values, List.append_assoc]
  rw [arrL_lookup_off (a := Control.valuesLen d) (by simp [Control.valuesLen])]
  rfl

/-- The barrier's operands and the parity's low byte, in the control table. -/
theorem arrS_vconst (d : Control.D) :
    Control.valueOf P L g w d 1725 = w32 9 ∧ Control.valueOf P L g w d 1726 = w32 128 ∧
      Control.valueOf P L g w d 2954 = w32 (Control.parW d.ps) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Control.valueOf, Control.values, List.append_assoc]
    rw [arrL_lookup_off (a := Control.valuesLen d) (by simp [Control.valuesLen])]
    rfl

/-- The facts the first run of the epilogue reads: the ring parity and the carried words. -/
@[expose]
def exitFacts (L : Launch) (c : Control.D) (b : Blk) : List (Nat × Value) :=
  (452, .bits 16 c.ps) :: wF (scX L) .bar0 (arrNext L b)

/-- The condition of the exit's window. -/
@[expose]
def exitCond (L : Launch) (c : Control.D) (b : Blk) : Prop :=
  Gen.e1_cond (lookupD (exitFacts L c b))

/-- The registers of the control table that are live at the epilogue's first barrier and
untouched by the run. -/
@[expose]
def exitKeep : List Nat :=
  [459, 460, 463, 465, 469, 471, 472, 2953, 2991, 2992, 2993, 2994, 2995, 2996, 2997, 2998,
    2999, 3001]

theorem arrS_exit (d : D) (hs : d.c.site = .arrS)
    (h0 : scmpi .eq .b d.c.cnt 0 = true) (h117 : scmpi .ne .b (addi d.c.cnt 1) 1 = false)
    (hc : exitCond L d.c d.b) :
    ∃ n, Seg kernel Assumptions.all L g n 1123
      (Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) 1154
      (Control.facts P L g w { Control.advance d.c with site := .ebar0 } ++
        wF (scX L) .ebar0 (arrNext L d.b)) := by
  have hp : d.c.site.pc = 1122 := by rw [hs]; rfl
  obtain ⟨n1, h1⟩ := arrSWinE (P := P) (L := L) (g := g) (w := w) d.c h0 h117
  have hf := Control.frameControl (H := wF (scX L) .bar0 (arrNext L d.b)) (S := arrSS)
    (by kernel_rfl)
    (by kernel_rfl) h1
  have h2 := (frameLocalSegment (H := factsFrom exitKeep (Control.valueOf P L g w
      { Control.advance d.c with site := .ebar0 }) ++ wF (scX L) .bar0 (arrNext L d.b))
    rulesFrame (e1S L g (lookupD (exitFacts L d.c d.b))) rfl (by kernel_rfl)
    (by rw [List.map_append, factsFrom_keys]; kernel_rfl)
    fun _ _ => PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.w0SegFree _).seg hc
  simp only [Control.advance, h0, ↓reduceIte] at hf h2 ⊢
  refine ⟨n1 + _, (hf.weaken_start fun R hR => ?_).comp
    ((h2.weaken_start fun R hR => ?_).weaken_end fun R hR => ?_)⟩
  · obtain ⟨hc', hd⟩ := (holds_append _ _ _).mp hR
    rw [hs] at hd
    unfold Control.facts at hc'
    rw [hp] at hc'
    exact (holds_append _ _ _).mpr ⟨holds_factsFrom_mono hc' (by decide +kernel),
      arrS_carry hd⟩
  · obtain ⟨hc', hd⟩ := (holds_append _ _ _).mp hR
    have h452 := holds_mem hc' (mem_factsFrom (show 452 ∈ Control.ctlLive 1147 by decide +kernel))
    rw [arrS_ring_eq d.c _ _ _ 452 (by simp), arrS_v452] at h452
    have hX : Holds R (exitFacts L d.c d.b) := ⟨h452, hd⟩
    exact (holds_append _ _ _).mpr
      ⟨holds_lookupD (live := [452, 2885, 2950, 2955]) hX (by kernel_rfl),
        (holds_append _ _ _).mpr ⟨holds_factsFrom_mono hc' (by decide +kernel), hd⟩⟩
  · obtain ⟨hl, hH⟩ := (holds_append _ _ _).mp hR
    obtain ⟨h1725, h1726, h2954, he1⟩ := hl
    obtain ⟨hK, hC⟩ := (holds_append _ _ _).mp hH
    obtain ⟨c1725, c1726, c2954⟩ := arrS_vconst (P := P) (L := L) (g := g) (w := w) d.c
    have hn : Holds R (factsFrom [1725, 1726, 2954] (Control.valueOf P L g w
        { site := .ebar0, el := d.c.el, a0 := d.c.a0, l0 := d.c.l0, l1 := d.c.l1,
          cnt := addi d.c.cnt 1, bi := addi d.c.bi 1, vs := d.c.vs, pv := d.c.pv, sl := d.c.sl,
          ps := d.c.ps, vt := d.c.vt })) := by
      refine ⟨?_, ?_, ?_, trivial⟩
      · show R 1725 = some (Control.valueOf P L g w _ 1725)
        rw [(arrS_vconst (P := P) (L := L) (g := g) (w := w) _).1]; exact h1725
      · show R 1726 = some (Control.valueOf P L g w _ 1726)
        rw [(arrS_vconst (P := P) (L := L) (g := g) (w := w) _).2.1]; exact h1726
      · show R 2954 = some (Control.valueOf P L g w _ 2954)
        rw [(arrS_vconst (P := P) (L := L) (g := g) (w := w) _).2.2]
        exact h2954
    have hall : Holds R (factsFrom (exitKeep ++ [1725, 1726, 2954]) (Control.valueOf P L g w
        { site := .ebar0, el := d.c.el, a0 := d.c.a0, l0 := d.c.l0, l1 := d.c.l1,
          cnt := addi d.c.cnt 1, bi := addi d.c.bi 1, vs := d.c.vs, pv := d.c.pv, sl := d.c.sl,
          ps := d.c.ps, vt := d.c.vt })) := by
      unfold factsFrom
      rw [List.map_append]
      exact (holds_append _ _ _).mpr ⟨hK, hn⟩
    have hmono : ∀ r ∈ Control.ctlLive 1154, r ∈ exitKeep ++ [1725, 1726, 2954] := by
      decide +kernel
    have h2880 := holds_lookupD (live := [2880]) hC (by kernel_rfl)
    exact (holds_append _ _ _).mpr ⟨holds_factsFrom_mono hall hmono,
      (holds_append _ _ _).mpr ⟨he1, h2880⟩⟩

/-- **The strict step at pc 1122**: the arrival ends the block; at the last block the epilogue's
first run is under its condition. -/
theorem sk_1122 (d : D) (hs : d.c.site = .arrS) (hok : d.ok = true)
    (hc : scmpi .ne .b (Control.advance d.c).cnt 1 = false → exitCond L d.c d.b) (e : Event) :
    (sites P L g w).StepFor d e := by
  by_cases h117 : scmpi .ne .b (Control.advance d.c).cnt 1 = true
  · exact sk_1122b d hs hok h117 e
  · have h117' : scmpi .ne .b (Control.advance d.c).cnt 1 = false := by simpa using h117
    have hsucc : ∀ e, Control.succ P L g w d.c e =
        some (some { Control.advance d.c with site := .ebar0 }) := by
      intro e; simp [Control.succ, hs, h117']
    obtain ⟨hz, hnz⟩ := exit_cnt (P := P) (L := L) (g := g) (w := w) (e := e) hs
      (hsucc e) rfl
    have key : ∀ e, (sites P L g w).StepFor d e := by
      refine skW_arr (pc := 1122) (pc' := 1154)
        (c' := { Control.advance d.c with site := .ebar0 })
        hs (by rw [hs]; rfl) rfl (by rw [hs]; exact Shard2.code_mbarArrive_2)
        (fun {t e u} hf => by rw [hs] at hf; exact mbarArriveContinues hf)
        (by rw [hs]; rfl) hok hsucc (fun h => by simpa [advance_el] using h)
        (fun h => by simp [advance_el, h, Control.elems]) ?_
      exact arrS_exit (P := P) (L := L) (g := g) (w := w) d hs hz hnz (hc h117')
    exact fun ins => key e ins

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The conditions of warpgroup 0's strict windows

`WinCond L g d e`: for each site whose window runs arithmetic that can fault, the condition the
window's strict step (`sk_<pc>`) takes, for the state `d` and the event `e`. The field `w<pc>` is
the hypothesis of `sk_<pc>` as an implication on the site. -/

/-! # The strict step of the `setmaxnreg` (pc 103)

The window to the next site is exact (`smrSegS`); the successor may leave the block's chain (the
batch is over), where the data machine states no facts (`skW_nxg`). -/

/-! # The strict step of the rescale fence (pc 711)

The window after the fence: the pack of the scale factor (pc 712, exact when the factor is a
four-byte word) and the factor pair's run (`alpha_run`), framed over the control facts. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The pack at pc 712 writes the factor with a zero high half when the factor is a word. -/
theorem exec_pack712_ok {t : TState} (hpc : t.pc = 712) {v : Value} (h : t.regs 2951 = some v)
    (h4 : v.bytes = 4) :
    execLocalA Assumptions.all L g t pack712 =
      .ok (PTX.next (setReg t 3565 (joinValue v (.bits 32 0)))) := by
  rw [execLocalA_712 hpc]
  have hd : Assumptions.deadPackWords t.pc = some (3565, 2951, 1715) := by rw [hpc]; rfl
  simp [Assumptions.deadPackRule, pack712, hd, readValue, readReg, h, h4, bind, Except.bind,
    pure, Except.pure]

/-- **The strict pack at pc 712**, for a factor that is a word. -/
theorem segS_712 (L : Launch) (g : Nat) (V : Nat → Value) (hb : (V 2951).bytes = 4) :
    ∃ n, Seg kernel Assumptions.all L g n 712
      (factsFrom [2951, 467, 3243, 2950, 2955, 2885, 2880] V) 713
      ((3565, joinValue (V 2951) (.bits 32 0)) ::
        factsFrom [2951, 467, 3243, 2950, 2955, 2885, 2880] V) := by
  refine ⟨1, fun t ht => ?_⟩
  obtain ⟨hpc, -, -, -, hF⟩ := id ht
  have h := holds_mem hF (mem_factsFrom (show 2951 ∈ [2951, 467, 3243, 2950, 2955, 2885, 2880]
    by decide))
  have hc : kernel.code[712]? = some ⟨none, pack712⟩ :=
    PTX.V5.Cert.codeTable_at Paths1.path_entry_91_ok (i := 0) rfl
  exact ⟨_, runOneLocal hc rfl ht (exec_pack712_ok hpc h hb),
    At.set ht (not_mem_factsFrom (by decide))⟩

/-- The factor pair's run, with the constant it moves into register 1263 (a control constant)
kept among its facts. -/
theorem alphaS (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 3 713 (alpha_facts0 V) 716
      [(1263, alpha_v715 V), (3312, alpha_v714 V)] (alpha_cond V) :=
  alpha_run_with_control L g V

/-- The condition of the window after the fence. -/
@[expose]
def rsfCond (x : BitVec 64) (b : Blk) : Prop :=
  (lookupD (f_fin x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
    (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt) 2951).bytes = 4 ∧
  alpha_cond (lookupD (f_a0 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
    (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt))

/-- The window of the fence, over the data facts alone; it ends with the constant moved into
register 1263. -/
theorem rsfWinS (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool)
    (hb : (lookupD (f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) 2951).bytes = 4)
    (c : alpha_cond (lookupD (f_a0 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))) :
    ∃ n, Seg kernel Assumptions.all L g n 712
      (f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) 716
      ((1263, alpha_v715 (lookupD (f_a0 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))) ::
        f_blk x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) := by
  obtain ⟨n1, h1⟩ := segS_712 L g (lookupD (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7
    pm vt)) hb
  refine ⟨n1 + _, h1.comp ((frameLocalSegment
    (H := (f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7
      pm vt)) rulesFrame
      (alphaS L g (lookupD (f_a0 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)))
      rfl (by kernel_rfl) (by kernel_rfl) fun _ _ => w0SegFree _).seg c)⟩

/-- The constant register 1263 after the fence's window is the control machine's value. -/
theorem alpha_v715_eq (V : Nat → Value) (c : Control.D) :
    alpha_v715 V = Control.valueOf P L g w { c with site := .rld 0 } 1263 := by
  simp only [alpha_v715]
  rfl

/-- **The strict step at pc 711** (the rescale fence), under the window's condition. -/
theorem sk_711 (d : D) (hs : d.c.site = .rsf) (hok : d.ok = true) (hc : rsfCond (scX L) d.b)
    (e : Event) : (sites P L g w).StepFor d e := by
  refine skW_nx (pc := 711) (pc' := 716) (by rw [hs]; rfl) rfl
    (c' := { d.c with site := .rld 0 }) (b' := d.b) (by rw [hs]; decide)
    (by rw [hs]; exact Shard1.code_tc_9)
    (fun {t e u} hf => by
      rw [hs] at hf
      exact tcPlainContinues (.inl rfl) hf) (by rw [hs]; decide) hok
    (fun e => by simp [Control.succ, hs]) (by simp [succOk, hs])
    (fun _ => by simp [record, hs]) (fun h => h)
    (fun h => by simp [Control.elems, h]) ?_ e
  obtain ⟨n, h⟩ := rsfWinS L g (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi d.b.mw (d.b.pw 0)
    (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) d.b.pm d.b.vt
    hc.1 hc.2
  have h3 := Control.frameControl (H := factsFrom ((Control.ctlLive 716).erase 1263)
    (Control.valueOf P L g w { d.c with site := .rld 0 }))
    (S := [712, 713, 714, 715]) (by rw [factsFrom_keys]; kernel_rfl)
    (by kernel_rfl) h
  have e1 : wF (scX L) d.c.site d.b = f_fin (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi
      d.b.mw (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6)
      (d.b.pw 7) d.b.pm d.b.vt := by rw [hs]; rfl
  have e2 : wF (scX L) (Site.rld 0) d.b = f_blk (scX L) d.b.m d.b.l d.b.mx d.b.sk d.b.lo d.b.hi
      d.b.mw (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6)
      (d.b.pw 7) d.b.pm d.b.vt := rfl
  refine ⟨n, (h3.weaken_start fun R hR => ?_).weaken_end fun R hR => ?_⟩
  · rw [e1] at hR
    have hs' := (holds_append _ _ _).mp hR
    refine (holds_append _ _ _).mpr ⟨hs'.2, facts_sub_erase (c := d.c)
      (c' := { d.c with site := .rld 0 }) rfl (fun q hq => ?_) R hs'.1⟩
    have hl : ∀ q ∈ (Control.ctlLive 716).erase 1263, q ∈ Control.ctlLive 711 := by
      decide +kernel
    have hp : d.c.site.pc = 711 := by rw [hs]; rfl
    rw [hp]
    exact hl q hq
  · rw [e2]
    have hs' := (holds_append _ _ _).mp hR
    have h4 := facts_of_erase (P := P) (L := L) (g := g) (w := w)
      (c := { d.c with site := .rld 0 }) (r := 1263) (R := R)
      (by show 1263 ∈ Control.ctlLive 716; decide +kernel)
      (by rw [← alpha_v715_eq (P := P) (L := L) (g := g) (w := w) _ d.c]; exact hs'.1.1) hs'.2
    exact (holds_append _ _ _).mpr ⟨h4, hs'.1.2⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- **An event that continues at the next instruction**, whether or not the successor is on the
chain (the data facts are those of the chain's successor, else none). -/
theorem skW_nxg {d : D} {c' : Control.D} {ins0 : Instr} {b' : Blk} {pc pc' : Nat}
    (hp : d.c.site.pc = pc) (hp' : c'.site.pc = pc') (hna : d.c.site ≠ .arrS)
    (hc : kernel.code[d.c.site.pc]? = some ins0)
    (hadv : ∀ {t e u}, Fires d.c.site.pc (eventTmpl Assumptions.all L g t ins0.op) e (some u) →
      u = PTX.next t)
    (hel1 : Control.elems d.c.site = 1) (hok : d.ok = true)
    (hsucc : ∀ e, Control.succ P L g w d.c e = some (some c'))
    (hrec : ∀ e, record d.c e d.b = b')
    (he1 : d.c.el = 0 → c'.el = 0)
    (hel : d.c.el = 0 → c'.el < Control.elems c'.site)
    (hseg : ∃ n, Seg kernel Assumptions.all L g n (pc + 1)
      (Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b) pc'
      (Control.facts P L g w c' ++ if succOk d.c c' = true then wF (scX L) c'.site b' else []))
    (e : Event) : (sites P L g w).StepFor d e := by
  by_cases hso : succOk d.c c' = true
  · simp only [hso, ↓reduceIte] at hseg
    exact skW_nx hp hp' hna hc hadv hel1 hok hsucc hso hrec he1 hel hseg e
  · have hso' : succOk d.c c' = false := by simpa using hso
    simp only [hso, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hseg
    have hn : ∀ e, (sites P L g w).next d e = some (some ⟨c', b', d.hist, false⟩) := by
      intro e
      show (Control.succ P L g w d.c e).map _ = _
      rw [hsucc e]
      show some (some (dataNext L d c' e)) = _
      rw [dataNext_eq hna, hrec e, hso']
      simp [hok]
    intro ins hat hi hc' hf
    have he0 := el0_of_one hel1 hi
    let dst : D := ⟨c', b', d.hist, false⟩
    refine advanceStrictFor (C := sites P L g w) (d := d) (dn := dst)
      (F := stateFacts P L g w d) (G := stateFacts P L g w dst)
      hc hadv (hn e) ?_ ?_ (hel he0) ?_ ins hat hi hc' hf
    · intro v hv
      exact ⟨hv.1, hv.2.1.trans he0, hv.2.2.1.trans (by simp [Control.D.acc, he0]), hv.2.2.2⟩
    · intro v hv
      exact ⟨hv.1, hv.2.1.trans (he1 he0).symm,
        hv.2.2.1.trans (by simp [dst, Control.D.acc, he1 he0]), hv.2.2.2⟩
    · show ∃ n, Seg _ _ _ _ _ (d.c.site.pc + 1) _ c'.site.pc _
      rw [hp, hp']
      have hf0 : stateFacts P L g w d =
          Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b := facts_ok hok
      rw [hf0]
      exact hseg.imp fun n h => h.weaken_end fun R hR => by
        show Holds R (Control.facts P L g w c' ++ dF L ⟨c', b', d.hist, false⟩)
        simp only [dF, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact hR

/-- The window's end facts, restated as the step asks (on the chain or off it). -/
theorem smr_end {d : D} {c' : Control.D} {b' : Blk} {R : Nat → Option Value}
    (hw : succOk d.c c' = true → wF (scX L) c'.site b' = Control.smrData L)
    (hR : Holds R (Control.facts P L g w c' ++ Control.smrData L)) :
    Holds R (Control.facts P L g w c' ++
      if succOk d.c c' = true then wF (scX L) c'.site b' else []) := by
  by_cases hso : succOk d.c c' = true
  · simp only [hso, ↓reduceIte, hw hso]
    exact hR
  · simp only [hso, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact ((holds_append _ _ _).mp hR).1

/-- **The strict step at pc 103** (the `setmaxnreg`), for a thread that is launched. -/
theorem sk_103 (hp : Pre P L m) (hg : g < L.threads ∧ g / L.block < L.grid) (d : D)
    (hs : d.c.site = .smr) (hok : d.ok = true) (e : Event) :
    (sites P L g w).StepFor d e := by
  have hp103 : d.c.site.pc = 103 := by rw [hs]; rfl
  have hw : succOk d.c (Control.afterSmr P L g w d.c) = true →
      wF (scX L) (Control.afterSmr P L g w d.c).site { d.b with sk := mxI } =
        Control.smrData L := by
    intro h
    simp only [succOk, hs, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h <;> rw [h] <;> rfl
  have hw0 : wF (scX L) d.c.site d.b = [] := by rw [hs]; rfl
  have key : ∀ e, (sites P L g w).StepFor d e := by
    refine skW_nxg (pc := 103) (pc' := (Control.afterSmr P L g w d.c).site.pc)
      (c' := Control.afterSmr P L g w d.c) (b' := { d.b with sk := mxI }) hp103 rfl
      (by rw [hs]; decide) (by rw [hs]; exact Wg0V5.acquireCode)
      (fun {t e u} hf => by rw [hs] at hf; exact Wg0V5.acquireNext hf) (by rw [hs]; rfl) hok
      (fun e => by simp [Control.succ, hs]) (fun e => by simp [record, hs])
      (fun h => by rw [Control.afterSmr_el (P := P) (L := L) (g := g) (w := w)]; exact h)
      (fun h => by
        rw [Control.afterSmr_el (P := P) (L := L) (g := g) (w := w), h]
        exact Control.elems_pos _) ?_
    obtain ⟨n, h⟩ := Control.smrSegS (w := w) hp hg d.c
    generalize Control.afterSmr P L g w d.c = c' at h hw ⊢
    refine ⟨n, (h.weaken_start fun R hR => ?_).weaken_end fun R hR => ?_⟩
    · rw [hw0, List.append_nil] at hR
      unfold Control.facts at hR
      rw [hp103] at hR
      exact hR
    · exact smr_end hw hR
  exact fun {t u} => key e

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

structure WinCond (L : Launch) (g : Nat) (d : D) (e : Event) : Prop where
  /-- pc 156. -/
  w156 : d.c.site = .sink →
    ∀ x bs, e.kind = .nc x bs →
      ∃ y, rebuild 3 bs = .ok (.bits 32 y) ∧ sinkCondition (.bits 32 y)
  /-- pc 289. -/
  w289 : d.c.site = (.vm) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ (Gen.mask_cond (lookupD (s_vm (scX
    L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (v)))) ∧ (pk394_cond (lookupD
    (m_vm (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (v))))
  /-- Each non-final peer store continues through the next pack. -/
  peerStore : ∀ k : Fin 7, d.c.site = .pst k.castSucc →
    peerStorePackCond k (lookupD (wF (scX L) (.pst k.castSucc) d.b))
  /-- pc 475. -/
  w475 : d.c.site = (.bar1) →
    pk476_cond (lookupD (f_pst7 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi)
    (d.b.mw)))
  /-- pc 477. -/
  w477 : d.c.site = (.pld 0) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 0 (lookupD
    (s_pld0 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.c.a0, v))))
  /-- pc 482. -/
  w482 : d.c.site = (.pld 1) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 1 (lookupD
    (s_pld1 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
    (d.c.a0, v))))
  /-- pc 487. -/
  w487 : d.c.site = (.pld 2) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 2 (lookupD
    (s_pld2 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
    (d.b.pw 1) (d.c.a0, v))))
  /-- pc 492. -/
  w492 : d.c.site = (.pld 3) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 3 (lookupD
    (s_pld3 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
    (d.b.pw 1) (d.b.pw 2) (d.c.a0, v))))
  /-- pc 497. -/
  w497 : d.c.site = (.pld 4) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 4 (lookupD
    (s_pld4 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
    (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.c.a0, v))))
  /-- pc 502. -/
  w502 : d.c.site = (.pld 5) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 5 (lookupD
    (s_pld5 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
    (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.c.a0, v))))
  /-- pc 507. -/
  w507 : d.c.site = (.pld 6) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 6 (lookupD
    (s_pld6 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
    (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.c.a0, v))))
  /-- pc 512. -/
  w512 : d.c.site = (.pld 7) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → (PeerSum.condition 7
    (lookupD (s_pld7 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw)
    (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.c.a0, v))))
    ∧ (Gen.rmax_cond (lookupD (f_pld8 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo)
    (d.b.hi) (d.b.mw) (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw
    6) (d.c.a0, v)))))
  /-- pc 572. -/
  w572 : d.c.site = (.mld) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ mld_cond (lookupD (s_mld (scX L)
    (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0) (d.b.pw 1) (d.b.pw
    2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) (v)))
  /-- pc 578. -/
  w578 : d.c.site = .vote →
    ∀ m p r, e.kind = .voteMode .any m p r → voteCond (scX L) d.b r
  /-- pc 711. -/
  w711 : d.c.site = .rsf →
    rsfCond (scX L) d.b
  /-- The accumulator words of the chosen rescale chunk can be multiplied by the factor. -/
  rescale : ∀ c : Fin 4, d.c.site = .rldw c → RsCond c (lookupD (wF (scX L) (.rldw c) d.b))
  /-- pc 1122. -/
  w1122 : d.c.site = .arrS →
    scmpi .ne .b (Control.advance d.c).cnt 1 = false → exitCond L d.c d.b
  /-- pc 1157. -/
  w1157 : d.c.site = .eld →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ eldCond (L := L) (g := g) d.b v
  /-- pc 1187. -/
  w1187 : d.c.site = .efa →
    facCond (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe
  /-- The output chunk scales and packs its accumulator words. -/
  outputScale : ∀ c : Fin 4, d.c.site = .oldw c →
    EsCond c (lookupD (f_ow c.val (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))
      d.b.pe d.b.o))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

end

section

-- domain: valid-rows
public section

/-! # A canonical valid block behind the words a state has loaded

At a site of the loop, the words the state's block has loaded are those of one valid block
(`WCtx.canon`): the early facts of the valid trace after the event (`W0Early`) name a valid
block `w'`, and the words the event leaves in place are, once loaded (`W0Loaded`), the words
of `w'`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

/-- A word that reads as a finite number is not the default word. -/
theorem w0Fin_ne_pred {v : Value} (h : W0Fin v) : v ≠ .pred false := by
  rintro rfl
  obtain ⟨x, hx⟩ := h
  simp only [valFloat] at hx
  rw [bitsAsFloat_eq (by intro f h; cases h)] at hx
  simp [Value.bitPattern] at hx

/-- The words of a block are, where read, those of the valid block `w`. -/
structure EarlyEq (w u : W0Words) : Prop where
  lo : u.lo = [] ∨ u.lo = w.lo
  hi : u.hi = [] ∨ u.hi = w.hi
  mw : u.mw = .pred false ∨ u.mw = w.mw
  pw : ∀ k < 8, u.pw k = (.pred false, .pred false) ∨ u.pw k = w.pw k
  pm : u.pm = .pred false ∨ u.pm = w.pm

theorem wlo_snoc (seg : List Event) (e : Event) (h1 : e.pc ≠ 280) (h2 : e.pc ≠ 283) :
    (w0Words (seg ++ [e])).lo = (w0Words seg).lo := by
  simp [w0Words, w0Last_snoc, h1, h2]

theorem whi_snoc (seg : List Event) (e : Event) (h1 : e.pc ≠ 278) (h2 : e.pc ≠ 285) :
    (w0Words (seg ++ [e])).hi = (w0Words seg).hi := by
  simp [w0Words, w0Last_snoc, h1, h2]

theorem wmw_snoc (seg : List Event) (e : Event) (h1 : e.pc ≠ 289) :
    (w0Words (seg ++ [e])).mw = (w0Words seg).mw := by
  simp [w0Words, w0Last_snoc, h1]

theorem wpm_snoc (seg : List Event) (e : Event) (h1 : e.pc ≠ 572) :
    (w0Words (seg ++ [e])).pm = (w0Words seg).pm := by
  simp [w0Words, w0Last_snoc, h1]

theorem wpw_snoc (seg : List Event) (e : Event) {j : Nat} (hj : j < 8) (h1 : e.pc ≠ 477 + 5 * j) :
    (w0Words (seg ++ [e])).pw j = (w0Words seg).pw j := by
  simp only [w0Words, hj, ite_true, w0Peer_eq_pf, w0Pf_snoc]
  simp [h1]

/-- **A valid block behind the words of the trace after an event** (not the block's end). -/
theorem w0_early_snoc {sc : ℝ} {l : List Event} {e : Event} (hv : W0Valid sc (l ++ [e]))
    (h : e.pc ≠ w0ArrSPc) :
    ∃ w', W0Ok sc w' ∧ EarlyEq w' (w0Words ((w0Fin l).2 ++ [e])) := by
  have hE := hv.early
  unfold W0Early at hE
  rw [w0Fin_snoc_snd l e h] at hE
  rcases hE with h0 | ⟨w', hw', h1, h2, h3, h4, h5⟩
  · exact absurd h0 (by simp)
  · exact ⟨w', hw', ⟨h1, h2, h3, h4, h5⟩⟩


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-- The pieces of a word payload, by name. -/
theorem W0EvPayload.scoreHi {sc : ℝ} {l : List Event} {e : Event} (h : W0EvPayload sc l e) :
    ∀ vals, w0TcVals e = some vals → (e.pc = 278 ∨ e.pc = 285) →
    vals.length = 32 ∧ ∀ c < 32,
      V5.Core.Clean (vals.getD c (.pred false)) ∧ W0Fin (vals.getD c (.pred false)) := by
  obtain ⟨h1, -⟩ := h
  exact h1

theorem W0EvPayload.mask {sc : ℝ} {l : List Event} {e : Event} (h : W0EvPayload sc l e) :
    ∀ x bs, e.kind = .rd x bs → e.pc = 289 →
    ∃ n < 2 ^ 32, rebuild 3 bs = .ok (.bits 32 (BitVec.ofNat 64 n)) := by
  obtain ⟨-, -, -, h4, -⟩ := h
  exact h4

theorem W0EvPayload.peer {sc : ℝ} {l : List Event} {e : Event} (h : W0EvPayload sc l e) :
    ∀ x bs, e.kind = .rd x bs → (∃ k < 8, e.pc = 477 + 5 * k) →
    ∃ v, rebuild 3 bs = .ok v ∧ W0Fin (splitValue 64 v).1 ∧ W0Fin (splitValue 64 v).2 := by
  obtain ⟨-, -, -, -, h5, -⟩ := h
  exact h5

theorem W0EvPayload.peerMax {sc : ℝ} {l : List Event} {e : Event} (h : W0EvPayload sc l e) :
    ∀ x bs, e.kind = .rd x bs → e.pc = 572 →
    ∃ v, rebuild 3 bs = .ok v ∧ V5.Core.Clean v ∧ (W0Fin v ∨ v = w0NegInf) := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := h
  exact h6

theorem W0EvPayload.sink {sc : ℝ} {l : List Event} {e : Event} (h : W0EvPayload sc l e) :
    ∀ x bs, e.kind = .nc x bs → e.pc = 156 →
    ∃ (bits : Nat) (q : ℚ), bits < 2 ^ 32 ∧ f32Value bits = some q ∧
      rebuild 3 bs = .ok (b32 bits) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := h
  exact h7

theorem W0EvPayload.rowSum {sc : ℝ} {l : List Event} {e : Event} (h : W0EvPayload sc l e) :
    ∀ x bs, e.kind = .rd x bs → e.pc = 1157 →
    ∃ (v : Value) (p : ℝ), rebuild 3 bs = .ok v ∧ 0 ≤ p ∧ Rd v p ∧
      (w0MxCarry sc (w0Fin l).1 = ⊥ → p = 0) := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := h
  exact h8

theorem W0EvPayload.length {sc : ℝ} {l : List Event} {e : Event} (h : W0EvPayload sc l e) :
    ∀ x bs, e.kind = .nc x bs → (e.pc = 168 ∨ e.pc = 181) → ∃ v, rebuild 3 bs = .ok v := by
  obtain ⟨-, -, h3, -⟩ := h
  exact h3

theorem W0EvPayload.acc {sc : ℝ} {l : List Event} {e : Event} (h : W0EvPayload sc l e) :
    ∀ vals, w0TcVals e = some vals → e.pc ∈ w0OPcs →
    vals.length = 64 ∧ ∃ O : Nat → ℝ, ∀ i < 64, Rd (vals.getD i (.pred false)) (O i) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := h
  exact h9

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

/-- **The context of a window's condition**: the state `d` after the events `l`, the event `e`
fired at its site, in a valid trace with its typed words and the words its block has loaded. -/
structure WCtx (L : Launch) (g : Nat) (sc : ℝ) (l : List Event) (d : D) (e : Event) : Prop where
  hx : Rd (.bits 32 (scX L)) (sc : EReal)
  hI : InvW l d
  hOk : OkInv d
  hC : CarryW sc l d
  hSk : InvSk l d
  hE : InvE l d
  hpc : e.pc = d.c.site.pc
  hel : d.c.el < Control.elems d.c.site
  hv : W0Valid sc (l ++ [e])
  hpay : W0EvPayload sc l e
  hld : W0Loaded l e.pc

theorem WCtx.fields {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}
    (c : WCtx L g sc l d e) :
    d.b.lo = (w0Words (w0Fin l).2).lo ∧ d.b.hi = (w0Words (w0Fin l).2).hi ∧
      d.b.mw = (w0Words (w0Fin l).2).mw ∧ (∀ j, d.b.pw j = (w0Words (w0Fin l).2).pw j) ∧
      d.b.pm = (w0Words (w0Fin l).2).pm := by
  rw [w0Fin_snd]
  exact ⟨c.hI.lo, c.hI.hi, c.hI.mw, c.hI.pw, c.hI.pm⟩

/-- **The block behind a site of the loop**: the words the state has loaded are those of one valid
block `w'`. -/
theorem WCtx.canon {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}
    (c : WCtx L g sc l d e) (h1 : 289 ≤ e.pc) (h2 : e.pc < 1122) :
    ∃ w', W0Ok sc w' ∧ EarlyEq w' (w0Words ((w0Fin l).2 ++ [e])) ∧ d.b.lo = w'.lo ∧
      d.b.hi = w'.hi ∧ (289 < e.pc → d.b.mw = w'.mw) ∧
      (∀ j < 8, 477 + 5 * j < e.pc → d.b.pw j = w'.pw j) ∧
      (572 < e.pc → d.b.pm = w'.pm) := by
  obtain ⟨w', hw', hE⟩ := w0_early_snoc c.hv (by unfold w0ArrSPc; omega)
  obtain ⟨hlo, hhi, hmw, hpw, hpm⟩ := c.fields
  have hlo' := c.hld.score h1 (by omega)
  refine ⟨w', hw', hE, ?_, ?_, fun h => ?_, fun j hj h => ?_, fun h => ?_⟩
  · rw [hlo]
    have e1 := hE.lo
    rw [wlo_snoc _ _ (by omega) (by omega)] at e1
    exact e1.resolve_left hlo'.1
  · rw [hhi]
    have e2 := hE.hi
    rw [whi_snoc _ _ (by omega) (by omega)] at e2
    exact e2.resolve_left hlo'.2
  · rw [hmw]
    have e3 := hE.mw
    rw [wmw_snoc _ _ (by omega)] at e3
    exact e3.resolve_left (c.hld.mask h (by omega))
  · rw [hpw]
    have e4' := hE.pw j hj
    rw [wpw_snoc _ _ hj (by omega)] at e4'
    exact e4'.resolve_left (c.hld.pair j hj h (by omega))
  · rw [hpm]
    have e5 := hE.pm
    rw [wpm_snoc _ _ (by omega)] at e5
    exact e5.resolve_left (c.hld.peerMax h (by omega))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

section

-- domain: valid-rows
public section

/-! # The conditions of the windows at the sink, the mask, the stores of the peer packs

The fields `w156`, `w289`, `w403` to `w475` of `WinCond`, from the typed words of the event and
the valid block behind the state (`WCtx.canon`). -/

/-! # The conditions of the epilogue's runs at their stages

`w0k_<run>`: the run's condition (no outcome is a fault) at the facts the run starts from, given
the words the valid trace gives (`W0EpiOk`): the carried statistics, the sink word and the raw
sink load, the peer's row-sum word, the accumulator words. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

noncomputable section

set_option linter.unusedSimpArgs false

/-- The condition of piece 0 of the valid-mask chain. -/
theorem mask0_cond_of_reads (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n))
    (hv : ∀ i < 32, (V (2918 + i)).bytes = 4) :
    windowCond (lookupD (mask_facts0 V)) mask_items0 := by
  have c0 := c_colA (d1 := 1008) (a1 := 1002) (d2 := 77) (a2 := 1008) (d3 := 1009)
      (a := 2918) (p := 77)
      hn (src := V 1002) (k := 0) (by simpa using h) (by decide) (hv 0 (by norm_num))
  have c1 := c_colB (d1 := 162) (a1 := 156) (d2 := 78) (a2 := 162) (d3 := 1010)
      (a := 2919) (p := 78) (km := ((2 ^ 1 : Nat) : Int))
      (b := 1) rfl (by norm_num) (w0m_v291 V n h) (by decide) (hv 1 (by norm_num))
  have c2 := c_colB (d1 := 163) (a1 := 156) (d2 := 79) (a2 := 163) (d3 := 1011)
      (a := 2920) (p := 79) (km := ((2 ^ 2 : Nat) : Int))
      (b := 2) rfl (by norm_num) (w0m_v291 V n h) (by decide) (hv 2 (by norm_num))
  have c3 := c_colB (d1 := 164) (a1 := 156) (d2 := 80) (a2 := 164) (d3 := 1012)
      (a := 2921) (p := 80) (km := ((2 ^ 3 : Nat) : Int))
      (b := 3) rfl (by norm_num) (w0m_v291 V n h) (by decide) (hv 3 (by norm_num))
  have c4 := c_colB (d1 := 165) (a1 := 156) (d2 := 81) (a2 := 165) (d3 := 1013)
      (a := 2922) (p := 81) (km := ((2 ^ 4 : Nat) : Int))
      (b := 4) rfl (by norm_num) (w0m_v291 V n h) (by decide) (hv 4 (by norm_num))
  have c5 := c_colB (d1 := 166) (a1 := 156) (d2 := 82) (a2 := 166) (d3 := 1014)
      (a := 2923) (p := 82) (km := ((2 ^ 5 : Nat) : Int))
      (b := 5) rfl (by norm_num) (w0m_v291 V n h) (by decide) (hv 5 (by norm_num))
  have c6 := c_colB (d1 := 167) (a1 := 156) (d2 := 83) (a2 := 167) (d3 := 1015)
      (a := 2924) (p := 83) (km := ((2 ^ 6 : Nat) : Int))
      (b := 6) rfl (by norm_num) (w0m_v291 V n h) (by decide) (hv 6 (by norm_num))
  simp only [mask_items0, windowCond]
  exact ⟨cond_of_okVal (w0m_v290 V n h) (by simp),
    cond_of_okVal (w0m_v291 V n h) (by simp),
    c_shr (kn := 8) rfl hn (by norm_num) h,
    c_bfe (p := 8) hn (by norm_num) h,
    cond_of_okVal (w0m_v294 V n hn h) (by simp),
    cond_of_okVal (w0m_v295 V n hn h) (by simp),
    c_shr (kn := 16) rfl hn (by norm_num) h,
    c_bfe (p := 16) hn (by norm_num) h,
    cond_of_okVal (w0m_v298 V n hn h) (by simp),
    cond_of_okVal (w0m_v299 V n hn h) (by simp),
    c_shr (kn := 24) rfl hn (by norm_num) h,
    cond_of_okVal (w0m_v301 V n hn h) (by simp),
    c0.left,
    c0.right.left,
    c0.right.right,
    c1.left,
    c1.right.left,
    c1.right.right,
    c2.left,
    c2.right.left,
    c2.right.right,
    c3.left,
    c3.right.left,
    c3.right.right,
    c4.left,
    c4.right.left,
    c4.right.right,
    c5.left,
    c5.right.left,
    c5.right.right,
    c6.left,
    c6.right.left,
    trivial⟩

/-- The condition of piece 1 of the valid-mask chain. -/
theorem mask1_cond_of_reads (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n))
    (hv : ∀ i < 32, (V (2918 + i)).bytes = 4) :
    windowCond (lookupD (mask_facts1 V)) mask_items1 := by
  have c6 := c_colB (d1 := 167) (a1 := 156) (d2 := 83) (a2 := 167) (d3 := 1015)
      (a := 2924) (p := 83) (km := ((2 ^ 6 : Nat) : Int))
      (b := 6) rfl (by norm_num) (w0m_v291 V n h) (by decide) (hv 6 (by norm_num))
  have c7 := c_colC (d2 := 84) (a2 := 155) (d3 := 1016) (a := 2925) (p := 84)
      (w0m_v290 V n h) (by decide) (hv 7 (by norm_num))
  have c8 := c_colA (d1 := 1017) (a1 := 1003) (d2 := 85) (a2 := 1017) (d3 := 1018)
      (a := 2926) (p := 85)
      hn (w0m_v292 V n hn h) (by decide) (hv 8 (by norm_num))
  have c9 := c_colB (d1 := 168) (a1 := 158) (d2 := 86) (a2 := 168) (d3 := 1019)
      (a := 2927) (p := 86) (km := ((2 ^ 1 : Nat) : Int))
      (b := 1) rfl (by norm_num) (w0m_v295 V n hn h) (by decide) (hv 9 (by norm_num))
  have c10 := c_colB (d1 := 169) (a1 := 158) (d2 := 87) (a2 := 169) (d3 := 1020)
      (a := 2928) (p := 87) (km := ((2 ^ 2 : Nat) : Int))
      (b := 2) rfl (by norm_num) (w0m_v295 V n hn h) (by decide) (hv 10 (by norm_num))
  have c11 := c_colB (d1 := 170) (a1 := 158) (d2 := 88) (a2 := 170) (d3 := 1021)
      (a := 2929) (p := 88) (km := ((2 ^ 3 : Nat) : Int))
      (b := 3) rfl (by norm_num) (w0m_v295 V n hn h) (by decide) (hv 11 (by norm_num))
  have c12 := c_colB (d1 := 171) (a1 := 158) (d2 := 89) (a2 := 171) (d3 := 1022)
      (a := 2930) (p := 89) (km := ((2 ^ 4 : Nat) : Int))
      (b := 4) rfl (by norm_num) (w0m_v295 V n hn h) (by decide) (hv 12 (by norm_num))
  have c13 := c_colB (d1 := 172) (a1 := 158) (d2 := 90) (a2 := 172) (d3 := 1023)
      (a := 2931) (p := 90) (km := ((2 ^ 5 : Nat) : Int))
      (b := 5) rfl (by norm_num) (w0m_v295 V n hn h) (by decide) (hv 13 (by norm_num))
  have c14 := c_colB (d1 := 173) (a1 := 158) (d2 := 91) (a2 := 173) (d3 := 1024)
      (a := 2932) (p := 91) (km := ((2 ^ 6 : Nat) : Int))
      (b := 6) rfl (by norm_num) (w0m_v295 V n hn h) (by decide) (hv 14 (by norm_num))
  have c15 := c_colC (d2 := 92) (a2 := 157) (d3 := 1025) (a := 2933) (p := 92)
      (w0m_v294 V n hn h) (by decide) (hv 15 (by norm_num))
  have c16 := c_colA (d1 := 1026) (a1 := 1005) (d2 := 93) (a2 := 1026) (d3 := 1027)
      (a := 2934) (p := 93)
      hn (w0m_v296 V n hn h) (by decide) (hv 16 (by norm_num))
  have c17 := c_colB (d1 := 174) (a1 := 160) (d2 := 94) (a2 := 174) (d3 := 1028)
      (a := 2935) (p := 94) (km := ((2 ^ 1 : Nat) : Int))
      (b := 1) rfl (by norm_num) (w0m_v299 V n hn h) (by decide) (hv 17 (by norm_num))
  simp only [mask_items1, windowCond]
  exact ⟨c6.right.right,
    c7.left,
    c7.right,
    c8.left,
    c8.right.left,
    c8.right.right,
    c9.left,
    c9.right.left,
    c9.right.right,
    c10.left,
    c10.right.left,
    c10.right.right,
    c11.left,
    c11.right.left,
    c11.right.right,
    c12.left,
    c12.right.left,
    c12.right.right,
    c13.left,
    c13.right.left,
    c13.right.right,
    c14.left,
    c14.right.left,
    c14.right.right,
    c15.left,
    c15.right,
    c16.left,
    c16.right.left,
    c16.right.right,
    c17.left,
    c17.right.left,
    c17.right.right,
    trivial⟩

/-- The condition of piece 2 of the valid-mask chain. -/
theorem mask2_cond_of_reads (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n))
    (hv : ∀ i < 32, (V (2918 + i)).bytes = 4) :
    windowCond (lookupD (mask_facts2 V)) mask_items2 := by
  have c18 := c_colB (d1 := 175) (a1 := 160) (d2 := 95) (a2 := 175) (d3 := 1029)
      (a := 2936) (p := 95) (km := ((2 ^ 2 : Nat) : Int))
      (b := 2) rfl (by norm_num) (w0m_v299 V n hn h) (by decide) (hv 18 (by norm_num))
  have c19 := c_colB (d1 := 176) (a1 := 160) (d2 := 96) (a2 := 176) (d3 := 1030)
      (a := 2937) (p := 96) (km := ((2 ^ 3 : Nat) : Int))
      (b := 3) rfl (by norm_num) (w0m_v299 V n hn h) (by decide) (hv 19 (by norm_num))
  have c20 := c_colB (d1 := 177) (a1 := 160) (d2 := 97) (a2 := 177) (d3 := 1031)
      (a := 2938) (p := 97) (km := ((2 ^ 4 : Nat) : Int))
      (b := 4) rfl (by norm_num) (w0m_v299 V n hn h) (by decide) (hv 20 (by norm_num))
  have c21 := c_colB (d1 := 178) (a1 := 160) (d2 := 98) (a2 := 178) (d3 := 1032)
      (a := 2939) (p := 98) (km := ((2 ^ 5 : Nat) : Int))
      (b := 5) rfl (by norm_num) (w0m_v299 V n hn h) (by decide) (hv 21 (by norm_num))
  have c22 := c_colB (d1 := 179) (a1 := 160) (d2 := 99) (a2 := 179) (d3 := 1033)
      (a := 2940) (p := 99) (km := ((2 ^ 6 : Nat) : Int))
      (b := 6) rfl (by norm_num) (w0m_v299 V n hn h) (by decide) (hv 22 (by norm_num))
  have c23 := c_colC (d2 := 100) (a2 := 159) (d3 := 1034) (a := 2941) (p := 100)
      (w0m_v298 V n hn h) (by decide) (hv 23 (by norm_num))
  have c24 := c_colA (d1 := 1035) (a1 := 1007) (d2 := 101) (a2 := 1035) (d3 := 1036)
      (a := 2942) (p := 101)
      hn (w0m_v300 V n hn h) (by decide) (hv 24 (by norm_num))
  have c25 := c_colB (d1 := 180) (a1 := 161) (d2 := 102) (a2 := 180) (d3 := 1037)
      (a := 2943) (p := 102) (km := ((2 ^ 1 : Nat) : Int))
      (b := 1) rfl (by norm_num) (w0m_v301 V n hn h) (by decide) (hv 25 (by norm_num))
  have c26 := c_colB (d1 := 181) (a1 := 161) (d2 := 103) (a2 := 181) (d3 := 1038)
      (a := 2944) (p := 103) (km := ((2 ^ 2 : Nat) : Int))
      (b := 2) rfl (by norm_num) (w0m_v301 V n hn h) (by decide) (hv 26 (by norm_num))
  have c27 := c_colB (d1 := 182) (a1 := 161) (d2 := 104) (a2 := 182) (d3 := 1039)
      (a := 2945) (p := 104) (km := ((2 ^ 3 : Nat) : Int))
      (b := 3) rfl (by norm_num) (w0m_v301 V n hn h) (by decide) (hv 27 (by norm_num))
  have c28 := c_colB (d1 := 183) (a1 := 161) (d2 := 105) (a2 := 183) (d3 := 1040)
      (a := 2946) (p := 105) (km := ((2 ^ 4 : Nat) : Int))
      (b := 4) rfl (by norm_num) (w0m_v301 V n hn h) (by decide) (hv 28 (by norm_num))
  simp only [mask_items2, windowCond]
  exact ⟨c18.left,
    c18.right.left,
    c18.right.right,
    c19.left,
    c19.right.left,
    c19.right.right,
    c20.left,
    c20.right.left,
    c20.right.right,
    c21.left,
    c21.right.left,
    c21.right.right,
    c22.left,
    c22.right.left,
    c22.right.right,
    c23.left,
    c23.right,
    c24.left,
    c24.right.left,
    c24.right.right,
    c25.left,
    c25.right.left,
    c25.right.right,
    c26.left,
    c26.right.left,
    c26.right.right,
    c27.left,
    c27.right.left,
    c27.right.right,
    c28.left,
    c28.right.left,
    c28.right.right,
    trivial⟩

/-- The condition of piece 3 of the valid-mask chain. -/
theorem mask3_cond_of_reads (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n))
    (hv : ∀ i < 32, (V (2918 + i)).bytes = 4) :
    windowCond (lookupD (mask_facts3 V)) mask_items3 := by
  have c29 := c_colB (d1 := 184) (a1 := 161) (d2 := 106) (a2 := 184) (d3 := 1041)
      (a := 2947) (p := 106) (km := ((2 ^ 5 : Nat) : Int))
      (b := 5) rfl (by norm_num) (w0m_v301 V n hn h) (by decide) (hv 29 (by norm_num))
  have c30 := c_colB (d1 := 185) (a1 := 161) (d2 := 107) (a2 := 185) (d3 := 1042)
      (a := 2948) (p := 107) (km := ((2 ^ 6 : Nat) : Int))
      (b := 6) rfl (by norm_num) (w0m_v301 V n hn h) (by decide) (hv 30 (by norm_num))
  have c31 := c_colD (d2 := 108) (a2 := 1002) (d3 := 1043) (a := 2949) (p := 108)
      hn h (by decide) (hv 31 (by norm_num))
  simp only [mask_items3, windowCond]
  exact ⟨c29.left,
    c29.right.left,
    c29.right.right,
    c30.left,
    c30.right.left,
    c30.right.right,
    c31.left,
    c31.right,
    trivial⟩

/-- The valid-mask chain's run has no fault outcome. -/
theorem mask_cond_of_reads (V : Nat → Value) (n : Nat) (hn : n < 2 ^ 32)
    (h : V 1002 = .bits 32 (BitVec.ofNat 64 n))
    (hv : ∀ i < 32, (V (2918 + i)).bytes = 4) :
    mask_cond V :=
  ⟨⟨⟨mask0_cond_of_reads V n hn h hv, mask1_cond_of_reads V n hn h hv⟩,
    mask2_cond_of_reads V n hn h hv⟩, mask3_cond_of_reads V n hn h hv⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Assumption PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

/-- The words carried into each V5 peer-pack window satisfy the half-word readings. -/
private theorem peerPackCondition (k : Fin 8) {sc : ℝ} {w : W0Words} (hw : W0Ok sc w)
    (x : BitVec 64) (m l mx sk : Value) :
    let V := lookupD (peerPacked (m_vm x m l mx sk w.lo w.hi w.mw) k.val)
    windowCond (lookupD (peerPackInputs (2886 + 4 * k.val) V))
      (peerPackItems (2886 + 4 * k.val) (3177 + 8 * k.val) (4031 + k.val)) := by
  dsimp only
  have h (j : Nat) (hj : j < 4) :
      halfB (lookupD (peerPacked (m_vm x m l mx sk w.lo w.hi w.mw) k.val)
        (2886 + 4 * k.val + j)) = true := by
    rw [Nat.add_assoc, w0c_lo_at hw.loLen _ _ (by omega) (by omega)]
    exact (halfB_iff _).mpr (hw.lo _ (by omega))
  exact peerPack_cond_of_reads k _ (by simpa only [Nat.add_zero] using h 0 (by decide))
    (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide))

/-- The condition of the mask run at the score loads' stage. -/
private theorem w0k_mask {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) (x : BitVec 64)
    (m l mx sk : Value) (lo : List Value) :
    mask_cond (lookupD (s_vm x m l mx sk lo w.hi w.mw)) := by
  obtain ⟨n, hn, hmwn⟩ := hw.mask
  refine mask_cond_of_reads _ n hn ?_ fun i hi => ?_
  · rw [w0c_vm_mw, hmwn]
  · rw [w0c_vm_hi x m l mx sk lo w.hi w.mw hw.hiLen i hi]
    exact (hw.hi i hi).1.1

/-- The condition of `pk476`: the first two masked words have four bytes. -/
private theorem w0k_pk476 {sc : ℝ} {w : W0Words} (hw : W0Ok sc w) (x : BitVec 64)
    (m l mx sk : Value) (lo : List Value) :
    pk476_cond (lookupD (f_pst7 x m l mx sk lo w.hi w.mw)) := by
  refine pk476_cond_of_reads _ ?_ ?_
  · rw [w0c_pk 1009 (by decide)]
    exact (w0b_hM hw x m l mx sk lo 0 (by norm_num)).1.1
  · rw [w0c_pk 1010 (by decide)]
    exact (w0b_hM hw x m l mx sk lo 1 (by norm_num)).1.1


/-- The first run of the epilogue (pcs 1147-1153). -/
theorem w0k_e1 (W : Nat → Value) {ps : Nat} {r : EReal} {m l : ℝ}
    (h452 : W 452 = .bits 16 (BitVec.ofNat 64 ps)) (hr : Rd (W 2885) r) (hm : Rd (W 2950) m)
    (hl : Rd (W 2955) l) : e1_cond W :=
  e1_cond_of_reads W h452 hr hm.1.1 hl.1.1

/-- The final sum (pc 1158). -/
theorem w0k_e3 (V : Nat → Value) (pe : Value) {r : EReal} {m l p : ℝ}
    (hr : Rd (V 2885) r) (hm : Rd (V 2950) m) (hl : Rd (V 2955) l) (hp : Rd pe p) :
    e3_cond (f_ex1 V pe) :=
  e3_cond_of_reads _ (w0e_e1 V hr hm hl).2 hp

/-- The sum is a real and the maximum reads as a number at the facts of the final sum. -/
theorem w0k_ew (V : Nat → Value) (pe : Value) {r : EReal} {m l p : ℝ}
    (hr : Rd (V 2885) r) (hm : Rd (V 2950) m) (hl : Rd (V 2955) l) (hp : Rd pe p) :
    lookupD (f_ew V pe) 482 = .float .f32 (w0ESum r l + p) ∧
      Rd (lookupD (f_ew V pe) 481) (w0EMax r m) :=
  ⟨w0e_e3_eq (f_ex1 V pe) (a := w0ESum r l) (w0e_e1 V hr hm hl).2 hp, (w0e_e1 V hr hm hl).1⟩

/-- The logarithm run (pcs 1162-1166). -/
theorem w0k_e4 (V : Nat → Value) (pe : Value) {r : EReal} {m l p : ℝ}
    (hr : Rd (V 2885) r) (hm : Rd (V 2950) m) (hl : Rd (V 2955) l) (hp : Rd pe p)
    (hl0 : 0 ≤ l) (hp0 : 0 ≤ p) : e4_cond (lookupD (f_ew V pe)) := by
  obtain ⟨h482, h481⟩ := w0k_ew V pe hr hm hl hp
  have h0 : 0 ≤ w0ESum r l := by unfold w0ESum; split_ifs <;> first | exact le_rfl | exact hl0
  exact e4_cond_of_reads _ h482 h481 (by positivity)

/-- The zero-sum test (pcs 1189-1190). -/
theorem w0k_e5 (V : Nat → Value) (pe : Value) {r : EReal} {m l p : ℝ}
    (hr : Rd (V 2885) r) (hm : Rd (V 2950) m) (hl : Rd (V 2955) l) (hp : Rd pe p) :
    e5_cond (lookupD (f_ew V pe)) := by
  obtain ⟨h482, -⟩ := w0k_ew V pe hr hm hl hp
  exact e5_cond_of_reads _ (by rw [h482]; exact rd_float _)

/-- The factor's run on a non-zero sum (pcs 1192-1196). -/
theorem w0k_e6 (V : Nat → Value) (pe : Value) {r : EReal} {m l p : ℝ} {sk : EReal}
    (hr : Rd (V 2885) r) (hm : Rd (V 2950) m) (hl : Rd (V 2955) l) (hk : Rd (V 2880) sk)
    (hp : Rd pe p) (hl0 : 0 ≤ l) (hp0 : 0 ≤ p) (hrp : r = ⊥ → p = 0)
    (hne : w0ESum r l + p ≠ 0) : e6_cond (lookupD (f_ew V pe)) := by
  obtain ⟨h482, h481⟩ := w0k_ew V pe hr hm hl hp
  have h0 : 0 ≤ w0ESum r l := by unfold w0ESum; split_ifs <;> first | exact le_rfl | exact hl0
  have hr' : r ≠ ⊥ := fun h => hne (by simp [w0ESum, h, hrp h])
  have h481' : Rd (lookupD (f_ew V pe) 481) (w0EMax r m) := h481
  have hm' : Rd (lookupD (f_ew V pe) 481) m := by simpa [w0EMax, hr'] using h481'
  exact e6_cond_of_reads _ (s := w0ESum r l + p) (by rw [h482]; exact rd_float _) hm' hk
    (by positivity) hne

/-- The factor word's pair (pc 1199). -/
theorem w0k_e7 (V : Nat → Value) (pe : Value) {r : EReal} {m l p : ℝ} {sk : EReal}
    (hr : Rd (V 2885) r) (hm : Rd (V 2950) m) (hl : Rd (V 2955) l) (hk : Rd (V 2880) sk)
    (hp : Rd pe p) (hl0 : 0 ≤ l) (hp0 : 0 ≤ p) (hrp : r = ⊥ → p = 0) :
    e7_cond (lookupD [(2956, f_zj V pe)]) := by
  obtain ⟨h482, h481⟩ := w0k_ew V pe hr hm hl hp
  have h0 : 0 ≤ w0ESum r l := by unfold w0ESum; split_ifs <;> first | exact le_rfl | exact hl0
  have hzj : Rd (f_zj V pe) ((w0Fac (w0ESum r l + p) sk m : ℝ) : EReal) := by
    refine w0e_zj (lookupD (f_ew V pe)) (by rw [h482]; exact rd_float _) (fun hne => ?_) hk
      (by positivity)
    have hr' : r ≠ ⊥ := fun h => hne (by simp [w0ESum, h, hrp h])
    simpa [w0EMax, hr'] using h481
  exact e7_cond_of_reads _ (by simpa [lookupD] using hzj.1.1)

/-- The chunk's output run: the words the load returned and the factor pair. -/
theorem w0k_es (c : Fin 4) (V : Nat → Value) (pe : Value) (o : List Value) {r : EReal}
    {m l p : ℝ} {sk : EReal} {O : Nat → ℝ}
    (hr : Rd (V 2885) r) (hm : Rd (V 2950) m) (hl : Rd (V 2955) l) (hk : Rd (V 2880) sk)
    (hp : Rd pe p) (hl0 : 0 ≤ l) (hp0 : 0 ≤ p) (hrp : r = ⊥ → p = 0) (ho : o.length = 64)
    (hO : ∀ i < 64, Rd (o.getD i (.pred false)) (O i)) :
    EsCond c (lookupD (f_ow c.val V pe o)) := by
  have hc := w0e_fac V pe hr hm hl hk hp hl0 hp0 hrp
  have hc' : pairRead (lookupD (f_ow c.val V pe o) 3577) =
      some (.ok ((w0Fac (w0ESum r l + p) sk m : ℝ), (w0Fac (w0ESum r l + p) sk m : ℝ))) := by
    unfold f_ow
    rw [lk_head_mem (by simp only [f_fac, Gen.e7_facts1, List.map_cons, List.map_nil]; decide)]
    exact hc
  exact outputChunk_cond c _ O (ow_rd c V pe o ho hO) hc'

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}

/-- The word a read event at pc 289 leaves as the block's mask word. -/
theorem wmw_at (seg : List Event) {e : Event} {x : Acc} {bs : List (Option Byte)} {v : Value}
    (hp : e.pc = 289) (hk : e.kind = .rd x bs) (hv : rebuild 3 bs = .ok v) :
    (w0Words (seg ++ [e])).mw = v := by
  simp [w0Words, w0Last_snoc, hp, w0RdVal, hk, hv, Except.toOption]

/-- The word a read event at pc 572 leaves as the peer's row maximum. -/
theorem wpm_at (seg : List Event) {e : Event} {x : Acc} {bs : List (Option Byte)} {v : Value}
    (hp : e.pc = 572) (hk : e.kind = .rd x bs) (hv : rebuild 3 bs = .ok v) :
    (w0Words (seg ++ [e])).pm = v := by
  simp [w0Words, w0Last_snoc, hp, w0RdVal, hk, hv, Except.toOption]

/-- **pc 156**: the sink load's word reads as a number. -/
theorem wc_156 (c : WCtx L g sc l d e) : d.c.site = .sink →
    ∀ x bs, e.kind = .nc x bs →
      ∃ y, rebuild 3 bs = .ok (.bits 32 y) ∧ sinkCondition (.bits 32 y) := by
  intro hs x bs hk
  have hp : e.pc = 156 := by rw [c.hpc, hs]; rfl
  obtain ⟨bits, q, hb, hq, hr⟩ := c.hpay.sink x bs hk hp
  refine ⟨BitVec.ofNat 64 bits, hr, sinkCondition_of_reads (x := ((q : ℝ) : EReal)) ?_⟩
  have h : valFloat .f32 (b32 bits) = .ok (q : ℝ) := V5.Core.valFloat_b32 hq (by omega)
  have hc : Clean (b32 bits) := ⟨rfl, fun _ _ _ => by simp [b32], fun w x hx => by
    simp only [b32, Value.bits.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    simp [BitVec.toNat_ofNat]
    omega⟩
  exact rd_of_valFloat hc h

/-- **pc 289**: the mask word is a 32-bit word and the peer packs' words are valid. -/
theorem wc_289 (c : WCtx L g sc l d e) : d.c.site = (.vm) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ (Gen.mask_cond (lookupD (s_vm (scX
    L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (v)))) ∧ (pk394_cond (lookupD
    (m_vm (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (v)))) := by
  intro hs x bs hk
  have hp : e.pc = 289 := by rw [c.hpc, hs]; rfl
  obtain ⟨n, hn, hr⟩ := c.hpay.mask x bs hk hp
  obtain ⟨w', hw', hE, hlo, hhi, -, -, -⟩ := c.canon (by omega) (by omega)
  have h3 := hE.mw
  have hne : (w0Words ((w0Fin l).2 ++ [e])).mw ≠ .pred false := by
    rw [wmw_at _ hp hk hr]; nofun
  have hmw := h3.resolve_left hne
  rw [wmw_at _ hp hk hr] at hmw
  refine ⟨_, hr, ?_, ?_⟩
  · rw [hmw, hhi]; exact w0k_mask hw' _ _ _ _ _ _
  · rw [hmw, hhi, hlo]; exact peerPackCondition 0 hw' _ _ _ _ _

/-- A valid block supplies the four readable score lanes for its next pack. -/
theorem peerStorePackCondition (c : WCtx L g sc l d e) (k : Fin 7)
    (hs : d.c.site = .pst k.castSucc) :
    peerStorePackCond k (lookupD (wF (scX L) (.pst k.castSucc) d.b)) := by
  have hp : e.pc = (Site.pst k.castSucc).pc := by rw [c.hpc, hs]
  have hpc : 289 < e.pc ∧ e.pc < 1122 := by rw [hp]; fin_cases k <;> decide
  obtain ⟨w', hw', -, hlo, hhi, hmw, -, -⟩ := c.canon hpc.1.le hpc.2
  rw [wF_peerStore]
  unfold peerStoreBase
  rw [hlo, hhi, hmw hpc.1]
  exact peerPackCondition k.succ hw' _ _ _ _ _

/-- **pc 475**. -/
theorem wc_475 (c : WCtx L g sc l d e) : d.c.site = (.bar1) →
    pk476_cond (lookupD (f_pst7 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi)
    (d.b.mw))) := by
  intro hs
  have hp : e.pc = 475 := by rw [c.hpc, hs]; rfl
  obtain ⟨w', hw', -, hlo, hhi, hmw, -, -⟩ := c.canon (by omega) (by omega)
  rw [hlo, hhi, hmw (by omega)]
  exact w0k_pk476 hw' _ _ _ _ _ _

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The conditions of the windows of the rescale

The fields `w711` (the scale factor) and `rescale` (the four chunks' products) of
`WinCond`, from the block the state has finished (`BlkIs`) and the accumulator words it loaded. -/

/-! # The conditions of the windows at the peer reads, the maximum exchange and the vote

The fields `w477` to `w512` (the peer pairs' sums and the row maximum), `w572` (the exchange)
and `w578` (the vote) of `WinCond`. -/

/-! # The conditions of the runs of a valid block: row maximum, exchange, vote, probabilities

At the stage each run starts from, given the words of a valid block and the statistics the block
starts from read as numbers (`w0_block_full`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64.Proof
  PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

noncomputable section

variable {sc : ℝ} {w : W0Words} {x : BitVec 64} {m l mx sk : Value} {lo : List Value}
  {mR lR : ℝ} {r0 : EReal}

/-- The condition of the row-maximum run. -/
theorem w0k_rmax (hw : W0Ok sc w) (hx : Rd (.bits 32 x) (sc : EReal)) (hm : Rd m (mR : EReal))
    (hl : Rd l (lR : EReal)) (hmx : Rd mx r0) :
    rmax_cond (lookupD (f_pld8 x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7))) := by
  obtain ⟨-, hr, -, -, -⟩ := w0_block_full hw hx hm hl hmx
  exact hr

/-- The condition of the maximum-exchange run. -/
theorem w0k_mld (hw : W0Ok sc w) (hx : Rd (.bits 32 x) (sc : EReal)) (hm : Rd m (mR : EReal))
    (hl : Rd l (lR : EReal)) (hmx : Rd mx r0) :
    mld_cond (lookupD (s_mld x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)) := by
  obtain ⟨-, -, hmld, -, -⟩ := w0_block_full hw hx hm hl hmx
  exact hmld

/-- The condition of the vote's run. -/
theorem w0k_vt (hw : W0Ok sc w) (hx : Rd (.bits 32 x) (sc : EReal)) (hm : Rd m (mR : EReal))
    (hl : Rd l (lR : EReal)) (hmx : Rd mx r0) :
    vt_cond (lookupD (f_vh x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm)) := by
  obtain ⟨-, -, -, hvt, -⟩ := w0_block_full hw hx hm hl hmx
  exact hvt

/-- The condition of the probabilities' run. -/
theorem w0k_pw (hw : W0Ok sc w) (hx : Rd (.bits 32 x) (sc : EReal)) (hm : Rd m (mR : EReal))
    (hl : Rd l (lR : EReal)) (hmx : Rd mx r0) :
    pw_cond (lookupD (f_join x m l mx sk lo w.hi w.mw (w.pw 0) (w.pw 1) (w.pw 2) (w.pw 3)
      (w.pw 4) (w.pw 5) (w.pw 6) (w.pw 7) w.pm w.vt)) := by
  obtain ⟨-, -, -, -, hpw⟩ := w0_block_full hw hx hm hl hmx
  exact hpw

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}

/-- The carried statistics of a state of the loop read as numbers. -/
theorem WCtx.carry (c : WCtx L g sc l d e) (hs : innerSite d.c.site = true)
    (he : earlyS d.c.site = false) :
    Rd d.b.m ((w0Carry sc (w0Fin l).1).1 : EReal) ∧ Rd d.b.l ((w0Carry sc (w0Fin l).1).2 : EReal) ∧
      Rd d.b.mx (w0MxCarry sc (w0Fin l).1) := by
  obtain ⟨h1, h2, h3, -⟩ := c.hC (c.hOk hs) he
  exact ⟨h1, h2, h3⟩

/-- A split word of the default is no finite number. -/
theorem w0Fin_split_pred : ¬ W0Fin (splitValue 64 (.pred false)).1 := by
  intro h
  obtain ⟨x, hx⟩ := h
  simp only [splitValue, valFloat] at hx
  rw [bitsAsFloat_eq (by intro f h; cases h)] at hx
  simp [Value.bitPattern] at hx

/-- **The pair a second read completes**: the pair `(a0, v)` is the valid block's pair `k`. -/
theorem WCtx.pair (c : WCtx L g sc l d e) {k : Nat} (hk : k < 8) (hp : e.pc = 477 + 5 * k)
    (hs : d.c.site = .pld ⟨k, hk⟩) (hel : d.c.el ≠ 0) {x : Acc} {bs : List (Option Byte)}
    (hkd : e.kind = .rd x bs) :
    ∃ v w', rebuild 3 bs = .ok v ∧ W0Ok sc w' ∧ d.b.lo = w'.lo ∧ d.b.hi = w'.hi ∧
      d.b.mw = w'.mw ∧ (∀ j < k, d.b.pw j = w'.pw j) ∧ (d.c.a0, v) = w'.pw k := by
  obtain ⟨v, hr, hf1, -⟩ := c.hpay.peer x bs hkd ⟨k, hk, hp⟩
  obtain ⟨w', hw', hE, hlo, hhi, hmw, hpw, -⟩ := c.canon (by omega) (by omega)
  have hel1 : d.c.el = 1 := by
    have h2 := c.hel
    rw [hs] at h2
    change d.c.el < 2 at h2
    omega
  have hpar := (c.hI.par ⟨k, hk⟩).mpr ⟨hs, hel1⟩
  obtain ⟨e0, hl0, ha0⟩ := c.hI.a0 ⟨k, hk⟩ hs hel1
  have hw : (w0Words ((w0Fin l).2 ++ [e])).pw k = (d.c.a0, v) := by
    simp only [w0Words, hk, ite_true, w0Peer_eq_pf, w0Pf_snoc]
    have hc : e.pc = 477 + 5 * k ∧ (w0RdVal e).isSome = true :=
      ⟨hp, by simp [w0RdVal, hkd, hr]⟩
    simp only [hc, and_self, ite_true]
    rw [w0Fin_snd]
    rw [w0PeerOf_odd_snoc _ _ e0 hpar hl0]
    simp [w0RdVal, hkd, hr, ha0, Except.toOption]
  have hne : (d.c.a0, v) ≠ ((.pred false, .pred false) : Value × Value) := by
    intro h
    have hv : v = .pred false := (Prod.mk.inj h).2
    rw [hv] at hf1
    exact w0Fin_split_pred hf1
  have h4 := hE.pw k hk
  rw [hw] at h4
  exact ⟨v, w', hr, hw', hlo, hhi, hmw (by omega), fun j hj => hpw j (by omega) (by omega),
    h4.resolve_left hne⟩

/-- **pc 477**. -/
theorem wc_477 (c : WCtx L g sc l d e) : d.c.site = (.pld 0) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 0 (lookupD
    (s_pld0 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw)
    (d.c.a0, v)))) := by
  intro hs x bs hk
  have hp : e.pc = 477 := by rw [c.hpc, hs]; rfl
  obtain ⟨v, hr, -⟩ := c.hpay.peer x bs hk ⟨0, by norm_num, by omega⟩
  refine ⟨v, hr, fun hel => ?_⟩
  obtain ⟨v', w', hr', hw', hlo, hhi, hmw, hpw, hpair⟩ := c.pair (k := 0) (by norm_num)
    (by omega) hs hel hk
  obtain rfl : v' = v := Except.ok.inj (hr'.symm.trans hr)
  rw [hhi, hmw, hpair]
  exact blockSumCondition 0 hw' _ _ _ _ _ _

/-- **pc 482**. -/
theorem wc_482 (c : WCtx L g sc l d e) : d.c.site = (.pld 1) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 1 (lookupD
    (s_pld1 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
    (d.c.a0, v)))) := by
  intro hs x bs hk
  have hp : e.pc = 482 := by rw [c.hpc, hs]; rfl
  obtain ⟨v, hr, -⟩ := c.hpay.peer x bs hk ⟨1, by norm_num, by omega⟩
  refine ⟨v, hr, fun hel => ?_⟩
  obtain ⟨v', w', hr', hw', hlo, hhi, hmw, hpw, hpair⟩ := c.pair (k := 1) (by norm_num)
    (by omega) hs hel hk
  obtain rfl : v' = v := Except.ok.inj (hr'.symm.trans hr)
  rw [hhi, hmw, hpw 0 (by norm_num), hpair]
  exact blockSumCondition 1 hw' _ _ _ _ _ _

/-- **pc 487**. -/
theorem wc_487 (c : WCtx L g sc l d e) : d.c.site = (.pld 2) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 2 (lookupD
    (s_pld2 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
      (d.b.pw 1)
    (d.c.a0, v)))) := by
  intro hs x bs hk
  have hp : e.pc = 487 := by rw [c.hpc, hs]; rfl
  obtain ⟨v, hr, -⟩ := c.hpay.peer x bs hk ⟨2, by norm_num, by omega⟩
  refine ⟨v, hr, fun hel => ?_⟩
  obtain ⟨v', w', hr', hw', hlo, hhi, hmw, hpw, hpair⟩ := c.pair (k := 2) (by norm_num)
    (by omega) hs hel hk
  obtain rfl : v' = v := Except.ok.inj (hr'.symm.trans hr)
  rw [hhi, hmw, hpw 0 (by norm_num), hpw 1 (by norm_num), hpair]
  exact blockSumCondition 2 hw' _ _ _ _ _ _

/-- **pc 492**. -/
theorem wc_492 (c : WCtx L g sc l d e) : d.c.site = (.pld 3) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 3 (lookupD
    (s_pld3 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2)
    (d.c.a0, v)))) := by
  intro hs x bs hk
  have hp : e.pc = 492 := by rw [c.hpc, hs]; rfl
  obtain ⟨v, hr, -⟩ := c.hpay.peer x bs hk ⟨3, by norm_num, by omega⟩
  refine ⟨v, hr, fun hel => ?_⟩
  obtain ⟨v', w', hr', hw', hlo, hhi, hmw, hpw, hpair⟩ := c.pair (k := 3) (by norm_num)
    (by omega) hs hel hk
  obtain rfl : v' = v := Except.ok.inj (hr'.symm.trans hr)
  rw [hhi, hmw, hpw 0 (by norm_num), hpw 1 (by norm_num), hpw 2 (by norm_num), hpair]
  exact blockSumCondition 3 hw' _ _ _ _ _ _

/-- **pc 497**. -/
theorem wc_497 (c : WCtx L g sc l d e) : d.c.site = (.pld 4) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 4 (lookupD
    (s_pld4 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3)
    (d.c.a0, v)))) := by
  intro hs x bs hk
  have hp : e.pc = 497 := by rw [c.hpc, hs]; rfl
  obtain ⟨v, hr, -⟩ := c.hpay.peer x bs hk ⟨4, by norm_num, by omega⟩
  refine ⟨v, hr, fun hel => ?_⟩
  obtain ⟨v', w', hr', hw', hlo, hhi, hmw, hpw, hpair⟩ := c.pair (k := 4) (by norm_num)
    (by omega) hs hel hk
  obtain rfl : v' = v := Except.ok.inj (hr'.symm.trans hr)
  rw [hhi, hmw, hpw 0 (by norm_num), hpw 1 (by norm_num), hpw 2 (by norm_num), hpw 3 (by
    norm_num), hpair]
  exact blockSumCondition 4 hw' _ _ _ _ _ _

/-- **pc 502**. -/
theorem wc_502 (c : WCtx L g sc l d e) : d.c.site = (.pld 5) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 5 (lookupD
    (s_pld5 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4)
    (d.c.a0, v)))) := by
  intro hs x bs hk
  have hp : e.pc = 502 := by rw [c.hpc, hs]; rfl
  obtain ⟨v, hr, -⟩ := c.hpay.peer x bs hk ⟨5, by norm_num, by omega⟩
  refine ⟨v, hr, fun hel => ?_⟩
  obtain ⟨v', w', hr', hw', hlo, hhi, hmw, hpw, hpair⟩ := c.pair (k := 5) (by norm_num)
    (by omega) hs hel hk
  obtain rfl : v' = v := Except.ok.inj (hr'.symm.trans hr)
  rw [hhi, hmw, hpw 0 (by norm_num), hpw 1 (by norm_num), hpw 2 (by norm_num), hpw 3 (by
    norm_num), hpw 4 (by norm_num), hpair]
  exact blockSumCondition 5 hw' _ _ _ _ _ _

/-- **pc 507**. -/
theorem wc_507 (c : WCtx L g sc l d e) : d.c.site = (.pld 6) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → PeerSum.condition 6 (lookupD
    (s_pld6 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
      (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5)
    (d.c.a0, v)))) := by
  intro hs x bs hk
  have hp : e.pc = 507 := by rw [c.hpc, hs]; rfl
  obtain ⟨v, hr, -⟩ := c.hpay.peer x bs hk ⟨6, by norm_num, by omega⟩
  refine ⟨v, hr, fun hel => ?_⟩
  obtain ⟨v', w', hr', hw', hlo, hhi, hmw, hpw, hpair⟩ := c.pair (k := 6) (by norm_num)
    (by omega) hs hel hk
  obtain rfl : v' = v := Except.ok.inj (hr'.symm.trans hr)
  rw [hhi, hmw, hpw 0 (by norm_num), hpw 1 (by norm_num), hpw 2 (by norm_num), hpw 3 (by
    norm_num), hpw 4 (by norm_num), hpw 5 (by norm_num), hpair]
  exact blockSumCondition 6 hw' _ _ _ _ _ _

/-- **pc 512**. -/
theorem wc_512 (c : WCtx L g sc l d e) : d.c.site = (.pld 7) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → (PeerSum.condition 7
    (lookupD (s_pld7 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw)
    (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.c.a0, v))))
    ∧ (Gen.rmax_cond (lookupD (f_pld8 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo)
    (d.b.hi) (d.b.mw) (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw
    6) (d.c.a0, v))))) := by
  intro hs x bs hk
  have hp : e.pc = 512 := by rw [c.hpc, hs]; rfl
  obtain ⟨v, hr, -⟩ := c.hpay.peer x bs hk ⟨7, by norm_num, by omega⟩
  refine ⟨v, hr, fun hel => ?_⟩
  obtain ⟨v', w', hr', hw', hlo, hhi, hmw, hpw, hpair⟩ := c.pair (k := 7) (by norm_num)
    (by omega) hs hel hk
  obtain rfl : v' = v := Except.ok.inj (hr'.symm.trans hr)
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  rw [hhi, hmw, hpw 0 (by norm_num), hpw 1 (by norm_num), hpw 2 (by norm_num), hpw 3 (by
    norm_num), hpw 4 (by norm_num), hpw 5 (by norm_num), hpw 6 (by norm_num), hpair]
  exact ⟨blockSumCondition 7 hw' _ _ _ _ _ _, w0k_rmax hw' c.hx hm hl hmx⟩

/-- **pc 572**: the peer's row maximum is the valid block's. -/
theorem wc_572 (c : WCtx L g sc l d e) : d.c.site = (.mld) →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ mld_cond (lookupD (s_mld (scX L)
    (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0) (d.b.pw 1) (d.b.pw
    2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) (v))) := by
  intro hs x bs hk
  have hp : e.pc = 572 := by rw [c.hpc, hs]; rfl
  obtain ⟨v, hr, hcl, hv⟩ := c.hpay.peerMax x bs hk hp
  obtain ⟨w', hw', hE, hlo, hhi, hmw, hpw, -⟩ := c.canon (by omega) (by omega)
  have hne : (w0Words ((w0Fin l).2 ++ [e])).pm ≠ .pred false := by
    rw [wpm_at _ hp hk hr]
    rcases hv with h | rfl
    · exact w0Fin_ne_pred h
    · nofun
  have hpm := hE.pm.resolve_left hne
  rw [wpm_at _ hp hk hr] at hpm
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  refine ⟨v, hr, ?_⟩
  rw [hhi, hmw (by omega), hpm, hpw 0 (by norm_num) (by omega), hpw 1 (by norm_num) (by omega),
    hpw 2 (by norm_num) (by omega), hpw 3 (by norm_num) (by omega),
    hpw 4 (by norm_num) (by omega), hpw 5 (by norm_num) (by omega),
    hpw 6 (by norm_num) (by omega), hpw 7 (by norm_num) (by omega)]
  exact w0k_mld hw' c.hx hm hl hmx

/-- **pc 578**: the vote's windows. -/
theorem wc_578 (c : WCtx L g sc l d e) : d.c.site = .vote →
    ∀ m p r, e.kind = .voteMode .any m p r → voteCond (scX L) d.b r := by
  intro hs m p r hk
  have hp : e.pc = 578 := by rw [c.hpc, hs]; rfl
  obtain ⟨w', hw', -, hlo, hhi, hmw, hpw, hpm⟩ := c.canon (by omega) (by omega)
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  have hw'' : W0Ok sc { w' with vt := r } :=
    ⟨hw'.scale, hw'.hiLen, hw'.hi, hw'.loLen, hw'.lo, hw'.mask, hw'.peer, hw'.pm⟩
  unfold voteCond
  rw [hhi, hmw (by omega), hpm (by omega), hpw 0 (by norm_num) (by omega),
    hpw 1 (by norm_num) (by omega), hpw 2 (by norm_num) (by omega),
    hpw 3 (by norm_num) (by omega), hpw 4 (by norm_num) (by omega),
    hpw 5 (by norm_num) (by omega), hpw 6 (by norm_num) (by omega),
    hpw 7 (by norm_num) (by omega)]
  exact ⟨fun _ => w0k_vt hw' c.hx hm hl hmx, w0k_pw hw'' c.hx hm hl hmx⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}

theorem datum_finite {fmt : FloatFmt} {v : Value} {x : ℝ}
    (h : Assumption.readEReal.ofDatum (classify fmt v) = some (.ok (x : EReal))) :
    (classify fmt v).bind FVal.finite = .ok x := by
  cases hc : classify fmt v with
  | error e => rw [hc] at h; simp [Assumption.readEReal.ofDatum] at h
  | ok f =>
    rw [hc] at h
    cases f with
    | zero neg =>
      simp [Assumption.readEReal.ofDatum, pure, Except.pure] at h
      have h' : (0 : ℝ) = x := by exact_mod_cast h
      simp [Except.bind, FVal.finite, h', pure, Except.pure]
    | fin q =>
      simp [Assumption.readEReal.ofDatum, pure, Except.pure] at h
      simp [Except.bind, FVal.finite, h, pure, Except.pure]
    | inf neg =>
      simp [Assumption.readEReal.ofDatum, pure, Except.pure] at h
      split_ifs at h <;> simp at h
    | nan n => simp [Assumption.readEReal.ofDatum] at h

/-- A word that reads as the real `x` reads as the number `x`. -/
theorem valFloat_of_rd {v : Value} {x : ℝ} (h : Rd v (x : EReal)) : valFloat .f32 v = .ok x := by
  have hr := h.2.1
  cases v with
  | float f y =>
    by_cases hf : f = .f32
    · subst hf
      simp [Assumption.readEReal, pure, Except.pure] at hr
      simp [valFloat, hr, pure, Except.pure]
    · simp only [Assumption.readEReal, hf, ↓reduceIte] at hr
      simp only [valFloat, hf, ↓reduceIte, bitsAsFloat]
      exact datum_finite hr
  | _ =>
    simp only [Assumption.readEReal] at hr
    simp only [valFloat, bitsAsFloat]
    exact datum_finite hr

theorem okF_of_rd {v : Value} {x : ℝ} (h : Rd v (x : EReal)) : OkF v x :=
  ⟨h.1, valFloat_of_rd h⟩

/-- **The block behind a site of the rescale or the epilogue's start**: the state's block is that
of a valid block. -/
theorem WCtx.blkIs (c : WCtx L g sc l d e) (h1 : 572 < e.pc) (h2 : e.pc < 1122) :
    ∃ w, W0Ok sc w ∧ BlkIs d.b w := by
  obtain ⟨w', hw', -, hlo, hhi, hmw, hpw, hpm⟩ := c.canon (by omega) h2
  have hmw' := hmw (by omega)
  have hpm' := hpm h1
  have hpw' : ∀ j < 8, d.b.pw j = w'.pw j := fun j hj => hpw j hj (by omega)
  refine ⟨{ lo := w'.lo, hi := d.b.hi, mw := d.b.mw, pw := d.b.pw, pm := d.b.pm, vt := d.b.vt },
    ⟨hw'.scale, ?_, ?_, hw'.loLen, hw'.lo, ?_, ?_, ?_⟩, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  · simpa [hhi] using hw'.hiLen
  · simpa [hhi] using hw'.hi
  · simpa [hmw'] using hw'.mask
  · intro k hk
    simpa [hpw' k hk] using hw'.peer k hk
  · simpa [hpm'] using hw'.pm

/-- **pc 711**: the scale factor. -/
theorem wc_711 (c : WCtx L g sc l d e) : d.c.site = .rsf → rsfCond (scX L) d.b := by
  intro hs
  have hp : e.pc = 711 := by rw [c.hpc, hs]; rfl
  obtain ⟨w, hw, hb⟩ := c.blkIs (by omega) (by omega)
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  refine ⟨?_, w0k_alpha c.hx hb (fun _ => hw) hm hl hmx⟩
  obtain ⟨s, hf, -⟩ := blk_alpha c.hx hb (fun _ => hw) hm hl hmx
  change (blkA (scX L) d.b).bytes = 4
  rcases hf with ⟨y, hy⟩ | ⟨r, hr⟩
  · simp [hy, Value.bytes]
  · simp [hr, Value.bytes, FloatFmt.bytes]

/-- The accumulator words a state has loaded are 64 numbers. -/
theorem WCtx.acc (c : WCtx L g sc l d e) (h : w0EpiO (w0Fin l).2 ≠ []) :
    d.b.o.length = 64 ∧ ∃ O : Nat → ℝ, ∀ i < 64, Rd (d.b.o.getD i (.pred false)) (O i) := by
  have hv' : W0Valid sc l := by simpa using c.hv.take (j := l.length)
  obtain ⟨-, -, h3, -⟩ := hv'.epi
  rw [w0Fin_snd] at h
  rw [c.hE.o]
  exact h3.resolve_left h

theorem WCtx.accOk (c : WCtx L g sc l d e) (h : w0EpiO (w0Fin l).2 ≠ []) :
    d.b.o.length = 64 ∧ ∀ v ∈ d.b.o, ∃ r : ℝ, OkF v r := by
  obtain ⟨hlen, O, hO⟩ := c.acc h
  refine ⟨hlen, fun v hv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hi' : i < 64 := by omega
  refine ⟨O i, okF_of_rd ?_⟩
  have := hO i hi'
  simpa [List.getD_eq_getElem?_getD, hi] using this

/-- The loaded accumulator words of each chunk meet the rescale run's numeric condition. -/
theorem rescaleCondition (c : WCtx L g sc l d e) (k : Fin 4) (hs : d.c.site = .rldw k) :
    RsCond k (lookupD (wF (scX L) (.rldw k) d.b)) := by
  have hp : e.pc = (Site.rldw k).pc := by rw [c.hpc, hs]
  have hpc : 572 < e.pc ∧ e.pc < 1122 := by rw [hp]; fin_cases k <;> decide
  obtain ⟨w, hw, hb⟩ := c.blkIs hpc.1 hpc.2
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  obtain ⟨ho, hO⟩ := c.accOk (c.hld.acc (by rw [hp]; fin_cases k <;> decide))
  exact w0k_rs c.hx hb (fun _ => hw) hm hl hmx k ho hO

/-- **pc 1122**: the first run of the epilogue reads the statistics the block ends with. -/
theorem wc_1122 (c : WCtx L g sc l d e) : d.c.site = .arrS →
    scmpi .ne .b (Control.advance d.c).cnt 1 = false → exitCond L d.c d.b := by
  intro hs _
  have hp : e.pc = w0ArrSPc := by rw [c.hpc, hs]; rfl
  have hfin : w0Fin (l ++ [e]) = ((w0Fin l).1 ++ [(w0Fin l).2], []) := by
    rw [w0Fin_snoc]; simp [hp]
  have hw : W0Ok sc (w0Words (w0Fin l).2) := c.hv.now.1 _ (by rw [hfin]; simp)
  have hb : BlkIs d.b (w0Words (w0Fin l).2) := by
    rw [w0Fin_snd]
    exact ⟨c.hI.hi, c.hI.mw, c.hI.pw, c.hI.pm, c.hI.vt⟩
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  obtain ⟨h1, h2, -, h4⟩ := w0_block hw c.hx hb hm hl hmx
  have e1 : ∀ r' ∈ [2951, 467, 3243, 2950, 2955, 2885, 2880],
      lookupD (wF (scX L) .arrS d.b) r' = blkOst (scX L) d.b r' := by
    intro r' hr'
    unfold wF wcls
    exact lookupD_factsFrom hr'
  have k : ∀ key ∈ [2885, 2950, 2955],
      lookupD (exitFacts L d.c d.b) key = lookupD (wF (scX L) .arrS d.b) key := by
    intro key hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> rfl
  unfold exitCond
  have h452 : lookupD (exitFacts L d.c d.b) 452 = .bits 16 (BitVec.ofNat 64 d.c.ps.toNat) := by
    simp [exitFacts, lookupD]
  have r1 := h4
  rw [← e1 2885 (by decide), ← k 2885 (by simp)] at r1
  have r2 := h1
  rw [← e1 2950 (by decide), ← k 2950 (by simp)] at r2
  have r3 := h2
  rw [← e1 2955 (by decide), ← k 2955 (by simp)] at r3
  exact w0k_e1 _ h452 r1 r2 r3

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The conditions of the windows of the epilogue

The row-sum read, factor and output scale conditions of `WinCond` follow from the carried
statistics, sink word, peer row sum and accumulator words of a valid trace. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {L : Launch} {g : Nat} {sc : ℝ} {l : List Event} {d : D} {e : Event}

/-- The sink word of a valid trace reads as an extended number. -/
theorem WCtx.sink (c : WCtx L g sc l d e) : ∃ sk : EReal, Rd d.b.sk sk := by
  have hv' : W0Valid sc l := by simpa using c.hv.take (j := l.length)
  obtain ⟨h1, -⟩ := hv'.epi
  rw [c.hSk.sk]
  rcases h1 with h | ⟨sk, hsk⟩
  · rw [h]; exact ⟨⊥, rd_negInf⟩
  · exact ⟨sk, hsk⟩

/-- The row sum of the peer, loaded: a non-negative number, zero for a row without a kept column. -/
theorem WCtx.rowSum (c : WCtx L g sc l d e) (h : w0EpiPe (w0Fin l).2 ≠ .pred false) :
    ∃ p : ℝ, 0 ≤ p ∧ Rd d.b.pe p ∧ (w0MxCarry sc (w0Fin l).1 = ⊥ → p = 0) := by
  have hv' : W0Valid sc l := by simpa using c.hv.take (j := l.length)
  obtain ⟨-, h2, -, -⟩ := hv'.epi
  rw [w0Fin_snd] at h
  rw [c.hE.pe]
  exact h2.resolve_left h

/-- **pc 1157**: the peer's row sum. -/
theorem wc_1157 (c : WCtx L g sc l d e) : d.c.site = .eld →
    ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ eldCond (L := L) (g := g) d.b v := by
  intro hs x bs hk
  have hp : e.pc = 1157 := by rw [c.hpc, hs]; rfl
  obtain ⟨v, p, hr, hp0, hrd, hrp⟩ := c.hpay.rowSum x bs hk hp
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  have hl0 := w0Carry_l_nonneg sc (w0Fin l).1
  exact ⟨v, hr, w0k_e3 _ v hmx hm hl hrd,
    fun _ => w0k_e4 _ v hmx hm hl hrd hl0 hp0⟩

/-- **pc 1187**: the factor. -/
theorem wc_1187 (c : WCtx L g sc l d e) : d.c.site = .efa →
    facCond (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe := by
  intro hs
  have hp : e.pc = 1187 := by rw [c.hpc, hs]; rfl
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  obtain ⟨sk, hsk⟩ := c.sink
  obtain ⟨p, hp0, hrd, hrp⟩ := c.rowSum (c.hld.rowSum (by simp [hp]))
  have hl0 := w0Carry_l_nonneg sc (w0Fin l).1
  obtain ⟨h482, -⟩ := w0k_ew (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe
    hmx hm hl hrd
  refine ⟨w0k_e5 _ _ hmx hm hl hrd, fun hf => ?_, w0k_e7 _ _ hmx hm hl hsk hrd hl0 hp0 hrp⟩
  have h0 := w0e_pred_zero (lookupD (f_ew (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))
    d.b.pe)) (s := w0ESum (w0MxCarry sc (w0Fin l).1) (w0Carry sc (w0Fin l).1).2 + p)
    (by rw [h482]; exact rd_float _)
  rw [h0] at hf
  exact w0k_e6 _ _ hmx hm hl hsk hrd hl0 hp0 hrp (by simpa using hf)

/-- The output scale condition for each chunk follows from the recorded words. -/
theorem outputScaleCondition (c : WCtx L g sc l d e) (k : Fin 4)
    (hs : d.c.site = .oldw k) :
    EsCond k (lookupD (f_ow k.val (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))
      d.b.pe d.b.o)) := by
  have hp : e.pc = (Site.oldw k).pc := by rw [c.hpc, hs]
  obtain ⟨hm, hl, hmx⟩ := c.carry (by rw [hs]; rfl) (by rw [hs]; rfl)
  obtain ⟨sk, hsk⟩ := c.sink
  obtain ⟨p, hp0, hrd, hrp⟩ := c.rowSum (c.hld.rowSum (by rw [hp]; fin_cases k <;> decide))
  have hl0 := w0Carry_l_nonneg sc (w0Fin l).1
  obtain ⟨ho, O, hO⟩ := c.acc (c.hld.acc (by rw [hp]; fin_cases k <;> decide))
  exact w0k_es k _ _ _ hmx hm hl hsk hrd hl0 hp0 hrp ho hO

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof

noncomputable section

set_option maxRecDepth 4096

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

private theorem outputWaitCode (c : Fin 4) :
    kernel.code[(Site.oldw c).pc]? = some ⟨none, .tcWaitLd⟩ := by
  fin_cases c
  · exact Shard2.code_tc_29
  · exact Shard2.code_tc_31
  · exact Shard2.code_tc_33
  · exact Shard3.code_tc_35

private theorem reachOutputLoad (c : Fin 4) (V : Nat → Value) (pe : Value)
    (vals : List Value) (hl : vals.length = (eRegs c.val).length) :
    StopFacts kernel Assumptions.all L g ((Site.old c).pc + 1)
      (f_fac V pe ++ (eRegs c.val).zip vals) (f_ow c.val V pe vals) := by
  have hpc : (Site.old c).pc + 1 = (Site.oldw c).pc := by fin_cases c <;> rfl
  rw [hpc]
  refine reachEvent (outputWaitCode c) rfl (fun R h => ?_)
  obtain ⟨hfac, hvals⟩ := (holds_append _ _ _).mp h
  exact (holds_append _ _ _).mpr ⟨hfac, holds_zip_lookupD hvals hl⟩

private theorem reachOutputScale (c : Fin 4) (V : Nat → Value) (pe : Value)
    (o : List Value) :
    LocalReach kernel Assumptions.all L g ((Site.oldw c).pc + 1)
      (f_ow c.val V pe o) (f_os c.val V pe o) := by
  let F := f_ow c.val V pe o
  let inputs := eRegs c.val ++ [3577]
  let start := (Site.oldw c).pc + 1
  let stop := (Site.ost2 c 0).pc
  have hrun : SegD kernel Assumptions.all L g 128 start (factsFrom inputs (lookupD F)) stop
      (es_out c.val (lookupD F)) (EsCond c (lookupD F)) := by
    fin_cases c
    · exact es0_run L g (lookupD F)
    · exact es1_run L g (lookupD F)
    · exact es2_run L g (lookupD F)
    · exact es3_run L g (lookupD F)
  have hlen : ((kernel.code.drop start).take 128).length = 128 := by
    fin_cases c <;> kernel_rfl
  have hfactor : checkLinearFrame ((kernel.code.drop start).take 128) ((f_fac V pe).map Prod.fst) =
      true := by
    fin_cases c <;> kernel_rfl
  have hread : inputs.all (fun r => (F.map Prod.fst).contains r) = true := by
    fin_cases c <;> kernel_rfl
  have hframe := frameLocalSegment (H := f_fac V pe) rulesFrame hrun rfl hlen hfactor
    (fun _ _ => w0SegFree _)
  refine LocalReach.weaken_start (F := factsFrom inputs (lookupD F) ++ f_fac V pe) ?_
    (fun _ h => ?_)
  · fin_cases c
    · exact pathToEvent hframe Shard2.code_store_15 trivial rfl (fun _ _ h => h)
    · exact pathToEvent hframe Shard2.code_store_23 trivial rfl (fun _ _ h => h)
    · exact pathToEvent hframe Shard3.code_store_31 trivial rfl (fun _ _ h => h)
    · exact pathToEvent hframe Shard3.code_store_39 trivial rfl (fun _ _ h => h)
  · exact (holds_append _ _ _).mpr ⟨holds_lookupD h hread, ((holds_append _ _ _).mp h).1⟩

theorem epilogueFirstBarrier (d : D) (hs : d.c.site = .ebar0) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  intro e
  exact @dsS_nx P L g w _ _ (.ebar0) (.est) _ rfl (by decide)
    Shard2.code_bar_4 (fun _ _ _ hf => barSyncNext hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachEvent Shard2.code_store_13 rfl (fun _ h => h)

theorem epilogueSumStore (d : D) (hs : d.c.site = .est) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  intro e
  exact @dsS_st P L g w _ _ (.est) (.ebar1) _ rfl (by decide)
    Shard2.code_store_13 rfl rfl rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachEvent Shard2.code_bar_5 rfl (fun _ h => h)

theorem epilogueSecondBarrier (d : D) (hs : d.c.site = .ebar1) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  intro e
  exact @dsS_nx P L g w _ _ (.ebar1) (.eld) _ rfl (by decide)
    Shard2.code_bar_5 (fun _ _ _ hf => barSyncNext hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachEvent Shard2.code_load_14 rfl (fun _ h => h)

private theorem reachAfterLseStore (L : Launch) (g : Nat) (V : Nat → Value) (pe : Value) :
    StopFacts kernel Assumptions.all L g 1179
        (f_lse V pe) (f_ew V pe) :=
  stopFacts_of_frame rulesFrame (S :=
      [1179, 1180, 1181, 1182, 1183]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => ((holds_append _ _ _).mp h).2

private theorem reachAfterReadyPoll (L : Launch) (g : Nat) (V : Nat → Value) (pe : Value) :
    StopFacts kernel Assumptions.all L g 1185
        (f_ew V pe) (f_ew V pe) :=
  stopFacts_of_frame rulesFrame (S :=
      [1185, 1186]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h => h

theorem epilogueLseStore (d : D) (hs : d.c.site = .lse) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  intro e
  exact @dsS_st P L g w _ _ (.lse) (.wsv) _ rfl (by decide)
    Shard2.code_store_14 rfl rfl rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachAfterLseStore L g (lookupD (f_car (scX L) b.m b.l b.mx b.sk))
      b.pe

theorem epilogueReadyPoll (d : D) (hs : d.c.site = .wsv) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  intro e
  exact @dsS_wait P L g w _ _ (.wsv) (.wsv) _ _ _ _ _ _ rfl (by decide) Shard2.code_mbarWait_2 rfl
    (fun c' h => cls_mem h (by decide)) (by intro h; cases h)
    (hne_of (by kernel_rfl))
    fun _ => reachAfterReadyPoll L g (lookupD (f_car (scX L) b.m b.l b.mx b.sk)) b.pe


/-- Every chunk loads its own accumulator registers and then executes its certified scale run. -/
theorem outputLoadStep (c : Fin 4) (d : D) (hs : d.c.site = .old c) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  intro e
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.old c, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  let successor : Site := .oldw c
  have hreach := reachOutputLoad (L := L) (g := g) c
    (lookupD (f_car (scX L) b.m b.l b.mx b.sk)) b.pe
  fin_cases c <;>
    exact @dsS_tc P L g w d e d.c.site successor _ _ rfl (by intro h; cases h)
      (by
        first
        | exact Shard2.code_tc_28
        | exact Shard2.code_tc_30
        | exact Shard2.code_tc_32
        | exact Shard3.code_tc_34)
      rfl (fun c' h => congrArg wcls (by simpa [d, successor, succOk] using h))
      (by intro h; cases h) (by decide) (hoff_of (by kernel_rfl))
      (fun _ vals hl => hreach vals hl)

theorem outputScaleStep (c : Fin 4) (d : D) (hs : d.c.site = .oldw c) :
    ValueStep (P := P) (w := w) L g d := by
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.oldw c, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  let successor : Site := .ost2 c 0
  have hreach := reachOutputScale (L := L) (g := g) c
    (lookupD (f_car (scX L) b.m b.l b.mx b.sk)) b.pe b.o
  fin_cases c <;>
    exact @ds_nx P L g w d d.c.site successor _ rfl (by intro h; cases h)
      (outputWaitCode _)
      (fun _ _ _ hf => tcPlainContinues (.inr (.inr rfl)) hf) rfl
      (fun c' h => congrArg wcls (by simpa [d, successor, succOk] using h)) (by intro h; cases h)
      (fun _ => hreach)

/-- The strict output wait uses the certified scale path for the selected chunk. -/
theorem outputScaleStepFor (c : Fin 4) (d : D) (hs : d.c.site = .oldw c)
    (hok : d.ok = true)
    (hc : EsCond c (lookupD (f_ow c.val (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))
      d.b.pe d.b.o))) (e : Event) : (sites P L g w).StepFor d e := by
  let c' : Control.D := { d.c with site := .ost2 c 0, el := 0 }
  intro t u
  refine skW_nx (P := P) (L := L) (g := g) (w := w)
    (pc := (Site.oldw c).pc) (pc' := (Site.ost2 c 0).pc)
    (by rw [hs]) rfl (c' := c') (b' := d.b) (by rw [hs]; simp)
    (by rw [hs]; exact outputWaitCode c) ?_ (by rw [hs]; rfl) hok
    (fun e => by simp [Control.succ, hs, c']) (by simp [succOk, hs, c'])
    (fun _ => by simp [record, hs]) (fun _ => rfl)
    (fun _ => by simp [Control.elems, c']) ?_ e (t := t) (u := u)
  · intro t e u hf
    rw [hs] at hf
    exact tcPlainContinues (.inr (.inr rfl)) hf
  · have h := epiChunkWindow c L g (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk))
      d.b.pe d.b.o (Control.facts P L g w d.c) (Control.facts P L g w c')
      (facts_keys rfl) (facts_sub rfl (by
        show ∀ r ∈ Control.ctlLive (Site.ost2 c 0).pc, r ∈ Control.ctlLive d.c.site.pc
        rw [hs]
        fin_cases c <;> decide +kernel)) hc
    have hF : wF (scX L) d.c.site d.b =
        f_ow c.val (lookupD (f_car (scX L) d.b.m d.b.l d.b.mx d.b.sk)) d.b.pe d.b.o := by
      rw [hs]
      rfl
    rw [hF]
    exact h

private def stagingNext (c : Fin 4) (k : Fin 8) : Site :=
  if h : k.val + 1 < 8 then .ost2 c ⟨k.val + 1, h⟩ else .ofpx c

private theorem reachStagingStore (c : Fin 4) (k : Fin 8) (V : Nat → Value)
    (pe : Value) (o : List Value) :
    StopFacts kernel Assumptions.all L g ((Site.ost2 c k).pc + 1)
      (f_os c.val V pe o)
      (if k.val + 1 < 8 then f_os c.val V pe o else f_fac V pe) := by
  refine stopFacts_of_frame rulesFrame (S := []) ?_ (fun _ _ => w0SegFree _) ?_ ?_
  · rfl
  · fin_cases c <;> fin_cases k <;> kernel_rfl
  · intro R h
    split
    · exact h
    · exact ((holds_append _ _ _).mp h).2

private theorem stagingCode (c : Fin 4) (k : Fin 8) :
    ∃ a, kernel.code[(Site.ost2 c k).pc]? = some ⟨none, .mem a⟩ ∧
      (Op.mem a).isLocal = false ∧ a.kind = .store ∧ a.srcs.length = 4 := by
  fin_cases c <;> fin_cases k
  · exact ⟨_, Shard2.code_store_15, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_16, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_17, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_18, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_19, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_20, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_21, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_22, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_23, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_24, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_25, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_26, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_27, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_28, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_29, rfl, rfl, rfl⟩
  · exact ⟨_, Shard2.code_store_30, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_31, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_32, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_33, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_34, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_35, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_36, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_37, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_38, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_39, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_40, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_41, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_42, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_43, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_44, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_45, rfl, rfl, rfl⟩
  · exact ⟨_, Shard3.code_store_46, rfl, rfl, rfl⟩

/-- A staging store preserves the packed words until the last store in its chunk. -/
theorem outputStagingStep (c : Fin 4) (k : Fin 8) (d : D) (hs : d.c.site = .ost2 c k) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  intro e
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.ost2 c k, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  let successor : Site := stagingNext c k
  have hreach := reachStagingStore (L := L) (g := g) c k
    (lookupD (f_car (scX L) b.m b.l b.mx b.sk)) b.pe b.o
  obtain ⟨a, hcode, hlocal, hkind, hlen⟩ := stagingCode c k
  fin_cases k <;>
    exact @dsS_stE P L g w d e d.c.site successor a 4 rfl (by intro h; cases h)
      hcode hlocal hkind hlen (by simp [d, Control.D.acc])
      (fun c' hel h => congrArg wcls (by simpa [d, succOk, hel] using h))
      (fun _ => rfl) rfl
      (fun c' hel h => congrArg wcls (by simpa [d, succOk, hel, stagingNext, successor] using h))
      (fun _ _ _ _ => hreach)

private def ofpxFrame (c : Fin 4) : List Nat :=
  match c with
  | 0 => [1340, 1341]
  | 1 => [1500, 1501]
  | 2 => [1658]
  | 3 => [1815, 1816]

private theorem reachOutputFence (c : Fin 4) (V : Nat → Value) (pe : Value) :
    StopFacts kernel Assumptions.all L g ((Site.ofpx c).pc + 1) (f_fac V pe) (f_fac V pe) := by
  refine stopFacts_of_frame rulesFrame (S := ofpxFrame c) ?_ (fun _ _ => w0SegFree _) ?_
    (fun _ h => h)
  all_goals fin_cases c <;> kernel_rfl

private theorem outputFenceCode (c : Fin 4) :
    kernel.code[(Site.ofpx c).pc]? =
      some ⟨none, .fence (.proxy (.async (some (.shared .cta))) none none)⟩ := by
  fin_cases c
  · exact Shard2.code_fence_2
  · exact Shard2.code_fence_3
  · exact Shard3.code_fence_4
  · exact Shard3.code_fence_5

theorem outputFenceStep (c : Fin 4) (d : D) (hs : d.c.site = .ofpx c) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  intro e
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.ofpx c, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  let successor : Site := .obar c
  have hreach := reachOutputFence (L := L) (g := g) c
    (lookupD (f_car (scX L) b.m b.l b.mx b.sk)) b.pe
  have hcode := outputFenceCode c
  fin_cases c <;>
    exact @dsS_nx P L g w d e d.c.site successor _ rfl (by intro h; cases h)
      hcode (fun _ _ _ hf => Option.some.inj (PTX.V5.site_fence_proxy hcode hcode hf).2)
      rfl (fun c' h => congrArg wcls (by simpa [d, successor, succOk] using h))
      (by intro h; cases h) (fun _ => hreach)

private def obarFrame (c : Fin 4) : List Nat :=
  match c with
  | 0 => [1343, 1344, 1345, 1346, 1347, 1348, 1349, 1351, 1352, 1353, 1354, 1355,
      1356, 1357, 1359, 1360]
  | 1 => [1503, 1504, 1505, 1506, 1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515,
      1517, 1518]
  | 2 => [1660, 1661, 1662, 1663, 1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672,
      1674, 1675]
  | 3 => [1818, 1819, 1820, 1821, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830]

private theorem reachOutputBarrier (c : Fin 4) (V : Nat → Value) (pe : Value) :
    StopFacts kernel Assumptions.all L g ((Site.obar c).pc + 1) (f_fac V pe) (f_fac V pe) := by
  refine stopFacts_of_frame rulesFrame (S := obarFrame c) ?_ (fun _ _ => w0SegFree _) ?_
    (fun _ h => h)
  all_goals fin_cases c <;> kernel_rfl

theorem outputBarrierStep (c : Fin 4) (d : D) (hs : d.c.site = .obar c) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  intro e
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.obar c, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  let successor : Site := .oel c
  have hreach := reachOutputBarrier (L := L) (g := g) c
    (lookupD (f_car (scX L) b.m b.l b.mx b.sk)) b.pe
  fin_cases c <;>
    exact @dsS_nx P L g w d e d.c.site successor _ rfl (by intro h; cases h)
      (by
        first
        | exact Shard2.code_bar_6
        | exact Shard2.code_bar_7
        | exact Shard3.code_bar_8
        | exact Shard3.code_bar_9)
      (fun _ _ _ hf => barSyncNext hf) rfl
      (fun c' h => cls_obar _ rfl h) (by intro h; cases h)
      (fun _ => hreach)

local macro "output_elect_code" : tactic =>
  `(tactic| first
    | exact Shard2.code_elect_2
    | exact Shard2.code_elect_3
    | exact Shard3.code_elect_4
    | exact Shard3.code_elect_5)

private def oelFrame (c : Fin 4) : List Nat :=
  match c with
  | 0 => [1351, 1352, 1353, 1354, 1355, 1356, 1357, 1359, 1360]
  | 1 => [1508, 1509, 1510, 1511, 1512, 1513, 1514, 1515, 1517, 1518]
  | 2 => [1665, 1666, 1667, 1668, 1669, 1670, 1671, 1672, 1674, 1675]
  | 3 => [1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830]

private theorem reachOutputElect (c : Fin 4) (V : Nat → Value) (pe : Value) :
    StopFacts kernel Assumptions.all L g ((Site.oel c).pc + 1) (f_fac V pe) (f_fac V pe) := by
  refine stopFacts_of_frame rulesFrame (S := oelFrame c) ?_ (fun _ _ => w0SegFree _) ?_
    (fun _ h => h)
  all_goals fin_cases c <;> kernel_rfl

theorem outputElectStep (c : Fin 4) (d : D) (hs : d.c.site = .oel c) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  intro e
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.oel c, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  let successor : Site := .otma c
  have hreach := reachOutputElect (L := L) (g := g) c
    (lookupD (f_car (scX L) b.m b.l b.mx b.sk)) b.pe
  fin_cases c <;>
    exact @dsS_el P L g w d e d.c.site successor _ _ _ _ rfl (by intro h; cases h)
      (by output_elect_code) rfl (fun c' h => cls_oel _ rfl h) (by intro h; cases h)
      (hne_of (by kernel_rfl)) (hne_of (by kernel_rfl))
      (fun _ => hreach)

private def otmaFrame (c : Fin 4) : List Nat :=
  match c with
  | 0 => [1359, 1360]
  | 1 => [1517, 1518]
  | 2 => [1674, 1675]
  | 3 => []

private theorem reachOutputTma (c : Fin 4) (V : Nat → Value) (pe : Value) :
    StopFacts kernel Assumptions.all L g ((Site.otma c).pc + 1) (f_fac V pe) (f_fac V pe) := by
  refine stopFacts_of_frame rulesFrame (S := otmaFrame c) ?_ (fun _ _ => w0SegFree _) ?_
    (fun _ h => h)
  all_goals fin_cases c <;> kernel_rfl

theorem outputTmaStep (c : Fin 4) (d : D) (hs : d.c.site = .otma c) :
    ValueStep (P := P) (w := w) L g d ∧
      ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  suffices h : ∀ e, DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e from
    ⟨dataStepOfStrict h, h⟩
  intro e
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.otma c, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  let successor : Site := .old 1
  have hreach := reachOutputTma (L := L) (g := g) c
    (lookupD (f_car (scX L) b.m b.l b.mx b.sk)) b.pe
  fin_cases c <;>
    exact @dsS_nx P L g w d e d.c.site successor _ rfl (by intro h; cases h)
      (by
        first
        | exact Shard2.code_bulkCopy_1
        | exact Shard2.code_bulkCopy_2
        | exact Shard3.code_bulkCopy_3
        | exact Shard3.code_bulkCopy_4)
      (fun _ _ _ hf => tensorStoreContinues hf) rfl
      (fun c' h => cls_otma _ rfl h) (by intro h; cases h)
      (fun _ => hreach)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: valid-rows
public section

/-! # The steps of warpgroup 0's data machine

`dataStepFor_wg0` proves the V5 strict event step from the window conditions and the length
loads' decoded payloads. Window sites use their local paths (`sk_<pc>`). At pure sites,
`stepAtP` and the data continuation give the strict step together.

`dataStep_all` supplies the register facts for the deferred value machine. -/

/-! # The strict step of the last-store arrival (pc 200)

The arrival leaves for the loop's first head (`bar0`, pc 256) or, when the thread has no block,
for the epilogue's first barrier (`ebar0`, pc 1154). The window is exact (`arrLWinF`,
`arrLWinT`); the statistics' initial words are the block's new carried words. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64}

/-- The window after the event at pc 289. -/
private theorem segS_289 (L : Launch) (g : Nat)
    (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (Hc Hc' : List (Nat × Value))
    (hk : Hc'.map Prod.fst = Control.ctlLive 403)
    (hsub : ∀ R, Holds R Hc → Holds R Hc')
    (c1 : Gen.mask_cond (lookupD (s_vm x m l mx sk lo hi mw)))
    (c2 : pk394_cond (lookupD (m_vm x m l mx sk lo hi mw))) :
    ∃ n, Seg kernel Assumptions.all L g n 290
      (Hc ++ s_vm x m l mx sk lo hi mw) 403
      (Hc' ++ f_pst0 x m l mx sk lo hi mw) :=
  windowS_close (frameLocalSegment (H := Hc') rulesFrame
      (SegD.comp (frameLocalSegment (H := factsFrom
      [2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894, 2895,
      2896, 2897, 2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905,
      2906, 2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915,
      2916, 2917, 467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (s_vm x m l mx sk lo hi mw))) rulesFrame
      (Gen.mask_run L g (lookupD (s_vm x m l mx sk lo hi mw)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
      (SegD.weaken_start ((frameLocalSegment (H := factsFrom
      [1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019,
      1020, 1021, 1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030,
      1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041,
      1042, 1043, 2890, 2891, 2892, 2893, 2894, 2895, 2896, 2897,
      2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905, 2906, 2907,
      2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915, 2916, 2917,
      467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (m_vm x m l mx sk lo hi mw))) rulesFrame
      (pk394_run L g (lookupD (m_vm x m l mx sk lo hi mw)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _))
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [2886, 2887, 2888, 2889])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019,
      1020, 1021, 1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030,
      1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041,
      1042, 1043, 2890, 2891, 2892, 2893, 2894, 2895, 2896, 2897,
      2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905, 2906, 2907,
      2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915, 2916, 2917,
      467, 3243, 2950, 2955, 2885, 2880])
      h (by kernel_rfl)⟩)))
      rfl (by kernel_rfl) (by rw [hk]; kernel_rfl) fun _ _ => w0SegFree _)
    ⟨c1, c2⟩
    (fun R h => (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [1002, 2918, 2919, 2920, 2921, 2922, 2923, 2924, 2925, 2926,
      2927, 2928, 2929, 2930, 2931, 2932, 2933, 2934, 2935, 2936,
      2937, 2938, 2939, 2940, 2941, 2942, 2943, 2944, 2945, 2946,
      2947, 2948, 2949])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894, 2895,
      2896, 2897, 2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905,
      2906, 2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915,
      2916, 2917, 467, 3243, 2950, 2955, 2885, 2880])
      h (by kernel_rfl)⟩) R (windowS_snd h)) hsub (fun _ h => h)

/-- The window after the event at pc 475. -/
private theorem segS_475 (L : Launch) (g : Nat)
    (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (Hc Hc' : List (Nat × Value))
    (hk : Hc'.map Prod.fst = Control.ctlLive 477)
    (hsub : ∀ R, Holds R Hc → Holds R Hc')
    (c1 : pk476_cond (lookupD (f_pst7 x m l mx sk lo hi mw))) :
    ∃ n, Seg kernel Assumptions.all L g n 476
      (Hc ++ f_pst7 x m l mx sk lo hi mw) 477
      (Hc' ++ f_pld0 x m l mx sk lo hi mw) :=
  windowS_close (frameLocalSegment (H := Hc') rulesFrame
      ((frameLocalSegment (H := factsFrom
      [1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019, 1020, 1021,
      1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032,
      1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043,
      467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (f_pst7 x m l mx sk lo hi mw))) rulesFrame
      (pk476_run L g (lookupD (f_pst7 x m l mx sk lo hi mw)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _))
      rfl (by kernel_rfl) (by rw [hk]; kernel_rfl) fun _ _ => w0SegFree _)
    c1
    (fun R h => (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [1009, 1010])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019, 1020, 1021,
      1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032,
      1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043,
      467, 3243, 2950, 2955, 2885, 2880])
      h (by kernel_rfl)⟩) R (windowS_snd h)) hsub (fun _ h => h)

/-- The strict step at pc 289. -/
theorem sk_289 (d : D) (hs : d.c.site = (.vm))
    (hok : d.ok = true) (e : Event)
    (hcd : ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ (Gen.mask_cond (lookupD (s_vm
        (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (v)))) ∧ (pk394_cond
        (lookupD (m_vm (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (v))))) :
    (sites P L g w).StepFor d e := by
  refine skW_ld1 (pc := 289) (pc' := 403) (mk := fun v => { d.b with mw := v })
    (r := 1002) (Cd := fun v => (Gen.mask_cond (lookupD (s_vm (scX L) (d.b.m) (d.b.l) (d.b.mx)
        (d.b.sk) (d.b.lo) (d.b.hi) (v)))) ∧ (pk394_cond (lookupD (m_vm (scX L) (d.b.m)
        (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (v))))) hcd (by rw [hs]; rfl) rfl (c' := {
        d.c with site := .pst 0 }) (by rw [hs]; decide)
    (by rw [hs]; exact Shard0.code_load_4) rfl rfl rfl rfl (by rw [hs]; decide) hok
    (fun x bs => by simp [Control.succ, hs, Control.dataRd]) (by simp [succOk, hs])
    (fun x bs v hv => by simp [record, hs, loadVal_ok hv]) (fun h => h)
    (fun h => by simp [Control.elems, h])
    (facts_fresh (by rw [hs]) (by decide +kernel)
      (fun q hq h => by
        rw [hs] at hq
        exact hoff_of (F := wF (scX L) (.vm) d.b) (ds := [1002]) (by kernel_rfl) q hq
          (by simp [h]))) ?_
  intro v c
  have h := segS_289 L g (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (v)
      (Control.facts P L g w d.c)
      (Control.facts P L g w { d.c with site := .pst 0 })
      (facts_keys rfl) (facts_sub rfl (by
        show ∀ r ∈ Control.ctlLive (Site.pst 0).pc, r ∈ Control.ctlLive d.c.site.pc
        rw [hs]; decide +kernel)) c.1 c.2
  have e1 : wF (scX L) d.c.site d.b ++ [(1002, v)] = s_vm (scX L) (d.b.m) (d.b.l) (d.b.mx)
      (d.b.sk) (d.b.lo) (d.b.hi) (v) := by rw [hs]; rfl
  rw [← e1, ← List.append_assoc] at h
  exact h

/-- The window after the event at pc 512. -/
private theorem segS_512 (L : Launch) (g : Nat)
    (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
        (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value)
    (Hc Hc' : List (Nat × Value))
    (hk : Hc'.map Prod.fst = Control.ctlLive 566)
    (hsub : ∀ R, Holds R Hc → Holds R Hc')
    (c1 : PeerSum.condition 7 (lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)))
    (c2 : Gen.rmax_cond (lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7))) :
    ∃ n, Seg kernel Assumptions.all L g n 513
      (Hc ++ s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) 566
      (Hc' ++ f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) :=
  windowS_close (frameLocalSegment (H := Hc') rulesFrame
      (SegD.comp (frameLocalSegment (H := factsFrom
      [3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272, 3260, 3264,
      3252, 3256, 3242, 3247, 467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7))) rulesFrame
      (PeerSum.run 7 L g (lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
      (SegD.weaken_start ((frameLocalSegment (H := factsFrom
      [3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272,
      3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2950, 2955,
      2885, 2880]
      (lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7))) rulesFrame
      (Gen.rmax_run L g (lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _))
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [467, 3242, 3247, 3252, 3256, 3260, 3264, 3268, 3272, 3276,
      3280, 3284, 3288, 3292, 3296, 3300, 3304])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272,
      3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2950, 2955,
      2885, 2880])
      h (by kernel_rfl)⟩)))
      rfl (by kernel_rfl) (by rw [hk]; kernel_rfl) fun _ _ => w0SegFree _)
    ⟨c1, c2⟩
    (fun R h => (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [1042, 1043, 3173, 3174, 3176])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272, 3260, 3264,
      3252, 3256, 3242, 3247, 467, 3243, 2950, 2955, 2885, 2880])
      h (by kernel_rfl)⟩) R (windowS_snd h)) hsub (fun _ h => h)

/-- The window after the event at pc 572. -/
private theorem segS_572 (L : Launch) (g : Nat)
    (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
        (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value)
    (Hc Hc' : List (Nat × Value))
    (hk : Hc'.map Prod.fst = (Control.ctlLive 578).erase 1112)
    (hsub : ∀ R, Holds R Hc → Holds R Hc')
    (c1 : mld_cond (lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm))) :
    ∃ n, Seg kernel Assumptions.all L g n 573
      (Hc ++ s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) 578
      (Hc' ++ f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm) :=
  windowS_close (frameLocalSegment (H := Hc') rulesFrame
      ((frameLocalSegment (H := factsFrom
      [3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272,
      3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2950, 2955,
      2880]
      (lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm))) rulesFrame
      (mld_run L g (lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _))
      rfl (by kernel_rfl) (by rw [hk]; kernel_rfl) fun _ _ => w0SegFree _)
    c1
    (fun R h => (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live :=
      [1109, 1110, 2885, 2950])
      h (by kernel_rfl),
      holds_lookupD (live :=
      [3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272,
      3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2950, 2955,
      2880])
      h (by kernel_rfl)⟩) R (windowS_snd h)) hsub (fun _ h => h)

/-- The strict step at pc 512. -/
theorem sk_512 (d : D) (hs : d.c.site = (.pld 7))
    (hok : d.ok = true) (e : Event)
    (hcd : ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧
      (d.c.el ≠ 0 → (PeerSum.condition 7
        (lookupD (s_pld7 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw)
        (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.c.a0,
        v)))) ∧ (Gen.rmax_cond (lookupD (f_pld8 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk)
        (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw
        5) (d.b.pw 6) (d.c.a0, v)))))) :
    (sites P L g w).StepFor d e := by
  refine skW_ld2 (pc := 512) (pc' := 566) (mk := fun v => pwSet d.b 7 d.c.a0 v)
    (r0 := 3174) (r1 := 3176) (Cd := fun v => (PeerSum.condition 7 (lookupD (s_pld7 (scX L) (d.b.m)
        (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0) (d.b.pw 1) (d.b.pw 2)
        (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.c.a0, v)))) ∧ (Gen.rmax_cond (lookupD
        (f_pld8 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0)
        (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.c.a0, v))))) hcd hs
        rfl rfl
    (c' := { d.c with site := .mst, el := 0, a0 := .pred false })
    Shard1.code_load_12 rfl rfl rfl rfl
        (by decide) hok
    (fun he0 x bs v hv => by simp [Control.succ, hs, he0, hv, Except.toOption])
    (fun he0 x bs => by simp [Control.succ, hs, he0]) (fun he0 => by simp [succOk, hs, he0])
    (fun x bs v he0 hv => by simp [record, hs, he0, loadVal_ok hv, pwSet]) rfl
    (by show 0 < Control.elems (.mst); decide)
    (facts_fresh_l (by rw [hs]) (by decide +kernel)
      (fun q hq => hoff_of (F := wF (scX L) (.pld 7) d.b) (ds := [3174, 3176])
        (by kernel_rfl) q (by rw [hs] at hq; exact hq))) ?_
  intro v c
  have h := segS_512 L g (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw)
      (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.c.a0, v)
      (Control.facts P L g w d.c)
      (Control.facts P L g w { d.c with site := .mst, el := 0, a0 := .pred false })
      (facts_keys rfl) (facts_sub rfl (by
        show ∀ r ∈ Control.ctlLive (Site.mst).pc, r ∈ Control.ctlLive d.c.site.pc
        rw [hs]; decide +kernel)) c.1 c.2
  have e1 : wF (scX L) d.c.site d.b ++ [(3174, d.c.a0), (3176, v)] = s_pld7 (scX L) (d.b.m)
      (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0) (d.b.pw 1) (d.b.pw 2)
      (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.c.a0, v) := by
    rw [hs]; rfl
  rw [← e1, ← List.append_assoc] at h
  exact h

/-- The strict step at pc 572. -/
theorem sk_572 (d : D) (hs : d.c.site = (.mld))
    (hok : d.ok = true) (e : Event)
    (hcd : ∀ x bs, e.kind = .rd x bs → ∃ v, rebuild 3 bs = .ok v ∧ mld_cond (lookupD (s_mld
        (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0) (d.b.pw
        1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) (v)))) :
    (sites P L g w).StepFor d e := by
  refine skW_ld1 (pc := 572) (pc' := 578) (mk := fun v => { d.b with pm := v })
    (r := 1110) (Cd := fun v => mld_cond (lookupD (s_mld (scX L) (d.b.m) (d.b.l) (d.b.mx)
        (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw
        4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) (v)))) hcd (by rw [hs]; rfl) rfl (c' := { d.c with
        site := .vote }) (by rw [hs]; decide)
    (by rw [hs]; exact Shard1.code_load_13) rfl rfl rfl rfl (by rw [hs]; decide) hok
    (fun x bs => by simp [Control.succ, hs, Control.dataRd]) (by simp [succOk, hs])
    (fun x bs v hv => by simp [record, hs, loadVal_ok hv]) (fun h => h)
    (fun h => by simp [Control.elems, h])
    (facts_fresh (by rw [hs]) (by decide +kernel)
      (fun q hq h => by
        rw [hs] at hq
        exact hoff_of (F := wF (scX L) (.mld) d.b) (ds := [1110]) (by kernel_rfl) q hq
          (by simp [h]))) ?_
  intro v c
  have h := segS_572 L g (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw)
      (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4) (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) (v)
      (Control.facts P L g w d.c)
      (factsFrom ((Control.ctlLive (Site.vote).pc).erase 1112)
        (Control.valueOf P L g w { d.c with site := .vote }))
      factsFrom_keys (facts_sub_erase rfl (by
        show ∀ r ∈ (Control.ctlLive (Site.vote).pc).erase 1112,
          r ∈ Control.ctlLive d.c.site.pc
        rw [hs]; decide +kernel)) c
  have e1 : wF (scX L) d.c.site d.b ++ [(1110, v)] = s_mld (scX L) (d.b.m) (d.b.l) (d.b.mx)
      (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw) (d.b.pw 0) (d.b.pw 1) (d.b.pw 2) (d.b.pw 3) (d.b.pw 4)
      (d.b.pw 5) (d.b.pw 6) (d.b.pw 7) (v) := by rw [hs]; rfl
  rw [← e1, ← List.append_assoc] at h
  obtain ⟨n, h⟩ := h
  refine ⟨n, h.weaken_end fun R hR => ?_⟩
  have h2 := (holds_append _ _ _).mp hR
  refine (holds_append _ _ _).mpr ⟨facts_of_erase (by
    show 1112 ∈ Control.ctlLive (Site.vote).pc
    decide +kernel) ?_ h2.1, h2.2⟩
  have h3 := holds_mem h2.2 (r := 1112) (v := mld_v577 fun _ => .pred false)
    (by simp [f_vote, mld_facts1, mld_v577])
  refine h3.trans (congrArg some ?_)
  unfold Control.valueOf Control.values mld_v577
  rfl
/-- The strict step at pc 475. -/
theorem sk_475 (d : D) (hs : d.c.site = (.bar1))
    (hok : d.ok = true)
    (c1 : pk476_cond (lookupD (f_pst7 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo)
        (d.b.hi) (d.b.mw)))) (e : Event) :
    (sites P L g w).StepFor d e := by
  refine skW_nx (pc := 475) (pc' := 477) (by rw [hs]; rfl) rfl
    (c' := { d.c with site := .pld 0, el := 0 }) (b' := d.b) (by rw [hs]; decide)
    (by rw [hs]; exact Shard0.code_bar_2) ?_ (by rw [hs]; decide) hok
    (fun e => by simp [Control.succ, hs]) (by simp [succOk, hs])
    (fun _ => by simp [record, hs]) (fun _ => rfl)
    (fun _ => by simp [Control.elems]) ?_ e
  · intro t e u hf
    rw [hs] at hf
    exact barSyncNext hf
  · have h := segS_475 L g (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo) (d.b.hi) (d.b.mw)
      (Control.facts P L g w d.c)
      (Control.facts P L g w { d.c with site := .pld 0, el := 0 })
      (facts_keys rfl) (facts_sub rfl (by
        show ∀ r ∈ Control.ctlLive (Site.pld 0).pc, r ∈ Control.ctlLive d.c.site.pc
        rw [hs]; decide +kernel)) c1
    have e1 : wF (scX L) d.c.site d.b = f_pst7 (scX L) (d.b.m) (d.b.l) (d.b.mx) (d.b.sk) (d.b.lo)
        (d.b.hi) (d.b.mw) := by rw [hs]; rfl
    rw [e1]
    exact h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m : Mem0}

/-- **The strict step at pc 200**. -/
theorem sk_200 (d : D) (hs : d.c.site = .arrL) (hok : d.ok = true) (e : Event) :
    (sites P L g w).StepFor d e := by
  have hsucc : ∀ e, Control.succ P L g w d.c e = some (some (Control.loopEntry d.c)) := by
    intro e; simp [Control.succ, hs]
  have hrec : ∀ e, record d.c e d.b = { d.b with m := mI, l := lI, mx := mxI } := by
    intro e; simp [record, hs]
  have hso : succOk d.c (Control.loopEntry d.c) = true := by
    unfold Control.loopEntry; split <;> simp [succOk, hs]
  have hel1 : Control.elems d.c.site = 1 := by rw [hs]; rfl
  have hel : d.c.el = 0 →
      (Control.loopEntry d.c).el < Control.elems (Control.loopEntry d.c).site := by
    intro h
    unfold Control.loopEntry; split <;> simp [Control.elems, h]
  have he1 : d.c.el = 0 → (Control.loopEntry d.c).el = 0 := by
    intro h; unfold Control.loopEntry; split <;> simp [h]
  have hf : wF (scX L) d.c.site d.b = f_set (scX L) d.b.sk := by rw [hs]; rfl
  have hp : d.c.site.pc = 200 := by rw [hs]; rfl
  have hst : Control.facts P L g w d.c ++ wF (scX L) d.c.site d.b =
      factsFrom (Control.ctlLive 200) (Control.valueOf P L g w d.c) ++ f_set (scX L) d.b.sk := by
    unfold Control.facts; rw [hp, hf]
  cases h74 : scmpi .lt .s (Control.r15 d.c.l0 d.c.l1) 64
  · have hq : (Control.loopEntry d.c).site = .bar0 := by simp [Control.loopEntry, h74]
    have key : ∀ e, (sites P L g w).StepFor d e := skW_nx (pc := 200) (pc' := 256) (by rw [hs]; rfl)
      (by rw [hq]; rfl) (by rw [hs]; decide)
      (by rw [hs]; exact Wg0V5.arriveCode)
      (fun {t e u} hf => by rw [hs] at hf; exact Wg0V5.arriveNext hf) hel1 hok hsucc hso
      hrec he1 hel (by
      rw [hst, hq]
      exact arrLWinF (P := P) (L := L) (g := g) (w := w) d.c (scX L) d.b.sk h74)
    exact fun {t u} => key e
  · have hq : (Control.loopEntry d.c).site = .ebar0 := by simp [Control.loopEntry, h74]
    have key : ∀ e, (sites P L g w).StepFor d e :=
      skW_nx (pc := 200) (pc' := 1154) (by rw [hs]; rfl)
      (by rw [hq]; rfl) (by rw [hs]; decide)
      (by rw [hs]; exact Wg0V5.arriveCode)
      (fun {t e u} hf => by rw [hs] at hf; exact Wg0V5.arriveNext hf) hel1 hok hsucc hso
      hrec he1 hel (by
      rw [hst, hq]
      exact arrLWinT (P := P) (L := L) (g := g) (w := w) d.c (scX L) d.b.sk h74)
    exact fun {t u} => key e

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat} {w : BitVec 64} {m0 : Mem0}

section

set_option maxRecDepth 4096

/-- The `.nc` load at pc 156 (the sink word). -/
private theorem ds_156 : ∀ d : D, d.c.site = (.sink) →
    ValueStep (P := P) (w := w) L g d := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ ⟨⟩
  exact @ds_ncv P L g w _ (.sink) (.sink) _ _ _ _ _ rfl (by decide) Shard0.code_load_1
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun c' h => cls_mem h (by decide)) (by intro h; cases h)
    (hne_of (by kernel_rfl)) fun _ bs => reach_156 L g (scX L) b.sk (loadVal bs)

/-- The `.nc` load at pc 168. -/
private theorem ds_168 : ∀ d : D, d.c.site = (.lenA) →
    ValueStep (P := P) (w := w) L g d := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ ⟨⟩
  exact @ds_nc P L g w _ (.lenA) (.sink) _ _ _ _ _ rfl (by decide) Shard0.code_load_2
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun c' h => cls_mem h (by decide)) (by intro h; cases h)
    (hne_of (by kernel_rfl)) fun _ => reachTolerant (reachS_168 L g (scX L) b.sk)

/-- The `.nc` load at pc 181. -/
private theorem ds_181 : ∀ d : D, d.c.site = (.lenB) →
    ValueStep (P := P) (w := w) L g d := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ ⟨⟩
  exact @ds_nc P L g w _ (.lenB) (.bwait) _ _ _ _ _ rfl (by decide) Shard0.code_load_3
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    (hne_of (by kernel_rfl)) fun _ => reachTolerant (reachS_181 L g (scX L) b.sk)

/-- The event at pc 475. -/
private theorem ds_475 : ∀ d : D, d.c.site = (.bar1) →
    ValueStep (P := P) (w := w) L g d := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ ⟨⟩
  exact @ds_nx P L g w _ (.bar1) (.pld 0) _ rfl (by decide)
    Shard0.code_bar_2 (fun _ _ _ hf => barSyncNext hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reach_475 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi b.mw

/-- The valid-mask load (pc 289). -/
private theorem ds_289 : ∀ d : D, d.c.site = (.vm) →
    ValueStep (P := P) (w := w) L g d := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ ⟨⟩
  exact @ds_ld1 P L g w _ (.vm) (.pst 0) _ _ rfl (by decide)
    Shard0.code_load_4 rfl rfl rfl rfl rfl rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    (hoff_of (by kernel_rfl)) fun _ bs => reach_289 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi
        (loadVal bs)

private def scoreLoadNext (arm : Bool) (part : Fin 2) : Site :=
  if part.val = 0 then .sld arm 1 else .sldw

private def scoreLoadRegs (arm : Bool) (part : Fin 2) : List Nat :=
  if arm = (part.val = 0) then loRegs else hiRegs

private theorem scoreLoadCode (arm : Bool) (part : Fin 2) :
    ∃ ta, kernel.code[(Site.sld arm part).pc]? =
      some ⟨none, .tcLd (scoreLoadRegs arm part) ta .s32x32b none⟩ := by
  cases arm <;> fin_cases part
  · exact ⟨_, Shard0.code_tc_3⟩
  · exact ⟨_, Shard0.code_tc_4⟩
  · exact ⟨_, Shard0.code_tc_5⟩
  · exact ⟨_, Shard0.code_tc_6⟩

/-- Both arms that load the score halves use the same tensor-load step. -/
private theorem scoreLoadStep (arm : Bool) (part : Fin 2) (d : D)
    (hs : d.c.site = .sld arm part) (e : Event) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.sld arm part, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  let s' := scoreLoadNext arm part
  obtain ⟨ta, hc⟩ := scoreLoadCode arm part
  refine @dsS_tc P L g w d e d.c.site s' (scoreLoadRegs arm part) ta rfl
    (by intro h; cases h) hc rfl ?_ (by intro h; cases h) ?_ ?_ ?_
  · intro c' h
    apply congrArg wcls
    cases arm <;> fin_cases part <;> simpa [d, s', scoreLoadNext, succOk] using h
  · cases arm <;> fin_cases part <;> decide
  · cases arm <;> fin_cases part <;> exact hoff_of (by kernel_rfl)
  · intro _ vals hl
    cases arm <;> fin_cases part
    · exact reachS_278 L g (scX L) b.m b.l b.mx b.sk vals hl
    · exact reachS_280 L g (scX L) b.m b.l b.mx b.sk b.hi vals hl
    · exact reachS_283 L g (scX L) b.m b.l b.mx b.sk vals hl
    · exact reachS_285 L g (scX L) b.m b.l b.mx b.sk b.lo vals hl

private theorem dsS_168 : ∀ (d : D) (e : Event), d.c.site = (.lenA) →
    EvNcOk e → DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩ hwf
  exact @dsS_nc P L g w _ _ (.lenA) (.sink) _ _ _ _ _ hwf rfl (by decide) Shard0.code_load_2
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun c' h => cls_mem h (by decide)) (by intro h; cases h)
    (hne_of (by kernel_rfl)) fun _ => reachS_168 L g (scX L) b.sk

private theorem dsS_181 : ∀ (d : D) (e : Event), d.c.site = (.lenB) →
    EvNcOk e → DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩ hwf
  exact @dsS_nc P L g w _ _ (.lenB) (.bwait) _ _ _ _ _ hwf rfl (by decide) Shard0.code_load_3
    rfl rfl rfl rfl rfl rfl rfl rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    (hne_of (by kernel_rfl)) fun _ => reachS_181 L g (scX L) b.sk

private theorem dsS_198 : ∀ (d : D) (e : Event), d.c.site = (.bwait) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_nx P L g w _ _ (.bwait) (.arrL) _ rfl (by decide)
    Wg0V5.waitCode (fun _ _ _ hf => Wg0V5.waitNext hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachS_198 L g (scX L) b.sk

private theorem dsS_256 : ∀ (d : D) (e : Event), d.c.site = (.bar0) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_nx P L g w _ _ (.bar0) (.wv) _ rfl (by decide)
    Shard0.code_bar_1 (fun _ _ _ hf => barSyncNext hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachS_256 L g (scX L) b.m b.l b.mx b.sk

private theorem dsS_264 : ∀ (d : D) (e : Event), d.c.site = (.wv) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_wait P L g w _ _ (.wv) (.bar0) _ _ _ _ _ _ rfl (by decide) Shard0.code_mbarWait_0 rfl
    (fun c' h => cls_mem h (by decide)) (by intro h; cases h)
    (hne_of (by kernel_rfl)) fun _ => reachS_264 L g (scX L) b.m b.l b.mx b.sk

private theorem dsS_272 : ∀ (d : D) (e : Event), d.c.site = (.wq) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_wait P L g w _ _ (.wq) (.bar0) _ _ _ _ _ _ rfl (by decide) Shard0.code_mbarWait_1 rfl
    (fun c' h => cls_mem h (by decide)) (by intro h; cases h)
    (hne_of (by kernel_rfl)) fun _ => reachS_272 L g (scX L) b.m b.l b.mx b.sk

private theorem dsS_275 : ∀ (d : D) (e : Event), d.c.site = (.tcfa) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_nx P L g w _ _ (.tcfa) (.bar0) _ rfl (by decide)
    Shard0.code_tc_2 (fun _ _ _ hf => tcPlainContinues (.inl rfl) hf) rfl
    (fun c' h => cls_mem h (by decide)) (by intro h; cases h)
    fun _ => reachS_275 L g (scX L) b.m b.l b.mx b.sk

private theorem dsS_286 : ∀ (d : D) (e : Event), d.c.site = (.sldw) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_nx P L g w _ _ (.sldw) (.tcfb) _ rfl (by decide)
    Shard0.code_tc_7 (fun _ _ _ hf => tcPlainContinues (.inr (.inr rfl)) hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachS_286 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi

private theorem dsS_287 : ∀ (d : D) (e : Event), d.c.site = (.tcfb) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_nx P L g w _ _ (.tcfb) (.vm) _ rfl (by decide)
    Shard0.code_tc_8 (fun _ _ _ hf => tcPlainContinues (.inr (.inl rfl)) hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachS_287 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi

private theorem dsS_473 : ∀ (d : D) (e : Event), d.c.site = (.pst 7) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_st P L g w _ _ (.pst 7) (.bar1) _ rfl (by decide)
    Shard0.code_store_7 rfl rfl rfl (fun c' h => congrArg wcls (by simpa [succOk] using h))
        (by intro h; cases h)
    fun _ => reachS_473 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi b.mw

private theorem dsS_569 : ∀ (d : D) (e : Event), d.c.site = (.bar2) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_nx P L g w _ _ (.bar2) (.arrV) _ rfl (by decide)
    Shard1.code_bar_3 (fun _ _ _ hf => barSyncNext hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachS_569 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
        (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7)

private theorem dsS_571 : ∀ (d : D) (e : Event), d.c.site = (.arrV) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_nx P L g w _ _ (.arrV) (.mld) _ rfl (by decide)
    Shard1.code_mbarArrive_1 (fun _ _ _ hf => mbarArriveContinues hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachS_571 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
        (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7)

/-- The peer load 7 (pc 512). -/
private theorem ds_512 : ∀ d : D, d.c.site = (.pld 7) →
    ValueStep (P := P) (w := w) L g d := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ ⟨⟩
  exact @ds_ld2 P L g w _ 7 (.mst) _ _ _ rfl
    Shard1.code_load_12 rfl rfl rfl rfl rfl (by decide)
    (fun c' hel h => congrArg wcls (by simpa [succOk, hel] using h))
    (hoff_of (by kernel_rfl))
    fun bs _ => reach_512 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
        (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6)
     (a0, loadVal bs)

/-- The partner's row maximum (pc 572). -/
private theorem ds_572 : ∀ d : D, d.c.site = (.mld) →
    ValueStep (P := P) (w := w) L g d := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ ⟨⟩
  exact @ds_ld1 P L g w _ (.mld) (.vote) _ _ rfl (by decide)
    Shard1.code_load_13 rfl rfl rfl rfl rfl rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    (hoff_of (by kernel_rfl)) fun _ bs => reach_572 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi b.mw
        (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) (loadVal bs)

/-- The rescale vote (pc 578). -/
private theorem ds_578 : ∀ d : D, d.c.site = (.vote) →
    ValueStep (P := P) (w := w) L g d := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ ⟨⟩
  exact @ds_vote P L g w _ (.vote) (.ost 0) _ _ _ _ _ rfl (by decide)
    Shard1.code_vote_0 rfl (fun c' h => congrArg wcls (by simpa [succOk] using h))
    (by intro h; cases h)
        (hne_of (by kernel_rfl))
    fun _ _ r => reach_578 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
        (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm r

/-- After the rescale fence (pc 711): the factor pair, to the first chunk's load. -/
private theorem reach_711 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value)
    (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    LocalReach kernel Assumptions.all L g 712
        ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))
      ((f_blk x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) :=
  deferredPathThenReach (q := 713) (G :=
      (f_a0 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))
    (seg_712 L g (lookupD (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)))
    (LocalReach.weaken_start (pathToEvent (frameLocalSegment (H :=
         (f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) rulesFrame
      (alpha_run L g (lookupD (f_a0 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)))
      rfl (by kernel_rfl) (by kernel_rfl)
      fun _ _ => w0SegFree _)
      Shard1.code_tc_10 trivial rfl fun _ _ h => h)
    (fun _ h => (holds_append _ _ _).mpr ⟨holds_lookupD (live := [3565]) h (by kernel_rfl),
      h.2⟩))

/-- The rescale fence (pc 711). -/
private theorem ds_711 : ∀ d : D, d.c.site = (.rsf) →
    ValueStep (P := P) (w := w) L g d := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ ⟨⟩
  exact @ds_nx P L g w _ (.rsf) (.rld 0) _ rfl (by decide)
    Shard1.code_tc_9 (fun _ _ _ hf => tcPlainContinues (.inl rfl) hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reach_711 L g (scX L) b.m b.l b.mx b.sk
      b.lo b.hi b.mw
      (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt

/-- Each tensor load continues at the load-wait event, with its chunk's accumulator words. -/
private theorem reachRescaleLoad (c : Fin 4) (L : Launch) (g : Nat) (F : List (Nat × Value))
    (vals : List Value) (hl : vals.length = (oRegs c.val).length) :
    StopFacts kernel Assumptions.all L g ((Site.rld c).pc + 1)
      (F ++ (oRegs c.val).zip vals)
      (F ++ factsFrom (oRegs c.val) (lookupD ((oRegs c.val).zip vals))) := by
  have hc : kernel.code[(Site.rld c).pc + 1]? = some ⟨none, .tcWaitLd⟩ := by
    fin_cases c
    · exact Shard1.code_tc_11
    · exact Shard1.code_tc_15
    · exact Shard1.code_tc_19
    · exact Shard1.code_tc_23
  refine reachEvent hc rfl (fun R h => ?_)
  obtain ⟨hF, hvals⟩ := (holds_append _ _ _).mp h
  exact (holds_append _ _ _).mpr ⟨hF, holds_zip_lookupD hvals hl⟩

/-- After the last P store (pc 707): both arms of the branch at pc 710 keep the facts. -/
private theorem reachS_707 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value)
    (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    StopFacts kernel Assumptions.all L g 708
        ((f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))
        ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) :=
  stopFacts_of_frame rulesFrame (S :=
      [708, 709, 710]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h =>
    holds_lookupD (live :=
      [2951, 467, 3243, 2950, 2955, 2885, 2880]) h (by kernel_rfl)

/-- After the closing fence (pc 1119). -/
private theorem reachS_1119 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value)
    (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    StopFacts kernel Assumptions.all L g 1120
        ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))
      ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) :=
  reachEvent Shard2.code_fence_1 rfl fun _ h =>
    h

/-- After the proxy fence (pc 1120). -/
private theorem reachS_1120 (L : Launch) (g : Nat) (x : BitVec 64) (m l mx sk : Value)
    (lo hi : List Value)
    (mw : Value) (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    StopFacts kernel Assumptions.all L g 1121
        ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))
      ((f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) :=
  stopFacts_of_frame rulesFrame (S :=
      [1121]) (by kernel_rfl)
    (fun _ _ => w0SegFree _) (by kernel_rfl) fun _ h =>
    h

private theorem rescaleLoadCode (c : Fin 4) :
    ∃ ta, kernel.code[(Site.rld c).pc]? =
      some ⟨none, .tcLd (oRegs c.val) ta .s32x32b none⟩ := by
  fin_cases c
  · exact ⟨_, Shard1.code_tc_10⟩
  · exact ⟨_, Shard1.code_tc_14⟩
  · exact ⟨_, Shard1.code_tc_18⟩
  · exact ⟨_, Shard1.code_tc_22⟩

/-- Loading an accumulator hands the chunk registers to the certified load-wait site. -/
private theorem rescaleLoadStep (c : Fin 4) (d : D) (hs : d.c.site = .rld c) (e : Event) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.rld c, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  let successor : Site := .rldw c
  have hreach := reachRescaleLoad c L g (wF (scX L) (.rld c) b)
  obtain ⟨ta, hc⟩ := rescaleLoadCode c
  fin_cases c <;>
    exact @dsS_tc P L g w d e d.c.site successor _ ta rfl (by intro h; cases h) hc
      rfl (fun c' h => congrArg wcls (by simpa [d, successor, succOk] using h))
      (by intro h; cases h) (by decide) (hoff_of (by kernel_rfl))
      (fun _ vals hl => hreach vals hl)

private theorem rescaleStoreCode (c : Fin 4) :
    ∃ a ss sh, kernel.code[(Site.rst c).pc]? = some ⟨none, .tcSt a ss sh⟩ := by
  fin_cases c
  · exact ⟨_, _, _, Shard1.code_tc_12⟩
  · exact ⟨_, _, _, Shard1.code_tc_16⟩
  · exact ⟨_, _, _, Shard1.code_tc_20⟩
  · exact ⟨_, _, _, Shard2.code_tc_24⟩

private theorem rescaleStoreWaitCode (c : Fin 4) :
    kernel.code[(Site.rst c).pc + 1]? = some ⟨none, .tcWaitSt⟩ := by
  fin_cases c
  · exact Shard1.code_tc_13
  · exact Shard1.code_tc_17
  · exact Shard1.code_tc_21
  · exact Shard2.code_tc_25

/-- A rescale store leaves its accumulator facts intact for the store wait. -/
private theorem rescaleStoreStep (c : Fin 4) (d : D) (hs : d.c.site = .rst c) (e : Event) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.rst c, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  obtain ⟨a, ss, sh, hc⟩ := rescaleStoreCode c
  refine @dsS_tcSt P L g w d e (.rst c) (.rstw c) a ss sh rfl (by intro h; cases h) hc
    (by fin_cases c <;> decide +kernel) rfl
    (fun c' h => congrArg wcls (by simpa [d, succOk] using h)) (by intro h; cases h) ?_
  intro e
  exact reachEvent (rescaleStoreWaitCode c) rfl (fun _ h => h)

private def rescaleAfterStoreWait (c : Fin 4) : Site :=
  [Site.rld 1, .rld 2, .rld 3].getD c.val .rsfb

/-- After the store wait, the next load or closing fence only needs the carried facts. -/
private theorem rescaleStoreWaitStep (c : Fin 4) (d : D) (hs : d.c.site = .rstw c) (e : Event) :
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rcases d with ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  cases hs
  let d : D := ⟨⟨.rstw c, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩
  let successor := rescaleAfterStoreWait c
  have hp : (Site.rstw c).pc = (Site.rst c).pc + 1 := by fin_cases c <;> rfl
  refine @dsS_nx P L g w d e (.rstw c) successor _ rfl (by intro h; cases h)
    (hp.symm ▸ rescaleStoreWaitCode c) (fun _ _ _ hf => tcStoreWaitContinues hf) rfl
    (fun c' h => congrArg wcls (by simpa [d, successor, rescaleAfterStoreWait, succOk] using h))
    (by intro h; cases h) ?_
  intro e
  let base := (Site.rstw c).pc + 1
  refine stopFacts_of_frame rulesFrame (S := if c.val < 3 then [base] else [])
    ?_ (fun _ _ => w0SegFree _) ?_ ?_
  · fin_cases c <;> kernel_rfl
  · fin_cases c <;> kernel_rfl
  · intro R h
    fin_cases c
    · exact ((holds_append _ _ _).mp h).2
    · exact ((holds_append _ _ _).mp h).2
    · exact ((holds_append _ _ _).mp h).2
    · exact ((holds_append _ _ _).mp ((holds_append _ _ _).mp h).2).2

private theorem dsS_566 : ∀ (d : D) (e : Event), d.c.site = (.mst) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_st P L g w _ _ (.mst) (.bar2) _ rfl (by decide)
    Shard1.code_store_8 rfl rfl rfl (fun c' h => congrArg wcls (by simpa [succOk] using h))
        (by intro h; cases h)
    fun _ => reachS_566 L g (scX L) b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
        (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7)

private theorem dsS_704 : ∀ (d : D) (e : Event), d.c.site = (.ost 0) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_stE P L g w _ _ (.ost 0) (.ost 1) _ 4 rfl (by decide)
    Shard1.code_store_9 rfl rfl rfl (by simp [Control.D.acc])
    (fun c' hel h => congrArg wcls (by simpa [succOk, hel] using h))
    (fun _ => rfl) rfl
    (fun c' hel h => congrArg wcls (by simpa [succOk, hel] using h))
    (fun _ _ _ _ => reachS_704 L g (scX L) b.m b.l b.mx b.sk
      b.lo b.hi b.mw
      (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt)

private theorem dsS_705 : ∀ (d : D) (e : Event), d.c.site = (.ost 1) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_stE P L g w _ _ (.ost 1) (.ost 2) _ 4 rfl (by decide)
    Shard1.code_store_10 rfl rfl rfl (by simp [Control.D.acc])
    (fun c' hel h => congrArg wcls (by simpa [succOk, hel] using h))
    (fun _ => rfl) rfl
    (fun c' hel h => congrArg wcls (by simpa [succOk, hel] using h))
    (fun _ _ _ _ => reachS_705 L g (scX L) b.m b.l b.mx b.sk
      b.lo b.hi b.mw
      (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt)

private theorem dsS_706 : ∀ (d : D) (e : Event), d.c.site = (.ost 2) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_stE P L g w _ _ (.ost 2) (.ost 3) _ 4 rfl (by decide)
    Shard1.code_store_11 rfl rfl rfl (by simp [Control.D.acc])
    (fun c' hel h => congrArg wcls (by simpa [succOk, hel] using h))
    (fun _ => rfl) rfl
    (fun c' hel h => congrArg wcls (by simpa [succOk, hel] using h))
    (fun _ _ _ _ => reachS_706 L g (scX L) b.m b.l b.mx b.sk
      b.lo b.hi b.mw
      (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt)

private theorem dsS_707 : ∀ (d : D) (e : Event), d.c.site = (.ost 3) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_stE P L g w _ _ (.ost 3) (.fpx) _ 4 rfl (by decide)
    Shard1.code_store_12 rfl rfl rfl (by simp [Control.D.acc])
    (fun c' hel h => congrArg wcls (by simpa [succOk, hel] using h))
    (fun _ => rfl) rfl
    (fun c' hel h => by
      rcases (by simpa [succOk, hel] using h : c'.site = .rsf ∨ c'.site = .fpx)
        with h' | h' <;> simp [h', wcls])
    (fun _ _ _ _ => reachS_707 L g (scX L) b.m b.l b.mx b.sk
      b.lo b.hi b.mw
      (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt)

private theorem dsS_1119 : ∀ (d : D) (e : Event), d.c.site = (.rsfb) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_nx P L g w _ _ (.rsfb) (.fpx) _ rfl (by decide)
    Shard2.code_tc_26 (fun _ _ _ hf => tcPlainContinues (.inr (.inl rfl)) hf) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachS_1119 L g (scX L) b.m b.l b.mx b.sk
      b.lo b.hi b.mw
      (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt

private theorem dsS_1120 : ∀ (d : D) (e : Event), d.c.site = (.fpx) →
    DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e := by
  rintro ⟨⟨_, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ e ⟨⟩
  exact @dsS_nx P L g w _ _ (.fpx) (.arrS) _ rfl (by decide)
    Shard2.code_fence_1 (fun _ _ _ hf =>
      Option.some.inj (V5.site_fence_proxy
        Shard2.code_fence_1 Shard2.code_fence_1 hf).2) rfl
    (fun c' h => congrArg wcls (by simpa [succOk] using h)) (by intro h; cases h)
    fun _ => reachS_1120 L g (scX L) b.m b.l b.mx b.sk
      b.lo b.hi b.mw
      (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt

end

/-- The control machine's exact step at a pure site, from the invariant. -/
theorem stepAtP (hp : Pre P L m0) (d : Control.D) (hpu : Control.sitePure d.site = true)
    (hi : (Control.sites P L g w).inv d) : (Control.sites P L g w).toInline.StepAt d := by
  by_cases he : d.el = 0
  · exact Control.stepAtS hp d hpu he
  by_cases h1 : ∃ k, d.site = .ost k
  · obtain ⟨k, hs⟩ := h1
    exact Control.stepAt_ostS k d hs
  by_cases h2 : ∃ c k, d.site = .ost2 c k
  · obtain ⟨c, k, hs⟩ := h2
    exact Control.stepAt_ost2S c k d hs
  exfalso
  apply he
  have h : d.el < Control.elems d.site := hi
  have key : ∀ s, Control.sitePure s = true → (∀ k, s ≠ .ost k) → (∀ c k, s ≠ .ost2 c k) →
      Control.elems s = 1 := by
    intro s hs h1 h2
    cases s <;> simp_all [Control.sitePure, Control.elems]
  have := key d.site hpu (fun k hk => h1 ⟨k, hk⟩) (fun c k hk => h2 ⟨c, k, hk⟩)
  omega

/-- A site off the chain is pure. -/
theorem pure_of_off {s : Site} (h : onChain s = false) : Control.sitePure s = true := by
  cases s <;> simp_all [onChain, Control.sitePure]

/-- **The strict step at pc 103**, from the start state (its flag is not set, its facts are
the same). -/
theorem sk_103' (hp : Pre P L m0) (hg : g < L.threads ∧ g / L.block < L.grid) (d : D)
    (hs : d.c.site = .smr) (e : Event) : (sites P L g w).StepFor d e := by
  obtain ⟨⟨s0, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, h, ok⟩ := d
  obtain rfl : s0 = .smr := hs
  have key : (sites P L g w).StepFor ⟨⟨.smr, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, h,
      true⟩ e := by
    intro t u
    exact sk_103 (w := w) hp hg ⟨⟨.smr, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, h, true⟩
      rfl rfl e
  cases ok
  · exact fun {t u} ins hat hi hc hf => key ins hat hi hc hf
  · exact fun {t u} ins hat hi hc hf => key ins hat hi hc hf

/-- **A pure site takes the strict step** from the control machine's and the site's data step. -/
theorem pure_step (hp : Pre P L m0) {d : D} {e : Event} {s : Site} (hs : d.c.site = s)
    (hpu : Control.sitePure s = true)
    (hD : d.c.site = s → DataStepAtEvent (P := P) (L := L) (g := g) (w := w) d e) :
    (sites P L g w).StepFor d e :=
  strict_stepFor_of_over (siteOver P L g w) (Control.siteSteps hp)
    (fun hi {_ _} ins ha _ hc hf => (stepAtP hp d.c (hs ▸ hpu) hi).step ins ha hi hc hf)
    (hD hs)

/-- **The strict step at every state of the chain.** -/
theorem dataStepFor_wg0 (hp : Pre P L m0)
    (hg : g < L.threads ∧ g / L.block < L.grid) (d : D) (e : Event)
    (hok : onChain d.c.site = true → isStart d.c.site = false → d.ok = true)
    (hn : EvNcOk e) (W : WinCond L g d e) :
    (sites P L g w).StepFor d e := by
  cases hc : onChain d.c.site
  · apply pure_step hp rfl (pure_of_off hc)
    exact fun _ => dsS_off (fun h => by simp [onChain, h] at hc) fun _ => succOk_off hc
  have hok' := hok hc
  obtain ⟨⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ := d
  cases s <;> simp only [onChain, Bool.false_eq_true] at hc
  · exact fun {t u} => sk_103' (hp := hp) (hg := hg) (d := _) (hs := rfl) (e := e)
  · exact fun {t u} => sk_156 (hp := hp)
          (d := _) (hs := rfl) (hok := hok' rfl) (hcd := W.w156 rfl) (e := e)
  · apply pure_step hp rfl rfl; exact fun hs => dsS_168 _ e hs hn
  · apply pure_step hp rfl rfl; exact fun hs => dsS_181 _ e hs hn
  · apply pure_step hp rfl rfl; exact dsS_198 _ e
  · exact fun {t u} => sk_200 (d := _) (hs := rfl) (hok := hok' rfl) (e := e)
  · apply pure_step hp rfl rfl; exact dsS_256 _ e
  · apply pure_step hp rfl rfl; exact dsS_264 _ e
  · apply pure_step hp rfl rfl; exact dsS_272 _ e
  · apply pure_step hp rfl rfl; exact dsS_275 _ e
  · rename_i arm part
    apply pure_step hp rfl rfl
    exact fun hs => scoreLoadStep arm part _ hs e
  · apply pure_step hp rfl rfl; exact dsS_286 _ e
  · apply pure_step hp rfl rfl; exact dsS_287 _ e
  · exact fun {t u} => sk_289 (d := _) (hs := rfl) (hok := hok' rfl) (hcd := W.w289 rfl) (e := e)
  · rename_i k
    fin_cases k
    · exact fun {t u} => peerStoreStepFor 0 _ rfl (hok' rfl) (W.peerStore 0 rfl) e
    · exact fun {t u} => peerStoreStepFor 1 _ rfl (hok' rfl) (W.peerStore 1 rfl) e
    · exact fun {t u} => peerStoreStepFor 2 _ rfl (hok' rfl) (W.peerStore 2 rfl) e
    · exact fun {t u} => peerStoreStepFor 3 _ rfl (hok' rfl) (W.peerStore 3 rfl) e
    · exact fun {t u} => peerStoreStepFor 4 _ rfl (hok' rfl) (W.peerStore 4 rfl) e
    · exact fun {t u} => peerStoreStepFor 5 _ rfl (hok' rfl) (W.peerStore 5 rfl) e
    · exact fun {t u} => peerStoreStepFor 6 _ rfl (hok' rfl) (W.peerStore 6 rfl) e
    · apply pure_step hp rfl rfl; exact dsS_473 _ e
  · exact fun {t u} => sk_475 (d := _) (hs := rfl) (hok := hok' rfl) (c1 := W.w475 rfl) (e := e)
  · rename_i k
    fin_cases k
    · exact fun {t u} => peerAddStepFor 0 _ rfl (hok' rfl) e (W.w477 rfl)
    · exact fun {t u} => peerAddStepFor 1 _ rfl (hok' rfl) e (W.w482 rfl)
    · exact fun {t u} => peerAddStepFor 2 _ rfl (hok' rfl) e (W.w487 rfl)
    · exact fun {t u} => peerAddStepFor 3 _ rfl (hok' rfl) e (W.w492 rfl)
    · exact fun {t u} => peerAddStepFor 4 _ rfl (hok' rfl) e (W.w497 rfl)
    · exact fun {t u} => peerAddStepFor 5 _ rfl (hok' rfl) e (W.w502 rfl)
    · exact fun {t u} => peerAddStepFor 6 _ rfl (hok' rfl) e (W.w507 rfl)
    · exact fun {t u} => sk_512
          (d := _) (hs := rfl) (hok := hok' rfl) (hcd := W.w512 rfl) (e := e)
  · apply pure_step hp rfl rfl; exact dsS_566 _ e
  · apply pure_step hp rfl rfl; exact dsS_569 _ e
  · apply pure_step hp rfl rfl; exact dsS_571 _ e
  · exact fun {t u} => sk_572 (d := _) (hs := rfl) (hok := hok' rfl) (hcd := W.w572 rfl) (e := e)
  · exact fun {t u} => sk_578 (d := _) (hs := rfl) (hok := hok' rfl) (hcd := W.w578 rfl) (e := e)
  · rename_i k
    fin_cases k
    · apply pure_step hp rfl rfl; exact dsS_704 _ e
    · apply pure_step hp rfl rfl; exact dsS_705 _ e
    · apply pure_step hp rfl rfl; exact dsS_706 _ e
    · apply pure_step hp rfl rfl; exact dsS_707 _ e
  · exact fun {t u} => sk_711 (d := _) (hs := rfl) (hok := hok' rfl) (hc := W.w711 rfl) (e := e)
  · rename_i c
    apply pure_step hp rfl rfl
    exact fun hs => rescaleLoadStep c _ hs e
  · rename_i c
    exact fun {t u} => rescaleStepFor c _ rfl (hok' rfl) (W.rescale c rfl) e
  · rename_i c
    apply pure_step hp rfl rfl
    exact fun hs => rescaleStoreStep c _ hs e
  · rename_i c
    apply pure_step hp rfl rfl
    exact fun hs => rescaleStoreWaitStep c _ hs e
  · apply pure_step hp rfl rfl; exact dsS_1119 _ e
  · apply pure_step hp rfl rfl; exact dsS_1120 _ e
  · exact fun {t u} => sk_1122 (d := _) (hs := rfl) (hok := hok' rfl) (hc := W.w1122 rfl) (e := e)
  · apply pure_step hp rfl rfl; exact fun hs => (epilogueFirstBarrier _ hs).2 e
  · apply pure_step hp rfl rfl; exact fun hs => (epilogueSumStore _ hs).2 e
  · apply pure_step hp rfl rfl; exact fun hs => (epilogueSecondBarrier _ hs).2 e
  · exact fun {t u} => sk_1157 (hp := hp)
          (d := _) (hs := rfl) (hok := hok' rfl) (hcd := W.w1157 rfl) (e := e)
  · apply pure_step hp rfl rfl; exact fun hs => (epilogueLseStore _ hs).2 e
  · apply pure_step hp rfl rfl; exact fun hs => (epilogueReadyPoll _ hs).2 e
  · exact fun {t u} => sk_1187 (hp := hp)
          (d := _) (hs := rfl) (hok := hok' rfl) (hc := W.w1187 rfl) (e := e)
  · rename_i k
    apply pure_step hp rfl rfl
    exact fun hs => (outputLoadStep k _ hs).2 e
  · rename_i c
    exact fun {t u} => outputScaleStepFor c _ rfl (hok' rfl) (W.outputScale c rfl) e
  · rename_i c k
    apply pure_step hp rfl rfl
    exact fun hs => (outputStagingStep c k _ hs).2 e
  · rename_i k
    apply pure_step hp rfl rfl
    exact fun hs => (outputFenceStep k _ hs).2 e
  · rename_i k
    apply pure_step hp rfl rfl
    exact fun hs => (outputBarrierStep k _ hs).2 e
  · rename_i k
    apply pure_step hp rfl rfl
    exact fun hs => (outputElectStep k _ hs).2 e
  · rename_i k
    apply pure_step hp rfl rfl
    exact fun hs => (outputTmaStep k _ hs).2 e

/-- The data step of every state. -/
theorem dataStep_all (hp : Pre P L m0) (d : D) : ValueStep (P := P) (w := w) L g d := by
  cases hc : onChain d.c.site
  · exact ds_off (fun h => by simp [onChain, h] at hc) fun _ => succOk_off hc
  obtain ⟨⟨s, el, a0, l0, l1, cnt, bi, vs, pv, sl, ps, vt⟩, b, hist, ok⟩ := d
  cases s <;> simp only [onChain, Bool.false_eq_true] at hc
  · exact ds_103 hp _ rfl
  · exact ds_156 _ rfl
  · exact ds_168 _ rfl
  · exact ds_181 _ rfl
  · exact dataStepOfStrict (fun e => dsS_198 _ e rfl)
  · exact ds_200 _ rfl
  · exact dataStepOfStrict (fun e => dsS_256 _ e rfl)
  · exact dataStepOfStrict (fun e => dsS_264 _ e rfl)
  · exact dataStepOfStrict (fun e => dsS_272 _ e rfl)
  · exact dataStepOfStrict (fun e => dsS_275 _ e rfl)
  · rename_i arm part
    exact dataStepOfStrict (scoreLoadStep arm part _ rfl)
  · exact dataStepOfStrict (fun e => dsS_286 _ e rfl)
  · exact dataStepOfStrict (fun e => dsS_287 _ e rfl)
  · exact ds_289 _ rfl
  · rename_i k
    fin_cases k
    · exact peerStoreStep 0 _ rfl
    · exact peerStoreStep 1 _ rfl
    · exact peerStoreStep 2 _ rfl
    · exact peerStoreStep 3 _ rfl
    · exact peerStoreStep 4 _ rfl
    · exact peerStoreStep 5 _ rfl
    · exact peerStoreStep 6 _ rfl
    · exact dataStepOfStrict (fun e => dsS_473 _ e rfl)
  · exact ds_475 _ rfl
  · rename_i k
    fin_cases k
    · exact peerAddStep 0 _ rfl
    · exact peerAddStep 1 _ rfl
    · exact peerAddStep 2 _ rfl
    · exact peerAddStep 3 _ rfl
    · exact peerAddStep 4 _ rfl
    · exact peerAddStep 5 _ rfl
    · exact peerAddStep 6 _ rfl
    · exact ds_512 _ rfl
  · exact dataStepOfStrict (fun e => dsS_566 _ e rfl)
  · exact dataStepOfStrict (fun e => dsS_569 _ e rfl)
  · exact dataStepOfStrict (fun e => dsS_571 _ e rfl)
  · exact ds_572 _ rfl
  · exact ds_578 _ rfl
  · rename_i k
    fin_cases k
    · exact dataStepOfStrict (fun e => dsS_704 _ e rfl)
    · exact dataStepOfStrict (fun e => dsS_705 _ e rfl)
    · exact dataStepOfStrict (fun e => dsS_706 _ e rfl)
    · exact dataStepOfStrict (fun e => dsS_707 _ e rfl)
  · exact ds_711 _ rfl
  · rename_i c
    exact dataStepOfStrict (rescaleLoadStep c _ rfl)
  · rename_i c
    exact rescaleLoadWaitStep c _ rfl
  · rename_i c
    exact dataStepOfStrict (rescaleStoreStep c _ rfl)
  · rename_i c
    exact dataStepOfStrict (rescaleStoreWaitStep c _ rfl)
  · exact dataStepOfStrict (fun e => dsS_1119 _ e rfl)
  · exact dataStepOfStrict (fun e => dsS_1120 _ e rfl)
  · exact ds_1122 _ rfl
  · exact (epilogueFirstBarrier _ rfl).1
  · exact (epilogueSumStore _ rfl).1
  · exact (epilogueSecondBarrier _ rfl).1
  · exact ds_1157 hp rfl
  · exact (epilogueLseStore _ rfl).1
  · exact (epilogueReadyPoll _ rfl).1
  · exact ds_1187 hp rfl
  · rename_i k
    exact (outputLoadStep k _ rfl).1
  · rename_i k
    exact outputScaleStep k _ rfl
  · rename_i c k
    exact (outputStagingStep c k _ rfl).1
  · rename_i k
    exact (outputFenceStep k _ rfl).1
  · rename_i k
    exact (outputBarrierStep k _ rfl).1
  · rename_i k
    exact (outputElectStep k _ rfl).1
  · rename_i k
    exact (outputTmaStep k _ rfl).1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

end
