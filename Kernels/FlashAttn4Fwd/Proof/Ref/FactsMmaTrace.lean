-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard1
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard3
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard4
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard5
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard7
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard8
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
import Kernels.FlashAttn4Fwd.Proof.Ref.MmaV5Events
public import Lemmas.Hw.Tcgen05.MmaOperandObservations
public import Lemmas.Hw.Tcgen05.TcMmaACell

import Kernels.FlashAttn4Fwd.Proof.Ref.FactsBase
public import Kernels.FlashAttn4Fwd.Proof.Ref.FactsMmaOperands
public import Kernels.FlashAttn4Fwd.Proof.Ref.Follow
public import Kernels.FlashAttn4Fwd.Proof.Ref.LoaderMmaTrace
public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites
public import Kernels.FlashAttn4Fwd.Proof.Ref.Thread

public section

-- ===== from FactsMmaOrigin =====
/-! # Where an MMA comes from

Every MMA instruction of the kernel is one of the MMA warp's (`kernel_mma_pcs`), and no site of
another role is at one. So in an execution whose threads the machine follows, an MMA issue is
fired from an MMA state of a thread of warp 12 at an MMA site `.mma b j`, with the role's run
invariant and state invariant there, and its destination, operands, enable flag and masks are
those `MmaEv` names (`mma_origin`).

A thread that issues an MMA led every election of its trace (`mma_electLead`): its elections
all use the full mask (`elect_full`), so it led all or none (`electLead_or_nonLead`), and a
thread that led none never reaches an MMA site (`Counts.nonLead`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Mma

/-- **The MMA of an MMA site**, for every block. -/
theorem site_ev (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) {b j : Fin 8} {i tt : Nat}
    {base : Value} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (h : AtD L g ⟨.mma b j, i, tt, base⟩ t)
    (hc : kernel.code[(Site.mma b j).pc]? = some ins)
    (hf : Fires (Site.mma b j).pc (eventTmpl asms L g t ins.op) e o) :
    e.kind = .tc (.mma (mmaCol b) (mmaSpec L g ⟨.mma b j, i, tt, base⟩ b j)
      (mmaAcc ⟨.mma b j, i, tt, base⟩ b j) (List.replicate 8 0)) := by
  cases hb : isPv b
  · exact qk_site_ev hpre hg hb h hc hf
  · exact pv_site_ev hpre hg hb h hc hf

end Mma

/-- Every MMA instruction of the kernel is at an MMA site's position. -/
theorem kernel_mma_pcs : OpPcsFast kernel.code tcMmaOp Ref.Sites.mma.toList = true := by
  decide +kernel

abbrev mmaPcs : List Nat := Ref.Sites.mma.toList

theorem Prologue.site_not_mma (s : Prologue.Site) : s.pc ∉ mmaPcs := by
  cases s <;> site_decide

theorem Loader.site_not_mma (s : Loader.Site) : s.pc ∉ mmaPcs := by
  cases s <;> site_decide

theorem Store.site_not_mma (s : Store.Site) : s.pc ∉ mmaPcs := by
  cases s <;> site_decide

theorem Idle.site_not_mma (s : Idle.Site) : s.pc ∉ mmaPcs := by
  cases s <;> site_decide

theorem Correction.site_not_mma (s : Correction.Site) : s.pc ∉ mmaPcs := by
  cases s <;> site_decide

theorem Softmax.site_not_mma (s : Softmax.Site) : s.pc ∉ mmaPcs := by
  cases s <;> site_decide

/-- **The origin of an MMA**: an MMA issue is fired from an MMA state at an MMA site of a
thread of warp 12, with the role's run invariant and state invariant, and is the site's MMA. -/
theorem mma_origin (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k dd : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hi : X.MmaIssue (g, k) dd s acc mask) :
    ∃ (d : Mma.D) (b j : Fin 8), V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma d))) ∧
      d.site = .mma b j ∧ Mma.Counts L g d ((X.tr g).take k) ∧ Mma.Inv L g d ∧
      g < L.threads ∧ warpOf L g = 12 ∧ dd = Mma.mmaCol b ∧ s = Mma.mmaSpec L g d b j ∧
      acc = Mma.mmaAcc d b j ∧ mask = List.replicate 8 0 := by
  obtain ⟨pc, he⟩ := hi
  obtain ⟨d, t, ins, o, hσ, hJ, hat, hinv, hc, hf⟩ :=
    event_origin_of (fun _ hg => sound hpre hg) hX ht (fun g hg => roleJ_run hpre hg) he nofun
  have hg := V5.Frame.lt_of_get hX he
  have hop := fires_tcMma_op hf (e := ⟨pc, _⟩) rfl
  have hpc := OpPcsFast.mem kernel_mma_pcs hc hop
  rcases d with p | r
  · exact absurd hpc (Prologue.site_not_mma p.site)
  cases r with
  | idle s => exact absurd hpc (Idle.site_not_mma s.site)
  | loader l => exact absurd hpc (Loader.site_not_mma l.site)
  | store s => exact absurd hpc (Store.site_not_mma s.site)
  | softmax s => exact absurd hpc (Softmax.site_not_mma s.site)
  | corr c => exact absurd hpc (Correction.site_not_mma c.site)
  | mma m =>
    have hw : RoleKind.Warp .mma (warpOf L g) :=
      role_warp_run hpre hg (V5.Frame.trace (C := code L) (fun _ hg => sound hpre hg) hX hg) k
        (.mma m) hσ
    have hev := Mma.site_event hpre hg hat hinv hc hf
    obtain ⟨site, i, tt, base⟩ := m
    cases site
    case mma b j =>
      have hk := Mma.site_ev hpre hg hat hc hf
      simp only [Kind.tc.injEq, TcKind.mma.injEq] at hk
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hk
      exact ⟨_, b, j, hσ, rfl, hJ, hinv.1, hg, hw, rfl, rfl, rfl, rfl⟩
    all_goals
      have := Mma.isMma_ev hev rfl
      simp [Mma.isMma] at this

/-- Every election of a consistent execution's thread uses the full mask. -/
theorem electMask_full (hX : Consistent L kernel asms mem0 X) (g : Nat) :
    ElectMask 4294967295 (X.tr g) := by
  intro e he mask inst ld hk
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
  have hx : (X.tr g)[n] = ⟨(X.tr g)[n].pc, .elect mask inst ld⟩ := by rw [← hk]
  exact elect_full hX (e := (g, n)) (pc := (X.tr g)[n].pc) (inst := inst) (l := ld)
    (show (X.tr g)[n]? = _ by rw [List.getElem?_eq_getElem hn, ← hx])

/-- **A thread that issues an MMA led every election of its trace.** -/
theorem mma_electLead (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} (hi : IsMma X (g, k)) :
    ElectLead L g (X.tr g) := by
  obtain ⟨dd, s, acc, mask, hi⟩ := hi
  rcases electLead_or_nonLead hX.elect (electMask_full hX g) with h | h
  · exact h
  · obtain ⟨d, b, j, -, hs, hJ, -⟩ := mma_origin hpre hX ht hi
    have := (hJ.nonLead (h.take k)).1
    rw [hs] at this
    cases this

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaIssue =====
/-! # The MMAs' issue: shape, pair and result cells

Every MMA is its site's (`mma_origin`): the QK or PV instruction descriptor (M = 256 over the
pair, N = 128), K-major or MN-major 128-byte-swizzled shared descriptors, the thread's pair, the
accumulator column `mmaCol b` (0, 128, 256 or 384), the zero lane masks and, for PV, the A
column `128 st + 64 + 8 j`. From that:

* the issue shape is valid and every operand byte has a location (`TcFacts_mma_shape`);
* the operand CTAs are the issuer's pair (`AsyncFacts_mma_pair`);
* the cells an MMA writes are its result cells (`TcFacts_mma_reads`, no lane is masked), row
  `r < 256` and column `c < 128` at lane `r % 128` of the low (`r < 128`) or high CTA of the pair
  and column `mmaCol b + c` (`mmaCell_iff`); so they are all in one stage's scores or all in one
  stage's accumulator (`ScoreFacts_mma_cells`), and two MMAs writing a region of one pair use
  the same accumulator (`ScoreFacts_mma_acc'`).

`TcFacts.qk_smem` and `ScoreFacts.mma_acc` are not true as the interface states them: a PV MMA
writes columns `256 …` that `InS 2` and `InS 3` contain, and MMAs of two clusters write the
same stage region of their own pairs. The theorems below add the hypotheses `st < 2`
(`TcFacts_qk_smem'`) and that the two cells are in one pair (`ScoreFacts_mma_acc'`), which every
use in the protocol layer has. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Mma

/-- A shared descriptor of the MMA warp's form: 128-byte swizzle, relative leading offset, first
LUT segment, base offset 0. -/
@[expose] def SwOk (sd : TcShared.Descriptor) : Prop :=
  sd.swizzle = .b128 ∧ sd.leadingAbsolute = false ∧ sd.lutSecondSegment = false ∧
    sd.baseOffset = 0

theorem swOk_k (S : Nat) : SwOk (kMajorDesc S) := ⟨rfl, rfl, rfl, rfl⟩

theorem swOk_mn (S : Nat) : SwOk (mnMajorDesc S) := ⟨rfl, rfl, rfl, rfl⟩

/-- Every byte of a shared operand of the kernel's descriptors has a location. -/
theorem byteLoc_some {dsc : Descriptor} (hd : dsc = qkDesc ∨ dsc = pvDesc)
    {sa sb : TcShared.Descriptor} (ha : SwOk sa) (hb : SwOk sb) {lo hi : Nat} {aT : Option Nat}
    {col : Collectors} {op : Operand} {index : Nat} (hidx : index < op.bytes dsc)
    (hop : op = .b ∨ aT = none) :
    ∃ loc, (⟨dsc, sa, sb, lo, hi, aT, col⟩ : OperandSpec).byteLoc op index = some loc := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  rcases hd with rfl | rfl <;> cases op <;>
    simp_all [OperandSpec.byteLoc, TcShared.byteAddress, Operand.bytes, Operand.rows,
      Operand.extent, Operand.major, qkDesc, pvDesc, Kind.k, Kind.width, CtaGroup.size] <;>
    exact ⟨⟨by decide, by omega⟩, by simp only [show index % 2 ≤ 1 by omega, ↓reduceIte,
      Option.bind_some, Option.some.injEq, exists_eq']⟩

theorem mmaSpec_desc (L : Launch) (g : Nat) (d : D) (b j : Fin 8) :
    (mmaSpec L g d b j).descriptor = if isPv b then pvDesc else qkDesc := by
  unfold mmaSpec; split <;> rfl

theorem mmaSpec_aTmem (L : Launch) (g : Nat) (d : D) (b j : Fin 8) :
    (mmaSpec L g d b j).aTmem =
      if isPv b then some (128 * (mmaStage b).val + 64 + 8 * j.val) else none := by
  unfold mmaSpec; split <;> rfl

theorem mmaSpec_lowCta (L : Launch) (g : Nat) (d : D) (b j : Fin 8) :
    (mmaSpec L g d b j).lowCta = pairLo L g := by
  unfold mmaSpec; split <;> rfl

theorem mmaSpec_highCta (L : Launch) (g : Nat) (d : D) (b j : Fin 8) :
    (mmaSpec L g d b j).highCta = pairLo L g + 1 := by
  unfold mmaSpec; split <;> rfl

theorem mmaSpec_descOk (L : Launch) (g : Nat) (d : D) (b j : Fin 8) :
    (mmaSpec L g d b j).descriptor = qkDesc ∨ (mmaSpec L g d b j).descriptor = pvDesc := by
  rw [mmaSpec_desc]; split <;> simp

/-- The accumulator columns: S of stage 0 or 1 (QK blocks), O of stage 0 or 1 (PV blocks). -/
theorem mmaCol_cases (b : Fin 8) :
    (isPv b = false ∧ mmaCol b = 128 * (mmaStage b).val) ∨
      (isPv b = true ∧ mmaCol b = 256 + 128 * (mmaStage b).val) := by
  fin_cases b <;> decide

theorem mmaStage_lt (b : Fin 8) : (mmaStage b).val < 2 := (mmaStage b).isLt

/-- The result cells of an MMA of the kernel's descriptors at a column below 384. -/
theorem resultCell_iff {s : OperandSpec} (hd : s.descriptor = qkDesc ∨ s.descriptor = pvDesc)
    {base row col : Nat} {cell : Cell} (hb : base + 128 ≤ 512) :
    resultCell s base row col = some cell ↔ row < 256 ∧ col < 128 ∧
      cell = ⟨if row < 128 then s.lowCta else s.highCta, row % 128, base + col⟩ := by
  have h0 : base / 2 ^ 16 = 0 := by omega
  have h1 : base % 2 ^ 16 = base := by omega
  rcases hd with hd | hd <;>
    simp only [resultCell, hd, h0, h1, qkDesc, pvDesc, CtaGroup.size, resultColumns,
      LaneAligned, true_or, ↓reduceIte, Nat.reduceMul, Nat.reduceDiv] <;>
    by_cases hr : row < 256 <;> by_cases hc : col < 128 <;>
    simp +decide [hr, hc, show base + 128 ≤ 512 from hb, eq_comm]

/-- With the zero lane masks an MMA writes all its result cells. -/
theorem writeCell_eq {s : OperandSpec} (hd : s.descriptor = qkDesc ∨ s.descriptor = pvDesc)
    {base row col : Nat} (hb : base + 128 ≤ 512) :
    writeCell s base (List.replicate 8 0) row col = resultCell s base row col := by
  have hg : s.descriptor.group = .two ∧ s.descriptor.m = 256 := by
    rcases hd with hd | hd <;> rw [hd] <;> exact ⟨rfl, rfl⟩
  unfold writeCell
  have hv : OutputMaskValid s.descriptor.group (List.replicate 8 0) := by rw [hg.1]; decide
  simp only [hv, not_true_eq_false, ↓reduceIte]
  cases hr : resultCell s base row col with
  | none => rfl
  | some cell =>
    obtain ⟨hrow, -, rfl⟩ := (resultCell_iff hd hb).mp hr
    simp only [Option.bind_eq_bind, Option.bind_some, hg.2, hg.1, CtaGroup.size]
    have hl : (row / (256 / 2) * 128 + row % 128) / 32 < 8 := by omega
    rw [List.getElem?_replicate]
    simp [hl]

end Mma

/-- Two MMA issues at one event are one. -/
theorem mmaIssue_unique {i : EvId} {d d' : Nat} {s s' : OperandSpec} {a a' : Bool}
    {m m' : List Nat} (h : X.MmaIssue i d s a m) (h' : X.MmaIssue i d' s' a' m') :
    d = d' ∧ s = s' ∧ a = a' ∧ m = m' := by
  obtain ⟨pc, h⟩ := h
  obtain ⟨pc', h'⟩ := h'
  rw [h] at h'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.mma.injEq] at h'
  exact h'.2

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- **The cells an MMA writes**: lane `r % 128` of the low (`r < 128`) or high CTA of the
thread's pair, at column `mmaCol b + c`, for `r < 256`, `c < 128`. -/
theorem mmaCell_iff (ht : V5.Frame.Tracked (code L) X) {g k dd : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue (g, k) dd s acc mask) :
    ∃ (d : Mma.D) (b j : Fin 8), V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma d))) ∧
      d.site = .mma b j ∧ Mma.Counts L g d ((X.tr g).take k) ∧ Mma.Inv L g d ∧
      g < L.threads ∧ warpOf L g = 12 ∧ dd = Mma.mmaCol b ∧ s = Mma.mmaSpec L g d b j ∧
      acc = Mma.mmaAcc d b j ∧ mask = List.replicate 8 0 ∧
      ∀ cell, X.MmaCell (g, k) cell ↔ ∃ row col, row < 256 ∧ col < 128 ∧
        cell = ⟨if row < 128 then Mma.pairLo L g else Mma.pairLo L g + 1, row % 128,
          Mma.mmaCol b + col⟩ := by
  obtain ⟨d, b, j, hσ, hs, hJ, hinv, hg, hw, rfl, rfl, rfl, rfl⟩ := mma_origin hpre hX ht hi
  have hb : Mma.mmaCol b + 128 ≤ 512 := by
    rcases Mma.mmaCol_cases b with ⟨-, h⟩ | ⟨-, h⟩ <;> have := Mma.mmaStage_lt b <;> omega
  refine ⟨d, b, j, hσ, hs, hJ, hinv, hg, hw, rfl, rfl, rfl, rfl, fun cell => ⟨?_, ?_⟩⟩
  · rintro ⟨d', s', a', m', row, col, hi', hw'⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := mmaIssue_unique hi' hi
    rw [Mma.writeCell_eq (Mma.mmaSpec_descOk ..) hb, Mma.resultCell_iff (Mma.mmaSpec_descOk ..) hb,
      Mma.mmaSpec_lowCta, Mma.mmaSpec_highCta] at hw'
    exact ⟨row, col, hw'⟩
  · rintro ⟨row, col, hr, hc, rfl⟩
    refine ⟨_, _, _, _, row, col, hi, ?_⟩
    rw [Mma.writeCell_eq (Mma.mmaSpec_descOk ..) hb, Mma.resultCell_iff (Mma.mmaSpec_descOk ..) hb,
      Mma.mmaSpec_lowCta, Mma.mmaSpec_highCta]
    exact ⟨hr, hc, rfl⟩

/-! ### The fields -/

/-- **The field `AsyncFacts.mma_pair`.** -/
theorem AsyncFacts_mma_pair (ht : V5.Frame.Tracked (code L) X) {i : EvId} {d : Nat}
    {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i d s acc mask) :
    s.lowCta / 2 = ctaOf L i.1 / 2 ∧ s.highCta / 2 = ctaOf L i.1 / 2 := by
  obtain ⟨g, k⟩ := i
  obtain ⟨d, b, j, -, -, -, -, -, -, -, rfl, -⟩ := mma_origin hpre hX ht hi
  rw [Mma.mmaSpec_lowCta, Mma.mmaSpec_highCta]
  simp only [Mma.pairLo, ctaOf]
  omega

/-- **The field `TcFacts.mma_shape`.** -/
theorem TcFacts_mma_shape (ht : V5.Frame.Tracked (code L) X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i d s acc mask) : IssueShape L i d s mask := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, -, -, -, -, hg, -, rfl, rfl, -, rfl⟩ := mma_origin hpre hX ht hi
  have hb := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hb
  have hcta := cta_lt hg
  have hcl := hpre.cluster
  have hgr := hpre.grid
  unfold ctaOf at hcta
  have hcol : Mma.mmaCol b + 128 ≤ 512 := by
    rcases Mma.mmaCol_cases b with ⟨-, h⟩ | ⟨-, h⟩ <;> have := Mma.mmaStage_lt b <;> omega
  have hdesc := Mma.mmaSpec_descOk L g dd b j
  have henc : ∀ S, S % 16 = 0 → S < 2 ^ 18 →
      SharedEncoded (kMajorDesc S) ∧ SharedEncoded (mnMajorDesc S) := fun S h1 h2 => by
    simp only [SharedEncoded, kMajorDesc, mnMajorDesc]
    exact ⟨⟨h2, by norm_num, by norm_num, h1, by norm_num, by norm_num⟩,
      ⟨h2, by norm_num, by norm_num, h1, by norm_num, by norm_num⟩⟩
  refine ⟨hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hdesc with h | h <;> rw [h] <;> decide
  · rcases hdesc with h | h <;> rw [h] <;> decide
  · rw [OperandSpec.matchesLaunch_iff]
    simp only [Mma.mmaSpec_lowCta, Mma.mmaSpec_highCta]
    have hg2 : (Mma.mmaSpec L g dd b j).descriptor.group.size = 2 := by
      rcases hdesc with h | h <;> rw [h] <;> rfl
    rw [hg2]
    have h1 := hpre.oneDimLaunch.1
    simp only [Launch.peerCta, Launch.oneDim_rankOfCta h1, Launch.oneDim_clusterOfCta h1,
      Launch.oneDim_clusterStart h1, Launch.oneDim_clusterSizeOf h1, hcl, Mma.pairLo]
    refine ⟨?_, ?_⟩ <;> split_ifs with h
    · congr 1; omega
    · exact absurd ⟨hcta, by omega, by omega⟩ h
    · congr 1; omega
    · exact absurd ⟨hcta, by omega, by omega⟩ h
  · unfold Mma.mmaSpec
    split
    · obtain ⟨-, h16, hS⟩ := Mma.vWord_eq hpre (Mma.vSlot L dd) j
      exact (henc _ h16 hS).2
    · have hst := (Mma.mmaStage b).isLt
      have hj := j.isLt
      refine (henc _ ?_ ?_).1 <;> simp only [qStepStart, FBar.regionOff] <;> omega
  · unfold Mma.mmaSpec
    split
    · obtain ⟨-, h16, hS⟩ := Mma.vWord_eq hpre (Mma.vSlot L dd) j
      exact (henc _ h16 hS).2
    · obtain ⟨-, h16, hS⟩ := Mma.kWord_eq hpre (Mma.kSlot L dd b) j
      exact (henc _ h16 hS).1
  · left
    simp only [show Mma.mmaCol b / 2 ^ 16 = 0 by omega]
  · intro address _ hh
    rcases hdesc with h | h <;> rw [h] at hh <;> simp [halfDatapath, Mma.qkDesc, Mma.pvDesc] at hh
  · rcases hdesc with h | h <;> rw [h] <;>
      simp only [resultColumns, Mma.qkDesc, Mma.pvDesc, CtaGroup.size, true_or, ↓reduceIte] <;>
      omega
  · intro op index hidx
    have hsw : Mma.SwOk (Mma.mmaSpec L g dd b j).a ∧ Mma.SwOk (Mma.mmaSpec L g dd b j).b := by
      unfold Mma.mmaSpec; split
      · exact ⟨Mma.swOk_mn _, Mma.swOk_mn _⟩
      · exact ⟨Mma.swOk_k _, Mma.swOk_k _⟩
    cases hp : Mma.isPv b
    · have hn : (Mma.mmaSpec L g dd b j).aTmem = none := by
        rw [Mma.mmaSpec_aTmem, hp]; rfl
      left
      exact Mma.byteLoc_some hdesc hsw.1 hsw.2 hidx (.inr hn)
    · cases op
      · right
        refine ⟨rfl, ?_⟩
        have hd : (Mma.mmaSpec L g dd b j).descriptor = Mma.pvDesc := by
          rw [Mma.mmaSpec_desc, hp]; rfl
        have ha : (Mma.mmaSpec L g dd b j).aTmem =
            some (128 * (Mma.mmaStage b).val + 64 + 8 * j.val) := by
          rw [Mma.mmaSpec_aTmem, hp]; rfl
        have hst := Mma.mmaStage_lt b
        have hj := j.isLt
        have hidx' : index < 8192 := by
          rw [hd] at hidx
          simpa [Operand.bytes, Operand.rows, Operand.extent, Mma.pvDesc, Kind.k, Kind.width]
            using hidx
        simp +decide [aCell, ha, hd, Mma.pvDesc, Kind.k, Kind.width, Operand.rows,
          Operand.extent, CtaGroup.size, halfDatapath]
        omega
      · left
        exact Mma.byteLoc_some hdesc hsw.1 hsw.2 hidx (.inl rfl)

/-- **The field `TcFacts.mma_reads`.** -/
theorem TcFacts_mma_reads (ht : V5.Frame.Tracked (code L) X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {row col : Nat} {cell : Cell} (hi : X.MmaIssue i d s acc mask)
    (hr : resultCell s d row col = some cell) : X.MmaCell i cell := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, -, -, -, -, -, -, rfl, rfl, -, rfl⟩ := mma_origin hpre hX ht hi
  have hb : Mma.mmaCol b + 128 ≤ 512 := by
    rcases Mma.mmaCol_cases b with ⟨-, h⟩ | ⟨-, h⟩ <;> have := Mma.mmaStage_lt b <;> omega
  exact ⟨_, _, _, _, row, col, hi, by rw [Mma.writeCell_eq (Mma.mmaSpec_descOk ..) hb]; exact hr⟩

/-- **The field `TcFacts.mma_cell`.** -/
theorem TcFacts_mma_cell (ht : V5.Frame.Tracked (code L) X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i d s acc mask) : ∃ cell, X.MmaCell i cell := by
  obtain ⟨g, k⟩ := i
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := mmaCell_iff hpre hX ht hi
  exact ⟨_, (hc _).mpr ⟨0, 0, by decide, by decide, rfl⟩⟩

/-- The column range of an MMA's cells decides its block's kind and stage. -/
theorem mma_cell_col (ht : V5.Frame.Tracked (code L) X)
    {g k dd : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {cell : Cell} (hi : X.MmaIssue (g, k) dd s acc mask)
    (hc : X.MmaCell (g, k) cell) :
    ∃ (d : Mma.D) (b j : Fin 8), d.site = .mma b j ∧ dd = Mma.mmaCol b ∧
      s = Mma.mmaSpec L g d b j ∧ Mma.mmaCol b ≤ cell.column ∧
      cell.column < Mma.mmaCol b + 128 ∧ leadCta cell.cta = Mma.pairLo L g := by
  obtain ⟨d, b, j, -, hs, -, -, -, -, rfl, rfl, -, -, hcell⟩ := mmaCell_iff hpre hX ht hi
  obtain ⟨row, col, -, hcol, rfl⟩ := (hcell cell).mp hc
  refine ⟨d, b, j, hs, rfl, rfl, by simp, by simp; omega, ?_⟩
  simp only [leadCta, Mma.pairLo]
  split <;> omega

/-- **The field `TcFacts.qk_smem`**, for the two score stages: an MMA writing a cell of stage
`st`'s scores reads A from shared memory. (For `st ≥ 2` the field is false: `InS 2` and
`InS 3` are the accumulator columns that PV MMAs write.) -/
theorem TcFacts_qk_smem' (ht : V5.Frame.Tracked (code L) X)
    {i : EvId} {d st : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {cell : Cell} (hst : st < 2) (hi : X.MmaIssue i d s acc mask)
    (hc : X.MmaCell i cell) (hS : InS st cell) : s.aTmem = none := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, -, -, rfl, h1, h2, -⟩ := mma_cell_col hpre hX ht hi hc
  rw [Mma.mmaSpec_aTmem]
  unfold InS at hS
  have := Mma.mmaStage_lt b
  rcases Mma.mmaCol_cases b with ⟨hp, h⟩ | ⟨hp, h⟩ <;> rw [hp]
  · rfl
  · omega

/-- **The field `ScoreFacts.mma_cells`.** -/
theorem ScoreFacts_mma_cells (ht : V5.Frame.Tracked (code L) X)
    {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i d s acc mask) :
    i.1 < L.threads ∧ warpOf L i.1 = 12 ∧
      leadCta (ctaOf L i.1) = ctaOf L i.1 ∧ ∃ st < 2,
        (∀ cell, X.MmaCell i cell → InS st cell ∧ leadCta cell.cta = ctaOf L i.1) ∨
          (∀ cell, X.MmaCell i cell → InO st cell ∧ leadCta cell.cta = ctaOf L i.1) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, -, hs, -, hinv, hg, hw, rfl, rfl, -, -, hcell⟩ := mmaCell_iff hpre hX ht hi
  have hr0 : Mma.rank L g = 0 := (hinv.i (by rw [hs]; trivial)).2
  have hlead : leadCta (ctaOf L g) = ctaOf L g := by
    simp only [Mma.rank] at hr0; simp only [leadCta, ctaOf]; omega
  have hpl : Mma.pairLo L g = ctaOf L g := by
    simp only [Mma.rank] at hr0; simp only [Mma.pairLo, ctaOf]; omega
  have hcta : ∀ row : Nat, leadCta (if row < 128 then Mma.pairLo L g else Mma.pairLo L g + 1) =
      ctaOf L g := by
    intro row; rw [hpl]; simp only [leadCta, ctaOf] at hlead ⊢; split <;> omega
  refine ⟨hg, hw, hlead, (Mma.mmaStage b).val, Mma.mmaStage_lt b, ?_⟩
  rcases Mma.mmaCol_cases b with ⟨-, h⟩ | ⟨-, h⟩
  · refine .inl fun cell hc => ?_
    obtain ⟨row, col, -, hcol, rfl⟩ := (hcell cell).mp hc
    exact ⟨by simp only [InS]; omega, hcta row⟩
  · refine .inr fun cell hc => ?_
    obtain ⟨row, col, -, hcol, rfl⟩ := (hcell cell).mp hc
    exact ⟨by simp only [InO]; omega, hcta row⟩

/-- **The field `ScoreFacts.mma_acc`**, for cells of one pair: two MMAs writing cells of one
stage's scores, or of one stage's accumulator, of one CTA pair use the same accumulator. (Without
the pair the field is false: the MMA threads of two clusters write the same stage region of
their own pairs.) -/
theorem ScoreFacts_mma_acc' (ht : V5.Frame.Tracked (code L) X) {i i' : EvId} {d d' st : Nat}
    {s s' : OperandSpec} {acc acc' : Bool} {mask mask' : List Nat} {cell cell' : Cell}
    (hi : X.MmaIssue i d s acc mask) (hi' : X.MmaIssue i' d' s' acc' mask') (hc : X.MmaCell i cell)
    (hc' : X.MmaCell i' cell') (hpair : leadCta cell.cta = leadCta cell'.cta)
    (hreg : (InS st cell ∧ InS st cell') ∨ (InO st cell ∧ InO st cell')) :
    SameAccumulator d s d' s' := by
  obtain ⟨g, k⟩ := i
  obtain ⟨g', k'⟩ := i'
  obtain ⟨dd, b, j, -, rfl, rfl, h1, h2, hl⟩ := mma_cell_col hpre hX ht hi hc
  obtain ⟨dd', b', j', -, rfl, rfl, h1', h2', hl'⟩ := mma_cell_col hpre hX ht hi' hc'
  have hcol : Mma.mmaCol b = Mma.mmaCol b' := by
    have := Mma.mmaStage_lt b
    have := Mma.mmaStage_lt b'
    simp only [InS, InO] at hreg
    rcases Mma.mmaCol_cases b with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rcases Mma.mmaCol_cases b' with ⟨-, h'⟩ | ⟨-, h'⟩ <;> omega
  have hpl : Mma.pairLo L g = Mma.pairLo L g' := by rw [← hl, ← hl', hpair]
  have hm : ∀ (dd : Mma.D) b j, (Mma.mmaSpec L g dd b j).descriptor.m = 256 ∧
      (Mma.mmaSpec L g dd b j).descriptor.n = 128 := by
    intro dd b j; rcases Mma.mmaSpec_descOk L g dd b j with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  have hm' : ∀ (dd : Mma.D) b j, (Mma.mmaSpec L g' dd b j).descriptor.m = 256 ∧
      (Mma.mmaSpec L g' dd b j).descriptor.n = 128 := by
    intro dd b j; rcases Mma.mmaSpec_descOk L g' dd b j with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  refine ⟨hcol, by rw [(hm ..).1, (hm' ..).1], by rw [(hm ..).2, (hm' ..).2], ?_, ?_⟩
  · rw [Mma.mmaSpec_lowCta, Mma.mmaSpec_lowCta, hpl]
  · rw [Mma.mmaSpec_highCta, Mma.mmaSpec_highCta, hpl]

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaCount =====
/-! # The MMA thread's counts at its MMAs

At an MMA (`mma_origin`) of a thread, which led every election of its trace
(`mma_electLead`), the run invariant `Mma.Counts` gives each count of the thread's earlier events
as a formula in the state's item `i`, trip `t` and site `.mma b j` (`MmaSt`), with `n` KV trips
per item:

* the MMAs before it: `32 n i + 8 (blkNum b t) + j` (`mmas_at`), `blkNum b t` the number of the asm
  block in the item (blocks 0, 1 of the first K; blocks `2 … 5` of trip `t`, `4 t + 2 …`; the
  last V's blocks 6, 7 at `4 t + 2`, `4 t + 3` with `t = n - 1`);
* the commits to the S-full object of stage `k`: `n i + sv k b t`; the successful polls of the
  P-ready and second P-ready objects of stage `k`: `n i + pv k b t`, `n i + p2v k b j t`; the
  commits to the O-full object of stage `k`: `i + ofv k b`.

Distinct MMAs of a thread have distinct MMA counts, and the count decodes the item, trip and
site (`mma_num_inj`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Mma

/-- The number of asm block `b` within the item, at trip `t`. -/
@[expose] def blkNum : Fin 8 → Nat → Nat
  | 0, _ => 0
  | 1, _ => 1
  | 2, t => 2 + 4 * t
  | 3, t => 3 + 4 * t
  | 4, t => 4 + 4 * t
  | 5, t => 5 + 4 * t
  | 6, t => 2 + 4 * t
  | 7, t => 3 + 4 * t

/-- The trips at which block `b` runs: 0 for the first K's blocks, a loop trip before the last
for the loop's blocks, the last trip for the last V's blocks. -/
@[expose] def TripAt (n : Nat) (b : Fin 8) (t : Nat) : Prop :=
  if b.val < 2 then t = 0 else if b.val < 6 then t + 1 < n else t + 1 = n

/-- S-full commits of stage `k` before MMA block `b` of the item (beyond `n i`). -/
@[expose] def sv : Fin 2 → Fin 8 → Nat → Nat
  | 0, 0, _ => 0
  | 0, 1, _ => 1
  | 0, 4, t => 2 + t
  | 0, 5, t => 2 + t
  | 0, _, t => 1 + t
  | 1, 0, _ => 0
  | 1, 1, _ => 0
  | 1, _, t => 1 + t

/-- Successful P-ready polls of stage `k` before MMA block `b` of the item (beyond `n i`). -/
@[expose] def pv : Fin 2 → Fin 8 → Nat → Nat
  | _, 0, _ => 0
  | _, 1, _ => 0
  | 0, _, t => 1 + t
  | 1, 2, t => t
  | 1, 3, t => t
  | 1, 6, t => t
  | 1, _, t => 1 + t

/-- Successful second P-ready polls of stage `k` before MMA `j` of block `b` of the item (beyond
`n i`). -/
@[expose] def p2v : Fin 2 → Fin 8 → Fin 8 → Nat → Nat
  | _, 0, _, _ => 0
  | _, 1, _, _ => 0
  | 0, 2, j, t => if j.val < 6 then t else 1 + t
  | 0, 6, j, t => if j.val < 6 then t else 1 + t
  | 0, _, _, t => 1 + t
  | 1, 4, j, t => if j.val < 6 then t else 1 + t
  | 1, 7, j, t => if j.val < 6 then t else 1 + t
  | 1, 5, _, t => 1 + t
  | 1, _, _, t => t

/-- O-full commits of stage `k` before MMA block `b` of the item (beyond `i`). -/
@[expose] def ofv : Fin 2 → Fin 8 → Nat
  | 0, 7 => 1
  | _, _ => 0

theorem tripAt_of_inv {g : Nat} {d : D} {b j : Fin 8} (hinv : Inv L g d)
    (hs : d.site = .mma b j) : TripAt (trips L) b d.t := by
  have h := hinv.trip
  unfold TripOk at h
  rw [hs] at h
  unfold TripAt
  fin_cases b <;> simp_all [region]

theorem mmaA_eq (b j : Fin 8) (t : Nat) :
    mmaA (.mma b j) + 32 * (t * (Site.mma b j).loop) = 8 * blkNum b t + j.val := by
  fin_cases b <;> fin_cases j <;>
    simp [mmaA, blkNum, Site.after, Site.inTrip, Site.loop, Site.ord, mmaOrd, blockPos, isPv] <;>
    omega

theorem sA_eq (k : Fin 2) (b j : Fin 8) (t : Nat) :
    sA k (.mma b j) + 1 * (t * (Site.mma b j).loop) = sv k b t := by
  fin_cases k <;> fin_cases b <;> fin_cases j <;>
    simp [sA, sv, Site.after, Site.inTrip, Site.loop, Site.ord, mmaOrd, isPv]

theorem pA_eq (k : Fin 2) (b j : Fin 8) (t : Nat) :
    pA k (.mma b j) + 1 * (t * (Site.mma b j).loop) = pv k b t := by
  fin_cases k <;> fin_cases b <;> fin_cases j <;>
    simp [pA, pv, Site.after, Site.inTrip, Site.loop, Site.ord, mmaOrd, isPv]

private theorem p2A_eq_0 (b j : Fin 8) (t : Nat) :
    p2A 0 (.mma b j) + 1 * (t * (Site.mma b j).loop) = p2v 0 b j t := by
  fin_cases b <;> fin_cases j <;>
    simp [p2A, p2v, Site.after, Site.inTrip, Site.loop, Site.ord, mmaOrd, isPv]

private theorem p2A_eq_1 (b j : Fin 8) (t : Nat) :
    p2A 1 (.mma b j) + 1 * (t * (Site.mma b j).loop) = p2v 1 b j t := by
  fin_cases b <;> fin_cases j <;>
    simp [p2A, p2v, Site.after, Site.inTrip, Site.loop, Site.ord, mmaOrd, isPv]

theorem p2A_eq (k : Fin 2) (b j : Fin 8) (t : Nat) :
    p2A k (.mma b j) + 1 * (t * (Site.mma b j).loop) = p2v k b j t := by
  fin_cases k
  · exact p2A_eq_0 b j t
  · exact p2A_eq_1 b j t

theorem ofA_eq (k : Fin 2) (b j : Fin 8) : ofA k (.mma b j) = ofv k b := by
  fin_cases k <;> fin_cases b <;> fin_cases j <;>
    simp [ofA, ofv, Site.after, Site.ord, mmaOrd, isPv]

/-- A block and trip that run fit in the item's `4 n` blocks. -/
theorem blk_lt {n : Nat} {b : Fin 8} {t : Nat} (hn : 1 ≤ n) (h : TripAt n b t) :
    blkNum b t < 4 * n := by
  unfold TripAt at h
  fin_cases b <;> simp_all [blkNum] <;> omega

/-- The block number and trip decode the block. -/
theorem blk_inj {n : Nat} {b b' : Fin 8} {t t' : Nat} (h : TripAt n b t) (h' : TripAt n b' t')
    (he : blkNum b t = blkNum b' t') : b = b' ∧ t = t' := by
  unfold TripAt at h h'
  fin_cases b <;> fin_cases b' <;> simp_all [blkNum] <;> omega

end Mma

/-- The state of an MMA of thread `g` at its event `k`: the MMA warp's state `d` at site
`.mma b j`, with the role's run invariant and state invariant, the MMA the site names, and
every election of the thread's trace returned its lane. -/
structure MmaSt (L : Launch) (X : Execution) (g k : Nat) (d : Mma.D) (b j : Fin 8) : Prop where
  state : V5.Frame.stateAt (code L) X g k = some (some (.inr (.mma d)))
  site : d.site = .mma b j
  counts : Mma.Counts L g d ((X.tr g).take k)
  inv : Mma.Inv L g d
  lt : g < L.threads
  warp : warpOf L g = 12
  issue : X.MmaIssue (g, k) (Mma.mmaCol b) (Mma.mmaSpec L g d b j) (Mma.mmaAcc d b j)
    (List.replicate 8 0)
  lead : ElectLead L g (X.tr g)

/-- **An MMA's state.** -/
theorem mmaSt_of (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k dd : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} (hi : X.MmaIssue (g, k) dd s acc mask) :
    ∃ d b j, MmaSt L X g k d b j ∧ dd = Mma.mmaCol b ∧ s = Mma.mmaSpec L g d b j ∧
      acc = Mma.mmaAcc d b j ∧ mask = List.replicate 8 0 := by
  have hl := mma_electLead hpre hX ht ⟨_, _, _, _, hi⟩
  obtain ⟨d, b, j, hσ, hs, hJ, hinv, hg, hw, rfl, rfl, rfl, rfl⟩ := mma_origin hpre hX ht hi
  exact ⟨d, b, j, ⟨hσ, hs, hJ, hinv, hg, hw, hi, hl⟩, rfl, rfl, rfl, rfl⟩

namespace MmaSt

variable {g k : Nat} {d : Mma.D} {b j : Fin 8}

theorem tripAt (h : MmaSt L X g k d b j) : Mma.TripAt (Mma.trips L) b d.t :=
  Mma.tripAt_of_inv h.inv h.site

theorem leadTake (h : MmaSt L X g k d b j) : ElectLead L g ((X.tr g).take k) := h.lead.take k

/-- The MMAs before it. -/
theorem mmas (h : MmaSt L X g k d b j) :
    ((X.tr g).take k).countP Mma.isMma = 32 * Mma.trips L * d.i + 8 * Mma.blkNum b d.t + j.val := by
  rw [h.counts.mmas h.leadTake]
  unfold Mma.cnt
  rw [h.site, Nat.add_assoc, Mma.mmaA_eq]
  ring

/-- The S-full commits of stage `st` before it. -/
theorem sCommits (h : MmaSt L X g k d b j) (st : Fin 2) :
    sCommits L X g st k = Mma.trips L * d.i + Mma.sv st b d.t := by
  unfold PTX.Kernels.FlashAttn4Fwd.Proof.sCommits
  rw [show sFullBar L (ctaOf L g) st = Mma.bar L g (.sFull st) from rfl,
    h.counts.sFull h.leadTake st]
  unfold Mma.cnt
  rw [h.site, Nat.add_assoc, Mma.sA_eq]
  ring

/-- The successful P-ready polls of stage `st` before it. -/
theorem pPolls (h : MmaSt L X g k d b j) (st : Fin 2) :
    pPolls L X g st k = Mma.trips L * d.i + Mma.pv st b d.t := by
  unfold PTX.Kernels.FlashAttn4Fwd.Proof.pPolls
  rw [show pReadyBar L (ctaOf L g) st = Mma.bar L g (.pReady st) from rfl,
    h.counts.pReady st]
  unfold Mma.cnt
  rw [h.site, Nat.add_assoc, Mma.pA_eq]
  ring

/-- The successful second P-ready polls of stage `st` before it. -/
theorem p2Polls (h : MmaSt L X g k d b j) (st : Fin 2) :
    p2Polls L X g st k = Mma.trips L * d.i + Mma.p2v st b j d.t := by
  unfold PTX.Kernels.FlashAttn4Fwd.Proof.p2Polls
  rw [show pReady2Bar L (ctaOf L g) st = Mma.bar L g (.pReady2 st) from rfl,
    h.counts.pReady2 st]
  unfold Mma.cnt
  rw [h.site, Nat.add_assoc, Mma.p2A_eq]
  ring

/-- The O-full commits of stage `st` before it. -/
theorem oFullCommits (h : MmaSt L X g k d b j) (st : Fin 2) :
    oFullCommits L X g st k = d.i + Mma.ofv st b := by
  unfold PTX.Kernels.FlashAttn4Fwd.Proof.oFullCommits
  rw [show oFullBar L (ctaOf L g) st = Mma.bar L g (.oFull st) from rfl,
    h.counts.oFull h.leadTake st]
  unfold Mma.cnt
  rw [h.site, Mma.ofA_eq]
  ring

/-- The item is one of the cluster's, on the leader CTA. -/
theorem item (h : MmaSt L X g k d b j) : Mma.work L g d.i < totOf L ∧ Mma.rank L g = 0 :=
  h.inv.i (by rw [h.site]; trivial)

/-- The cells it writes. -/
theorem cell_iff (h : MmaSt L X g k d b j) (cell : Cell) :
    X.MmaCell (g, k) cell ↔ ∃ row col, row < 256 ∧ col < 128 ∧
      cell = ⟨if row < 128 then Mma.pairLo L g else Mma.pairLo L g + 1, row % 128,
        Mma.mmaCol b + col⟩ := by
  have hb : Mma.mmaCol b + 128 ≤ 512 := by
    rcases Mma.mmaCol_cases b with ⟨-, h⟩ | ⟨-, h⟩ <;> have := Mma.mmaStage_lt b <;> omega
  constructor
  · rintro ⟨d', s', a', m', row, col, hi', hw'⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := mmaIssue_unique hi' h.issue
    rw [Mma.writeCell_eq (Mma.mmaSpec_descOk ..) hb, Mma.resultCell_iff (Mma.mmaSpec_descOk ..) hb,
      Mma.mmaSpec_lowCta, Mma.mmaSpec_highCta] at hw'
    exact ⟨row, col, hw'⟩
  · rintro ⟨row, col, hr, hc, rfl⟩
    refine ⟨_, _, _, _, row, col, h.issue, ?_⟩
    rw [Mma.writeCell_eq (Mma.mmaSpec_descOk ..) hb, Mma.resultCell_iff (Mma.mmaSpec_descOk ..) hb,
      Mma.mmaSpec_lowCta, Mma.mmaSpec_highCta]
    exact ⟨hr, hc, rfl⟩

/-- Its cells are in the S region of its block's stage (a QK block) or in the O region (a PV
block). -/
theorem inS_iff (h : MmaSt L X g k d b j) {st : Nat} (hst : st < 2) :
    (∃ cell, X.MmaCell (g, k) cell ∧ InS st cell) ↔
      Mma.isPv b = false ∧ (Mma.mmaStage b).val = st := by
  have := Mma.mmaStage_lt b
  constructor
  · rintro ⟨cell, hc, hS⟩
    obtain ⟨row, col, -, hcol, rfl⟩ := (h.cell_iff cell).mp hc
    simp only [InS] at hS
    rcases Mma.mmaCol_cases b with ⟨hp, he⟩ | ⟨hp, he⟩ <;> rw [he] at hS
    · exact ⟨hp, by omega⟩
    · omega
  · rintro ⟨hp, rfl⟩
    refine ⟨_, (h.cell_iff _).mpr ⟨0, 0, by decide, by decide, rfl⟩, ?_⟩
    rcases Mma.mmaCol_cases b with ⟨-, he⟩ | ⟨hp', -⟩
    · simp only [InS]; omega
    · rw [hp] at hp'; cases hp'

theorem inO_iff (h : MmaSt L X g k d b j) {st : Nat} :
    (∃ cell, X.MmaCell (g, k) cell ∧ InO st cell) ↔
      Mma.isPv b = true ∧ (Mma.mmaStage b).val = st := by
  have := Mma.mmaStage_lt b
  constructor
  · rintro ⟨cell, hc, hO⟩
    obtain ⟨row, col, -, hcol, rfl⟩ := (h.cell_iff cell).mp hc
    simp only [InO] at hO
    rcases Mma.mmaCol_cases b with ⟨hp, he⟩ | ⟨hp, he⟩ <;> rw [he] at hO
    · omega
    · exact ⟨hp, by omega⟩
  · rintro ⟨hp, rfl⟩
    refine ⟨_, (h.cell_iff _).mpr ⟨0, 0, by decide, by decide, rfl⟩, ?_⟩
    rcases Mma.mmaCol_cases b with ⟨hp', -⟩ | ⟨-, he⟩
    · rw [hp] at hp'; cases hp'
    · simp only [InO]; omega

end MmaSt

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaPolls =====
/-! # The MMA thread's polls and commits at its MMAs

The counts of `MmaSt` at an MMA of block `b` (`sv`, `pv`, `p2v`, `ofv`) compare as the fields
need:

* a QK MMA of stage `st` follows as many successful P-ready and second P-ready polls of the
  stage as commits to its S-full object (`ScoreFacts_qk_polls`);
* a PV MMA of stage `st` follows `t + 1` P-ready polls of the item's stage (at least one), as
  many as S-full commits; its A operand is the stage's P columns `128 st + 64 + 8 j …`, and the
  columns `112 …` (steps 6, 7) are read after the second P-ready poll of the tile
  (`ScoreFacts_pv_polls`);
* an MMA is in an item of the cluster, before the item's O-full commits
  (`ExitFacts_mma_ofull`, `TmemLifeFacts_mma_item`, `RouteFacts_mma_pv`).

No thread commits to the P-ready objects, which `sCommits` names for the stages 2 and 3
(`sCommits_high`): every commit is the MMA warp's, to an S-full, KV-empty, Q-empty or O-full
object. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Mma

theorem qk_le {b : Fin 8} (hp : isPv b = false) (j : Fin 8) (t : Nat) :
    sv (mmaStage b) b t ≤ pv (mmaStage b) b t ∧ sv (mmaStage b) b t ≤ p2v (mmaStage b) b j t := by
  fin_cases b <;> simp_all [isPv, sv, pv, p2v, mmaStage]

theorem pv_le {b : Fin 8} (hp : isPv b = true) (t : Nat) :
    1 ≤ pv (mmaStage b) b t ∧ sv (mmaStage b) b t ≤ pv (mmaStage b) b t ∧
      ofv (mmaStage b) b = 0 ∧ pv (mmaStage b) b t = 1 + t := by
  fin_cases b <;> simp_all [isPv, sv, pv, ofv, mmaStage]

theorem pv_p2 {b : Fin 8} (hp : isPv b = true) {j : Fin 8} (hj : 6 ≤ j.val) (t : Nat) :
    p2v (mmaStage b) b j t = pv (mmaStage b) b t := by
  fin_cases b <;> simp_all [isPv, p2v, pv, mmaStage]

theorem ofv_one (b : Fin 8) : ofv 1 b = 0 := by
  fin_cases b <;> rfl

/-- The A cells of a PV MMA: the stage's P columns of its step, in the thread's pair. -/
theorem aCell_pv {L : Launch} {g : Nat} {d : D} {b j : Fin 8} (hp : isPv b = true)
    {index : Nat} {c : Cell} {pos : Nat} (h : aCell (mmaSpec L g d b j) index = some (c, pos)) :
    128 * (mmaStage b).val + 64 + 8 * j.val ≤ c.column ∧
      c.column < 128 * (mmaStage b).val + 64 + 8 * j.val + 8 ∧
      (c.cta = pairLo L g ∨ c.cta = pairLo L g + 1) := by
  have ha : (mmaSpec L g d b j).aTmem = some (128 * (mmaStage b).val + 64 + 8 * j.val) := by
    rw [mmaSpec_aTmem, hp]; rfl
  have hd : (mmaSpec L g d b j).descriptor = pvDesc := by rw [mmaSpec_desc, hp]; rfl
  have hst := (mmaStage b).isLt
  have hj := j.isLt
  simp only [aCell, ha, hd, Option.bind_some, pvDesc, Kind.k, Kind.width, mmaSpec_lowCta,
    mmaSpec_highCta] at h
  have hmod : (128 * (mmaStage b).val + 64 + 8 * j.val) % 2 ^ 16 =
      128 * (mmaStage b).val + 64 + 8 * j.val :=
    Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : _ < 65536) (by norm_num))
  rw [hmod] at h
  split_ifs at h with hc
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; simp⟩

end Mma

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- **No commits to the P-ready objects**: the S-full counts of the stages 2 and 3 (the
P-ready objects' addresses) are zero. -/
theorem sCommits_high (ht : V5.Frame.Tracked (code L) X)
    {g k st : Nat} (h2 : 2 ≤ st) (h4 : st < 4) :
    sCommits L X g st k = 0 := by
  unfold sCommits
  apply List.countP_eq_zero.mpr
  intro e he
  have he' : e ∈ X.tr g := List.mem_of_mem_take he
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he'
  have hb : sFullBar L (ctaOf L g) st = FBar.loc L (ctaOf L g) (.pReady ⟨st - 2, by omega⟩) := by
    simp only [sFullBar, FBar.loc, FBar.off, Loc.mk.injEq, true_and]
    omega
  rw [hb]
  cases hk : (X.tr g)[n].kind with
  | tc kd =>
    cases kd with
    | commit sp =>
      rw [commitsTo_of_kind hk]
      have hget : X.get (g, n) = some ⟨(X.tr g)[n].pc, .tc (.commit sp)⟩ := by
        show (X.tr g)[n]? = _
        rw [List.getElem?_eq_getElem hn, ← hk]
      obtain ⟨-, d, t, ins, o, -, hi, hh, hc, hf⟩ := mma_commitRun hpre hX ht hget
      have hg := V5.Frame.lt_of_get hX hget
      obtain ⟨c, -, rfl⟩ := Mma.commit_site_ev
        (Mma.site_event hpre hg hh ⟨hi, Mma.baseOk_of_commit hc hf rfl⟩ hc hf) rfl
      rw [show (Mma.cSpec L g (Mma.bar L g (Mma.cBar L d c))).mbar =
        FBar.loc L (ctaOf L g) (Mma.cBar L d c) from rfl, decide_eq_true_iff]
      intro hl
      have := (FBar.loc_inj hl).1
      fin_cases c <;> simp [Mma.cBar] at this
    | _ => simp [commitsTo, hk]
  | _ => simp [commitsTo, hk]

/-- **The field `ScoreFacts.qk_polls`.** -/
theorem ScoreFacts_qk_polls (ht : V5.Frame.Tracked (code L) X) {i : EvId} {cell : Cell} {st : Nat}
    (hi : IsMma X i) (hc : X.MmaCell i cell) (hS : InS st cell) :
    sCommits L X i.1 st i.2 ≤ pPolls L X i.1 st i.2 ∧
      sCommits L X i.1 st i.2 ≤ p2Polls L X i.1 st i.2 := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, s, acc, mask, hi⟩ := hi
  obtain ⟨d, b, j, h, -⟩ := mmaSt_of hpre hX ht hi
  by_cases hst : st < 2
  · obtain ⟨hp, rfl⟩ := (h.inS_iff hst).mp ⟨cell, hc, hS⟩
    rw [h.sCommits, h.pPolls, h.p2Polls]
    have := Mma.qk_le hp j d.t
    omega
  · by_cases h4 : st < 4
    · rw [sCommits_high hpre hX ht (by omega) h4]
      omega
    · obtain ⟨row, col, -, hcol, rfl⟩ := (h.cell_iff cell).mp hc
      simp only [InS] at hS
      rcases Mma.mmaCol_cases b with ⟨-, he⟩ | ⟨-, he⟩ <;> have := Mma.mmaStage_lt b <;> omega

/-- **The field `ScoreFacts.pv_polls`.** -/
theorem ScoreFacts_pv_polls (ht : V5.Frame.Tracked (code L) X)
    {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {cell : Cell} {st : Nat} (hi : X.MmaIssue i d s acc mask)
    (hc : X.MmaCell i cell) (hO : InO st cell) :
    1 ≤ pPolls L X i.1 st i.2 ∧ sCommits L X i.1 st i.2 ≤ pPolls L X i.1 st i.2 ∧
      s.aTmem.isSome ∧ ∀ index c pos, aCell s index = some (c, pos) →
        InP st c ∧ leadCta c.cta = ctaOf L i.1 ∧
          (InPHigh st c → p2Polls L X i.1 st i.2 = pPolls L X i.1 st i.2) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, h, -, rfl, -, -⟩ := mmaSt_of hpre hX ht hi
  obtain ⟨hp, rfl⟩ := h.inO_iff.mp ⟨cell, hc, hO⟩
  have hr0 := h.item.2
  simp only [Mma.rank] at hr0
  obtain ⟨h1, h2, -, -⟩ := Mma.pv_le hp dd.t
  rw [h.sCommits, h.pPolls, h.p2Polls]
  refine ⟨by omega, by omega, by rw [Mma.mmaSpec_aTmem, hp]; rfl, fun index c pos hac => ?_⟩
  obtain ⟨hlo, hhi, hcta⟩ := Mma.aCell_pv hp hac
  have hj := j.isLt
  refine ⟨⟨by omega, by omega⟩, ?_, fun hH => ?_⟩
  · simp only [leadCta, ctaOf, Mma.pairLo] at hcta ⊢
    omega
  · simp only [InPHigh] at hH
    rw [Mma.pv_p2 hp (by omega)]

/-- **The field `RouteFacts.mma_pv`.** -/
theorem RouteFacts_mma_pv (ht : V5.Frame.Tracked (code L) X) {x : EvId} {cell : Cell} {st : Nat}
    (hi : IsMma X x) (hc : X.MmaCell x cell) (hO : InO st cell) :
    kvTiles L * oFullCommits L X x.1 st x.2 < pPolls L X x.1 st x.2 := by
  obtain ⟨g, k⟩ := x
  obtain ⟨dd, s, acc, mask, hi⟩ := hi
  obtain ⟨d, b, j, h, -⟩ := mmaSt_of hpre hX ht hi
  obtain ⟨hp, rfl⟩ := h.inO_iff.mp ⟨cell, hc, hO⟩
  obtain ⟨-, -, h3, h4⟩ := Mma.pv_le hp d.t
  rw [h.oFullCommits, h.pPolls, h3, h4]
  show Mma.trips L * (d.i + 0) < _
  rw [Nat.add_zero]
  omega

/-- **The field `ExitFacts.mma_ofull`.** -/
theorem ExitFacts_mma_ofull (ht : V5.Frame.Tracked (code L) X) {g k d : Nat} {s : TcMma.OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue (g, k) d s acc mask) :
    ∃ st < 2,
      workOf L g (((X.tr g).take k).countP (commitsTo (oFullBar L (ctaOf L g) st))) <
        totOf L := by
  obtain ⟨dd, b, j, h, -⟩ := mmaSt_of hpre hX ht hi
  refine ⟨1, by decide, ?_⟩
  have := h.oFullCommits 1
  simp only [oFullCommits, Fin.val_one, Mma.ofv_one, Nat.add_zero] at this
  rw [this]
  exact h.item.1

/-- **The field `TmemLifeFacts.mma_item`.** -/
theorem TmemLifeFacts_mma_item (ht : V5.Frame.Tracked (code L) X) {x : EvId} (hi : IsMma X x) :
    ∃ st < 2, workOf L x.1 (oFullCommits L X x.1 st x.2) < totOf L := by
  obtain ⟨g, k⟩ := x
  obtain ⟨dd, s, acc, mask, hi⟩ := hi
  exact ExitFacts_mma_ofull hpre hX ht hi

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaNth =====
/-! # The MMAs of a thread, by their count

An MMA of the MMA thread is numbered by its count of earlier MMAs, `32 n i + 8 (blkNum b t) + j`
(`MmaSt.mmas`), and the number decodes the item `i`, the block `b`, the trip `t` and the step `j`
(`Mma.num_decode`). So the thread made the MMA of every smaller number before it
(`mma_at_val`), and the QK MMAs of stage `st` after as many S-full commits as an MMA of step `j`
are the `j` MMAs before it in its block: `qkStep` is `j` (`qkStep_eq`); the PV MMAs after as
many P-ready polls likewise (`pvStep_eq`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Mma

/-- A number below `n` past a multiple of `n` decodes. -/
theorem mul_add_inj {n i i' x x' : Nat} (hx : x < n) (hx' : x' < n)
    (he : n * i + x = n * i' + x') : i = i' ∧ x = x' := by
  have h1 : (n * i + x) / n = i := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
  have h2 : (n * i' + x') / n = i' := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx', Nat.add_zero]
  have hi : i = i' := by rw [← h1, ← h2, he]
  subst hi
  exact ⟨rfl, by omega⟩

/-- **The MMA number decodes.** -/
theorem num_decode {n i i' t t' j j' : Nat} {b b' : Fin 8} (hn : 1 ≤ n) (h : TripAt n b t)
    (h' : TripAt n b' t') (hj : j < 8) (hj' : j' < 8)
    (he : 32 * n * i + 8 * blkNum b t + j = 32 * n * i' + 8 * blkNum b' t' + j') :
    i = i' ∧ b = b' ∧ t = t' ∧ j = j' := by
  have hb := blk_lt hn h
  have hb' := blk_lt hn h'
  obtain ⟨rfl, hx⟩ := mul_add_inj (n := 32 * n) (x := 8 * blkNum b t + j)
    (x' := 8 * blkNum b' t' + j') (by omega) (by omega) (by rw [← Nat.add_assoc, he, Nat.add_assoc])
  have hbe : blkNum b t = blkNum b' t' := by omega
  obtain ⟨rfl, rfl⟩ := blk_inj h h' hbe
  exact ⟨rfl, rfl, rfl, by omega⟩

theorem sv_own_lt {n t : Nat} {b : Fin 8} (hp : isPv b = false) (h : TripAt n b t) (hn : 1 ≤ n) :
    sv (mmaStage b) b t < n := by
  unfold TripAt at h
  fin_cases b <;> simp [isPv] at hp <;> simp [sv, mmaStage] at h ⊢ <;> omega

/-- The S-full count of a QK MMA of its own stage decodes the item, the block and the trip. -/
theorem qk_inj {n i i' t t' : Nat} {b b' : Fin 8} (hn : 1 ≤ n) (hp : isPv b = false)
    (hp' : isPv b' = false) (hs : mmaStage b = mmaStage b') (h : TripAt n b t)
    (h' : TripAt n b' t')
    (he : n * i + sv (mmaStage b) b t = n * i' + sv (mmaStage b') b' t') :
    i = i' ∧ b = b' ∧ t = t' := by
  obtain ⟨hi, hv⟩ := mul_add_inj (sv_own_lt hp h hn) (sv_own_lt hp' h' hn) he
  refine ⟨hi, ?_⟩
  unfold TripAt at h h'
  fin_cases b <;> fin_cases b' <;> simp [isPv] at hp hp' <;>
    simp [sv, mmaStage] at hs hv h h' ⊢ <;> omega

theorem pv_own {t : Nat} {b : Fin 8} (hp : isPv b = true) : pv (mmaStage b) b t = 1 + t :=
  (pv_le hp t).2.2.2

/-- The P-ready count of a PV MMA of its own stage decodes the item, the block and the trip. -/
theorem pv_inj {n i i' t t' : Nat} {b b' : Fin 8} (hn : 1 ≤ n) (hp : isPv b = true)
    (hp' : isPv b' = true) (hs : mmaStage b = mmaStage b') (h : TripAt n b t)
    (h' : TripAt n b' t')
    (he : n * i + pv (mmaStage b) b t = n * i' + pv (mmaStage b') b' t') :
    i = i' ∧ b = b' ∧ t = t' := by
  rw [pv_own hp, pv_own hp'] at he
  have ht : t < n := by unfold TripAt at h; split_ifs at h <;> omega
  have ht' : t' < n := by unfold TripAt at h'; split_ifs at h' <;> omega
  obtain ⟨hi, hv⟩ := mul_add_inj (n := n) (i := i) (i' := i') (x := t) (x' := t') ht ht'
    (by omega)
  subst hv
  refine ⟨hi, ?_, rfl⟩
  unfold TripAt at h h'
  fin_cases b <;> fin_cases b' <;> simp [isPv] at hp hp' <;>
    simp [mmaStage] at hs h h' ⊢ <;> omega

end Mma

namespace MmaSt

variable {g k : Nat} {d : Mma.D} {b j : Fin 8}

/-- One state at an event. -/
theorem unique {d' : Mma.D} {b' j' : Fin 8} (h : MmaSt L X g k d b j)
    (h' : MmaSt L X g k d' b' j') : d = d' ∧ b = b' ∧ j = j' := by
  have hs := h.state.symm.trans h'.state
  simp only [Option.some.injEq, Sum.inr.injEq, Role.mma.injEq] at hs
  subst hs
  have := h.site.symm.trans h'.site
  simp only [Mma.Site.mma.injEq] at this
  exact ⟨rfl, this⟩

theorem get (h : MmaSt L X g k d b j) :
    ∃ e, X.get (g, k) = some e ∧ Mma.isMma e = true := by
  obtain ⟨pc, he⟩ := h.issue
  exact ⟨_, he, rfl⟩

/-- A later event follows more MMAs. -/
theorem count_lt (h : MmaSt L X g k d b j) {k' : Nat} (hk : k < k') :
    ((X.tr g).take k).countP Mma.isMma < ((X.tr g).take k').countP Mma.isMma := by
  obtain ⟨e, he, hm⟩ := h.get
  have h1 := V5.Core.countP_take_succ he hm
  have h2 := V5.Core.countP_take_mono Mma.isMma (X.tr g) (show k + 1 ≤ k' by omega)
  omega

end MmaSt

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- An MMA event's state. -/
theorem mmaSt_of_get (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {e : Event}
    (he : X.get (g, k) = some e) (hm : Mma.isMma e = true) : ∃ d b j, MmaSt L X g k d b j := by
  obtain ⟨pc, kd⟩ := e
  unfold Mma.isMma at hm
  split at hm
  · rename_i dd s acc mask heq
    simp only at heq
    subst heq
    obtain ⟨d, b, j, h, -⟩ := mmaSt_of hpre hX ht (g := g) (k := k) ⟨pc, he⟩
    exact ⟨d, b, j, h⟩
  · cases hm

/-- **The MMA of a smaller number**: a thread with more than `c` MMAs before event `K` made the
MMA of number `c` before `K`, at its item, block, trip and step. -/
theorem mma_at_val (ht : V5.Frame.Tracked (code L) X) {g K i t jj : Nat} {b : Fin 8}
    (htrip : Mma.TripAt (Mma.trips L) b t) (hj : jj < 8)
    (hK : 32 * Mma.trips L * i + 8 * Mma.blkNum b t + jj + 1 ≤ ((X.tr g).take K).countP Mma.isMma) :
    ∃ k < K, ∃ d, MmaSt L X g k d b ⟨jj, hj⟩ ∧ d.i = i ∧ d.t = t := by
  obtain ⟨k, e, hk, he, hm, hc⟩ := exists_nthEv hK
  obtain ⟨d, b', j', h⟩ := mmaSt_of_get hpre hX ht he hm
  rw [h.mmas] at hc
  obtain ⟨hi, rfl, htt, hjj⟩ := Mma.num_decode (trips_pos hpre) h.tripAt htrip j'.isLt hj hc
  obtain rfl : j' = ⟨jj, hj⟩ := Fin.ext hjj
  exact ⟨k, hk, d, h, hi, htt⟩

/-- A QK MMA of stage `st`, as an MMA state. -/
theorem qkAt_iff (ht : V5.Frame.Tracked (code L) X) {g st k : Nat} (hst : st < 2) :
    QkAt X g st k ↔ ∃ d b j, MmaSt L X g k d b j ∧ Mma.isPv b = false ∧
      (Mma.mmaStage b).val = st := by
  constructor
  · rintro ⟨⟨dd, s, acc, mask, hi⟩, hc⟩
    obtain ⟨d, b, j, h, -⟩ := mmaSt_of hpre hX ht hi
    exact ⟨d, b, j, h, (h.inS_iff hst).mp hc⟩
  · rintro ⟨d, b, j, h, hp⟩
    exact ⟨⟨_, _, _, _, h.issue⟩, (h.inS_iff hst).mpr hp⟩

/-- A PV MMA of stage `st`, as an MMA state. -/
theorem pvAt_iff (ht : V5.Frame.Tracked (code L) X) {g st k : Nat} :
    PvAt X g st k ↔ ∃ d b j, MmaSt L X g k d b j ∧ Mma.isPv b = true ∧
      (Mma.mmaStage b).val = st := by
  constructor
  · rintro ⟨⟨dd, s, acc, mask, hi⟩, hc⟩
    obtain ⟨d, b, j, h, -⟩ := mmaSt_of hpre hX ht hi
    exact ⟨d, b, j, h, h.inO_iff.mp hc⟩
  · rintro ⟨d, b, j, h, hp⟩
    exact ⟨⟨_, _, _, _, h.issue⟩, h.inO_iff.mpr hp⟩

omit hpre hX in
/-- The positions below `k` of the thread's MMAs, by their numbers. -/
theorem any_isMma_iff {g n : Nat} :
    ((X.tr g)[n]?).any Mma.isMma = true ↔ ∃ e, X.get (g, n) = some e ∧ Mma.isMma e = true := by
  show ((X.tr g)[n]?).any Mma.isMma = true ↔ ∃ e, (X.tr g)[n]? = some e ∧ Mma.isMma e = true
  cases (X.tr g)[n]? <;> simp

/-- **The K step of a QK MMA** is its step in its block. -/
theorem qkStep_eq (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {d : Mma.D} {b j : Fin 8}
    (h : MmaSt L X g k d b j) (hp : Mma.isPv b = false) :
    qkStep L X g (Mma.mmaStage b) k = j.val := by
  have hn := trips_pos hpre
  set M := ((X.tr g).take k).countP Mma.isMma with hM
  have hMv : M = 32 * Mma.trips L * d.i + 8 * Mma.blkNum b d.t + j.val := h.mmas
  have key : ∀ n, n < k →
      ((QkAt X g (Mma.mmaStage b) n ∧
        sCommits L X g (Mma.mmaStage b) n = sCommits L X g (Mma.mmaStage b) k) ↔
      (((X.tr g)[n]?).any Mma.isMma = true ∧
        M - j.val ≤ ((X.tr g).take n).countP Mma.isMma)) := by
    intro n hnk
    constructor
    · rintro ⟨hq, hs⟩
      obtain ⟨d', b', j', h', hp', hst'⟩ := (qkAt_iff hpre hX ht (Mma.mmaStage_lt b)).mp hq
      have hst : Mma.mmaStage b' = Mma.mmaStage b := Fin.ext hst'
      rw [h'.sCommits, h.sCommits] at hs
      obtain ⟨hi, hb, htt⟩ := Mma.qk_inj hn hp' hp hst h'.tripAt h.tripAt (by rw [hst]; exact hs)
      subst b'
      refine ⟨any_isMma_iff.mpr h'.get, ?_⟩
      have hlt := h'.count_lt hnk
      rw [h'.mmas, ← hM, hMv, hi, htt] at hlt
      rw [h'.mmas, hMv, hi, htt]
      omega
    · rintro ⟨hm, hge⟩
      obtain ⟨e, he, hme⟩ := any_isMma_iff.mp hm
      obtain ⟨d', b', j', h'⟩ := mmaSt_of_get hpre hX ht he hme
      have hlt := h'.count_lt hnk
      rw [← hM] at hlt
      rw [h'.mmas] at hlt hge
      obtain ⟨x, hx⟩ : ∃ x, 32 * Mma.trips L * d'.i + 8 * Mma.blkNum b' d'.t + j'.val =
          M - j.val + x := ⟨_, (Nat.add_sub_cancel' hge).symm⟩
      have hx8 : x < 8 := by omega
      obtain ⟨hi, hb, htt, -⟩ := Mma.num_decode (i := d'.i) (i' := d.i) hn h'.tripAt h.tripAt
        j'.isLt hx8
        (by omega)
      subst b'
      refine ⟨(qkAt_iff hpre hX ht (Mma.mmaStage_lt b)).mpr ⟨d', b, j', h', hp, rfl⟩, ?_⟩
      rw [h'.sCommits, h.sCommits, hi, htt]
  have hw := card_window (X.tr g) Mma.isMma (M - j.val) k
  unfold qkStep
  rw [show j.val = ((X.tr g).take k).countP Mma.isMma - (M - j.val) by omega, ← hw]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (key n h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (key n h1).mpr h2⟩⟩

/-- **The K step of a PV MMA** is its step in its block. -/
theorem pvStep_eq (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {d : Mma.D} {b j : Fin 8}
    (h : MmaSt L X g k d b j) (hp : Mma.isPv b = true) :
    pvStep L X g (Mma.mmaStage b) k = j.val := by
  have hn := trips_pos hpre
  set M := ((X.tr g).take k).countP Mma.isMma with hM
  have hMv : M = 32 * Mma.trips L * d.i + 8 * Mma.blkNum b d.t + j.val := h.mmas
  have key : ∀ n, n < k →
      ((PvAt X g (Mma.mmaStage b) n ∧
        pPolls L X g (Mma.mmaStage b) n = pPolls L X g (Mma.mmaStage b) k) ↔
      (((X.tr g)[n]?).any Mma.isMma = true ∧
        M - j.val ≤ ((X.tr g).take n).countP Mma.isMma)) := by
    intro n hnk
    constructor
    · rintro ⟨hq, hs⟩
      obtain ⟨d', b', j', h', hp', hst'⟩ := (pvAt_iff hpre hX ht).mp hq
      have hst : Mma.mmaStage b' = Mma.mmaStage b := Fin.ext hst'
      rw [h'.pPolls, h.pPolls] at hs
      obtain ⟨hi, hb, htt⟩ := Mma.pv_inj hn hp' hp hst h'.tripAt h.tripAt (by rw [hst]; exact hs)
      subst b'
      refine ⟨any_isMma_iff.mpr h'.get, ?_⟩
      have hlt := h'.count_lt hnk
      rw [h'.mmas, ← hM, hMv, hi, htt] at hlt
      rw [h'.mmas, hMv, hi, htt]
      omega
    · rintro ⟨hm, hge⟩
      obtain ⟨e, he, hme⟩ := any_isMma_iff.mp hm
      obtain ⟨d', b', j', h'⟩ := mmaSt_of_get hpre hX ht he hme
      have hlt := h'.count_lt hnk
      rw [← hM] at hlt
      rw [h'.mmas] at hlt hge
      obtain ⟨x, hx⟩ : ∃ x, 32 * Mma.trips L * d'.i + 8 * Mma.blkNum b' d'.t + j'.val =
          M - j.val + x := ⟨_, (Nat.add_sub_cancel' hge).symm⟩
      have hx8 : x < 8 := by omega
      obtain ⟨hi, hb, htt, -⟩ := Mma.num_decode (i := d'.i) (i' := d.i) hn h'.tripAt h.tripAt
        j'.isLt hx8
        (by omega)
      subst b'
      refine ⟨(pvAt_iff hpre hX ht).mpr ⟨d', b, j', h', hp, rfl⟩, ?_⟩
      rw [h'.pPolls, h.pPolls, hi, htt]
  have hw := card_window (X.tr g) Mma.isMma (M - j.val) k
  unfold pvStep
  rw [show j.val = ((X.tr g).take k).countP Mma.isMma - (M - j.val) by omega, ← hw]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (key n h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (key n h1).mpr h2⟩⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaSteps =====
/-! # The K steps and the accumulation of the MMAs

The K step of an MMA (`qkStep`, `pvStep`) is its step `j` in its block (`qkStep_eq`,
`pvStep_eq`), and the MMA before it in number is step `j - 1` of the block, or, at step 0 of a
PV block from trip 1 on, step 7 of the stage's PV block of the trip before (`prev_pv`). So:

* `MmaStepFacts`: a step is below 8; a QK MMA overwrites at step 0, a PV MMA exactly at step 0
  of trip 0 (`(pPolls - 1) % n` is the trip); a PV block is whole (its steps are consecutive
  MMAs); PV step `j` reads A at column `128 st + 64 + 8 j`.
* `TcMmaThreadFacts.qk_acc`, `pv_acc`: an accumulating MMA follows one writing the same cells
  (the cells are a function of the block's accumulator column), of its tile, or of the tile
  before for step 0 of a PV block.
* `ScoreFacts.pv_qk`: a PV MMA of tile `u` precedes the stage's QK MMAs of the tiles after `u`.
-/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem kvBlocks_eq (hpre : Pre P L mem0) : kvBlocks P = Mma.trips L := by
  unfold kvBlocks Mma.trips
  rw [skOf_eq hpre]

namespace Mma

/-- The PV block of stage `st` in the trip loop. -/
@[expose] def loopPv (st : Fin 2) : Fin 8 := if st.val = 0 then 2 else 4

theorem loopPv_spec (b : Fin 8) (hp : isPv b = true) {n t : Nat} (h : TripAt n b t)
    (ht : t ≠ 0) :
    isPv (loopPv (mmaStage b)) = true ∧ mmaStage (loopPv (mmaStage b)) = mmaStage b ∧
      TripAt n (loopPv (mmaStage b)) (t - 1) ∧
        blkNum (loopPv (mmaStage b)) (t - 1) < blkNum b t := by
  unfold TripAt at h ⊢
  fin_cases b <;> simp [isPv] at hp <;> simp [loopPv, mmaStage, isPv, blkNum] at h ⊢ <;> omega

theorem tripAt_lt {n t : Nat} {b : Fin 8} (hn : 1 ≤ n) (h : TripAt n b t) : t < n := by
  unfold TripAt at h; split_ifs at h <;> omega

/-- A PV MMA follows the S-full commits of the stage's QK MMAs before it. -/
theorem pv_qk_arith {n i i' t t' j j' : Nat} {b b' : Fin 8} (hn : 1 ≤ n) (hp : isPv b = true)
    (hp' : isPv b' = false) (hs : mmaStage b = mmaStage b') (h : TripAt n b t)
    (h' : TripAt n b' t') (hj : j < 8) (hj' : j' < 8)
    (hlt : 32 * n * i' + 8 * blkNum b' t' + j' < 32 * n * i + 8 * blkNum b t + j) :
    n * i' + sv (mmaStage b') b' t' < n * i + pv (mmaStage b) b t := by
  have hb := blk_lt hn h
  have hb' := blk_lt hn h'
  have hsv := sv_own_lt hp' h' hn
  rw [pv_own hp]
  rcases Nat.lt_trichotomy i' i with hi | rfl | hi
  · have : n * (i' + 1) ≤ n * i := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · unfold TripAt at h h'
    fin_cases b <;> fin_cases b' <;> simp [isPv] at hp hp' <;>
      simp [mmaStage, sv, blkNum] at hs h h' hlt ⊢ <;> omega
  · have : 32 * n * (i + 1) ≤ 32 * n * i' := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

end Mma

namespace MmaSt

variable {g k : Nat} {d : Mma.D} {b j : Fin 8}

/-- Two MMAs of one block of one trip of one item write the same cells. -/
theorem cell_eq {k' : Nat} {d' : Mma.D} {b' j' : Fin 8} (h : MmaSt L X g k d b j)
    (h' : MmaSt L X g k' d' b' j') (hc : Mma.mmaCol b = Mma.mmaCol b') (cell : Cell) :
    X.MmaCell (g, k) cell ↔ X.MmaCell (g, k') cell := by
  rw [h.cell_iff, h'.cell_iff, hc]

/-- The S-full counts of the stages that hold cells agree at two MMAs of one block of one trip
of one item. -/
theorem sCommits_eq (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {k' : Nat} {d' : Mma.D} {j' : Fin 8}
    (h : MmaSt L X g k d b j) (h' : MmaSt L X g k' d' b j') (hi : d.i = d'.i)
    (htt : d.t = d'.t) {st : Nat} (hst : st < 4) :
    Proof.sCommits L X g st k = Proof.sCommits L X g st k' := by
  by_cases h2 : st < 2
  · rw [show st = (⟨st, h2⟩ : Fin 2).val from rfl, h.sCommits, h'.sCommits, hi, htt]
  · rw [sCommits_high hpre hX ht (by omega) hst, sCommits_high hpre hX ht (by omega) hst]

end MmaSt

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
include hpre hX

/-- The MMA before step `j ≥ 1`: step `j - 1` of the block. -/
theorem prev_step (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {d : Mma.D} {b j : Fin 8}
    (h : MmaSt L X g k d b j) (hj : j.val ≠ 0) :
    ∃ k' < k, ∃ d', MmaSt L X g k' d' b ⟨j.val - 1, by omega⟩ ∧ d'.i = d.i ∧ d'.t = d.t := by
  apply mma_at_val hpre hX ht h.tripAt
  rw [h.mmas]
  omega

/-- The MMA before step 0 of a PV block of trip `t ≥ 1`: step 7 of the stage's PV block of trip
`t - 1`. -/
theorem prev_pv (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {d : Mma.D} {b j : Fin 8}
    (h : MmaSt L X g k d b j) (hp : Mma.isPv b = true) (htt : d.t ≠ 0) :
    ∃ k' < k, ∃ d', MmaSt L X g k' d' (Mma.loopPv (Mma.mmaStage b)) 7 ∧ d'.i = d.i ∧
      d'.t = d.t - 1 := by
  obtain ⟨-, -, htrip, hlt⟩ := Mma.loopPv_spec b hp h.tripAt htt
  apply mma_at_val hpre hX ht htrip
  rw [h.mmas]
  omega

/-- **The field `MmaStepFacts.qk_step`.** -/
theorem MmaStepFacts_qk_step (ht : V5.Frame.Tracked (code L) X)
    {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {cell : Cell} {st : Nat} (hst : st < 2)
    (hi : X.MmaIssue i d s acc mask) (hc : X.MmaCell i cell) (hS : InS st cell) :
    qkStep L X i.1 st i.2 < 8 ∧ (acc = false → qkStep L X i.1 st i.2 = 0) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, h, -, -, rfl, -⟩ := mmaSt_of hpre hX ht hi
  obtain ⟨hp, rfl⟩ := (h.inS_iff hst).mp ⟨cell, hc, hS⟩
  rw [qkStep_eq hpre hX ht h hp]
  refine ⟨j.isLt, fun ha => ?_⟩
  unfold Mma.mmaAcc at ha
  split at ha
  · assumption
  · cases ha

/-- **The field `MmaStepFacts.pv_step`.** -/
theorem MmaStepFacts_pv_step (ht : V5.Frame.Tracked (code L) X)
    {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {cell : Cell} {st : Nat} (hst : st < 2)
    (hi : X.MmaIssue i d s acc mask) (hc : X.MmaCell i cell) (hO : InO st cell) :
    pvStep L X i.1 st i.2 < 8 ∧ (acc = false ↔
      pvStep L X i.1 st i.2 = 0 ∧ (pPolls L X i.1 st i.2 - 1) % kvBlocks P = 0) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, h, -, -, rfl, -⟩ := mmaSt_of hpre hX ht hi
  obtain ⟨hp, rfl⟩ := h.inO_iff.mp ⟨cell, hc, hO⟩
  rw [pvStep_eq hpre hX ht h hp, h.pPolls, Mma.pv_own hp, kvBlocks_eq hpre]
  have htl := Mma.tripAt_lt (trips_pos hpre) h.tripAt
  have hmod : (Mma.trips L * dd.i + (1 + dd.t) - 1) % Mma.trips L = dd.t := by
    rw [show Mma.trips L * dd.i + (1 + dd.t) - 1 = dd.t + Mma.trips L * dd.i by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htl]
  rw [hmod]
  refine ⟨j.isLt, ?_⟩
  unfold Mma.mmaAcc
  rw [hp]
  split <;> simp_all

/-- **The field `MmaStepFacts.pv_a`.** -/
theorem MmaStepFacts_pv_a (ht : V5.Frame.Tracked (code L) X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {cell : Cell} {st : Nat} (_hst : st < 2)
    (hi : X.MmaIssue i d s acc mask) (hc : X.MmaCell i cell) (hO : InO st cell) :
    ∃ address, s.aTmem = some address ∧
      address % 2 ^ 16 = 128 * st + 64 + 8 * pvStep L X i.1 st i.2 := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, h, -, rfl, -, -⟩ := mmaSt_of hpre hX ht hi
  obtain ⟨hp, rfl⟩ := h.inO_iff.mp ⟨cell, hc, hO⟩
  rw [pvStep_eq hpre hX ht h hp, Mma.mmaSpec_aTmem, hp]
  have := Mma.mmaStage_lt b
  have hj := j.isLt
  exact ⟨_, rfl, Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : _ < 65536) (by norm_num))⟩

/-- **The field `MmaStepFacts.pv_next`.** -/
theorem MmaStepFacts_pv_next (ht : V5.Frame.Tracked (code L) X) {g st k k' : Nat} (_hst : st < 2)
    (hk : PvAt X g st k) (hj : pvStep L X g st k < 7) (hk' : PvAt X g st k') (hkk : k < k')
    (hlt : pPolls L X g st k < pPolls L X g st k') :
    ∃ k'', k < k'' ∧ k'' < k' ∧ PvAt X g st k'' ∧ pPolls L X g st k'' = pPolls L X g st k := by
  have hn := trips_pos hpre
  obtain ⟨d, b, j, h, hp, rfl⟩ := (pvAt_iff hpre hX ht).mp hk
  obtain ⟨d', b', j', h', hp', hst'⟩ := (pvAt_iff hpre hX ht).mp hk'
  rw [pvStep_eq hpre hX ht h hp] at hj
  have hc := h.count_lt hkk
  rw [h.mmas] at hc
  -- the MMA after `k` is step `j + 1` of the block
  have hnext : 32 * Mma.trips L * d.i + 8 * Mma.blkNum b d.t + (j.val + 1) + 1 ≤
      ((X.tr g).take k').countP Mma.isMma := by
    by_contra hne
    have he : ((X.tr g).take k').countP Mma.isMma =
        32 * Mma.trips L * d.i + 8 * Mma.blkNum b d.t + (j.val + 1) := by omega
    rw [h'.mmas] at he
    obtain ⟨hi, rfl, htt, -⟩ := Mma.num_decode hn h'.tripAt h.tripAt j'.isLt (by omega) he
    rw [h.pPolls, h'.pPolls, hi, htt] at hlt
    omega
  obtain ⟨k'', hk'', d'', h'', hi'', ht''⟩ := mma_at_val hpre hX ht h.tripAt (by omega) hnext
  refine ⟨k'', ?_, hk'', (pvAt_iff hpre hX ht).mpr ⟨d'', b, _, h'', hp, rfl⟩, ?_⟩
  · by_contra hle
    have := V5.Core.countP_take_mono Mma.isMma (X.tr g) (show k'' ≤ k by omega)
    rw [h''.mmas, h.mmas, hi'', ht''] at this
    simp at this
  · rw [h''.pPolls, h.pPolls, hi'', ht'']

/-- **The field `TcMmaThreadFacts.qk_acc`.** -/
theorem TcMmaThreadFacts_qk_acc (ht : V5.Frame.Tracked (code L) X) {i : EvId} {d : Nat}
    {s : OperandSpec} {mask : List Nat} {cell : Cell} {st : Nat} (hi : X.MmaIssue i d s true mask)
    (hc : X.MmaCell i cell) (hS : InS st cell) :
    ∃ k < i.2, X.MmaCell (i.1, k) cell ∧ sCommits L X i.1 st k = sCommits L X i.1 st i.2 := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, h, -, -, hacc, -⟩ := mmaSt_of hpre hX ht hi
  have hst4 : st < 4 := by
    obtain ⟨row, col, -, hcol, rfl⟩ := (h.cell_iff cell).mp hc
    simp only [InS] at hS
    rcases Mma.mmaCol_cases b with ⟨-, he⟩ | ⟨-, he⟩ <;> have := Mma.mmaStage_lt b <;> omega
  by_cases hj : j.val = 0
  · -- step 0 accumulates only in a PV block of trip `t ≥ 1`
    simp only [Mma.mmaAcc, hj, ↓reduceIte] at hacc
    have hacc' := hacc.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc'
    obtain ⟨hp, htt⟩ := hacc'
    obtain ⟨k', hk', d', h', hi', ht'⟩ := prev_pv hpre hX ht h hp htt
    obtain ⟨hp', hs', -, -⟩ := Mma.loopPv_spec b hp h.tripAt htt
    have hcol : Mma.mmaCol b = Mma.mmaCol (Mma.loopPv (Mma.mmaStage b)) := by
      unfold Mma.mmaCol; rw [hp, hp', hs']
    refine ⟨k', hk', (h.cell_eq h' hcol cell).mp hc, ?_⟩
    have h2 : 2 ≤ st := by
      obtain ⟨row, col, -, hcol, rfl⟩ := (h.cell_iff cell).mp hc
      simp only [InS] at hS
      rcases Mma.mmaCol_cases b with ⟨hq, -⟩ | ⟨-, he⟩
      · rw [hp] at hq; cases hq
      · have := Mma.mmaStage_lt b; omega
    rw [sCommits_high hpre hX ht h2 hst4, sCommits_high hpre hX ht h2 hst4]
  · obtain ⟨k', hk', d', h', hi', ht'⟩ := prev_step hpre hX ht h hj
    exact ⟨k', hk', (h.cell_eq h' rfl cell).mp hc,
      (h.sCommits_eq hpre hX ht h' hi'.symm ht'.symm hst4).symm⟩

/-- **The field `TcMmaThreadFacts.pv_acc`.** -/
theorem TcMmaThreadFacts_pv_acc (ht : V5.Frame.Tracked (code L) X) {i : EvId} {d : Nat}
    {s : OperandSpec} {mask : List Nat} {cell : Cell} {st : Nat} (hi : X.MmaIssue i d s true mask)
    (hc : X.MmaCell i cell) (hO : InO st cell) :
    ∃ k < i.2, X.MmaCell (i.1, k) cell ∧ pPolls L X i.1 st i.2 ≤ pPolls L X i.1 st k + 1 := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, h, -, -, hacc, -⟩ := mmaSt_of hpre hX ht hi
  obtain ⟨hp, rfl⟩ := h.inO_iff.mp ⟨cell, hc, hO⟩
  by_cases hj : j.val = 0
  · simp only [Mma.mmaAcc, hj, ↓reduceIte] at hacc
    have hacc' := hacc.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc'
    obtain ⟨-, htt⟩ := hacc'
    obtain ⟨k', hk', d', h', hi', ht'⟩ := prev_pv hpre hX ht h hp htt
    obtain ⟨hp', hs', -, -⟩ := Mma.loopPv_spec b hp h.tripAt htt
    have hcol : Mma.mmaCol b = Mma.mmaCol (Mma.loopPv (Mma.mmaStage b)) := by
      unfold Mma.mmaCol; rw [hp, hp', hs']
    refine ⟨k', hk', (h.cell_eq h' hcol cell).mp hc, ?_⟩
    rw [h.pPolls, ← hs', h'.pPolls, Mma.pv_own hp', hs', Mma.pv_own hp, hi', ht']
    omega
  · obtain ⟨k', hk', d', h', hi', ht'⟩ := prev_step hpre hX ht h hj
    refine ⟨k', hk', (h.cell_eq h' rfl cell).mp hc, ?_⟩
    rw [h.pPolls, h'.pPolls, hi', ht']
    omega

/-- **The field `ScoreFacts.pv_qk`.** -/
theorem ScoreFacts_pv_qk (ht : V5.Frame.Tracked (code L) X) {i i' : EvId} {cell cell' : Cell}
    {st : Nat} (hi : IsMma X i) (hi' : IsMma X i') (hg : i.1 = i'.1) (hc : X.MmaCell i cell)
    (hO : InO st cell) (hc' : X.MmaCell i' cell') (hS : InS st cell')
    (hle : pPolls L X i.1 st i.2 ≤ sCommits L X i'.1 st i'.2) : i.2 < i'.2 := by
  obtain ⟨g, k⟩ := i
  obtain ⟨g', k'⟩ := i'
  simp only at hg hle ⊢
  subst hg
  obtain ⟨dd, s, acc, mask, hi⟩ := hi
  obtain ⟨dd', s', acc', mask', hi'⟩ := hi'
  obtain ⟨d, b, j, h, -⟩ := mmaSt_of hpre hX ht hi
  obtain ⟨d', b', j', h', -⟩ := mmaSt_of hpre hX ht hi'
  obtain ⟨hp, rfl⟩ := h.inO_iff.mp ⟨cell, hc, hO⟩
  obtain ⟨hp', hs⟩ := (h'.inS_iff (Mma.mmaStage_lt b)).mp ⟨cell', hc', hS⟩
  have hs' : Mma.mmaStage b' = Mma.mmaStage b := Fin.ext hs
  by_contra hge
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | heq
  · have hc := h'.count_lt hlt
    rw [h'.mmas, h.mmas] at hc
    have := Mma.pv_qk_arith (trips_pos hpre) hp hp' hs'.symm h.tripAt h'.tripAt j.isLt j'.isLt hc
    rw [h.pPolls, h'.sCommits] at hle
    rw [hs'] at this
    omega
  · subst heq
    obtain ⟨-, rfl, -⟩ := h.unique h'
    rw [hp] at hp'
    cases hp'

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaCover =====
/-! # The MMA blocks before the commits (`CoverFacts`)

A commit is the MMA thread's at a commit site `.commit c` (`mma_commitRun`, `commit_site`), and
the thread led every election of its trace. Its count of earlier MMAs is
`32 n i + 8 B` with `B` the asm blocks of the item before the commit (`mmaA` at the site), so
the thread made every MMA of a smaller number before it (`mma_at_val`):

* the commit to stage `st`'s S-full object after the QK block of score tile `u` (sites 0, 1 of
  the first K, 3, 5 of a trip) follows step 7 of that block (`CoverFacts_qk_sfull`);
* it follows step 7 of the stage's PV block of tile `u - 1`: the loop's PV block of the same
  trip, or the last V's block of the item before (`CoverFacts_pv_sfull`);
* the commit to stage `st`'s O-full object of item `i` (sites 9, 10 after the last V) follows
  step 7 of every PV block of the stage of the items up to `i` (`CoverFacts_pv_ofull`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The state of a commit**, with the role's run invariant, the state invariant, and the
thread's elections all returning its lane. -/
theorem commit_st (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g y pc : Nat} {sp : TcCommit.Spec}
    (he : X.get (g, y) = some ⟨pc, .tc (.commit sp)⟩) :
    ∃ (d : Mma.D) (c : Fin 12), Mma.Counts L g d ((X.tr g).take y) ∧ Mma.Inv L g d ∧
      d.site = .commit c ∧ sp = Mma.cSpec L g (Mma.bar L g (Mma.cBar L d c)) ∧
      ElectLead L g (X.tr g) := by
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨-, d, t, ins, o, hJ, hi, h, hc, hf⟩ := mma_commitRun hpre hX ht he
  obtain ⟨c, hs, rfl⟩ := Mma.commit_site_ev
    (Mma.site_event hpre hg h ⟨hi, Mma.baseOk_of_commit hc hf rfl⟩ hc hf) rfl
  refine ⟨d, c, hJ, hi, hs, rfl, ?_⟩
  rcases electLead_or_nonLead hX.elect (electMask_full hX g) with hl | hl
  · exact hl
  · have := (hJ.nonLead (hl.take y)).1
    rw [hs] at this
    cases this

/-- The MMAs before a commit. -/
theorem commit_mmas {g : Nat} {d : Mma.D} {c : Fin 12} {es : List Event}
    (hJ : Mma.Counts L g d es) (hl : ElectLead L g es) (hs : d.site = .commit c) :
    es.countP Mma.isMma =
      32 * Mma.trips L * d.i + Mma.mmaA (.commit c) + 32 * (d.t * (Mma.Site.commit c).loop) := by
  rw [hJ.mmas hl]
  unfold Mma.cnt
  rw [hs]
  ring

/-- **Step 7 of a QK block** before an event that follows more MMAs. -/
theorem qk_block_done (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g y i t : Nat} {b : Fin 8} (hp : Mma.isPv b = false)
    (htr : Mma.TripAt (Mma.trips L) b t)
    (hK : 32 * Mma.trips L * i + 8 * Mma.blkNum b t + 7 + 1 ≤ ((X.tr g).take y).countP Mma.isMma) :
    ∃ k < y, QkAt X g (Mma.mmaStage b) k ∧
      sCommits L X g (Mma.mmaStage b) k = Mma.trips L * i + Mma.sv (Mma.mmaStage b) b t ∧
      qkStep L X g (Mma.mmaStage b) k = 7 := by
  obtain ⟨k, hk, d, h, hi, htt⟩ := mma_at_val hpre hX ht htr (by decide) hK
  refine ⟨k, hk, (qkAt_iff hpre hX ht (Mma.mmaStage_lt b)).mpr ⟨d, b, _, h, hp, rfl⟩, ?_,
    qkStep_eq hpre hX ht h hp⟩
  rw [h.sCommits, hi, htt]

/-- **Step 7 of a PV block** before an event that follows more MMAs. -/
theorem pv_block_done (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g y i t : Nat} {b : Fin 8} (hp : Mma.isPv b = true)
    (htr : Mma.TripAt (Mma.trips L) b t)
    (hK : 32 * Mma.trips L * i + 8 * Mma.blkNum b t + 7 + 1 ≤ ((X.tr g).take y).countP Mma.isMma) :
    ∃ k < y, PvAt X g (Mma.mmaStage b) k ∧
      pPolls L X g (Mma.mmaStage b) k = Mma.trips L * i + (1 + t) ∧
      pvStep L X g (Mma.mmaStage b) k = 7 := by
  obtain ⟨k, hk, d, h, hi, htt⟩ := mma_at_val hpre hX ht htr (by decide) hK
  refine ⟨k, hk, (pvAt_iff hpre hX ht).mpr ⟨d, b, _, h, hp, rfl⟩, ?_,
    pvStep_eq hpre hX ht h hp⟩
  rw [h.pPolls, hi, htt, Mma.pv_own hp]

/-- A commit to stage `st`'s S-full object is at site 0, 1, 3 or 5 of the stage. -/
theorem sfull_site {g st : Nat} {d : Mma.D} {c : Fin 12} (hst : st < 2)
    (hm : (Mma.cSpec L g (Mma.bar L g (Mma.cBar L d c))).mbar = sFullBar L (ctaOf L g) st) :
    (st = 0 ∧ (c = 0 ∨ c = 3)) ∨ (st = 1 ∧ (c = 1 ∨ c = 5)) := by
  rw [show sFullBar L (ctaOf L g) st = FBar.loc L (ctaOf L g) (.sFull ⟨st, hst⟩) from rfl] at hm
  have := (FBar.loc_inj hm).1
  fin_cases c <;> simp [Mma.cBar, Fin.ext_iff] at this <;> simp [this]

/-- A commit to stage `st`'s O-full object is at site 9 or 10. -/
theorem ofull_site {g st : Nat} {d : Mma.D} {c : Fin 12} (hst : st < 2)
    (hm : (Mma.cSpec L g (Mma.bar L g (Mma.cBar L d c))).mbar = oFullBar L (ctaOf L g) st) :
    (st = 0 ∧ c = 9) ∨ (st = 1 ∧ c = 10) := by
  rw [show oFullBar L (ctaOf L g) st = FBar.loc L (ctaOf L g) (.oFull ⟨st, hst⟩) from rfl] at hm
  have := (FBar.loc_inj hm).1
  fin_cases c <;> simp [Mma.cBar, Fin.ext_iff] at this <;> simp [this]

/-- The S-full commits of stage `st` before a commit of the thread. -/
theorem commit_sCommits {g y : Nat} {d : Mma.D} {c : Fin 12} (st : Fin 2)
    (hJ : Mma.Counts L g d ((X.tr g).take y)) (hl : ElectLead L g ((X.tr g).take y))
    (hs : d.site = .commit c) :
    sCommits L X g st y =
      Mma.trips L * d.i + Mma.sA st (.commit c) + d.t * (Mma.Site.commit c).loop := by
  unfold sCommits
  rw [show sFullBar L (ctaOf L g) st = Mma.bar L g (.sFull st) from rfl, hJ.sFull hl st]
  unfold Mma.cnt
  rw [hs]
  ring

/-- **The field `CoverFacts.qk_sfull`.** -/
theorem CoverFacts_qk_sfull (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {y : EvId} {s : TcCommit.Spec} {st : Nat} (hc : X.Commit y s)
    (hst : st < 2) (hm : s.mbar = sFullBar L (ctaOf L y.1) st) :
    ∃ k < y.2, QkAt X y.1 st k ∧ sCommits L X y.1 st k = sCommits L X y.1 st y.2 ∧
      qkStep L X y.1 st k = 7 := by
  obtain ⟨g, y⟩ := y
  obtain ⟨pc, he⟩ := hc
  obtain ⟨d, c, hJ, hinv, hs, rfl, hl⟩ := commit_st hpre hX ht he
  have hM := commit_mmas hJ (hl.take y) hs
  have hS := commit_sCommits ⟨st, hst⟩ hJ (hl.take y) hs
  have htrip := hinv.trip
  unfold Mma.TripOk at htrip
  rw [hs] at htrip
  simp only at hS ⊢
  rw [Nat.mul_assoc] at hM
  rcases sfull_site hst hm with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    simp [Mma.region, Mma.mmaA, Mma.sA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
      Mma.Site.ord, Mma.elCOrd, Mma.blockPos] at htrip hM hS
  · obtain ⟨k, hk, hq, hc, h7⟩ := qk_block_done
      (g := g) (y := y) (b := 0) (i := d.i) (t := 0) hpre hX ht rfl
      (by simp [Mma.TripAt]) (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
    exact ⟨k, hk, hq, by simp [Mma.sv, Mma.mmaStage] at hc; omega, h7⟩
  · obtain ⟨k, hk, hq, hc, h7⟩ := qk_block_done
      (g := g) (y := y) (b := 3) (i := d.i) (t := d.t) hpre hX ht rfl
      (by simp [Mma.TripAt]; omega) (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
    exact ⟨k, hk, hq, by simp [Mma.sv, Mma.mmaStage] at hc; omega, h7⟩
  · obtain ⟨k, hk, hq, hc, h7⟩ := qk_block_done
      (g := g) (y := y) (b := 1) (i := d.i) (t := 0) hpre hX ht rfl
      (by simp [Mma.TripAt]) (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
    exact ⟨k, hk, hq, by simp [Mma.sv, Mma.mmaStage] at hc; omega, h7⟩
  · obtain ⟨k, hk, hq, hc, h7⟩ := qk_block_done
      (g := g) (y := y) (b := 5) (i := d.i) (t := d.t) hpre hX ht rfl
      (by simp [Mma.TripAt]; omega) (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
    exact ⟨k, hk, hq, by simp [Mma.sv, Mma.mmaStage] at hc; omega, h7⟩

/-- The O-full commits of stage `st` before a commit of the thread. -/
theorem commit_oFull {g y : Nat} {d : Mma.D} {c : Fin 12} (st : Fin 2)
    (hJ : Mma.Counts L g d ((X.tr g).take y)) (hl : ElectLead L g ((X.tr g).take y))
    (hs : d.site = .commit c) :
    oFullCommits L X g st y = d.i + Mma.ofA st (.commit c) := by
  unfold oFullCommits
  rw [show oFullBar L (ctaOf L g) st = Mma.bar L g (.oFull st) from rfl, hJ.oFull hl st]
  unfold Mma.cnt
  rw [hs]
  ring

/-- **The field `CoverFacts.pv_sfull`.** -/
theorem CoverFacts_pv_sfull (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {y : EvId} {s : TcCommit.Spec} {st : Nat} (hc : X.Commit y s)
    (hst : st < 2) (hm : s.mbar = sFullBar L (ctaOf L y.1) st)
    (h1 : 1 ≤ sCommits L X y.1 st y.2) :
    ∃ k < y.2, PvAt X y.1 st k ∧ pPolls L X y.1 st k = sCommits L X y.1 st y.2 ∧
      pvStep L X y.1 st k = 7 := by
  obtain ⟨g, y⟩ := y
  obtain ⟨pc, he⟩ := hc
  obtain ⟨d, c, hJ, hinv, hs, rfl, hl⟩ := commit_st hpre hX ht he
  have hn := trips_pos hpre
  have hM := commit_mmas hJ (hl.take y) hs
  have hS := commit_sCommits ⟨st, hst⟩ hJ (hl.take y) hs
  have htrip := hinv.trip
  unfold Mma.TripOk at htrip
  rw [hs] at htrip
  simp only at hS h1 ⊢
  rw [Nat.mul_assoc] at hM
  rcases sfull_site hst hm with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    simp [Mma.region, Mma.mmaA, Mma.sA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
      Mma.Site.ord,
      Mma.elCOrd, Mma.blockPos] at htrip hM hS <;> rw [hS] at h1 ⊢
  · -- the last V's PV block of stage 0 of the item before
    obtain ⟨i', hi'⟩ : ∃ i', d.i = i' + 1 := ⟨d.i - 1, by
      rcases Nat.eq_zero_or_pos d.i with h0 | h0
      · rw [h0] at h1; simp at h1
      · omega⟩
    have e1 : Mma.trips L * d.i = Mma.trips L * i' + Mma.trips L := by
      rw [hi', Nat.mul_add, Nat.mul_one]
    obtain ⟨k, hk, hq, hc, h7⟩ := pv_block_done
      (g := g) (y := y) (b := 6) (i := i') (t := Mma.trips L - 1)
      hpre hX ht rfl (by simp [Mma.TripAt]; omega)
      (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
    exact ⟨k, hk, hq, by simp [Mma.mmaStage] at hc; omega, h7⟩
  · obtain ⟨k, hk, hq, hc, h7⟩ := pv_block_done
      (g := g) (y := y) (b := 2) (i := d.i) (t := d.t) hpre hX ht rfl
      (by simp [Mma.TripAt]; omega) (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
    exact ⟨k, hk, hq, by simp [Mma.mmaStage] at hc; omega, h7⟩
  · obtain ⟨i', hi'⟩ : ∃ i', d.i = i' + 1 := ⟨d.i - 1, by
      rcases Nat.eq_zero_or_pos d.i with h0 | h0
      · rw [h0] at h1; simp at h1
      · omega⟩
    have e1 : Mma.trips L * d.i = Mma.trips L * i' + Mma.trips L := by
      rw [hi', Nat.mul_add, Nat.mul_one]
    obtain ⟨k, hk, hq, hc, h7⟩ := pv_block_done
      (g := g) (y := y) (b := 7) (i := i') (t := Mma.trips L - 1)
      hpre hX ht rfl (by simp [Mma.TripAt]; omega)
      (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
    exact ⟨k, hk, hq, by simp [Mma.mmaStage] at hc; omega, h7⟩
  · obtain ⟨k, hk, hq, hc, h7⟩ := pv_block_done
      (g := g) (y := y) (b := 4) (i := d.i) (t := d.t) hpre hX ht rfl
      (by simp [Mma.TripAt]; omega) (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
    exact ⟨k, hk, hq, by simp [Mma.mmaStage] at hc; omega, h7⟩

/-- **The field `CoverFacts.pv_ofull`.** -/
theorem CoverFacts_pv_ofull (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {y : EvId} {s : TcCommit.Spec} {st v : Nat}
    (hc : X.Commit y s) (hst : st < 2) (hm : s.mbar = oFullBar L (ctaOf L y.1) st) (hv1 : 1 ≤ v)
    (hv : v ≤ kvTiles L * (oFullCommits L X y.1 st y.2 + 1)) :
    ∃ k < y.2, PvAt X y.1 st k ∧ pPolls L X y.1 st k = v ∧ pvStep L X y.1 st k = 7 := by
  obtain ⟨g, y⟩ := y
  obtain ⟨pc, he⟩ := hc
  obtain ⟨d, c, hJ, hinv, hs, rfl, hl⟩ := commit_st hpre hX ht he
  have hn := trips_pos hpre
  have hM := commit_mmas hJ (hl.take y) hs
  have hO := commit_oFull ⟨st, hst⟩ hJ (hl.take y) hs
  have htrip := hinv.trip
  unfold Mma.TripOk at htrip
  rw [hs] at htrip
  simp only at hO hv ⊢
  rw [Nat.mul_assoc] at hM
  rw [show kvTiles L = Mma.trips L from rfl] at hv
  -- tile `v - 1`: item `a`, trip `u`
  obtain ⟨a, u, hu, hw⟩ : ∃ a u, u < Mma.trips L ∧ v - 1 = Mma.trips L * a + u :=
    ⟨(v - 1) / Mma.trips L, (v - 1) % Mma.trips L, Nat.mod_lt _ (by omega),
      (Nat.div_add_mod _ _).symm⟩
  rcases ofull_site hst hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Mma.region, Mma.mmaA, Mma.ofA, Mma.Site.after, Mma.Site.inTrip, Mma.Site.loop,
      Mma.Site.ord, Mma.elCOrd, Mma.blockPos] at htrip hM hO <;> rw [hO] at hv
  all_goals
    rw [Nat.mul_add, Nat.mul_one] at hv
    have hai : a ≤ d.i := by
      by_contra hlt
      have : Mma.trips L * (d.i + 1) ≤ Mma.trips L * a := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have hmul : Mma.trips L * a ≤ Mma.trips L * d.i := Nat.mul_le_mul_left _ hai
  · by_cases hl1 : u + 1 < Mma.trips L
    · obtain ⟨k, hk, hq, hc, h7⟩ := pv_block_done
        (g := g) (y := y) (b := 2) (i := a) (t := u) hpre hX ht rfl
        (by simp [Mma.TripAt]; omega) (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
      exact ⟨k, hk, hq, by simp [Mma.mmaStage] at hc; omega, h7⟩
    · obtain ⟨k, hk, hq, hc, h7⟩ := pv_block_done
        (g := g) (y := y) (b := 6) (i := a) (t := u) hpre hX ht rfl
        (by simp [Mma.TripAt]; omega) (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
      exact ⟨k, hk, hq, by simp [Mma.mmaStage] at hc; omega, h7⟩
  · by_cases hl1 : u + 1 < Mma.trips L
    · obtain ⟨k, hk, hq, hc, h7⟩ := pv_block_done
        (g := g) (y := y) (b := 4) (i := a) (t := u) hpre hX ht rfl
        (by simp [Mma.TripAt]; omega) (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
      exact ⟨k, hk, hq, by simp [Mma.mmaStage] at hc; omega, h7⟩
    · obtain ⟨k, hk, hq, hc, h7⟩ := pv_block_done
        (g := g) (y := y) (b := 7) (i := a) (t := u) hpre hX ht rfl
        (by simp [Mma.TripAt]; omega) (by rw [Nat.mul_assoc]; simp [Mma.blkNum]; omega)
      exact ⟨k, hk, hq, by simp [Mma.mmaStage] at hc; omega, h7⟩

/-- **The thread layer's facts for the coverage of the Tensor Memory loads.** -/
theorem coverFacts (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) : CoverFacts L X where
  qk_sfull := CoverFacts_qk_sfull hpre hX ht
  pv_sfull := CoverFacts_pv_sfull hpre hX ht
  pv_ofull := CoverFacts_pv_ofull hpre hX ht

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaDesc =====
/-! # The MMAs' descriptors

From the MMA of each site (`mma_origin`): a QK MMA (A in shared memory) reads K step `j` of the
Q stage of its block and of the K block of an even ring slot (the uses `0` and `2 + 2 t` of the
item are even, and the item's first use `2 n i` is even), a PV MMA (A in Tensor Memory) K step
`j` of the V block of an odd slot (use `1 + 2 t`); the instruction descriptors are the QK and PV
ones, both `kind::f16` with FP16 inputs and an FP32 accumulator, and the lane masks are zero. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem Mma.slotOf_mod (L : Launch) (i u : Nat) : (Mma.slotOf L i u).val % 2 = u % 2 := by
  simp only [Mma.slotOf, Mma.kvSlot, Mma.kvUse, Mma.kvBase]
  rw [Nat.mul_assoc]
  generalize Mma.trips L * i = m
  omega

variable (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat}
include hpre hX ht

/-- **The field `MmaSmemFacts.qk`.** -/
theorem MmaSmemFacts_qk (hi : X.MmaIssue i d s acc mask) (ha : s.aTmem = none) :
    ∃ (st : Fin 2) (sl : Fin 6) (j : Fin 8), sl.val % 2 = 0 ∧
      s.a = kMajorDesc (qStepStart L st j) ∧ s.b = kMajorDesc (kStepStart L sl j) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, -, -, -, -, -, -, -, rfl, -⟩ := mma_origin hpre hX ht hi
  cases hp : Mma.isPv b
  · refine ⟨Mma.mmaStage b, Mma.kSlot L dd b, j, ?_, ?_, ?_⟩
    · unfold Mma.kSlot
      split
      · rw [Mma.slotOf_mod]
      · rw [Mma.slotOf_mod]; omega
    · simp [Mma.mmaSpec, hp]
    · simp [Mma.mmaSpec, hp]
  · rw [Mma.mmaSpec_aTmem, hp] at ha
    cases ha

/-- **The field `MmaSmemFacts.pv`.** -/
theorem MmaSmemFacts_pv (hi : X.MmaIssue i d s acc mask) (ha : s.aTmem.isSome = true) :
    ∃ (sl : Fin 6) (j : Fin 8), sl.val % 2 = 1 ∧ s.b = mnMajorDesc (vStepStart L sl j) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, -, -, -, -, -, -, -, rfl, -⟩ := mma_origin hpre hX ht hi
  cases hp : Mma.isPv b
  · rw [Mma.mmaSpec_aTmem, hp] at ha
    cases ha
  · refine ⟨Mma.vSlot L dd, j, ?_, ?_⟩
    · unfold Mma.vSlot
      rw [Mma.slotOf_mod]
      omega
    · simp [Mma.mmaSpec, hp]

/-- **The field `TcMmaThreadFacts.mma_desc`.** -/
theorem TcMmaThreadFacts_mma_desc (hi : X.MmaIssue i d s acc mask) : mask = List.replicate 8 0 ∧
      (s.aTmem = none → decode .two false .f16 Mma.qkIdesc = some s.descriptor) ∧
      (s.aTmem.isSome = true → decode .two false .f16 Mma.pvIdesc = some s.descriptor) := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, -, -, -, -, -, -, -, rfl, -, rfl⟩ := mma_origin hpre hX ht hi
  refine ⟨rfl, fun ha => ?_, fun ha => ?_⟩ <;> rw [Mma.mmaSpec_aTmem] at ha <;>
    rw [Mma.mmaSpec_desc] <;> cases hp : Mma.isPv b <;> simp only [hp] at ha ⊢ <;>
    first
      | exact Mma.qkIdesc_decode
      | exact Mma.pvIdesc_decode
      | cases ha

/-- **The field `TcMmaThreadFacts.mma_collector`**: the kernel's MMAs keep no operand in a
collector buffer (their specification has the default collectors, `Mma.mmaSpec`). -/
theorem TcMmaThreadFacts_mma_collector (hi : X.MmaIssue i d s acc mask) :
    s.collector.a.reuses = false ∧ s.collector.b.reuses = false := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, -, -, -, -, -, -, -, rfl, -⟩ := mma_origin hpre hX ht hi
  unfold Mma.mmaSpec
  split <;> exact ⟨rfl, rfl⟩

/-- **The field `FloatFacts.mma_kind`.** -/
theorem FloatFacts_mma_kind (hi : X.MmaIssue i d s acc mask) :
    s.descriptor.kind = .f16 .f16 .f32 := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, -, -, -, -, -, -, -, rfl, -⟩ := mma_origin hpre hX ht hi
  rcases Mma.mmaSpec_descOk L g dd b j with h | h <;> rw [h] <;> rfl

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaFootprint =====
/-! # The shared bytes an MMA reads

A shared byte an MMA covers (`AsyncCovers … (.mmaRead isB idx)`) is a byte of its operand
footprint (`MmaFootprint`; the kernel has no `tcgen05.cp`), at a location `byteLoc` of the MMA's
operand specification (`mmaSpec`): A of a QK MMA is in the region of Q stage `mmaStage b`, B of
a QK MMA in the region of the K slot `kSlot`, B of a PV MMA in the region of the V slot
`vSlot`, in one CTA of the thread's pair (`mma_read_region`); a PV MMA reads no A byte in shared
memory. The box arithmetic is that of `Thread/MmaBox` (`qk_a_byteLoc`, `qk_b_byteLoc`,
`pv_b_byteLoc`, `box_inRegion`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The full barrier whose region operand `isB` of MMA block `b` reads: the Q stage of its block
(A), the K slot of a QK block or the V slot of a PV block (B). -/
@[expose] def Mma.readBar (L : Launch) (d : Mma.D) (b : Fin 8) (isB : Bool) : FBar :=
  if isB then (if Mma.isPv b then .kvFull (Mma.vSlot L d) else .kvFull (Mma.kSlot L d b))
  else .qFull (Mma.mmaStage b)

theorem mmaSpec_qkDesc {L : Launch} {g : Nat} {d : Mma.D} {b j : Fin 8}
    (hp : Mma.isPv b = false) : (Mma.mmaSpec L g d b j).descriptor = SmemElements.qkDesc := by
  rw [Mma.mmaSpec_desc, hp]; rfl

theorem mmaSpec_pvDesc {L : Launch} {g : Nat} {d : Mma.D} {b j : Fin 8}
    (hp : Mma.isPv b = true) : (Mma.mmaSpec L g d b j).descriptor = SmemElements.pvDesc := by
  rw [Mma.mmaSpec_desc, hp]; rfl

/-- **The region of a byte an MMA reads**: the region of the Q stage or KV slot of its block's
descriptor, in one CTA of the thread's pair. -/
theorem mma_read_region (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {g k : Nat} {isB : Bool} {idx : Nat} {l : Loc}
    (hc : AsyncCovers X (g, k) (.mmaRead isB idx) l) :
    ∃ d b j, MmaSt L X g k d b j ∧ (isB = false → Mma.isPv b = false) ∧
      (l.cta = Mma.pairLo L g ∨ l.cta = Mma.pairLo L g + 1) ∧
      InRegion L l.cta (Mma.readBar L d b isB) l := by
  obtain ⟨a, w, ⟨-, hsz, hfp⟩, hcov⟩ := hc
  have hl := Rings.covers_one hcov hsz
  subst hl
  rcases hfp with ⟨dd, s, acc, mask, hi, hbl⟩ | ⟨a', src, cta, hci, -⟩
  · obtain ⟨d, b, j, h, -, rfl, -, -⟩ := mmaSt_of hpre hX ht hi
    have hlt := OperandSpec.byteLoc_index_lt hbl
    have hidx : idx = 32 * (idx / 32) + 2 * (idx / 2 % 16) + idx % 2 := by omega
    have hz : idx % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : idx / 2 % 16 < 16 := Nat.mod_lt _ (by decide)
    have hj := j.isLt
    have hlo := Mma.mmaSpec_lowCta L g d b j
    have hhi := Mma.mmaSpec_highCta L g d b j
    refine ⟨d, b, j, h, ?_⟩
    cases hp : Mma.isPv b
    · have hD := mmaSpec_qkDesc (L := L) (g := g) (d := d) (j := j) hp
      have haT : (Mma.mmaSpec L g d b j).aTmem = none := by rw [Mma.mmaSpec_aTmem, hp]; rfl
      have hsa : (Mma.mmaSpec L g d b j).a = kMajorDesc (qStepStart L (Mma.mmaStage b) j) := by
        simp [Mma.mmaSpec, hp]
      have hsb : (Mma.mmaSpec L g d b j).b = kMajorDesc (kStepStart L (Mma.kSlot L d b) j) := by
        simp [Mma.mmaSpec, hp]
      have hs : (Mma.kSlot L d b).val % 2 = 0 := by
        unfold Mma.kSlot
        split
        · rw [Mma.slotOf_mod]
        · rw [Mma.slotOf_mod]; omega
      refine ⟨fun _ => rfl, ?_⟩
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbl hlt
        simp [Operand.rows, hD, SmemElements.qkDesc, Operand.extent, Kind.k, Kind.width] at hlt
        rw [SmemElements.qStepStart_eq] at hsa
        rw [hidx, show idx / 32 = 128 * (idx / 32 / 128) + idx / 32 % 128 by omega,
          SmemElements.qk_a_byteLoc hD haT hsa
            (SmemElements.boxBase_mod hpre (b := .qFull (Mma.mmaStage b)) rfl _) (by omega)
            (by omega) hk hz] at hbl
        rw [← Option.some.inj hbl]
        refine ⟨by split <;> simp [hlo, hhi], ?_⟩
        simp only [Mma.readBar, Bool.false_eq_true, ↓reduceIte]
        exact SmemElements.box_inRegion rfl (by simp only [FBar.copies]; omega) (by omega)
          (by simp only [FBar.copyBytes]; omega) hz
      · simp only [↓reduceIte] at hbl hlt
        simp [Operand.rows, hD, SmemElements.qkDesc, Operand.extent, Kind.k, Kind.width] at hlt
        rw [SmemElements.kStepStart_eq hs] at hsb
        rw [hidx, show idx / 32 = 64 * (idx / 32 / 64) + idx / 32 % 64 by omega,
          SmemElements.qk_b_byteLoc hD hsb
            (SmemElements.boxBase_mod hpre (b := .kvFull (Mma.kSlot L d b)) rfl _) (by omega)
            (by omega) hk hz] at hbl
        rw [← Option.some.inj hbl]
        refine ⟨by split <;> simp [hlo, hhi], ?_⟩
        simp only [Mma.readBar, hp, ↓reduceIte, Bool.false_eq_true]
        exact SmemElements.box_inRegion rfl (by simp only [FBar.copies, hs, ↓reduceIte]; omega)
          (by omega) (by simp only [FBar.copyBytes, hs, ↓reduceIte]; omega) hz
    · have hD := mmaSpec_pvDesc (L := L) (g := g) (d := d) (j := j) hp
      have haT' : (Mma.mmaSpec L g d b j).aTmem.isSome = true := by
        rw [Mma.mmaSpec_aTmem, hp]; rfl
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbl
        rw [byteLoc_a_tmem haT'] at hbl
        cases hbl
      · have hsb : (Mma.mmaSpec L g d b j).b = mnMajorDesc (vStepStart L (Mma.vSlot L d) j) := by
          simp [Mma.mmaSpec, hp]
        have hs' : ¬ (Mma.vSlot L d).val % 2 = 0 := by
          unfold Mma.vSlot; rw [Mma.slotOf_mod]; omega
        refine ⟨(fun h => nomatch h), ?_⟩
        simp only [↓reduceIte] at hbl hlt
        simp [Operand.rows, hD, SmemElements.pvDesc, Operand.extent, Kind.k, Kind.width] at hlt
        rw [SmemElements.vStepStart_eq] at hsb
        rw [hidx, show idx / 32 = 64 * (idx / 32 / 64) + idx / 32 % 64 by omega,
          SmemElements.pv_b_byteLoc hD hsb
            (SmemElements.boxBase_mod hpre (b := .kvFull (Mma.vSlot L d)) rfl _) (by omega)
            (by omega) hk hz] at hbl
        rw [← Option.some.inj hbl]
        refine ⟨by split <;> simp [hlo, hhi], ?_⟩
        simp only [Mma.readBar, hp, ↓reduceIte]
        exact SmemElements.box_inRegion (jb := 0) rfl
          (by simp only [FBar.copies, hs', ↓reduceIte]; omega) (by omega)
          (by simp only [FBar.copyBytes, hs', ↓reduceIte]; omega) hz
  · exact (ScoreFacts_no_cp hX _ _ hci).elim

end
end PTX.Kernels.FlashAttn4Fwd.Proof

-- ===== from FactsMmaUses =====
/-! # The ring uses the MMAs read

An MMA of block `b`, trip `t` and item `i` reads the KV ring use `2 n i + u` of its block (`u` =
0 for the first K's blocks, `2 + 2 t` for the loop's K blocks, `1 + 2 t` for the V blocks), in slot
`(2 n i + u) % 6`. Before it the thread released `2 n i + rv b t` ring uses (`Counts.kvEmpty`),
which is `2 u'` or `2 u' - 1` for a QK MMA of score tile `u'` and `2 u' + 1` for a PV MMA of tile
`u'`: so its commits to its slot's empty barrier count the slot's earlier uses. Before a QK MMA
it committed once per earlier item to each Q stage's empty barrier (`Counts.qEmpty`). With
`n = kvBlocks P` (`kvBlocks_eq`) these are the fields of `MmaUseFacts`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX PTX.Proof PTX.PCC TcMma PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

namespace Mma

/-- KV-empty commits (released ring uses) before MMA block `b` of the item (beyond `2 n i`). -/
@[expose] def rv : Fin 8 → Nat → Nat
  | 0, _ => 0
  | 1, _ => 0
  | 5, t => 2 + 2 * t
  | _, t => 1 + 2 * t

theorem relA_eq (b j : Fin 8) (t : Nat) :
    relA (.mma b j) + 2 * (t * (Site.mma b j).loop) = rv b t := by
  fin_cases b <;> fin_cases j <;>
    simp [relA, rv, Site.after, Site.inTrip, Site.loop, Site.ord, mmaOrd, isPv]

theorem qeA_qk (k : Fin 2) {b : Fin 8} (hp : isPv b = false) (j : Fin 8) :
    qeA k (.mma b j) = 0 := by
  fin_cases k <;> fin_cases b <;> simp [isPv] at hp <;> fin_cases j <;>
    simp [qeA, Site.after, Site.ord, mmaOrd, isPv]

end Mma

namespace MmaSt

variable {g k : Nat} {d : Mma.D} {b j : Fin 8}

/-- The KV-empty commits of slot `s` before it. -/
theorem kvEmpty (h : MmaSt L X g k d b j) (s : Fin 6) :
    ringCommits L X g (.kvEmpty s) k =
      Mma.slots (2 * (Mma.trips L * d.i) + Mma.rv b d.t) s := by
  unfold ringCommits
  rw [show (FBar.kvEmpty s).loc L (ctaOf L g) = Mma.bar L g (.kvEmpty s) from rfl,
    h.counts.kvEmpty h.leadTake s]
  unfold Mma.cnt
  rw [h.site, Nat.add_assoc, Mma.relA_eq]
  ring_nf

/-- The Q-empty commits of stage `st` before a QK MMA. -/
theorem qEmpty (h : MmaSt L X g k d b j) (hp : Mma.isPv b = false) (st : Fin 2) :
    ringCommits L X g (.qEmpty st) k = d.i := by
  unfold ringCommits
  rw [show (FBar.qEmpty st).loc L (ctaOf L g) = Mma.bar L g (.qEmpty st) from rfl,
    h.counts.qEmpty h.leadTake st]
  unfold Mma.cnt
  rw [h.site, Mma.qeA_qk st hp]
  ring

end MmaSt

/-- **The field `MmaUseFacts.qk`.** -/
theorem MmaUseFacts_qk (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {cell : Cell} {st : Nat} (hst : st < 2) (hi : X.MmaIssue i d s acc mask)
    (hc : X.MmaCell i cell) (hS : InS st cell) :
    ∃ sl : Fin 6, sl.val % 2 = 0 ∧
      s.a = kMajorDesc (qStepStart L ⟨st, hst⟩ (qkStep L X i.1 st i.2)) ∧
      s.b = kMajorDesc (kStepStart L sl (qkStep L X i.1 st i.2)) ∧
      ringCommits L X i.1 (.qEmpty ⟨st, hst⟩) i.2 = sCommits L X i.1 st i.2 / kvBlocks P ∧
      6 * ringCommits L X i.1 (.kvEmpty sl) i.2 + sl.val = 2 * sCommits L X i.1 st i.2 := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, h, -, rfl, -, -⟩ := mmaSt_of hpre hX ht hi
  obtain ⟨hp, rfl⟩ := (h.inS_iff hst).mp ⟨cell, hc, hS⟩
  have hfin : (⟨(Mma.mmaStage b).val, hst⟩ : Fin 2) = Mma.mmaStage b := Fin.ext rfl
  rw [hfin, qkStep_eq hpre hX ht h hp, h.qEmpty hp, h.sCommits, kvBlocks_eq hpre]
  have hn := trips_pos hpre
  have hsv := Mma.sv_own_lt hp h.tripAt hn
  refine ⟨Mma.kSlot L dd b, ?_, by simp [Mma.mmaSpec, hp], by simp [Mma.mmaSpec, hp], ?_, ?_⟩
  · unfold Mma.kSlot
    split
    · rw [Mma.slotOf_mod]
    · rw [Mma.slotOf_mod]; omega
  · rw [show Mma.trips L * dd.i + Mma.sv (Mma.mmaStage b) b dd.t =
      Mma.sv (Mma.mmaStage b) b dd.t + Mma.trips L * dd.i by ring,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hsv, Nat.zero_add]
  · rw [h.kvEmpty]
    have htrip := h.tripAt
    unfold Mma.TripAt at htrip
    have hsl : (Mma.kSlot L dd b).val =
        (2 * (Mma.trips L * dd.i) + if b.val < 2 then 0 else 2 + 2 * dd.t) % 6 := by
      unfold Mma.kSlot
      split <;> simp [Mma.slotOf, Mma.kvSlot, Mma.kvUse, Mma.kvBase, Nat.mul_assoc, *]
    unfold Mma.slots
    rw [hsl]
    generalize Mma.trips L * dd.i = m
    fin_cases b <;> simp [Mma.isPv] at hp <;> simp [Mma.rv, Mma.sv, Mma.mmaStage] at htrip ⊢ <;>
      omega

/-- **The field `MmaUseFacts.pv`.** -/
theorem MmaUseFacts_pv (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {cell : Cell} {st : Nat} (_hst : st < 2) (hi : X.MmaIssue i d s acc mask)
    (hc : X.MmaCell i cell) (hO : InO st cell) :
    ∃ sl : Fin 6, sl.val % 2 = 1 ∧
      s.b = mnMajorDesc (vStepStart L sl (pvStep L X i.1 st i.2)) ∧
      6 * ringCommits L X i.1 (.kvEmpty sl) i.2 + sl.val =
        2 * (pPolls L X i.1 st i.2 - 1) + 1 := by
  obtain ⟨g, k⟩ := i
  obtain ⟨dd, b, j, h, -, rfl, -, -⟩ := mmaSt_of hpre hX ht hi
  obtain ⟨hp, rfl⟩ := h.inO_iff.mp ⟨cell, hc, hO⟩
  rw [pvStep_eq hpre hX ht h hp, h.pPolls, Mma.pv_own hp]
  refine ⟨Mma.vSlot L dd, ?_, by simp [Mma.mmaSpec, hp], ?_⟩
  · unfold Mma.vSlot
    rw [Mma.slotOf_mod]
    omega
  · rw [h.kvEmpty]
    have htrip := h.tripAt
    unfold Mma.TripAt at htrip
    have hsl : (Mma.vSlot L dd).val = (2 * (Mma.trips L * dd.i) + (1 + 2 * dd.t)) % 6 := by
      simp [Mma.vSlot, Mma.slotOf, Mma.kvSlot, Mma.kvUse, Mma.kvBase, Nat.mul_assoc]
    unfold Mma.slots
    rw [hsl]
    generalize Mma.trips L * dd.i = m
    fin_cases b <;> simp [Mma.isPv] at hp <;> simp [Mma.rv] at htrip ⊢ <;> omega

/-- **The thread layer's facts of the MMAs' shared-memory descriptors.** -/
theorem mmaSmemFacts (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) : MmaSmemFacts L X where
  qk := MmaSmemFacts_qk hpre hX ht
  pv := MmaSmemFacts_pv hpre hX ht

/-- **The thread layer's facts of the MMAs' K steps.** -/
theorem mmaStepFacts (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) : MmaStepFacts P L X where
  qk_step := MmaStepFacts_qk_step hpre hX ht
  pv_step := MmaStepFacts_pv_step hpre hX ht
  pv_next := MmaStepFacts_pv_next hpre hX ht
  pv_a := MmaStepFacts_pv_a hpre hX ht

/-- **The thread layer's facts of the ring uses the MMAs read.** -/
theorem mmaUseFacts (hpre : Pre P L mem0) (hX : Consistent L kernel asms mem0 X)
    (ht : V5.Frame.Tracked (code L) X) : MmaUseFacts P L X where
  qk := MmaUseFacts_qk hpre hX ht
  pv := MmaUseFacts_pv hpre hX ht

end
end PTX.Kernels.FlashAttn4Fwd.Proof
