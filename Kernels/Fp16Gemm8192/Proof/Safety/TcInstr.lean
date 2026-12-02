-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Protocol.Region
public import Lemmas.Hw.Tcgen05.MmaReadSources
public import Lemmas.Hw.Tensor.TensorReadSources
public import Lemmas.Hw.Tcgen05.MmaOperandObservations
public import Lemmas.Hw.Tensor.TensorAddress
import Kernels.Fp16Gemm8192.Proof.Safety.Tmem
import Kernels.Fp16Gemm8192.Proof.Safety.Memory
import Kernels.Fp16Gemm8192.Proof.Support
import Lemmas.V5.Cert.StaticTc
import Lemmas.Hw.Tcgen05.TcMmaResultLayout

public section

section
/-! # The MMAs' operand elements are FP16 values, from the interface

The two bytes of an MMA operand element are the two bytes of element `(x, y)` of one tensor
load's box, each read from that load's write (`OperandCopies`, `mma_read_of_tensor_write`). A
tensor load reads the `A` or the `B` map (`ThreadFacts.tensor_issue`, `Memory.operand_base`)
inside its box (`ThreadFacts.tensor_bounds`): element `(x, y)` is the matrix element at the
box's origin plus `(x, y)` (`copy_readLoc`). No write reaches the input matrices
(`Memory.global_access`), so the load copies their initial bytes: the two bytes of one FP16
value (`Pre.inputA`, `Pre.inputB`, `copy_element`). So every operand element of an MMA that read
its operands is an FP16 value (`operand_elements`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain TcMma TensorDescriptor

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The slot of element `(x, y)`, byte `z` of an operand map's box. -/
@[expose] def boxSlot (b : Nat) (cls : AllocationClass) {x y z : Nat} (hx : x < 64) (hy : y < 128)
    (hz : z < 2) : TensorTransfer.Slot (Fp16Gemm8192.mapA b cls) :=
  ⟨⟨x, by simpa [Fp16Gemm8192.mapA, encodeTiled, TensorTile.count, TensorTile.step] using hx⟩,
    ⟨y, by simpa [Fp16Gemm8192.mapA, encodeTiled, TensorTile.rows, TensorTile.rowsOf,
      TensorTile.count, TensorTile.step] using hy⟩,
    ⟨z, by simpa [Fp16Gemm8192.mapA, encodeTiled, Format.bytes] using hz⟩⟩

/-- A tensor load through an operand map writes only the elements `(x, y)` of its box. -/
theorem copy_slot {b : Nat} {cls : AllocationClass} {origin : Fin 2 → Int} {cta st : Nat}
    {mb : Loc} {ca : Bool} {grp : CtaGroup} {x y z : Nat} {o : TensorCopy.Observation}
    (hs : o.spec = stageCopy (Fp16Gemm8192.mapA b cls) origin cta st mb ca grp) {v : Byte}
    (hw : TensorCopy.writeByte o x y z = some v) : x < 64 ∧ y < 128 ∧ z < 2 := by
  obtain ⟨spec, eff⟩ := o
  simp only at hs
  subst hs
  obtain ⟨slot, hsl, -⟩ := Option.bind_eq_some_iff.mp hw
  unfold TensorTransfer.slotAt at hsl
  split_ifs at hsl with h1 h2 h3
  simp only [stageCopy, Fp16Gemm8192.mapA, encodeTiled, TensorTile.count, TensorTile.step,
    TensorTile.rows, TensorTile.rowsOf, Format.bytes] at h1 h2 h3
  exact ⟨by simpa using h1, by simpa using h2, h3⟩

/-- A tensor load through an operand map reads, at element `(x, y)` of its box inside the map,
the matrix element at the box's origin plus `(x, y)`. -/
theorem copy_readLoc {b : Nat} {cls : AllocationClass} {origin : Fin 2 → Int} {x y z : Nat}
    (hno : ¬ TensorHasOob (Fp16Gemm8192.mapA b cls) origin none) (hx : x < 64) (hy : y < 128)
    (hz : z < 2) :
    ∃ row col : Nat, row < 8192 ∧ col < 8192 ∧ (row : Int) = origin 1 + y ∧
      (col : Int) = origin 0 + x ∧ ∀ cta st mb ca grp,
      TensorCopy.readLoc (stageCopy (Fp16Gemm8192.mapA b cls) origin cta st mb ca grp) x y z =
        some ((elementLoc b row col).at z) := by
  have hslot : TensorTransfer.slotAt (Fp16Gemm8192.mapA b cls) x y z =
      some (boxSlot b cls hx hy hz) := by
    simp [TensorTransfer.slotAt, boxSlot, Fp16Gemm8192.mapA, encodeTiled, TensorTile.count,
      TensorTile.step, TensorTile.rows, TensorTile.rowsOf, Format.bytes, hx, hy, hz]
  have hin := not_exists.mp hno (boxSlot b cls hx hy hz)
  rw [not_not] at hin
  have h0 := hin 0
  have h1 := hin (Fin.succ 0)
  simp only [TensorTransfer.coord, TensorTransfer.index, TensorTile.coord, TensorTile.indexOf,
    geometry, Fp16Gemm8192.mapA, encodeTiled, boxSlot, Fin.cases_succ, Fin.cases_zero] at h0 h1
  simp [TensorTile.step, TensorTile.unflatten] at h0 h1
  refine ⟨(origin 1 + y).toNat, (origin 0 + x).toNat, by omega, by omega, by omega, by omega,
    fun cta st mb ca grp => ?_⟩
  have hga : (stageCopy (Fp16Gemm8192.mapA b cls) origin cta st mb ca grp).globalAddress
      (boxSlot b cls hx hy hz) =
      some (b + 2 * (8192 * (origin 1 + y).toNat + (origin 0 + x).toNat) + z) := by
    change TensorAddress.lookup (geometry (Fp16Gemm8192.mapA b cls))
      (TensorTransfer.coord (Fp16Gemm8192.mapA b cls) origin none (boxSlot b cls hx hy hz)) z = _
    rw [TensorAddress.lookup_some_iff]
    refine ⟨hin, by simpa [Fp16Gemm8192.mapA, encodeTiled, geometry, Format.bytes] using hz, ?_⟩
    simp only [TensorAddress.byteAddress, Fin.sum_univ_succ, Fin.sum_univ_zero, geometry,
      Fp16Gemm8192.mapA, encodeTiled, TensorTransfer.coord, TensorTransfer.index,
      TensorTile.coord, TensorTile.indexOf, boxSlot, Fin.cases_succ, Fin.cases_zero, Format.bytes]
    simp [TensorTile.step, TensorTile.unflatten]
    omega
  rw [TensorCopy.readLoc_source]
  refine Option.bind_eq_some_iff.mpr ⟨boxSlot b cls hx hy hz, hslot, ?_⟩
  unfold TensorCopy.source
  erw [hga]
  simp only [elementLoc, Loc.at]

/-- **A tensor load copies FP16 elements.** The two bytes a tensor load writes at element
`(x, y)` of its box are the two bytes of one FP16 value. -/
theorem copy_element (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {copy : EvId} {o : TensorCopy.Observation} {x y : Nat}
    (hobs : X.tensor copy = some o) (hw : ∀ z, z < 2 → ∃ v, TensorCopy.writeByte o x y z = some v) :
    ∃ val : ℝ, ∀ z, z < 2 →
      TensorCopy.writeByte o x y z = some ((Value.float .f16 val).byteAt z) := by
  obtain ⟨addr, hTI⟩ := (hX.tensor copy o hobs).1
  obtain ⟨pc, hget⟩ := hTI
  have hg := V5.Frame.lt_of_get hX hget
  obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget nofun
  obtain ⟨lw, bw, jw, -, -, -, ⟨base, cls, origin, hsp, hmap, hpar⟩, -⟩ :=
    ht.tensor_issue hg hget hσ rfl
  have hno := ht.tensor_bounds hg hget hσ rfl
  rw [hsp] at hno
  obtain ⟨v0, hv0⟩ := hw 0 (by decide)
  obtain ⟨hx, hy, -⟩ := copy_slot hsp hv0
  obtain ⟨row, col, hr, hc, hre, hce, -⟩ := copy_readLoc (z := 0) hno hx hy (by decide)
  -- no write reaches an input matrix byte
  have hn : ∀ z, z < 2 → base = P.aBase ∨ base = P.bBase →
      ∀ w dst bytes, X.MemWrites w dst bytes → ¬ dst.Covers ((elementLoc base row col).at z) := by
    intro z hz hb w dst bytes hwr hcov
    have hint := Execution.MemWrites.intent hwr
    rcases Memory.global_access hpre hX ht hint hcov (by simp [elementLoc, Loc.at]) with
      ⟨h, -⟩ | ⟨-, ⟨-, -, h1, h2⟩, -⟩
    · cases h
    · have hdA := hpre.outputDisjointA
      have hdB := hpre.outputDisjointB
      simp only [elementLoc, Loc.at, matrixBytes] at h1 h2 hdA hdB
      rcases hb with rfl | rfl <;> omega
  -- byte `z` of the element is its initial byte
  have hbyte : ∀ z, z < 2 → ∀ v value, TensorCopy.writeByte o x y z = some v →
      mem0 ((elementLoc base row col).at z) = some (some value) →
      base = P.aBase ∨ base = P.bBase → v = value := by
    intro z hz v value hv hm hb
    obtain ⟨row', col', -, -, hre', hce', hrl⟩ := copy_readLoc hno hx hy hz
    obtain rfl : row' = row := by omega
    obtain rfl : col' = col := by omega
    exact tensor_writeByte_of_initial hX hobs ⟨pc, hget⟩ (by rw [hsp]; exact hrl _ _ _ _ _) hv hm
      (hn z hz hb)
  rcases Memory.operand_base hpre hmap hpar with rfl | rfl
  · refine ⟨P.a row col, fun z hz => ?_⟩
    obtain ⟨v, hv⟩ := hw z hz
    rw [hv, hbyte z hz v _ hv (hpre.inputA row hr col hc z hz) (.inl rfl)]
  · refine ⟨P.b row col, fun z hz => ?_⟩
    obtain ⟨v, hv⟩ := hw z hz
    rw [hv, hbyte z hz v _ hv (hpre.inputB row hr col hc z hz) (.inr rfl)]

/-- Two consecutive entries of a list are its two entries from the first. -/
theorem take_two {α : Type} {bs : List α} {n : Nat} {a b : α} (ha : bs[n]? = some a)
    (hb : bs[n + 1]? = some b) : (bs.drop n).take 2 = [a, b] := by
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i 2 with hi | hi
  · interval_cases i <;> simp [List.getElem?_drop, ha, hb]
  · simp [show ¬ i < 2 by omega]

/-- **An MMA's operand elements are FP16 values.** Each element of either operand of an MMA that
read its operands is an FP16 value. -/
theorem operand_elements (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hoc : OperandCopies L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} {ops : AsyncCopy.MmaOperands} (hi : X.MmaIssue i d s acc mask)
    (hops : X.async.mmaOperands i = some ops) (isB : Bool) {row k : Nat} (hrow : row < 256)
    (hk : k < 16) :
    ∃ val, Assumption.idealMmaElement (.f16 .f16 .f32) (if isB then .b else .a)
      (if isB then ops.b else ops.a) row k = .ok val := by
  obtain ⟨copy, o, x, y, hobs, hz⟩ := hoc i d s acc mask hi isB (row * 16 + k) (by omega)
  obtain ⟨val, hval⟩ := copy_element hpre hX ht hobs fun z hz' => (hz z hz').choose_spec.2.2.1
  have hb : ∀ z, z < 2 → (if isB then ops.b else ops.a)[2 * (row * 16 + k) + z]? =
      some (some ((Value.float .f16 val).byteAt z)) := by
    intro z hz'
    obtain ⟨l, hbl, hwl, -, hvis, hord⟩ := hz z hz'
    obtain ⟨observed, hr, hget⟩ := hX.tma.2.1.mma_read_exists hi hops hbl
    obtain ⟨addr, hTI⟩ := (hX.tensor copy o hobs).1
    rw [hget, mma_read_of_tensor_write hX hr hobs hTI hwl (hval z hz') hvis hord]
  have hl := take_two (hb 0 (by decide)) (hb 1 (by decide))
  simp only [Nat.add_zero] at hl
  have he : Assumption.idealMmaElement (.f16 .f16 .f32) .a (if isB then ops.b else ops.a) row k =
      .ok val :=
    idealMmaElement_of_bytes (by rw [hl]; simp [Value.toBytes, Value.bytes, FloatFmt.bytes,
      List.range_succ])
  refine ⟨val, ?_⟩
  cases isB
  · exact he
  · exact he

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The element a loader's load copies

A loader's load of part `j` reads the A map for an A part and the B map for the B part
(`ThreadFacts.loader_block`); its box lies inside the map (`ThreadFacts.tensor_bounds`), so element
`(x, y)` of the box is the matrix element at the box's origin plus `(x, y)` (`copy_readLoc`), which
no write reaches, so the load copies its launch bytes (`copy_value`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain TcMma TensorDescriptor

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A load copies its element's bytes.** Byte `z` a loader's load of part `j` writes at element
`(x, y)` of its box is byte `z` of the FP16 element of `A` (an A part) or `B` at the box's origin
plus `(x, y)`. -/
theorem copy_value (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {gw kw pcw alw : Nat} {o : TensorCopy.Observation} {lw : Loader.D}
    {bw : Fin 8} {jw : Fin 3} {x y z : Nat} {v : Byte} (hobs : X.tensor (gw, kw) = some o)
    (hget : X.get (gw, kw) = some ⟨pcw, .tensorIssue alw o.spec⟩)
    (hσ : V5.Frame.stateAt (code L) X gw kw = some (some (.inr (.loader lw))))
    (hs : lw.site = .load bw jw)
    (hz : z < 2) (hw : TensorCopy.writeByte o x y z = some v) :
    v = (Value.float .f16 ((if jw.val < 2 then P.a else P.b) ((o.spec.origin 1).toNat + y)
      ((o.spec.origin 0).toNat + x))).byteAt z := by
  have hg := V5.Frame.lt_of_get hX hget
  obtain ⟨l', b', j', hd', hs', -, ⟨base, cls, origin, hsp, hmap, -⟩, -, -⟩ :=
    ht.tensor_issue hg hget hσ rfl
  simp only [Sum.inr.injEq, Prologue.Role.loader.injEq] at hd'
  subst hd'
  rw [hs] at hs'
  simp only [Loader.Site.load.injEq] at hs'
  obtain ⟨rfl, rfl⟩ := hs'
  obtain ⟨-, -, -, -, -, -, -, horig, hpar⟩ := ht.loader_block hg hget hσ hs
  -- the matrix the load reads
  have hbase : base = if jw.val < 2 then P.aBase else P.bBase := by
    split_ifs at hpar ⊢ with hj
    · rw [hpre.paramA] at hpar
      obtain rfl : P.aMap = alw := (Prod.mk.inj (Option.some.inj hpar)).2
      rw [hpre.mapA] at hmap
      have h := congrArg (fun s : Σ n, Descriptor n => s.2.base) (Option.some.inj hmap)
      simpa [Fp16Gemm8192.mapA, encodeTiled] using h.symm
    · rw [hpre.paramB] at hpar
      obtain rfl : P.bMap = alw := (Prod.mk.inj (Option.some.inj hpar)).2
      rw [hpre.mapB] at hmap
      have h := congrArg (fun s : Σ n, Descriptor n => s.2.base) (Option.some.inj hmap)
      simpa [Fp16Gemm8192.mapA, Fp16Gemm8192.mapB, encodeTiled] using h.symm
  have hno := ht.tensor_bounds hg hget hσ rfl
  -- the origin is the loader's, nonnegative
  obtain ⟨n0, hn0⟩ : ∃ n0 : Nat, o.spec.origin 0 = n0 := by
    have h := horig 0
    simp only [Fin.val_zero, ↓reduceIte] at h
    exact ⟨_, h⟩
  obtain ⟨n1, hn1⟩ : ∃ n1 : Nat, o.spec.origin 1 = n1 := by
    have hout : o.spec.outer = 1 := by rw [hsp]; rfl
    have h := horig 1
    have h1 : (1 : Fin (o.spec.outer + 1)).val = 1 := by simp [hout]
    simp only [h1, one_ne_zero, ↓reduceIte] at h
    exact ⟨_, h⟩
  obtain ⟨addr, hTI⟩ := (hX.tensor (gw, kw) o hobs).1
  obtain ⟨⟨⟨outer, desc, org, sb, rows⟩, mbar, ca, grp⟩, eff⟩ := o
  simp only [stageCopy] at hsp
  cases hsp
  simp only at hno hn0 hn1 hw hTI hobs ⊢
  obtain ⟨hx, hy, -⟩ :=
    copy_slot (o := ⟨stageCopy (Fp16Gemm8192.mapA base cls) origin _ _ _ _ _, eff⟩)
    rfl hw
  obtain ⟨row, col, hr, hc, hre, hce, hrl⟩ := copy_readLoc (z := z) hno hx hy hz
  have hrow : (origin 1).toNat + y = row := by
    rw [hn1] at hre ⊢; simp only [Int.toNat_natCast]; omega
  have hcol : (origin 0).toNat + x = col := by
    rw [hn0] at hce ⊢; simp only [Int.toNat_natCast]; omega
  rw [hrow, hcol]
  -- no write reaches an input matrix byte
  have hn : ∀ w dst bytes, X.MemWrites w dst bytes →
    ¬ dst.Covers ((elementLoc base row col).at z) := by
    intro w dst bytes hwr hcov
    have hint := Execution.MemWrites.intent hwr
    rcases Memory.global_access hpre hX ht hint hcov (by simp [elementLoc, Loc.at]) with
      ⟨h, -⟩ | ⟨-, ⟨-, -, h1, h2⟩, -⟩
    · cases h
    · have hdA := hpre.outputDisjointA
      have hdB := hpre.outputDisjointB
      simp only [elementLoc, Loc.at, matrixBytes] at h1 h2 hdA hdB
      split_ifs at hbase <;> subst hbase <;> omega
  have hrl' := hrl (gw / L.block)
    (L.sharedBase + InputRing.stageOff (InputRing.slotOf bw).val jw.val)
    mbar true .two
  split_ifs at hbase ⊢ with hj
  · subst hbase
    exact tensor_writeByte_of_initial hX hobs hTI hrl' hw (hpre.inputA row hr col hc z hz) hn
  · subst hbase
    exact tensor_writeByte_of_initial hX hobs hTI hrl' hw (hpre.inputB row hr col hc z hz) hn

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The MMAs' issue shape and operands, from the interface

An MMA of the kernel is issued by warp 8 or 9 of a leader CTA, of the instruction descriptor
`InputRing.mmaDescriptor` (`kind::f16`, `cta_group::2`, M = N = 256), of the shared descriptors
of its K step's stage tiles, unmasked, at column `256 * (w % 2)` of its CTA pair
(`Safety.mma_source`): a valid shape, encoded descriptors and a CTA pair the launch places. Every
operand byte has a shared location (`OperandCopies`), and A is read from shared memory, so no
Tensor Memory A source is needed (`completed_a_sources`). The kernel issues no `tcgen05.cp`
(`copy_safe`) and its MMAs reuse no collector buffer (`collector_safe`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain TcMma

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The kernel's MMA descriptor is valid. -/
theorem mmaDescriptor_valid' : Valid InputRing.mmaDescriptor := by decide

/-- A K step's shared descriptor of a stage of the input ring is encoded. -/
theorem stepDescriptor_encoded (hpre : Pre P L mem0) {s q j : Nat} (hs : s < 4) (hq : q < 3)
    (hj : j < 4) : SharedEncoded (stepDescriptor (L.sharedBase + InputRing.stageOff s q) 0 j) := by
  have hr := hpre.sharedRange
  have ha := hpre.sharedAlignment
  unfold sharedBytes at hr
  have hlt : InputRing.stageOff s q + 16384 ≤ 197632 := by
    unfold InputRing.stageOff; split_ifs <;> omega
  have hm : InputRing.stageOff s q % 16 = 0 := by unfold InputRing.stageOff; split_ifs <;> omega
  simp only [SharedEncoded, stepDescriptor]
  exact ⟨by omega, by decide, by decide, by omega, trivial, trivial⟩

/-- **An MMA's issue shape.** -/
theorem issue_shape (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hoc : OperandCopies L X) {i : EvId} {d : Nat} {s : OperandSpec}
    {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i d s acc mask) : IssueShape L i d s mask := by
  obtain ⟨hg, hlead, hw, -, hd, hm, -⟩ := mma_source hX ht hi
  have hblock := hpre.block
  have hgrid := hpre.grid
  have hcta : i.1 / L.block < L.grid := by
    simp only [Launch.threads] at hg
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hg
  -- the slot and K step from the issue's thread fact
  obtain ⟨pc, he⟩ := hi
  obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨m, sl', j', -, -, -, hsp, -⟩ := ht.mma_issue hg he hσ rfl
  subst hd hm
  refine ⟨hg, ?_, by rw [hsp]; exact (by decide : OutputMaskValid .two (List.replicate 8 0)), ?_,
    ?_, ?_, ?_, ?_, ?_, fun op index hindex => .inl ?_⟩
  · rw [hsp]; exact mmaDescriptor_valid'
  · rw [hsp]
    refine ⟨[i.1 / L.block / 2 * 2, i.1 / L.block / 2 * 2 + 1], ?_, rfl, rfl⟩
    simp only [InputRing.mmaSpec, InputRing.mmaDescriptor]
    rw [Launch.ctaGroup_two, rankOfCta_eq hpre, peerCta_eq hpre hcta (by omega),
      peerCta_eq hpre hcta (by omega)]
    simp only [Option.bind_some]
    have h0 : i.1 / L.block % 2 / 2 * 2 = 0 := by omega
    rw [h0, Nat.add_zero, Nat.zero_add]
  · rw [hsp]
    exact stepDescriptor_encoded hpre sl'.isLt (by omega) j'.isLt
  · rw [hsp]
    exact stepDescriptor_encoded hpre sl'.isLt (by decide) j'.isLt
  · left
    omega
  · intro address ha
    rw [hsp] at ha
    cases ha
  · rw [hsp]
    simp only [InputRing.mmaSpec, InputRing.mmaDescriptor, resultColumns, CtaGroup.size, true_or,
      ↓reduceIte]
    omega
  · -- every operand byte has a shared location
    have hb : index < 8192 := by
      rw [hsp] at hindex
      cases op <;> simpa [Operand.bytes, Operand.rows, Operand.extent, InputRing.mmaSpec,
        InputRing.mmaDescriptor, Kind.k, Kind.width] using hindex
    obtain ⟨copy, o, x, y, -, hz⟩ := hoc i _ s acc _ ⟨pc, he⟩
      (match op with | .a => false | .b => true) (index / 2) (by omega)
    obtain ⟨l, hl, -⟩ := hz (index % 2) (Nat.mod_lt _ (by decide))
    rw [show 2 * (index / 2) + index % 2 = index by omega] at hl
    cases op <;> exact ⟨l, hl⟩

/-- **An MMA reads no Tensor Memory A operand**, so every such read has a source vacuously. -/
theorem completed_a_sources (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    ∀ i cell, X.async.mmaDone i = true → X.MmaACell i cell →
      ∃ source value, ReadSource L X .a source i cell ∧ Wrote L Prod X source cell value := by
  rintro i cell - ⟨d, s, acc, mask, index, b, hi, hc⟩
  obtain ⟨-, -, -, ⟨sl, j, rfl⟩, -⟩ := mma_source hX ht hi
  simp [aCell, InputRing.mmaSpec] at hc

/-- **The kernel issues no `tcgen05.cp`.** -/
theorem copy_safe (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    ∀ i c, X.CpIssue i c → CopySafe c := by
  intro i c ⟨pc, he⟩
  obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
  exact absurd rfl (ht.no_tc_cp (V5.Frame.lt_of_get hX he) he hσ)

/-- **The kernel's MMAs reuse no collector buffer.** -/
theorem collector_safe (hX : Consistent L kernel Prod mem0 X) (_ht : ThreadFacts L X) :
    CollectorSafe X :=
  V5.Cert.collectorSafe_of_scan hX (by decide +kernel)

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The MMAs' numerical results, from the interface

The MMAs of a warp write one accumulator: the cells of its buffer in its CTA pair, the same for
every slot and K step (`writeCell_step`). An MMA that completed read its operands
(`TcEffectsOk`), whose elements are FP16 values (`operand_elements`), so its ideal arithmetic
succeeds on a `.f32` old value or none (`eval_ok`). An accumulating MMA follows an MMA of its
thread (`ThreadFacts.mma_acc_prev`); the latest one before it is its accumulator source
(`prev_source`): it completed first (`CompletionClosed`), it is a pipeline predecessor
(`pipeline_of`), every other write of the cell is an MMA of the same thread, ordered before the
source or after the consumer by the pipeline (`same_cell_issuer`), and the allocation's release
follows the consumer's completion (`MmaReleased`). By induction along the thread, every cell of a
completed MMA has a value (`results`): `CompletedValues`, and the accumulator clause of
`TcMma.SourceSafe` (`completed_accumulator_sources`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain TcMma

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The accumulators' lifetimes: every release of an allocation covering a cell of an MMA's
accumulator follows the MMA's completion. -/
@[expose] def MmaReleased (L : Launch) (X : Execution) : Prop :=
  ∀ i d sp acc mask row col cell, X.MmaIssue i d sp acc mask →
    resultCell sp d row col = some cell → ∀ key r, r ∈ X.tmemHistory key →
      Tmem.Pair.Covers L X r cell.cta i cell.column → ∀ release, Tmem.Pair.ReleaseOf L X r release →
        DoneBefore L X i release

/-- The cells an MMA of a warp writes do not depend on its stage or K step. -/
theorem writeCell_step (L : Launch) (cta w sl j sl' j' d : Nat) (mask : List Nat) (row col : Nat) :
    writeCell (InputRing.mmaSpec L cta w sl j) d mask row col =
      writeCell (InputRing.mmaSpec L cta w sl' j') d mask row col := rfl

/-- An MMA's result cell has a row and a column of the 256 x 256 accumulator. -/
theorem resultCell_lt {cta w sl j d row col : Nat} {cell : Cell}
    (h : resultCell (InputRing.mmaSpec L cta w sl j) d row col = some cell) :
    row < 256 ∧ col < 256 := by
  unfold resultCell at h
  dsimp only at h
  split at h
  · rename_i hc
    exact ⟨hc.2.2.1, hc.2.2.2.1⟩
  · cases h

/-- An unmasked MMA writes each of its result cells. -/
theorem writeCell_of_resultCell {cta w sl j d row col : Nat} {cell : Cell}
    (h : resultCell (InputRing.mmaSpec L cta w sl j) d row col = some cell) :
    writeCell (InputRing.mmaSpec L cta w sl j) d (List.replicate 8 0) row col = some cell := by
  have hr := (resultCell_lt h).1
  have hl := (resultCell_bounds h).1
  have hv : OutputMaskValid (InputRing.mmaSpec L cta w sl j).descriptor.group
      (List.replicate 8 0) := by
    show OutputMaskValid .two (List.replicate 8 0)
    decide
  unfold writeCell
  simp only [hv, not_true_eq_false, ↓reduceIte, Option.bind_eq_bind, h, Option.bind_some]
  simp only [InputRing.mmaSpec, InputRing.mmaDescriptor, CtaGroup.size]
  rw [List.getElem?_replicate_of_lt (by omega)]
  simp

/-- The operand byte counts of the kernel's MMA descriptor. -/
theorem mmaDescriptor_bytes :
    (if InputRing.mmaDescriptor.ws = true ∧ InputRing.mmaDescriptor.m < 128 then 128
      else InputRing.mmaDescriptor.m) * InputRing.mmaDescriptor.kind.k *
      InputRing.mmaDescriptor.kind.width = 8192 ∧
    InputRing.mmaDescriptor.n * InputRing.mmaDescriptor.kind.k *
      InputRing.mmaDescriptor.kind.width = 8192 := by
  decide

/-- A completed MMA of the kernel read its operands, of 8192 bytes each. -/
theorem operands_of_done (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue i d s acc mask) (hd : X.async.mmaDone i = true) :
    ∃ ops, X.async.mmaOperands i = some ops ∧ ops.a.length = 8192 ∧ ops.b.length = 8192 := by
  obtain ⟨-, -, -, ⟨sl, j, hs⟩, -⟩ := mma_source hX ht hi
  have hsd : s.descriptor = InputRing.mmaDescriptor := by rw [hs]; rfl
  have hst := hX.tma.2.1.2 i hd
  obtain ⟨ops, hops⟩ : ∃ ops, X.async.mmaOperands i = some ops := by
    cases h : X.async.mmaOperands i with
    | none => simp [AsyncCopy.Snapshot.mmaStarted, h] at hst
    | some ops => exact ⟨ops, rfl⟩
  obtain ⟨-, ha, hb⟩ := hX.tma.2.1.mma_observation_shape hi hops
  rw [hsd] at ha hb
  exact ⟨ops, hops, ha.trans mmaDescriptor_bytes.1, hb.trans mmaDescriptor_bytes.2⟩

/-- The ideal dot product of FP16 elements is a real number. -/
theorem dot_ok {d : Descriptor} (hk : d.kind = .f16 .f16 .f32) {a b : List (Option Byte)}
    {row col : Nat} :
    ∀ n, (∀ k, k < n → ∃ x, Assumption.idealMmaElement (.f16 .f16 .f32) .a a row k = .ok x) →
      (∀ k, k < n → ∃ y, Assumption.idealMmaElement (.f16 .f16 .f32) .b b col k = .ok y) →
      ∃ r, Assumption.idealMmaDot d a b row col n = .ok r
  | 0, _, _ => ⟨0, rfl⟩
  | n + 1, ha, hb => by
    obtain ⟨r, hr⟩ := dot_ok hk n (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega))
    obtain ⟨x, hx⟩ := ha n (by omega)
    obtain ⟨y, hy⟩ := hb n (by omega)
    exact ⟨_, by simp only [Assumption.idealMmaDot, hk, hr, hx, hy]; rfl⟩

/-- **An MMA's ideal arithmetic succeeds** on its FP16 operands and an `.f32` old value (or none,
when it does not accumulate). -/
theorem eval_ok (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hoc : OperandCopies L X) {i : EvId} {d : Nat} {s : OperandSpec} {acc : Bool}
    {mask : List Nat} {ops : AsyncCopy.MmaOperands} (hi : X.MmaIssue i d s acc mask)
    (hops : X.async.mmaOperands i = some ops) (hla : ops.a.length = 8192)
    (hlb : ops.b.length = 8192) {row col : Nat} (hrow : row < 256) (hcol : col < 256)
    {old : Option Value} (hold : acc = true → ∃ r, old = some (.float .f32 r)) :
    ∃ r, eval Prod s.descriptor acc ops.a ops.b old row col = .ok (.float .f32 r) := by
  obtain ⟨-, -, -, ⟨sl, j, hs⟩, -⟩ := mma_source hX ht hi
  have hsd : s.descriptor = InputRing.mmaDescriptor := by rw [hs]; rfl
  obtain ⟨dot, hdot⟩ := dot_ok (d := InputRing.mmaDescriptor) rfl (a := ops.a) (b := ops.b) 16
    (fun k hk => by simpa using operand_elements hpre hX ht hoc hi hops false hrow hk)
    (fun k hk => by simpa using operand_elements hpre hX ht hoc hi hops true hcol hk)
  obtain ⟨prev, hprev⟩ : ∃ prev, Assumption.idealMmaAccumulator .f32 acc old = .ok prev := by
    cases acc
    · exact ⟨0, rfl⟩
    · obtain ⟨r, rfl⟩ := hold rfl
      exact ⟨r, rfl⟩
  refine ⟨dot + prev, ?_⟩
  rw [hsd]
  show Assumption.execIdealMma InputRing.mmaDescriptor acc ops.a ops.b old row col = _
  have hc : TcMma.Valid InputRing.mmaDescriptor ∧ row < InputRing.mmaDescriptor.m ∧
      col < InputRing.mmaDescriptor.n ∧
      ops.a.length = TcMma.Operand.bytes .a InputRing.mmaDescriptor ∧
      ops.b.length = TcMma.Operand.bytes .b InputRing.mmaDescriptor :=
    ⟨mmaDescriptor_valid', hrow, hcol, by rw [hla]; rfl, by rw [hlb]; rfl⟩
  have hsh : TcMma.operandRow InputRing.mmaDescriptor row col = row := rfl
  have hkind : InputRing.mmaDescriptor.kind = .f16 .f16 .f32 := rfl
  simp [Assumption.execIdealMma, hc, hsh, hkind, hprev, bind, Except.bind, pure,
    Except.pure, TcMma.Kind.k]
  rw [hdot]

/-- **The accumulator source of an accumulating MMA**: the latest MMA of its thread before it. -/
theorem prev_source (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hrel : MmaReleased L X) {g k d : Nat} {s : OperandSpec}
    {mask : List Nat} {row col : Nat} {cell : Cell} (hi : X.MmaIssue (g, k) d s true mask)
    (hpos : writeCell s d mask row col = some cell) (hd : X.async.mmaDone (g, k) = true) :
    ∃ k', k' < k ∧ ∃ d' s' acc' mask', X.MmaIssue (g, k') d' s' acc' mask' ∧
      writeCell s' d' mask' row col = some cell ∧ X.async.mmaDone (g, k') = true ∧
      ReadSource L X .acc (g, k') (g, k) cell := by
  classical
  obtain ⟨pc, he⟩ := id hi
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨k0, pc0, d0, s0, a0, m0, hk0, he0⟩ := ht.mma_acc_prev hg he hσ rfl
  -- the latest MMA of the thread before it
  let Q : Nat → Prop := fun k' => k' < k ∧
    ∃ pc d s a m, X.get (g, k') = some ⟨pc, .tc (.mma d s a m)⟩
  have hQK : Q (Nat.findGreatest Q k) :=
    Nat.findGreatest_spec (m := k0) hk0.le ⟨hk0, pc0, d0, s0, a0, m0, he0⟩
  have hmax : ∀ k', Nat.findGreatest Q k < k' → k' ≤ k → ¬ Q k' :=
    fun k' h1 h2 => Nat.findGreatest_is_greatest h1 h2
  set K := Nat.findGreatest Q k
  obtain ⟨hK, pc', d', s', a', m', he'⟩ := hQK
  have hi' : X.MmaIssue (g, K) d' s' a' m' := ⟨pc', he'⟩
  obtain ⟨-, -, -, ⟨sl, j, rfl⟩, rfl, rfl, -⟩ := mma_source hX ht hi
  obtain ⟨-, -, -, ⟨sl', j', rfl⟩, rfl, rfl, -⟩ := mma_source hX ht hi'
  have hpos' : writeCell (InputRing.mmaSpec L (g / L.block) (g % L.block / 32) sl' j')
      (256 * (g % L.block / 32 % 2)) (List.replicate 8 0) row col = some cell := by
    rw [writeCell_step L _ _ sl' j' sl j]; exact hpos
  have hc := writeCell_resultCell hpos
  have hc' := writeCell_resultCell hpos'
  have hdone : X.async.mmaDone (g, K) = true :=
    hX.mmaCompletion (g, K) (g, k) ⟨rfl, hK, pipeline_of hpre hX ht hi' hi hc' hc hK,
      _, _, a', _, _, _, true, _, hi', hi, fun r c => rfl, row, col, cell, hpos'⟩ hd
  refine ⟨K, hK, _, _, a', _, hi', hpos', hdone, fun h => by
    have := congrArg Prod.snd h; simp only at this; omega,
    .inl ⟨_, _, _, _, row, col, hi', hpos'⟩, .inl (.inr (pipeline_of hpre hX ht hi' hi hc' hc hK)),
    fun other hw => ?_, fun key r hr hcov release hrl =>
      .inl (.of_mma hi <| hrel _ _ _ _ _ _ _ _ hi hc key r hr
      hcov release hrl)⟩
  -- every other write of the cell: an MMA of the thread, before the source or after the consumer
  obtain ⟨d2, s2, a2, m2, r2, c2, hi2, hc2⟩ := write_mma hX ht hw
  obtain ⟨og, ok⟩ := other
  have hsame := (same_cell_issuer hpre hX ht hi2 hi hc2 hc).1
  simp only at hsame
  subst hsame
  rcases Nat.lt_trichotomy ok K with h | rfl | h
  · exact .inr (.inl (.inl (.inr (pipeline_of hpre hX ht hi2 hi' hc2 hc' h))))
  · exact .inl rfl
  · rcases Nat.lt_trichotomy ok k with h2 | rfl | h2
    · obtain ⟨pc2, he2⟩ := hi2
      exact absurd ⟨h2, pc2, _, _, _, _, he2⟩ (hmax ok h h2.le)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr (pipeline_of hpre hX ht hi hi2 hc hc2 h2))))

/-- **Every cell of a completed MMA has a value**: the ideal result of its operands and of its
accumulator source's value. -/
theorem results (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hoc : OperandCopies L X) (hrel : MmaReleased L X) :
    ∀ k g d s acc mask row col cell, X.MmaIssue (g, k) d s acc mask →
      writeCell s d mask row col = some cell → X.async.mmaDone (g, k) = true →
      ∃ r, Result L Prod X (g, k) cell (.float .f32 r) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro g d s acc mask row col cell hi hpos hd
  obtain ⟨ops, hops, hla, hlb⟩ := operands_of_done hX ht hi hd
  have hrc : row < 256 ∧ col < 256 := by
    obtain ⟨-, -, -, ⟨sl, j, rfl⟩, -⟩ := mma_source hX ht hi
    exact resultCell_lt (writeCell_resultCell hpos)
  cases acc
  · obtain ⟨r, hr⟩ := eval_ok hpre hX ht hoc hi hops hla hlb hrc.1 hrc.2 (old := none)
      (fun h => by cases h)
    exact ⟨r, .overwrite hi hpos hops hr⟩
  · obtain ⟨k', hk', d', s', a', m', hi', hpos', hd', hsrc⟩ :=
      prev_source hpre hX ht hrel hi hpos hd
    obtain ⟨r', hr'⟩ := ih k' hk' g d' s' a' m' row col cell hi' hpos' hd'
    obtain ⟨r, hr⟩ := eval_ok hpre hX ht hoc hi hops hla hlb hrc.1 hrc.2
      (old := some (.float .f32 r')) (fun _ => ⟨r', rfl⟩)
    exact ⟨r, .accumulate hi hpos hops hr' hsrc hr⟩

/-- **A completed MMA's cells have values.** -/
theorem completed_values (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hoc : OperandCopies L X) (hrel : MmaReleased L X) (i : EvId) :
    CompletedValues L Prod X i := by
  intro hd cell ⟨d, s, acc, mask, row, col, hi, hpos⟩
  obtain ⟨r, h⟩ := results hpre hX ht hoc hrel i.2 i.1 d s acc mask row col cell hi hpos hd
  exact ⟨_, h⟩

/-- **A completed accumulating MMA's old values have sources.** -/
theorem completed_accumulator_sources (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hoc : OperandCopies L X) (hrel : MmaReleased L X) :
    ∀ i cell, X.async.mmaDone i = true → X.MmaReadCell i cell →
      ∃ source value, ReadSource L X .acc source i cell ∧ Wrote L Prod X source cell value := by
  intro i cell hd ⟨d, s, mask, row, col, hi, hc⟩
  obtain ⟨-, -, -, ⟨sl, j, rfl⟩, rfl, rfl, -⟩ := mma_source hX ht hi
  have hpos := writeCell_of_resultCell hc
  obtain ⟨k', -, d', s', a', m', hi', hpos', hd', hsrc⟩ := prev_source hpre hX ht hrel hi hpos hd
  obtain ⟨r, hr⟩ := results hpre hX ht hoc hrel k' i.1 d' s' a' m' row col cell hi' hpos' hd'
  exact ⟨_, _, hsrc, .inl hr⟩

/-- **No MMA instruction is misused.** -/
theorem no_instructionUnsafe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hoc : OperandCopies L X) (hrel : MmaReleased L X) :
    ¬ InstructionUnsafe L Prod X :=
  fun h => h ⟨fun _ _ _ _ _ hi => ⟨issue_shape hpre hX ht hoc hi,
    completed_values hpre hX ht hoc hrel _⟩, copy_safe hX ht, collector_safe hX ht⟩

/-- **Every required Tensor Memory read of an MMA has a source**: the accumulator and A clauses of
`TcMma.SourceSafe`. -/
theorem mma_sources (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hoc : OperandCopies L X) (hrel : MmaReleased L X) :
    (∀ i cell, X.async.mmaDone i = true → X.MmaReadCell i cell →
      ∃ source value, ReadSource L X .acc source i cell ∧ Wrote L Prod X source cell value) ∧
    (∀ i cell, X.async.mmaDone i = true → X.MmaACell i cell →
      ∃ source value, ReadSource L X .a source i cell ∧ Wrote L Prod X source cell value) :=
  ⟨completed_accumulator_sources hpre hX ht hoc hrel, completed_a_sources hX ht⟩

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The accumulator source of every cell of an accumulating MMA

The latest MMA of an accumulating MMA's thread before it is the accumulator source of every cell
the MMA writes (`mmaAccSources`): as for one cell (`prev_source`), the same latest MMA serves every
cell, and no MMA of the thread lies between the two. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain TcMma

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The kernel's MMAs write the cell of row and column 0. -/
theorem resultCell_zero (L : Launch) (cta w s j : Nat) :
    ∃ cell, resultCell (InputRing.mmaSpec L cta w s j) (256 * (w % 2)) 0 0 = some cell := by
  have hw : w % 2 < 2 := Nat.mod_lt _ (by decide)
  have hv : Valid InputRing.mmaDescriptor := by decide
  have h1 : 256 * (w % 2) / 2 ^ 16 = 0 := by omega
  have h2 : 256 * (w % 2) % 2 ^ 16 = 256 * (w % 2) := by omega
  unfold resultCell
  simp only [InputRing.mmaSpec, h1, h2, CtaGroup.size, LaneAligned, resultColumns,
    InputRing.mmaDescriptor] at hv ⊢
  have h3 : 256 * (w % 2) + 256 ≤ 512 := by omega
  simp [hv, h3]

/-- **The accumulator sources** (`MmaAccSources`). -/
theorem mmaAccSources (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hrel : MmaReleased L X) : MmaAccSources L X := by
  classical
  intro g k d s mask hi hd
  obtain ⟨pc, he⟩ := id hi
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨k0, pc0, d0, s0, a0, m0, hk0, he0⟩ := ht.mma_acc_prev hg he hσ rfl
  -- the latest MMA of the thread before it
  let Q : Nat → Prop := fun k' => k' < k ∧
    ∃ pc d s a m, X.get (g, k') = some ⟨pc, .tc (.mma d s a m)⟩
  have hQK : Q (Nat.findGreatest Q k) :=
    Nat.findGreatest_spec (m := k0) hk0.le ⟨hk0, pc0, d0, s0, a0, m0, he0⟩
  have hmax : ∀ k', Nat.findGreatest Q k < k' → k' ≤ k → ¬ Q k' :=
    fun k' h1 h2 => Nat.findGreatest_is_greatest h1 h2
  set K := Nat.findGreatest Q k
  obtain ⟨hK, pc', d', s', a', m', he'⟩ := hQK
  have hi' : X.MmaIssue (g, K) d' s' a' m' := ⟨pc', he'⟩
  obtain ⟨-, -, -, ⟨sl, j, rfl⟩, rfl, rfl, -⟩ := mma_source hX ht hi
  obtain ⟨-, -, -, ⟨sl', j', rfl⟩, rfl, rfl, -⟩ := mma_source hX ht hi'
  -- the latest MMA has completed: it shares the first cell with the MMA
  have hpos0 : writeCell (InputRing.mmaSpec L (g / L.block) (g % L.block / 32) sl' j')
      (256 * (g % L.block / 32 % 2)) (List.replicate 8 0) 0 0 =
      writeCell (InputRing.mmaSpec L (g / L.block) (g % L.block / 32) sl j)
      (256 * (g % L.block / 32 % 2)) (List.replicate 8 0) 0 0 :=
        writeCell_step L _ _ sl' j' sl j _ _ _ _
  obtain ⟨cell0, hc0⟩ : ∃ cell0,
    writeCell (InputRing.mmaSpec L (g / L.block) (g % L.block / 32) sl j)
      (256 * (g % L.block / 32 % 2)) (List.replicate 8 0) 0 0 = some cell0 :=
    let ⟨c0, h0⟩ := resultCell_zero L (g / L.block) (g % L.block / 32) sl j
    ⟨c0, writeCell_of_resultCell h0⟩
  have hc0' : writeCell (InputRing.mmaSpec L (g / L.block) (g % L.block / 32) sl' j')
      (256 * (g % L.block / 32 % 2)) (List.replicate 8 0) 0 0 = some cell0 := by
    rw [hpos0]; exact hc0
  have hdone : X.async.mmaDone (g, K) = true :=
    hX.mmaCompletion (g, K) (g, k) ⟨rfl, hK,
      pipeline_of hpre hX ht hi' hi (writeCell_resultCell hc0') (writeCell_resultCell hc0) hK,
      _, _, a', _, _, _, true, _, hi', hi, fun r c => rfl, 0, 0, cell0, hc0'⟩ hd
  refine ⟨K, hK, ⟨_, _, _, _, hi'⟩, hdone, fun i pci dst sp acc mask h1 h2 hget =>
    hmax i h1 h2.le ⟨h2, pci, dst, sp, acc, mask, hget⟩, fun row col cell hpos => ?_⟩
  have hpos' : writeCell (InputRing.mmaSpec L (g / L.block) (g % L.block / 32) sl' j')
      (256 * (g % L.block / 32 % 2)) (List.replicate 8 0) row col = some cell := by
    rw [writeCell_step L _ _ sl' j' sl j]; exact hpos
  have hc := writeCell_resultCell hpos
  have hc' := writeCell_resultCell hpos'
  refine ⟨fun h => by
    have := congrArg Prod.snd h; simp only at this; omega,
    .inl ⟨_, _, _, _, row, col, hi', hpos'⟩, .inl (.inr (pipeline_of hpre hX ht hi' hi hc' hc hK)),
    fun other hw => ?_, fun key r hr hcov release hrl =>
      .inl (.of_mma hi <| hrel _ _ _ _ _ _ _ _ hi hc key r hr
      hcov release hrl)⟩
  -- every other write of the cell: an MMA of the thread, before the source or after the consumer
  obtain ⟨d2, s2, a2, m2, r2, c2, hi2, hc2⟩ := write_mma hX ht hw
  obtain ⟨og, ok⟩ := other
  have hsame := (same_cell_issuer hpre hX ht hi2 hi hc2 hc).1
  simp only at hsame
  subst hsame
  rcases Nat.lt_trichotomy ok K with h | rfl | h
  · exact .inr (.inl (.inl (.inr (pipeline_of hpre hX ht hi2 hi' hc2 hc' h))))
  · exact .inl rfl
  · rcases Nat.lt_trichotomy ok k with h2 | rfl | h2
    · obtain ⟨pc2, he2⟩ := hi2
      exact absurd ⟨h2, pc2, _, _, _, _, he2⟩ (hmax ok h h2.le)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inr (pipeline_of hpre hX ht hi hi2 hc hc2 h2))))

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The `tcgen05` clauses of `AlignedMismatch`, from the interface

A warp-collective `tcgen05` event is at a position of its warp's sequence (`ThreadFacts.tc_coll`):
a tile's load or wait, counted by the thread's tiles (its successful response polls), or one of
warp 0's paired operations. Two lanes of a warp at the same count agree on the position unless one
has more tiles than the other has at its exit operations; then the one with more tiles read, after
the other's latest poll, the response the other read (`AllResponsesAgree`), which claims no CTA,
yet went on polling (`fails_bound`). So the lanes agree on the source line and on the operands
(the deallocations' bases are the CTA's allocation column, `BaseValue`). A consumer exits after all
of its collective events (`ThreadFacts.tc_exit`), as many as its tiles give; a lane of its warp
with more collective events has more tiles, again against the response (`no_tc_unsafe`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A list's prefix of a prefix. -/
theorem respPolls_take_take {L : Launch} {g : Nat} {es : List Event} {j k : Nat} (h : j ≤ k) :
    respPolls L g ((es.take k).take j) = respPolls L g (es.take j) := by
  rw [List.take_take, Nat.min_eq_left h]

/-- **A lane with more tiles than another lane of its CTA had at its latest, non-claiming
response read** contradicts the response: it read the same response after its own poll of that
number, and every non-claiming read is after its own latest poll. -/
theorem fails_bound (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hagree : AllResponsesAgree L X) {g h kg kh : Nat} {ev : Event}
    (hcta : g / L.block = h / L.block) (hev : X.get (g, kg) = some ev)
    (hnr : ∀ pcr src bs, ev ≠ ⟨pcr, .rd src bs⟩)
    (hlast : NcLast L g ((X.tr g).take kg)) (hread : NcRead L h ((X.tr h).take kh))
    (hlt : respPolls L h ((X.tr h).take kh) < respPolls L g ((X.tr g).take kg)) : False := by
  have hg : g < L.threads := V5.Frame.lt_of_get hX hev
  have hkg : kg < (X.tr g).length := len_of_get hev
  obtain ⟨jh, rr, ⟨pch, ph, acqh, sch, pcrh, srch, bsh, hph, hrh, hfh, hrr⟩, hjh, hnc⟩ := hread
  have hjhk : jh + 1 < kh := by
    have := (List.getElem?_eq_some_iff.mp hrh).1
    simp only [List.length_take] at this
    omega
  rw [List.getElem?_take_of_lt (by omega)] at hph
  rw [List.getElem?_take_of_lt hjhk] at hrh
  rw [respPolls_take_take (by omega)] at hjh
  -- the poll of g with as many polls before it
  obtain ⟨jg, hjg, hjgl, hpoll, hcnt⟩ := Tmem.Pair.countP_take_occ
    (okPoll (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)) (X.tr g) kg
    (respPolls L h ((X.tr h).take jh)) (by simp only [respPolls, okPolls] at hjh hlt ⊢; omega)
  obtain ⟨pg, acqg, scg, hkind⟩ := okPoll_wait_form hpoll
  have hpg : X.get (g, jg) =
      some ⟨(X.tr g)[jg].pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) pg true acqg scg⟩ := by
    rw [← hkind]
    exact List.getElem?_eq_getElem hjgl
  obtain ⟨pcrg, srcg, bsg, hrg, hfg⟩ := ht.poll_read hg hpg (by omega)
  have hjgk : jg + 1 < kg := by
    rcases Nat.lt_or_ge (jg + 1) kg with h1 | h1
    · exact h1
    · have : jg + 1 = kg := by omega
      subst this
      rw [hrg] at hev
      exact absurd (Option.some.inj hev).symm (hnr _ _ _)
  have hbs := hagree (h / L.block / 2) g h jg jh _ pch pg ph pcrg pcrh acqg acqh scg sch srcg srch
    bsg bsh (by rw [hcta]) rfl hpg hph (by simpa only [respPolls, okPolls] using hcnt) hrg hfg hrh
    hfh
  subst hbs
  have h1 := hlast jg rr ⟨_, pg, acqg, scg, pcrg, srcg, bsg,
    by rw [List.getElem?_take_of_lt (by omega)]; exact hpg,
    by rw [List.getElem?_take_of_lt hjgk]; exact hrg, hfg, hrr⟩ hnc
  rw [respPolls_take_take (by omega)] at h1
  simp only [respPolls, okPolls] at h1 hcnt hjh hlt
  omega

/-- A position's operands bound it. -/
theorem kind_le {L : Launch} {g p : Nat} {kd : TcKind} (h : TcCollKind L g p kd) : p ≤ 34 := by
  unfold TcCollKind at h
  split_ifs at h with h1 h2 h3 <;> omega

/-- **Two lanes of a warp agree on a position's operands**; the deallocations free the column of
their CTA's allocation. -/
theorem kind_eq (ht : ThreadFacts L X) (hbv : BaseValue L X) {g h p kg kh pcg pch : Nat}
    {ke kf : TcKind} (hw : SameWarp L g h) (hge : X.get (g, kg) = some ⟨pcg, .tc ke⟩)
    (hhe : X.get (h, kh) = some ⟨pch, .tc kf⟩) (hke : TcCollKind L g p ke)
    (hkf : TcCollKind L h p kf) : tcStatic ke = tcStatic kf := by
  obtain ⟨⟨hg, hh, hcta⟩, hwarp⟩ := hw
  unfold TcCollKind at hke hkf
  split_ifs at hke hkf with h1 h2 h3 h4
  · obtain ⟨v, rfl⟩ := hke
    obtain ⟨v', rfl⟩ := hkf
    simp [tcStatic, hwarp]
  · rw [hke, hkf]
  · rw [hke, hkf]
    simp [hcta]
  · rw [hke, hkf]
  · obtain ⟨-, a, rfl⟩ := hke
    obtain ⟨-, a', rfl⟩ := hkf
    obtain ⟨-, pcr, ra, bs, hrd, hloc, hsz, hcol⟩ := ht.dealloc_base hg hge
    obtain ⟨pca, pcw, col, hal, h21, -, hbs⟩ := hbv _ _ _ _ _ hrd hloc hsz
    obtain ⟨-, pcr', ra', bs', hrd', hloc', hsz', hcol'⟩ := ht.dealloc_base hh hhe
    obtain ⟨pca', pcw', col', hal', h21', -, hbs'⟩ := hbv _ _ _ _ _ hrd' hloc' hsz'
    rw [← hcta, h21] at h21'
    simp only [Option.some.injEq, Event.mk.injEq, Kind.wr.injEq] at h21'
    have hc : PTX.V5.Core.b32 col = PTX.V5.Core.b32 col' := by
      have h0 := congrArg List.head? h21'.2.2
      simp only [Value.toBytes, Value.bytes, PTX.V5.Core.b32, List.head?_map,
        show (List.range 4).head? = some 0 from rfl, Option.map_some, Option.some.injEq,
        Value.byteAt, Prod.mk.injEq, and_true] at h0
      exact h0
    rw [← hc] at hbs'
    simp [tcStatic, hcol col hbs, hcol' col hbs']

/-- **Two lanes of a warp at the same count are at the same position.** -/
theorem pos_eq (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hagree : AllResponsesAgree L X) {g h kg kh pcg pch pg ph : Nat} {ke kf : TcKind}
    (hw : SameWarp L g h) (hge : X.get (g, kg) = some ⟨pcg, .tc ke⟩)
    (hhe : X.get (h, kh) = some ⟨pch, .tc kf⟩) (hag : TcCollAt L g pg ((X.tr g).take kg))
    (hah : TcCollAt L h ph ((X.tr h).take kh)) (hpg : pg ≤ 34) (hph : ph ≤ 34)
    (hn : ((X.tr g).take kg).countP isTcColl = ((X.tr h).take kh).countP isTcColl) :
    pg = ph := by
  obtain ⟨⟨-, -, hcta⟩, hwarp⟩ := hw
  obtain ⟨gl, g32, g0, g33, gnl⟩ := hag
  obtain ⟨hl, h32, h0, h33, hnl⟩ := hah
  rw [hwarp] at gl g32
  have hbg := fails_bound (h := h) (kh := kh) hX ht hagree hcta hge (by intro _ _ _ h; cases h)
  have hbh := fails_bound (h := g) (kh := kg) hX ht hagree hcta.symm hhe
    (by intro _ _ _ h; cases h)
  rcases Nat.lt_or_ge pg 32 with hpg32 | hpg32 <;> rcases Nat.lt_or_ge ph 32 with hph32 | hph32
  · have := gl hpg32
    have := hl hph32
    omega
  · rcases Nat.lt_or_ge ph 33 with hph33 | hph33
    · have h0' := h0 (by omega)
      have := gl hpg32
      simp only [h32 hph32, ↓reduceIte] at this
      omega
    · obtain ⟨h1, hrd⟩ := h33 hph33
      have := gl hpg32
      simp only [h32 hph32, ↓reduceIte] at this
      exact (hbg (gnl (by omega)) hrd (by omega)).elim
  · rcases Nat.lt_or_ge pg 33 with hpg33 | hpg33
    · have g0' := g0 (by omega)
      have := hl hph32
      simp only [g32 hpg32, ↓reduceIte] at this
      omega
    · obtain ⟨g1, grd⟩ := g33 hpg33
      have := hl hph32
      simp only [g32 hpg32, ↓reduceIte] at this
      exact (hbh (hnl (by omega)) grd (by omega)).elim
  · rcases Nat.lt_or_ge pg 33 with hpg33 | hpg33 <;>
      rcases Nat.lt_or_ge ph 33 with hph33 | hph33
    · omega
    · have := g0 (by omega)
      have := (h33 hph33).1
      omega
    · have := h0 (by omega)
      have := (g33 hpg33).1
      omega
    · have := (g33 hpg33).1
      have := (h33 hph33).1
      omega

/-- **A lane's collective event is before the exit of every lane of its warp**: the exit follows
as many collective events as the exiting lane's tiles give. -/
theorem exit_after (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hagree : AllResponsesAgree L X) {g h kg kh pcg pg : Nat} {ke : TcKind}
    (hw : SameWarp L g h) (hge : X.get (g, kg) = some ⟨pcg, .tc ke⟩)
    (hag : TcCollAt L g pg ((X.tr g).take kg)) (hpg : pg ≤ 34)
    (hex : TcExitAt L h ((X.tr h).take kh))
    (hle : ((X.tr h).take kh).countP isTcColl ≤ ((X.tr g).take kg).countP isTcColl) : False := by
  obtain ⟨⟨-, -, hcta⟩, hwarp⟩ := hw
  obtain ⟨gl, g32, g0, g33, gnl⟩ := hag
  obtain ⟨hcnt, hrd⟩ := hex
  rw [← hwarp] at hcnt
  have hb := fails_bound (h := h) (kh := kh) hX ht hagree hcta hge (by intro _ _ _ h; cases h)
    (gnl ?_) hrd
  rotate_left
  · intro h32
    have h0 := g32 (by omega)
    rw [g0 h32] at hle
    simp only [h0, ↓reduceIte] at hcnt
    omega
  rcases Nat.lt_or_ge pg 32 with hpg32 | hpg32
  · have := gl hpg32
    by_cases h0 : g % L.block / 32 = 0 <;> simp only [h0, ↓reduceIte] at this hcnt <;>
      exact hb (by omega)
  · have h0 := g32 hpg32
    simp only [h0, ↓reduceIte] at hcnt
    rcases Nat.lt_or_ge pg 33 with hpg33 | hpg33
    · rw [g0 (by omega)] at hle
      omega
    · have := (g33 hpg33).1
      exact hb (by omega)

/-- **No warp-collective `tcgen05` mismatch**: two lanes of a warp at the same collective count
make the same instruction with the same operands, and no lane exits before a collective event of
another lane of its warp. -/
theorem no_tc_unsafe (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hagree : AllResponsesAgree L X) (hbv : BaseValue L X) :
    ¬ AlignedClass.tc.Divergent L kernel X ∧ ¬ AlignedClass.tc.Exited L kernel X := by
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · obtain ⟨⟨g, kg⟩, ⟨h, kh⟩, k, pcg, pch, ke, kf, hw, ⟨⟨evg, hevg, hcg⟩, hgk⟩,
      ⟨⟨evh, hevh, hch⟩, hhk⟩, hge, hhe, hne⟩ := (AlignedClass.divergent_tc_iff L).mp hd
    rw [hge] at hevg
    rw [hhe] at hevh
    cases hevg
    cases hevh
    obtain ⟨-, pg, hpcg, hkg, hag⟩ := ht.tc_coll (V5.Frame.lt_of_get hX hge) hge hcg
    obtain ⟨-, ph, hpch, hkh, hah⟩ := ht.tc_coll (V5.Frame.lt_of_get hX hhe) hhe hch
    have hp := pos_eq hX ht hagree hw hge hhe hag hah (kind_le hkg) (kind_le hkh)
      (hgk.trans hhk.symm)
    subst hp
    rcases hne with hne | hne
    · exact hne (hpcg.trans hpch.symm)
    · exact hne (by rw [kind_eq ht hbv hw hge hhe hkg hkh])
  · obtain ⟨⟨g, kg⟩, ⟨h, kh⟩, k, hw, ⟨⟨ev, hev, hcoll⟩, hgk⟩, ⟨⟨pcx, hhx⟩, hle⟩⟩ :=
      (AlignedClass.exited_tc_iff L).mp hd
    obtain ⟨pc', kd, rfl⟩ : ∃ pc' kd, ev = ⟨pc', .tc kd⟩ := by
      obtain ⟨pc', kind⟩ := ev
      cases kind <;> simp [isTcColl] at hcoll
      exact ⟨pc', _, rfl⟩
    obtain ⟨hw8, pg, -, hkg, hag⟩ := ht.tc_coll (V5.Frame.lt_of_get hX hev) hev hcoll
    have hw8h : h % L.block / 32 < 8 := hw.2 ▸ hw8
    have hex := ht.tc_exit (V5.Frame.lt_of_get hX hhx) hw8h hhx
    exact exit_after hX ht hagree hw hev hag (kind_le hkg) hex
      (((List.take_sublist _ _).countP_le).trans (hle.trans hgk.ge))

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The undefined-behaviour branch of `Unsafe`, from the interface

No site of a thread's machine has an undefined-behaviour template, so a thread's undefined behaviour
fires after its machine stopped, or at its deallocation after a read of the base word whose bytes
rebuild to no integer (`ThreadFacts.ub_site`). The machine stops only after a read of the
response buffer, right after a successful poll of the response barrier, whose bytes are no
response; after a read of the base word whose bytes rebuild to no value; or after a Tensor Memory
data event (`ThreadFacts.stop_read`). The protocols exclude each: the read after a successful poll
returns the bytes of a response (`ReaderValues`), the base word rebuilds to an integer
(`BaseWord`), and a data event leaves the consumer followed when its loads returned
single-precision floats (`ThreadFacts.cons_data_next`, `LoadWords`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The base word rebuilds to an integer: the bytes of the allocation's column. -/
theorem baseWord_of_value (hbv : BaseValue L X) : BaseWord L X := by
  intro g k pc a bs hrd hloc hsz
  obtain ⟨-, -, col, -, -, -, rfl⟩ := hbv g k pc a bs hrd hloc hsz
  exact ⟨32, _, rebuild_b32 col⟩

/-- **No event is undefined behaviour**, given the protocols' response values, base word and
loaded words. -/
theorem no_ub (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hrv : ReaderValues L X) (hbw : BaseWord L X) (hlw : LoadWords X) : ¬ HasUb X := by
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  have hg : g < L.threads := V5.Frame.lt_of_get hX he
  have hlen : k < (X.tr g).length := by simpa using (List.getElem?_eq_some_iff.mp he).1
  rcases ht.ub_site hg he with hk | ⟨-, pcr, a, bs, hrd, hloc, hsz, hrb⟩
  · obtain ⟨i, d, hi, hσ, hn⟩ := Frame.first_stop ht.tracked hg hk
    obtain ⟨e, hei⟩ : ∃ e, X.get (g, i) = some e :=
      ⟨_, List.getElem?_eq_getElem (show i < (X.tr g).length by omega)⟩
    rcases ht.stop_read hg hei (by omega) hσ hn with
      ⟨a, bs, hk', hloc, hsz, hr, hi0, ppc, p, acq, sc, hpoll⟩ | ⟨a, bs, f', hk', hloc, hsz, hr⟩ |
        hdata
    · obtain ⟨-, -, -, rr, -, -, -, -, -, -, hbs⟩ := hrv _ g (i - 1) ppc p acq sc rfl hpoll
      obtain ⟨epc, ek⟩ := e
      simp only at hk'
      subst hk'
      have hb := hbs epc a bs (by rw [show i - 1 + 1 = i by omega]; exact hei) ⟨hloc, hsz⟩
      rw [hb, responseOf_clc] at hr
      cases hr
    · obtain ⟨epc, ek⟩ := e
      simp only at hk'
      subst hk'
      obtain ⟨w, x, hw⟩ := hbw g i epc a bs hei hloc hsz
      rw [hw] at hr
      cases hr
    · obtain ⟨c, hc⟩ := ht.cons_data_next hg hei hdata hσ
        (fun k' pc' a' vals sh _ hk' => hlw (g, k') a' vals sh ⟨pc', hk'⟩)
      rw [hn] at hc
      cases hc
  · obtain ⟨w, x, hw⟩ := hbw g (k - 1) pcr a bs hrd hloc hsz
    exact hrb w x hw

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end
