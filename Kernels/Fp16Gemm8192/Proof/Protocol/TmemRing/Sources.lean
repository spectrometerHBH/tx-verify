-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Ring
public import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Ring
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.Hw.Tcgen05.TcMmaResultLayout
public import Lemmas.Hw.Tcgen05.TcMmaSource
import Kernels.Fp16Gemm8192.Proof.Protocol.Core
import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Cover
import Kernels.Fp16Gemm8192.Proof.Protocol.OutputRing.Order
import Kernels.Fp16Gemm8192.Proof.Protocol.TmemRing.Order
import Kernels.Fp16Gemm8192.Proof.Safety.Sync
import Kernels.Fp16Gemm8192.Proof.Region

public section

/-! # The values of the accumulator ring -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.V5 PTX.Proof TcMma
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- An MMA of the kernel is an MMA thread's, of the operands `mmaSpec` of its CTA and warp. -/
theorem mma_spec (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {i : EvId}
    {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i d s acc mask) :
    ∃ sl j : Nat, s = InputRing.mmaSpec L (i.1 / L.block) (i.1 % L.block / 32) sl j := by
  obtain ⟨pc, he⟩ := hi
  obtain ⟨g, k⟩ := i
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨-, sl, j, -, -, -, hs, -⟩ := ht.mma_issue hg he hσ rfl
  exact ⟨sl.val, j.val, hs⟩

/-- The pair layout is injective in the matrix coordinate. -/
theorem resultCell_inj {L : Launch} {cta w sl j base r c r' c' : Nat} {cell : Cell}
    (h1 : resultCell (InputRing.mmaSpec L cta w sl j) base r c = some cell)
    (h2 : resultCell (InputRing.mmaSpec L cta w sl j) base r' c' = some cell) :
    r = r' ∧ c = c' := by
  have hm : (InputRing.mmaSpec L cta w sl j).descriptor.m =
      128 * (InputRing.mmaSpec L cta w sl j).descriptor.group.size := rfl
  have hlo : (InputRing.mmaSpec L cta w sl j).lowCta ≠
      (InputRing.mmaSpec L cta w sl j).highCta := by
    simp [InputRing.mmaSpec]
  unfold resultCell at h1 h2
  simp only [hm, ↓reduceIte] at h1 h2
  split_ifs at h1 h2
  all_goals
    simp only [Option.some.injEq] at h1 h2
    subst h1
    simp only [InputRing.mmaSpec, InputRing.mmaDescriptor, CtaGroup.size, Cell.mk.injEq] at *
    obtain ⟨h3, h4, h5⟩ := h2
    constructor <;> omega

/-- **The kernel's MMA output layouts are injective.** -/
theorem layout_injective (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    LayoutInjective X := by
  intro i d s acc mask hi row col row' col' cell h1 h2
  obtain ⟨sl, j, rfl⟩ := mma_spec hX ht hi
  exact resultCell_inj (writeCell_resultCell h1) (writeCell_resultCell h2)

/-- **An MMA result of the kernel is a single-precision float.** -/
theorem result_f32 (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {i : EvId}
    {cell : Cell} {v : Value} (h : Result L Prod X i cell v) : ∃ r, v = .float .f32 r := by
  cases h with
  | overwrite hi _ _ ha =>
    obtain ⟨sl, j, rfl⟩ := mma_spec hX ht hi
    exact eval_f16 rfl (List.mem_singleton.mpr rfl) ha
  | accumulate hi _ _ _ _ ha =>
    obtain ⟨sl, j, rfl⟩ := mma_spec hX ht hi
    exact eval_f16 rfl (List.mem_singleton.mpr rfl) ha
  | accumulateStored hi _ _ _ _ ha =>
    obtain ⟨sl, j, rfl⟩ := mma_spec hX ht hi
    exact eval_f16 rfl (List.mem_singleton.mpr rfl) ha

/-- **Every value a Tensor Memory write of the kernel leaves is a single-precision float**: the
writes are MMAs, and a shift moves the value of a write. -/
theorem wrote_f32 (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {s : EvId}
    {cell : Cell} {v : Value} (h : Wrote L Prod X s cell v) : ∃ r, v = .float .f32 r := by
  have base : ∀ {s : EvId} {cell : Cell} {v : Value}, (Result L Prod X s cell v ∨
      StoreValue L X s cell v ∨ CpValue X s cell v) → ∃ r, v = .float .f32 r := by
    rintro s cell v (h | ⟨a, vals, sh, j, ⟨pc, he⟩, -⟩ |
      ⟨c, k, cta, ops, row, col, lane, ⟨pc, he⟩, -⟩)
    · exact result_f32 hX ht h
    · have hg := V5.Frame.lt_of_get hX he
      obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
      exact absurd rfl (ht.no_tc_st hg he hσ)
    · have hg := V5.Frame.lt_of_get hX he
      obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
      exact absurd rfl (ht.no_tc_cp hg he hσ)
  rcases h with h | h | h | ⟨src, fr, -, h⟩
  · exact base (.inl h)
  · exact base (.inr (.inl h))
  · exact base (.inr (.inr h))
  · exact base h

/-- **The accumulator ring's values** (`TmemWords`). -/
theorem tmemWords (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    TmemWords L X :=
  ⟨layout_injective hX ht, fun _ _ _ h => wrote_f32 hX ht h⟩
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The cells of the accumulator ring -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof TcMma
noncomputable section
namespace TmemRing
variable {L : Launch}
/-- The result layout of the kernel's MMAs: the full-datapath layout of the CTA pair. -/
theorem resultCell_mma {cta w s j row col : Nat} :
    resultCell (InputRing.mmaSpec L cta w s j) (256 * (w % 2)) row col =
      if row < 256 ∧ col < 256 then
        some ⟨cta / 2 * 2 + row / 128, row % 128, 256 * (w % 2) + col⟩
      else none := by
  have hw : w % 2 < 2 := Nat.mod_lt _ (by decide)
  have hv : Valid InputRing.mmaDescriptor := by decide
  have h1 : 256 * (w % 2) / 2 ^ 16 = 0 := by omega
  have h2 : 256 * (w % 2) % 2 ^ 16 = 256 * (w % 2) := by omega
  unfold resultCell
  simp only [InputRing.mmaSpec, h1, h2, CtaGroup.size, LaneAligned, resultColumns,
    InputRing.mmaDescriptor] at hv ⊢
  by_cases hr : row < 256 <;> by_cases hc : col < 256
  · have h3 : 256 * (w % 2) + 256 ≤ 512 := by omega
    simp only [hv, hr, hc, true_or, and_self, h3, ↓reduceIte]
    by_cases hlo : row < 128
    · simp [hlo, show row / 128 = 0 by omega]
    · simp [hlo, show row / 128 = 1 by omega]
  all_goals simp [hr, hc]

/-- **The cell an MMA writes.** -/
theorem writeCell_mma {cta w s j row col : Nat} {cell : Cell}
    (h : writeCell (InputRing.mmaSpec L cta w s j) (256 * (w % 2)) (List.replicate 8 0) row col =
      some cell) :
    row < 256 ∧ col < 256 ∧
      cell = ⟨cta / 2 * 2 + row / 128, row % 128, 256 * (w % 2) + col⟩ := by
  have h1 := writeCell_resultCell h
  rw [resultCell_mma] at h1
  split_ifs at h1 with hrc
  · exact ⟨hrc.1, hrc.2, (Option.some.inj h1).symm⟩

/-- **An MMA writes each cell of its rows and columns.** -/
theorem writeCell_mma_of {cta w s j row col : Nat} (hr : row < 256) (hc : col < 256) :
    writeCell (InputRing.mmaSpec L cta w s j) (256 * (w % 2)) (List.replicate 8 0) row col =
      some ⟨cta / 2 * 2 + row / 128, row % 128, 256 * (w % 2) + col⟩ := by
  have hrc := resultCell_mma (L := L) (cta := cta) (w := w) (s := s) (j := j) (row := row)
    (col := col)
  simp only [hr, hc, and_self, ↓reduceIte] at hrc
  unfold writeCell
  have hm : OutputMaskValid (InputRing.mmaSpec L cta w s j).descriptor.group
      (List.replicate 8 0) := by
    simp [OutputMaskValid, InputRing.mmaSpec, InputRing.mmaDescriptor, CtaGroup.size]
  simp only [hm, not_true_eq_false, ↓reduceIte, hrc, Option.bind_eq_bind, Option.bind_some]
  have hl : (row / ((InputRing.mmaSpec L cta w s j).descriptor.m /
      (InputRing.mmaSpec L cta w s j).descriptor.group.size) * 128 + row % 128) / 32 < 8 := by
    simp only [InputRing.mmaSpec, InputRing.mmaDescriptor, CtaGroup.size]
    omega
  rw [List.getElem?_replicate_of_lt hl]
  simp
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The sources of the Tensor Memory loads -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier TcMma
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An MMA of the kernel: an MMA thread's, of the operands `mmaSpec`, at its warp's buffer. -/
theorem mma_shape (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {i : EvId}
    {d : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat} (hi : X.MmaIssue i d s acc mask) :
    (i.1 % L.block / 32 = 8 ∨ i.1 % L.block / 32 = 9) ∧ i.1 / L.block % 2 = 0 ∧
      d = 256 * (i.1 % L.block / 32 % 2) ∧ mask = List.replicate 8 0 ∧
      ∃ sl j : Nat, s = InputRing.mmaSpec L (i.1 / L.block) (i.1 % L.block / 32) sl j := by
  obtain ⟨pc, he⟩ := hi
  obtain ⟨g, k⟩ := i
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨hw, hlead, -⟩ := ht.mma_acc_batch hg he hσ rfl
  obtain ⟨hd, hm⟩ := ht.mma_dst hg he hσ rfl
  exact ⟨hw, hlead, hd, hm, mma_spec hX ht ⟨pc, he⟩⟩

/-- **The writers of a buffer's cell are its producer's MMAs.** An MMA writing a cell of CTA
`2 c` or `2 c + 1` at a column of buffer `j` is the producer's. -/
theorem writer_producer (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    {c : Nat} {j : Fin 2} {i : EvId} {cell : Cell} (hc : X.MmaCell i cell)
    (hcta : cell.cta / 2 = c) (hcol : cell.column / 256 = j.val) :
    i.1 = producer L X c j ∧ ∃ d s acc mask, X.MmaIssue i d s acc mask ∧
      d = 256 * j.val ∧ mask = List.replicate 8 0 ∧
      ∃ sl jj : Nat, s = InputRing.mmaSpec L (2 * c) (8 + j.val) sl jj := by
  obtain ⟨d, s, acc, mask, row, col, hi, hw⟩ := hc
  obtain ⟨hw89, hlead, rfl, rfl, sl, jj, rfl⟩ := mma_shape hX ht hi
  obtain ⟨hr, hcl, rfl⟩ := writeCell_mma hw
  simp only at hcta hcol
  have hj := j.isLt
  have hgc : i.1 / L.block = 2 * c := by omega
  have hgw : i.1 % L.block / 32 = 8 + j.val := by omega
  have hprod : producerThread L c j i.1 = true := by
    simp only [producerThread, decide_eq_true_eq]
    exact ⟨hgc, hgw⟩
  obtain ⟨pc, he⟩ := hi
  obtain ⟨g, k⟩ := i
  simp only at hgc hgw hprod hw89 hlead ⊢
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he (by simp)
  obtain ⟨-, -, hbatch⟩ := ht.mma_acc_batch hg he hσ rfl
  obtain ⟨jp, pcp, pp, acqp, scp, -, hep⟩ := exists_okPoll (X := X) (g := g) (k := k)
    (m := Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, false⟩) (by omega)
  have hempty : Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, false⟩ =
      (slot L c j).empty 0 := by
    simp only [slot, hgc]
    congr 2
    omega
  rw [hempty] at hep
  refine ⟨producer_eq hX ht hprod hep, _, _, acc, _, ⟨pc, he⟩, by omega, rfl, sl, jj, ?_⟩
  rw [hgc, hgw]

/-- **The producer has an MMA before its first accumulator commit**, once a consumer has polled
its full barrier successfully: the poll observed a commit notification of the producer, and an
accumulator commit follows an MMA of its thread. -/
theorem first_mma (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {c : Nat} {j : Fin 2} {b : Fin 256} {jw pc p : Nat} {acq : Bool}
    {sc : MbarScope}
    (hew : X.get (consumerOf L c j b, jw) =
      some ⟨pc, .wait ((slot L c j).full ((slot L c j).owner b)) p true acq sc⟩) :
    ∃ k0 pc0 d0 s0 a0 m0, X.get (producer L X c j, k0) = some ⟨pc0, .tc (.mma d0 s0 a0 m0)⟩ ∧
      ((X.tr (producer L X c j)).take k0).countP (commitsTo ((slot L c j).full 0)) = 0 := by
  classical
  obtain ⟨jr, r, -, -, -, -, -, hfl⟩ := cons_poll hpre hX ht hew
  have hpos : 0 < ((X.objects ((slot L c j).full ((slot L c j).owner b))).take jr).countP
      isArrival := by omega
  obtain ⟨x, hxm, hxn⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨jc, pcc, spc, -, hcm, hmb, -⟩ := notify_commit hpre hX ht (List.mem_of_mem_take hxm) hxn
  have hex : ∃ i, ∃ pc sp, X.get (producer L X c j, i) = some ⟨pc, .tc (.commit sp)⟩ ∧
      sp.mbar = (slot L c j).full 0 := ⟨jc, pcc, spc, hcm, hmb⟩
  obtain ⟨pc1, sp1, he1, hm1⟩ := Nat.find_spec hex
  have hmin := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
  have hP := producer_thread (X := X) hpre c j
  simp only [producerThread, decide_eq_true_eq] at hP
  have hg := V5.Frame.lt_of_get hX he1
  obtain ⟨d1, hσ1⟩ := V5.Frame.event_state ht.sound hX ht.tracked he1 (by simp)
  have hj := j.isLt
  obtain ⟨k0, pc0, d0, s0, a0, m0, hk0, he0⟩ := ht.acc_commit_mma hg he1 hσ1 rfl (by
    rw [hm1]
    simp only [slot, Fin.val_zero, Nat.add_zero, hP.1]
    congr 2
    omega)
  refine ⟨k0, pc0, d0, s0, a0, m0, he0, ?_⟩
  rw [List.countP_eq_zero]
  intro e hmem hce
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hmem
  rw [List.length_take] at hi
  have hget : X.get (producer L X c j, i) = some e := by
    show (X.tr _)[i]? = some e
    rw [← hgi, List.getElem?_eq_getElem (by simp only; omega), List.getElem_take]
  obtain ⟨pce, kd⟩ := e
  unfold commitsTo at hce
  split at hce
  · rename_i sp hkd
    simp only at hkd
    subst hkd
    exact hmin i (by omega) ⟨pce, sp, hget, of_decide_eq_true hce⟩
  · cases hce

/-- The cell of word `j` of a consumer's load of chunk `ch` of its buffer. -/
theorem load_cell {h ch j : Nat} (hw : h % L.block / 32 < 8) (hch : ch < 16) :
    tcDataCell32 L h (256 * (h % L.block / 32 / 4) + 16 * ch) j =
      ⟨h / L.block, h % L.block % 128, 256 * (h % L.block / 32 / 4) + 16 * ch + j⟩ := by
  simp only [tcDataCell32, laneBase, laneOf, Cell.mk.injEq, true_and]
  constructor
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- **The source of a Tensor Memory load's word**: the producer's last MMA of a batch up to the
load's tile. -/
theorem load_source (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hins : InstructionSafe L Prod X) (hlive : TmemLive L X)
    {e : EvId} {j : Nat} {cl : Cell} (hlc0 : LoadCell L X e j cl) :
    ∃ source value, ReadSource L X .ld source e cl ∧ Wrote L Prod X source cl value := by
  classical
  have hblock := hpre.block
  have hord := tmemOrdered hpre hX ht
  obtain ⟨h, k'⟩ := e
  obtain ⟨a, vals, sh, ⟨pcl, hel⟩, hj, hcl⟩ := hlc0
  have hh := V5.Frame.lt_of_get hX hel
  obtain rfl := ht.ld_shape hh hel
  have hlen := ht.ld_len hh hel
  obtain ⟨hw8, p, -, hkind, -⟩ := ht.tc_coll hh hel rfl
  obtain ⟨ch, hch, rfl⟩ : ∃ ch, ch < 16 ∧ a = 256 * (h % L.block / 32 / 4) + 16 * ch := by
    unfold TcCollKind at hkind
    split_ifs at hkind
    · obtain ⟨v, hv⟩ := hkind
      simp only [TcKind.ld.injEq] at hv
      exact ⟨p / 2, by omega, hv.1⟩
    all_goals exfalso; simp_all
  obtain ⟨dl, hσl⟩ := V5.Frame.event_state ht.sound hX ht.tracked hel (by simp)
  obtain ⟨-, htile, -⟩ := ht.cons_load hh hel hσl
  set c := h / L.block / 2 with hc
  set jb : Fin 2 := ⟨h % L.block / 32 / 4, by omega⟩ with hjb
  set b : Fin 256 := ⟨(h / L.block - 2 * c) * 128 + h % L.block % 128, by omega⟩ with hbdef
  have hb : consumerOf L c jb b = h := consumerOf_of rfl rfl
  set q := arrivals (Bar.loc L (2 * (h / L.block / 2)) ⟨.acc, h % L.block / 32 / 4, false⟩)
    ((X.tr h).take k') with hq
  have hfull' : Bar.loc L (h / L.block) ⟨.acc, h % L.block / 32 / 4, true⟩ =
      (slot L c jb).full ((slot L c jb).owner b) := by
    have hcta : 2 * c + b.val / 128 = h / L.block := by simp only [hbdef]; omega
    show _ = Bar.loc L (2 * c + b.val / 128) ⟨.acc, jb.val, true⟩
    rw [hcta]
  rw [hfull'] at htile
  obtain ⟨jw, pcw, pw, acqw, scw, -, hew, -⟩ := MbarRing.Poll.exists_nth (X := X) (g := h)
    (k := k') (m := (slot L c jb).full ((slot L c jb).owner b)) (n := q)
    (by omega)
  rw [← hb] at hew
  obtain ⟨k0, pc0, d0, s0, a0, m0, he0, hc0⟩ := first_mma hpre hX ht hew
  have hP := producer_thread (X := X) hpre c jb
  simp only [producerThread, decide_eq_true_eq] at hP
  set Pr := producer L X c jb with hPr
  have hfullP : Bar.loc L (Pr / L.block) ⟨.acc, Pr % L.block / 32 % 2, true⟩ =
      (slot L c jb).full 0 := by
    simp only [slot, Fin.val_zero, Nat.add_zero, hP.1]
    congr 2
    omega
  -- the source: the producer's last MMA of a batch up to the load's tile
  let Q : Nat → Prop := fun i => ∃ pc d s acc mask,
    X.get (Pr, i) = some ⟨pc, .tc (.mma d s acc mask)⟩ ∧
      ((X.tr Pr).take i).countP (commitsTo ((slot L c jb).full 0)) ≤ q
  have hQ0 : Q k0 := ⟨_, _, _, _, _, he0, by omega⟩
  have hlenP : ∀ i, Q i → i ≤ (X.tr Pr).length := fun i ⟨_, _, _, _, _, he, _⟩ => idx_le he
  have hQs : Q (Nat.findGreatest Q (X.tr Pr).length) := Nat.findGreatest_spec (hlenP k0 hQ0) hQ0
  have hmax : ∀ i, Q i → i ≤ Nat.findGreatest Q (X.tr Pr).length :=
    fun i hi => Nat.le_findGreatest (hlenP i hi) hi
  set ks := Nat.findGreatest Q (X.tr Pr).length
  obtain ⟨pcs, ds, ss, accs, masks, hes, hbs⟩ := hQs
  have hiss : X.MmaIssue (Pr, ks) ds ss accs masks := ⟨pcs, hes⟩
  obtain ⟨-, -, rfl, rfl, sl, jj, rfl⟩ := mma_shape hX ht hiss
  have hjv : jb.val = h % L.block / 32 / 4 := rfl
  have hc1 : h / L.block / 2 = Pr / L.block / 2 := by omega
  have hc2 : h % L.block / 32 / 4 = Pr % L.block / 32 % 2 := by omega
  have hdone : DoneBefore L X (Pr, ks) (h, k') :=
    (hord Pr ks h k' _ _ _ _ _ _ _ hiss ⟨pcl, hel⟩ hc1 hc2).1 (by rw [hfullP]; exact hbs)
  -- the cell
  have hcell := load_cell (L := L) (j := j) hw8 hch
  set cell := tcDataCell32 L h (256 * (h % L.block / 32 / 4) + 16 * ch) j
  have hmc : X.MmaCell (Pr, ks) cell := by
    refine ⟨_, _, _, _, b.val, 16 * ch + j, hiss, ?_⟩
    rw [writeCell_mma_of b.isLt (by omega), hcell]
    simp only [Option.some.injEq, Cell.mk.injEq, hbdef]
    refine ⟨by omega, by omega, by omega⟩
  obtain ⟨value, hres⟩ :=
    (hins.1 _ _ _ _ _ hiss).2 (hdone.done hX.tcCommit) cell hmc
  have hcl' : cl = cell := by rw [hcl, tcDataCell_s32x32b]
  rw [hcl'] at hcl ⊢
  have hlc : LoadCell L X (h, k') j cell := ⟨_, vals, _, ⟨pcl, hel⟩, hj, hcl⟩
  have hll := hlive (h, k') cell (.inr (.inl ⟨j, hlc⟩))
  have hne : (Pr, ks) ≠ (h, k') := by
    intro heq
    rw [heq, hel] at hes
    cases hes
  refine ⟨(Pr, ks), value, ⟨hne, .inl hmc, .inl (.inl hdone), ?_, ?_⟩, .inl hres⟩
  · -- every other writer of the cell is the producer's MMA, before the source or after the load
    intro other hwr
    rcases hwr with hm | ⟨a', vs, sh', jj', ⟨pc', hst⟩, -⟩ | ⟨c', cta, idx, ln, ⟨pc', hcp⟩, -⟩ |
      ⟨s', hsh, -⟩
    · obtain ⟨hoP, -⟩ := writer_producer hX ht hm (j := jb) (by rw [hcell]) (by
        rw [hcell]; simp only; omega)
      obtain ⟨g', k''⟩ := other
      simp only at hoP
      subst hoP
      obtain ⟨d', s', acc', mask', row', col', hi', -⟩ := hm
      obtain ⟨pc'', he''⟩ := hi'
      obtain ⟨-, -, rfl, rfl, sl', jj', rfl⟩ := mma_shape hX ht ⟨pc'', he''⟩
      by_cases hle : ((X.tr Pr).take k'').countP (commitsTo ((slot L c jb).full 0)) ≤ q
      · rcases Nat.lt_or_eq_of_le (hmax k'' ⟨_, _, _, _, _, he'', hle⟩) with hlt | heq
        · have hPl := V5.Frame.lt_of_get hX hes
          refine .inr (.inl (.inl (.inr ⟨⟨⟨hPl, hPl, rfl⟩, rfl⟩,
            .inl (.single (.inl (po_of_source_not_access rfl hlt (len_of_get hes)
            (by simp [he'', Event.acc])))), _, _, _, _,
            _, _, _, _, ⟨pc'', he''⟩, hiss, rfl, rfl, rfl, rfl, rfl⟩)))
        · exact .inl (by rw [heq])
      · refine .inr (.inr (.inl ((hord Pr k'' h k' _ _ _ _ _ _ _ ⟨pc'', he''⟩ ⟨pcl, hel⟩ hc1
          hc2).2 ?_)))
        rw [hfullP]
        omega
    · have hg := V5.Frame.lt_of_get hX hst
      obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hst (by simp)
      exact absurd rfl (ht.no_tc_st hg hst hσ)
    · have hg := V5.Frame.lt_of_get hX hcp
      obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hcp (by simp)
      exact absurd rfl (ht.no_tc_cp hg hcp hσ)
    · exact (Safety.no_shift hX ht hsh).elim
  · intro key r hr hcov rel hrel
    exact .inl (hll.2 key r hr hcov rel hrel)

/-- **Every register of every Tensor Memory load has a source** (the load clause of
`TcMma.SourceSafe`). -/
theorem loadSources (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hins : InstructionSafe L Prod X) (hlive : TmemLive L X) :
    ∀ e j cell, LoadCell L X e j cell →
      ∃ source value, ReadSource L X .ld source e cell ∧ Wrote L Prod X source cell value :=
  fun _ _ _ hlc => load_source hpre hX ht hins hlive hlc
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # A Tensor Memory load reads its tile's last MMA -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy MBarrier TcMma
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemRing
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The source of a Tensor Memory load's word is its tile's last MMA**: two events before the
producer's accumulator commit numbered by the load's tile. -/
theorem load_last (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hins : InstructionSafe L Prod X) (hlive : TmemLive L X)
    {h k' a : Nat} {vals : List Value} {sh : TcShape} (hld : X.TLd (h, k') a vals sh)
    {j : Nat}
    (hj : j < vals.length) :
    ∃ g jc m pcm dst sp acc mask cell value, g < L.threads ∧
      g / L.block = 2 * (h / L.block / 2) ∧ g % L.block / 32 = 8 + h % L.block / 32 / 4 ∧
      jc ≤ (X.tr g).length ∧ V5.Frame.stateAt (code L) X g jc = some (some (.inr (.mma m))) ∧
      m.site = .accCommit ∧
      ((X.tr g).take jc).countP
          (commitsTo (Bar.loc L (g / L.block) ⟨.acc, g % L.block / 32 % 2, true⟩)) =
        arrivals (Bar.loc L (2 * (h / L.block / 2)) ⟨.acc, h % L.block / 32 / 4, false⟩)
          ((X.tr h).take k') ∧
      X.get (g, jc - 2) = some ⟨pcm, .tc (.mma dst sp acc mask)⟩ ∧
      writeCell sp dst mask (128 * (h / L.block % 2) + h % L.block % 128)
        (a - 256 * (h % L.block / 32 / 4) + j) = some cell ∧
      X.async.mmaDone (g, jc - 2) = true ∧
      LoadCell L X (h, k') j cell ∧ ReadSource L X .ld (g, jc - 2) (h, k') cell ∧
      Wrote L Prod X (g, jc - 2) cell value := by
  classical
  have hblock := hpre.block
  have hord := tmemOrdered hpre hX ht
  obtain ⟨pcl, hel⟩ := hld
  have hh := V5.Frame.lt_of_get hX hel
  obtain rfl := ht.ld_shape hh hel
  have hlen := ht.ld_len hh hel
  obtain ⟨hw8, p, -, hkind, -⟩ := ht.tc_coll hh hel rfl
  obtain ⟨ch, hch, rfl⟩ : ∃ ch, ch < 16 ∧ a = 256 * (h % L.block / 32 / 4) + 16 * ch := by
    unfold TcCollKind at hkind
    split_ifs at hkind
    · obtain ⟨v, hv⟩ := hkind
      simp only [TcKind.ld.injEq] at hv
      exact ⟨p / 2, by omega, hv.1⟩
    all_goals exfalso; simp_all
  obtain ⟨dl, hσl⟩ := V5.Frame.event_state ht.sound hX ht.tracked hel (by simp)
  obtain ⟨-, htile, -⟩ := ht.cons_load hh hel hσl
  set c := h / L.block / 2 with hc
  set jb : Fin 2 := ⟨h % L.block / 32 / 4, by omega⟩ with hjb
  set b : Fin 256 := ⟨(h / L.block - 2 * c) * 128 + h % L.block % 128, by omega⟩ with hbdef
  have hb : consumerOf L c jb b = h := consumerOf_of rfl rfl
  set q := arrivals (Bar.loc L (2 * (h / L.block / 2)) ⟨.acc, h % L.block / 32 / 4, false⟩)
    ((X.tr h).take k') with hq
  have hfull' : Bar.loc L (h / L.block) ⟨.acc, h % L.block / 32 / 4, true⟩ =
      (slot L c jb).full ((slot L c jb).owner b) := by
    have hcta : 2 * c + b.val / 128 = h / L.block := by simp only [hbdef]; omega
    show _ = Bar.loc L (2 * c + b.val / 128) ⟨.acc, jb.val, true⟩
    rw [hcta]
  rw [hfull'] at htile
  obtain ⟨jw, pcw, pw, acqw, scw, -, hew, hcw⟩ := MbarRing.Poll.exists_nth (X := X) (g := h)
    (k := k')
    (m := (slot L c jb).full ((slot L c jb).owner b)) (n := q)
    (by omega)
  rw [← hb] at hew hcw
  have hP := producer_thread (X := X) hpre c jb
  simp only [producerThread, decide_eq_true_eq] at hP
  set Pr := producer L X c jb with hPr
  have hPl : Pr < L.threads := by
    have h1 := hP.1
    rw [hblock] at h1
    simp only [Launch.threads, hpre.grid, hblock, hc] at hh h1 ⊢
    omega
  -- the producer made `q + 1` accumulator commits
  set F := (slot L c jb).full ((slot L c jb).owner b) with hF
  obtain ⟨jr, r, -, -, -, -, -, hfl⟩ := cons_poll hpre hX ht hew
  rw [hcw] at hfl
  have hnd : (X.objects F).Nodup := List.Nodup.of_map _ (hX.tma.2.2.1 F).1.1
  have hNnd : (((X.objects F).take jr).filter isArrival).Nodup :=
    (hnd.sublist (List.take_sublist _ _)).filter _
  let f : Record Ref → Nat := fun x => match x.id with
    | .async i _ => i.2
    | _ => 0
  have hcnt := MbarRing.Slot.length_le_countP_take _ hNnd (X.tr Pr)
    (commitsTo ((slot L c jb).full 0)) (X.tr Pr).length f ?_ ?_
  rotate_left
  · intro x hx
    obtain ⟨hxt, hxn⟩ := List.mem_filter.mp hx
    obtain ⟨jc, pcc, sp, hid, hcm, hmb, -⟩ :=
      notify_commit hpre hX ht (List.mem_of_mem_take hxt) hxn
    have hfx : f x = jc := by simp only [f, hid]
    rw [hfx]
    refine ⟨(List.getElem?_eq_some_iff.mp hcm).1, ?_⟩
    change (X.get (producer L X c jb, jc)).any _ = true
    rw [hcm]
    simp [commitsTo, hmb]
  · intro x hx y hy hxy
    obtain ⟨hxt, hxn⟩ := List.mem_filter.mp hx
    obtain ⟨hyt, hyn⟩ := List.mem_filter.mp hy
    obtain ⟨jc, -, -, hid, -⟩ := notify_commit hpre hX ht (List.mem_of_mem_take hxt) hxn
    obtain ⟨jc', -, -, hid', -⟩ := notify_commit hpre hX ht (List.mem_of_mem_take hyt) hyn
    have h1 : f x = jc := by simp only [f, hid]
    have h2 : f y = jc' := by simp only [f, hid']
    rw [h1, h2] at hxy
    subst hxy
    exact hX.record_eq (List.mem_of_mem_take hxt) (List.mem_of_mem_take hyt) (hid.trans hid'.symm)
  rw [List.take_length, ← List.countP_eq_length_filter] at hcnt
  obtain ⟨jc, xc, hxc, hxcp, hcjc⟩ := MbarRing.Slot.exists_nth_countP
    (commitsTo ((slot L c jb).full 0)) (xs := X.tr Pr) (c := q) (by rw [hF] at hcnt; omega)
  obtain ⟨spc, hkc, hmbc⟩ := InputRing.commitsTo_form hxcp
  have hjcl : jc < (X.tr Pr).length := (List.getElem?_eq_some_iff.mp hxc).1
  obtain ⟨dc, hσc⟩ :=
    V5.Frame.event_state ht.sound hX ht.tracked hxc (by rintro pc f rfl; cases hkc)
  obtain ⟨mc, rfl, -, hcs⟩ := ht.commit_spec hPl hxc hσc hkc
  have hfullP : Bar.loc L (Pr / L.block) ⟨.acc, Pr % L.block / 32 % 2, true⟩ =
      (slot L c jb).full 0 := by
    simp only [slot, Fin.val_zero, Nat.add_zero, hP.1]
    congr 2
    omega
  have hacs : mc.site = .accCommit := by
    rcases hcs with ⟨s, -, hsp⟩ | ⟨hs, -⟩
    · exfalso
      rw [hsp] at hmbc
      simp only [slot, Bar.loc, Bar.off, Fin.val_zero, Nat.add_zero, Loc.mk.injEq] at hmbc
      have := s.isLt
      omega
    · exact hs
  obtain ⟨hj2, -, ⟨pcm, dst, sp, acc, mask, hem⟩, ⟨pcc1, spc1, hec1⟩, -⟩ :=
    ht.acc_commit_last hPl hjcl.le hσc hacs
  set K := jc - 2 with hK
  have hiss : X.MmaIssue (Pr, K) dst sp acc mask := ⟨pcm, hem⟩
  obtain ⟨-, -, rfl, rfl, sl, jj, rfl⟩ := mma_shape hX ht hiss
  have hjv : jb.val = h % L.block / 32 / 4 := rfl
  have hc1 : h / L.block / 2 = Pr / L.block / 2 := by omega
  have hc2 : h % L.block / 32 / 4 = Pr % L.block / 32 % 2 := by omega
  have hKq : ((X.tr Pr).take K).countP (commitsTo ((slot L c jb).full 0)) ≤ q := by
    rw [← hcjc]
    exact OutputRing.countP_take_mono _ _ (by omega)
  have hdone : DoneBefore L X (Pr, K) (h, k') :=
    (hord Pr K h k' _ _ _ _ _ _ _ hiss ⟨pcl, hel⟩ hc1 hc2).1 (by rw [hfullP]; exact hKq)
  -- the cell
  have hcell := load_cell (L := L) (j := j) hw8 hch
  set cell := tcDataCell32 L h (256 * (h % L.block / 32 / 4) + 16 * ch) j
  have hwc : writeCell (InputRing.mmaSpec L (Pr / L.block) (Pr % L.block / 32) sl jj)
      (256 * (Pr % L.block / 32 % 2)) (List.replicate 8 0) b.val (16 * ch + j) = some cell := by
    rw [writeCell_mma_of b.isLt (by omega), hcell]
    simp only [Option.some.injEq, Cell.mk.injEq, hbdef]
    refine ⟨by omega, by omega, by omega⟩
  have hmc : X.MmaCell (Pr, K) cell := ⟨_, _, _, _, b.val, 16 * ch + j, hiss, hwc⟩
  obtain ⟨value, hres⟩ :=
    (hins.1 _ _ _ _ _ hiss).2 (hdone.done hX.tcCommit) cell hmc
  have hlc : LoadCell L X (h, k') j cell := ⟨_, vals, _, ⟨pcl, hel⟩, hj, by rw [tcDataCell_s32x32b]⟩
  have hll := hlive (h, k') cell (.inr (.inl ⟨j, hlc⟩))
  have hne : (Pr, K) ≠ (h, k') := by
    intro heq
    rw [heq, hel] at hem
    cases hem
  refine ⟨Pr, jc, mc, pcm, _, _, acc, _, cell, value, hPl, by omega, by omega, hjcl.le, hσc,
    hacs, ?_, hem, ?_, hdone.done hX.tcCommit, hlc, ⟨hne, .inl hmc, .inl (.inl hdone), ?_, ?_⟩,
    .inl hres⟩
  · rw [hfullP, hcjc]
  · have hbv : b.val = 128 * (h / L.block % 2) + h % L.block % 128 := by simp only [hbdef]; omega
    rw [← hbv, show 256 * (h % L.block / 32 / 4) + 16 * ch - 256 * (h % L.block / 32 / 4) + j =
      16 * ch + j by omega]
    exact hwc
  · -- every other writer of the cell is the producer's MMA, before the source or after the load
    intro other hwr
    rcases hwr with hm | ⟨a', vs, sh', jj', ⟨pc', hst⟩, -⟩ | ⟨c', cta, idx, ln, ⟨pc', hcp⟩, -⟩ |
      ⟨s', hsh, -⟩
    · obtain ⟨hoP, -⟩ := writer_producer hX ht hm (j := jb) (by rw [hcell]) (by
        rw [hcell]; simp only; omega)
      obtain ⟨g', k''⟩ := other
      simp only at hoP
      subst hoP
      obtain ⟨d', s', acc', mask', row', col', hi', -⟩ := hm
      obtain ⟨pc'', he''⟩ := hi'
      obtain ⟨-, -, rfl, rfl, sl', jj', rfl⟩ := mma_shape hX ht ⟨pc'', he''⟩
      by_cases hle : ((X.tr Pr).take k'').countP (commitsTo ((slot L c jb).full 0)) ≤ q
      · -- at most `q` commits before: at or before the task's last MMA
        have hk''K : k'' ≤ K := by
          by_contra hgt
          rcases Nat.lt_or_ge k'' (jc + 1) with h1 | h1
          · -- the two events after the last MMA are commits, not MMAs
            rcases (show k'' = jc - 1 ∨ k'' = jc by omega) with h2 | h2
            · rw [h2, hec1] at he''
              cases he''
            · have hx : X.get (Pr, jc) = some xc := hxc
              rw [h2, hx] at he''
              obtain rfl := Option.some.inj he''
              simp at hkc
          · have hm := OutputRing.countP_take_mono (commitsTo ((slot L c jb).full 0)) (X.tr Pr) h1
            rw [List.take_add_one, hxc, List.countP_append] at hm
            simp only [Option.toList_some, List.countP_singleton, hxcp, ↓reduceIte] at hm
            omega
        rcases Nat.lt_or_eq_of_le hk''K with hlt | heq
        · have hPl' := V5.Frame.lt_of_get hX hem
          refine .inr (.inl (.inl (.inr ⟨⟨⟨hPl', hPl', rfl⟩, rfl⟩,
            .inl (.single (.inl (po_of_source_not_access rfl hlt (len_of_get hem)
              (by simp [he'', Event.acc])))),
            _, _, _, _, _, _, _, _, ⟨pc'', he''⟩, hiss, rfl, rfl, rfl, rfl, rfl⟩)))
        · exact .inl (by rw [heq])
      · refine .inr (.inr (.inl ((hord Pr k'' h k' _ _ _ _ _ _ _ ⟨pc'', he''⟩ ⟨pcl, hel⟩ hc1
          hc2).2 ?_)))
        rw [hfullP]
        omega
    · have hg := V5.Frame.lt_of_get hX hst
      obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hst (by simp)
      exact absurd rfl (ht.no_tc_st hg hst hσ)
    · have hg := V5.Frame.lt_of_get hX hcp
      obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hcp (by simp)
      exact absurd rfl (ht.no_tc_cp hg hcp hσ)
    · exact (Safety.no_shift hX ht hsh).elim
  · intro key r hr hcov rel hrel
    exact .inl (hll.2 key r hr hcov rel hrel)
end TmemRing
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! # The value of the Tensor Memory base word -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain AsyncCopy
noncomputable section
set_option linter.unusedSectionVars false
variable [CodeParams]
namespace TmemAlloc
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **The base word holds the allocation's column** (`BaseValue`). -/
theorem baseValue (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : BaseValue L X := by
  intro g k pc a bs hrd hloc hsz
  have hg := V5.Frame.lt_of_get hX hrd
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hrd (by simp)
  obtain ⟨r, rfl⟩ := ht.read_role hg hrd hσ rfl
  obtain ⟨pca, pcw, col, h20, h21, hcol, hhb⟩ := ht.base_written hg hrd hσ
  refine ⟨pca, pcw, col, h20, h21, hcol, ?_⟩
  obtain ⟨hlen, hbytes⟩ := hX.rf (.thread (g, k)) a bs (.inl ⟨pc, hrd⟩)
  have hblen : ((Core.b32 col).toBytes.map some).length = 4 := by
    simp [Core.b32, Value.toBytes, Value.bytes]
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 4
  · have hcov : ({ loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 } : Acc).Covers
        (a.loc.at j) := by
      rw [hloc]
      exact ⟨rfl, rfl, by simp [Loc.at], by simp [Loc.at]; omega⟩
    have hh := hX.hidden (.thread (g, k)) a bs j (.thread (g / L.block * L.block, 21))
      { loc := ⟨.shared, g / L.block, L.sharedBase⟩, size := 4 } (Core.b32 col).toBytes
      (.inl ⟨pc, hrd⟩)
      (by omega) (.inl ⟨pcw, h21⟩) hcov (.direct (.inl hhb))
    have hb := hbytes j (by omega)
    revert hh hb
    cases hrf : X.rf (.thread (g, k)) j with
    | none => intro hh; exact hh.elim
    | some w' =>
      intro _ hb
      dsimp only at hb
      obtain ⟨a'', bs'', hw', hcov', hbj⟩ := hb
      have hw'' := hw'
      have hbase : Region.IsBase L (a.loc.at j) := by
        rw [hloc]
        exact ⟨rfl, by simp [Loc.at], by simp [Loc.at]; omega⟩
      rcases Region.regions hpre hX ht (Execution.MemWrites.intent hw') hcov' hbase.1 with
        ⟨hst, -⟩ | ⟨hst, -⟩ | ⟨hst, -⟩ | ⟨-, e', rfl⟩
      · exfalso
        obtain ⟨-, h1, -⟩ := hst
        obtain ⟨-, -, h2⟩ := hbase
        omega
      · exfalso
        obtain ⟨-, h1, -⟩ := hst
        obtain ⟨-, -, h2⟩ := hbase
        omega
      · exfalso
        obtain ⟨-, h1, -⟩ := hst
        obtain ⟨-, -, h2⟩ := hbase
        omega
      · obtain ⟨g', k'⟩ := e'
        obtain hw' | ⟨old, pcr, hr⟩ := hw''
        swap
        · exact (Safety.no_rmw hX ht hr).elim
        have hacc : X.Access (g', k') a'' true := .inr (.inl ⟨bs'', hw', rfl⟩)
        obtain ⟨hct, hcase⟩ := Region.base_access hX ht hacc hcov' hbase
        rcases hcase with ⟨-, h0, rfl, -⟩ | ⟨h, -⟩
        · have hlc : (a.loc.at j).cta = g / L.block := by rw [hloc]; rfl
          have hg' : g' = g / L.block * L.block := by
            have := Nat.div_add_mod g' L.block
            rw [h0] at this
            rw [← hct, hlc, Nat.add_zero, Nat.mul_comm] at this
            exact this.symm
          subst hg'
          obtain ⟨pcx, hx⟩ := hw'
          rw [h21] at hx
          simp only [Option.some.injEq, Event.mk.injEq, Kind.wr.injEq] at hx
          obtain ⟨-, rfl, rfl⟩ := hx
          have hjl : j < ((Core.b32 col).toBytes).length := by
            simp [Core.b32, Value.toBytes, Value.bytes]; omega
          rw [hbj, List.getElem?_map, List.getElem?_eq_getElem hjl]
          simp only [wbyte, Loc.at, hloc, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hjl,
            Option.map_some]
        · cases h
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
end TmemAlloc
end
end PTX.Kernels.Fp16Gemm8192.Proof
