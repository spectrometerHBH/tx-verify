-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Hw.Tcgen05.TcMmaResultLayout
public import Lemmas.Hw.Tmem.PairProtocol
public import Lemmas.Exec.Order.OrderBaseCausality
public import Lemmas.Hw.Cluster.ClusterBarrierExecution
public import Lemmas.Kernel.SharedLifetime
import Lemmas.V5.Cert.StaticSafe
import Kernels.Fp16Gemm8192.Proof.Safety.Sync
import Kernels.Fp16Gemm8192.Proof.Support

public section

section
/-! # The source and resource branches of `Unsafe`, from the interface

* The kernel's `tcgen05` instructions use one CTA group (`tc_group_uniform`, a fact of the
  program text).
* The kernel's two assumptions declare no execution undefined (`no_assumption_ub`).
* No register request is unsafe (`no_reg_unsafe`): every thread issues one request, its warp's
  (`ThreadFacts.reg_event`), as its first, so it has no previous request whose count its
  direction must agree with.
* The lanes of a warp make the same request (`no_setMaxReg_divergent`).
* No thread exits short of its warpgroup's register request (`no_setMaxReg_exited`): a thread
  exits only after its own request (`reg_ops`, `exit_event_state`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The kernel's `tcgen05` instructions agree on their CTA group. -/
theorem tc_group_uniform : kernel.TcGroupUniform := kernel_groupUniform

/-- The kernel's assumptions declare no execution undefined. -/
theorem no_assumption_ub : ¬ ∃ a ∈ Prod, a.ub L mem0 X := by
  simp [Assumptions.idealArith, Assumption.idealReal, Assumptions.clusterMbar,
    Assumption.clusterScopeMbarAt, Assumptions.pollAgree, Assumption.pollAgreeAt]

/-- The previous request count over a prefix without requests is the start. -/
theorem fold_no_req (start : Option Nat) :
    ∀ l : List Event, regOps l = 0 → l.foldl (fun old ev => match ev.kind with
      | .setMaxReg _ n _ => some n | _ => old) start = start
  | [], _ => rfl
  | e :: l, h => by
    rw [regOps, List.countP_cons] at h
    have hl : regOps l = 0 := by unfold regOps; omega
    have he : isSetMaxReg e = false := by
      cases hh : isSetMaxReg e
      · rfl
      · rw [hh] at h; simp at h
    obtain ⟨pc, k⟩ := e
    rw [List.foldl_cons]
    cases k <;> first | (simp [isSetMaxReg] at he; done) | exact fold_no_req start l hl

/-- A state in an exit stage has issued its register request. -/
theorem regOps_of_exit {d : ThreadD} (h : d.exitOff ≠ none) : d.regOps = 1 := by
  cases d with
  | inl p => exact absurd rfl h
  | inr r =>
    cases r with
    | cons c =>
      simp only [ThreadD.exitOff] at h
      simp only [ThreadD.regOps]
      split_ifs with hs
      · simp [Consumer.exitOff, hs] at h
      · rfl
    | _ => rfl

/-- **No register request is unsafe.** -/
theorem no_reg_unsafe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ¬ SetMaxNReg.Unsafe L X := by
  rintro ⟨e, pc, inc, n, inst, hreq, hu⟩
  have hg := V5.Frame.lt_of_get hX hreq
  obtain ⟨hrq, hops, -⟩ := ht.reg_event hg hreq
  have hord : ∀ f : EvId, SetMaxNReg.ordinal X f = regOps ((X.tr f.1).take f.2) := fun _ => rfl
  have hblock := hpre.block
  rcases hu with ⟨m, hm, -⟩ | hgrp | ⟨f, pc', inc', n', inst', hsg, hreq', hof, hne⟩ |
      ⟨hpos, -⟩
  · have hp : SetMaxNReg.prior X e = none := fold_no_req _ _ hops
    rw [hp] at hm
    cases hm
  · rw [hblock] at hgrp
    omega
  · obtain ⟨hrq', -, -⟩ := ht.reg_event (V5.Frame.lt_of_get hX hreq') hreq'
    obtain ⟨-, hwg⟩ := hsg
    rw [hblock] at hwg hrq hrq'
    have hw : (e.1 % 384 / 32 < 8 ↔ f.1 % 384 / 32 < 8) := by omega
    unfold regRequest at hrq hrq'
    by_cases h8 : e.1 % 384 / 32 < 8
    · simp only [h8, hw.mp h8, ↓reduceIte, Prod.mk.injEq] at hrq hrq'
      obtain ⟨rfl, rfl, rfl⟩ := hrq; obtain ⟨rfl, rfl, rfl⟩ := hrq'
      simp at hne
    · have h8' : ¬ f.1 % 384 / 32 < 8 := fun h' => h8 (hw.mpr h')
      simp only [h8, h8', ↓reduceIte, Prod.mk.injEq] at hrq hrq'
      obtain ⟨rfl, rfl, rfl⟩ := hrq; obtain ⟨rfl, rfl, rfl⟩ := hrq'
      simp at hne
  · rw [hord, hops] at hpos
    exact absurd hpos (by decide)

/-- **The lanes of a warp make the same register request**: the request's position is its
warp's (`ThreadFacts.reg_event`). -/
theorem no_setMaxReg_divergent (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    ¬ AlignedClass.setMaxReg.Divergent L kernel X := by
  intro hd
  obtain ⟨e, f, pc, pc', inc, inc', n, n', inst, inst', hw, he, hf, -, hne⟩ :=
    (AlignedClass.divergent_setMaxReg_iff L).mp hd
  obtain ⟨g, i⟩ := e
  obtain ⟨h, j⟩ := f
  obtain ⟨hrq, -⟩ := ht.reg_event (V5.Frame.lt_of_get hX he) he
  obtain ⟨hrq', -⟩ := ht.reg_event (V5.Frame.lt_of_get hX hf) hf
  have hwarp : g % L.block / 32 = h % L.block / 32 := hw.2
  rw [hwarp, ← hrq'] at hrq
  exact hne (congrArg Prod.fst hrq)

/-- **No thread exits short of its warpgroup's register request**: a thread exits only after its
own request, the first event of every thread. -/
theorem no_setMaxReg_exited (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) :
    ¬ AlignedClass.setMaxReg.Exited L kernel X := by
  intro hx
  obtain ⟨e, pc, inc, n, inst, hreq, h, j, pc', hh, -, hex, hle⟩ :=
    AlignedClass.exited_setMaxReg_old L hx
  have hg := V5.Frame.lt_of_get hX hreq
  obtain ⟨-, hops, -⟩ := ht.reg_event hg hreq
  have hord : ∀ f : EvId, SetMaxNReg.ordinal X f = regOps ((X.tr f.1).take f.2) := fun _ => rfl
  obtain ⟨d, hσ, hoff⟩ := ht.exit_event_state hh hex
  have h1 := ht.reg_ops hh hσ
  rw [regOps_of_exit hoff] at h1
  rw [hord, hord, h1, hops] at hle
  exact absurd hle (by decide)

/-- **No tensor transfer is out of bounds of a large-allocation map.** -/
theorem no_tensor_allocation_unsafe (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ¬ TensorAllocationUnsafe L mem0 X := by
  rw [tensorAllocationUnsafe_iff]
  rintro (⟨i, a, s, ⟨pc, he⟩, -, hoob, -⟩ | ⟨i, a, s, ⟨pc, he⟩, -, hoob, -⟩ |
    ⟨i, a, s, ⟨pc, he⟩, -⟩)
  · obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
    exact ht.tensor_bounds (V5.Frame.lt_of_get hX he) he hσ rfl hoob
  · obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
    exact ht.store_bounds (V5.Frame.lt_of_get hX he) he hσ rfl hoob
  · exact V5.Cert.noTensorPrefetch_of_scan hX (by decide +kernel) ⟨pc, he⟩

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The Tensor Memory conflict branches of `Unsafe`, from the interface

The only Tensor Memory writers are the MMAs (no store or copy is issued). An MMA of warp
`w ∈ {8, 9}` of a leader CTA writes columns `256 * (w % 2)` to `256 * (w % 2) + 255` of the
cluster's CTA pair (`ThreadFacts.mma_issue`, `mma_dst`), so a cell names the CTA pair and the
warp of every MMA that writes or accumulates it. The MMA is issued by its warp's elected lane: its
slot's full barrier was polled successfully before, and that poll follows the full-mask election
(`ThreadFacts.elected`), which elects the same lane everywhere (`ElectOk`). So two MMAs at one
cell are issued by one thread, in program order, on the same accumulator: a pipeline pair
(`TcMma.Pipelined`). This excludes `TcMma.WritesUnsafe` (`no_writes_unsafe`) and
`TcMma.ReadsUnsafe` (`no_reads_unsafe`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain TcMma

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The result cells of the kernel's MMAs name the issuer's CTA pair and its warp's buffer. -/
theorem result_cell {cta w sl j row col : Nat} {cell : Cell}
    (h : resultCell (InputRing.mmaSpec L cta w sl j) (256 * (w % 2)) row col = some cell) :
    cell.cta / 2 = cta / 2 ∧ cell.column / 256 = w % 2 := by
  have hm : (InputRing.mmaSpec L cta w sl j).descriptor.m =
      128 * (InputRing.mmaSpec L cta w sl j).descriptor.group.size := rfl
  unfold resultCell at h
  simp only [hm, ↓reduceIte] at h
  have hw : w % 2 < 2 := Nat.mod_lt _ (by decide)
  split_ifs at h with h1 h2
  all_goals
    simp only [Option.some.injEq] at h
    subst h
    simp only [InputRing.mmaSpec, InputRing.mmaDescriptor, CtaGroup.size] at h1 ⊢
    constructor <;> omega

/-- An MMA of the kernel: issued by an elected lane of warp 8 or 9 of a leader CTA, of its warp's
operands and buffer. -/
theorem mma_source (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {x : EvId} {dst : Nat} {s : OperandSpec} {acc : Bool} {mask : List Nat}
    (hi : X.MmaIssue x dst s acc mask) :
    x.1 < L.threads ∧ x.1 / L.block % 2 = 0 ∧
      (x.1 % L.block / 32 = 8 ∨ x.1 % L.block / 32 = 9) ∧
      (∃ sl j, s = InputRing.mmaSpec L (x.1 / L.block) (x.1 % L.block / 32) sl j) ∧
      dst = 256 * (x.1 % L.block / 32 % 2) ∧ mask = List.replicate 8 0 ∧
      ∃ j pc inst, X.Elect (x.1, j) pc 4294967295 inst (laneOf L x.1) := by
  obtain ⟨pc, he⟩ := hi
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨m, sl, j, rfl, -, hlead, hsp, hcnt⟩ := ht.mma_issue hg he hσ rfl
  obtain ⟨hdst, hmask⟩ := ht.mma_dst hg he hσ rfl
  have hw := ht.role_warp hg (List.getElem?_eq_some_iff.mp he).1.le hσ
  simp only [roleWarp] at hw
  obtain ⟨jp, ppc, pp, pacq, psc, -, hjp⟩ := exists_okPoll (X := X)
    (show 0 < okPolls ⟨.shared, x.1 / L.block, L.sharedBase + 8 + 8 * sl.val⟩
      ((X.tr x.1).take x.2) by omega)
  obtain ⟨dp, hσp⟩ := V5.Frame.event_state ht.sound hX ht.tracked hjp nofun
  have hloc : (⟨.shared, x.1 / L.block, L.sharedBase + 8 + 8 * sl.val⟩ : Loc) =
      Bar.loc L (x.1 / L.block) ⟨.input, sl.val, true⟩ := by
    simp only [Bar.loc, Bar.off, Nat.add_assoc]
  rw [hloc] at hjp
  obtain ⟨hpoll, -⟩ :=
    (ht.ring_event (V5.Frame.lt_of_get hX hjp) hjp hσp).wait ⟨.input, sl.val, true⟩ _
    _ _ _ _ rfl (show sl.val < 4 from sl.isLt)
  obtain ⟨mm, rfl⟩ : ∃ mm, dp = .inr (.mma mm) := hpoll
  obtain ⟨je, inst, leader, -, hje, hlane⟩ := ht.elected (r := .mma mm)
    (V5.Frame.lt_of_get hX hjp) hjp hσp
    rfl trivial
  refine ⟨hg, hlead, ?_, ⟨sl.val, j.val, hsp⟩, hdst, hmask, je, ?_⟩
  · exact hw.2
  · exact ⟨_, inst, hlane ▸ hje⟩

/-- Two MMAs at one cell are issued by one thread, on the same accumulator. -/
theorem same_cell_issuer (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {x y : EvId} {d d' : Nat} {s s' : OperandSpec} {acc acc' : Bool}
    {mask mask' : List Nat} (hx : X.MmaIssue x d s acc mask) (hy : X.MmaIssue y d' s' acc' mask')
    {r c r' c' : Nat} {cell : Cell} (hcx : resultCell s d r c = some cell)
    (hcy : resultCell s' d' r' c' = some cell) :
    x.1 = y.1 ∧ SameAccumulator d s d' s' := by
  obtain ⟨hgx, hlx, hwx, ⟨slx, jx, rfl⟩, rfl, -, ex, pcx, ix, hex⟩ := mma_source hX ht hx
  obtain ⟨hgy, hly, hwy, ⟨sly, jy, rfl⟩, rfl, -, ey, pcy, iy, hey⟩ := mma_source hX ht hy
  obtain ⟨cx1, cx2⟩ := result_cell hcx
  obtain ⟨cy1, cy2⟩ := result_cell hcy
  have hb := hpre.block
  have hcta : x.1 / 384 = y.1 / 384 := by rw [hb] at hlx hly hwx hwy cx1 cx2 cy1 cy2; omega
  have hw : x.1 % 384 / 32 = y.1 % 384 / 32 := by rw [hb] at hlx hly hwx hwy cx1 cx2 cy1 cy2; omega
  have hlane : laneOf L x.1 = laneOf L y.1 :=
    hX.elect.2.2 _ _ _ _ _ _ _ _ _ hex hey ⟨⟨hgx, hgy, by rw [hb]; exact hcta⟩, by
      rw [hb]; exact hw⟩
  simp only [laneOf, hb] at hlane
  rw [hb] at hlx hly hwx hwy cx1 cx2 cy1 cy2 ⊢
  have hxy : x.1 = y.1 := by omega
  refine ⟨hxy, by rw [hw], ?_⟩
  simp only [InputRing.mmaSpec, InputRing.mmaDescriptor, hcta, and_self]

/-- Two MMAs at one cell, in program order, are a pipeline pair. -/
theorem pipeline_of (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {x y : EvId} {d d' : Nat} {s s' : OperandSpec} {acc acc' : Bool}
    {mask mask' : List Nat} (hx : X.MmaIssue x d s acc mask) (hy : X.MmaIssue y d' s' acc' mask')
    {r c r' c' : Nat} {cell : Cell} (hcx : resultCell s d r c = some cell)
    (hcy : resultCell s' d' r' c' = some cell)
    (hlt : x.2 < y.2) : Pipelined L X .dWrite x .dWrite y := by
  obtain ⟨hxy, hsame⟩ := same_cell_issuer hpre hX ht hx hy hcx hcy
  obtain ⟨pcy, hey⟩ := hy
  have hlen := (List.getElem?_eq_some_iff.mp hey).1
  have hgy := V5.Frame.lt_of_get hX hey
  exact ⟨⟨⟨hxy ▸ hgy, hgy, by rw [hxy]⟩, by rw [hxy]⟩,
    .inl (.single (.inl (po_of_not_access hxy hlt hlen (by simp [hey, Event.acc])))), d, s, acc,
    mask, d', s', acc', mask', hx, ⟨pcy, hey⟩, hsame⟩

/-- Two MMAs at one cell are equal or a pipeline pair, one way or the other. -/
theorem pipeline_cases (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {x y : EvId} {d d' : Nat} {s s' : OperandSpec} {acc acc' : Bool}
    {mask mask' : List Nat} (hx : X.MmaIssue x d s acc mask) (hy : X.MmaIssue y d' s' acc' mask')
    {r c r' c' : Nat} {cell : Cell} (hcx : resultCell s d r c = some cell)
    (hcy : resultCell s' d' r' c' = some cell) :
    x = y ∨ Pipelined L X .dWrite x .dWrite y ∨ Pipelined L X .dWrite y .dWrite x := by
  have hxy := (same_cell_issuer hpre hX ht hx hy hcx hcy).1
  rcases Nat.lt_trichotomy x.2 y.2 with h | h | h
  · exact .inr (.inl (pipeline_of hpre hX ht hx hy hcx hcy h))
  · exact .inl (Prod.ext hxy h)
  · exact .inr (.inr (pipeline_of hpre hX ht hy hx hcy hcx h))

/-- A Tensor Memory write of the kernel is an MMA's. -/
theorem write_mma (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {w : EvId}
    {cell : Cell} (hw : TmemWrite L X w cell) :
    ∃ d s acc mask r c, X.MmaIssue w d s acc mask ∧ resultCell s d r c = some cell := by
  rcases hw with ⟨d, s, acc, mask, r, c, hi, hc⟩ | ⟨a, vals, sh, j, ⟨pc, he⟩, -⟩ |
      ⟨a, src, cta, idx, ⟨pc, he⟩, -⟩ | ⟨sp, hsh, -⟩
  · exact ⟨d, s, acc, mask, r, c, hi, writeCell_resultCell hc⟩
  · obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
    exact absurd rfl (ht.no_tc_st (V5.Frame.lt_of_get hX he) he hσ)
  · obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
    exact absurd rfl (ht.no_tc_cp (V5.Frame.lt_of_get hX he) he hσ)
  · exact (no_shift hX ht hsh).elim

/-- **No two Tensor Memory writes of a cell are unordered.** -/
theorem no_writes_unsafe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ¬ WritesUnsafe L X := by
  refine fun hn => hn fun x y cell hx hy => ?_
  obtain ⟨d, s, acc, mask, r, c, hix, hcx⟩ := write_mma hX ht hx
  obtain ⟨d', s', acc', mask', r', c', hiy, hcy⟩ := write_mma hX ht hy
  rcases pipeline_cases hpre hX ht hix hiy hcx hcy with h | h | h
  · exact .inl h
  · exact .inr (.inl (.inl (.inr h)))
  · exact .inr (.inr (.inl (.inr h)))

/-- **No accumulator read of a cell is unordered with a write of it.** The kernel's MMAs read
no Tensor Memory A operand and it issues no shift. -/
theorem no_reads_unsafe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ¬ ReadsUnsafe L X := by
  refine fun hn => hn (readsSafe_iff.mpr ⟨fun rd wr cell hr hw => ?_, fun rd wr cell hr hw => ?_,
    fun rd wr cell hr hw => ?_⟩)
  · obtain ⟨d', s', acc', mask', r', c', hiw, hcw⟩ := write_mma hX ht hw
    obtain ⟨d, s, mask, r, c, hir, hcr⟩ := hr
    rcases pipeline_cases hpre hX ht hir hiw hcr hcw with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inl (.inl (.inr h)))
  · obtain ⟨d, s, acc, mask, idx, b, hir, ha⟩ := hr
    obtain ⟨-, -, -, ⟨sl, j, rfl⟩, -⟩ := mma_source hX ht hir
    simp [aCell, InputRing.mmaSpec] at ha
  · obtain ⟨sp, hsh, -⟩ := hr
    exact (no_shift hX ht hsh).elim

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The Tensor Memory pair facts, from the interface

Warp 0 of each CTA allocates the 512 columns, relinquishes its permit and deallocates the base it
read from its CTA's base word, in that order (`ThreadFacts.warpOps`, `ThreadFacts.dealloc_base`);
the base word holds its CTA's allocated column (`BaseValue`), which is column 0, so a
deallocation frees column 0 (`dealloc_zero`). These are the library's pair facts of warp 0
(`pairFacts`), from which no CTA's history faults or leaves an allocation live
(`Tmem.Pair.no_resource_unsafe`, `Tmem.Pair.no_release_unsafe`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 Tmem.Pair

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A deallocation frees column 0, which its CTA's allocation at event 20 returned and its address
store at event 21 holds (OBJ-TMEM-ALLOC-RESULT). -/
theorem dealloc_zero (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hbv : BaseValue L X) {g k pc a n : Nat} {grp : CtaGroup}
    {dst : Option Loc} (hk : X.get (g, k) = some ⟨pc, .tc (.resource grp dst (.dealloc a n))⟩) :
    a = 0 := by
  have hg := V5.Frame.lt_of_get hX hk
  obtain ⟨-, pcr, ra, bs, hrd, hloc, hsz, hcol⟩ := ht.dealloc_base hg hk
  obtain ⟨pca, pcw, col, hal, h21, hcl, hbs⟩ := hbv _ _ _ _ _ hrd hloc hsz
  have hlen : 20 + 1 < (X.tr (g / L.block * L.block)).length := len_of_get h21
  obtain ⟨r, hr, hwi, hz⟩ := alloc_recorded hX (ht.warpOps hpre) (cta := g / L.block) (by
    rw [Nat.zero_mul, Nat.add_zero]
    exact hX.tmemPairBlocking.covered ⟨pca, _, _, _, hal, trivial⟩ hlen)
  simp only [Nat.zero_mul, Nat.add_zero] at hwi
  obtain ⟨base, hwa⟩ : ∃ base, r.action = .alloc 512 base := by
    obtain ⟨-, -, -, hreq, -⟩ := record_info hX (ht.warpOps hpre) hr
    have hev := ((hX.tmemPair.1 _).1 r hr).2.2.2.2.1 0
    rw [hwi, hal] at hev
    simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hev
    exact Tmem.Action.request_eq_alloc (hreq.trans hev.2.2.2.symm)
  have h0 := hz _ _ hwa
  subst h0
  have hst := hX.tmemPairResult _ _ _ _ _ hal _ r 0 hr hwi hwa _ _ _ h21
  have hc0 : col = 0 := by
    have h0 := congrArg List.head? hst
    simp only [Value.toBytes, Value.bytes, PTX.V5.Core.b32, List.head?_map,
      show (List.range 4).head? = some 0 from rfl, Option.map_some, Option.some.injEq,
      Value.byteAt, Prod.mk.injEq, Value.bits.injEq, true_and, and_true] at h0
    have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [hcol col hbs, hc0]
  rfl

/-- **The Tensor Memory pair facts of warp 0.** -/
theorem pairFacts (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hbv : BaseValue L X) : TmemPairFacts L X 0 where
  toTmemWarpOps := ht.warpOps hpre
  dealloc _ hk r hr col hra := by
    rw [dealloc_zero hpre hX ht hbv hk, (alloc_zero hX (ht.warpOps hpre) hr _ _ hra).2]
    rfl
  exit hg hw hk := ht.tmem_exit_at hg hw hk

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The commit branch of `Unsafe`, from the interface

A commit is the MMA thread's, on a leader CTA (`ThreadFacts.commit_spec`): a slot's commit to
its input empty barrier, or the accumulator commit to its buffer's full barrier, both with the
pair's mask, so they resolve as issued and target that barrier in both CTAs of the pair.

* The issue (`commit_issue_safe`): it resolves as issued, in a CTA group within the cluster.
  Its targets' initialization is the mbarrier branch's (`no_mbarUninit`).
* The CTA group's shared memory (`commit_group_lifetime`): each CTA of the pair started before the
  commit, as its thread 0's initialization of the barrier is published to the commit
  (`ThreadFacts.ring_initialized`, `started_of_published`), and if it exited, the commit happened
  before its exit, as the commit comes before the MMA thread's exit arrival (`ExitOrder`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 TcCommit

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An initialization published to an event by base causality: the initializer's completion
precedes the event's issue. -/
theorem started_of_published {init user : EvId} (hi : ∃ ev, X.get init = some ev)
    (hp : baseCausality L X init user) :
    ∃ start ev, start.1 / L.block = init.1 / L.block ∧ X.get start = some ev ∧
      LifetimeOrder L kernel Prod X (.thread start, true) (.thread user, false) := by
  obtain ⟨ev, he⟩ := hi
  exact ⟨init, ev, rfl, he, LifetimeOrder.of_baseCausality hp⟩

/-- A commit of the kernel: the MMA thread's, on a leader CTA, of one of its two specifications. -/
theorem commit_source (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {i : EvId}
    {s : Spec} (hc : X.Commit i s) :
    i.1 < L.threads ∧ i.1 / L.block % 2 = 0 ∧ (∃ ev, X.get i = some ev) ∧
      ∃ m : Mma.D, V5.Frame.stateAt (code L) X i.1 i.2 = some (some (.inr (.mma m))) ∧
      ((∃ sl : Fin 4, m.site = .commit sl ∧
          s = ⟨.two, ⟨.shared, i.1 / L.block, L.sharedBase + 40 + 8 * sl.val⟩, 3,
            i.1 / L.block / 2 * 2, 2⟩) ∨
        (m.site = .accCommit ∧ s = ⟨.two, ⟨.shared, i.1 / L.block,
          L.sharedBase + 8 * (i.1 % L.block / 32 % 2) + 72⟩, 3, i.1 / L.block / 2 * 2, 2⟩)) := by
  obtain ⟨pc, he⟩ := hc
  have hg := V5.Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨m, rfl, hlead, hsp⟩ := ht.commit_spec hg he hσ rfl
  exact ⟨hg, hlead, ⟨_, he⟩, m, hσ, hsp⟩

/-- The barrier a commit of the kernel notifies, by its specification: in every CTA, the table's
barrier at the specification's offset. -/
theorem commit_bar (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {i : EvId}
    {s : Spec} (hc : X.Commit i s) :
    ∃ b : Bar, b.Valid ∧ s.mbar = Bar.loc L (i.1 / L.block) b ∧ s.group = .two ∧ s.mask = 3 ∧
      s.clusterBase = i.1 / L.block / 2 * 2 ∧ s.clusterSize = 2 := by
  obtain ⟨-, -, -, m, -, ⟨sl, -, rfl⟩ | ⟨-, rfl⟩⟩ := commit_source hX ht hc
  · exact ⟨⟨.input, sl.val, false⟩, sl.isLt, by simp [Bar.loc, Bar.off, Nat.add_assoc], rfl, rfl,
      rfl, rfl⟩
  · refine ⟨⟨.acc, i.1 % L.block / 32 % 2, true⟩, Nat.mod_lt _ (by decide), ?_, rfl, rfl, rfl, rfl⟩
    simp only [Bar.loc, Bar.off]
    congr 1
    omega

/-- **A commit's issue is safe.** -/
theorem commit_issue_safe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {i : EvId} {s : Spec} (hc : X.Commit i s) :
    TcCommitIssueSafe L i s := by
  obtain ⟨hg, -, -, -, -, -⟩ := commit_source hX ht hc
  obtain ⟨b, hb, hmb, hgrp, hmask, hcb, hcs⟩ := commit_bar hX ht hc
  have hblock := hpre.block
  have hcl := hpre.cluster
  have hgrid := hpre.grid
  have hcta : i.1 / L.block < L.grid := by
    simp only [Launch.threads] at hg
    rw [hblock] at hg ⊢
    omega
  refine ⟨hg, ?_, ?_⟩
  · obtain ⟨grp, mb, mk, cb, cs⟩ := s
    simp only at hmb hgrp hmask hcb hcs
    subst hmb hgrp hmask hcb hcs
    unfold TcCommit.resolve
    split_ifs with hc'
    · simp only [clusterStart_eq hpre, clusterOfCta_eq hpre, clusterSizeOf_eq hpre]
    · exact absurd ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, hcta, rfl, hcta, rfl,
        by rw [clusterSizeOf_eq hpre]; show (3 : BitVec 16).toNat < 2 ^ 2; decide⟩ hc'
  · rw [hgrp, Launch.ctaGroup_two, rankOfCta_eq hpre, peerCta_eq hpre hcta (by omega),
      peerCta_eq hpre hcta (by omega)]
    simp

/-- **A commit's use of its CTA group's shared memory is safe**: each CTA of the group started
before the commit, and if it exited, the commit finished before one of its exits. -/
theorem commit_group_lifetime (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hex : ExitOrder L X) {i : EvId} {s : Spec} (hc : X.Commit i s)
    {peer : Nat} (hpeer : SameCtaGroup L s.group (i.1 / L.block) peer) :
    PeerSharedStarted L kernel Prod X (.thread i) peer ∧
      (CtaExited L X peer → SharedFinished L kernel Prod X (.thread i) peer) := by
  obtain ⟨hg, -, -, m, hσ, hsp⟩ := commit_source hX ht hc
  obtain ⟨pc0, he⟩ := id hc
  obtain ⟨b, hb, -, -, -, -, -⟩ := commit_bar hX ht hc
  have hblock := hpre.block
  obtain ⟨⟨-, hpg, hpc⟩, -⟩ := hpeer
  obtain ⟨pci, hinit, hpub⟩ := ht.ring_initialized hg he hσ hb hpg hpc.symm
  obtain ⟨start, sev, hsc, hse, hsw⟩ := started_of_published ⟨_, hinit⟩ hpub
  have hpb : peer * L.block / L.block = peer := by
    rw [Nat.mul_div_cancel _ (by rw [hblock]; decide)]
  refine ⟨⟨start, sev, V5.Frame.lt_of_get hX hse, by rw [hsc, hpb], hse, hsw⟩, fun hexit => ?_⟩
  have hgp : peer * L.block < L.threads := by
    simp only [Launch.threads]
    rw [hblock] at hpb ⊢
    nlinarith
  obtain ⟨fpc, hlast⟩ := hexit (peer * L.block) hgp hpb
  rw [List.getLast?_eq_getElem?] at hlast
  change X.get (peer * L.block, (X.tr (peer * L.block)).length - 1) = _ at hlast
  have hph : ThreadD.clPhase (.inr (.mma m)) ≤ 1 := by
    rcases hsp with ⟨sl, hs, -⟩ | ⟨hs, -⟩ <;> simp [ThreadD.clPhase, hs]
  have hhb := hex i (peer * L.block, (X.tr (peer * L.block)).length - 1) _ _ fpc he hσ hph
    (fun rel al h => by cases h) hlast ⟨hg, hgp, by rw [hpb]; exact hpc⟩
  exact ⟨⟨_, he⟩, _, fpc, hgp, hpb, hlast, CompletedBefore.of_baseCausality hhb⟩

/-- **No commit is unsafe.** -/
theorem no_commit_unsafe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : ¬ TcCommitUnsafe L X := by
  rintro ⟨i, s, hc, hn⟩
  exact hn (commit_issue_safe hpre hX ht hc)

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end

section
/-! # The Tensor Memory access branch of `Unsafe`, from the interface

The kernel's Tensor Memory accesses are its MMAs' accumulator writes and reads, in columns
`256 * (w % 2)` to `256 * (w % 2) + 255` of the cluster's CTA pair (`mma_source`, `result_cell`),
and its consumers' loads of sixteen words at column `256 * (w / 4) + 16 j` of their own CTA
(`ThreadFacts.tc_coll`, `data_loop`); no store, copy or shift is issued. Each is a role event of its
cluster.

*Allocation.* Thread 0 of each CTA of the cluster allocates at its event 20, which happens before
every role event of the cluster and has events past it (`ThreadFacts.alloc_before`), so it is
complete (`Tmem.Pair.Blocking`) and recorded in its CTA's history (`alloc_recorded`). The history
does not block, so the allocation is of all 512 columns at column 0 (`alloc_zero`): it covers the
access (`access_allocated`).

*Release.* The first deallocation after a covering allocation, or after its paired peer
allocation, is made by a lane of warp 0 of a CTA of the pair (`peer_pair`), past its thread's exit
wait (`ThreadFacts.dealloc_waited`); an MMA is observed complete and a load is finished by its wait
before it (`TmemExitDone`, `release_done`): in particular an MMA is complete before every release
of its accumulator's allocation (`mma_released`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety

open PTX PTX.V5 Tmem.Pair TcMma

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **An access of a role event's cluster pair, in its first 512 columns, is allocated.** -/
theorem access_allocated (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {e : EvId} {ev : Event} {r : Prologue.Role}
    (he : X.get e = some ev) (hσ : V5.Frame.stateAt (code L) X e.1 e.2 = some (some (.inr r)))
    {cell : Cell}
    (hcta : cell.cta / 2 = e.1 / L.block / 2) (hcol : cell.column < 512) :
    ∃ cta r, r ∈ X.tmemHistory cta ∧ Covers L X r cell.cta e cell.column := by
  have hblock := hpre.block
  have hgrid := hpre.grid
  have hg := V5.Frame.lt_of_get hX he
  have hT : cell.cta < L.grid := by
    have : e.1 / L.block < L.grid := (Nat.div_lt_iff_lt_mul (by omega)).mpr hg
    rw [hgrid] at this ⊢
    omega
  have hcl : L.clusterOfCta cell.cta = L.clusterOfCta (e.1 / L.block) := by
    simp only [clusterOfCta_eq hpre]
    omega
  obtain ⟨⟨pc, grp, dst, n, h20⟩, hlen, hhb⟩ :=
    ht.alloc_before (h := e.1) (j := e.2) he hσ hT hcl
  have hcov := hX.tmemPairBlocking.covered ⟨pc, _, _, _, h20, trivial⟩ (by simp only; omega)
  obtain ⟨rq, hrq, hev, hz⟩ := alloc_recorded hX (ht.warpOps hpre) (cta := cell.cta) (by
    rw [Nat.zero_mul, Nat.add_zero]
    exact hcov)
  simp only [Nat.zero_mul, Nat.add_zero] at hev
  obtain ⟨hc, -, -, hreq, -⟩ := record_info hX (ht.warpOps hpre) hrq
  have hget := ((hX.tmemPair.1 _).1 rq hrq).2.2.2.2.1 0
  rw [hev, h20] at hget
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hget
  obtain ⟨col, hwa⟩ := Tmem.Action.request_eq_alloc (hreq.trans hget.2.2.2.symm)
  obtain ⟨rfl, rfl⟩ := alloc_zero hX (ht.warpOps hpre) hrq _ _ hwa
  refine ⟨cell.cta, rq, hrq, Covers.own ⟨512, 0, hwa, hc.symm, Nat.zero_le _, by omega, ?_⟩⟩
  rw [hev]
  exact hhb

/-- An access's footprint: a role event of its cluster, at a cell of its cluster's CTA pair in
the first 512 columns. -/
theorem access_cell (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {e : EvId} {cell : Cell} (hacc : Access L X e cell) :
    (∃ ev r, X.get e = some ev ∧ V5.Frame.stateAt (code L) X e.1 e.2 = some (some (.inr r))) ∧
      cell.cta / 2 = e.1 / L.block / 2 ∧ cell.column < 512 := by
  have hblock := hpre.block
  -- an MMA's result cell
  have hmma : ∀ {d s acc mask r c}, X.MmaIssue e d s acc mask → resultCell s d r c = some cell →
      (∃ ev r, X.get e = some ev ∧ V5.Frame.stateAt (code L) X e.1 e.2 = some (some (.inr r))) ∧
        cell.cta / 2 = e.1 / L.block / 2 ∧ cell.column < 512 := by
    intro d s acc mask r c hi hc
    obtain ⟨-, -, hw, ⟨sl, j, rfl⟩, rfl, -⟩ := mma_source hX ht hi
    obtain ⟨c1, c2⟩ := result_cell hc
    obtain ⟨pc, hget⟩ := hi
    obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget nofun
    obtain ⟨m, -, -, rfl, -⟩ := ht.mma_issue (V5.Frame.lt_of_get hX hget) hget hσ rfl
    have := Nat.mod_lt (e.1 % L.block / 32) (show 0 < 2 by decide)
    exact ⟨⟨_, _, hget, hσ⟩, c1, by omega⟩
  rcases hacc with (⟨d, s, acc, mask, r, c, hi, hw⟩ | ⟨d, s, mask, r, c, hi, hc⟩ |
      ⟨d, s, acc, mask, idx, b, hi, ha⟩) | ⟨j, a, vals, sh, ⟨pc, hget⟩, hj, rfl⟩ |
      ⟨a, vals, sh, j, ⟨pc, hget⟩, -⟩ | ⟨a, src, cta, idx, ⟨pc, hget⟩, -⟩ | ⟨sp, hsh, -⟩ |
      ⟨sp, hsh, -⟩
  · exact hmma hi (writeCell_resultCell hw)
  · exact hmma hi hc
  · obtain ⟨-, -, -, ⟨sl, j, rfl⟩, -⟩ := mma_source hX ht hi
    simp [aCell, InputRing.mmaSpec] at ha
  · -- a load of sixteen words at its warp group's column of its chunk
    have hg := V5.Frame.lt_of_get hX hget
    obtain rfl := ht.ld_shape hg hget
    obtain ⟨c, hσ, -, hlen⟩ := ht.data_loop hg hget rfl
    have h16 := hlen pc a vals rfl
    obtain ⟨hw8, p, -, hkind, -⟩ := ht.tc_coll hg hget rfl
    have ha : a = 256 * (e.1 % L.block / 32 / 4) + 16 * (p / 2) ∧ p < 32 := by
      unfold TcCollKind at hkind
      split_ifs at hkind with h1 h2 h3 h4
      · obtain ⟨vals', hk⟩ := hkind
        simp only [TcKind.ld.injEq] at hk
        exact ⟨hk.1, h1⟩
      all_goals simp_all
    obtain ⟨rfl, hp⟩ := ha
    refine ⟨⟨_, _, hget, hσ⟩, rfl, ?_⟩
    simp only [tcDataCell_s32x32b, tcDataCell32]
    have : 256 * (e.1 % L.block / 32 / 4) + 16 * (p / 2) < 2 ^ 16 := by omega
    rw [Nat.mod_eq_of_lt this]
    omega
  · obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget nofun
    exact absurd rfl (ht.no_tc_st (V5.Frame.lt_of_get hX hget) hget hσ)
  · obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hget nofun
    exact absurd rfl (ht.no_tc_cp (V5.Frame.lt_of_get hX hget) hget hσ)
  · exact (no_shift hX ht hsh).elim
  · exact (no_shift hX ht hsh).elim

/-- A paired peer of a record of this kernel is in its CTA pair. -/
theorem peer_pair (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {q : WarpRequest × WarpRequest} (hq : q ∈ X.tmemPairing) : q.1.cta / 2 = q.2.cta / 2 := by
  obtain ⟨⟨⟨-, -, hc⟩, -⟩, -⟩ := (hX.tmemPair.2.1 q hq).1.2.2.2
  simpa only [clusterOfCta_eq hpre] using hc

/-- **An access is done before a release of its pair's allocation.** -/
theorem release_done (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hdone : TmemExitDone L X) {cta : Nat} {r : Requests}
    (hr : r ∈ X.tmemHistory cta) {e d : EvId} (hrel : ReleaseOf L X r d)
    (hc : e.1 / L.block / 2 = cta / 2) : TcMma.CompletedBefore L X e d := by
  have hblock := hpre.block
  obtain ⟨hlc, -⟩ := record_info hX (ht.warpOps hpre) hr
  -- the release: a deallocation of a lane of warp 0 of a CTA of the pair
  have hd : ∃ s : Requests, s.own.cta / 2 = cta / 2 ∧ s.own.warp = 0 ∧ OwnRelease L X s d := by
    rcases hrel with h | ⟨q, hq, s, hs, hpair, h⟩
    · exact ⟨r, by rw [hlc], (record_info hX (ht.warpOps hpre) hr).2.1, h⟩
    · refine ⟨s, ?_, (record_info hX (ht.warpOps hpre) hs).2.1, h⟩
      have hp := peer_pair hpre hX hq
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2, ← hlc, ← h1, hp]
      · rw [← h2, ← hlc, ← h1, hp]
  obtain ⟨s, hwc, hw0, n, base, pc, -, ⟨grp, hget⟩, hlane⟩ := hd
  have hdg := V5.Frame.lt_of_get hX hget
  have hEW := ht.dealloc_waited hdg hget
  have hdcta : d.1 / L.block = s.own.cta := by
    rcases hlane with ⟨lane, hd1, -⟩ | ⟨h, -⟩
    · simp only [WarpRequest.event, hw0] at hd1
      have := lane.isLt
      rw [hd1, hblock]
      omega
    · exact h
  have hdc : d.1 / L.block / 2 = e.1 / L.block / 2 := by
    clear hlane
    rw [hdcta, hc, hwc]
  refine ⟨fun ⟨a, vals, sh, hld⟩ => hdone.2 e d a vals sh _ hld hget hEW hdc,
    fun ⟨a, vals, sh, ⟨pcs, hst⟩⟩ => ?_, fun hasync => ?_⟩
  · obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hst nofun
    exact absurd rfl (ht.no_tc_st (V5.Frame.lt_of_get hX hst) hst hσ)
  · rcases hasync with ⟨dm, s, acc, mask, hmma⟩ | ⟨cp, pcc, hcp⟩ | ⟨sp, hsh⟩
    · exact hdone.1 e d dm s acc mask _ hmma hget hEW hdc
    · obtain ⟨dd, hσ⟩ := V5.Frame.event_state ht.sound hX ht.tracked hcp nofun
      exact absurd rfl (ht.no_tc_cp (V5.Frame.lt_of_get hX hcp) hcp hσ)
    · exact (no_shift hX ht hsh).elim

/-- A record covering a cell, by its own allocation event or through its paired peer allocation,
is of the cell's CTA. -/
theorem covers_key (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {cta owner col : Nat} {r : Requests} {e : EvId}
    (hr : r ∈ X.tmemHistory cta) (hcov : Covers L X r owner e col) : owner = cta := by
  obtain ⟨hlc, -⟩ := record_info hX (ht.warpOps hpre) hr
  obtain ⟨-, -, -, hown, -⟩ := hcov
  rw [hown, hlc]

/-- **No Tensor Memory access is unallocated or outlives its allocation.** -/
theorem no_access_unsafe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hdone : TmemExitDone L X) :
    ¬ AccessUnsafe L X := by
  refine fun hn => hn fun e cell hacc => ?_
  obtain ⟨⟨ev, r, he, hσ⟩, hcta, hcol⟩ := access_cell hpre hX ht hacc
  refine ⟨access_allocated hpre hX ht he hσ hcta hcol,
    fun key rq hrq hcov d hrel => ?_⟩
  have hk := covers_key hpre hX ht hrq hcov
  exact .inl (release_done hpre hX ht hdone hrq hrel (by rw [← hk]; omega))

/-- **An MMA is complete before every release of an allocation covering its accumulator** (the
accumulators' lifetimes of the MMA instruction branch). -/
theorem mma_released (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hdone : TmemExitDone L X) :
    ∀ i d sp acc mask row col cell, X.MmaIssue i d sp acc mask →
      resultCell sp d row col = some cell → ∀ key r, r ∈ X.tmemHistory key →
        Covers L X r cell.cta i cell.column → ∀ release, ReleaseOf L X r release →
          DoneBefore L X i release := by
  intro i d sp acc mask row col cell hi hc key r hr hcov release hrel
  obtain ⟨-, -, -, ⟨sl, j, rfl⟩, rfl, -⟩ := mma_source hX ht hi
  obtain ⟨c1, -⟩ := result_cell hc
  have hk := covers_key hpre hX ht hr hcov
  exact (release_done hpre hX ht hdone hr hrel (by rw [← hk]; omega)).2.2 (.inl ⟨_, _, _, _, hi⟩)

/-- **Every word a Tensor Memory load returns is a single-precision float.** -/
theorem loadWords_of (hX : Consistent L kernel Prod mem0 X) (hw : TmemWords L X)
    (hs : TcMma.SourceSafe L Prod X) : LoadWords X := by
  intro e a vals sh hl v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hcell : TcMma.LoadCell L X e j (tcDataCell L e.1 sh a j) := ⟨a, vals, sh, hl, hj, rfl⟩
  obtain ⟨source, value, hrs, hwr⟩ := (TcMma.sourceSafe_iff.mp hs).1 e j _ hcell
  obtain ⟨word, hword, hc⟩ := hX.tcRead.1 e a vals sh j source _ value hl hcell hrs hwr
  obtain ⟨r, rfl⟩ := hw.2 _ _ _ hwr
  rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hword
  rw [hword]
  rcases hc with ⟨-, rfl⟩ | ⟨hb, -⟩
  · exact ⟨r, rfl⟩
  · simp [Value.bytes, FloatFmt.bytes] at hb

/-- **The Tensor Memory accesses' lifetimes** (`TmemLive`): every access is allocated and done
before the releases of its covering allocations. -/
theorem tmem_live (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hdone : TmemExitDone L X) : TmemLive L X := by
  intro e cell hacc
  obtain ⟨⟨ev, r, he, hσ⟩, hcta, hcol⟩ := access_cell hpre hX ht hacc
  refine ⟨access_allocated hpre hX ht he hσ hcta hcol, fun key rq hrq hcov d hrel => ?_⟩
  have hk := covers_key hpre hX ht hrq hcov
  exact release_done hpre hX ht hdone hrq hrel (by omega)

end PTX.Kernels.Fp16Gemm8192.Proof.Safety
end
