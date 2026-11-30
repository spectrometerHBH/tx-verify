-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Support
public import Kernels.Fp16Gemm8192.Spec
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Mathlib.Algebra.BigOperators.Fin
public import Lemmas.Protocol.Region
public import Kernels.Fp16Gemm8192.Proof.Safety.Tma
import Kernels.Fp16Gemm8192.Proof.Safety.Sync
import Kernels.Fp16Gemm8192.Proof.Safety.Tmem

public section

/-! # The kernel's global memory accesses

Every access of a global byte is a tensor load reading the `A` or `B` matrix or a tensor store
writing the `D` matrix (`global_access`): a thread reads and writes only shared memory
(`ThreadFacts.access_region`, `write_shared`), and every other asynchronous access is to shared
memory. A tensor load reads through the `A` or `B` map (`ThreadFacts.tensor_issue`), a tensor store
writes through the `D` map (`ThreadFacts.store_map`), and a map's element addresses lie in its
matrix (`lookup_in`). So two conflicting accesses of a global byte are two output writes, which the
output tiles keep apart (`OutputUnique`), or an output write and an input read, which `Pre` keeps
apart (`global_ordered`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety.Memory

open PTX AsyncCopy TensorDescriptor

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A byte of the global matrix at `base`. -/
@[expose] def InMatrix (base : Nat) (l : Loc) : Prop :=
  l.space = .global ∧ l.cta = 0 ∧ base ≤ l.addr ∧ l.addr < base + matrixBytes

/-- An element address of an `8192 x 8192` FP16 map lies in its matrix. -/
theorem lookup_in {base bi bo : Nat} {sw : TensorSwizzle.Mode} {cls : AllocationClass}
    {c : Fin 2 → Int} {byte addr : Nat}
    (h : TensorAddress.lookup (geometry (encodeTiled .f16 base 8192 8192 16384 bi bo sw cls)) c
      byte = some addr) : base ≤ addr ∧ addr < base + matrixBytes := by
  obtain ⟨hin, hb, rfl⟩ := (TensorAddress.lookup_some_iff _ _ _ _).mp h
  have h0 := hin 0
  have h1 := hin 1
  simp only [geometry, encodeTiled, Format.bytes, Fin.val_zero, Fin.val_one, ite_true,
    show (1 : Nat) ≠ 0 by decide, ite_false, Nat.cast_ofNat] at h0 h1 hb
  simp only [TensorAddress.byteAddress, Fin.sum_univ_succ, Fin.sum_univ_zero, geometry,
    encodeTiled, Format.bytes, Fin.cases_zero, Fin.cases_succ]
  have h1' : 0 ≤ c (Fin.succ 0) ∧ c (Fin.succ 0) < 8192 := h1
  unfold matrixBytes
  omega

/-- A store through the `D` map writes the `D` matrix. -/
theorem store_in {b : Nat} {cls : AllocationClass} {s : TensorStore.Spec}
    (hd : (⟨s.outer, s.descriptor⟩ : Σ n, Descriptor n) = ⟨1, Fp16Gemm8192.mapD b cls⟩)
    {x y k : Nat} {l : Loc} (h : TensorStore.writeLoc s x y k = some l) : InMatrix b l := by
  obtain ⟨⟨outer, desc, origin, sb, rows⟩, red⟩ := s
  simp only [Sigma.mk.injEq] at hd
  obtain ⟨rfl, hdesc⟩ := hd
  cases hdesc
  simp only [TensorStore.writeLoc, TensorStore.destination, Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at h
  obtain ⟨slot, -, addr, ha, rfl⟩ := h
  obtain ⟨h1, h2⟩ := lookup_in ha
  exact ⟨rfl, rfl, h1, h2⟩

/-- A load of a stage through an operand map reads the map's matrix. -/
theorem copy_in {b : Nat} {cls : AllocationClass} {origin : Fin 2 → Int} {cta stage : Nat}
    {mbar : Loc} {ca : Bool} {grp : CtaGroup} {x y k : Nat} {l : Loc}
    (h : TensorCopy.readLoc (stageCopy (Fp16Gemm8192.mapA b cls) origin cta stage mbar ca grp)
      x y k = some l) : InMatrix b l := by
  rw [TensorCopy.readLoc_source] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨slot, -, hs⟩ := h
  unfold TensorCopy.source at hs
  rcases hga : (stageCopy (Fp16Gemm8192.mapA b cls) origin cta stage mbar ca grp).globalAddress
    slot with _ | addr
  · simp only [hga] at hs
    cases hs
  · simp only [hga, Option.some.injEq] at hs
    subst hs
    obtain ⟨h1, h2⟩ := lookup_in hga
    exact ⟨rfl, rfl, h1, h2⟩

end PTX.Kernels.Fp16Gemm8192.Proof.Safety.Memory

/-! # Where the kernel's accesses of global memory are

Every access of a global byte is a tensor load reading the `A` or `B` matrix or a tensor store
writing the `D` matrix (`global_access`). Each access is placed by the event that issues it: a
thread's reads are of its CTA's response buffer or base word and its writes are to shared memory
(`ThreadFacts.access_region`, `write_shared`); an MMA reads shared operands; a tensor store reads
its staging buffer (`ThreadFacts.cons_out`) and writes through the `D` map
(`ThreadFacts.store_map`); a tensor load reads through the `A` or `B` map and writes a stage
(`ThreadFacts.tensor_issue`); a cancellation response is written to the shared response buffer
(`RingEvent.clc`); no linear copy is issued (`RingEvent.copy`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety.Memory

open PTX PTX.V5 AsyncCopy TensorDescriptor

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A one-byte footprint covers its own location. -/
theorem loc_of_one {a : Acc} {l : Loc} (hc : a.Covers l) (hn : a.size = 1) : a.loc = l := by
  obtain ⟨⟨sp, cta, addr⟩, size, acq, rel, scope⟩ := a
  obtain ⟨sp', cta', addr'⟩ := l
  obtain ⟨h1, h2, h3, h4⟩ := hc
  simp only at h1 h2 h3 h4 hn ⊢
  subst h1 h2 hn
  congr 1
  omega

/-- The operand map a tensor load reads is the `A` or the `B` map. -/
theorem operand_base (hpre : Pre P L mem0) {a b : Nat} {cls : AllocationClass}
    (hm : L.tensorMaps a = some ⟨1, Fp16Gemm8192.mapA b cls⟩)
    (hp : L.paramObjects "gemm_kernel_param_0" = some (mapParam "gemm_kernel_param_0", a) ∨
      L.paramObjects "gemm_kernel_param_1" = some (mapParam "gemm_kernel_param_1", a)) :
    b = P.aBase ∨ b = P.bBase := by
  rcases hp with hp | hp
  · rw [hpre.paramA] at hp
    obtain rfl : P.aMap = a := (Prod.mk.inj (Option.some.inj hp)).2
    rw [hpre.mapA] at hm
    have h := congrArg (fun s : Σ n, Descriptor n => s.2.base) (Option.some.inj hm)
    exact .inl (by simpa [Fp16Gemm8192.mapA, encodeTiled] using h.symm)
  · rw [hpre.paramB] at hp
    obtain rfl : P.bMap = a := (Prod.mk.inj (Option.some.inj hp)).2
    rw [hpre.mapB] at hm
    have h := congrArg (fun s : Σ n, Descriptor n => s.2.base) (Option.some.inj hm)
    exact .inr (by simpa [Fp16Gemm8192.mapA, Fp16Gemm8192.mapB, encodeTiled] using h.symm)

/-- **The accesses of a byte outside shared memory**, which is global: a tensor load's read of the
`A` or `B` matrix, or a tensor store's write of the `D` matrix. -/
theorem global_access (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {ref : Ref} {a : Acc} {w : Bool} {l : Loc} (h : X.Intent ref a w)
    (hc : a.Covers l) (hs : l.space ≠ .shared) :
    (w = false ∧ (InMatrix P.aBase l ∨ InMatrix P.bBase l)) ∨
      (w = true ∧ InMatrix P.dBase l ∧ ∃ i x y k addr s, ref = .async i (.write (.store x y k)) ∧
        X.TensorStoreIssue i addr s ∧ TensorStore.writeLoc s x y k = some l) := by
  have hsp : a.loc.space ≠ .shared := fun h => hs (hc.1.trans h)
  rcases ref with e | ⟨i, p⟩
  · exfalso
    rcases h with ⟨bs, ⟨pc, hget⟩, rfl⟩ | ⟨bs, ⟨pc, hget⟩, rfl⟩ | ⟨old, new, pc, hget⟩
    · obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
      rcases (ht.access_region (Frame.lt_of_get hX hget) hget hσ).1 a bs rfl with
        ⟨hl, -⟩ | ⟨hl, -⟩ <;>
        rw [hl] at hsp <;> exact (hsp rfl).elim
    · obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
      rw [ht.write_shared (Frame.lt_of_get hX hget) hget hσ rfl] at hsp
      exact (hsp rfl).elim
    · exact no_rmw hX ht hget
  cases p with
  | mmaRead isB idx =>
    obtain ⟨-, -, hf⟩ := h
    rw [Execution.mmaFootprint_shared hf] at hsp
    exact (hsp rfl).elim
  | readStore x y k =>
    obtain ⟨-, s, addr, ⟨pc, hget⟩, hl, -⟩ := h
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    obtain ⟨c, rfl⟩ := (ht.access_region (Frame.lt_of_get hX hget) hget hσ).2.2 addr s rfl
    obtain ⟨-, -, hr, -⟩ := ht.cons_out (Frame.lt_of_get hX hget) hget hσ
    obtain ⟨s0, hs0, hrd, -⟩ := hr addr s rfl
    rw [(hrd x y k a.loc hl).1] at hsp
    exact (hsp rfl).elim
  | writeStore x y k =>
    obtain ⟨rfl, s, addr, ⟨pc, hget⟩, hl, hn⟩ := h
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    obtain ⟨hp, hm⟩ := ht.store_map (Frame.lt_of_get hX hget) hget hσ rfl
    rw [hpre.paramD] at hp
    obtain rfl : P.dMap = addr := (Prod.mk.inj (Option.some.inj hp)).2
    rw [hpre.mapD] at hm
    rw [loc_of_one hc hn] at hl
    exact .inr ⟨rfl, store_in (Option.some.inj hm).symm hl, i, x, y, k, P.dMap, s, rfl,
      ⟨pc, hget⟩, hl⟩
  | readLoad x y k =>
    obtain ⟨rfl, s, addr, ⟨pc, hget⟩, hl, hn⟩ := h
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    obtain ⟨ld, b, j, hd, hsite, hmb, ⟨base, cls, origin, hsp', hm, hpm⟩, -⟩ :=
      ht.tensor_issue (Frame.lt_of_get hX hget) hget hσ rfl
    rw [loc_of_one hc hn, hsp'] at hl
    refine .inl ⟨rfl, ?_⟩
    rcases operand_base hpre hm hpm with rfl | rfl
    · exact .inl (copy_in hl)
    · exact .inr (copy_in hl)
  | writeLoad x y k =>
    exfalso
    obtain ⟨-, s, addr, ⟨pc, hget⟩, hl, -⟩ := h
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    obtain ⟨ld, b, j, hd, hsite, hmb, ⟨base, cls, origin, hsp', -⟩, -⟩ :=
      ht.tensor_issue (Frame.lt_of_get hX hget) hget hσ rfl
    rw [hsp'] at hl
    simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at hl
    obtain ⟨slot, -, hl⟩ := hl
    rw [← hl] at hsp
    exact (hsp rfl).elim
  | readPrefetch x y k =>
    exfalso
    obtain ⟨-, s, addr, ⟨pc, hget⟩, -⟩ := h
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    exact ht.no_tensor_prefetch (Frame.lt_of_get hX hget) hget hσ rfl
  | writeCta c =>
    exfalso
    obtain ⟨-, s, tg, ⟨pc, hget⟩, -, rfl⟩ := h
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    obtain ⟨b, -, -, -, hresp, -⟩ := (ht.ring_event (Frame.lt_of_get hX hget) hget hσ).clc s tg rfl
    simp only [hresp] at hsp
    exact (hsp rfl).elim
  | readCopy =>
    exfalso
    obtain ⟨-, ⟨s, ⟨pc, hget⟩, -⟩ | hp⟩ := h
    · obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
      exact (ht.ring_event (Frame.lt_of_get hX hget) hget hσ).copy s rfl
    · exact no_bulkPrefetch hX ht hp
  | writeCopy =>
    exfalso
    obtain ⟨-, s, ⟨pc, hget⟩, -⟩ := h
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    exact (ht.ring_event (Frame.lt_of_get hX hget) hget hσ).copy s rfl
  | writeElem j =>
    exfalso
    obtain ⟨-, s, ⟨pc, hget⟩, -⟩ := h
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    exact (ht.ring_event (Frame.lt_of_get hX hget) hget hσ).copy s rfl
  | oldElem j =>
    exfalso
    obtain ⟨-, s, r, ⟨pc, hget⟩, -⟩ := h
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    exact (ht.ring_event (Frame.lt_of_get hX hget) hget hσ).copy s rfl
  | oldStore x y k =>
    exfalso
    obtain ⟨-, s, addr, ⟨pc, hget⟩, hr, -⟩ := h
    obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    obtain ⟨c, s1, hd, hsite, hvalid, b, cls, origin, hspec⟩ :=
      ht.cons_tma (Frame.lt_of_get hX hget) hget hσ
    rw [hspec] at hr
    simp at hr
  | _ => exact h.2.elim

/-- **The bytes outside shared memory are ordered**: two conflicting accesses of such a byte, which
is global, would be two output writes, one store's write of one slot (`OutputUnique`), or an output
write and an input read, of disjoint matrices (`Pre`). -/
theorem global_ordered (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hout : OutputUnique X) :
    ConflictsOrdered L X fun l => l.space ≠ .shared := by
  refine ConflictsOrdered.of_none fun e f a b l hc ha hb hs => ?_
  obtain ⟨hne, we, wf, he, hf, hw, -⟩ := hc
  have hdA := hpre.outputDisjointA
  have hdB := hpre.outputDisjointB
  rcases global_access hpre hX ht he ha hs with ⟨rfl, hre⟩ | ⟨rfl, hde, i, x, y, k, addr, s, rfl,
      hi, hli⟩ <;>
    rcases global_access hpre hX ht hf hb hs with ⟨rfl, hrf⟩ | ⟨rfl, hdf, j, x', y', k', addr', s',
      rfl, hj, hlj⟩
  · rcases hw with h | h <;> cases h
  · rcases hre with ⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩ <;> obtain ⟨-, -, h3, h4⟩ := hdf <;> omega
  · rcases hrf with ⟨-, -, h1, h2⟩ | ⟨-, -, h1, h2⟩ <;> obtain ⟨-, -, h3, h4⟩ := hde <;> omega
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hout i j addr addr' s s' x y k x' y' k' l hi hj hli hlj
    exact hne rfl

/-- **The global writes**: every write of a global byte is a one-byte write of a tensor store's
slot, inside the `D` matrix (`global_access`; a thread writes only shared memory). -/
theorem global_writes (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) : GlobalWrites P X := by
  intro w a bs hm hs
  have hpos : 0 < a.size := by
    rcases w with e | ⟨i, p⟩
    · exfalso
      rcases hm with ⟨pc, hget⟩ | ⟨old, pc, hget⟩
      · obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
        rw [ht.write_shared (Frame.lt_of_get hX hget) hget hσ rfl] at hs
        cases hs
      · exact no_rmw hX ht hget
    · cases p with
      | writeStore x y k =>
        obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hm
        omega
      | writeLoad x y k =>
        obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hm
        omega
      | writeCta c =>
        obtain ⟨-, -, -, -, -, -, -, rfl, -⟩ := hm
        exact Nat.succ_pos _
      | writeCopy =>
        exfalso
        obtain ⟨s, ⟨pc, hget⟩, -⟩ := hm
        obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
        exact (ht.ring_event (Frame.lt_of_get hX hget) hget hσ).copy s rfl
      | writeElem j =>
        exfalso
        obtain ⟨s, ⟨pc, hget⟩, -⟩ := hm
        obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
        exact (ht.ring_event (Frame.lt_of_get hX hget) hget hσ).copy s rfl
      | _ => exact hm.elim
  have hc : a.Covers a.loc := ⟨rfl, rfl, Nat.le_refl _, by omega⟩
  rcases global_access hpre hX ht (Execution.MemWrites.intent hm) hc
      (fun h => by rw [hs] at h; cases h) with ⟨h, -⟩ | ⟨-, hd, i, x,
      y, k, -, -, rfl, -⟩
  · cases h
  · obtain ⟨-, -, -, -, -, -, -, h1, -⟩ := hm
    obtain ⟨-, h2, h3, h4⟩ := hd
    exact ⟨h1, h2, h3, h4, i, x, y, k, rfl⟩

end PTX.Kernels.Fp16Gemm8192.Proof.Safety.Memory

/-! # The memory branches of `Unsafe`, from the interface

Every byte an access touches is in a region whose protocol orders its conflicting accesses
(`conflicts_ordered`), so there is no race and no mixed-size conflict (`no_race`, `no_mixed`):

* a shared byte is in a launched CTA's window, in one region (`SharedWindow`): the Tensor Memory
  base word (`BaseOrdered`), the CLC response buffer (`ResponseOrdered`), the input stages
  (`InputOrdered`) or the staging buffers (`StagingOrdered`);
* a global byte is read only from the `A` and `B` matrices and written only to the disjoint `D`
  matrix, by the tensor stores of distinct output tiles (`global_ordered`, `OutputUnique`).

Every touched byte is allocated (`no_unalloc`): a shared byte is in the window of a launched CTA,
allocated by `Pre.sharedAllocated`; a global byte is in one of the three matrices, allocated by
`Pre.inputA`, `Pre.inputB` and `Pre.outputAllocated`; the kernel makes no non-coherent read
(`ThreadFacts.no_nc`). Every mbarrier operand is allocated (`usesMbar_allocated`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety.Memory

open PTX PTX.V5 AsyncCopy

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The shared bytes are ordered**, region by region. -/
theorem shared_ordered (hwin : SharedWindow L X) (hb : BaseOrdered L X)
    (hr : ResponseOrdered L X) (hin : InputOrdered L X) (hst : StagingOrdered L X) :
    ConflictsOrdered L X fun l => l.space = .shared := by
  intro e f a b l hc ha hb' hs
  obtain ⟨-, we, -, he, -⟩ := id hc
  rcases (hwin e a we l he ha hs).2 with h | h | h | h
  · exact hb e f a b l hc ha hb' h
  · exact hr e f a b l hc ha hb' h
  · exact hin e f a b l hc ha hb' h
  · exact hst e f a b l hc ha hb' h

/-- **Every byte is ordered**: conflicting accesses of a byte are ordered at it. -/
theorem conflicts_ordered (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hwin : SharedWindow L X) (hb : BaseOrdered L X)
    (hr : ResponseOrdered L X) (hin : InputOrdered L X) (hst : StagingOrdered L X)
    (hout : OutputUnique X) : ConflictsOrdered L X fun _ => True :=
  ((shared_ordered hwin hb hr hin hst).or (global_ordered hpre hX ht hout)).mono fun l _ =>
    Classical.em (l.space = .shared)

/-- **No race.** -/
theorem no_race (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hwin : SharedWindow L X) (hb : BaseOrdered L X)
    (hr : ResponseOrdered L X) (hin : InputOrdered L X) (hst : StagingOrdered L X)
    (hout : OutputUnique X) : ¬ Race L X :=
  (conflicts_ordered hpre hX ht hwin hb hr hin hst hout).no_race

/-- A byte of an input matrix holds its element's byte at launch. -/
theorem input_allocated (hpre : Pre P L mem0) {l : Loc}
    (h : InMatrix P.aBase l ∨ InMatrix P.bBase l) : mem0 l ≠ none := by
  have key : ∀ base, InMatrix base l → ∃ row < 8192, ∃ col < 8192, ∃ byte < 2,
      (elementLoc base row col).at byte = l := by
    rintro base ⟨hs, hc, hlo, hhi⟩
    unfold matrixBytes at hhi
    refine ⟨(l.addr - base) / 16384, by omega, (l.addr - base) % 16384 / 2, by omega,
      (l.addr - base) % 2, by omega, ?_⟩
    obtain ⟨sp, cta, addr⟩ := l
    simp only at hs hc hlo hhi
    subst hs hc
    simp only [elementLoc, Loc.at, Loc.mk.injEq, true_and]
    omega
  rcases h with h | h
  · obtain ⟨row, hr, col, hc, byte, hb, rfl⟩ := key _ h
    rw [hpre.inputA row hr col hc byte hb]
    simp
  · obtain ⟨row, hr, col, hc, byte, hb, rfl⟩ := key _ h
    rw [hpre.inputB row hr col hc byte hb]
    simp

/-- A byte of the output matrix is allocated. -/
theorem output_allocated (hpre : Pre P L mem0) {l : Loc} (h : InMatrix P.dBase l) :
    mem0 l ≠ none := by
  obtain ⟨hs, hc, hlo, hhi⟩ := h
  have hh := hpre.outputAllocated (l.addr - P.dBase) (by omega)
  obtain ⟨sp, cta, addr⟩ := l
  simp only at hs hc hlo hhi
  subst hs hc
  rwa [show P.dBase + (addr - P.dBase) = addr by omega] at hh

/-- A byte of a launched CTA's shared window is allocated. -/
theorem window_allocated (hpre : Pre P L mem0) {l : Loc} (hs : l.space = .shared)
    (hc : l.cta < L.grid) (hlo : L.sharedBase ≤ l.addr)
    (hhi : l.addr < L.sharedBase + sharedBytes) : mem0 l ≠ none := by
  have hh := hpre.sharedAllocated l.cta hc (l.addr - L.sharedBase) (by omega)
  obtain ⟨sp, cta, addr⟩ := l
  simp only at hs hc hlo hhi
  subst hs
  rwa [show L.sharedBase + (addr - L.sharedBase) = addr by omega] at hh

/-- **Every touched byte is allocated.** -/
theorem no_unalloc (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hwin : SharedWindow L X) : ¬ Unalloc mem0 X := by
  rintro (⟨e, a, l, htouch, hc, hnone⟩ | ⟨e, m, l, hu, hcov, hnone⟩)
  swap
  · exact usesMbar_allocated hpre hX ht hu hcov hnone
  rcases htouch with ⟨w, hi⟩ | ⟨i, bs, rfl, pc, hget⟩
  · by_cases hsp : l.space = .shared
    · obtain ⟨hcta, hreg⟩ := hwin e a w l hi hc hsp
      have hb : L.sharedBase ≤ l.addr ∧ l.addr < L.sharedBase + sharedBytes := by
        unfold sharedBytes
        rcases hreg with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;> omega
      exact window_allocated hpre hsp hcta hb.1 hb.2 hnone
    · rcases global_access hpre hX ht hi hc hsp with ⟨-, h⟩ | ⟨-, h, -⟩
      · exact input_allocated hpre h hnone
      · exact output_allocated hpre h hnone
  · obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
    exact ht.no_nc (Frame.lt_of_get hX hget) hget hσ rfl

end PTX.Kernels.Fp16Gemm8192.Proof.Safety.Memory

/-! # Shared memory lifetimes, from the interface

Every use of a CTA's shared memory (`SharedUse`) is safe (`no_sharedLifetimeUnsafe`). A use of
another CTA's shared memory is one of: an arrival on a barrier of the cluster's leader CTA, a
tensor load's or a commit's or a cancellation request's completion on a barrier of a CTA of the
cluster, a commit issued for its CTA pair, an MMA's read of the peer CTA's input stage and its
completion, a cancellation response written to a target CTA. Every other use is in the issuer's own
CTA: a thread's reads and writes (`ThreadFacts.access_region`, `cons_out`), a poll, an
initialization, a tensor store's reads and their completion, a tensor load's writes.

* **Started.** The issuer is a role event, and the owner's CTA thread 0 initialized the barriers of
  the ring before it (`ThreadFacts.ring_initialized`): an event of the owner waits before it
  (`started_of_published`).
* **Finished.** A thread instruction of the owner CTA comes before that thread's exit
  (`SharedFinished.of_thread`); an arrival or a commit comes before its thread's exit arrival
  (`ThreadFacts.arrive_phase`), so before the exits of its cluster (`ExitOrder`); a completion of a
  tensor load (each data write and its notification), a commit or a request finished before an exit
  of the CTA it notifies (`TensorExitFinished`, `CommitNotified`, `ExitNotified`), and a response
  write before its notification; an MMA's completion and its operand reads by the input ring's
  `MmaExitDone` and `ReadsFinished`; a tensor store's read completion before its issuer's final
  drain (`store_reads_finished`), and its reads before their completion. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Safety.Memory

open PTX PTX.V5 AsyncCopy

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- An event of a role, in a CTA of its cluster: an event of that CTA waits before it. -/
theorem started_of_role (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X)
    (hpre : Pre P L mem0) {g j : Nat} {ev : Event} {ρ : Prologue.Role} {cta : Nat}
    (hg : g < L.threads) (he : X.get (g, j) = some ev)
    (hσ : Frame.stateAt (code L) X g j = some (some (.inr ρ))) (hcta : cta < L.grid)
    (hcl : L.clusterOfCta cta = L.clusterOfCta (g / L.block)) :
    ∃ start ev', start.1 < L.threads ∧ start.1 / L.block = cta ∧ X.get start = some ev' ∧
      LifetimeOrder L kernel Prod X (.thread start, true) (.thread (g, j), false) := by
  obtain ⟨pci, hinit, hpub⟩ := ht.ring_initialized (b := ⟨.clc, 0, true⟩) hg he hσ Nat.one_pos
    hcta hcl
  obtain ⟨start, sev, hsc, hse, hsw⟩ := started_of_published ⟨_, hinit⟩ hpub
  have hb : cta * L.block / L.block = cta := Nat.mul_div_cancel _ (by rw [hpre.block]; decide)
  exact ⟨start, sev, Frame.lt_of_get hX hse, by rw [hsc, hb], hse, hsw⟩

/-- A classified object's CTA started before its user. -/
theorem started_of_classified (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {g j : Nat} {m : Loc} (hc : Classified L X g j m) :
    ∃ start ev', start.1 < L.threads ∧ start.1 / L.block = m.cta ∧ X.get start = some ev' ∧
      LifetimeOrder L kernel Prod X (.thread start, true) (.thread (g, j), false) := by
  obtain ⟨ρ, b, cta, hg, ⟨ev, he⟩, hσ, -, hcta, hcl, rfl, -⟩ := hc
  exact started_of_role hX ht hpre hg he hσ hcta hcl

/-- An exited CTA's thread 0 has its exit as its last event. -/
theorem exit_of_exited (hpre : Pre P L mem0) {cta : Nat} (hcta : cta < L.grid)
    (hex : CtaExited L X cta) :
    ∃ pc, cta * L.block < L.threads ∧ X.get (cta * L.block, (X.tr (cta * L.block)).length - 1) =
      some ⟨pc, .exit⟩ := by
  have hblock := hpre.block
  have hb : cta * L.block / L.block = cta := Nat.mul_div_cancel _ (by rw [hblock]; decide)
  have hgp : cta * L.block < L.threads := by
    simp only [Launch.threads]
    rw [hblock] at hb ⊢
    nlinarith
  obtain ⟨pc, hlast⟩ := hex _ hgp hb
  rw [List.getLast?_eq_getElem?] at hlast
  exact ⟨pc, hgp, hlast⟩

/-- A tensor load writes its loader's CTA. -/
theorem tensor_base_cta (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {i : EvId}
    {address : Nat} {s : TensorCopy.Spec} (hi : X.TensorIssue i address s) :
    s.sharedBase.cta = i.1 / L.block := by
  obtain ⟨pc, hel⟩ := hi
  have hg := Frame.lt_of_get hX hel
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hel (by simp)
  obtain ⟨l, b, j, -, -, -, ⟨base, cls, origin, hsp, -⟩, -⟩ := ht.tensor_issue hg hel hσ rfl
  rw [hsp]
  rfl

/-- A tensor store reads its issuer's CTA. -/
theorem store_base_cta (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) {i : EvId}
    {address : Nat} {s : TensorStore.Spec} (hi : X.TensorStoreIssue i address s) :
    s.sharedBase.cta = i.1 / L.block := by
  obtain ⟨pc, he⟩ := hi
  have hg := Frame.lt_of_get hX he
  obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  exact (ht.store_box hg he hσ rfl).1

/-- **An arrival on a barrier is safe.** -/
theorem arrive_safe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hex : ExitOrder L X) {g j pc tx c : Nat} {m : Loc} {rel : Bool}
    {sc : MbarScope} (he : X.get (g, j) = some ⟨pc, .arrive m tx c rel sc⟩) :
    PeerSharedStarted L kernel Prod X (.thread (g, j)) m.cta ∧
      (CtaExited L X m.cta → SharedFinished L kernel Prod X (.thread (g, j)) m.cta) := by
  have hcls := arrive_classified hpre hX ht he
  refine ⟨started_of_classified hpre hX ht hcls, fun hexit => ?_⟩
  obtain ⟨ρ, b, cta, hg, -, hσ, -, hcta, hcl, rfl, -⟩ := hcls
  have hb : cta * L.block / L.block = cta := Nat.mul_div_cancel _ (by rw [hpre.block]; decide)
  obtain ⟨fpc, hgp, hlast⟩ := exit_of_exited hpre hcta hexit
  have hph := ht.arrive_phase hg he hσ rfl
  have hhb := hex (g, j) _ _ _ fpc he hσ hph (fun rel al h => by cases h) hlast
    ⟨hg, hgp, by rw [hb]; exact hcl.symm⟩
  exact ⟨⟨_, he⟩, _, fpc, hgp, by rw [hb]; rfl, hlast, CompletedBefore.of_baseCausality hhb⟩

/-- A response written to a CTA finished before an exit of that CTA, once it has exited: its
notification did (`ExitNotified`), and follows the write. -/
theorem clc_write_finished (hcl : ClcOk L X) (hen : ExitNotified L X) {i : EvId} {s : Clc.Spec}
    {tg : List Nat} {c : Nat} (hi : X.ClcIssue i s tg) (hc : c ∈ tg) (hexit : CtaExited L X c) :
    SharedFinished L kernel Prod X (.async i (.write (.cta c))) c := by
  have hf := hen i s tg c hi hc hexit
  have hn : X.AsyncPresent i (.notify (.cta c)) := hf.1
  have hwp : X.AsyncPresent i (.write (.cta c)) := (hcl.2.2.2.1 i s tg hi).1.notified c hn
  exact SharedFinished.of_stage (j := i) (q := .notify (.cta c)) hwp
    (.inr ⟨rfl, rfl, rfl, rfl, hwp, hn⟩) hf

/-- An MMA's operand CTAs started before it. -/
theorem mma_started (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) {i : EvId} {d : Nat} {s : TcMma.OperandSpec} {acc : Bool}
    {mask : List Nat} (hi : X.MmaIssue i d s acc mask) {owner : Nat}
    (ho : owner = s.lowCta ∨ owner = s.highCta) :
    PeerSharedStarted L kernel Prod X (.async i .mmaDone) owner := by
  obtain ⟨pc, he⟩ := hi
  have hg := Frame.lt_of_get hX he
  obtain ⟨dd, hσ⟩ := Frame.event_state ht.sound hX ht.tracked he nofun
  obtain ⟨m, sl, j, rfl, -, hlead, hsp, -⟩ := ht.mma_issue hg he hσ rfl
  rw [hsp] at ho
  simp only [InputRing.mmaSpec] at ho
  have hgc : i.1 / L.block < L.grid := by
    simp only [Launch.threads] at hg
    exact (Nat.div_lt_iff_lt_mul (by rw [hpre.block]; decide)).mpr hg
  have hgrid := hpre.grid
  obtain ⟨start, ev, h1, h2, h3, h4⟩ := started_of_role hX ht hpre hg he hσ (cta := owner)
    (by rcases ho with rfl | rfl <;> omega)
    (by simp only [clusterOfCta_eq hpre]; rcases ho with rfl | rfl <;> omega)
  exact ⟨start, ev, h1, h2, h3, h4⟩

/-- **No shared memory use is unsafe.** -/
theorem no_sharedLifetimeUnsafe (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L X) (hex : ExitOrder L X) (hen : ExitNotified L X)
    (hcn : CommitNotified L X) (htf : TensorExitFinished L X) (hmx : MmaExitDone L X)
    (hrf : ReadsFinished L X) : ¬ SharedLifetimeUnsafe L kernel Prod X := by
  rintro ⟨e, owner, huse, hbad⟩
  suffices h : (owner ≠ e.issuer.1 / L.block → PeerSharedStarted L kernel Prod X e owner) ∧
      (CtaExited L X owner → SharedFinished L kernel Prod X e owner) by
    rcases hbad with ⟨h1, h2⟩ | ⟨h3, h4⟩
    · exact h2 (h.1 h1)
    · exact h4 (h.2 h3)
  have hblock := hpre.block
  -- the uses at a tensor load's, a commit's and a request's completion
  have tensor_case : ∀ {i : EvId} {address : Nat} {s : TensorCopy.Spec}, X.TensorIssue i address s →
      s.mbar.cta = owner → PeerSharedStarted L kernel Prod X (.async i (.notify .load)) owner ∧
        (CtaExited L X owner → SharedFinished L kernel Prod X (.async i (.notify .load)) owner) :=
          by
    intro i address s hi hcta
    subst hcta
    exact ⟨started_of_classified hpre hX ht (tensor_classified hpre hX ht hi),
      fun hexit => htf.2 i address s hi hexit⟩
  have commit_case : ∀ {i : EvId} {s : TcCommit.Spec} {rank : Fin 16} {m : Loc}, X.Commit i s →
      TcCommit.target s rank = some m → m.cta = owner →
      PeerSharedStarted L kernel Prod X (.async i (.tcNotify rank)) owner ∧
        (CtaExited L X owner → SharedFinished L kernel Prod X (.async i (.tcNotify rank)) owner) :=
          by
    intro i s rank m hc htg hcta
    subst hcta
    obtain ⟨pc, he⟩ := hc
    exact ⟨started_of_classified hpre hX ht (commit_classified hpre hX ht he htg),
      fun hexit => hcn i s rank m ⟨pc, he⟩ htg hexit⟩
  have clc_case : ∀ {i : EvId} {s : Clc.Spec} {tg : List Nat} {c : Nat}, X.ClcIssue i s tg →
      c ∈ tg → c = owner → PeerSharedStarted L kernel Prod X (.async i (.notify (.cta c))) owner ∧
        (CtaExited L X owner →
          SharedFinished L kernel Prod X (.async i (.notify (.cta c))) owner) := by
    intro i s tg c hi hc hcta
    subst hcta
    exact ⟨started_of_classified hpre hX ht (clc_classified hpre hX ht hi hc),
      fun hexit => hen i s tg c hi hc hexit⟩
  rcases huse with ⟨hpres, ⟨a, w, hint, hsp, hcta⟩ | ⟨addr, act, hact⟩⟩ |
      ⟨i, s, rfl, hc, hgrp⟩ | ⟨i, address, s, x, y, k, rfl, hi, hsl, hcta⟩ |
      ⟨i, address, s, rfl, hi, hcta⟩ | ⟨i, p, rfl, hfin, hsu⟩
  · -- an access of the owner's shared memory
    rcases e with ⟨g, k⟩ | ⟨i, p⟩
    · -- a thread's access, in its own CTA
      have hacc : X.Access (g, k) a w := hint
      have hown : owner = g / L.block := by
        rcases hint with ⟨bs, ⟨pc, hget⟩, rfl⟩ | ⟨bs, ⟨pc, hget⟩, rfl⟩ | ⟨o, n, pc, hget⟩
        rotate_left 2
        · exact (no_rmw hX ht hget).elim
        · obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
          rcases (ht.access_region (Frame.lt_of_get hX hget) hget hσ).1 a bs rfl with
            ⟨hl, -⟩ | ⟨hl, -⟩ <;> rw [hl] at hcta <;> exact hcta.symm
        · obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
          rcases (ht.access_region (Frame.lt_of_get hX hget) hget hσ).2.1 a bs rfl with
            ⟨c, rfl⟩ | ⟨hl, -⟩
          · obtain ⟨-, hst, -⟩ := ht.cons_out (Frame.lt_of_get hX hget) hget hσ
            obtain ⟨s0, i0, el0, -, hl, -⟩ := hst a bs rfl
            rw [hl] at hcta
            exact hcta.symm
          · rw [hl] at hcta
            exact hcta.symm
      exact ⟨fun h => absurd hown h,
        fun hx => SharedFinished.of_access hX.outside hacc hown.symm hx⟩
    · cases p with
      | mmaRead isB idx =>
        obtain ⟨-, -, hfp⟩ := hint
        rcases id hfp with ⟨dst, sp, acc, mask, ⟨pc, hget⟩, hbl⟩ | ⟨a', src, cta, ⟨pc, hget⟩, -, -⟩
        · have hg := Frame.lt_of_get hX hget
          obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
          obtain ⟨m, s0, j, rfl, -, hlead, hsp', -⟩ := ht.mma_issue hg hget hσ rfl
          have hc := TcMma.OperandSpec.byteLoc_cta hbl
          rw [hsp'] at hc
          simp only [InputRing.mmaSpec] at hc
          have hgc := cta_lt_grid hpre hg
          have hgrid := hpre.grid
          refine ⟨fun _ => ?_, fun hexit => ?_⟩
          · obtain ⟨start, ev', hs1, hs2, hs3, hs4⟩ := started_of_role hX ht hpre hg hget hσ
              (cta := owner) (by omega) (by simp only [clusterOfCta_eq hpre]; omega)
            exact ⟨start, ev', hs1, hs2, hs3, hs4⟩
          · rw [← hcta] at hexit ⊢
            exact hrf i isB idx a.loc hfp hexit
        · exfalso
          have hg := Frame.lt_of_get hX hget
          obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
          exact ht.no_tc_cp hg hget hσ rfl
      | readStore x y z =>
        -- a tensor store's read of its own CTA, before the reads' completion
        obtain ⟨-, sp, addr, ⟨pc, hget⟩, hl, -⟩ := hint
        have hg := Frame.lt_of_get hX hget
        obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
        obtain ⟨c, rfl⟩ := (ht.access_region hg hget hσ).2.2 addr sp rfl
        obtain ⟨-, -, hr, -⟩ := ht.cons_out hg hget hσ
        obtain ⟨s0, hs0, hrd, -⟩ := hr addr sp rfl
        have hown : owner = i.1 / L.block := by
          rw [← hcta]
          exact (hrd x y z a.loc hl).2.1
        refine ⟨fun h => absurd hown h, fun hexit => ?_⟩
        have hb := store_base_cta hX ht ⟨pc, hget⟩
        have hf := store_reads_finished hX ht ⟨pc, hget⟩ (by rw [hb, ← hown]; exact hexit)
        rw [hb, ← hown] at hf
        exact SharedFinished.of_stage (j := i) (q := .readsDone) hpres
          (.inr ⟨rfl, rfl, rfl, hpres, hf.1⟩) hf
      | writeStore x y z =>
        exfalso
        obtain ⟨-, sp, addr, -, hl, -⟩ := hint
        rw [Execution.store_writeLoc_global hl] at hsp
        cases hsp
      | oldStore x y z =>
        exfalso
        obtain ⟨-, sp, addr, -, -, hl, -⟩ := hint
        rw [Execution.store_writeLoc_global hl] at hsp
        cases hsp
      | readLoad x y z =>
        exfalso
        obtain ⟨-, sp, addr, -, hl, -⟩ := hint
        rw [Execution.tensor_readLoc_global hl] at hsp
        cases hsp
      | readPrefetch x y z =>
        exfalso
        obtain ⟨-, sp, addr, -, hl, -⟩ := hint
        rw [TensorTransfer.sourceLoc_global hl] at hsp
        cases hsp
      | writeLoad x y z =>
        -- a tensor load's write of its loader's CTA
        obtain ⟨-, sp, addr, hti, hl, -⟩ := hint
        have hb := tensor_base_cta hX ht hti
        simp only [TensorCopy.writeLoc, Option.map_eq_some_iff] at hl
        obtain ⟨slot, hslot, hl⟩ := hl
        have hloc : (sp.sharedLoc slot).cta = sp.sharedBase.cta := rfl
        have hown : owner = i.1 / L.block := by rw [← hcta, ← hl, hloc, hb]
        have hsl : (TensorTransfer.slotAt sp.descriptor x y z).isSome := by simp [hslot]
        refine ⟨fun h => absurd hown h, fun hexit => ?_⟩
        rw [hown, ← hb] at hexit ⊢
        exact htf.1 i addr sp hti hexit x y z hsl
      | writeCta c =>
        obtain ⟨-, s, tg, hi, hc, rfl⟩ := hint
        simp only at hcta
        subst hcta
        exact ⟨fun _ => started_of_classified hpre hX ht (clc_classified hpre hX ht hi hc),
          fun hexit => clc_write_finished hX.clc hen hi hc hexit⟩
      | readCopy =>
        exfalso
        obtain ⟨-, ⟨s, hc, -⟩ | hp⟩ := hint
        · exact no_copy hX ht hc
        · exact no_bulkPrefetch hX ht hp
      | writeCopy =>
        exfalso
        obtain ⟨-, s, hc, -⟩ := hint
        exact no_copy hX ht hc
      | writeElem j =>
        exfalso
        obtain ⟨-, s, hc, -⟩ := hint
        exact no_copy hX ht hc
      | oldElem j =>
        exfalso
        obtain ⟨-, s, r, hc, -⟩ := hint
        exact no_copy hX ht hc
      | _ => exact hint.2.elim
  · -- an action on the owner's barrier
    rcases e with ⟨g, k⟩ | ⟨i, p⟩
    · simp only [objectAction] at hact
      split at hact
      · rename_i pc m' count hget
        split_ifs at hact with hm
        subst hm
        have hg := Frame.lt_of_get hX hget
        obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
        have hown : owner = g / L.block := ((ht.ring_event hg hget hσ).init_site _ _ rfl).2.1
        exact ⟨fun h => absurd hown h, fun hx =>
          SharedFinished.of_thread hX.outside hget (fun _ h => by cases h) hown.symm hx⟩
      · rename_i pc m' hget
        exact (no_inval hX ht ⟨pc, hget⟩).elim
      · rename_i pc m' tx count rel sc hget
        split_ifs at hact with hm
        subst hm
        have h := arrive_safe hpre hX ht hex hget
        exact ⟨fun _ => h.1, h.2⟩
      · rename_i pc m' par ok acq sc hget
        split_ifs at hact with hm
        subst hm
        have hg := Frame.lt_of_get hX hget
        obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
        have hown : owner = g / L.block := (ht.wait_local hg hget hσ rfl).2
        exact ⟨fun h => absurd hown h, fun hx =>
          SharedFinished.of_thread hX.outside hget (fun _ h => by cases h) hown.symm hx⟩
      · rename_i pc m' hget
        exact (no_asyncArrive hX ht ⟨pc, hget⟩).elim
      · cases hact
    · cases p with
      | notifyLoad =>
        simp only [objectAction] at hact
        split at hact
        · rename_i pc a' s0 hget
          cases ho : X.tensor i with
          | none => simp [ho] at hact
          | some o =>
            simp only [ho, bind, Option.bind] at hact
            split_ifs at hact with hc
            have h := tensor_case ⟨pc, hget⟩ (by rw [hc.1])
            exact ⟨fun _ => h.1, h.2⟩
        · cases hact
      | notifyCopy =>
        exfalso
        simp only [objectAction, issuedBy] at hact
        split at hact
        · rename_i pc s0 hget
          exact no_copy hX ht ⟨_, hget⟩
        · simp at hact
      | tcNotify rank =>
        simp only [objectAction] at hact
        split at hact
        · rename_i pc s0 hget
          split_ifs at hact with hc
          have h := commit_case ⟨pc, hget⟩ hc.1 rfl
          exact ⟨fun _ => h.1, h.2⟩
        · cases hact
      | notifyCta c =>
        simp only [objectAction] at hact
        split at hact
        · rename_i pc s0 tg hget
          split_ifs at hact with hc
          obtain ⟨hct, -, hm⟩ := hc
          have h := clc_case ⟨pc, hget⟩ hct (congrArg Loc.cta hm).symm
          exact ⟨fun _ => h.1, h.2⟩
        · cases hact
      | arriveOn =>
        exfalso
        simp only [objectAction] at hact
        split at hact
        · rename_i pc m' noinc hget
          exact no_asyncArrive hX ht ⟨pc, hget⟩
        · cases hact
      | _ => simp [objectAction] at hact
  · -- a commit's use of its CTA pair
    have h := commit_group_lifetime hpre hX ht hex hc hgrp
    exact ⟨fun _ => h.1, h.2⟩
  · -- a tensor load's write of its loader's CTA
    refine ⟨fun h => absurd (hcta.symm.trans (tensor_base_cta hX ht hi)) h, fun hexit => ?_⟩
    subst hcta
    exact htf.1 i address s hi hexit x y k hsl
  · -- a tensor store's read completion, in its issuer's CTA
    refine ⟨fun h => absurd (hcta.symm.trans (store_base_cta hX ht hi)) h, fun hexit => ?_⟩
    subst hcta
    exact store_reads_finished hX ht hi hexit
  · -- the stage that completes an operation
    rcases hfin with ⟨s, m, hc, -, rfl⟩ | ⟨s, hc, -, rfl⟩ | ⟨m, noinc, ha, rfl⟩ | ⟨-, rfl⟩ |
        ⟨s, tg, c, hi, hc, rfl⟩ | ⟨a, s, -, rfl⟩ | ⟨a, s, -, rfl⟩ | ⟨s, rank, m, -, -, rfl⟩
    · exact (no_copy hX ht hc).elim
    · exact (no_copy hX ht hc).elim
    · exact (no_asyncArrive hX ht ha).elim
    · rcases hsu with ⟨d, s, acc, mask, hi, ho⟩ | ⟨cp, ⟨pc, hget⟩, -⟩
      · exact ⟨fun _ => mma_started hpre hX ht hi ho,
          fun hexit => hmx i d s acc mask hi owner ho hexit⟩
      · exfalso
        have hg := Frame.lt_of_get hX hget
        obtain ⟨d, hσ⟩ := Frame.event_state ht.sound hX ht.tracked hget (by simp)
        exact ht.no_tc_cp hg hget hσ rfl
    · have h := clc_case hi hc hsu
      exact ⟨fun _ => h.1, h.2⟩
    · obtain ⟨address, s', hi, -, hcta⟩ := hsu
      have h := tensor_case hi hcta
      exact ⟨fun _ => h.1, h.2⟩
    · exact hsu.elim
    · obtain ⟨s', m', hc, htg, hcta⟩ := hsu
      have h := commit_case hc htg hcta
      exact ⟨fun _ => h.1, h.2⟩

end PTX.Kernels.Fp16Gemm8192.Proof.Safety.Memory
