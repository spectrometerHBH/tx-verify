-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Spec
public import Lemmas.Exec.Execution.NoBarArrive
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring
public import Kernels.Fp16Gemm8192.Data.TensorMaps
public import Lemmas.Hw.Tensor.TensorMemory
public import Lemmas.Hw.Tcgen05.TcSharedAddress
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Lemmas.Hw.TensorStore.TensorStoreSize
public import Lemmas.Hw.Tensor.TensorAddress
public import Kernels.Fp16Gemm8192.Assumptions
public import Lemmas.Exec.Assumption.Facts
public import Lemmas.V5.Domain.Trace
public import Lemmas.Hw.Tcgen05.TcMmaValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Lemmas.Hw.Clc.ClcOwnership
public import Lemmas.Hw.Clc.ClcExecution
public import Mathlib.Data.Finset.Card

public section

section
namespace PTX.Kernels.Fp16Gemm8192

/-- The kernel has no `bar.arrive` instruction, so its executions have no `bar.arrive` event. -/
instance noBarArrive : Fact kernel.NoBarArrive := ⟨by unfold Kernel.NoBarArrive; decide +kernel⟩

end PTX.Kernels.Fp16Gemm8192
end

section
/-! Address geometry of the production 8192-square FP16 GEMM.

These are arithmetic facts about the production address formulas, independent of
instruction execution, memory visibility and task ownership. A cluster task selects a
512 x 256 output tile. Two CTAs and two consumers partition its 512 rows; eight
epilogue slices partition its 256 columns. -/
namespace PTX.Kernels.Fp16Gemm8192

/-- Row tile selected by the L2-grouped cluster task permutation. -/
@[expose] def tileM (task : Nat) : Nat := 8 * (task / 256) + task % 8

/-- Column tile selected by the L2-grouped cluster task permutation. -/
@[expose] def tileN (task : Nat) : Nat := (task % 256) / 8

/-- Inverse task permutation, for `m < 16` and `n < 32`. -/
@[expose] def taskOfTile (m n : Nat) : Nat := 256 * (m / 8) + 8 * n + m % 8

theorem tileM_lt {task : Nat} (ht : task < 512) : tileM task < 16 := by
  unfold tileM
  omega

theorem tileN_lt (task : Nat) : tileN task < 32 := by
  unfold tileN
  omega

theorem taskOfTile_lt {m n : Nat} (hm : m < 16) (hn : n < 32) :
    taskOfTile m n < 512 := by
  unfold taskOfTile
  omega

theorem tileM_taskOfTile (m : Nat) {n : Nat} (hn : n < 32) :
    tileM (taskOfTile m n) = m := by
  unfold tileM taskOfTile
  omega

theorem tileN_taskOfTile (m : Nat) {n : Nat} (hn : n < 32) :
    tileN (taskOfTile m n) = n := by
  unfold tileN taskOfTile
  omega

/-- Row written by one consumer lane in one CTA of a cluster tile.
The two CTA pieces of one consumer's rows are not adjacent global row intervals. -/
@[expose] def outputRow (m rank consumer row : Nat) : Nat :=
  512 * m + 256 * rank + 128 * consumer + row

/-- Column written by one epilogue slice of a cluster tile. -/
@[expose] def outputCol (n slice col : Nat) : Nat := 256 * n + 32 * slice + col

theorem outputRow_lt {m rank consumer row : Nat} (hm : m < 16) (hr : rank < 2)
    (hg : consumer < 2) (hu : row < 128) : outputRow m rank consumer row < 8192 := by
  unfold outputRow
  omega

theorem outputCol_lt {n slice col : Nat} (hn : n < 32) (hs : slice < 8)
    (hv : col < 32) : outputCol n slice col < 8192 := by
  unfold outputCol
  omega

theorem outputRow_injective {m rank consumer row m' rank' consumer' row' : Nat}
    (hr : rank < 2) (hg : consumer < 2) (hu : row < 128)
    (hr' : rank' < 2) (hg' : consumer' < 2) (hu' : row' < 128)
    (h : outputRow m rank consumer row = outputRow m' rank' consumer' row') :
    m = m' ∧ rank = rank' ∧ consumer = consumer' ∧ row = row' := by
  unfold outputRow at h
  omega

theorem outputCol_injective {n slice col n' slice' col' : Nat}
    (hs : slice < 8) (hv : col < 32) (hs' : slice' < 8) (hv' : col' < 32)
    (h : outputCol n slice col = outputCol n' slice' col') :
    n = n' ∧ slice = slice' ∧ col = col' := by
  unfold outputCol at h
  omega

theorem outputRow_decompose (i : Nat) :
    outputRow (i / 512) (i % 512 / 256) (i % 256 / 128) (i % 128) = i := by
  unfold outputRow
  omega

theorem outputCol_decompose (j : Nat) :
    outputCol (j / 256) (j % 256 / 32) (j % 32) = j := by
  unfold outputCol
  omega

theorem outputRow_decomposition_bounds {i : Nat} (hi : i < 8192) :
    i / 512 < 16 ∧ i % 512 / 256 < 2 ∧ i % 256 / 128 < 2 ∧ i % 128 < 128 := by
  omega

theorem outputCol_decomposition_bounds {j : Nat} (hj : j < 8192) :
    j / 256 < 32 ∧ j % 256 / 32 < 8 ∧ j % 32 < 32 := by
  omega

/-- Every output element has a valid task/CTA/consumer/lane/slice decomposition. -/
theorem output_cover {i j : Nat} (hi : i < 8192) (hj : j < 8192) :
    ∃ task rank consumer row slice col : Nat,
      task < 512 ∧ rank < 2 ∧ consumer < 2 ∧ row < 128 ∧ slice < 8 ∧ col < 32 ∧
      outputRow (tileM task) rank consumer row = i ∧
      outputCol (tileN task) slice col = j := by
  obtain ⟨hm, hr, hg, hu⟩ := outputRow_decomposition_bounds hi
  obtain ⟨hn, hs, hv⟩ := outputCol_decomposition_bounds hj
  refine ⟨taskOfTile (i / 512) (j / 256), i % 512 / 256, i % 256 / 128,
    i % 128, j % 256 / 32, j % 32, taskOfTile_lt hm hn, hr, hg, hu, hs, hv, ?_, ?_⟩
  · rw [tileM_taskOfTile _ hn]
    exact outputRow_decompose i
  · rw [tileN_taskOfTile _ hn]
    exact outputCol_decompose j

end PTX.Kernels.Fp16Gemm8192
end

section
/-! TMA → MMA hand-off of the production FP16 GEMM's operand tiles.

A TMA load with map `A` (or `B`) writes a 64 x 128 box of FP16 elements into a
128-byte-swizzled shared stage. The MMA consumes the stage in four K steps of 16 elements,
each with a K-major, 128-byte-swizzled shared descriptor whose start advances 32 bytes per
step. For every element and byte of the box, the shared byte the TMA writes is the byte
that K step's MMA descriptor addresses. This is the address half of the producer/consumer
hand-off; the ordering half is the pipeline's mbarrier protocol. -/
namespace PTX.Kernels.Fp16Gemm8192
open TensorDescriptor

/-- The MMA shared descriptor for K step `t` of a stage at `stage`. -/
@[expose] def stepDescriptor (stage leading t : Nat) : TcShared.Descriptor :=
  ⟨stage + 2 * (16 * t), leading, 1024, 0, false, false, .b128⟩

/-- A TMA load of operand map `d` into a stage at shared address `stage` of CTA `cta`. -/
@[expose] def stageCopy (d : Descriptor 1) (origin : Fin 2 → Int) (cta stage : Nat) (mbar : Loc)
    (clusterAddress : Bool) (group : CtaGroup) : TensorCopy.Spec :=
  ⟨⟨1, d, origin, ⟨.shared, cta, stage⟩, none⟩, mbar, clusterAddress, group⟩

/-- Where a 64 x 128 FP16, 128-byte-swizzled box writes element `(x, y)`, byte `byte`. -/
theorem box_writeLoc {base stage cta x y byte : Nat} {cls : AllocationClass}
    {origin : Fin 2 → Int} {mbar : Loc} {ca : Bool} {grp : CtaGroup}
    (hx : x < 64) (hy : y < 128) (hb : byte < 2) :
    TensorCopy.writeLoc (stageCopy (mapA base cls) origin cta stage mbar ca grp) x y byte =
      some ⟨.shared, cta, stage +
        TensorSwizzle.offset .b128 stage (128 * y + 2 * x + byte)⟩ := by
  have c0 : TensorTile.count (mapA base cls).box 0 = 64 := by
    simp [mapA, encodeTiled, TensorTile.count, TensorTile.step]
  have c1 : TensorTile.count (mapA base cls).box 1 = 128 := by
    simp [mapA, encodeTiled, TensorTile.count, TensorTile.step]
  unfold TensorCopy.writeLoc TensorTransfer.slotAt
  rw [dite_eq_left (show x < TensorTile.count
      (stageCopy (mapA base cls) origin cta stage mbar ca grp).descriptor.box 0 from
      (show x < TensorTile.count (mapA base cls).box 0 by omega)),
    dite_eq_left (show y < TensorTile.rows
      (stageCopy (mapA base cls) origin cta stage mbar ca grp).descriptor.box from
      (show y < TensorTile.count (mapA base cls).box 1 by omega)),
    dite_eq_left (show byte <
      (stageCopy (mapA base cls) origin cta stage mbar ca grp).descriptor.format.bytes from hb)]
  rw [Option.map_some]
  simp only [stageCopy]
  simp [TensorBox.sharedLoc,
    TensorTile.sharedByte, TensorTile.linearByte, TensorTile.rowBytes, mapA, encodeTiled,
    TensorTile.swizzleWidth, Format.bytes]
  have hc : TensorTile.count
      ({ size := fun i => if i = 0 then 64 else 128, traversal := fun _ => 1 } : TensorTile.Box 2)
      0 = 64 := by simp [TensorTile.count, TensorTile.step]
  rw [hc]
  congr 1
  simp only [max_self]
  ring

/-- **TMA → MMA addresses.** For every K step `t < 4`, row `y < 128`, contraction index
`k < 16` and byte of an `A` stage (any 128-byte-aligned stage address), the TMA write of
element `(16 t + k, y)` and the MMA operand read of row `y`, contraction `k` under step
`t`'s descriptor are the same shared byte. -/
theorem tma_mma_same_byte {base stage cta t y k byte leading : Nat} {cls : AllocationClass}
    {origin : Fin 2 → Int} {mbar : Loc} {ca : Bool} {grp : CtaGroup}
    (hs : stage % 128 = 0) (ht : t < 4) (hy : y < 128) (hk : k < 16) (hb : byte < 2) :
    (TensorCopy.writeLoc (stageCopy (mapA base cls) origin cta stage mbar ca grp)
        (16 * t + k) y byte).map Loc.addr =
      TcShared.byteAddress 2 .k (stepDescriptor stage leading t) y k byte := by
  rw [box_writeLoc (by omega) hy hb, stepDescriptor,
    TcShared.k128_tma_byte 2 stage (16 * t) leading y k byte hs hb]
  rfl

/-- The production PTX builds its operand descriptors as `4611756662049472512 + s` for a
stage at shared address `16 s` and adds `2 t` for K step `t` (`add.s64 %rd43, %rd41, 2`,
`... 4`, `... 6`): exactly `stepDescriptor (16 s) 0 t`. -/
theorem production_descriptor {s t x : Nat} (hs : s + 2 * t < 32768)
    (hx : 4611756662049472512 + s + 2 * t = x) :
    TcShared.decode x = some (stepDescriptor (16 * s) 0 t) := by
  have h0 : x / 2305843009213693952 % 8 = 2 := by omega
  have h1 : x < 18446744073709551616 := by omega
  have h2 : x / 32768 % 2 = 0 := by omega
  have h3 : x / 2147483648 % 2 = 0 := by omega
  have h4 : x / 70368744177664 % 8 = 1 := by omega
  have h5 : x / 18014398509481984 % 128 = 0 := by omega
  have h6 : x % 32768 = s + 2 * t := by omega
  have h7 : x / 65536 % 32768 = 0 := by omega
  have h8 : x / 4294967296 % 16384 = 64 := by omega
  have h9 : x / 562949953421312 % 8 = 0 := by omega
  have h10 : x / 4503599627370496 % 2 = 0 := by omega
  have h11 : x / 9007199254740992 % 2 = 0 := by omega
  simp only [TcShared.decode, Nat.reducePow, h0, TcShared.decodeSwizzle, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, and_self, ↓reduceIte, Nat.reduceMul]
  simp only [stepDescriptor, Option.some.injEq, TcShared.Descriptor.mk.injEq]
  exact ⟨by ring, trivial, trivial, trivial, rfl, rfl, trivial⟩

/-- **Production hand-off.** The operand descriptor the production PTX passes for K step
`t < 4` of an `A` stage at `16 s` (a 128-byte-aligned address) addresses, for every row,
contraction index and byte, exactly the shared byte the stage's TMA load wrote. -/
theorem production_mma_reads_tma {base s t y k byte : Nat} {cls : AllocationClass}
    {origin : Fin 2 → Int} {cta : Nat} {mbar : Loc} {ca : Bool} {grp : CtaGroup}
    (hal : (16 * s) % 128 = 0) (hs : s + 2 * t < 32768) (ht : t < 4) (hy : y < 128)
    (hk : k < 16) (hb : byte < 2) :
    (TensorCopy.writeLoc (stageCopy (mapA base cls) origin cta (16 * s) mbar ca grp)
        (16 * t + k) y byte).map Loc.addr =
      (TcShared.decode (4611756662049472512 + s + 2 * t)).bind
        fun d => TcShared.byteAddress 2 .k d y k byte := by
  rw [production_descriptor hs rfl, Option.bind_some]
  exact tma_mma_same_byte hal ht hy hk hb

end PTX.Kernels.Fp16Gemm8192
end

section
/-! Global byte addresses selected by the unchanged production tensor maps.

These are address and launch-allocation facts. No shared-memory contents, completed
copy, or synchronization relation is assumed or established here.
-/
namespace PTX.Kernels.Fp16Gemm8192
open PTX TensorDescriptor
noncomputable section

/-- The instruction operand order is inner coordinate, then outer coordinate. -/
@[expose] def tensorOrigin (inner outer : Nat) : Fin 2 → Int :=
  fun axis => if axis.val = 0 then (inner : Int) else (outer : Int)

private theorem tensor_coord {boxInner boxOuter ox oy x y : Nat}
    {base : Nat} {sw : TensorSwizzle.Mode} {cls : AllocationClass} :
    TensorTile.coord (encodeTiled .f16 base 8192 8192 16384 boxInner boxOuter sw cls).box
      (tensorOrigin ox oy) (fun axis => if axis.val = 0 then x else y) =
        tensorOrigin (ox+x) (oy+y) := by
  funext axis
  fin_cases axis <;> simp [TensorTile.coord,TensorTile.step,encodeTiled,tensorOrigin]

/-- A single lookup lemma covers all three production maps; their boxes and
shared swizzles do not change the global row-major address calculation. -/
theorem tensor_lookup_element {base row col byte boxInner boxOuter : Nat}
    {sw : TensorSwizzle.Mode} {cls : AllocationClass}
    (hr : row < 8192) (hc : col < 8192) (hb : byte < 2) :
    TensorAddress.lookup
      (geometry (encodeTiled .f16 base 8192 8192 16384 boxInner boxOuter sw cls))
      (tensorOrigin col row) byte = some ((elementLoc base row col).at byte).addr := by
  apply (TensorAddress.lookup_some_iff _ _ _ _).mpr
  refine ⟨?_,hb,?_⟩
  · intro axis
    fin_cases axis
    · simp only [geometry,encodeTiled,tensorOrigin,ite_true]
      exact ⟨Int.natCast_nonneg _,by omega⟩
    · simp only [geometry,encodeTiled,tensorOrigin,show (1:Nat) ≠ 0 by decide,ite_false]
      exact ⟨Int.natCast_nonneg _,by omega⟩
  · have hzero : Fin.cases Format.f16.bytes (fun _ : Fin 1 => 16384) (0:Fin 2) = 2 := rfl
    have hone : Fin.cases Format.f16.bytes (fun _ : Fin 1 => 16384) (1:Fin 2) = 16384 := by
      rw [←Fin.succ_zero_eq_one,Fin.cases_succ]
    unfold TensorAddress.byteAddress
    rw [Fin.sum_univ_two]
    simp only [hzero,hone,tensorOrigin,
      Fin.val_zero,Fin.val_one,ite_true,show (1:Nat) ≠ 0 by decide,ite_false,
      Int.toNat_natCast,elementLoc,Loc.at,geometry,encodeTiled]
    omega

private theorem store_writeLoc_of_lookup {d : Descriptor 1} {origin : Fin 2 → Int} {sh : Loc}
    {x y byte address : Nat}
    (hx : x < TensorTile.count d.box 0)
    (hy : y < TensorTile.count d.box 1) (hb : byte < d.format.bytes)
    (hl : TensorAddress.lookup (geometry d)
      (TensorTile.coord d.box origin (fun axis => if axis.val = 0 then x else y))
      byte = some address) :
    TensorStore.writeLoc ⟨⟨1, d, origin, sh, none⟩, none⟩ x y byte = some ⟨.global,0,address⟩ := by
  have hy' : y < TensorTile.rows d.box := hy
  unfold TensorStore.writeLoc TensorTransfer.slotAt
  rw [dite_eq_left hx,dite_eq_left hy',dite_eq_left hb]
  have hindex : TensorTransfer.index
      (⟨⟨x,hx⟩,⟨y,hy'⟩,⟨byte,hb⟩⟩ : TensorTransfer.Slot d) =
      (fun axis => if axis.val = 0 then x else y) := by
    funext axis; fin_cases axis <;> rfl
  change (TensorAddress.lookup (geometry d)
    (TensorTile.coord d.box origin (TensorTransfer.index
      (⟨⟨x,hx⟩,⟨y,hy'⟩,⟨byte,hb⟩⟩ : TensorTransfer.Slot d)))
    byte).map (fun a => (⟨.global,0,a⟩ : Loc)) = some ⟨.global,0,address⟩
  rw [hindex,hl]
  rfl

private theorem store_writeLoc_element {d : Descriptor 1} {origin : Fin 2 → Int} {sh : Loc}
    {base ox oy x y byte boxInner boxOuter : Nat} {sw : TensorSwizzle.Mode}
    {cls : AllocationClass}
    (hd : d = encodeTiled .f16 base 8192 8192 16384 boxInner boxOuter sw cls)
    (ho : origin = tensorOrigin ox oy) (hx : x < boxInner) (hy : y < boxOuter)
    (hb : byte < 2) (hr : oy+y < 8192) (hc : ox+x < 8192) :
    TensorStore.writeLoc ⟨⟨1, d, origin, sh, none⟩, none⟩ x y byte =
      some ((elementLoc base (oy+y) (ox+x)).at byte) := by
  apply store_writeLoc_of_lookup
  · simpa [hd,encodeTiled,TensorTile.count,TensorTile.step] using hx
  · simpa [hd,encodeTiled,TensorTile.count,TensorTile.step] using hy
  · simpa [hd,encodeTiled,Format.bytes] using hb
  · subst hd ho
    rw [tensor_coord]
    exact tensor_lookup_element hr hc hb

/-- One of eight 32-column output slices. -/
@[expose] def outputOrigin (task rank consumer slice : Nat) : Fin 2 → Int :=
  tensorOrigin (outputCol (tileN task) slice 0) (outputRow (tileM task) rank consumer 0)

/-- Every selected output byte has the intended in-bounds D matrix destination. -/
theorem output_writeLoc {base task rank consumer slice x y byte : Nat}
    {cls : AllocationClass} {shared : Loc}
    (ht : task < 512) (hrank : rank < 2) (hconsumer : consumer < 2)
    (hs : slice < 8) (hx : x < 32) (hy : y < 128) (hb : byte < 2) :
    TensorStore.writeLoc
      ⟨⟨1, Fp16Gemm8192.mapD base cls, outputOrigin task rank consumer slice, shared, none⟩,
        none⟩ x y byte =
      some ((elementLoc base (outputRow (tileM task) rank consumer y)
        (outputCol (tileN task) slice x)).at byte) := by
  have hrow := outputRow_lt (tileM_lt ht) hrank hconsumer hy
  have hcol := outputCol_lt (tileN_lt task) hs hx
  have h := store_writeLoc_element
    (d := Fp16Gemm8192.mapD base cls) (origin := outputOrigin task rank consumer slice)
    (sh := shared)
    (hd := rfl) (ho := rfl) hx hy hb
    (show outputRow (tileM task) rank consumer 0+y < 8192 by
      simpa [outputRow] using hrow)
    (show outputCol (tileN task) slice 0+x < 8192 by
      simpa [outputCol] using hcol)
  simpa only [outputRow,outputCol,Nat.add_zero] using h

end
end PTX.Kernels.Fp16Gemm8192
end

section
/-! # What the kernel's assumptions decide

The ideal-arithmetic assumption decides the epilogue's `cvt.rn.f16x2.f32` (`prod_ideal_cvt`);
the cluster-scope assumption widens exactly the sites of `clusterMbarSites`
(`prod_scope_eq`), which are all mbarrier arrivals and waits of the kernel (`prod_scope_at`);
neither allows non-coherent loads (`prod_noNc`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX

/-- The kernel's assumption list as `Theorem.lean` states it; active in every module that imports
this one and works in the `Proof` namespace. -/
scoped notation "Prod" => [Assumptions.idealArith, Assumptions.clusterMbar, Assumptions.pollAgree]

/-- An mbarrier wait or arrival, the operations whose sites `clusterMbar` names. -/
@[expose] def mbarSync : Op → Bool
  | .mbarWait .. | .mbarArrive .. => true
  | _ => false

/-- The assumptions widen exactly the sites of `clusterMbarSites`. -/
theorem prod_scope_eq (pc : Nat) :
    List.any Prod (·.clusterScopeMbar pc) = Assumptions.clusterMbarSites.contains pc := by
  simp [Assumptions.idealArith, Assumptions.clusterMbar, Assumption.clusterScopeMbarAt,
    Assumptions.pollAgree, Assumption.pollAgreeAt]

/-- Every mbarrier wait or arrival of the kernel is widened. -/
theorem prod_scope_at {pc : Nat} {ins : Instr} (hc : kernel.code[pc]? = some ins)
    (hs : mbarSync ins.op = true) : List.any Prod (·.clusterScopeMbar pc) = true := by
  rw [prod_scope_eq, Assumptions.clusterMbarSites_eq, List.contains_iff_mem, List.mem_filter,
    List.mem_range]
  refine ⟨(List.getElem?_eq_some_iff.mp hc).1, ?_⟩
  rw [hc, Option.map_some]
  revert hs
  generalize ins.op = op
  cases op <;> simp [mbarSync]

/-- No assumption allows a non-coherent load. -/
theorem prod_noNc (pc : Nat) : List.any Prod (·.ncLoads pc) = false := by
  simp [Assumptions.idealArith, Assumptions.clusterMbar, Assumption.clusterScopeMbarAt,
    Assumptions.pollAgree, Assumption.pollAgreeAt]

/-- The epilogue's conversions are ideal. -/
theorem prod_ideal_cvt : Assumption.IdealFor Prod .cvtRnF16x2F32 :=
  Assumption.idealFor_head (by decide)

/-- An epilogue conversion with a NaN operand, which the ideal rule declines, takes the Core
rule. -/
theorem prod_decline_cvt : Assumption.DeclineCore Prod .cvtRnF16x2F32 :=
  Assumption.declineCore_head fun a ha _ _ _ _ _ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl

/-- No assumption has a local rule for an operation with no floating form: the core rule
applies. -/
theorem prod_localRule_none {op : Op} (h : Assumption.FloatForm.ofOp op = none) (L : Launch)
    (g : Nat) (t : TState) : ∀ a ∈ Prod, a.localRule L g t op = none := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact Assumption.idealReal_localRule_none fun f hf => by rw [h] at hf; cases hf
  · rfl
  · rfl

/-- No assumption has a local rule for a branch: the core rule applies. -/
theorem prod_localRule_bra (L : Launch) (g : Nat) (t : TState) (target : Nat) (uni : Bool) :
    ∀ a ∈ Prod, a.localRule L g t (.bra target uni) = none :=
  prod_localRule_none (by simp [Assumption.FloatForm.ofOp]) L g t

/-- No assumption names the 128-bit unpack of a register into two halves. -/
theorem prod_noUnpack128 : V5.Domain.NoUnpack128 Prod := fun lo hi src L g t =>
  prod_localRule_none (op := .move ⟨.unpack, .int .b 128, [some lo, some hi], [.reg src]⟩)
    (by simp [Assumption.FloatForm.ofOp]) L g t

/-- No assumption names the 128-bit pack of two halves into one register. -/
theorem prod_noPack128 : V5.Domain.NoPack128 Prod := fun d lo hi L g t =>
  prod_localRule_none (op := .move ⟨.pack, .int .b 128, [some d], [.reg lo, .reg hi]⟩)
    (by simp [Assumption.FloatForm.ofOp]) L g t

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! # The launch's cluster layout as the threads see it

Every thread lies in a CTA of the grid, and `mapa` to rank 0 gives the cluster leader's copy
of an address: the cluster of a CTA `c` is the pair `2 * (c / 2)`, `2 * (c / 2) + 1`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX

theorem cta_lt {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) : g / L.block < L.grid := by
  unfold Launch.threads at hg
  rw [hpre.block] at hg ⊢
  omega

/-- The cluster of CTA `c` is the pair `c / 2`. -/
theorem clusterOfCta_eq {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) (c : Nat) :
    L.clusterOfCta c = c / 2 := by
  rw [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]

/-- The rank of CTA `c` in its cluster is its low bit. -/
theorem rankOfCta_eq {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) (c : Nat) :
    L.rankOfCta c = c % 2 := by
  rw [Launch.oneDim_rankOfCta hpre.oneDimLaunch.1, hpre.cluster]

/-- Cluster `k` starts at CTA `2 * k`. -/
theorem clusterStart_eq {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) (k : Nat) :
    L.clusterStart k = k * 2 := by
  rw [Launch.oneDim_clusterStart hpre.oneDimLaunch.1, hpre.cluster]

/-- Every cluster has two CTAs. -/
theorem clusterSizeOf_eq {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0)
    (c : Nat) : L.clusterSizeOf c = 2 := by
  rw [Launch.oneDim_clusterSizeOf hpre.oneDimLaunch.1, hpre.cluster]

/-- Rank `r < 2` of the cluster of CTA `c` is CTA `c / 2 * 2 + r`. -/
theorem peerCta_eq {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) {c r : Nat}
    (hc : c < L.grid) (hr : r < 2) : L.peerCta c r = some (c / 2 * 2 + r) := by
  have hg := hpre.grid
  have hpeer : c / 2 * 2 + r < L.grid := by omega
  simp [Launch.peerCta, clusterStart_eq hpre, clusterOfCta_eq hpre, clusterSizeOf_eq hpre, hc, hr,
    hpeer]

/-- `mapa` to rank 0: the cluster leader's copy of the address. -/
theorem map_zero {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) (a : Nat) :
    L.mapShared (g / L.block) 0 ⟨.shared, g / L.block, a⟩ =
      some ⟨.shared, 2 * ((g / L.block) / 2), a⟩ := by
  have hcta := cta_lt hpre hg
  have hdim := hpre.oneDimLaunch.1
  have hstart : L.clusterStart (L.clusterOfCta (g / L.block)) = 2 * ((g / L.block) / 2) := by
    rw [Launch.oneDim_clusterStart hdim, Launch.oneDim_clusterOfCta hdim, hpre.cluster,
      Nat.mul_comm]
  have hsize : 0 < L.clusterSizeOf (g / L.block) := by
    rw [Launch.oneDim_clusterSizeOf hdim, hpre.cluster]
    decide
  have hpeer : 2 * ((g / L.block) / 2) < L.grid := by
    rw [hpre.grid] at hcta ⊢
    omega
  simp [Launch.mapShared, Launch.peerCta, hcta, hsize, hpeer, hstart]

end PTX.Kernels.Fp16Gemm8192.Proof
end

section
/-! Exact real arithmetic of the production kernel's K=16 MMA steps.

Operand-element equations are explicit premises. Their derivation from actual TMA
and MMA byte observations belongs to the kernel's memory proof. These lemmas add no
execution, completion or visibility assumptions. Disabled input-D needs no old value.
-/
namespace PTX.Kernels.Fp16Gemm8192
open PTX
noncomputable section

/-- A consecutive segment of the mathematical output dot product. -/
@[expose] def segmentDot (P : Params) (row col first count : Nat) : ℝ :=
  ∑ k ∈ Finset.range count, P.a row (first + k) * P.b col (first + k)

@[simp] theorem prefixDot_zero (P : Params) (row col : Nat) :
    prefixDot P row col 0 = 0 := by simp [prefixDot]

@[simp] theorem segmentDot_zero (P : Params) (row col first : Nat) :
    segmentDot P row col first 0 = 0 := by simp [segmentDot]

theorem segmentDot_succ (P : Params) (row col first n : Nat) :
    segmentDot P row col first (n + 1) = segmentDot P row col first n +
      P.a row (first + n) * P.b col (first + n) := by
  exact Finset.sum_range_succ _ _

@[simp] theorem segmentDot_from_zero (P : Params) (row col count : Nat) :
    segmentDot P row col 0 count = prefixDot P row col count := by
  simp only [segmentDot, prefixDot, Nat.zero_add]

theorem prefixDot_add (P : Params) (row col first count : Nat) :
    prefixDot P row col (first + count) =
      prefixDot P row col first + segmentDot P row col first count := by
  exact Finset.sum_range_add _ _ _

/-- Rebuilding the exact two-byte FP16 slice gives its real payload. -/
theorem idealMmaElement_of_bytes {bytes : List (Option Byte)} {row k : Nat} {x : ℝ}
    (hb : (bytes.drop (2 * (row * 16 + k))).take 2 =
      (Value.float .f16 x).toBytes.map some) :
    Assumption.idealMmaElement (.f16 .f16 .f32) .a bytes row k = .ok x := by
  have hb' : TcMma.elementBytes (.f16 .f16 .f32) bytes row k =
      (Value.float .f16 x).toBytes.map some := by
    rw [← hb]
    simp [TcMma.elementBytes, TcMma.Kind.k, TcMma.Kind.width, Nat.mul_comm]
  unfold Assumption.idealMmaElement
  dsimp only
  rw [hb']
  simp [rebuild, Value.toBytes, Value.byteAt, Value.bytes, FloatFmt.bytes,
    valFloat, List.range_succ]
  rfl

/-- The profile's recursive dot product is the intended consecutive real segment
when each observed operand element has the intended value. -/
theorem idealMmaDot_segment {P : Params} {d : TcMma.Descriptor}
    {a b : List (Option Byte)} {row col globalRow globalCol first n : Nat}
    (hkind : d.kind = .f16 .f16 .f32) (hnegA : d.negateA = false) (hnegB : d.negateB = false)
    (ha : ∀ k < n, Assumption.idealMmaElement (.f16 .f16 .f32) .a a row k =
      .ok (P.a globalRow (first + k)))
    (hb : ∀ k < n, Assumption.idealMmaElement (.f16 .f16 .f32) .b b col k =
      .ok (P.b globalCol (first + k))) :
    Assumption.idealMmaDot d a b row col n =
      .ok (segmentDot P globalRow globalCol first n) := by
  induction n with
  | zero =>
    simp [Assumption.idealMmaDot]
    rfl
  | succ n ih =>
    have hn : n < n + 1 := Nat.lt_succ_self n
    have hdot := ih (fun k hk => ha k (Nat.lt_succ_of_lt hk))
      (fun k hk => hb k (Nat.lt_succ_of_lt hk))
    rw [Assumption.idealMmaDot, hdot, hkind, ha n hn, hb n hn]
    simp [hnegA, hnegB, segmentDot_succ]
    rfl

/-- One valid FP16-input/FP32-output issue computes its K=16 segment plus the
supplied old-accumulator interpretation. -/
theorem execIdealMma_segment {P : Params} {d : TcMma.Descriptor}
    {a b : List (Option Byte)} {row col globalRow globalCol first : Nat}
    {accumulate : Bool} {old : Option Value} {previous : ℝ}
    (hkind : d.kind = .f16 .f16 .f32) (hv : TcMma.Valid d)
    (hr : row < d.m) (hc : col < d.n)
    (halen : a.length = d.m * 16 * 2) (hblen : b.length = d.n * 16 * 2)
    (hws : d.ws = false) (hnegA : d.negateA = false) (hnegB : d.negateB = false)
    (ha : ∀ k < 16, Assumption.idealMmaElement (.f16 .f16 .f32) .a a row k =
      .ok (P.a globalRow (first + k)))
    (hb : ∀ k < 16, Assumption.idealMmaElement (.f16 .f16 .f32) .b b col k =
      .ok (P.b globalCol (first + k)))
    (hprevious : Assumption.idealMmaAccumulator .f32 accumulate old = .ok previous) :
    Assumption.execIdealMma d accumulate a b old row col =
      .ok (.float .f32 (segmentDot P globalRow globalCol first 16 + previous)) := by
  have hdot := idealMmaDot_segment hkind hnegA hnegB ha hb
  have hsh : TcMma.operandRow d row col = row := by simp [TcMma.operandRow, hws]
  have hal : a.length = TcMma.Operand.bytes .a d := by
    simp [TcMma.Operand.bytes, TcMma.Operand.rows, TcMma.Operand.extent, hws, hkind,
      TcMma.Kind.k, TcMma.Kind.width, halen]
  have hbl : b.length = TcMma.Operand.bytes .b d := by
    simp [TcMma.Operand.bytes, TcMma.Operand.rows, TcMma.Operand.extent, hkind,
      TcMma.Kind.k, TcMma.Kind.width, hblen]
  simp [Assumption.execIdealMma, hkind, hv, hr, hc, hal, hbl, hsh, TcMma.Kind.k, hdot, hprevious]
  rfl

end
end PTX.Kernels.Fp16Gemm8192
end

section
/-! CLC ownership and finite task accounting for the unchanged production launch.

These theorems concern the scheduler arbitration and the identity encoded in its
responses. They do not assert that a worker has computed a claimed output tile.
In particular, no failed response is treated as proof that the grid is exhausted.
-/
namespace PTX.Kernels.Fp16Gemm8192
open PTX
noncomputable section

/-- The frozen launch has 1024 CTAs, in pairs, hence 512 logical cluster tasks. The launch
condition is needed because `Clc.ValidTask` also requires the cluster placement
(`Launch.clusterGridValid`) and the CTA coordinates of a cluster's first CTA. -/
theorem clc_valid_task_iff {L : Launch} (hlaunch : L.oneDimLaunch) (hgrid : L.grid = 1024)
    (hcluster : L.clusterSize.val = 2) {task : Nat} :
    Clc.ValidTask L task ↔ task < 512 := by
  have hcgv := Launch.oneDimLaunch_clusterGridValid hlaunch
  rw [Clc.validTask_oneDim hlaunch.1, hgrid, hcluster]
  simp only [hcgv, true_and]
  omega

end
end PTX.Kernels.Fp16Gemm8192
end
