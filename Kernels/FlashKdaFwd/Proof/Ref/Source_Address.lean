-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashKdaFwd.Proof.Ref.TensorLoad
public import Kernels.FlashKdaFwd.Proof.Ref.Swizzle
public import Lemmas.Hw.Tensor.LoadWritten
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Shapes
public import Kernels.FlashKdaFwd.Math.Batches
public import Kernels.FlashKdaFwd.Proof.Values.Ends.Defs
public import Kernels.FlashKdaFwd.Proof.Ref.Producer_Loads
public import Kernels.FlashKdaFwd.Proof.Values.Contract
public import Lemmas.Hw.Step.TensorDrain
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass

section

public section

/-! # The bytes of a tensor load, in closed form (generic part)

A tensor load ("copy") moves a box of a global tensor into shared memory. The model
(`Core/Async/Tensor`) describes it byte by byte: a *slot* `(x, y, k)` is byte `k` of the element
in column `x` (the innermost dimension) of row `y` of the box; the load reads the slot's global
byte (`TensorCopy.readLoc`), or nothing when the element is outside the tensor, and writes the
slot's shared byte (`TensorCopy.writeLoc`) with the byte it read, or with the descriptor's fill.

This file states these three things without the model's intermediate definitions, for the boxes
the kernel uses: every dimension is traversed with stride one, and the box spans one index of
its last dimension (ranks 2 and 3). Nothing here names the kernel's maps.

* `copyOf d origin sb mb`: the copy through descriptor `d` of the box at `origin`, to the shared
  location `sb`, completing on the mbarrier `mb` (what `Ref/TensorLoad.lean: loadSpec` builds);
  `originOf vs`: the origin given by the list `vs` of the instruction's coordinates.
* **Source address**: `readLoc1`, `readLoc2`, `readLoc3` (rank 1, 2, 3): for a slot of the box,
  `readLoc` is the byte `base + Σ coordinate × stride + k` when every coordinate is below its
  extent, and nothing otherwise. `readLoc_of_source` turns the model's `source` of a slot into a
  `readLoc`.
* **Destination address**: `writeLoc_plain` (no swizzle: `sb + y × row bytes + x × element
  bytes + k`) and `writeLoc_b32` (the 32-byte swizzle of a tile whose base is a multiple of 128:
  the kernel's swizzle `swzAbs` of the same address).
* **Content**, for the record `rec` of a load in a consistent execution, once the load has
  notified its mbarrier (only then has it written every slot): `writeByte_copied` (a slot whose
  global byte has a launch value that no write covers holds that value) and `writeByte_filled`
  (a slot outside the tensor holds the byte of the descriptor's fill). `spec_of_issue` says the
  record of an issue event is of the issue's copy.

Words: the *record* of a load is the model's observation of what the load has done so far
(`Execution.tensor`); it is *notified* when the load has signalled its mbarrier. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Source
open PTX TensorDescriptor
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Ref

noncomputable section

/-- **A tile copy**: through descriptor `d`, the box at `origin`, to the shared location `sb`,
completing on the mbarrier `mb`, with cluster addresses and CTA group one. -/
abbrev copyOf {outer : Nat} (d : Descriptor outer) (origin : Fin (outer + 1) → Int)
    (sb mb : Loc) : TensorCopy.Spec := ⟨⟨outer, d, origin, sb, none⟩, mb, true, .one⟩

/-- **The origin of a box** from the coordinates of the instruction, innermost first (what
`Ref/TensorLoad.lean: loadSpec` records). -/
abbrev originOf {n : Nat} (vs : List Nat) : Fin n → Int :=
  fun axis => ((vs.getD axis.val 0 : Nat) : Int)

/-- The slot of a position inside the box. -/
theorem slotAt_eq {outer : Nat} (d : Descriptor outer) {x y k : Nat}
    (hx : x < TensorTile.count d.box 0) (hy : y < TensorTile.rows d.box)
    (hk : k < d.format.bytes) :
    TensorTransfer.slotAt d x y k = some ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨k, hk⟩⟩ := by
  unfold TensorTransfer.slotAt
  rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left hk]

/-- The rows of a rank-2 box with unit traversal that spans one index of dimension 1. -/
theorem rows2 {d : Descriptor 1} (ht : ∀ a, d.box.traversal a = 1) (h1 : d.box.size 1 = 1) :
    TensorTile.rows d.box = 1 := by
  show TensorTile.count d.box 1 = _
  simp [TensorTile.count, TensorTile.step, ht, h1]

/-- A rank-1 box has one row. -/
theorem rows1 (d : Descriptor 0) : TensorTile.rows d.box = 1 := rfl

/-! ### The global address of a slot -/

/-- **Rank 3**: the global address of a slot of a box with unit traversal that spans one index of
dimension 2. -/
theorem globalAddress3 {d : Descriptor 2} (ht : ∀ a, d.box.traversal a = 1)
    (h2 : d.box.size 2 = 1) {origin : Fin 3 → Int} {v0 v1 v2 : Nat} (ho0 : origin 0 = v0)
    (ho1 : origin 1 = v1) (ho2 : origin 2 = v2) (slot : TensorTransfer.Slot d) :
    TensorTransfer.globalAddress d origin none slot =
      if v0 + slot.1.val < d.extent 0 ∧ v1 + slot.2.1.val < d.extent 1 ∧ v2 < d.extent 2 then
        some (d.base + ((v0 + slot.1.val) * d.format.bytes +
          (v1 + slot.2.1.val) * d.outerStride 0 + v2 * d.outerStride 1) + slot.2.2.val)
      else none := by
  obtain ⟨c0, c1, c2⟩ := coord3 ht h2 origin slot
  rw [ho0] at c0
  rw [ho1] at c1
  rw [ho2] at c2
  have hb : slot.2.2.val < (geometry d).elementBytes := slot.2.2.isLt
  unfold TensorTransfer.globalAddress TensorAddress.lookup
  by_cases h : v0 + slot.1.val < d.extent 0 ∧ v1 + slot.2.1.val < d.extent 1 ∧ v2 < d.extent 2
  · have hc : ∀ axis : Fin 3, 0 ≤ TensorTransfer.coord d origin none slot axis ∧
        TensorTransfer.coord d origin none slot axis <
          (((geometry d).extent axis : Nat) : Int) := by
      intro axis
      fin_cases axis
      · show 0 ≤ TensorTransfer.coord d origin none slot 0 ∧
          TensorTransfer.coord d origin none slot 0 < ((d.extent 0 : Nat) : Int)
        rw [c0]
        omega
      · show 0 ≤ TensorTransfer.coord d origin none slot 1 ∧
          TensorTransfer.coord d origin none slot 1 < ((d.extent 1 : Nat) : Int)
        rw [c1]
        omega
      · show 0 ≤ TensorTransfer.coord d origin none slot 2 ∧
          TensorTransfer.coord d origin none slot 2 < ((d.extent 2 : Nat) : Int)
        rw [c2]
        omega
    rw [ite_eq_left h, ite_eq_left ⟨hc, hb⟩]
    unfold TensorAddress.byteAddress
    rw [Fin.sum_univ_three, c0, c1, c2]
    show some (d.base + (((v0 : Int) + (slot.1.val : Int)).toNat * d.format.bytes +
      ((v1 : Int) + (slot.2.1.val : Int)).toNat * d.outerStride 0 +
      ((v2 : Nat) : Int).toNat * d.outerStride 1) + slot.2.2.val) = _
    rw [show ((v0 : Int) + (slot.1.val : Int)).toNat = v0 + slot.1.val by omega,
      show ((v1 : Int) + (slot.2.1.val : Int)).toNat = v1 + slot.2.1.val by omega,
      Int.toNat_natCast]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨hc, -⟩
    apply h
    have h0 := hc 0
    have h1 := hc 1
    have h2' := hc 2
    rw [c0] at h0
    rw [c1] at h1
    rw [c2] at h2'
    change _ ∧ _ < ((d.extent 0 : Nat) : Int) at h0
    change _ ∧ _ < ((d.extent 1 : Nat) : Int) at h1
    change _ ∧ _ < ((d.extent 2 : Nat) : Int) at h2'
    omega

/-- **Rank 2**: the global address of a slot of a box with unit traversal that spans one index of
dimension 1. -/
theorem globalAddress2 {d : Descriptor 1} (ht : ∀ a, d.box.traversal a = 1)
    (h1 : d.box.size 1 = 1) {origin : Fin 2 → Int} {v0 v1 : Nat} (ho0 : origin 0 = v0)
    (ho1 : origin 1 = v1) (slot : TensorTransfer.Slot d) :
    TensorTransfer.globalAddress d origin none slot =
      if v0 + slot.1.val < d.extent 0 ∧ v1 < d.extent 1 then
        some (d.base + ((v0 + slot.1.val) * d.format.bytes + v1 * d.outerStride 0) +
          slot.2.2.val)
      else none := by
  obtain ⟨c0, c1⟩ := coord2 ht h1 origin slot
  rw [ho0] at c0
  rw [ho1] at c1
  have hb : slot.2.2.val < (geometry d).elementBytes := slot.2.2.isLt
  unfold TensorTransfer.globalAddress TensorAddress.lookup
  by_cases h : v0 + slot.1.val < d.extent 0 ∧ v1 < d.extent 1
  · have hc : ∀ axis : Fin 2, 0 ≤ TensorTransfer.coord d origin none slot axis ∧
        TensorTransfer.coord d origin none slot axis <
          (((geometry d).extent axis : Nat) : Int) := by
      intro axis
      fin_cases axis
      · show 0 ≤ TensorTransfer.coord d origin none slot 0 ∧
          TensorTransfer.coord d origin none slot 0 < ((d.extent 0 : Nat) : Int)
        rw [c0]
        omega
      · show 0 ≤ TensorTransfer.coord d origin none slot 1 ∧
          TensorTransfer.coord d origin none slot 1 < ((d.extent 1 : Nat) : Int)
        rw [c1]
        omega
    rw [ite_eq_left h, ite_eq_left ⟨hc, hb⟩]
    unfold TensorAddress.byteAddress
    rw [Fin.sum_univ_two, c0, c1]
    show some (d.base + (((v0 : Int) + (slot.1.val : Int)).toNat * d.format.bytes +
      ((v1 : Nat) : Int).toNat * d.outerStride 0) + slot.2.2.val) = _
    rw [show ((v0 : Int) + (slot.1.val : Int)).toNat = v0 + slot.1.val by omega,
      Int.toNat_natCast]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨hc, -⟩
    apply h
    have h0 := hc 0
    have h1' := hc 1
    rw [c0] at h0
    rw [c1] at h1'
    change _ ∧ _ < ((d.extent 0 : Nat) : Int) at h0
    change _ ∧ _ < ((d.extent 1 : Nat) : Int) at h1'
    omega

/-- **Rank 1**: the global address of a slot of a box. -/
theorem globalAddress1 {d : Descriptor 0} {origin : Fin 1 → Int} {v0 : Nat}
    (ho0 : origin 0 = v0) (slot : TensorTransfer.Slot d) :
    TensorTransfer.globalAddress d origin none slot =
      if v0 + slot.1.val < d.extent 0 then
        some (d.base + (v0 + slot.1.val) * d.format.bytes + slot.2.2.val)
      else none := by
  have c0 := coord1 origin slot
  rw [ho0] at c0
  have hb : slot.2.2.val < (geometry d).elementBytes := slot.2.2.isLt
  unfold TensorTransfer.globalAddress TensorAddress.lookup
  by_cases h : v0 + slot.1.val < d.extent 0
  · have hc : ∀ axis : Fin 1, 0 ≤ TensorTransfer.coord d origin none slot axis ∧
        TensorTransfer.coord d origin none slot axis <
          (((geometry d).extent axis : Nat) : Int) := by
      intro axis
      fin_cases axis
      show 0 ≤ TensorTransfer.coord d origin none slot 0 ∧
        TensorTransfer.coord d origin none slot 0 < ((d.extent 0 : Nat) : Int)
      rw [c0]
      omega
    rw [ite_eq_left h, ite_eq_left ⟨hc, hb⟩]
    unfold TensorAddress.byteAddress
    rw [Fin.sum_univ_one, c0]
    show some (d.base + ((v0 : Int) + (slot.1.val : Int)).toNat * d.format.bytes +
      slot.2.2.val) = _
    rw [show ((v0 : Int) + (slot.1.val : Int)).toNat = v0 + slot.1.val by omega]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨hc, -⟩
    apply h
    have h0 := hc 0
    rw [c0] at h0
    change _ ∧ _ < ((d.extent 0 : Nat) : Int) at h0
    omega

/-! ### The global byte a slot is read from -/

/-- **Rank 3: the source byte of slot `(x, y, k)`** of a box with unit traversal that spans one
index of dimension 2, at the origin `(v0, v1, v2)`: byte `k` of element
`(v0 + x, v1 + y, v2)` when that element exists. -/
theorem readLoc3 {d : Descriptor 2} (ht : ∀ a, d.box.traversal a = 1) (h2 : d.box.size 2 = 1)
    {origin : Fin 3 → Int} {v0 v1 v2 : Nat} (ho0 : origin 0 = v0) (ho1 : origin 1 = v1)
    (ho2 : origin 2 = v2) (sb mb : Loc) {x y k : Nat} (hx : x < d.box.size 0)
    (hy : y < d.box.size 1) (hk : k < d.format.bytes) :
    TensorCopy.readLoc (copyOf d origin sb mb) x y k =
      if v0 + x < d.extent 0 ∧ v1 + y < d.extent 1 ∧ v2 < d.extent 2 then
        some ⟨.global, 0, d.base + ((v0 + x) * d.format.bytes + (v1 + y) * d.outerStride 0 +
          v2 * d.outerStride 1) + k⟩
      else none := by
  have hx' : x < TensorTile.count d.box 0 := by rw [count0]; exact hx
  have hy' : y < TensorTile.rows d.box := by rw [rows3 ht h2]; exact hy
  show TensorTransfer.sourceLoc d origin none x y k = _
  unfold TensorTransfer.sourceLoc
  rw [slotAt_eq d hx' hy' hk]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [globalAddress3 ht h2 ho0 ho1 ho2]
  split_ifs <;> rfl

/-- **Rank 2: the source byte of slot `(x, 0, k)`** of a box with unit traversal that spans one
index of dimension 1, at the origin `(v0, v1)`. -/
theorem readLoc2 {d : Descriptor 1} (ht : ∀ a, d.box.traversal a = 1) (h1 : d.box.size 1 = 1)
    {origin : Fin 2 → Int} {v0 v1 : Nat} (ho0 : origin 0 = v0) (ho1 : origin 1 = v1)
    (sb mb : Loc) {x k : Nat} (hx : x < d.box.size 0) (hk : k < d.format.bytes) :
    TensorCopy.readLoc (copyOf d origin sb mb) x 0 k =
      if v0 + x < d.extent 0 ∧ v1 < d.extent 1 then
        some ⟨.global, 0, d.base + ((v0 + x) * d.format.bytes + v1 * d.outerStride 0) + k⟩
      else none := by
  have hx' : x < TensorTile.count d.box 0 := by rw [count0]; exact hx
  have hy' : 0 < TensorTile.rows d.box := by rw [rows2 ht h1]; exact Nat.one_pos
  show TensorTransfer.sourceLoc d origin none x 0 k = _
  unfold TensorTransfer.sourceLoc
  rw [slotAt_eq d hx' hy' hk]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [globalAddress2 ht h1 ho0 ho1]
  split_ifs <;> rfl

/-- **Rank 1: the source byte of slot `(x, 0, k)`** of a box at the origin `v0`. -/
theorem readLoc1 {d : Descriptor 0} {origin : Fin 1 → Int} {v0 : Nat} (ho0 : origin 0 = v0)
    (sb mb : Loc) {x k : Nat} (hx : x < d.box.size 0) (hk : k < d.format.bytes) :
    TensorCopy.readLoc (copyOf d origin sb mb) x 0 k =
      if v0 + x < d.extent 0 then
        some ⟨.global, 0, d.base + (v0 + x) * d.format.bytes + k⟩
      else none := by
  have hx' : x < TensorTile.count d.box 0 := by rw [count0]; exact hx
  have hy' : 0 < TensorTile.rows d.box := Nat.one_pos
  show TensorTransfer.sourceLoc d origin none x 0 k = _
  unfold TensorTransfer.sourceLoc
  rw [slotAt_eq d hx' hy' hk]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [globalAddress1 ho0]
  split_ifs <;> rfl

/-- The model's global source of a slot, as a `readLoc`. -/
theorem readLoc_of_source {s : TensorCopy.Spec} {slot : TensorTransfer.Slot s.descriptor}
    {a : Nat} (h : TensorCopy.source s slot = .global a) :
    TensorCopy.readLoc s slot.1.val slot.2.1.val slot.2.2.val = some ⟨.global, 0, a⟩ := by
  rw [TensorCopy.readLoc_source, slotAt_eq s.descriptor slot.1.isLt slot.2.1.isLt slot.2.2.isLt]
  show (match TensorCopy.source s slot with
    | .global address => some (⟨.global, 0, address⟩ : Loc)
    | .fill .. => none) = _
  rw [h]

/-! ### The shared byte a slot is written to -/

/-- **Without swizzle**, slot `(x, y, k)` is written at the destination plus `y` rows, `x`
elements and `k` bytes. -/
theorem writeLoc_plain {outer : Nat} {d : Descriptor outer} (hsw : d.swizzle = .none)
    (origin : Fin (outer + 1) → Int) (sb mb : Loc) {x y k : Nat}
    (hx : x < TensorTile.count d.box 0) (hy : y < TensorTile.rows d.box)
    (hk : k < d.format.bytes) :
    TensorCopy.writeLoc (copyOf d origin sb mb) x y k =
      some ⟨sb.space, sb.cta,
        sb.addr + (y * (d.box.size 0 * d.format.bytes) + x * d.format.bytes + k)⟩ := by
  show (TensorTransfer.slotAt d x y k).map (copyOf d origin sb mb).sharedLoc = _
  rw [slotAt_eq d hx hy hk, Option.map_some]
  simp only [TensorBox.sharedLoc, TensorTile.sharedByte, TensorTile.linearByte,
    TensorTile.rowBytes, hsw, TensorTile.swizzleWidth, TensorSwizzle.offset_none, count0,
    Nat.max_eq_left (Nat.zero_le _)]

/-- **With the 32-byte swizzle**, for rows of 32 bytes and a destination that is a multiple of
128: slot `(x, y, k)` is written at the kernel's swizzle (`swzAbs`: bit 4 of the address is
flipped when bit 7 is set) of the address it would have without swizzle. -/
theorem writeLoc_b32 {outer : Nat} {d : Descriptor outer} (hsw : d.swizzle = .b32)
    (hrow : d.box.size 0 * d.format.bytes = 32) (origin : Fin (outer + 1) → Int) {sb : Loc}
    (mb : Loc) (hb : sb.addr % 128 = 0) {x y k : Nat} (hx : x < TensorTile.count d.box 0)
    (hy : y < TensorTile.rows d.box) (hk : k < d.format.bytes) :
    TensorCopy.writeLoc (copyOf d origin sb mb) x y k =
      some ⟨sb.space, sb.cta, swzAbs (sb.addr + (y * 32 + x * d.format.bytes + k))⟩ := by
  show (TensorTransfer.slotAt d x y k).map (copyOf d origin sb mb).sharedLoc = _
  rw [slotAt_eq d hx hy hk, Option.map_some, swzAbs_base _ _ hb]
  simp only [TensorBox.sharedLoc, TensorTile.sharedByte, TensorTile.linearByte,
    TensorTile.rowBytes, hsw, TensorTile.swizzleWidth, count0, hrow, Nat.max_self]

/-! ### What a completed load has written -/

variable {L : Launch} {K : Kernel} {A : List Assumption} {mem0 : Mem0} {X : Execution}

/-- **The record of an issue event is of the issue's copy.** -/
theorem spec_of_issue (hX : Consistent L K A mem0 X) {i : EvId} {pc al : Nat}
    {sp : TensorCopy.Spec} {rec : TensorCopy.Observation}
    (hiss : X.get i = some ⟨pc, .tensorIssue al sp⟩) (hrec : X.tensor i = some rec) :
    rec.spec = sp := by
  obtain ⟨⟨al', pc', hio⟩, -⟩ := hX.tensor i rec hrec
  rw [hiss] at hio
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tensorIssue.injEq] at hio
  exact hio.2.2.symm

/-- **A notified load has copied a launch byte that nothing writes**: at a slot whose global
source `l` has the launch value `v` and is covered by no write of the execution, the load's
record holds `v`. -/
theorem writeByte_copied (hX : Consistent L K A mem0 X) {i : EvId}
    {rec : TensorCopy.Observation} (hrec : X.tensor i = some rec)
    (hn : rec.effects.notified = true) {x y k : Nat} {l : Loc} {v : Byte}
    (hl : TensorCopy.readLoc rec.spec x y k = some l) (hm : mem0 l = some (some v))
    (hnw : ∀ w dst bytes, X.MemWrites w dst bytes → ¬ dst.Covers l) :
    TensorCopy.writeByte rec x y k = some v := by
  obtain ⟨b, hb⟩ := writeByte_of_notified hX hrec hn hl
  obtain ⟨⟨addr, hi⟩, -⟩ := hX.tensor i rec hrec
  rw [hb, tensor_writeByte_of_initial hX hrec hi hl hb hm hnw]

/-- **A notified load has filled a slot outside its tensor**: at a slot of the box that has no
global source, the load's record holds the byte of the descriptor's fill. -/
theorem writeByte_filled (hX : Consistent L K A mem0 X) {i : EvId}
    {rec : TensorCopy.Observation} (hrec : X.tensor i = some rec)
    (hn : rec.effects.notified = true) {x y k : Nat}
    (hx : x < TensorTile.count rec.spec.descriptor.box 0)
    (hy : y < TensorTile.rows rec.spec.descriptor.box)
    (hk : k < rec.spec.descriptor.format.bytes)
    (hl : TensorCopy.readLoc rec.spec x y k = none) :
    TensorCopy.writeByte rec x y k = TensorCopy.Content.byte
      (.filled rec.spec.descriptor.fill rec.spec.descriptor.format k) := by
  have hok := (hX.tensor i rec hrec).2.1
  have hs := slotAt_eq rec.spec.descriptor hx hy hk
  obtain ⟨value, hv⟩ := hok.complete hn ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨k, hk⟩⟩
  have hw := hok.writes _ value hv
  rw [TensorCopy.readLoc_source, hs, Option.bind_some] at hl
  have hsrc : TensorCopy.source rec.spec ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨k, hk⟩⟩ =
      .fill rec.spec.descriptor.fill rec.spec.descriptor.format k := by
    unfold TensorCopy.source at hl ⊢
    cases hg : rec.spec.globalAddress ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨k, hk⟩⟩ with
    | none => rfl
    | some a =>
      rw [hg] at hl
      cases hl
  rw [hsrc] at hw
  dsimp only at hw
  simp only [TensorCopy.writeByte, hs, Option.bind_some, hv, hw]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Source

end
end

section

public section

/-! # The bytes of a load through each tensor map of the kernel

`Data/TensorMaps.lean` builds the nine tensor maps the kernel loads through from six shapes:
`tokenMap` (the values `v`), `logitMap` (the gate logits `beta`), `tileRowsMap` (the workspace
arrays `k_decayed`, `q_decayed`, `k_restored`), `totalDecayMap` (`g_total`), `tileSquareMap`
(`INV`, `Mqk`) and `stateMap` (the initial state). For a copy (`copyOf`, `Address.lean`) through
each shape this file gives, with the numbers of the shape filled in:

* `box_*`: the slots of its box (columns, rows, bytes per element);
* `read_*`: the global byte slot `(x, y, k)` is read from, for the box at the coordinates
  `v0, v1, v2` (`originOf`), and the condition under which the element exists (otherwise the
  slot is filled);
* `write_*`: the shared byte slot `(x, y, k)` is written to. Only `stateMap` has a swizzle
  (32 bytes): `write_state` gives the address through the kernel's own swizzle `swzAbs`.

Each is the generic lemma of `Address.lean` at the shape; nothing depends on the launch.

| shape | element | box (columns, rows) | element `(c, r, p)` of the array is at |
|---|---|---|---|
| `tokenMap` | bf16 | 8, 16 | `base + 2 c + 256 H r + 256 p` (`r` token, `p` head) |
| `logitMap` | bf16 | 32, 1 | `base + 2 c` |
| `tileRowsMap` | bf16 | 8, 16 | `base + 2 c + 256 r + 4096 p` (`p` slot) |
| `totalDecayMap` | f32 | 128, 1 | `base + 4 c + 512 p` (`p` slot) |
| `tileSquareMap` | bf16 | 8, 16 | `base + 2 c + 32 r + 512 p` (`p` slot) |
| `stateMap` | f32 | 8, 128 | `base + 4 c + 512 r + 65536 p` (`p` plane) | -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Source
open PTX TensorDescriptor
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Ref

noncomputable section

variable {origin3 : Fin 3 → Int} {origin2 : Fin 2 → Int} {origin1 : Fin 1 → Int} {x y k : Nat}

/-! ### `tokenMap`: the values -/

/-- The box of a values load: 8 features, 16 token rows, 2 bytes per element. -/
theorem box_token (base tokens heads : Nat) (cls : AllocationClass) :
    TensorTile.count (tokenMap base tokens heads cls).box 0 = 8 ∧
      TensorTile.rows (tokenMap base tokens heads cls).box = 16 ∧
      (tokenMap base tokens heads cls).format.bytes = 2 :=
  ⟨count0 _, rows3 (fun _ => rfl) rfl, rfl⟩

/-- The source byte of slot `(x, y, k)` of a values load at feature `v0`, token `v1`, head
`v2`: byte `k` of that element, when the feature, the token and the head exist. -/
theorem read_token (base tokens heads : Nat) (cls : AllocationClass) (v0 v1 v2 : Nat) (sb mb : Loc)
    (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.readLoc
        (copyOf (tokenMap base tokens heads cls) (originOf [v0, v1, v2]) sb mb) x y k =
      if v0 + x < 128 ∧ v1 + y < tokens ∧ v2 < heads then
        some ⟨.global, 0, base + ((v0 + x) * 2 + (v1 + y) * (256 * heads) + v2 * 256) + k⟩
      else none :=
  readLoc3 (d := tokenMap base tokens heads cls) (fun _ => rfl) rfl (v0 := v0) (v1 := v1)
    (v2 := v2) rfl rfl rfl sb mb hx hy hk

/-- The destination of slot `(x, y, k)` of a values load: 16-byte rows, no swizzle. -/
theorem write_token (base tokens heads : Nat) (cls : AllocationClass) (sb mb : Loc)
    (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.writeLoc (copyOf (tokenMap base tokens heads cls) origin3 sb mb) x y k =
      some ⟨sb.space, sb.cta, sb.addr + (y * 16 + x * 2 + k)⟩ := by
  obtain ⟨h0, h1, h2⟩ := box_token base tokens heads cls
  exact writeLoc_plain (d := tokenMap base tokens heads cls) rfl origin3 sb mb (h0 ▸ hx)
    (h1 ▸ hy) hk

/-! ### `logitMap`: the gate logits -/

/-- The box of the logits load: 32 elements, one row, 2 bytes per element. -/
theorem box_logit (base count : Nat) (cls : AllocationClass) :
    TensorTile.count (logitMap base count cls).box 0 = 32 ∧
      TensorTile.rows (logitMap base count cls).box = 1 ∧
      (logitMap base count cls).format.bytes = 2 :=
  ⟨count0 _, rfl, rfl⟩

/-- The source byte of slot `(x, 0, k)` of the logits load at element `v0`: byte `k` of
element `v0 + x`, when it is below the element count. -/
theorem read_logit (base count : Nat) (cls : AllocationClass) (v0 : Nat) (sb mb : Loc)
    (hx : x < 32) (hk : k < 2) :
    TensorCopy.readLoc (copyOf (logitMap base count cls) (originOf [v0]) sb mb) x 0 k =
      if v0 + x < count then some ⟨.global, 0, base + (v0 + x) * 2 + k⟩ else none :=
  readLoc1 (d := logitMap base count cls) (v0 := v0) rfl sb mb hx hk

/-- The destination of slot `(x, 0, k)` of the logits load: consecutive elements. -/
theorem write_logit (base count : Nat) (cls : AllocationClass) (sb mb : Loc) (hx : x < 32)
    (hk : k < 2) :
    TensorCopy.writeLoc (copyOf (logitMap base count cls) origin1 sb mb) x 0 k =
      some ⟨sb.space, sb.cta, sb.addr + (x * 2 + k)⟩ := by
  obtain ⟨h0, h1, h2⟩ := box_logit base count cls
  rw [writeLoc_plain (d := logitMap base count cls) rfl origin1 sb mb (h0 ▸ hx)
    (by rw [h1]; exact Nat.one_pos) hk, Nat.zero_mul, Nat.zero_add]
  rfl

/-! ### `tileRowsMap`: the three workspace arrays of 16 rows by 128 features -/

/-- The box of a row-array load: 8 features, 16 rows, 2 bytes per element. -/
theorem box_rows (base slots : Nat) (cls : AllocationClass) :
    TensorTile.count (tileRowsMap base slots cls).box 0 = 8 ∧
      TensorTile.rows (tileRowsMap base slots cls).box = 16 ∧
      (tileRowsMap base slots cls).format.bytes = 2 :=
  ⟨count0 _, rows3 (fun _ => rfl) rfl, rfl⟩

/-- The source byte of slot `(x, y, k)` of a row-array load at feature `v0`, row `v1`, slot
`v2`. -/
theorem read_rows (base slots : Nat) (cls : AllocationClass) (v0 v1 v2 : Nat) (sb mb : Loc)
    (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.readLoc
        (copyOf (tileRowsMap base slots cls) (originOf [v0, v1, v2]) sb mb) x y k =
      if v0 + x < 128 ∧ v1 + y < 16 ∧ v2 < slots then
        some ⟨.global, 0, base + ((v0 + x) * 2 + (v1 + y) * 256 + v2 * 4096) + k⟩
      else none :=
  readLoc3 (d := tileRowsMap base slots cls) (fun _ => rfl) rfl (v0 := v0) (v1 := v1)
    (v2 := v2) rfl rfl rfl sb mb hx hy hk

/-- The destination of slot `(x, y, k)` of a row-array load: 16-byte rows, no swizzle. -/
theorem write_rows (base slots : Nat) (cls : AllocationClass) (sb mb : Loc) (hx : x < 8)
    (hy : y < 16) (hk : k < 2) :
    TensorCopy.writeLoc (copyOf (tileRowsMap base slots cls) origin3 sb mb) x y k =
      some ⟨sb.space, sb.cta, sb.addr + (y * 16 + x * 2 + k)⟩ := by
  obtain ⟨h0, h1, h2⟩ := box_rows base slots cls
  exact writeLoc_plain (d := tileRowsMap base slots cls) rfl origin3 sb mb (h0 ▸ hx) (h1 ▸ hy) hk

/-! ### `totalDecayMap`: `g_total` -/

/-- The box of the `g_total` load: 128 elements, one row, 4 bytes per element. -/
theorem box_total (base slots : Nat) (cls : AllocationClass) :
    TensorTile.count (totalDecayMap base slots cls).box 0 = 128 ∧
      TensorTile.rows (totalDecayMap base slots cls).box = 1 ∧
      (totalDecayMap base slots cls).format.bytes = 4 :=
  ⟨count0 _, rows2 (fun _ => rfl) rfl, rfl⟩

/-- The source byte of slot `(x, 0, k)` of the `g_total` load at feature `v0`, slot `v1`. -/
theorem read_total (base slots : Nat) (cls : AllocationClass) (v0 v1 : Nat) (sb mb : Loc)
    (hx : x < 128) (hk : k < 4) :
    TensorCopy.readLoc
        (copyOf (totalDecayMap base slots cls) (originOf [v0, v1]) sb mb) x 0 k =
      if v0 + x < 128 ∧ v1 < slots then
        some ⟨.global, 0, base + ((v0 + x) * 4 + v1 * 512) + k⟩
      else none :=
  readLoc2 (d := totalDecayMap base slots cls) (fun _ => rfl) rfl (v0 := v0) (v1 := v1) rfl rfl
    sb mb hx hk

/-- The destination of slot `(x, 0, k)` of the `g_total` load: consecutive elements. -/
theorem write_total (base slots : Nat) (cls : AllocationClass) (sb mb : Loc) (hx : x < 128)
    (hk : k < 4) :
    TensorCopy.writeLoc (copyOf (totalDecayMap base slots cls) origin2 sb mb) x 0 k =
      some ⟨sb.space, sb.cta, sb.addr + (x * 4 + k)⟩ := by
  obtain ⟨h0, h1, h2⟩ := box_total base slots cls
  rw [writeLoc_plain (d := totalDecayMap base slots cls) rfl origin2 sb mb (h0 ▸ hx)
    (by rw [h1]; exact Nat.one_pos) hk, Nat.zero_mul, Nat.zero_add]
  rfl

/-! ### `tileSquareMap`: the two workspace arrays of 16 rows by 16 columns -/

/-- The box of a square-array load: 8 columns, 16 rows, 2 bytes per element. -/
theorem box_square (base slots : Nat) (cls : AllocationClass) :
    TensorTile.count (tileSquareMap base slots cls).box 0 = 8 ∧
      TensorTile.rows (tileSquareMap base slots cls).box = 16 ∧
      (tileSquareMap base slots cls).format.bytes = 2 :=
  ⟨count0 _, rows3 (fun _ => rfl) rfl, rfl⟩

/-- The source byte of slot `(x, y, k)` of a square-array load at column `v0`, row `v1`,
slot `v2`. -/
theorem read_square (base slots : Nat) (cls : AllocationClass) (v0 v1 v2 : Nat) (sb mb : Loc)
    (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.readLoc
        (copyOf (tileSquareMap base slots cls) (originOf [v0, v1, v2]) sb mb) x y k =
      if v0 + x < 16 ∧ v1 + y < 16 ∧ v2 < slots then
        some ⟨.global, 0, base + ((v0 + x) * 2 + (v1 + y) * 32 + v2 * 512) + k⟩
      else none :=
  readLoc3 (d := tileSquareMap base slots cls) (fun _ => rfl) rfl (v0 := v0) (v1 := v1)
    (v2 := v2) rfl rfl rfl sb mb hx hy hk

/-- The destination of slot `(x, y, k)` of a square-array load: 16-byte rows, no swizzle. -/
theorem write_square (base slots : Nat) (cls : AllocationClass) (sb mb : Loc) (hx : x < 8)
    (hy : y < 16) (hk : k < 2) :
    TensorCopy.writeLoc (copyOf (tileSquareMap base slots cls) origin3 sb mb) x y k =
      some ⟨sb.space, sb.cta, sb.addr + (y * 16 + x * 2 + k)⟩ := by
  obtain ⟨h0, h1, h2⟩ := box_square base slots cls
  exact writeLoc_plain (d := tileSquareMap base slots cls) rfl origin3 sb mb (h0 ▸ hx)
    (h1 ▸ hy) hk

/-! ### `stateMap`: the initial state -/

/-- The box of a state load: 8 key columns, 128 value rows, 4 bytes per element. -/
theorem box_state (base planes : Nat) (cls : AllocationClass) :
    TensorTile.count (stateMap base planes cls).box 0 = 8 ∧
      TensorTile.rows (stateMap base planes cls).box = 128 ∧
      (stateMap base planes cls).format.bytes = 4 :=
  ⟨count0 _, rows3 (fun _ => rfl) rfl, rfl⟩

/-- The source byte of slot `(x, y, k)` of a state load at key column `v0`, value row `v1`,
plane `v2`. -/
theorem read_state (base planes : Nat) (cls : AllocationClass) (v0 v1 v2 : Nat) (sb mb : Loc)
    (hx : x < 8) (hy : y < 128) (hk : k < 4) :
    TensorCopy.readLoc
        (copyOf (stateMap base planes cls) (originOf [v0, v1, v2]) sb mb) x y k =
      if v0 + x < 128 ∧ v1 + y < 128 ∧ v2 < planes then
        some ⟨.global, 0, base + ((v0 + x) * 4 + (v1 + y) * 512 + v2 * 65536) + k⟩
      else none :=
  readLoc3 (d := stateMap base planes cls) (fun _ => rfl) rfl (v0 := v0) (v1 := v1)
    (v2 := v2) rfl rfl rfl sb mb hx hy hk

/-- The destination of a state load, for a destination that is a multiple of 128: the kernel's
swizzle of the address without swizzle. -/
theorem write_state (base planes : Nat) (cls : AllocationClass) {sb : Loc} (mb : Loc)
    (hb : sb.addr % 128 = 0) (hx : x < 8) (hy : y < 128) (hk : k < 4) :
    TensorCopy.writeLoc (copyOf (stateMap base planes cls) origin3 sb mb) x y k =
      some ⟨sb.space, sb.cta, swzAbs (sb.addr + (y * 32 + x * 4 + k))⟩ := by
  obtain ⟨h0, h1, h2⟩ := box_state base planes cls
  exact writeLoc_b32 (d := stateMap base planes cls) rfl rfl origin3 mb hb (h0 ▸ hx) (h1 ▸ hy) hk

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Source

end

public section

/-! # The launch bytes the tensor loads read

The tensor loads of the kernel read four global arrays: the values `v`, the gate logits `beta`,
the workspace (six arrays) and the initial state. This file says, from the precondition `Pre`
alone, that every byte of these arrays is a *launch input byte* (`InputByte`): it is in global
memory, the launch gives it a value, and it is no byte of the output array `out` and no byte of
the final state (`Pre`: the two output arrays overlap no input array).

* `WriteFrame P X`: every global write of the execution is to `out` or to the final state. This
  is the field `writeFrame` of `Proof/Top/Wire.lean: DirectFacts`, with the same statement, taken
  as a hypothesis by the theorems about the content of the loads. With it a launch input byte is
  written by nothing (`InputByte.unwritten`).
* `values_input` (byte `k < 256` of the row of token `tok < T_total` and head `h < H`),
  `logits_input` (byte `k < 2` of element `i < H * T_total`), `rows_input`, `total_input`,
  `square_input` (a byte of slot `i` of one of the three `[16, 128]` bf16 arrays, of `g_total`,
  of one of the two `[16, 16]` bf16 arrays, when the workspace holds a tile at slot `i`),
  `initial_input` and `initial_byte` (a byte of the initial state, with its value: a byte of the
  FP32 payload of the entry).
* `slot_lt`: the workspace slot of a tile of a sequence is a slot of the workspace.

Words: `T_total` is the number of tokens of the packed batch (`Params.total`), `H` the number
of heads; a *slot* is the index of one tile's data in each workspace array; a *payload* is a
float value as the model keeps it in memory (`Value.float fmt x`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Source
open PTX
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Every global write is to an output array**: a write, performed or pending, that covers a
byte of global memory covers a byte of `out` or of the final state. The statement of
`DirectFacts.writeFrame`. -/
@[expose]
def WriteFrame (P : Params) (X : Execution) : Prop :=
  ∀ w a l, X.Intent w a true → a.Covers l → l.space = .global → P.OutputByte l ∨ P.StateByte l

/-- **A launch input byte**: a byte of global memory that the launch gives a value and that is
no byte of the output array and no byte of the final state. -/
@[expose]
def InputByte (P : Params) (mem0 : Mem0) (l : Loc) : Prop :=
  l.space = .global ∧ (∃ v, mem0 l = some (some v)) ∧ ¬ P.OutputByte l ∧ ¬ P.StateByte l

/-- A launch input byte is allocated and is no output: the conclusion of
`DirectFacts.globalReadFrame`. -/
theorem InputByte.frame {l : Loc} (h : InputByte P mem0 l) :
    mem0 l ≠ none ∧ ¬ P.OutputByte l ∧ ¬ P.StateByte l := by
  obtain ⟨-, ⟨v, hv⟩, h1, h2⟩ := h
  exact ⟨by rw [hv]; simp, h1, h2⟩

/-- **No write covers a launch input byte**, when every global write is to an output array. -/
theorem InputByte.unwritten {l : Loc} (h : InputByte P mem0 l) (hW : WriteFrame P X) :
    ∀ w dst bytes, X.MemWrites w dst bytes → ¬ dst.Covers l :=
  fun w dst _ hw hc => (hW w dst l hw.intent hc h.1).elim h.2.2.1 h.2.2.2

/-- A byte of a range that is apart from the two output arrays is no byte of `out` and no byte
of the final state. -/
theorem not_output_of_apart {base bytes a : Nat}
    (ho : Apart P.tokenBytes bytes P.outputBase base)
    (hf : Apart P.stateBytes bytes P.finalBase base) (h1 : base ≤ a) (h2 : a < base + bytes) :
    ¬ P.OutputByte ⟨.global, 0, a⟩ ∧ ¬ P.StateByte ⟨.global, 0, a⟩ := by
  constructor
  · intro h
    obtain ⟨k, hk, he⟩ := Top.outputByte_range h
    simp only [Loc.mk.injEq, true_and] at he
    unfold Apart at ho
    omega
  · intro h
    obtain ⟨k, hk, he⟩ := Top.stateByte_range h
    simp only [Loc.mk.injEq, true_and] at he
    unfold Apart at hf
    omega

/-! ### The values and the gate logits -/

/-- **A byte of the values `v`**: byte `k` of the 256-byte row of token `tok` and head `h`. -/
theorem values_input (hpre : Pre P L mem0) {tok h k : Nat} (ht : tok < P.total)
    (hh : h < P.heads) (hk : k < 256) :
    InputByte P mem0 ⟨.global, 0, P.valuesBase + 256 * (tok * P.heads + h) + k⟩ := by
  obtain ⟨s, hs, t, htl, he⟩ := Math.Batches.token_owner P.length ht
  obtain ⟨n, -, q, -, -, hbytes⟩ := hpre.values s hs h hh t htl ⟨k / 2, by omega⟩
  have hb := hbytes (k % 2) (Nat.mod_lt _ (by decide))
  rw [← he] at hb
  have hl : (P.valueLoc tok h ⟨k / 2, by omega⟩).at (k % 2) =
      ⟨.global, 0, P.valuesBase + 256 * (tok * P.heads + h) + k⟩ := by
    simp only [Params.valueLoc, Loc.at, Loc.mk.injEq, true_and]
    omega
  rw [hl] at hb
  have hm : (tok + 1) * P.heads ≤ P.total * P.heads := Nat.mul_le_mul_right _ ht
  rw [Nat.add_mul, Nat.one_mul] at hm
  refine ⟨rfl, ⟨_, hb⟩, not_output_of_apart hpre.outputApartInputs.values
    hpre.finalApartInputs.values (by omega) ?_⟩
  unfold Params.tokenBytes
  omega

/-- **A byte of the gate logits `beta`**: byte `k` of element `i` of the `[H, T_total]`
array. -/
theorem logits_input (hpre : Pre P L mem0) {i k : Nat} (hi : i < P.heads * P.total)
    (hk : k < 2) : InputByte P mem0 ⟨.global, 0, P.logitsBase + 2 * i + k⟩ := by
  have hh : i / P.total < P.heads := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
  have htk : i % P.total < P.total := Nat.mod_lt _ hpre.totalPos
  obtain ⟨s, hs, t, htl, he⟩ := Math.Batches.token_owner P.length htk
  obtain ⟨n, -, q, -, -, hbytes⟩ := hpre.logits s hs (i / P.total) hh t htl
  have hb := hbytes k hk
  rw [← he] at hb
  have hidx : i / P.total * P.total + i % P.total = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i P.total
  have hl : (P.logitLoc (i / P.total) (i % P.total)).at k =
      ⟨.global, 0, P.logitsBase + 2 * i + k⟩ := by
    simp only [Params.logitLoc, Loc.at, Loc.mk.injEq, true_and]
    rw [hidx]
  rw [hl] at hb
  refine ⟨rfl, ⟨_, hb⟩, not_output_of_apart hpre.outputApartInputs.logits
    hpre.finalApartInputs.logits (by omega) ?_⟩
  unfold Params.logitBytes
  omega

/-! ### The workspace -/

/-- **The workspace slot of a tile of a sequence is a slot of the workspace.** -/
theorem slot_lt (hpre : Pre P L mem0) {s h b : Nat} (hs : s < P.sequences) (hh : h < P.heads)
    (hb : b < tiles (P.length s)) : P.slot s h b < P.slots := by
  have h1 := Math.Batches.monotone_tile P.length (show s + 1 ≤ P.sequences from hs)
  rw [Math.Batches.firstTile_succ] at h1
  have h2 := hpre.tilesFit
  have h3 : (h + 1) * P.totalTiles ≤ P.heads * P.totalTiles := Nat.mul_le_mul_right _ hh
  rw [Nat.add_mul, Nat.one_mul] at h3
  unfold Params.slot Params.slots
  omega

/-- A byte of the workspace is apart from the outputs. -/
theorem workspace_apart (hpre : Pre P L mem0) {a : Nat} (h1 : P.workspaceBase ≤ a)
    (h2 : a < P.workspaceBase + P.workspaceBytes) :
    ¬ P.OutputByte ⟨.global, 0, a⟩ ∧ ¬ P.StateByte ⟨.global, 0, a⟩ :=
  not_output_of_apart hpre.outputApartInputs.workspace hpre.finalApartInputs.workspace h1 h2

/-- **A byte of one of the three row arrays** (`k_decayed`, `q_decayed`, `k_restored`: array
`a` at the per-tile offset `4096 a`): byte `k` of the 4096 bytes of slot `i`. -/
theorem rows_input (hpre : Pre P L mem0) {i : Nat} {w : Tile} (hW : P.TileStored mem0 i w)
    (hi : i < P.slots) {a k : Nat} (ha : a < 3) (hk : k < 4096) :
    InputByte P mem0 ⟨.global, 0, P.array (4096 * a) + 4096 * i + k⟩ := by
  have key : ∀ (off : Nat) (x : Fin 16 → Row 128),
      (∀ t f, bf16At mem0 (P.rowLoc off i t f) (x t f)) →
      ∃ v, mem0 ⟨.global, 0, P.array off + 4096 * i + k⟩ = some (some v) := by
    intro off x hx
    have hb := hx ⟨k / 256, by omega⟩ ⟨k % 256 / 2, by omega⟩ (k % 2) (Nat.mod_lt _ (by decide))
    have hl : (P.rowLoc off i ⟨k / 256, by omega⟩ ⟨k % 256 / 2, by omega⟩).at (k % 2) =
        ⟨.global, 0, P.array off + 4096 * i + k⟩ := by
      simp only [Params.rowLoc, Loc.at, Loc.mk.injEq, true_and]
      omega
    rw [hl] at hb
    exact ⟨_, hb⟩
  have hdef : ∃ v, mem0 ⟨.global, 0, P.array (4096 * a) + 4096 * i + k⟩ = some (some v) := by
    interval_cases a
    · exact key 0 _ hW.decayedKey
    · exact key 4096 _ hW.decayedQuery
    · exact key 8192 _ hW.restoredKey
  refine ⟨rfl, hdef, workspace_apart hpre ?_ ?_⟩ <;>
    simp only [Params.array, workspaceArray, Params.workspaceBytes, Params.slots] at * <;>
    interval_cases a <;> omega

/-- **A byte of `g_total`**: byte `k` of the 512 bytes of slot `i`. -/
theorem total_input (hpre : Pre P L mem0) {i : Nat} {w : Tile} (hW : P.TileStored mem0 i w)
    (hi : i < P.slots) {k : Nat} (hk : k < 512) :
    InputByte P mem0 ⟨.global, 0, P.array 12288 + 512 * i + k⟩ := by
  have hb := hW.totalDecay ⟨k / 4, by omega⟩ (k % 4) (Nat.mod_lt _ (by decide))
  have hl : (P.totalDecayLoc i ⟨k / 4, by omega⟩).at (k % 4) =
      ⟨.global, 0, P.array 12288 + 512 * i + k⟩ := by
    simp only [Params.totalDecayLoc, Loc.at, Loc.mk.injEq, true_and]
    omega
  rw [hl] at hb
  refine ⟨rfl, ⟨_, hb⟩, workspace_apart hpre ?_ ?_⟩ <;>
    simp only [Params.array, workspaceArray, Params.workspaceBytes, Params.slots] at * <;> omega

/-- **A byte of one of the two square arrays** (`INV`, `Mqk`: array `a` at the per-tile offset
`12800 + 512 a`): byte `k` of the 512 bytes of slot `i`. -/
theorem square_input (hpre : Pre P L mem0) {i : Nat} {w : Tile} (hW : P.TileStored mem0 i w)
    (hi : i < P.slots) {a k : Nat} (ha : a < 2) (hk : k < 512) :
    InputByte P mem0 ⟨.global, 0, P.array (12800 + 512 * a) + 512 * i + k⟩ := by
  have key : ∀ (off : Nat) (x : Matrix (Fin 16) (Fin 16) ℝ),
      (∀ t j, bf16At mem0 (P.squareLoc off i t j) (x t j)) →
      ∃ v, mem0 ⟨.global, 0, P.array off + 512 * i + k⟩ = some (some v) := by
    intro off x hx
    have hb := hx ⟨k / 32, by omega⟩ ⟨k % 32 / 2, by omega⟩ (k % 2) (Nat.mod_lt _ (by decide))
    have hl : (P.squareLoc off i ⟨k / 32, by omega⟩ ⟨k % 32 / 2, by omega⟩).at (k % 2) =
        ⟨.global, 0, P.array off + 512 * i + k⟩ := by
      simp only [Params.squareLoc, Loc.at, Loc.mk.injEq, true_and]
      omega
    rw [hl] at hb
    exact ⟨_, hb⟩
  have hdef : ∃ v, mem0 ⟨.global, 0, P.array (12800 + 512 * a) + 512 * i + k⟩ =
      some (some v) := by
    interval_cases a
    · exact key 12800 _ hW.inverse
    · exact key 13312 _ hW.score
  refine ⟨rfl, hdef, workspace_apart hpre ?_ ?_⟩ <;>
    simp only [Params.array, workspaceArray, Params.workspaceBytes, Params.slots] at * <;>
    interval_cases a <;> omega

/-! ### The initial state -/

/-- **A byte of the initial state**, by offset in the array. -/
theorem initial_input (hpre : Pre P L mem0) {k : Nat} (hk : k < P.stateBytes) :
    InputByte P mem0 ⟨.global, 0, P.initialBase + k⟩ := by
  obtain ⟨h1, h2, h3⟩ := Startup.initial_frame hpre hk
  refine ⟨rfl, ?_, h2, h3⟩
  cases hm : mem0 ⟨.global, 0, P.initialBase + k⟩ with
  | none => exact absurd hm h1
  | some o =>
    -- the launch value is a byte of a payload (`Pre.initialState`), so it is defined
    unfold Params.stateBytes at hk
    have hH := hpre.headsPos
    have hp : k / 65536 < P.sequences * P.heads := by omega
    have hs : k / 65536 / P.heads < P.sequences := Nat.div_lt_of_lt_mul (by
      rwa [Nat.mul_comm] at hp)
    have hh : k / 65536 % P.heads < P.heads := Nat.mod_lt _ hH
    have hpl : k / 65536 / P.heads * P.heads + k / 65536 % P.heads = k / 65536 := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have h := hpre.initialState _ hs _ hh ⟨k % 65536 / 512, by omega⟩ ⟨k % 512 / 4, by omega⟩
      (k % 4) (Nat.mod_lt _ (by decide))
    have hl : (P.initialLoc (k / 65536 / P.heads) (k / 65536 % P.heads)
        ⟨k % 65536 / 512, by omega⟩ ⟨k % 512 / 4, by omega⟩).at (k % 4) =
        ⟨.global, 0, P.initialBase + k⟩ := by
      simp only [Params.initialLoc, Loc.at, Loc.mk.injEq, true_and, hpl]
      omega
    rw [hl, hm] at h
    exact ⟨_, h⟩

/-- **The value of a byte of the initial state**: byte `b` of the FP32 payload of entry
(value channel `v`, key feature `kf`) of sequence `s` and head `h`. -/
theorem initial_byte (hpre : Pre P L mem0) {s h : Nat} (hs : s < P.sequences) (hh : h < P.heads)
    (v kf : Fin 128) {b : Nat} (hb : b < 4) :
    mem0 ⟨.global, 0, P.initialBase + 65536 * (s * P.heads + h) + 512 * v.val + 4 * kf.val + b⟩ =
      some (some ((Value.float .f32 (P.initial s h v kf)).byteAt b)) :=
  hpre.initialState s hs h hh v kf b hb

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Source

end

public section

/-! # The sixteen loads of the initial state: source, frame, content

The load leader of a block (thread 128) issues sixteen tensor loads of the FP32 initial state
before the tile loop; the `j`-th is the copy `stateSpec P L g j` (`Ref/Startup/Shapes.lean`):
through the map of parameter object 8, the box of the 8 key features `8 j .. 8 j + 7` of all 128
value channels of the block's plane `H * seq + head`, to the `j`-th 4096 bytes of the FP32 state
buffer (window bytes 32768 to 98303), with the 32-byte swizzle.

* `stateSpec_read`, `stateSpec_read_loc`: **the source address** of slot `(x, y, k)`: byte `k`
  of the entry (value channel `y`, key feature `8 j + x`) of the block's sequence and head in
  the initial-state array (`Params.initialLoc`). Every slot is inside the array.
* `stateSpec_source`: **`StateSource P L`** (`Ref/Startup/Direct.lean`), the hypothesis the
  startup phase left open: no load selects an element outside the array, and every byte a load
  reads is a byte of the array (`Main.lean: stateSource` is this theorem).
* `stateSpec_input`: every byte a load reads is a launch input byte (allocated, no output, no
  final-state byte: the load part of `DirectFacts.globalReadFrame`).
* `stateSpec_ok`: the copy is routed to the issuer's block, its descriptor is valid and its box
  is not empty (the first three parts of the progress premise `TensorSources`).
* `stateSpec_write`: **the destination** of slot `(x, y, k)`: the kernel's swizzle of window
  byte `32768 + 4096 j + 32 y + 4 x + k`.
* `state_load_content`: **the content**. For every offset `o` of the buffer: the slot
  (`stateX`, `stateY`, `stateK`) of load `stateQ L o` is written at window byte `32768 + o`, and
  the record of that load, once notified, holds there the byte `initBuf P L c o` of the value
  layer (`Proof/Values/Ends/Defs.lean`: the byte of the FP32 payload of the entry whose
  swizzled address this is), which is defined.

Words: the *window* of a block is its shared memory from the address of `shared_mem`
(`Launch.sharedBase`); `unswz L o` is the offset in the buffer, before swizzling, of the byte
that the swizzle puts at offset `o`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Source
open PTX TensorDescriptor
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup (stateSpec StateSource)
open PTX.Kernels.FlashKdaFwd.Proof.Values.Ends (initBuf initState bufByte stateByte entry elemOf
  entry_elemOf swzAddr swzAddr_sub swzAddr_swzAddr)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g j x y k : Nat}

/-! ### Source -/

/-- A load of the initial state as a copy through `stateMap`. -/
theorem stateSpec_eq (P : Params) (L : Launch) (g j : Nat) :
    stateSpec P L g j = copyOf (stateMap P.initialBase (P.sequences * P.heads) (P.allocation 8))
      (originOf [8 * j, 0, P.heads * seqOf P g + headOf P g])
      ⟨.shared, g / L.block, P.sharedBase + (32768 + 4096 * j)⟩
      ⟨.shared, g / L.block, P.sharedBase + 98384⟩ := rfl

/-- The slots of a load of the initial state: 8 columns, 128 rows, 4 bytes. -/
theorem stateSpec_box {l : Loc}
    (h : TensorCopy.readLoc (stateSpec P L g j) x y k = some l ∨
      TensorCopy.writeLoc (stateSpec P L g j) x y k = some l) : x < 8 ∧ y < 128 ∧ k < 4 := by
  obtain ⟨h0, h1, h2⟩ := box_state P.initialBase (P.sequences * P.heads) (P.allocation 8)
  have hb : x < TensorTile.count (stateSpec P L g j).descriptor.box 0 ∧
      y < TensorTile.rows (stateSpec P L g j).descriptor.box ∧
      k < (stateSpec P L g j).descriptor.format.bytes := by
    rcases h with h | h
    · exact TensorCopy.readLoc_bounds h
    · exact TensorCopy.writeLoc_bounds h
  exact ⟨Nat.lt_of_lt_of_eq hb.1 h0, Nat.lt_of_lt_of_eq hb.2.1 h1, Nat.lt_of_lt_of_eq hb.2.2 h2⟩

/-- **The source address of a slot of a load of the initial state**: byte `k` of the entry
(value channel `y`, key feature `8 j + x`) of the plane of the block's sequence and head. -/
theorem stateSpec_read (hpre : Pre P L mem0) (hg : g < L.threads) (hj : j < 16) (hx : x < 8)
    (hy : y < 128) (hk : k < 4) :
    TensorCopy.readLoc (stateSpec P L g j) x y k = some ⟨.global, 0, P.initialBase +
      65536 * (seqOf P g * P.heads + headOf P g) + 512 * y + 4 * (8 * j + x) + k⟩ := by
  have hpl := plane_lt hpre hg
  have hc : seqOf P g * P.heads = P.heads * seqOf P g := Nat.mul_comm _ _
  rw [stateSpec_eq, read_state _ _ _ _ _ _ _ _ hx hy hk, ite_eq_left ⟨by omega, by omega, hpl⟩]
  congr 2
  omega

/-- The source address in the specification's location function `Params.initialLoc`: slot
`(x, y, k)` of load `j` reads byte `k` of the entry (value channel `y`, key feature
`8 j + x`) of the initial state of the block's sequence and head. -/
theorem stateSpec_read_loc (hpre : Pre P L mem0) (hg : g < L.threads) (hj : j < 16)
    (hx : x < 8) (hy : y < 128) (hk : k < 4) :
    TensorCopy.readLoc (stateSpec P L g j) x y k =
      some ((P.initialLoc (seqOf P g) (headOf P g) ⟨y, hy⟩ ⟨8 * j + x, by omega⟩).at k) :=
  stateSpec_read hpre hg hj hx hy hk

/-- **`StateSource P L`**: a load of the initial state selects no element outside the array, and
every byte it reads is a byte of the array. -/
theorem stateSpec_source (hpre : Pre P L mem0) : StateSource P L := by
  intro g hg j hj
  have hpl := plane_lt hpre hg
  refine ⟨?_, fun x y k l h => ?_⟩
  · exact noOob3 (d := stateMap P.initialBase (P.sequences * P.heads) (P.allocation 8))
      (fun _ => rfl) rfl (v0 := 8 * j) (v1 := 0) (v2 := P.heads * seqOf P g + headOf P g)
      rfl rfl rfl (show 8 * j + 8 ≤ 128 by omega) (show 0 + 128 ≤ 128 by omega) hpl
  · obtain ⟨hx, hy, hk⟩ := stateSpec_box (.inl h)
    rw [stateSpec_read hpre hg hj hx hy hk] at h
    obtain rfl := Option.some.inj h
    have hc : seqOf P g * P.heads = P.heads * seqOf P g := Nat.mul_comm _ _
    refine ⟨65536 * (seqOf P g * P.heads + headOf P g) + 512 * y + 4 * (8 * j + x) + k, ?_, ?_⟩
    · unfold Params.stateBytes
      omega
    · simp only [Loc.mk.injEq, true_and]
      omega

/-- **Every byte a load of the initial state reads is a launch input byte.** -/
theorem stateSpec_input (hpre : Pre P L mem0) (hg : g < L.threads) (hj : j < 16) {l : Loc}
    (h : TensorCopy.readLoc (stateSpec P L g j) x y k = some l) : InputByte P mem0 l := by
  obtain ⟨k', hk', rfl⟩ := (stateSpec_source hpre g hg j hj).2 x y k l h
  exact initial_input hpre hk'

/-- **The first three parts of the progress premise `TensorSources` for a load of the initial
state**: routed to the issuer's block, a valid descriptor, a box that is not empty. -/
theorem stateSpec_ok (hpre : Pre P L mem0) (hg : g < L.threads) (j : Nat) :
    TensorCopy.RoutingOk L (g / L.block) (stateSpec P L g j) ∧
      TensorDescriptor.Valid (stateSpec P L g j).descriptor ∧
      0 < TensorTransfer.bytes (stateSpec P L g j).descriptor := by
  refine ⟨ownRoute hpre hg _ _, preMap_valid hpre 8, ?_⟩
  rw [stateSpec, loadSpec_bytes]
  decide

/-! ### Destination -/

/-- **The destination of a slot of a load of the initial state**: the kernel's swizzle of the
window byte `32768 + 4096 j + 32 y + 4 x + k` of the issuer's block. -/
theorem stateSpec_write (hpre : Pre P L mem0) (hx : x < 8) (hy : y < 128) (hk : k < 4) :
    TensorCopy.writeLoc (stateSpec P L g j) x y k = some ⟨.shared, g / L.block,
      swzAbs (P.sharedBase + (32768 + 4096 * j) + (y * 32 + x * 4 + k))⟩ := by
  have ha := hpre.sharedAlignment
  rw [stateSpec_eq, write_state _ _ _ _ (show (⟨.shared, g / L.block,
    P.sharedBase + (32768 + 4096 * j)⟩ : Loc).addr % 128 = 0 by simp only; omega) hx hy hk]

/-! ### Content -/

/-- **The offset before swizzling** of the byte that the swizzle puts at offset `o` of the FP32
state buffer. -/
@[expose]
def unswz (L : Launch) (o : Nat) : Nat :=
  swzAbs (L.sharedBase + 32768 + o) - (L.sharedBase + 32768)

/-- The load that writes offset `o` of the buffer. -/
@[expose]
def stateQ (L : Launch) (o : Nat) : Nat := unswz L o / 4096
/-- The column of the slot that is written at offset `o` of the buffer. -/
@[expose]
def stateX (L : Launch) (o : Nat) : Nat := unswz L o % 32 / 4
/-- The row of the slot that is written at offset `o` of the buffer. -/
@[expose]
def stateY (L : Launch) (o : Nat) : Nat := unswz L o % 4096 / 32
/-- The byte of the slot that is written at offset `o` of the buffer. -/
@[expose]
def stateK (L : Launch) (o : Nat) : Nat := unswz L o % 4

/-- The kernel's swizzle is the value layer's. -/
theorem swzAbs_eq (a : Nat) : swzAbs a = swzAddr a := rfl

/-- The unswizzled offset stays in the buffer, and swizzling it gives the offset back. -/
theorem unswz_spec (hpre : Pre P L mem0) {o : Nat} (ho : o < 65536) :
    unswz L o < 65536 ∧ swzAbs (L.sharedBase + 32768 + unswz L o) = L.sharedBase + 32768 + o := by
  have hb : L.sharedBase % 32 = 0 := by
    have := hpre.sharedAlignment
    rw [hpre.sharedBase]
    omega
  obtain ⟨h1, h2⟩ := swzAddr_sub (o := o) hb
  rw [← swzAbs_eq] at h1 h2
  refine ⟨by unfold unswz; omega, ?_⟩
  rw [show L.sharedBase + 32768 + unswz L o = swzAbs (L.sharedBase + 32768 + o) by
    unfold unswz; omega, swzAbs_swzAbs]

/-- **What the sixteen loads leave at offset `o` of the FP32 state buffer** of the block of
thread `g`: load `stateQ L o` has the slot `(stateX, stateY, stateK)` at window byte
`32768 + o`, and its record, once notified, holds there the byte `initBuf P L c o`, which is
defined. -/
theorem state_load_content (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hW : WriteFrame P X)
    (hg : g < L.threads) {o : Nat} (ho : o < 65536) :
    stateQ L o < 16 ∧
      TensorCopy.writeLoc (stateSpec P L g (stateQ L o)) (stateX L o) (stateY L o) (stateK L o) =
        some ⟨.shared, g / L.block, L.sharedBase + (32768 + o)⟩ ∧
      ∀ (i : EvId) (rec : TensorCopy.Observation), X.tensor i = some rec →
        rec.spec = stateSpec P L g (stateQ L o) → rec.effects.notified = true →
        TensorCopy.writeByte rec (stateX L o) (stateY L o) (stateK L o) =
            initBuf P L (g / L.block) o ∧ (initBuf P L (g / L.block) o).isSome := by
  obtain ⟨hu, hsw⟩ := unswz_spec hpre ho
  have hq : stateQ L o < 16 := by unfold stateQ; omega
  have hx : stateX L o < 8 := by unfold stateX; omega
  have hy : stateY L o < 128 := by unfold stateY; omega
  have hk : stateK L o < 4 := by unfold stateK; omega
  have hsum : 4096 * stateQ L o + (stateY L o * 32 + stateX L o * 4 + stateK L o) =
      unswz L o := by
    unfold stateQ stateX stateY stateK
    omega
  -- the value: the byte of the payload of the entry
  have hval : initBuf P L (g / L.block) o = some ((Value.float .f32 (P.initial (seqOf P g)
      (headOf P g) ⟨stateY L o, hy⟩ ⟨8 * stateQ L o + stateX L o, by omega⟩)).byteAt
      (stateK L o)) := by
    have he : unswz L o / 4 =
        elemOf (⟨stateY L o, hy⟩ : Fin 128) (⟨8 * stateQ L o + stateX L o, by omega⟩ : Fin 128)
        := by
      unfold elemOf stateQ stateX stateY
      simp only
      omega
    have hS : initState P (g / L.block) = P.initial (seqOf P g) (headOf P g) := by
      unfold initState seqOf headOf
      rw [hpre.block]
    show stateByte (initState P (g / L.block)) (unswz L o) = _
    unfold stateByte
    rw [ite_eq_left hu, he, entry_elemOf, hS]
    rfl
  refine ⟨hq, ?_, fun i rec hrec hspec hn => ⟨?_, by rw [hval]; rfl⟩⟩
  · have hb := hpre.sharedBase
    have e1 : P.sharedBase + (32768 + 4096 * stateQ L o) +
        (stateY L o * 32 + stateX L o * 4 + stateK L o) = L.sharedBase + 32768 + unswz L o := by
      omega
    rw [stateSpec_write hpre hx hy hk, e1, hsw, Nat.add_assoc]
  · rw [hval]
    have hl := stateSpec_read hpre hg hq hx hy hk
    rw [← hspec] at hl
    have hin : InputByte P mem0 _ := stateSpec_input hpre hg hq (hspec ▸ hl)
    exact writeByte_copied hX hrec hn hl
      (initial_byte hpre (seqOf_lt hpre g) (headOf_lt hpre hg) ⟨stateY L o, hy⟩
        ⟨8 * stateQ L o + stateX L o, by omega⟩ hk) (hin.unwritten hW)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Source

end

end

section

public section

/-! # The 70 loads of a tile: source, frame, content

For every tile `tt` of its sequence the load leader of a block (thread 128) issues 70 tensor
loads into the input stage `tt % 3` (an 18048-byte buffer at window byte
`32768 + 18048 (tt % 3)`); the load at *position* `p < 70` is the copy `tileLoad P L g tt p`
(`Ref/Producer/Shapes.lean`). The positions form five *families*:

| family | positions | array | stage offsets from | slots |
|---|---|---|---|---|
| values | `p < 16` | `v`, features `8 p ..` of the tile's 16 tokens | `256 p` | 8, 16, 2 |
| logits | 16 | `beta`, 32 elements | `4096` | 32, 1, 2 |
| rows | `17 + 16 a + j` | row array `a`, features `8 j ..` | `4224 + 4096 a + 256 j` | 8, 16, 2 |
| total | 65 | `g_total` | `16512` | 128, 1, 4 |
| square | `66 + 2 a + j` | square array `a`, columns `8 j ..` | `17024 + 512 a + 256 j` | 8, 16, 2|

Slots: the columns, rows and bytes per element of the load's box. Row arrays (`a < 3`,
`j < 16`): `k_decayed`, `q_decayed`, `k_restored`. Square arrays (`a < 2`, `j < 2`): `INV`,
`Mqk`. The 64 bytes at the stage offsets 4160 to 4223 are written by no load.

* `tileLoad_values`, `tileLoad_logits`, `tileLoad_rows`, `tileLoad_total`, `tileLoad_square`:
  the copy of each family through its shape of `Data/TensorMaps.lean`.
* **Source addresses** `tileLoad_read_*` (as offsets in `Spec.lean`'s arrays) and
  `tileLoad_loc_*` (in `Spec.lean`'s location functions `Params.valueLoc`, `logitLoc`,
  `rowLoc`, `totalDecayLoc`, `squareLoc`): the global byte of slot `(x, y, k)`. The workspace
  loads are inside their arrays. A slot of a values load is outside `v` exactly when its token
  row `first token of the tile + y` is not a token of the batch (a padding row beyond the last
  token of the batch); a slot of the logits load is outside `beta` exactly when its
  index is `H * T_total` or more. Those slots are filled with zero.
* **Frame** `tileLoad_input`: every byte a tile load reads is a launch input byte (allocated, no
  output and no final-state byte: the load part of `DirectFacts.globalReadFrame`).
* **Destination** `tileLoad_write_*`: the window byte of slot `(x, y, k)`.
* **Content** `tile_values`, `tile_logits`, `tile_rows`, `tile_total`, `tile_square`: for a
  stage offset `o` of the family, the slot that is written at window byte
  `32768 + 18048 (tt % 3) + o`, and that the record of the load, once notified, holds there the
  byte `Values.stageByte P mem0 seq head tt o`, which is defined. `tile_load_content` is the
  five together: the load is `Producer.pieceOf o` and the slot `(tileX o, tileY o, tileK o)`.

Words: `T_total` is the number of tokens of the batch, `H` the number of heads; the *window*
of a block is its shared memory from the address of `shared_mem`; a *slot* `(x, y, k)` is byte
`k` of the element in column `x` of row `y` of a load's box. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Source
open PTX TensorDescriptor
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup (cu ft)
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer (tileLoad tilesOf slotOf betaIdx mapFin)
open PTX.Kernels.FlashKdaFwd.Proof.Values (stageByte)
open PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g tt x y k : Nat}

/-! ### The copies, by family -/

/-- A load of the values `v` (position `p < 16`). -/
theorem tileLoad_values (P : Params) (L : Launch) (g tt : Nat) {p : Nat} (hp : p < 16) :
    tileLoad P L g tt p = copyOf (tokenMap P.valuesBase P.total P.heads (P.allocation 0))
      (originOf [8 * p, cu P (seqOf P g) + 16 * tt, headOf P g])
      ⟨.shared, g / L.block, P.sharedBase + 18048 * (tt % 3) + (32768 + 256 * p)⟩
      ⟨.shared, g / L.block, P.sharedBase + 98304 + 8 * (tt % 3)⟩ := by
  interval_cases p <;> rfl

/-- The load of the gate logits `beta` (position 16). -/
theorem tileLoad_logits (P : Params) (L : Launch) (g tt : Nat) :
    tileLoad P L g tt 16 = copyOf (logitMap P.logitsBase (P.heads * P.total) (P.allocation 1))
      (originOf [betaIdx P g tt])
      ⟨.shared, g / L.block, P.sharedBase + 18048 * (tt % 3) + 36864⟩
      ⟨.shared, g / L.block, P.sharedBase + 98304 + 8 * (tt % 3)⟩ := rfl

/-- A load of row array `a` (`k_decayed`, `q_decayed`, `k_restored`; position
`17 + 16 a + j`). -/
theorem tileLoad_rows (P : Params) (L : Launch) (g tt : Nat) {a j : Nat} (ha : a < 3)
    (hj : j < 16) :
    tileLoad P L g tt (17 + 16 * a + j) = copyOf
      (tileRowsMap (P.array (4096 * a)) P.slots (P.allocation (mapFin (17 + 16 * a + j))))
      (originOf [8 * j, 0, slotOf P g tt])
      ⟨.shared, g / L.block,
        P.sharedBase + 18048 * (tt % 3) + (36992 + 4096 * a + 256 * j)⟩
      ⟨.shared, g / L.block, P.sharedBase + 98304 + 8 * (tt % 3)⟩ := by
  interval_cases a <;> interval_cases j <;> rfl

/-- The load of `g_total` (position 65). -/
theorem tileLoad_total (P : Params) (L : Launch) (g tt : Nat) :
    tileLoad P L g tt 65 = copyOf (totalDecayMap (P.array 12288) P.slots (P.allocation 5))
      (originOf [0, slotOf P g tt])
      ⟨.shared, g / L.block, P.sharedBase + 18048 * (tt % 3) + 49280⟩
      ⟨.shared, g / L.block, P.sharedBase + 98304 + 8 * (tt % 3)⟩ := rfl

/-- A load of square array `a` (`INV`, `Mqk`; position `66 + 2 a + j`). -/
theorem tileLoad_square (P : Params) (L : Launch) (g tt : Nat) {a j : Nat} (ha : a < 2)
    (hj : j < 2) :
    tileLoad P L g tt (66 + 2 * a + j) = copyOf
      (tileSquareMap (P.array (12800 + 512 * a)) P.slots
        (P.allocation (mapFin (66 + 2 * a + j))))
      (originOf [8 * j, 0, slotOf P g tt])
      ⟨.shared, g / L.block,
        P.sharedBase + 18048 * (tt % 3) + (49792 + 512 * a + 256 * j)⟩
      ⟨.shared, g / L.block, P.sharedBase + 98304 + 8 * (tt % 3)⟩ := by
  interval_cases a <;> interval_cases j <;> rfl

/-- The five families cover the 70 positions. -/
theorem position_family {i : Nat} (hi : i < 70) :
    i < 16 ∨ i = 16 ∨ (∃ a j, a < 3 ∧ j < 16 ∧ i = 17 + 16 * a + j) ∨ i = 65 ∨
      ∃ a j, a < 2 ∧ j < 2 ∧ i = 66 + 2 * a + j := by
  by_cases h1 : i < 16
  · exact .inl h1
  by_cases h2 : i = 16
  · exact .inr (.inl h2)
  by_cases h3 : i < 65
  · exact .inr (.inr (.inl ⟨(i - 17) / 16, (i - 17) % 16, by omega, by omega, by omega⟩))
  by_cases h4 : i = 65
  · exact .inr (.inr (.inr (.inl h4)))
  · exact .inr (.inr (.inr (.inr ⟨(i - 66) / 2, (i - 66) % 2, by omega, by omega, by omega⟩)))

/-- The workspace slot of a tile, in the two notations (`Producer.slotOf`, `Params.slot`). -/
theorem slotOf_eq (P : Params) (g tt : Nat) :
    slotOf P g tt = P.slot (seqOf P g) (headOf P g) tt := by
  unfold slotOf Params.slot
  rw [Nat.mul_comm]

/-- The workspace holds the tile at the slot of a tile of the block's sequence. -/
theorem tile_stored (hpre : Pre P L mem0) (hg : g < L.threads) (htt : tt < tilesOf P g) :
    P.TileStored mem0 (P.slot (seqOf P g) (headOf P g) tt)
        (P.tile (seqOf P g) (headOf P g) tt) ∧
      P.slot (seqOf P g) (headOf P g) tt < P.slots :=
  ⟨hpre.workspace _ (seqOf_lt hpre g) _ (headOf_lt hpre hg) tt htt,
    slot_lt hpre (seqOf_lt hpre g) (headOf_lt hpre hg) htt⟩

/-! ### Source addresses -/

/-- **Values**: slot `(x, y, k)` of the load at position `p` reads byte `16 p + 2 x + k` of the
256-byte row of token `first token of the tile + y` and the block's head, when that token is a
token of the batch; otherwise the slot is outside `v`. -/
theorem tileLoad_read_values (hpre : Pre P L mem0) (hg : g < L.threads) (tt : Nat) {p : Nat}
    (hp : p < 16) (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.readLoc (tileLoad P L g tt p) x y k =
      if cu P (seqOf P g) + 16 * tt + y < P.total then
        some ⟨.global, 0, P.valuesBase +
          256 * ((cu P (seqOf P g) + 16 * tt + y) * P.heads + headOf P g) +
          (16 * p + 2 * x + k)⟩
      else none := by
  have hh := headOf_lt hpre hg
  have e : (cu P (seqOf P g) + 16 * tt + y) * (256 * P.heads) =
      256 * ((cu P (seqOf P g) + 16 * tt + y) * P.heads) := by ring
  rw [tileLoad_values P L g tt hp, read_token _ _ _ _ _ _ _ _ _ hx hy hk]
  by_cases hc : cu P (seqOf P g) + 16 * tt + y < P.total
  · rw [ite_eq_left ⟨by omega, hc, hh⟩, ite_eq_left hc]
    congr 2
    omega
  · rw [ite_eq_right (fun h => hc h.2.1), ite_eq_right hc]

/-- **Logits**: slot `(x, 0, k)` of the load reads byte `k` of element `betaIdx + x` of `beta`,
when that index is below `H * T_total`; otherwise the slot is outside `beta`. -/
theorem tileLoad_read_logits (P : Params) (L : Launch) (g tt : Nat) (hx : x < 32)
    (hk : k < 2) :
    TensorCopy.readLoc (tileLoad P L g tt 16) x 0 k =
      if betaIdx P g tt + x < P.heads * P.total then
        some ⟨.global, 0, P.logitsBase + 2 * (betaIdx P g tt + x) + k⟩
      else none := by
  rw [tileLoad_logits, read_logit _ _ _ _ _ _ hx hk]
  split_ifs
  · congr 2
    omega
  · rfl

/-- **Row arrays**: slot `(x, y, k)` of the load at position `17 + 16 a + j` reads byte
`256 y + 16 j + 2 x + k` of the tile's slot of row array `a`. -/
theorem tileLoad_read_rows (hpre : Pre P L mem0) (hg : g < L.threads) (htt : tt < tilesOf P g)
    {a j : Nat} (ha : a < 3) (hj : j < 16) (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.readLoc (tileLoad P L g tt (17 + 16 * a + j)) x y k =
      some ⟨.global, 0, P.array (4096 * a) + 4096 * P.slot (seqOf P g) (headOf P g) tt +
        (256 * y + 16 * j + 2 * x + k)⟩ := by
  have hs := (tile_stored hpre hg htt).2
  rw [← slotOf_eq] at hs ⊢
  rw [tileLoad_rows P L g tt ha hj, read_rows _ _ _ _ _ _ _ _ hx hy hk,
    ite_eq_left ⟨by omega, by omega, hs⟩]
  congr 2
  omega

/-- **`g_total`**: slot `(x, 0, k)` of the load reads byte `4 x + k` of the tile's slot. -/
theorem tileLoad_read_total (hpre : Pre P L mem0) (hg : g < L.threads) (htt : tt < tilesOf P g)
    (hx : x < 128) (hk : k < 4) :
    TensorCopy.readLoc (tileLoad P L g tt 65) x 0 k =
      some ⟨.global, 0, P.array 12288 + 512 * P.slot (seqOf P g) (headOf P g) tt +
        (4 * x + k)⟩ := by
  have hs := (tile_stored hpre hg htt).2
  rw [← slotOf_eq] at hs ⊢
  rw [tileLoad_total, read_total _ _ _ _ _ _ _ hx hk, ite_eq_left ⟨by omega, hs⟩]
  congr 2
  omega

/-- **Square arrays**: slot `(x, y, k)` of the load at position `66 + 2 a + j` reads byte
`32 y + 16 j + 2 x + k` of the tile's slot of square array `a`. -/
theorem tileLoad_read_square (hpre : Pre P L mem0) (hg : g < L.threads)
    (htt : tt < tilesOf P g) {a j : Nat} (ha : a < 2) (hj : j < 2) (hx : x < 8) (hy : y < 16)
    (hk : k < 2) :
    TensorCopy.readLoc (tileLoad P L g tt (66 + 2 * a + j)) x y k =
      some ⟨.global, 0, P.array (12800 + 512 * a) +
        512 * P.slot (seqOf P g) (headOf P g) tt + (32 * y + 16 * j + 2 * x + k)⟩ := by
  have hs := (tile_stored hpre hg htt).2
  rw [← slotOf_eq] at hs ⊢
  rw [tileLoad_square P L g tt ha hj, read_square _ _ _ _ _ _ _ _ hx hy hk,
    ite_eq_left ⟨by omega, by omega, hs⟩]
  congr 2
  omega

/-! ### The same addresses in the specification's location functions -/

/-- **Values**, in `Params.valueLoc`: slot `(x, y, k)` of the load at position `p` reads byte
`k` of the value of channel `8 p + x`, token `first token of the tile + y` and the block's
head. -/
theorem tileLoad_loc_values (hpre : Pre P L mem0) (hg : g < L.threads) (tt : Nat) {p : Nat}
    (hp : p < 16) (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.readLoc (tileLoad P L g tt p) x y k =
      if cu P (seqOf P g) + 16 * tt + y < P.total then
        some ((P.valueLoc (cu P (seqOf P g) + 16 * tt + y) (headOf P g)
          ⟨8 * p + x, by omega⟩).at k)
      else none := by
  rw [tileLoad_read_values hpre hg tt hp hx hy hk]
  split_ifs
  · congr 1
    simp only [Params.valueLoc, Loc.at, Loc.mk.injEq, true_and]
    omega
  · rfl

/-- **Logits**, in `Params.logitLoc`: slot `(x, 0, k)` reads byte `k` of the gate logit of
element `i = betaIdx + x` of the `[H, T_total]` array, that is of head `i / T_total` and token
`i % T_total`. -/
theorem tileLoad_loc_logits (P : Params) (L : Launch) (g tt : Nat) (hx : x < 32) (hk : k < 2) :
    TensorCopy.readLoc (tileLoad P L g tt 16) x 0 k =
      if betaIdx P g tt + x < P.heads * P.total then
        some ((P.logitLoc ((betaIdx P g tt + x) / P.total)
          ((betaIdx P g tt + x) % P.total)).at k)
      else none := by
  rw [tileLoad_read_logits P L g tt hx hk]
  split_ifs
  · congr 1
    simp only [Params.logitLoc, Loc.at, Nat.div_add_mod']
  · rfl

/-- **Row arrays**, in `Params.rowLoc`: slot `(x, y, k)` of the load at position
`17 + 16 a + j` reads byte `k` of element (row `y`, feature `8 j + x`) of the tile's slot. -/
theorem tileLoad_loc_rows (hpre : Pre P L mem0) (hg : g < L.threads) (htt : tt < tilesOf P g)
    {a j : Nat} (ha : a < 3) (hj : j < 16) (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.readLoc (tileLoad P L g tt (17 + 16 * a + j)) x y k =
      some ((P.rowLoc (4096 * a) (P.slot (seqOf P g) (headOf P g) tt) ⟨y, hy⟩
        ⟨8 * j + x, by omega⟩).at k) := by
  rw [tileLoad_read_rows hpre hg htt ha hj hx hy hk]
  congr 1
  simp only [Params.rowLoc, Loc.at, Loc.mk.injEq, true_and]
  omega

/-- **`g_total`**, in `Params.totalDecayLoc`: slot `(x, 0, k)` reads byte `k` of element `x`
of the tile's slot. -/
theorem tileLoad_loc_total (hpre : Pre P L mem0) (hg : g < L.threads) (htt : tt < tilesOf P g)
    (hx : x < 128) (hk : k < 4) :
    TensorCopy.readLoc (tileLoad P L g tt 65) x 0 k =
      some ((P.totalDecayLoc (P.slot (seqOf P g) (headOf P g) tt) ⟨x, hx⟩).at k) := by
  rw [tileLoad_read_total hpre hg htt hx hk]
  congr 1
  simp only [Params.totalDecayLoc, Loc.at, Loc.mk.injEq, true_and]
  omega

/-- **Square arrays**, in `Params.squareLoc`: slot `(x, y, k)` of the load at position
`66 + 2 a + j` reads byte `k` of element (row `y`, column `8 j + x`) of the tile's slot. -/
theorem tileLoad_loc_square (hpre : Pre P L mem0) (hg : g < L.threads) (htt : tt < tilesOf P g)
    {a j : Nat} (ha : a < 2) (hj : j < 2) (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.readLoc (tileLoad P L g tt (66 + 2 * a + j)) x y k =
      some ((P.squareLoc (12800 + 512 * a) (P.slot (seqOf P g) (headOf P g) tt) ⟨y, hy⟩
        ⟨8 * j + x, by omega⟩).at k) := by
  rw [tileLoad_read_square hpre hg htt ha hj hx hy hk]
  congr 1
  simp only [Params.squareLoc, Loc.at, Loc.mk.injEq, true_and]
  omega

/-! ### The slots of a load, from a read or a write -/

/-- The slots of a values load. -/
theorem box_values {p : Nat} (hp : p < 16) {l : Loc}
    (h : TensorCopy.readLoc (tileLoad P L g tt p) x y k = some l ∨
      TensorCopy.writeLoc (tileLoad P L g tt p) x y k = some l) : x < 8 ∧ y < 16 ∧ k < 2 := by
  obtain ⟨h0, h1, h2⟩ := box_token P.valuesBase P.total P.heads (P.allocation 0)
  rw [tileLoad_values P L g tt hp] at h
  have hb := h.elim TensorCopy.readLoc_bounds TensorCopy.writeLoc_bounds
  exact ⟨Nat.lt_of_lt_of_eq hb.1 h0, Nat.lt_of_lt_of_eq hb.2.1 h1, Nat.lt_of_lt_of_eq hb.2.2 h2⟩

/-- The slots of the logits load. -/
theorem box_logits {l : Loc}
    (h : TensorCopy.readLoc (tileLoad P L g tt 16) x y k = some l ∨
      TensorCopy.writeLoc (tileLoad P L g tt 16) x y k = some l) : x < 32 ∧ y = 0 ∧ k < 2 := by
  obtain ⟨h0, h1, h2⟩ := box_logit P.logitsBase (P.heads * P.total) (P.allocation 1)
  rw [tileLoad_logits] at h
  have hb := h.elim TensorCopy.readLoc_bounds TensorCopy.writeLoc_bounds
  have hy := Nat.lt_of_lt_of_eq hb.2.1 h1
  exact ⟨Nat.lt_of_lt_of_eq hb.1 h0, by omega, Nat.lt_of_lt_of_eq hb.2.2 h2⟩

/-- The slots of a row-array load. -/
theorem box_rowsLoad {a j : Nat} (ha : a < 3) (hj : j < 16) {l : Loc}
    (h : TensorCopy.readLoc (tileLoad P L g tt (17 + 16 * a + j)) x y k = some l ∨
      TensorCopy.writeLoc (tileLoad P L g tt (17 + 16 * a + j)) x y k = some l) :
    x < 8 ∧ y < 16 ∧ k < 2 := by
  obtain ⟨h0, h1, h2⟩ := box_rows (P.array (4096 * a)) P.slots
    (P.allocation (mapFin (17 + 16 * a + j)))
  rw [tileLoad_rows P L g tt ha hj] at h
  have hb := h.elim TensorCopy.readLoc_bounds TensorCopy.writeLoc_bounds
  exact ⟨Nat.lt_of_lt_of_eq hb.1 h0, Nat.lt_of_lt_of_eq hb.2.1 h1, Nat.lt_of_lt_of_eq hb.2.2 h2⟩

/-- The slots of the `g_total` load. -/
theorem box_totalLoad {l : Loc}
    (h : TensorCopy.readLoc (tileLoad P L g tt 65) x y k = some l ∨
      TensorCopy.writeLoc (tileLoad P L g tt 65) x y k = some l) : x < 128 ∧ y = 0 ∧ k < 4 := by
  obtain ⟨h0, h1, h2⟩ := box_total (P.array 12288) P.slots (P.allocation 5)
  rw [tileLoad_total] at h
  have hb := h.elim TensorCopy.readLoc_bounds TensorCopy.writeLoc_bounds
  have hy := Nat.lt_of_lt_of_eq hb.2.1 h1
  exact ⟨Nat.lt_of_lt_of_eq hb.1 h0, by omega, Nat.lt_of_lt_of_eq hb.2.2 h2⟩

/-- The slots of a square-array load. -/
theorem box_squareLoad {a j : Nat} (ha : a < 2) (hj : j < 2) {l : Loc}
    (h : TensorCopy.readLoc (tileLoad P L g tt (66 + 2 * a + j)) x y k = some l ∨
      TensorCopy.writeLoc (tileLoad P L g tt (66 + 2 * a + j)) x y k = some l) :
    x < 8 ∧ y < 16 ∧ k < 2 := by
  obtain ⟨h0, h1, h2⟩ := box_square (P.array (12800 + 512 * a)) P.slots
    (P.allocation (mapFin (66 + 2 * a + j)))
  rw [tileLoad_square P L g tt ha hj] at h
  have hb := h.elim TensorCopy.readLoc_bounds TensorCopy.writeLoc_bounds
  exact ⟨Nat.lt_of_lt_of_eq hb.1 h0, Nat.lt_of_lt_of_eq hb.2.1 h1, Nat.lt_of_lt_of_eq hb.2.2 h2⟩

/-! ### Frame -/

/-- **Every byte a tile load reads is a launch input byte.** -/
theorem tileLoad_input (hpre : Pre P L mem0) (hg : g < L.threads) (htt : tt < tilesOf P g)
    {i : Nat} (hi : i < 70) {l : Loc}
    (h : TensorCopy.readLoc (tileLoad P L g tt i) x y k = some l) : InputByte P mem0 l := by
  obtain ⟨hW, hs⟩ := tile_stored hpre hg htt
  have hh := headOf_lt hpre hg
  rcases position_family hi with hp | rfl | ⟨a, j, ha, hj, rfl⟩ | rfl | ⟨a, j, ha, hj, rfl⟩
  · obtain ⟨hx, hy, hk⟩ := box_values hp (.inl h)
    rw [tileLoad_read_values hpre hg tt hp hx hy hk] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact values_input hpre hc hh (by omega)
  · obtain ⟨hx, rfl, hk⟩ := box_logits (.inl h)
    rw [tileLoad_read_logits P L g tt hx hk] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact logits_input hpre hc hk
  · obtain ⟨hx, hy, hk⟩ := box_rowsLoad ha hj (.inl h)
    rw [tileLoad_read_rows hpre hg htt ha hj hx hy hk] at h
    obtain rfl := Option.some.inj h
    exact rows_input hpre hW hs ha (by omega)
  · obtain ⟨hx, rfl, hk⟩ := box_totalLoad (.inl h)
    rw [tileLoad_read_total hpre hg htt hx hk] at h
    obtain rfl := Option.some.inj h
    exact total_input hpre hW hs (by omega)
  · obtain ⟨hx, hy, hk⟩ := box_squareLoad ha hj (.inl h)
    rw [tileLoad_read_square hpre hg htt ha hj hx hy hk] at h
    obtain rfl := Option.some.inj h
    exact square_input hpre hW hs ha (by omega)

/-! ### Destinations -/

/-- **Values**: slot `(x, y, k)` of the load at position `p` is written at stage offset
`256 p + 16 y + 2 x + k`. -/
theorem tileLoad_write_values (P : Params) (L : Launch) (g tt : Nat) {p : Nat} (hp : p < 16)
    (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.writeLoc (tileLoad P L g tt p) x y k = some ⟨.shared, g / L.block,
      P.sharedBase + (32768 + 18048 * (tt % 3) + (256 * p + (16 * y + 2 * x + k)))⟩ := by
  rw [tileLoad_values P L g tt hp, write_token _ _ _ _ _ _ hx hy hk]
  congr 2
  simp only
  omega

/-- **Logits**: slot `(x, 0, k)` is written at stage offset `4096 + 2 x + k`. -/
theorem tileLoad_write_logits (P : Params) (L : Launch) (g tt : Nat) (hx : x < 32)
    (hk : k < 2) :
    TensorCopy.writeLoc (tileLoad P L g tt 16) x 0 k = some ⟨.shared, g / L.block,
      P.sharedBase + (32768 + 18048 * (tt % 3) + (4096 + (2 * x + k)))⟩ := by
  rw [tileLoad_logits, write_logit _ _ _ _ _ hx hk]
  congr 2
  simp only
  omega

/-- **Row arrays**: slot `(x, y, k)` of the load at position `17 + 16 a + j` is written at
stage offset `4224 + 4096 a + 256 j + 16 y + 2 x + k`. -/
theorem tileLoad_write_rows (P : Params) (L : Launch) (g tt : Nat) {a j : Nat} (ha : a < 3)
    (hj : j < 16) (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.writeLoc (tileLoad P L g tt (17 + 16 * a + j)) x y k = some ⟨.shared,
      g / L.block, P.sharedBase +
        (32768 + 18048 * (tt % 3) + (4224 + 4096 * a + 256 * j + (16 * y + 2 * x + k)))⟩ := by
  rw [tileLoad_rows P L g tt ha hj, write_rows _ _ _ _ _ hx hy hk]
  congr 2
  simp only
  omega

/-- **`g_total`**: slot `(x, 0, k)` is written at stage offset `16512 + 4 x + k`. -/
theorem tileLoad_write_total (P : Params) (L : Launch) (g tt : Nat) (hx : x < 128)
    (hk : k < 4) :
    TensorCopy.writeLoc (tileLoad P L g tt 65) x 0 k = some ⟨.shared, g / L.block,
      P.sharedBase + (32768 + 18048 * (tt % 3) + (16512 + (4 * x + k)))⟩ := by
  rw [tileLoad_total, write_total _ _ _ _ _ hx hk]
  congr 2
  simp only
  omega

/-- **Square arrays**: slot `(x, y, k)` of the load at position `66 + 2 a + j` is written at
stage offset `17024 + 512 a + 256 j + 16 y + 2 x + k`. -/
theorem tileLoad_write_square (P : Params) (L : Launch) (g tt : Nat) {a j : Nat} (ha : a < 2)
    (hj : j < 2) (hx : x < 8) (hy : y < 16) (hk : k < 2) :
    TensorCopy.writeLoc (tileLoad P L g tt (66 + 2 * a + j)) x y k = some ⟨.shared,
      g / L.block, P.sharedBase +
        (32768 + 18048 * (tt % 3) + (17024 + 512 * a + 256 * j + (16 * y + 2 * x + k)))⟩ := by
  rw [tileLoad_square P L g tt ha hj, write_square _ _ _ _ _ hx hy hk]
  congr 2
  simp only
  omega

/-! ### Content -/

/-- A notified load holds, at a slot whose source is a launch input byte, the launch value. -/
theorem copied_join (hX : Consistent L kernel Assumptions.all mem0 X) (hW : WriteFrame P X)
    {i : EvId} {rec : TensorCopy.Observation} (hrec : X.tensor i = some rec)
    (hn : rec.effects.notified = true) {l : Loc}
    (hl : TensorCopy.readLoc rec.spec x y k = some l) (hin : InputByte P mem0 l) :
    TensorCopy.writeByte rec x y k = (mem0 l).join ∧ ((mem0 l).join).isSome := by
  obtain ⟨v, hv⟩ := hin.2.1
  rw [writeByte_copied hX hrec hn hl hv (hin.unwritten hW), hv]
  exact ⟨rfl, rfl⟩

/-- **The content of the values `v` in a stage** (stage offsets below 4096). -/
theorem tile_values (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hW : WriteFrame P X) (hg : g < L.threads) (tt : Nat) {o : Nat} (ho : o < 4096) :
    TensorCopy.writeLoc (tileLoad P L g tt (o / 256)) (o % 16 / 2) (o % 256 / 16) (o % 2) =
        some ⟨.shared, g / L.block, L.sharedBase + (32768 + 18048 * (tt % 3) + o)⟩ ∧
      ∀ (i : EvId) (rec : TensorCopy.Observation), X.tensor i = some rec →
        rec.spec = tileLoad P L g tt (o / 256) → rec.effects.notified = true →
        TensorCopy.writeByte rec (o % 16 / 2) (o % 256 / 16) (o % 2) =
            stageByte P mem0 (seqOf P g) (headOf P g) tt o ∧
          (stageByte P mem0 (seqOf P g) (headOf P g) tt o).isSome := by
  have hp : o / 256 < 16 := by omega
  have hx : o % 16 / 2 < 8 := by omega
  have hy : o % 256 / 16 < 16 := by omega
  have hk : o % 2 < 2 := by omega
  have hh := headOf_lt hpre hg
  refine ⟨?_, fun i rec hrec hspec hn => ?_⟩
  · rw [tileLoad_write_values P L g tt hp hx hy hk, hpre.sharedBase]
    congr 3
    omega
  · have hl := tileLoad_read_values hpre hg tt hp hx hy hk
    rw [← hspec] at hl
    have hsb : stageByte P mem0 (seqOf P g) (headOf P g) tt o =
        if cu P (seqOf P g) + 16 * tt + o % 256 / 16 < P.total then
          (mem0 ⟨.global, 0, P.valuesBase +
            256 * ((cu P (seqOf P g) + 16 * tt + o % 256 / 16) * P.heads + headOf P g) +
            16 * (o / 256) + o % 16⟩).join
        else some ((Value.float .bf16 0).byteAt (o % 2)) := by
      simp only [stageByte, ho, ↓reduceIte]
    rw [hsb]
    by_cases hc : cu P (seqOf P g) + 16 * tt + o % 256 / 16 < P.total
    · rw [ite_eq_left hc] at hl ⊢
      have ea : P.valuesBase +
          256 * ((cu P (seqOf P g) + 16 * tt + o % 256 / 16) * P.heads + headOf P g) +
          16 * (o / 256) + o % 16 = P.valuesBase +
          256 * ((cu P (seqOf P g) + 16 * tt + o % 256 / 16) * P.heads + headOf P g) +
          (16 * (o / 256) + 2 * (o % 16 / 2) + o % 2) := by omega
      rw [ea]
      exact copied_join hX hW hrec hn hl (values_input hpre hc hh (by omega))
    · rw [ite_eq_right hc] at hl ⊢
      have hbox := box_values hp (l := ⟨.shared, g / L.block,
        P.sharedBase + (32768 + 18048 * (tt % 3) +
          (256 * (o / 256) + (16 * (o % 256 / 16) + 2 * (o % 16 / 2) + o % 2)))⟩)
        (.inr (tileLoad_write_values P L g tt hp hx hy hk))
      have hf := writeByte_filled hX hrec hn (x := o % 16 / 2) (y := o % 256 / 16) (k := o % 2)
        (by rw [hspec, tileLoad_values P L g tt hp]; exact (box_token _ _ _ _).1 ▸ hx)
        (by rw [hspec, tileLoad_values P L g tt hp]; exact (box_token _ _ _ _).2.1 ▸ hy)
        (by rw [hspec, tileLoad_values P L g tt hp]; exact hk) hl
      rw [hf, hspec, tileLoad_values P L g tt hp]
      exact ⟨rfl, rfl⟩

/-- **The content of the gate logits `beta` in a stage** (stage offsets 4096 to 4159). -/
theorem tile_logits (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hW : WriteFrame P X) (g tt : Nat) {o : Nat} (h1 : 4096 ≤ o) (h2 : o < 4160) :
    TensorCopy.writeLoc (tileLoad P L g tt 16) ((o - 4096) / 2) 0 (o % 2) =
        some ⟨.shared, g / L.block, L.sharedBase + (32768 + 18048 * (tt % 3) + o)⟩ ∧
      ∀ (i : EvId) (rec : TensorCopy.Observation), X.tensor i = some rec →
        rec.spec = tileLoad P L g tt 16 → rec.effects.notified = true →
        TensorCopy.writeByte rec ((o - 4096) / 2) 0 (o % 2) =
            stageByte P mem0 (seqOf P g) (headOf P g) tt o ∧
          (stageByte P mem0 (seqOf P g) (headOf P g) tt o).isSome := by
  have hx : (o - 4096) / 2 < 32 := by omega
  have hk : o % 2 < 2 := by omega
  refine ⟨?_, fun i rec hrec hspec hn => ?_⟩
  · rw [tileLoad_write_logits P L g tt hx hk, hpre.sharedBase]
    congr 3
    omega
  · have hl := tileLoad_read_logits P L g tt hx hk
    rw [← hspec] at hl
    have hb : 8 * ((headOf P g * P.total + (cu P (seqOf P g) + 16 * tt)) / 8) =
        betaIdx P g tt := by
      unfold betaIdx
      rw [Nat.mul_comm (headOf P g) P.total]
      omega
    have hsb : stageByte P mem0 (seqOf P g) (headOf P g) tt o =
        if betaIdx P g tt + (o - 4096) / 2 < P.heads * P.total then
          (mem0 ⟨.global, 0,
            P.logitsBase + 2 * (betaIdx P g tt + (o - 4096) / 2) + o % 2⟩).join
        else some ((Value.float .bf16 0).byteAt (o % 2)) := by
      simp only [stageByte, show ¬ o < 4096 by omega, h2, ↓reduceIte, hb]
    rw [hsb]
    by_cases hc : betaIdx P g tt + (o - 4096) / 2 < P.heads * P.total
    · rw [ite_eq_left hc] at hl ⊢
      exact copied_join hX hW hrec hn hl (logits_input hpre hc hk)
    · rw [ite_eq_right hc] at hl ⊢
      have hf := writeByte_filled hX hrec hn (x := (o - 4096) / 2) (y := 0) (k := o % 2)
        (by rw [hspec, tileLoad_logits]; exact (box_logit _ _ _).1 ▸ hx)
        (by rw [hspec, tileLoad_logits]; exact Nat.one_pos)
        (by rw [hspec, tileLoad_logits]; exact hk) hl
      rw [hf, hspec, tileLoad_logits]
      exact ⟨rfl, rfl⟩

/-- **The content of the three row arrays in a stage** (stage offsets 4224 to 16511). -/
theorem tile_rows (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hW : WriteFrame P X) (hg : g < L.threads) (htt : tt < tilesOf P g) {o : Nat}
    (h1 : 4224 ≤ o) (h2 : o < 16512) :
    TensorCopy.writeLoc (tileLoad P L g tt (17 + 16 * ((o - 4224) / 4096) +
          (o - 4224) % 4096 / 256))
        ((o - 4224) % 16 / 2) ((o - 4224) % 256 / 16) (o % 2) =
        some ⟨.shared, g / L.block, L.sharedBase + (32768 + 18048 * (tt % 3) + o)⟩ ∧
      ∀ (i : EvId) (rec : TensorCopy.Observation), X.tensor i = some rec →
        rec.spec = tileLoad P L g tt (17 + 16 * ((o - 4224) / 4096) +
          (o - 4224) % 4096 / 256) → rec.effects.notified = true →
        TensorCopy.writeByte rec ((o - 4224) % 16 / 2) ((o - 4224) % 256 / 16) (o % 2) =
            stageByte P mem0 (seqOf P g) (headOf P g) tt o ∧
          (stageByte P mem0 (seqOf P g) (headOf P g) tt o).isSome := by
  obtain ⟨hT, hs⟩ := tile_stored hpre hg htt
  have ha : (o - 4224) / 4096 < 3 := by omega
  have hj : (o - 4224) % 4096 / 256 < 16 := by omega
  have hx : (o - 4224) % 16 / 2 < 8 := by omega
  have hy : (o - 4224) % 256 / 16 < 16 := by omega
  have hk : o % 2 < 2 := by omega
  refine ⟨?_, fun i rec hrec hspec hn => ?_⟩
  · rw [tileLoad_write_rows P L g tt ha hj hx hy hk, hpre.sharedBase]
    congr 3
    omega
  · have hl := tileLoad_read_rows hpre hg htt ha hj hx hy hk
    rw [← hspec] at hl
    have hsb : stageByte P mem0 (seqOf P g) (headOf P g) tt o =
        (mem0 ⟨.global, 0, P.array (4096 * ((o - 4224) / 4096)) +
          4096 * P.slot (seqOf P g) (headOf P g) tt +
          256 * ((o - 4224) % 4096 % 256 / 16) + 16 * ((o - 4224) % 4096 / 256) +
          (o - 4224) % 4096 % 16⟩).join := by
      simp only [stageByte, show ¬ o < 4096 by omega, show ¬ o < 4160 by omega,
        show ¬ o < 4224 by omega, h2, ↓reduceIte]
    have ea : P.array (4096 * ((o - 4224) / 4096)) +
        4096 * P.slot (seqOf P g) (headOf P g) tt +
        256 * ((o - 4224) % 4096 % 256 / 16) + 16 * ((o - 4224) % 4096 / 256) +
        (o - 4224) % 4096 % 16 = P.array (4096 * ((o - 4224) / 4096)) +
        4096 * P.slot (seqOf P g) (headOf P g) tt +
        (256 * ((o - 4224) % 256 / 16) + 16 * ((o - 4224) % 4096 / 256) +
          2 * ((o - 4224) % 16 / 2) + o % 2) := by omega
    rw [hsb, ea]
    exact copied_join hX hW hrec hn hl (rows_input hpre hT hs ha (by omega))

/-- **The content of `g_total` in a stage** (stage offsets 16512 to 17023). -/
theorem tile_total (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hW : WriteFrame P X) (hg : g < L.threads) (htt : tt < tilesOf P g) {o : Nat}
    (h1 : 16512 ≤ o) (h2 : o < 17024) :
    TensorCopy.writeLoc (tileLoad P L g tt 65) ((o - 16512) / 4) 0 (o % 4) =
        some ⟨.shared, g / L.block, L.sharedBase + (32768 + 18048 * (tt % 3) + o)⟩ ∧
      ∀ (i : EvId) (rec : TensorCopy.Observation), X.tensor i = some rec →
        rec.spec = tileLoad P L g tt 65 → rec.effects.notified = true →
        TensorCopy.writeByte rec ((o - 16512) / 4) 0 (o % 4) =
            stageByte P mem0 (seqOf P g) (headOf P g) tt o ∧
          (stageByte P mem0 (seqOf P g) (headOf P g) tt o).isSome := by
  obtain ⟨hT, hs⟩ := tile_stored hpre hg htt
  have hx : (o - 16512) / 4 < 128 := by omega
  have hk : o % 4 < 4 := by omega
  refine ⟨?_, fun i rec hrec hspec hn => ?_⟩
  · rw [tileLoad_write_total P L g tt hx hk, hpre.sharedBase]
    congr 3
    omega
  · have hl := tileLoad_read_total hpre hg htt hx hk
    rw [← hspec] at hl
    have hsb : stageByte P mem0 (seqOf P g) (headOf P g) tt o =
        (mem0 ⟨.global, 0, P.array 12288 + 512 * P.slot (seqOf P g) (headOf P g) tt +
          (o - 16512)⟩).join := by
      simp only [stageByte, show ¬ o < 4096 by omega, show ¬ o < 4160 by omega,
        show ¬ o < 4224 by omega, show ¬ o < 16512 by omega, h2, ↓reduceIte]
    have ea : P.array 12288 + 512 * P.slot (seqOf P g) (headOf P g) tt + (o - 16512) =
        P.array 12288 + 512 * P.slot (seqOf P g) (headOf P g) tt +
        (4 * ((o - 16512) / 4) + o % 4) := by omega
    rw [hsb, ea]
    exact copied_join hX hW hrec hn hl (total_input hpre hT hs (by omega))

/-- **The content of the two square arrays in a stage** (stage offsets 17024 to 18047). -/
theorem tile_square (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hW : WriteFrame P X) (hg : g < L.threads) (htt : tt < tilesOf P g) {o : Nat}
    (h1 : 17024 ≤ o) (h2 : o < 18048) :
    TensorCopy.writeLoc (tileLoad P L g tt (66 + 2 * ((o - 17024) / 512) +
          (o - 17024) % 512 / 256))
        ((o - 17024) % 16 / 2) ((o - 17024) % 256 / 16) (o % 2) =
        some ⟨.shared, g / L.block, L.sharedBase + (32768 + 18048 * (tt % 3) + o)⟩ ∧
      ∀ (i : EvId) (rec : TensorCopy.Observation), X.tensor i = some rec →
        rec.spec = tileLoad P L g tt (66 + 2 * ((o - 17024) / 512) +
          (o - 17024) % 512 / 256) → rec.effects.notified = true →
        TensorCopy.writeByte rec ((o - 17024) % 16 / 2) ((o - 17024) % 256 / 16) (o % 2) =
            stageByte P mem0 (seqOf P g) (headOf P g) tt o ∧
          (stageByte P mem0 (seqOf P g) (headOf P g) tt o).isSome := by
  obtain ⟨hT, hs⟩ := tile_stored hpre hg htt
  have ha : (o - 17024) / 512 < 2 := by omega
  have hj : (o - 17024) % 512 / 256 < 2 := by omega
  have hx : (o - 17024) % 16 / 2 < 8 := by omega
  have hy : (o - 17024) % 256 / 16 < 16 := by omega
  have hk : o % 2 < 2 := by omega
  refine ⟨?_, fun i rec hrec hspec hn => ?_⟩
  · rw [tileLoad_write_square P L g tt ha hj hx hy hk, hpre.sharedBase]
    congr 3
    omega
  · have hl := tileLoad_read_square hpre hg htt ha hj hx hy hk
    rw [← hspec] at hl
    have hsb : stageByte P mem0 (seqOf P g) (headOf P g) tt o =
        (mem0 ⟨.global, 0, P.array (12800 + 512 * ((o - 17024) / 512)) +
          512 * P.slot (seqOf P g) (headOf P g) tt +
          32 * ((o - 17024) % 512 % 256 / 16) + 16 * ((o - 17024) % 512 / 256) +
          (o - 17024) % 512 % 16⟩).join := by
      simp only [stageByte, show ¬ o < 4096 by omega, show ¬ o < 4160 by omega,
        show ¬ o < 4224 by omega, show ¬ o < 16512 by omega, show ¬ o < 17024 by omega, h2,
        ↓reduceIte]
    have ea : P.array (12800 + 512 * ((o - 17024) / 512)) +
        512 * P.slot (seqOf P g) (headOf P g) tt +
        32 * ((o - 17024) % 512 % 256 / 16) + 16 * ((o - 17024) % 512 / 256) +
        (o - 17024) % 512 % 16 = P.array (12800 + 512 * ((o - 17024) / 512)) +
        512 * P.slot (seqOf P g) (headOf P g) tt +
        (32 * ((o - 17024) % 256 / 16) + 16 * ((o - 17024) % 512 / 256) +
          2 * ((o - 17024) % 16 / 2) + o % 2) := by omega
    rw [hsb, ea]
    exact copied_join hX hW hrec hn hl (square_input hpre hT hs ha (by omega))

/-! ### The slot that is written at a stage offset -/

/-- The column of the slot that is written at stage offset `o`. -/
@[expose]
def tileX (o : Nat) : Nat :=
  if o < 4096 then o % 16 / 2 else if o < 4224 then (o - 4096) / 2
  else if o < 16512 then (o - 4224) % 16 / 2 else if o < 17024 then (o - 16512) / 4
  else (o - 17024) % 16 / 2

/-- The row of the slot that is written at stage offset `o`. -/
@[expose]
def tileY (o : Nat) : Nat :=
  if o < 4096 then o % 256 / 16 else if o < 4224 then 0
  else if o < 16512 then (o - 4224) % 256 / 16 else if o < 17024 then 0
  else (o - 17024) % 256 / 16

/-- The byte of the slot that is written at stage offset `o`. -/
@[expose]
def tileK (o : Nat) : Nat := if 16512 ≤ o ∧ o < 17024 then o % 4 else o % 2

/-- The position of the load that writes a stage offset (`Producer.pieceOf`, the owner function
of the protocol layer) is one of the 70 positions. -/
theorem pieceOf_lt {o : Nat} (ho : o < 18048) : Producer.pieceOf o < 70 := by
  unfold Producer.pieceOf
  split_ifs <;> omega

/-- **What the 70 loads of tile `tt` leave at offset `o` of its input stage**, outside the
64-byte hole: the load at position `Producer.pieceOf o` has the slot `(tileX o, tileY o,
tileK o)` at window byte `32768 + 18048 (tt % 3) + o` of the block of thread `g`, and its
record, once notified, holds there the byte `Values.stageByte P mem0 seq head tt o`, which is
defined. -/
theorem tile_load_content (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X) (hW : WriteFrame P X)
    (hg : g < L.threads) (htt : tt < tilesOf P g) {o : Nat} (ho : o < 18048)
    (hfree : o < 4160 ∨ 4224 ≤ o) :
    TensorCopy.writeLoc (tileLoad P L g tt (Producer.pieceOf o)) (tileX o) (tileY o)
        (tileK o) =
        some ⟨.shared, g / L.block, L.sharedBase + (32768 + 18048 * (tt % 3) + o)⟩ ∧
      ∀ (i : EvId) (rec : TensorCopy.Observation), X.tensor i = some rec →
        rec.spec = tileLoad P L g tt (Producer.pieceOf o) → rec.effects.notified = true →
        TensorCopy.writeByte rec (tileX o) (tileY o) (tileK o) =
            stageByte P mem0 (seqOf P g) (headOf P g) tt o ∧
          (stageByte P mem0 (seqOf P g) (headOf P g) tt o).isSome := by
  by_cases c1 : o < 4096
  · have ep : Producer.pieceOf o = o / 256 := by rw [Producer.pieceOf, ite_eq_left c1]
    have ex : tileX o = o % 16 / 2 := by rw [tileX, ite_eq_left c1]
    have ey : tileY o = o % 256 / 16 := by rw [tileY, ite_eq_left c1]
    have ek : tileK o = o % 2 := by
      unfold tileK
      split_ifs <;> omega
    rw [ep, ex, ey, ek]
    exact tile_values hpre hX hW hg tt c1
  by_cases c2 : o < 4160
  · have ep : Producer.pieceOf o = 16 := by
      unfold Producer.pieceOf
      split_ifs <;> omega
    have ex : tileX o = (o - 4096) / 2 := by
      unfold tileX
      split_ifs <;> omega
    have ey : tileY o = 0 := by
      unfold tileY
      split_ifs <;> omega
    have ek : tileK o = o % 2 := by
      unfold tileK
      split_ifs <;> omega
    rw [ep, ex, ey, ek]
    exact tile_logits hpre hX hW g tt (by omega) c2
  by_cases c3 : o < 16512
  · have ep : Producer.pieceOf o =
        17 + 16 * ((o - 4224) / 4096) + (o - 4224) % 4096 / 256 := by
      unfold Producer.pieceOf
      split_ifs <;> omega
    have ex : tileX o = (o - 4224) % 16 / 2 := by
      unfold tileX
      split_ifs <;> omega
    have ey : tileY o = (o - 4224) % 256 / 16 := by
      unfold tileY
      split_ifs <;> omega
    have ek : tileK o = o % 2 := by
      unfold tileK
      split_ifs <;> omega
    rw [ep, ex, ey, ek]
    exact tile_rows hpre hX hW hg htt (by omega) c3
  by_cases c4 : o < 17024
  · have ep : Producer.pieceOf o = 65 := by
      unfold Producer.pieceOf
      split_ifs <;> omega
    have ex : tileX o = (o - 16512) / 4 := by
      unfold tileX
      split_ifs <;> omega
    have ey : tileY o = 0 := by
      unfold tileY
      split_ifs <;> omega
    have ek : tileK o = o % 4 := by
      unfold tileK
      split_ifs <;> omega
    rw [ep, ex, ey, ek]
    exact tile_total hpre hX hW hg htt (by omega) c4
  · have ep : Producer.pieceOf o =
        66 + 2 * ((o - 17024) / 512) + (o - 17024) % 512 / 256 := by
      unfold Producer.pieceOf
      split_ifs <;> omega
    have ex : tileX o = (o - 17024) % 16 / 2 := by
      unfold tileX
      split_ifs <;> omega
    have ey : tileY o = (o - 17024) % 256 / 16 := by
      unfold tileY
      split_ifs <;> omega
    have ek : tileK o = o % 2 := by
      unfold tileK
      split_ifs <;> omega
    rw [ep, ex, ey, ek]
    exact tile_square hpre hX hW hg htt (by omega) ho

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Source

end

public section

/-! # The tensor loads of an execution: sources fixed, frame, bounds

The kernel issues two families of tensor loads: the sixteen loads of the initial state
(`stateSpec P L g j`, `State.lean`) and the 70 loads of each tile (`tileLoad P L g tt p`,
`Tile.lean`). This file states for a whole execution what the two files prove per copy.

* `LoadShapes P L X`: **the hypothesis**: every tensor load issue of the execution is, for its
  issuing thread `g`, the copy `stateSpec P L g j` of a `j < 16` or the copy
  `tileLoad P L g tt p` of a tile `tt` of the thread's sequence and a position `p < 70`. It
  follows from the exports of the two phases that issue loads (`Ref/Startup/Exports.lean:
  issue_startup`, `Ref/Producer/Exports.lean: full_issue_producer`) once the assembly knows in
  which phase a thread is at an issue; no other phase has a tensor load.
* `load_input`: every global byte a load of the execution reads is a launch input byte.
* **`tensorSources`**: the progress premise `TensorSources L mem0 X`
  (`Lemmas/Hw/Step/TensorDrain.lean`): every load is routed to its block, has a valid descriptor
  and a non-empty box, and every global byte it reads has a launch value that no write of the
  execution covers. The last part uses `WriteFrame P X` (every global write is to an output
  array) and the precondition's separation of the outputs from the inputs.
* `loads_readFrame`: the tensor-load part of `DirectFacts.globalReadFrame` (`Proof/Top/Wire.lean`):
  the byte a load's source read touches is allocated and is no output and no final-state byte.
* `loads_fill`, `loads_bounds`: the fields `loadFill` and `loadBounds` of `DirectFacts`, with
  their statements (a load fills with zero through a map whose elements are no 64-bit floats;
  a load that selects an element outside its tensor is a load of `v` or of `beta`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Source
open PTX TensorDescriptor
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup (stateSpec)
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer (tileLoad tilesOf)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Every tensor load of the execution is a load of the initial state or a load of a tile**
of its issuing thread: the copy `stateSpec P L g j` of a `j < 16`, or the copy
`tileLoad P L g tt p` of a tile `tt` of the thread's sequence and a position `p < 70`. -/
@[expose]
def LoadShapes (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ i al sp, X.TensorIssue i al sp →
    (∃ j < 16, sp = stateSpec P L i.1 j) ∨
      ∃ tt < tilesOf P i.1, ∃ p < 70, sp = tileLoad P L i.1 tt p

/-- **Every global byte a load of the execution reads is a launch input byte.** -/
theorem load_input (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hS : LoadShapes P L X) {i : EvId} {al : Nat} {sp : TensorCopy.Spec}
    (hi : X.TensorIssue i al sp) {x y z : Nat} {l : Loc}
    (h : TensorCopy.readLoc sp x y z = some l) : InputByte P mem0 l := by
  obtain ⟨g, k⟩ := i
  obtain ⟨pc, hget⟩ := hi
  have hg : g < L.threads := Frame.lt_of_get hX hget
  rcases hS (g, k) al sp ⟨pc, hget⟩ with ⟨j, hj, rfl⟩ | ⟨tt, htt, p, hp, rfl⟩
  · exact stateSpec_input hpre hg hj h
  · exact tileLoad_input hpre hg htt hp h

/-- **The progress premise `TensorSources`**: every tensor load of the execution is routed to
its block, has a valid descriptor and a non-empty box, and each global byte it reads has a
launch value that no write of the execution covers. -/
theorem tensorSources (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hW : WriteFrame P X) (hS : LoadShapes P L X) : TensorSources L mem0 X := by
  rintro ⟨g, k⟩ al sp hi
  have hsrc : ∀ slot a, TensorCopy.source sp slot = .global a →
      ∃ v, mem0 ⟨.global, 0, a⟩ = some (some v) ∧
        ∀ w dst bytes, X.MemWrites w dst bytes → ¬ dst.Covers ⟨.global, 0, a⟩ := by
    intro slot a h
    have hin := load_input hpre hX hS hi (readLoc_of_source h)
    obtain ⟨v, hv⟩ := hin.2.1
    exact ⟨v, hv, hin.unwritten hW⟩
  obtain ⟨pc, hget⟩ := hi
  have hg : g < L.threads := Frame.lt_of_get hX hget
  rcases hS (g, k) al sp ⟨pc, hget⟩ with ⟨j, hj, rfl⟩ | ⟨tt, htt, p, hp, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := stateSpec_ok hpre hg j
    exact ⟨h1, h2, h3, hsrc⟩
  · obtain ⟨h1, h2, h3⟩ := Producer.tileLoad_ok hpre hg tt hp
    exact ⟨h1, h2, h3, hsrc⟩

/-- **The tensor-load part of `DirectFacts.globalReadFrame`**: a global byte covered by the
source read of a tensor load is allocated and is no output byte and no final-state byte. -/
theorem loads_readFrame (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hS : LoadShapes P L X) {i : EvId} {x y k : Nat} {a : Acc} {w : Bool} {l : Loc}
    (h : X.Intent (.async i (.read (.load x y k))) a w) (hc : a.Covers l) :
    mem0 l ≠ none ∧ ¬ P.OutputByte l ∧ ¬ P.StateByte l := by
  obtain ⟨-, sp, al, hi, hl, hs⟩ := h
  obtain rfl : a.loc = l := Protocol.covers_one hs hc
  exact (load_input hpre hX hS hi hl).frame

/-- **`DirectFacts.loadFill`**: every tensor load goes through a map that fills out-of-bounds
elements with zero and whose elements are not 64-bit floats. -/
theorem loads_fill (hS : LoadShapes P L X) :
    ∀ i address s, X.TensorIssue i address s →
      s.descriptor.fill = .zero ∧ s.descriptor.format ≠ .f64 := by
  intro i al sp hi
  rcases hS i al sp hi with ⟨j, -, rfl⟩ | ⟨tt, -, p, -, rfl⟩
  · exact loadSpec_fill P _ 8 _ _ _
  · exact loadSpec_fill P _ _ _ _ _

/-- **`DirectFacts.loadBounds`**: a tensor load that selects an out-of-bounds element through a
large-class map is a load of the values `v` or of the gate logits `beta`. -/
theorem loads_bounds (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hS : LoadShapes P L X) :
    ∀ i address s, X.TensorIssue i address s →
      TensorHasOob s.descriptor s.origin s.rows → s.descriptor.allocationClass = .large →
      (s.descriptor.base = P.valuesBase ∧ P.allocation 0 = .large) ∨
        (s.descriptor.base = P.logitsBase ∧ P.allocation 1 = .large) := by
  rintro ⟨g, k⟩ al sp hi hoob hlarge
  obtain ⟨pc, hget⟩ := hi
  have hg : g < L.threads := Frame.lt_of_get hX hget
  rcases hS (g, k) al sp ⟨pc, hget⟩ with ⟨j, hj, rfl⟩ | ⟨tt, htt, p, hp, rfl⟩
  · exact absurd hoob (stateSpec_source hpre g hg j hj).1
  · exact Producer.tileLoad_bounds hpre hg htt hp hoob hlarge

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Source

end

end

section

public section

/-! # The source side of the tensor loads: the theorems the other layers use

The files of this directory prove where the kernel's tensor loads read, that those bytes are
launch inputs that nothing writes, and what the loads therefore put into shared memory. This
file states the results in the shapes of their consumers.

**From the precondition alone**

* `stateSource : StateSource P L` (`Ref/Startup/Direct.lean`): the hypothesis of the startup
  phase's `globalReadFrame_startup` and `loadBounds_startup`.
* `tileSource : TileSource P L mem0` (`Ref/Producer/Direct.lean`): the hypothesis of the
  Producer phase's `globalReadFrame_producer`.

**For a consistent execution** (`Sources.lean`): `tensorSources` (the progress premise
`TensorSources L mem0 X`, from `WriteFrame P X` and `LoadShapes P L X`), `loads_readFrame`,
`loads_fill`, `loads_bounds`.

**The content of the loads**, in the shape of the read-back theorems of the protocol layer
(`Proof/Protocol/ReadBack.lean`):

* `stage_content`: its conclusion is, word for word, the hypothesis `hsb` of
  `UnionFacts.stage_read` with the content
  `sb := Values.stageByte P mem0 (c % P.sequences) (c / P.sequences) (3 * u + s)`: every
  offset of input stage `s` of block `c` outside the 64-byte hole has a position `p < 70` and a
  slot such that the load leader's load with `70 u + p` earlier loads on the stage's "full"
  mbarrier has that slot at the byte, and its record, once notified, holds the content byte,
  which is defined. `c % P.sequences` and `c / P.sequences` are the sequence and the head of
  block `c`, and `3 u + s` is the tile whose loads these are (the `u`-th use of stage `s`).
* `init_content`: its conclusion is, word for word, the hypothesis `hic` of
  `UnionFacts.early_read` with the content `ic := Values.Ends.initBuf P L c` (it is also the
  value layer's `Values.Ends.InitContent P L X c`): every offset of the FP32 state buffer has a
  load number `q < 16` and a slot such that the load leader's load with `q` earlier loads on
  the state mbarrier has that slot at the byte, and its record, once notified, holds the
  content byte, which is defined.

Both take `hpre`, `hX`, the hypothesis `WriteFrame P X` and one hypothesis that links a count on
an mbarrier to a copy:

* `TileIssues P L X`: a tensor load issue of the load leader of block `c` that completes on the
  "full" mbarrier of stage `s`, with `n` earlier issues on that mbarrier, is the copy
  `tileLoad P L g (3 (n / 70) + s) (n % 70)`, and that tile is a tile of the block's sequence.
* `StateIssues P L X`: a tensor load issue of the load leader of block `c` that completes on
  the state mbarrier, with `n` earlier issues on it, is the copy `stateSpec P L g n`, and
  `n < 16`.

Each follows from the exports of the phase that issues these loads at a followed state of that
phase: `tileIssues_of_producer` (from `Producer.event_at` and `Producer.issue_shape`) and
`stateIssues_of_startup` (from `Startup.state_issue_spec` and `Startup.state_issue_startup`)
reduce them to "the load leader is in that phase at the issue", which the assembly supplies.
`loadShapes_of_phases` does the same for the hypothesis `LoadShapes P L X` of `tensorSources`
(from `Startup.issue_startup`, `Producer.event_at` and `Producer.issue_shape`).

Words: the *load leader* of a block is its thread 128; a *record* of a load is what the model
has observed of it so far, *notified* once it has signalled its mbarrier (only then has it
written every byte); the *window* of a block is its shared memory from `shared_mem`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Source
open PTX PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup (stateSpec StateSource)
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer (tileLoad tilesOf TileSource stage)
open PTX.Kernels.FlashKdaFwd.Protocol (Bar loadLeader)
open PTX.Kernels.FlashKdaFwd.Proof.Values (stageByte)
open PTX.Kernels.FlashKdaFwd.Proof.Values.Ends (initBuf)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-! ### From the precondition -/

/-- **`StateSource P L`**: a load of the initial state selects no element outside the array, and
every byte it reads is a byte of the initial-state array. -/
theorem stateSource (hpre : Pre P L mem0) : StateSource P L := stateSpec_source hpre

/-- **`TileSource P L mem0`**: every global byte a tile load reads is allocated in the launch
memory and is no output byte and no byte of the final state. -/
theorem tileSource (hpre : Pre P L mem0) : TileSource P L mem0 :=
  fun _ hg _ htt _ hi _ _ _ _ h => (tileLoad_input hpre hg htt hi h).frame

/-! ### Which copy an issue is -/

/-- **The tile loads by their count**: a tensor load issue of the load leader of block `c` that
completes on the "full" mbarrier of stage `s`, with `n` earlier issues on that mbarrier, is the
load at position `n % 70` of tile `3 (n / 70) + s`, and that tile is a tile of the block's
sequence. -/
@[expose]
def TileIssues (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ (c : Nat) (s : Fin 3) (i pc al : Nat) (sp : TensorCopy.Spec),
    X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩ →
    sp.mbar = (Bar.loadFull s).loc L c →
    3 * (((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) / 70) +
        s.val < tilesOf P (loadLeader L c) ∧
      sp = tileLoad P L (loadLeader L c)
        (3 * (((X.tr (loadLeader L c)).take i).countP
          (issuesTo ((Bar.loadFull s).loc L c)) / 70) + s.val)
        (((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) % 70)

/-- **The loads of the initial state by their count**: a tensor load issue of the load leader
of block `c` that completes on the state mbarrier, with `n` earlier issues on it, is the
`n`-th load of the initial state, and `n < 16`. -/
@[expose]
def StateIssues (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ (c i pc al : Nat) (sp : TensorCopy.Spec),
    X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩ →
    sp.mbar = Bar.state.loc L c →
    ((X.tr (loadLeader L c)).take i).countP (issuesTo (Bar.state.loc L c)) < 16 ∧
      sp = stateSpec P L (loadLeader L c)
        (((X.tr (loadLeader L c)).take i).countP (issuesTo (Bar.state.loc L c)))

/-- The load leader of a block: its block, its sequence, its head. -/
theorem leader_block (hpre : Pre P L mem0) (c : Nat) :
    loadLeader L c / L.block = c ∧ seqOf P (loadLeader L c) = c % P.sequences ∧
      headOf P (loadLeader L c) = c / P.sequences := by
  have hb := hpre.block
  have hdiv : loadLeader L c / L.block = c := Protocol.thr_div hb (by decide)
  rw [hb] at hdiv
  refine ⟨by rw [hb]; exact hdiv, ?_, ?_⟩
  · show loadLeader L c / 192 % P.sequences = c % P.sequences
    rw [hdiv]
  · show loadLeader L c / 192 / P.sequences = c / P.sequences
    rw [hdiv]

/-- **`TileIssues` from the Producer phase**: it holds when every issue of a load leader that
completes on a "full" mbarrier is fired inside the Producer phase (the leader entered the phase
at or before the issue, its machine follows it there, and it has not left the phase). -/
theorem tileIssues_of_producer (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X)
    (hin : ∀ (c : Nat) (s : Fin 3) (i pc al : Nat) (sp : TensorCopy.Spec),
      X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩ →
      sp.mbar = (Bar.loadFull s).loc L c →
      ∃ k0 ≤ i, Producer.Entered P L X (loadLeader L c) k0 ∧
        (∃ st, Frame.stateAt (code L) X (loadLeader L c) i = some (some st)) ∧
        ¬ Producer.Left P L X (loadLeader L c) i) : TileIssues P L X := by
  intro c s i pc al sp hiss hm
  obtain ⟨k0, hk0, hen, ⟨st, hσ⟩, hnl⟩ := hin c s i pc al sp hiss hm
  have hg := Frame.lt_of_get hX hiss
  obtain ⟨hdiv, -, -⟩ := leader_block (P := P) hpre c
  have hw : warp (loadLeader L c) = 4 := by
    have hb := hpre.block
    unfold warp loadLeader Protocol.thr
    rw [hb]
    omega
  rcases Producer.event_at hpre hX hg hw hen hk0 hiss hσ with ⟨pos, hr, hl, hev, -⟩ | h
  · obtain ⟨tt, p, htt, hp, -, -, rfl, -, hc, -⟩ := Producer.issue_shape hr hl hev
    rw [hdiv] at hc
    have hmb : (tileLoad P L (loadLeader L c) tt p).mbar = (Bar.loadFull (stage tt)).loc L c := by
      rw [tileLoad, loadSpec_mbar, Producer.fullLoc_eq hpre, hdiv]
    obtain rfl : stage tt = s := by
      have := (Bar.loc_inj (hmb.symm.trans hm)).1
      simpa using this
    have hc' : ((X.tr (loadLeader L c)).take i).countP
        (issuesTo ((Bar.loadFull (stage tt)).loc L c)) = 70 * (tt / 3) + p := hc
    have h3 : (stage tt).val = tt % 3 := rfl
    rw [hc', show (70 * (tt / 3) + p) / 70 = tt / 3 by omega,
      show (70 * (tt / 3) + p) % 70 = p by omega, h3,
      show 3 * (tt / 3) + tt % 3 = tt by omega]
    exact ⟨htt, rfl⟩
  · exact absurd h hnl

/-- **`StateIssues` from the startup phase**: it holds when every issue of a load leader that
completes on the state mbarrier is fired inside the startup phase (its machine follows it
there and it has not left the phase). -/
theorem stateIssues_of_startup (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X)
    (hin : ∀ (c i pc al : Nat) (sp : TensorCopy.Spec),
      X.get (loadLeader L c, i) = some ⟨pc, .tensorIssue al sp⟩ →
      sp.mbar = Bar.state.loc L c →
      (∃ st, Frame.stateAt (code L) X (loadLeader L c) i = some (some st)) ∧
        ¬ Startup.Left P L X (loadLeader L c) i) : StateIssues P L X := by
  intro c i pc al sp hiss hm
  obtain ⟨⟨st, hσ⟩, hnl⟩ := hin c i pc al sp hiss hm
  have hg := Frame.lt_of_get hX hiss
  rcases Startup.state_issue_startup hpre hX hg hiss hm hσ with ⟨-, -, hlt⟩ | h
  · rcases Startup.state_issue_spec hpre hX hg hiss hm hσ with ⟨-, hsp⟩ | h
    · exact ⟨hlt, hsp⟩
    · exact absurd h hnl
  · exact absurd h hnl

/-- **`LoadShapes` from the two phases that issue loads**: it holds when every tensor load
issue is fired at a followed state inside the startup phase (the thread has not left it) or
inside the Producer phase (a thread of the load warp that entered the phase at or before the
issue and has not left it). -/
theorem loadShapes_of_phases (hpre : Pre P L mem0)
    (hX : Consistent L kernel Assumptions.all mem0 X)
    (hin : ∀ (g i pc al : Nat) (sp : TensorCopy.Spec),
      X.get (g, i) = some ⟨pc, .tensorIssue al sp⟩ →
      ∃ st, Frame.stateAt (code L) X g i = some (some st) ∧
        (¬ Startup.Left P L X g i ∨
          (warp g = 4 ∧ ∃ k0 ≤ i, Producer.Entered P L X g k0 ∧ ¬ Producer.Left P L X g i))) :
    LoadShapes P L X := by
  rintro ⟨g, i⟩ al sp ⟨pc, hiss⟩
  have hg := Frame.lt_of_get hX hiss
  obtain ⟨st, hσ, hph⟩ := hin g i pc al sp hiss
  rcases hph with hnl | ⟨hw, k0, hk0, hen, hnl⟩
  · rcases Startup.issue_startup hpre hX hg hiss hσ with ⟨j, -, -, rfl, -, -⟩ | h
    · exact .inl ⟨j.val, j.isLt, rfl⟩
    · exact absurd h hnl
  · rcases Producer.event_at hpre hX hg hw hen hk0 hiss hσ with ⟨pos, hr, hl, hev, -⟩ | h
    · obtain ⟨tt, p, htt, hp, -, -, rfl, -⟩ := Producer.issue_shape hr hl hev
      exact .inr ⟨tt, htt, p, hp, rfl⟩
    · exact absurd h hnl

/-! ### The content of the loads -/

/-- **The content of an input stage**: the hypothesis `hsb` of `UnionFacts.stage_read`
(`Proof/Protocol/ReadBack.lean`) for the content
`Values.stageByte P mem0 (c % P.sequences) (c / P.sequences) (3 * u + s)`. -/
theorem stage_content (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hT : TileIssues P L X) (hW : WriteFrame P X) (c : Nat) (s : Fin 3) (u : Nat) :
    ∀ o', o' < 18048 → (o' < 4160 ∨ 4224 ≤ o') → ∃ p < 70, ∃ x y z,
      ∀ i pci al sp, X.get (loadLeader L c, i) = some ⟨pci, .tensorIssue al sp⟩ →
        sp.mbar = (Bar.loadFull s).loc L c →
        ((X.tr (loadLeader L c)).take i).countP (issuesTo ((Bar.loadFull s).loc L c)) =
          70 * u + p →
        TensorCopy.writeLoc sp x y z =
            some ⟨.shared, c, L.sharedBase + (32768 + 18048 * s.val + o')⟩ ∧
          ∀ rec, X.tensor (loadLeader L c, i) = some rec → rec.effects.notified = true →
            TensorCopy.writeByte rec x y z =
                stageByte P mem0 (c % P.sequences) (c / P.sequences) (3 * u + s.val) o' ∧
              (stageByte P mem0 (c % P.sequences) (c / P.sequences) (3 * u + s.val) o').isSome
    := by
  intro o ho hfree
  have hp := pieceOf_lt ho
  refine ⟨Producer.pieceOf o, hp, tileX o, tileY o, tileK o,
    fun i pci al sp hiss hm hcnt => ?_⟩
  have hg := Frame.lt_of_get hX hiss
  obtain ⟨hdiv, hseq, hhead⟩ := leader_block (P := P) hpre c
  obtain ⟨h1, h2⟩ := hT c s i pci al sp hiss hm
  rw [hcnt, show (70 * u + Producer.pieceOf o) / 70 = u by omega] at h1 h2
  rw [show (70 * u + Producer.pieceOf o) % 70 = Producer.pieceOf o by omega] at h2
  subst h2
  obtain ⟨hwl, hcont⟩ := tile_load_content hpre hX hW hg h1 ho hfree
  have hs := s.isLt
  rw [hdiv, show (3 * u + s.val) % 3 = s.val by omega] at hwl
  rw [hseq, hhead] at hcont
  exact ⟨hwl, fun rec hrec hn => hcont _ rec hrec (spec_of_issue hX hiss hrec) hn⟩

/-- **The content of the FP32 state buffer**: the hypothesis `hic` of `UnionFacts.early_read`
(`Proof/Protocol/ReadBack.lean`) for the content `Values.Ends.initBuf P L c`; it is the value
layer's `Values.Ends.InitContent P L X c`. -/
theorem init_content (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hS : StateIssues P L X) (hW : WriteFrame P X) (c : Nat) :
    ∀ o', o' < 65536 → ∃ q < 16, ∃ x y z,
      ∀ i pci al sp, X.get (loadLeader L c, i) = some ⟨pci, .tensorIssue al sp⟩ →
        sp.mbar = Bar.state.loc L c →
        ((X.tr (loadLeader L c)).take i).countP (issuesTo (Bar.state.loc L c)) = q →
        TensorCopy.writeLoc sp x y z = some ⟨.shared, c, L.sharedBase + (32768 + o')⟩ ∧
          ∀ rec, X.tensor (loadLeader L c, i) = some rec → rec.effects.notified = true →
            TensorCopy.writeByte rec x y z = initBuf P L c o' ∧ (initBuf P L c o').isSome := by
  intro o ho
  have hq : stateQ L o < 16 := by
    have := (unswz_spec hpre ho).1
    unfold stateQ
    omega
  refine ⟨stateQ L o, hq, stateX L o, stateY L o, stateK L o,
    fun i pci al sp hiss hm hcnt => ?_⟩
  have hg := Frame.lt_of_get hX hiss
  obtain ⟨hdiv, -, -⟩ := leader_block (P := P) hpre c
  obtain ⟨-, h2⟩ := hS c i pci al sp hiss hm
  rw [hcnt] at h2
  subst h2
  obtain ⟨-, hwl, hcont⟩ := state_load_content hpre hX hW hg ho
  rw [hdiv] at hwl hcont
  exact ⟨hwl, fun rec hrec hn => hcont _ rec hrec (spec_of_issue hX hiss hrec) hn⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Source

end

public section

/-! # The content theorems fit their consumers

`Main.lean: stage_content` and `init_content` are stated in the shape of the hypotheses `hsb`
and `hic` of the read-back theorems of the protocol layer (`Proof/Protocol/ReadBack.lean`). This
file applies those theorems to them, so the fit is checked by the compiler, and it states the
results in the shape the value layer asks for:

* `readBack_stage`: the statement of the field `stage` of `Values.ReadBack`
  (`Proof/Values/Contract.lean`), word for word: a read by a compute thread of bytes of the input
  stage of tile `b`, after `b / 3 + 1` successful polls of the stage's "full" mbarrier, returns
  the bytes `Values.stageByte P mem0 seq head b`.
* `initContent`: `Values.Ends.InitContent P L X c` for every block `c`
  (`Proof/Values/Ends/Contract.lean`): the definition is the conclusion of `init_content`.
* `earlyRead_init`: `Values.Ends.EarlyRead P L X`, by the value layer's own `earlyRead`: a read
  of bytes of the FP32 state buffer with at most five `bar.sync 0` before it returns the bytes
  `Values.Ends.initBuf P L c`.

Their hypotheses are the contracts of the protocol layer (`UnionFacts`, `LifeFacts`,
`LoadFacts`, `StoreFacts`, `StateFacts`, `InitFacts`, `BarFacts`, `NoEvents`, `SyncGuarded`),
the precondition, consistency, and the three hypotheses of this directory (`TileIssues` or
`StateIssues`, and `WriteFrame`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Source
open PTX PTX.PCC
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX.Kernels.FlashKdaFwd.Protocol
open PTX.Kernels.FlashKdaFwd.Proof.Values (stageByte)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {T : Nat → Nat} {O : Owners}

/-- **The field `stage` of `Values.ReadBack`**: a read by a compute thread `g` of bytes at
offset `o` of the input stage of tile `b`, after `b / 3 + 1` successful polls of the stage's
"full" mbarrier and outside the 64-byte hole, returns the bytes the tile's loads wrote. -/
theorem readBack_stage (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hT : TileIssues P L X) (hW : WriteFrame P X) (U : UnionFacts L X T O)
    (hF : LifeFacts L X T) (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X)
    (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents kernel X)
    (hg : SyncGuarded L kernel X) :
    ∀ g k pc a bs b o, g < L.threads → g % L.block < 128 →
      X.get (g, k) = some ⟨pc, .rd a bs⟩ →
      okPolls (Values.fullBar L g b) ((X.tr g).take k) = b / 3 + 1 →
      a.loc = ⟨.shared, g / L.block, P.sharedBase + (32768 + 18048 * (b % 3) + o)⟩ →
      (o + a.size ≤ 4160 ∨ (4224 ≤ o ∧ o + a.size ≤ 18048)) →
      bs = (List.range a.size).map fun i =>
        stageByte P mem0 (Values.seqOf P L g) (Values.headOf P L g) b (o + i) := by
  intro g k pc a bs b o hgl hga hrd hpolls hloc hfree
  have hb := hpre.block
  have hc : g / L.block < L.grid := by
    rw [block_div hpre, hpre.grid]
    exact cta_lt hpre hgl
  have hthr : computeThread L (g / L.block) ⟨g % L.block, hga⟩ = g := by
    unfold computeThread thr
    exact Nat.div_add_mod' g L.block
  have hrd' : X.get (computeThread L (g / L.block) ⟨g % L.block, hga⟩, k) =
      some ⟨pc, .rd a bs⟩ := by rw [hthr]; exact hrd
  have e : 3 * (b / 3) + b % 3 = b := by omega
  have h := U.stage_read hF hLd hSt hS hI hB hN hX hb hg hc hrd'
    ⟨b % 3, Nat.mod_lt _ (by decide)⟩ (b / 3) o _ (by rw [hthr]; exact hpolls)
    (by rw [hloc, hpre.sharedBase]) hfree
    (stage_content hpre hX hT hW (g / L.block) ⟨b % 3, Nat.mod_lt _ (by decide)⟩ (b / 3))
  simpa only [e, Values.seqOf, Values.headOf] using h

/-- **`Values.Ends.InitContent`** for every block: the content of the sixteen loads of the
initial state, in the value layer's own definition. -/
theorem initContent (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hSI : StateIssues P L X) (hW : WriteFrame P X) : ∀ c, Values.Ends.InitContent P L X c :=
  fun c => init_content hpre hX hSI hW c

/-- **`Values.Ends.EarlyRead P L X`**: a read, with at most five `bar.sync 0` before it, of
bytes at offset `o` of the FP32 state buffer of the reading thread's block returns the bytes
the sixteen loads of the initial state wrote (`Values.Ends.earlyRead` on `initContent`). -/
theorem earlyRead_init (hpre : Pre P L mem0) (hX : Consistent L kernel Assumptions.all mem0 X)
    (hSI : StateIssues P L X) (hW : WriteFrame P X) (U : UnionFacts L X T O)
    (hF : LifeFacts L X T) (hLd : LoadFacts L X) (hSt : StoreFacts L X) (hS : StateFacts L X)
    (hI : InitFacts L X) (hB : BarFacts L X T) (hN : NoEvents kernel X)
    (hg : SyncGuarded L kernel X) : Values.Ends.EarlyRead P L X :=
  Values.Ends.earlyRead U hF hLd hSt hS hI hB hN hX hpre.block hg (initContent hpre hX hSI hW)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Source

end

end
