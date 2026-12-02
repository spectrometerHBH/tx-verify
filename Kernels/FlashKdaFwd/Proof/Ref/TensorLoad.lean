-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
import Kernels.FlashKdaFwd.Proof.Ref.TensorParamNames
import Kernels.FlashKdaFwd.Proof.Ref.ParamNamesObjects
import Kernels.FlashKdaFwd.Proof.Ref.ParamNamesLaunch
public import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Lemmas.V5.Core.Values
public import Lemmas.Hw.Tensor.BoxWrite
public import Lemmas.Hw.Tensor.BoxRead
public import Kernels.FlashKdaFwd.Proof.Ref.Startup_Inv
public import Kernels.FlashKdaFwd.Proof.Protocol.Layout
import Kernels.FlashKdaFwd.Proof.Ref.InstructionLookup
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Kernels.FlashKdaFwd.Proof.Cert.Shard7
public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions
public import Kernels.FlashKdaFwd.Proof.Ref.ProducerTransitions
public import Kernels.FlashKdaFwd.Proof.Ref.ComputeTransitions
import Kernels.FlashKdaFwd.Proof.Ref.TransitionEquationsV5

/-! # Tensor issue shapes and producer phase steps -/

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32)

section

public section

/-! # A tensor load of the kernel, in closed form

Every tensor load of the kernel (16 of the initial state in the startup phase, 70 per tile in
the Producer phase) is one instruction form:

    cp.async.bulk.tensor.{1d,2d,3d}.shared::cluster.global.mbarrier::complete_tx::bytes
        .L2::cache_hint [dst], [map, {coordinates}], [mbar], policy

with a 32-bit register `dst` for the shared destination, a register `map` that holds the generic
address of a by-value parameter object (the destination of a `cvta.param.u64`; the thread machine
gives such a register the kind `gparamPtr i`, whose value is `.ptr 64 true (.param (paramName i))
0`), one 32-bit register per coordinate, a 32-bit register `mbar` for the completion mbarrier and
a 64-bit register for the cache policy.

This file states once what such an instruction does when its registers hold given numbers:

* `preMap P i`: the tensor map that the precondition gives parameter object `i` (its rank minus
  one and its descriptor, `Data/TensorMaps.lean`), with `pre_object`, `pre_map`,
  `preMap_valid`;
* `loadSpec P c i vs dst mb`: the copy of a load through map `i` at the coordinates `vs`, to
  byte `dst` of the shared window of block `c`, completing on the mbarrier at byte `mb` of that
  window;
* `reg_g`: the value of the map register at a concrete state of the thread machine;
* **`tensorLoad_event`**: the event of the instruction is exactly `.tensorIssue (P.objectBase i)
  (loadSpec …)`. In particular it is not undefined behaviour: the conclusion is an equation, and
  the lemma needs no hypothesis "the event is not undefined behaviour". Its premises are the
  register values, the alignment of the destination (128 bytes), of the mbarrier (8 bytes) and
  of the box (the first coordinate times the element size is a multiple of 16), coordinates
  below `2 ^ 31`, and the name equation `paramName i = param (objName i)` of the map's object
  (`Ref/ParamBridge.lean` and `Thread/ParamBridge.lean` prove these; each is a heavy kernel
  evaluation, so they are hypotheses here and this file stays cheap to import);
* what every user needs of the copy: its byte count (`preMap_bytes`: 256, 64, 512 or 4096 by
  map), its fill (`preMap_fill`: zero), its element format (`preMap_format`), its allocation
  class (`preMap_class`), its swizzle (`preMap_swizzle`: none, except the two state maps), and
  its **destination footprint** (`writeLoc_range`: every byte it writes is in
  `[dst, dst + bytes)` of the shared window of block `c`);
* the **source side**: the tensor coordinates of a slot of a box with unit traversal
  (`coord1`, `coord2`, `coord3`: the origin plus the column, and for rank 3 plus the row), and
  that a box that lies inside its tensor selects no element outside it (`noOob2`, `noOob3`).

Words: a *slot* `(x, y, k)` of a copy is byte `k` of the element in column `x` (the innermost
dimension) of row `y` of its box. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Recurrence TensorDescriptor

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}

/-! ### The tensor maps of the launch -/

/-- The index of parameter object `i` as the specification writes it. -/
@[expose]
def objName (i : Fin 11) : String :=
  match i with
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5"
  | 6 => "6" | 7 => "7" | 8 => "8" | 9 => "9" | 10 => "10"

/-- **The tensor map of parameter object `i`** under the precondition: its rank minus one and
its descriptor. -/
@[expose]
def preMap (P : Params) (i : Fin 11) : (outer : Nat) × Descriptor outer :=
  match i with
  | 0 => ⟨2, mapV P.valuesBase P.heads P.total (P.allocation 0)⟩
  | 1 => ⟨0, mapBeta P.logitsBase P.heads P.total (P.allocation 1)⟩
  | 2 => ⟨2, mapKDecayed P.workspaceBase P.heads P.totalTiles (P.allocation 2)⟩
  | 3 => ⟨2, mapQDecayed P.workspaceBase P.heads P.totalTiles (P.allocation 3)⟩
  | 4 => ⟨2, mapKRestored P.workspaceBase P.heads P.totalTiles (P.allocation 4)⟩
  | 5 => ⟨1, mapGTotal P.workspaceBase P.heads P.totalTiles (P.allocation 5)⟩
  | 6 => ⟨2, mapInv P.workspaceBase P.heads P.totalTiles (P.allocation 6)⟩
  | 7 => ⟨2, mapMqk P.workspaceBase P.heads P.totalTiles (P.allocation 7)⟩
  | 8 => ⟨2, mapInitialState P.initialBase P.sequences P.heads (P.allocation 8)⟩
  | 9 => ⟨2, mapFinalState P.finalBase P.sequences P.heads (P.allocation 9)⟩
  | 10 => ⟨2, mapOut P.outputBase P.heads P.total (P.allocation 10)⟩

/-- The launch binds parameter object `i` at `P.objectBase i`. -/
theorem pre_object (hpre : Pre P L mem0) (i : Fin 11) :
    L.paramObjects (param (objName i)) = some (mapObject (objName i), P.objectBase i) := by
  fin_cases i
  · exact hpre.object0
  · exact hpre.object1
  · exact hpre.object2
  · exact hpre.object3
  · exact hpre.object4
  · exact hpre.object5
  · exact hpre.object6
  · exact hpre.object7
  · exact hpre.object8
  · exact hpre.object9
  · exact hpre.object10

/-- The launch publishes the tensor map of object `i` at the object's address. -/
theorem pre_map (hpre : Pre P L mem0) (i : Fin 11) :
    L.tensorMaps (P.objectBase i) = some (preMap P i) := by
  fin_cases i
  · exact hpre.map0
  · exact hpre.map1
  · exact hpre.map2
  · exact hpre.map3
  · exact hpre.map4
  · exact hpre.map5
  · exact hpre.map6
  · exact hpre.map7
  · exact hpre.map8
  · exact hpre.map9
  · exact hpre.map10

/-- The eleven maps satisfy the limits of the host interface. -/
theorem preMap_valid (hpre : Pre P L mem0) (i : Fin 11) : Valid (preMap P i).2 := by
  fin_cases i
  · exact hpre.mapVValid
  · exact hpre.mapBetaValid
  · exact hpre.mapKDecayedValid
  · exact hpre.mapQDecayedValid
  · exact hpre.mapKRestoredValid
  · exact hpre.mapGTotalValid
  · exact hpre.mapInvValid
  · exact hpre.mapMqkValid
  · exact hpre.mapInitialStateValid
  · exact hpre.mapFinalStateValid
  · exact hpre.mapOutValid

/-- The bytes one copy through map `i` moves: 8 elements of 16 rows of a bf16 array (256), the
32 gate logits of a box of `beta` (64), the 128 FP32 entries of `g_total` (512), 8 columns of
the 128 rows of an FP32 state plane (4096). -/
@[expose]
def mapBytes (i : Fin 11) : Nat :=
  match i with
  | 1 => 64
  | 5 => 512
  | 8 | 9 => 4096
  | _ => 256

/-- A map's fields that do not depend on the launch. -/
theorem preMap_fill (P : Params) (i : Fin 11) : (preMap P i).2.fill = .zero := by
  fin_cases i <;> rfl

theorem preMap_format (P : Params) (i : Fin 11) :
    (preMap P i).2.format = if i = 5 ∨ i = 8 ∨ i = 9 then .f32 else .bf16 := by
  fin_cases i <;> rfl

theorem preMap_format_ne (P : Params) (i : Fin 11) : (preMap P i).2.format ≠ .f64 := by
  fin_cases i <;> (intro h; cases h)

theorem preMap_class (P : Params) (i : Fin 11) :
    (preMap P i).2.allocationClass = P.allocation i := by
  fin_cases i <;> rfl

theorem preMap_bytes (P : Params) (i : Fin 11) :
    TensorTransfer.bytes (preMap P i).2 = mapBytes i := by
  fin_cases i <;>
    simp [preMap, mapBytes, TensorTransfer.bytes, TensorTile.count, TensorTile.rows,
      TensorTile.rowsOf, TensorTile.step, mapV, mapBeta, mapKDecayed, mapQDecayed, mapKRestored,
      mapGTotal, mapInv, mapMqk, mapInitialState, mapFinalState, mapOut, tokenMap, logitMap,
      tileRowsMap, totalDecayMap, tileSquareMap, stateMap, Format.bytes]

/-! ### The copy of a load -/

/-- **The copy of a tensor load** through map `i` at the coordinates `vs`, to byte `dst` of the
shared window of block `c`, completing on the mbarrier at byte `mb` of that window: a tile
copy (no row coordinates) through cluster addresses of CTA group one. -/
@[expose]
def loadSpec (P : Params) (c : Nat) (i : Fin 11) (vs : List Nat) (dst mb : Nat) :
    TensorCopy.Spec :=
  ⟨⟨(preMap P i).1, (preMap P i).2, fun axis => ((vs.getD axis.val 0 : Nat) : Int),
    ⟨.shared, c, dst⟩, none⟩, ⟨.shared, c, mb⟩, true, .one⟩

@[simp] theorem loadSpec_mbar (P : Params) (c : Nat) (i : Fin 11) (vs : List Nat) (dst mb : Nat) :
    (loadSpec P c i vs dst mb).mbar = ⟨.shared, c, mb⟩ := rfl

@[simp] theorem loadSpec_dst (P : Params) (c : Nat) (i : Fin 11) (vs : List Nat) (dst mb : Nat) :
    (loadSpec P c i vs dst mb).sharedBase = ⟨.shared, c, dst⟩ := rfl

theorem loadSpec_bytes (P : Params) (c : Nat) (i : Fin 11) (vs : List Nat) (dst mb : Nat) :
    TensorTransfer.bytes (loadSpec P c i vs dst mb).descriptor = mapBytes i :=
  preMap_bytes P i

theorem loadSpec_fill (P : Params) (c : Nat) (i : Fin 11) (vs : List Nat) (dst mb : Nat) :
    (loadSpec P c i vs dst mb).descriptor.fill = .zero ∧
      (loadSpec P c i vs dst mb).descriptor.format ≠ .f64 :=
  ⟨preMap_fill P i, preMap_format_ne P i⟩

theorem preMap_swizzle (P : Params) (i : Fin 11) :
    (preMap P i).2.swizzle = if i = 8 ∨ i = 9 then .b32 else .none := by
  fin_cases i <;> rfl

/-! ### The destination footprint -/

/-- A byte of a tile whose offset before swizzling is below `n` lies in the first `n` bytes of
the tile, when the tile has no swizzle or `n` is a whole number of 128-byte rows (the swizzle
permutes bytes inside a 128-byte row). -/
theorem sharedByte_range {outer : Nat} (b : TensorTile.Box (outer + 1)) (eb : Nat)
    (mode : TensorSwizzle.Mode) (base x y k n : Nat)
    (hlin : TensorTile.linearByte b eb mode x y k < n) (hn : mode = .none ∨ n % 128 = 0) :
    base ≤ TensorTile.sharedByte b eb mode base x y k ∧
      TensorTile.sharedByte b eb mode base x y k < base + n := by
  unfold TensorTile.sharedByte
  rcases hn with rfl | hn
  · rw [TensorSwizzle.offset_none]
    omega
  · have h := TensorSwizzle.offset_row mode base (TensorTile.linearByte b eb mode x y k)
    omega

/-- **The destination footprint of a load**: every byte it writes is one of the
`mapBytes i` bytes from `dst` on in the shared window of block `c`. -/
theorem writeLoc_range {c : Nat} {i : Fin 11} {vs : List Nat} {dst mb x y k : Nat} {l : Loc}
    (h : TensorCopy.writeLoc (loadSpec P c i vs dst mb) x y k = some l) :
    l.space = .shared ∧ l.cta = c ∧ dst ≤ l.addr ∧ l.addr < dst + mapBytes i := by
  obtain ⟨hx, hy, hk⟩ := TensorCopy.writeLoc_bounds h
  unfold TensorCopy.writeLoc TensorTransfer.slotAt at h
  rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left hk, Option.map_some] at h
  obtain rfl := Option.some.inj h
  refine ⟨rfl, rfl, ?_⟩
  refine sharedByte_range _ _ _ dst x y k (mapBytes i) ?_ ?_
  · revert hx hy hk
    fin_cases i <;>
      simp [loadSpec, preMap, mapBytes, TensorTile.linearByte, TensorTile.rowBytes,
        TensorTile.swizzleWidth, TensorTile.count, TensorTile.rows, TensorTile.rowsOf,
        TensorTile.step, mapV, mapBeta, mapKDecayed, mapQDecayed, mapKRestored, mapGTotal, mapInv,
        mapMqk, mapInitialState, mapFinalState, mapOut, tokenMap, logitMap, tileRowsMap,
        totalDecayMap, tileSquareMap, stateMap, Format.bytes] <;> omega
  · fin_cases i <;> simp [loadSpec, preMap_swizzle, mapBytes]

/-! ### The source: coordinates of a slot, and boxes inside their tensor -/

/-- The coordinates of a slot of a rank-3 box with unit traversal and one plane. -/
theorem coord3 {d : Descriptor 2} (ht : ∀ a, d.box.traversal a = 1) (h2 : d.box.size 2 = 1)
    (origin : Fin 3 → Int) (slot : TensorTransfer.Slot d) :
    TensorTransfer.coord d origin none slot 0 = origin 0 + slot.1.val ∧
    TensorTransfer.coord d origin none slot 1 = origin 1 + slot.2.1.val ∧
    TensorTransfer.coord d origin none slot 2 = origin 2 := by
  have hc1 : TensorTile.count d.box 1 = d.box.size 1 := by
    simp [TensorTile.count, TensorTile.step, ht]
  have hc2 : TensorTile.count d.box 2 = 1 := by
    simp [TensorTile.count, TensorTile.step, ht, h2]
  have hrows : TensorTile.rows d.box = d.box.size 1 := by
    show TensorTile.count d.box 1 * TensorTile.count d.box 2 = _
    rw [hc1, hc2, Nat.mul_one]
  have hy : slot.2.1.val < d.box.size 1 := lt_of_lt_of_eq slot.2.1.isLt hrows
  refine ⟨?_, ?_, ?_⟩
  · simp [TensorTransfer.coord, TensorTile.coord, TensorTransfer.index, TensorTile.indexOf,
      TensorTile.step]
  · have : slot.2.1.val % TensorTile.count d.box 1 = slot.2.1.val := by
      rw [hc1]; exact Nat.mod_eq_of_lt hy
    simp [TensorTransfer.coord, TensorTile.coord, TensorTransfer.index, TensorTile.indexOf,
      TensorTile.unflatten, TensorTile.step, ht, this]
    rfl
  · have : slot.2.1.val / TensorTile.count d.box 1 = 0 := by
      rw [hc1]; exact Nat.div_eq_of_lt hy
    simp [TensorTransfer.coord, TensorTile.coord, TensorTransfer.index, TensorTile.indexOf,
      TensorTile.unflatten, TensorTile.step, ht, this]
    rfl

/-- The coordinates of a slot of a rank-2 box with unit traversal and one row. -/
theorem coord2 {d : Descriptor 1} (ht : ∀ a, d.box.traversal a = 1) (h1 : d.box.size 1 = 1)
    (origin : Fin 2 → Int) (slot : TensorTransfer.Slot d) :
    TensorTransfer.coord d origin none slot 0 = origin 0 + slot.1.val ∧
    TensorTransfer.coord d origin none slot 1 = origin 1 := by
  have hrows : TensorTile.rows d.box = 1 := by
    show TensorTile.count d.box 1 = _
    simp [TensorTile.count, TensorTile.step, ht, h1]
  have hy : slot.2.1.val = 0 := by
    have := lt_of_lt_of_eq slot.2.1.isLt hrows
    omega
  refine ⟨?_, ?_⟩
  · simp [TensorTransfer.coord, TensorTile.coord, TensorTransfer.index, TensorTile.indexOf,
      TensorTile.step]
  · simp [TensorTransfer.coord, TensorTile.coord, TensorTransfer.index, TensorTile.indexOf,
      TensorTile.unflatten, TensorTile.step, ht, hy]
    rfl

/-- The coordinate of a slot of a rank-1 box. -/
theorem coord1 {d : Descriptor 0} (origin : Fin 1 → Int) (slot : TensorTransfer.Slot d) :
    TensorTransfer.coord d origin none slot 0 = origin 0 + slot.1.val := by
  simp [TensorTransfer.coord, TensorTile.coord, TensorTransfer.index, TensorTile.indexOf,
    TensorTile.step]

/-- The columns of a box: its innermost size. -/
theorem count0 {outer : Nat} (d : Descriptor outer) : TensorTile.count d.box 0 = d.box.size 0 := by
  simp [TensorTile.count, TensorTile.step]

/-- The rows of a rank-3 box with unit traversal and one plane: its middle size. -/
theorem rows3 {d : Descriptor 2} (ht : ∀ a, d.box.traversal a = 1) (h2 : d.box.size 2 = 1) :
    TensorTile.rows d.box = d.box.size 1 := by
  have hc1 : TensorTile.count d.box 1 = d.box.size 1 := by
    simp [TensorTile.count, TensorTile.step, ht]
  have hc2 : TensorTile.count d.box 2 = 1 := by
    simp [TensorTile.count, TensorTile.step, ht, h2]
  show TensorTile.count d.box 1 * TensorTile.count d.box 2 = _
  rw [hc1, hc2, Nat.mul_one]

/-- **A rank-3 box inside its tensor selects no element outside it.** -/
theorem noOob3 {d : Descriptor 2} (ht : ∀ a, d.box.traversal a = 1) (h2 : d.box.size 2 = 1)
    {origin : Fin 3 → Int} {v0 v1 v2 : Nat} (ho0 : origin 0 = v0) (ho1 : origin 1 = v1)
    (ho2 : origin 2 = v2) (h0 : v0 + d.box.size 0 ≤ d.extent 0)
    (h1 : v1 + d.box.size 1 ≤ d.extent 1) (h2' : v2 < d.extent 2) :
    ¬ TensorHasOob d origin none := by
  rintro ⟨slot, hs⟩
  apply hs
  obtain ⟨c0, c1, c2⟩ := coord3 ht h2 origin slot
  have hx : slot.1.val < d.box.size 0 := lt_of_lt_of_eq slot.1.isLt (count0 d)
  have hy : slot.2.1.val < d.box.size 1 := lt_of_lt_of_eq slot.2.1.isLt (rows3 ht h2)
  intro axis
  fin_cases axis
  · show 0 ≤ TensorTransfer.coord d origin none slot 0 ∧
      TensorTransfer.coord d origin none slot 0 < ((d.extent 0 : Nat) : Int)
    rw [c0, ho0]
    omega
  · show 0 ≤ TensorTransfer.coord d origin none slot 1 ∧
      TensorTransfer.coord d origin none slot 1 < ((d.extent 1 : Nat) : Int)
    rw [c1, ho1]
    omega
  · show 0 ≤ TensorTransfer.coord d origin none slot 2 ∧
      TensorTransfer.coord d origin none slot 2 < ((d.extent 2 : Nat) : Int)
    rw [c2, ho2]
    omega

/-- **A rank-2 box inside its tensor selects no element outside it.** -/
theorem noOob2 {d : Descriptor 1} (ht : ∀ a, d.box.traversal a = 1) (h1 : d.box.size 1 = 1)
    {origin : Fin 2 → Int} {v0 v1 : Nat} (ho0 : origin 0 = v0) (ho1 : origin 1 = v1)
    (h0 : v0 + d.box.size 0 ≤ d.extent 0) (h1' : v1 < d.extent 1) :
    ¬ TensorHasOob d origin none := by
  rintro ⟨slot, hs⟩
  apply hs
  obtain ⟨c0, c1⟩ := coord2 ht h1 origin slot
  have hx : slot.1.val < d.box.size 0 := lt_of_lt_of_eq slot.1.isLt (count0 d)
  intro axis
  fin_cases axis
  · show 0 ≤ TensorTransfer.coord d origin none slot 0 ∧
      TensorTransfer.coord d origin none slot 0 < ((d.extent 0 : Nat) : Int)
    rw [c0, ho0]
    omega
  · show 0 ≤ TensorTransfer.coord d origin none slot 1 ∧
      TensorTransfer.coord d origin none slot 1 < ((d.extent 1 : Nat) : Int)
    rw [c1, ho1]
    omega

/-! ### The operands -/

/-- A register of kind `gparamPtr i` (the destination of a `cvta.param.u64` of parameter
object `i`) that is live at a state's site holds the generic address of the object. -/
theorem reg_g {d : D} (hat : (code L g).AtD d t) {r : Nat} (hr : r ∈ Ref.live d.site.pc)
    {i : Nat} (hk : kind r = .gparamPtr i) :
    t.regs r = some (.ptr 64 true (.param (paramName i)) 0) := by
  have h := liveReg hat hr
  rw [h]
  simp only [valueOf, hk]

/-- The map operand: a register that holds the generic address of parameter object `i`
resolves to the object's address. -/
theorem mapAddress (hpre : Pre P L mem0) {i : Fin 11}
    (hname : paramName i.val = param (objName i)) {rm : Nat}
    (hr : t.regs rm = some (.ptr 64 true (.param (paramName i.val)) 0)) :
    tensorMapAddress L g t (.reg rm) = .ok (P.objectBase i) := by
  have ho := pre_object hpre i
  have ha := hpre.objectAlign i
  have hr' := hpre.objectRange i
  rw [← hname] at ho
  have hb : (mapObject (objName i)).bytes = 256 := by simp [mapObject, ParamObjectDecl.bytes]
  have hal : (mapObject (objName i)).alignment = 128 := rfl
  have hn : (mapObject (objName i)).name = paramName i.val := hname.symm
  simp only [tensorMapAddress, readValue, readReg, hr, bind, Except.bind, pure, Except.pure, ho,
    hb, hal, hn, ha, and_self, ↓reduceIte, show (128 : Nat) ≤ 256 by decide,
    show (0 : Nat) < 128 by decide, show P.objectBase i + 256 ≤ 2 ^ 64 from hr']

/-- A shared address held in a 32-bit register, read as a cluster address: the byte of the
thread's own block. -/
theorem sharedDst {r a : Nat} (hr : t.regs r = some (b32 a)) (ha : a < 2 ^ 32) :
    sharedEffAddr L g t true r 0 = .ok ⟨.shared, g / L.block, a⟩ := by
  have hv : (truncBits 32 (truncBits 32 (BitVec.ofNat 64 a) + BitVec.ofInt 64 0)).toNat = a := by
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.ofInt_ofNat, BitVec.add_zero]
    omega
  simp only [sharedEffAddr, readReg, hr, b32, readBits, bind, Except.bind, pure, Except.pure, hv]

/-- The coordinate registers hold the coordinates. -/
theorem coords_read {rs vs : List Nat}
    (h : List.Forall₂ (fun r v => t.regs r = some (b32 v) ∧ v < 2 ^ 31) rs vs) :
    (rs.map Opnd.reg).mapM (readBits L g t 32) = .ok (vs.map (BitVec.ofNat 64)) := by
  induction h with
  | nil => rfl
  | cons hrv _ ih =>
    simp only [List.map_cons, List.mapM_cons, V5.Core.readBits_b32 hrv.1 (by omega), ih, bind,
      Except.bind, pure, Except.pure]

/-- The origin the model records for coordinates below `2 ^ 31`: the coordinates. -/
theorem coords_origin {rs vs : List Nat}
    (h : List.Forall₂ (fun r v => t.regs r = some (b32 v) ∧ v < 2 ^ 31) rs vs) (k : Nat) :
    (BitVec.ofNat 32 ((vs.map (BitVec.ofNat 64)).getD k 0).toNat).toInt =
      ((vs.getD k 0 : Nat) : Int) := by
  have key : ∀ x : Nat, x < 2 ^ 31 → (BitVec.ofNat 32 (BitVec.ofNat 64 x).toNat).toInt = x := by
    intro x hx
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact V5.Core.toInt_ofNat_lt32 hx
  induction h generalizing k with
  | nil => simp [List.getD]
  | cons hrv _ ih =>
    cases k with
    | zero => simpa [List.getD] using key _ hrv.2
    | succ k => simpa [List.getD] using ih k

/-- A copy to and an mbarrier of the issuer's own block are routed correctly. -/
theorem ownRoute (hpre : Pre P L mem0) (hg : g < L.threads) (a m : Nat) :
    TensorRoute L (g / L.block) true .one ⟨.shared, g / L.block, a⟩ ⟨.shared, g / L.block, m⟩ := by
  have hc : g / L.block < L.grid := by
    rw [block_div hpre, hpre.grid]
    exact cta_lt hpre hg
  have hin : CtaInCluster L (g / L.block) (g / L.block) := ⟨hc, hc, rfl⟩
  refine ⟨hpre.launchValid.1, rfl, rfl, hin, hin, fun h => ?_,
    (sameCtaGroup_iff L .one _ _).2 ⟨hin, rfl⟩⟩
  cases h

/-! ### The event -/

/-- **A tensor load of the kernel fires exactly its issue event**: the copy `loadSpec` through
the map of parameter object `i`, from the values of its registers. `rs` are the coordinate
registers and `vs` their values; `a` and `m` are the shared addresses in the destination and the
mbarrier register. -/
theorem tensorLoad_event (hpre : Pre P L mem0) (hg : g < L.threads) {i : Fin 11}
    (hname : paramName i.val = param (objName i)) {pc dst rm mb pol a m : Nat}
    {rs vs : List Nat} {x : BitVec 64} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor true false dst 0 (.reg rm) (rs.map Opnd.reg) mb 0 none .tile (some (.reg pol))))
      e o)
    (hrm : t.regs rm = some (.ptr 64 true (.param (paramName i.val)) 0))
    (hdst : t.regs dst = some (b32 a)) (ha : a < 2 ^ 32) (ha128 : a % 128 = 0)
    (hmb : t.regs mb = some (b32 m)) (hm : m < 2 ^ 32) (hm8 : m % 8 = 0)
    (hpol : t.regs pol = some (.bits 64 x))
    (hcs : List.Forall₂ (fun r v => t.regs r = some (b32 v) ∧ v < 2 ^ 31) rs vs)
    (hlen : rs.length = (preMap P i).1 + 1)
    (hbox : vs.getD 0 0 * (preMap P i).2.format.bytes % 16 = 0) :
    e = ⟨pc, .tensorIssue (P.objectBase i) (loadSpec P (g / L.block) i vs a m)⟩ ∧
      o = some (next t) := by
  have hobj := hpre.objectAlign i
  have hpolicy : cachePolicyRead L g t (some (.reg pol)) = .ok () := by
    simp only [cachePolicyRead, readBits, readReg, hpol, bind, Except.bind, pure, Except.pure]
  have hmap : tensorMap L g t (.reg rm) (rs.map Opnd.reg) .tile =
      .ok (P.objectBase i, ⟨(preMap P i).1, (preMap P i).2⟩) := by
    simp only [tensorMap, mapAddress hpre hname hrm, bind, Except.bind, pure, Except.pure,
      pre_map hpre i, List.length_map, hlen, TensorMode.coordinates, preMap_valid hpre i,
      show P.objectBase i % 64 = 0 by omega, ↓reduceIte, true_or]
  have horigin : (fun axis : Fin ((preMap P i).1 + 1) =>
      (BitVec.ofNat 32 ((vs.map (BitVec.ofNat 64)).getD axis.val 0).toNat).toInt) =
      fun axis => ((vs.getD axis.val 0 : Nat) : Int) :=
    funext fun axis => coords_origin hcs axis.val
  have hbox' : requireBoxAligned (preMap P i).2
      (fun axis => ((vs.getD axis.val 0 : Nat) : Int)) = .ok () := by
    refine (requireBoxAligned_eq_ok _ _).2 ?_
    show ((vs.getD 0 0 : Nat) : Int) * ((preMap P i).2.format.bytes : Int) % 16 = 0
    exact_mod_cast hbox
  have hcopy : tensorLoadCopy L g t true false dst 0 (.reg rm) (rs.map Opnd.reg) mb 0 .tile =
      .ok (P.objectBase i, loadSpec P (g / L.block) i vs a m) := by
    simp only [tensorLoadCopy, bind, Except.bind, pure, Except.pure, hmap, sharedDst hdst ha,
      mbarClusterLoc_b32 hmb hm hm8, coords_read hcs, hbox', ha128, TensorMode.transfer,
      TensorMode.rowCoordinates, ↓reduceIte, horigin, Bool.false_eq_true, loadSpec]
  have htm : eventTmpl Assumptions.all L g t
      (.cpTensor true false dst 0 (.reg rm) (rs.map Opnd.reg) mb 0 none .tile (some (.reg pol))) =
      .tensorIssue (P.objectBase i) (loadSpec P (g / L.block) i vs a m) (next t) := by
    have hr := ownRoute hpre hg a m
    simp only [eventTmpl, tensorTmpl, hpolicy, hcopy, ofExec, bind, Except.bind, pure,
      Except.pure]
    rw [ite_eq_left (by simpa [loadSpec] using hr)]
  rw [htm] at hf
  exact hf

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32)

section

public section

/-! # The Producer phase of the reference layer: entry, exit and ledger (statements)

The Producer phase is the stretch of the program from instruction 1403 to 2105: the tile loop
of the *load leader*. Only the threads of the load warp (thread index 128 to 159 in the block)
enter it, and only its lane 0 (thread 128, the load leader) makes events there. Its boundary
with the other phases:

* **entry**: the state at the site `bar_5` (instruction 1402, a `bar.sync 0` that every thread
  executes), *before* the barrier's event (`Entry`, `ledEntry`). The phases before it (startup,
  conversion, carry load) prove it; the registers are the ones live at `bar_5` for a thread of
  the load warp, in the closed forms of the
  startup phase's exit (`Startup.Exit`): `entry_of_startup` derives the entry condition from
  those facts.
* **exit**: the state at the site `bar_7` (instruction 3113, the first `bar.sync 0` of the
  epilogue), before its event (`Exit`, `ledExit`), for every thread of the load warp. The 31
  lanes other than lane 0 go there directly from `bar_5`.

**The ledger** (`Led`) counts the events a thread has made, by class. Five classes are the
startup phase's (`bar.sync 0`, `mbarrier.init`, arrivals, tensor load issues, successful polls,
on any mbarrier). Nine more count per mbarrier of the load pipeline, because the contracts of
the protocol layer (`Proof/Protocol/LoadRing.lean`) are stated per mbarrier: for each input stage
`s < 3`, the successful polls of its "empty" mbarrier `Bar.loadEmpty s`, the arrivals on its
"full" mbarrier `Bar.loadFull s`, and the tensor loads that complete on `Bar.loadFull s`.
`ledOf L c es` is the ledger of the events `es` of a thread of block `c`.

`ledAt a b n` is the ledger of the load leader when it has polled successfully for `a` tiles,
arrived for `b` tiles and issued `n` tile loads (tile `t` uses stage `t % 3`; the 70 loads of a
tile are issued in order, so `n = 70 * tile + position`). Every ledger of the phase is of this
form.

Abbreviations: `T` is the number of tiles of the sequence of the thread's block (`tilesOf`),
`W n` the 64-bit word of the number `n`. A register is named by its id in the generated thread
machine; the comments give its name in the PTX. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Protocol (Bar)

noncomputable section

/-- The number of tiles of the sequence that the block of thread `g` works on. -/
abbrev tilesOf (P : Params) (g : Nat) : Nat := tiles (P.length (seqOf P g))

/-! ### The entry -/

/-- **The entry condition of the Producer phase**, for a thread of the load warp: the state is
at `bar_5` (instruction 1402) and holds the thread index (`%r1`), the four role flags that are
live there (`%p85`, `%p86`, `%p87` are false in the load warp; `%p88` says "this lane is not the
elected one", and the elected lane is lane 0), the results of the scan of the offsets array
(`%r8`: the sequence's number of tokens, `%r9`: its number of tiles, `%r1793`: its first tile,
`%rd2`: its first token) and the flag of the election at instruction 312 (`%r180`: 1 in
lane 0). -/
structure Entry (P : Params) (g : Nat) (d : D) : Prop where
  site : d.site = .bar 5
  tid : d.w 307 = W (tid g)
  p85 : d.p 85 = false
  p86 : d.p 86 = false
  p87 : d.p 87 = false
  p88 : d.p 88 = decide (lane g ≠ 0)
  scan : Startup.Scan P g d
  elected : d.w 486 = W (if lane g = 0 then 1 else 0)

/-- The entry condition follows from the facts of the startup phase's exit (`Startup.Exit`)
about the registers that are live at `bar_5`, for a thread of the load warp. -/
theorem entry_of_startup {P : Params} {g : Nat} {d : D} (hw : warp g = 4)
    (hsite : d.site = .bar 5) (htid : d.w 307 = W (tid g)) (hf : Startup.Flags g d.p)
    (hs : Startup.Scan P g d) (he : d.w 486 = W (if lane g = 0 then 1 else 0)) :
    Entry P g d := by
  have h := (warp_eq4_iff g).mp hw
  simp only [Startup.Flags, Startup.flagsOf, Startup.roleFlags, show ¬ tid g < 128 by omega,
    h.2, ↓reduceIte, Prod.mk.injEq] at hf
  exact ⟨hsite, htid, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2, hs, he⟩

/-! ### The exit -/

/-- **The exit condition of the Producer phase**, for a thread of the load warp: the state is
at `bar_7` (instruction 3113) and holds the election flag (`%r180`), the thread index
(`%r1736`, read again at instruction 3111) and the flag "the thread index is above 127"
(`%p77`): the registers live at `bar_7` for a thread of the load warp. -/
structure Exit (P : Params) (g : Nat) (d : D) : Prop where
  site : d.site = .bar 7
  elected : d.w 486 = W (if lane g = 0 then 1 else 0)
  tid : d.w 2042 = W (tid g)
  p77 : d.p 77 = true

/-! ### The ledger -/

/-- Counts of events by class. -/
structure Led where
  /-- `bar.sync 0` events. -/
  bars : Nat
  /-- `mbarrier.init` events. -/
  inits : Nat
  /-- Arrivals, on any mbarrier. -/
  arrs : Nat
  /-- Tensor load issues, on any completion mbarrier. -/
  issues : Nat
  /-- Successful polls, of any mbarrier. -/
  polls : Nat
  /-- Successful polls of the "empty" mbarrier of input stage 0, 1, 2. -/
  e0 : Nat
  e1 : Nat
  e2 : Nat
  /-- Arrivals on the "full" mbarrier of input stage 0, 1, 2. -/
  a0 : Nat
  a1 : Nat
  a2 : Nat
  /-- Tensor loads that complete on the "full" mbarrier of input stage 0, 1, 2. -/
  i0 : Nat
  i1 : Nat
  i2 : Nat
deriving instance @[expose] DecidableEq for Led

instance : Add Led := ⟨fun a b =>
  ⟨a.bars + b.bars, a.inits + b.inits, a.arrs + b.arrs, a.issues + b.issues, a.polls + b.polls,
    a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.a0 + b.a0, a.a1 + b.a1, a.a2 + b.a2,
    a.i0 + b.i0, a.i1 + b.i1, a.i2 + b.i2⟩⟩

theorem Led.add_def (a b : Led) : a + b =
    ⟨a.bars + b.bars, a.inits + b.inits, a.arrs + b.arrs, a.issues + b.issues, a.polls + b.polls,
      a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.a0 + b.a0, a.a1 + b.a1, a.a2 + b.a2,
      a.i0 + b.i0, a.i1 + b.i1, a.i2 + b.i2⟩ := rfl

/-- The "empty" mbarrier of input stage `s` of block `c`: the load leader polls it. -/
abbrev emptyLoc (L : Launch) (c : Nat) (s : Fin 3) : Loc := (Bar.loadEmpty s).loc L c

/-- The "full" mbarrier of input stage `s` of block `c`: the load leader arrives on it and its
tile loads complete on it. -/
abbrev fullLoc (L : Launch) (c : Nat) (s : Fin 3) : Loc := (Bar.loadFull s).loc L c

/-- The ledger of the events `es` of a thread of block `c`. -/
@[expose]
def ledOf (L : Launch) (c : Nat) (es : List Event) : Led :=
  ⟨es.countP (Execution.isBarId 0), es.countP Startup.isInit, es.countP Startup.isArr,
    es.countP Startup.isIssue, es.countP Startup.isOkPoll,
    okPolls (emptyLoc L c 0) es, okPolls (emptyLoc L c 1) es, okPolls (emptyLoc L c 2) es,
    arrivals (fullLoc L c 0) es, arrivals (fullLoc L c 1) es, arrivals (fullLoc L c 2) es,
    es.countP (issuesTo (fullLoc L c 0)), es.countP (issuesTo (fullLoc L c 1)),
    es.countP (issuesTo (fullLoc L c 2))⟩

/-- The ledger of one event of a thread of block `c`. -/
@[expose]
def ledEv (L : Launch) (c : Nat) (e : Event) : Led :=
  ⟨if Execution.isBarId 0 e then 1 else 0, if Startup.isInit e then 1 else 0,
    if Startup.isArr e then 1 else 0, if Startup.isIssue e then 1 else 0,
    if Startup.isOkPoll e then 1 else 0,
    if okPoll (emptyLoc L c 0) e then 1 else 0, if okPoll (emptyLoc L c 1) e then 1 else 0,
    if okPoll (emptyLoc L c 2) e then 1 else 0,
    if arrivesOn (fullLoc L c 0) e then 1 else 0, if arrivesOn (fullLoc L c 1) e then 1 else 0,
    if arrivesOn (fullLoc L c 2) e then 1 else 0,
    if issuesTo (fullLoc L c 0) e then 1 else 0, if issuesTo (fullLoc L c 1) e then 1 else 0,
    if issuesTo (fullLoc L c 2) e then 1 else 0⟩

/-- **The ledger at the entry**: five `bar.sync 0`; for thread 128 the initialization of the
state mbarrier, the arrival on it and the 16 loads of the initial state; one successful poll
(of the state mbarrier); nothing on the mbarriers of the load pipeline. -/
@[expose]
def ledEntry (g : Nat) : Led :=
  ⟨5, if tid g = 128 then 1 else 0, if tid g = 128 then 1 else 0, if tid g = 128 then 16 else 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The loads on the "full" mbarrier of stage `s` among the first `n` tile loads of the load
leader: 70 for each complete tile of the stage, and the loads of the current tile when it is on
the stage. -/
@[expose]
def issuedOn (n s : Nat) : Nat :=
  70 * ((n / 70 + 2 - s) / 3) + if n / 70 % 3 = s then n % 70 else 0

/-- **The ledger of the load leader** when it has polled successfully for `a` tiles, arrived
for `b` tiles and issued `n` tile loads: six `bar.sync 0`, the startup's initialization, arrival,
16 loads and poll, and per stage `s` the tiles `t < a` (`t < b`) with `t % 3 = s`. -/
@[expose]
def ledAt (a b n : Nat) : Led :=
  ⟨6, 1, 1 + b, 16 + n, 1 + a, (a + 2) / 3, (a + 1) / 3, a / 3, (b + 2) / 3, (b + 1) / 3, b / 3,
    issuedOn n 0, issuedOn n 1, issuedOn n 2⟩

/-- **The ledger at the exit**: the load leader has polled for its `T` tiles and three times
more (the tail), arrived for `T` tiles and issued `70 T` loads; another lane of the load warp
has only made its sixth `bar.sync 0`. -/
@[expose]
def ledExit (P : Params) (g : Nat) : Led :=
  if tid g = 128 then ledAt (tilesOf P g + 3) (tilesOf P g) (70 * tilesOf P g)
  else ⟨6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end

public section

/-! # Tables of the 210 tensor-load sites of the Producer phase

The tile loop of the load leader is compiled as three copies of the tile body (copy 0 and
copy 1 are the two halves of the loop unrolled by two, copy 2 is the remainder for an odd number
of tiles). Each copy issues the same 70 tensor loads, at *positions* 0 to 69: 16 loads of the
values `v`, one of the gate logits `beta`, 16 each of the workspace arrays `k_decayed`,
`q_decayed` and `k_restored`, one of `g_total`, two of `INV` and two of `Mqk`. The copies differ
in the registers that hold the operands. A table indexed by a position has 70 entries; a table
indexed by a site has 210 entries, at index `70 * copy + position`.

`Consts c i d` says which of the fifteen registers of the constants 8, 16, ..., 120 (the
first coordinate of the loads of a 16-row array, written by `mov` before the loads of
`k_decayed` and read again by the later arrays) hold their constant at position `i` of
copy `c`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section

/-- The offset in the block's shared memory, for stage 0, of the destination of the load at
position `k` (stage `s` adds `18048 * s`). -/
@[expose]
def dstAbs (k : Nat) : Nat :=
  [
    32768, 33024, 33280, 33536, 33792, 34048, 34304, 34560, 34816, 35072, 35328, 35584, 35840,
    36096, 36352, 36608, 36864, 36992, 37248, 37504, 37760, 38016, 38272, 38528, 38784, 39040,
    39296, 39552, 39808, 40064, 40320, 40576, 40832, 41088, 41344, 41600, 41856, 42112, 42368,
    42624, 42880, 43136, 43392, 43648, 43904, 44160, 44416, 44672, 44928, 45184, 45440, 45696,
    45952, 46208, 46464, 46720, 46976, 47232, 47488, 47744, 48000, 48256, 48512, 48768, 49024,
    49280, 49792, 50048, 50304, 50560
  ].getD k 0

/-- The first coordinate of the load at position `k` (the feature or column index of its
8-element box; for `beta`, position 16, the coordinate depends on the tile and the entry is 0). -/
@[expose]
def c0Tab (k : Nat) : Nat :=
  [
    0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 0, 0, 8, 16, 24, 32, 40, 48,
    56, 64, 72, 80, 88, 96, 104, 112, 120, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104,
    112, 120, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 0, 0, 8, 0, 8
  ].getD k 0

/-- The parameter object (0 to 7) that holds the tensor map of the load at position `k`. -/
@[expose]
def mapOf (k : Nat) : Nat :=
  [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
    2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
    4, 5, 6, 6, 7, 7
  ].getD k 0

/-- The bytes the load at position `k` moves. -/
@[expose]
def loadSize (k : Nat) : Nat :=
  [
    256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 64, 256, 256,
    256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256,
    256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256,
    256, 256, 256, 256, 256, 256, 256, 256, 512, 256, 256, 256, 256
  ].getD k 0

/-- The register that holds the shared destination address of the load at site `k`. -/
@[expose]
def dstReg (k : Nat) : Nat :=
  [
    679, 683, 686, 688, 690, 692, 694, 696, 698, 700, 702, 704, 706, 708, 710, 712, 714, 716, 718,
    720, 722, 724, 726, 728, 730, 732, 734, 736, 738, 740, 742, 744, 746, 748, 749, 750, 751, 752,
    753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771,
    772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 803, 807, 810, 812, 814, 816,
    818, 820, 822, 824, 826, 828, 830, 832, 834, 836, 838, 840, 842, 844, 846, 848, 850, 852, 854,
    856, 858, 860, 862, 864, 866, 868, 870, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882,
    883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901,
    902, 903, 904, 905, 906, 907, 908, 932, 936, 939, 941, 943, 945, 947, 949, 951, 953, 955, 957,
    959, 961, 963, 965, 967, 969, 971, 973, 975, 977, 979, 981, 983, 985, 987, 989, 991, 993, 995,
    997, 999, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014,
    1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030,
    1031, 1032, 1033, 1034, 1035, 1036, 1037
  ].getD k 0

/-- The register that holds the first coordinate of the load at site `k`. -/
@[expose]
def c0Reg (k : Nat) : Nat :=
  [
    681, 684, 687, 689, 691, 693, 695, 697, 699, 701, 703, 705, 707, 709, 711, 713, 715, 681, 719,
    721, 723, 725, 727, 729, 731, 733, 735, 737, 739, 741, 743, 745, 747, 681, 719, 721, 723, 725,
    727, 729, 731, 733, 735, 737, 739, 741, 743, 745, 747, 681, 719, 721, 723, 725, 727, 729, 731,
    733, 735, 737, 739, 741, 743, 745, 747, 681, 681, 719, 681, 719, 805, 808, 811, 813, 815, 817,
    819, 821, 823, 825, 827, 829, 831, 833, 835, 837, 839, 805, 843, 845, 847, 849, 851, 853, 855,
    857, 859, 861, 863, 865, 867, 869, 871, 805, 843, 845, 847, 849, 851, 853, 855, 857, 859, 861,
    863, 865, 867, 869, 871, 805, 843, 845, 847, 849, 851, 853, 855, 857, 859, 861, 863, 865, 867,
    869, 871, 805, 805, 843, 805, 843, 934, 937, 940, 942, 944, 946, 948, 950, 952, 954, 956, 958,
    960, 962, 964, 966, 968, 934, 972, 974, 976, 978, 980, 982, 984, 986, 988, 990, 992, 994, 996,
    998, 1000, 934, 972, 974, 976, 978, 980, 982, 984, 986, 988, 990, 992, 994, 996, 998, 1000,
    934, 972, 974, 976, 978, 980, 982, 984, 986, 988, 990, 992, 994, 996, 998, 1000, 934, 934, 972,
    934, 972
  ].getD k 0

/-- The instruction index of the load at site `k`. -/
@[expose]
def loadPc (k : Nat) : Nat :=
  [
    1470, 1473, 1476, 1479, 1482, 1485, 1488, 1491, 1494, 1497, 1500, 1503, 1506, 1509, 1512, 1515,
    1519, 1521, 1524, 1527, 1530, 1533, 1536, 1539, 1542, 1545, 1548, 1551, 1554, 1557, 1560, 1563,
    1566, 1568, 1570, 1572, 1574, 1576, 1578, 1580, 1582, 1584, 1586, 1588, 1590, 1592, 1594, 1596,
    1598, 1600, 1602, 1604, 1606, 1608, 1610, 1612, 1614, 1616, 1618, 1620, 1622, 1624, 1626, 1628,
    1630, 1632, 1634, 1636, 1638, 1640, 1678, 1681, 1684, 1687, 1690, 1693, 1696, 1699, 1702, 1705,
    1708, 1711, 1714, 1717, 1720, 1723, 1727, 1729, 1732, 1735, 1738, 1741, 1744, 1747, 1750, 1753,
    1756, 1759, 1762, 1765, 1768, 1771, 1774, 1776, 1778, 1780, 1782, 1784, 1786, 1788, 1790, 1792,
    1794, 1796, 1798, 1800, 1802, 1804, 1806, 1808, 1810, 1812, 1814, 1816, 1818, 1820, 1822, 1824,
    1826, 1828, 1830, 1832, 1834, 1836, 1838, 1840, 1842, 1844, 1846, 1848, 1897, 1900, 1903, 1906,
    1909, 1912, 1915, 1918, 1921, 1924, 1927, 1930, 1933, 1936, 1939, 1942, 1946, 1948, 1951, 1954,
    1957, 1960, 1963, 1966, 1969, 1972, 1975, 1978, 1981, 1984, 1987, 1990, 1993, 1995, 1997, 1999,
    2001, 2003, 2005, 2007, 2009, 2011, 2013, 2015, 2017, 2019, 2021, 2023, 2025, 2027, 2029, 2031,
    2033, 2035, 2037, 2039, 2041, 2043, 2045, 2047, 2049, 2051, 2053, 2055, 2057, 2059, 2061, 2063,
    2065, 2067
  ].getD k 0

/-- **The registers of the constants** at position `i` of copy `c`: the register of the constant
`8 k` (`k` from 1 to 15) is written before position `17 + k` and holds it from there on. -/
@[expose]
def Consts (c : Fin 3) (i : Nat) (d : D) : Prop :=
  match c.val with
  | 0 =>
    (18 ≤ i → d.w 719 = W 8) ∧ (19 ≤ i → d.w 721 = W 16) ∧ (20 ≤ i → d.w 723 = W 24) ∧
      (21 ≤ i → d.w 725 = W 32) ∧ (22 ≤ i → d.w 727 = W 40) ∧ (23 ≤ i → d.w 729 = W 48) ∧
      (24 ≤ i → d.w 731 = W 56) ∧ (25 ≤ i → d.w 733 = W 64) ∧ (26 ≤ i → d.w 735 = W 72) ∧
      (27 ≤ i → d.w 737 = W 80) ∧ (28 ≤ i → d.w 739 = W 88) ∧ (29 ≤ i → d.w 741 = W 96) ∧
      (30 ≤ i → d.w 743 = W 104) ∧ (31 ≤ i → d.w 745 = W 112) ∧ (32 ≤ i → d.w 747 = W 120)
  | 1 =>
    (18 ≤ i → d.w 843 = W 8) ∧ (19 ≤ i → d.w 845 = W 16) ∧ (20 ≤ i → d.w 847 = W 24) ∧
      (21 ≤ i → d.w 849 = W 32) ∧ (22 ≤ i → d.w 851 = W 40) ∧ (23 ≤ i → d.w 853 = W 48) ∧
      (24 ≤ i → d.w 855 = W 56) ∧ (25 ≤ i → d.w 857 = W 64) ∧ (26 ≤ i → d.w 859 = W 72) ∧
      (27 ≤ i → d.w 861 = W 80) ∧ (28 ≤ i → d.w 863 = W 88) ∧ (29 ≤ i → d.w 865 = W 96) ∧
      (30 ≤ i → d.w 867 = W 104) ∧ (31 ≤ i → d.w 869 = W 112) ∧ (32 ≤ i → d.w 871 = W 120)
  | _ =>
    (18 ≤ i → d.w 972 = W 8) ∧ (19 ≤ i → d.w 974 = W 16) ∧ (20 ≤ i → d.w 976 = W 24) ∧
      (21 ≤ i → d.w 978 = W 32) ∧ (22 ≤ i → d.w 980 = W 40) ∧ (23 ≤ i → d.w 982 = W 48) ∧
      (24 ≤ i → d.w 984 = W 56) ∧ (25 ≤ i → d.w 986 = W 64) ∧ (26 ≤ i → d.w 988 = W 72) ∧
      (27 ≤ i → d.w 990 = W 80) ∧ (28 ≤ i → d.w 992 = W 88) ∧ (29 ≤ i → d.w 994 = W 96) ∧
      (30 ≤ i → d.w 996 = W 104) ∧ (31 ≤ i → d.w 998 = W 112) ∧ (32 ≤ i → d.w 1000 = W 120)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end

public section

/-! # The reference invariant of the Producer phase (instructions 1403 to 2105): statement

The phase is the tile loop of the load leader (thread 128 of a block). For tile `t` of the
block's `T` tiles it polls the "empty" mbarrier of input stage `t % 3`, arrives on the "full"
mbarrier of that stage expecting 17984 bytes, and issues 70 tensor loads that complete on it;
after the last tile it polls the "empty" mbarriers of the stages `T % 3`, `(T + 1) % 3` and
`(T + 2) % 3` (the *tail*, executed for every `T`, also 0).

**How the code is laid out.** The loop is unrolled by two with a remainder, so the tile body
exists three times; we call the three bodies *copies* 0, 1, 2:

* copies 0 and 1 are the two halves of the unrolled loop (instructions 1438 to 1859); one
  iteration runs the tiles `u` (copy 0) and `u + 1` (copy 1) for an even *base index* `u` with
  `u + 2 ≤ T`;
* copy 2 (instructions 1864 to 2072) runs the last tile `u = T - 1` when `T` is odd.

**Positions.** A position (`Pos`) is a site of the phase together with the ghost indices that
say where the loop is: the copy `c`, the base index `u` and, inside a body, the load position
`i < 70`. The tile at a position of copy `c` with base index `u` is `tile c u` (`u + 1` in copy
1, `u` otherwise). `Pos.entry` is the phase's entry (the site `bar_5`), `Pos.tail j` the `j`-th
tail poll. The seven breakpoint sites of the phase are no positions: no state of the invariant
is at one of them.

**Register facts** (`AtPos`). At every position of the load leader: the registers that later
code reads, in closed form over the launch (`Params`), the thread and the ghost indices. Inside
a body: the stage-level registers of the body (`Body`: the base address of the stage's input
buffer, the address of its "full" mbarrier, the first token of the tile, the head, the constant
0, the workspace slot of the tile), the registers of the constants written so far (`Consts`),
and the two registers written for this load (`LoadAt`: the destination and the first
coordinate, by the tables of `Tables.lean`). The parity of the poll for tile `t` is `par t`
(1 for the first use of a stage, then alternating).

**Ledger** (`led`): a function of the position, in the form `ledAt` of `Interface.lean`.

Abbreviations: `S` the shared base `P.sharedBase`, `T = tilesOf P g`, `s` and `h` the sequence
and the head of the thread's block (`seqOf`, `headOf`), `cu i` the first token of sequence `i`,
`ft i` the first tile of sequence `i` (both from the startup phase), `W n` the 64-bit word of
the number `n`. Register ids are those of the generated thread machine (`%rN` is `306 + N`,
`%rdN` is `2246 + N`, `%pN` is `N`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup (cu ft)

noncomputable section

/-! ### Positions -/

/-- The positions of the phase: sites with the ghost indices of the tile loop. -/
inductive Pos where
  /-- The entry: `bar_5` (instruction 1402), before its event. -/
  | entry
  /-- The poll of copy `c` (instructions 1443, 1650, 1869), at base index `u`. -/
  | poll (c : Fin 3) (u : Nat)
  /-- The arrival of copy `c` (instructions 1451, 1658, 1877), at base index `u`. -/
  | arrive (c : Fin 3) (u : Nat)
  /-- The tensor load at position `i` of copy `c`, at base index `u`. -/
  | load (c : Fin 3) (u : Nat) (i : Fin 70)
  /-- The `j`-th poll of the tail (instructions 2081, 2092, 2103). -/
  | tail (j : Fin 3)
deriving instance @[expose] DecidableEq for Pos

/-- The site of a position. -/
@[expose]
def Pos.site : Pos → Site
  | .entry => .bar 5
  | .poll c _ => .mbarWait ⟨c.val + 1, by omega⟩
  | .arrive c _ => .mbarArrive ⟨c.val + 1, by omega⟩
  | .load c _ i => .tensorCopy ⟨16 + (70 * c.val + i.val), by omega⟩
  | .tail j => .mbarWait ⟨j.val + 4, by omega⟩

/-- The tile that copy `c` runs at base index `u`. -/
@[expose]
def tile (c : Fin 3) (u : Nat) : Nat := if c.val = 1 then u + 1 else u

/-- The parity of the load leader's poll for tile `t` (for the tail: `t = T + j`): the stage
`t % 3` has been used `t / 3` times, and the first poll of an "empty" mbarrier has parity 1. -/
@[expose]
def par (t : Nat) : Nat := (t / 3 + 1) % 2

/-- The first coordinate of the load of the gate logits `beta` for tile `t`: the index of the
tile's first token in the `[heads, tokens]` array, rounded down to a multiple of 8 (the box of
32 elements has to start at a 16-byte boundary). -/
@[expose]
def betaIdx (P : Params) (g t : Nat) : Nat :=
  P.total * headOf P g + (cu P (seqOf P g) + 16 * t) -
    (P.total * headOf P g + (cu P (seqOf P g) + 16 * t)) % 8

/-! ### Register facts -/

/-- **The load leader in the tile loop**: the role (`tid g = 128`), the election flag `%r180`,
the role flags `%p88` and `%p87`, the two flags of the lane-0 check (`%p1 = %p85 ∨ %p86`,
`%p2` = "lane 0 or not elected"), the scale of the first coordinate of `v` (`%r15`, the word at
offset 128 of parameter object 0), the workspace slot of the block's first tile (`%r16`) and the
block's first token (`%rd2`). -/
@[expose]
def Lead (P : Params) (g : Nat) (d : D) : Prop :=
  tid g = 128 ∧ d.w 486 = W 1 ∧ d.p 88 = false ∧ d.p 87 = false ∧ d.p 1 = false ∧
    d.p 2 = true ∧ d.w 321 = W 1 ∧
    d.w 322 = W (P.totalTiles * headOf P g + ft P (seqOf P g)) ∧ d.w 2248 = W (cu P (seqOf P g))

/-- **The unrolled loop at base index `u`** (copies 0 and 1): `u` is even and the tiles `u` and
`u + 1` exist; the number of tiles (`%r9`), the number of tokens of the batch (`%r1784`,
parameter 12) and the two loop counters (`%r1796`, `%r1797`). -/
@[expose]
def Loop (P : Params) (g u : Nat) (d : D) : Prop :=
  u % 2 = 0 ∧ u + 2 ≤ tilesOf P g ∧ d.w 315 = W (tilesOf P g) ∧ d.w 2090 = W P.total ∧
    d.w 2102 = W u ∧ d.w 2103 = W u

/-- **The remainder at base index `u`** (copy 2): `u` is the last tile and is even; the tile
index (`%r1797`), the parity (`%r1798`) and the stage (`%r1799`). -/
@[expose]
def Rem (P : Params) (g u : Nat) (d : D) : Prop :=
  u % 2 = 0 ∧ u + 1 = tilesOf P g ∧ d.w 2103 = W u ∧ d.w 2104 = W (par u) ∧
    d.w 2105 = W (u % 3)

/-- **The stage-level registers of a body** that loads tile `t`: the base address of the input
buffer of stage `t % 3` minus 32768 (register `rb`), the address of the stage's "full" mbarrier
(`rm`), the tile's first token (`rt`), the head (`rh`), the constant 0 (`rz`) and the workspace
slot of the tile (`rs`). -/
@[expose]
def Body (P : Params) (g t rb rm rt rh rz rs : Nat) (d : D) : Prop :=
  d.w rb = W (P.sharedBase + 18048 * (t % 3)) ∧
    d.w rm = W (P.sharedBase + 98304 + 8 * (t % 3)) ∧
    d.w rt = W (cu P (seqOf P g) + 16 * t) ∧ d.w rh = W (headOf P g) ∧ d.w rz = W 0 ∧
    d.w rs = W (P.totalTiles * headOf P g + ft P (seqOf P g) + t)

/-- **The two registers written for the load at position `i`** of copy `c`, for tile `t`: the
shared destination and the first coordinate (for `beta`, position 16, `betaIdx`). -/
@[expose]
def LoadAt (P : Params) (g : Nat) (c : Fin 3) (t i : Nat) (d : D) : Prop :=
  d.w (dstReg (70 * c.val + i)) = W (P.sharedBase + 18048 * (t % 3) + dstAbs i) ∧
    match i with
    | 16 => d.w (c0Reg (70 * c.val + 16)) = W (betaIdx P g t)
    | _ => d.w (c0Reg (70 * c.val + i)) = W (c0Tab i)

/-- **The registers at a position.** -/
@[expose]
def AtPos (P : Params) (g : Nat) : Pos → D → Prop
  | .entry, d =>
    d.w 307 = W (tid g) ∧ d.p 85 = false ∧ d.p 86 = false ∧ d.p 87 = false ∧
      d.p 88 = decide (lane g ≠ 0) ∧ Startup.Scan P g d ∧
      d.w 486 = W (if lane g = 0 then 1 else 0)
  | .poll c u, d =>
    Lead P g d ∧
    match c.val with
    -- 1443: poll [%r364] with parity %r1798; %r366 = 8 * stage is read again by the arrival
    | 0 => Loop P g u d ∧ d.w 2104 = W (par u) ∧ d.w 2105 = W (u % 3) ∧
      d.w 670 = W (P.sharedBase + 98328 + 8 * (u % 3)) ∧ d.w 671 = W 10000000 ∧
      d.w 672 = W (8 * (u % 3))
    -- 1650: poll [%r479] with parity %r480; %r17 is the stage of tile `u + 1`
    | 1 => Loop P g u d ∧ d.p 37 = true ∧ d.w 323 = W ((u + 1) % 3) ∧
      d.w 786 = W (par (u + 1)) ∧ d.w 785 = W (P.sharedBase + 98328 + 8 * ((u + 1) % 3)) ∧
      d.w 787 = W 10000000 ∧ d.w 797 = W (8 * ((u + 1) % 3))
    -- 1869: poll [%r617] with parity %r1798
    | _ => Rem P g u d ∧ d.w 923 = W (P.sharedBase + 98328 + 8 * (u % 3)) ∧
      d.w 924 = W 10000000 ∧ d.w 925 = W (8 * (u % 3))
  | .arrive c u, d =>
    Lead P g d ∧
    match c.val with
    -- 1451: arrive on [%r370] expecting %r369 bytes
    | 0 => Loop P g u d ∧ d.w 2104 = W (par u) ∧ d.w 2105 = W (u % 3) ∧
      d.w 676 = W (P.sharedBase + 98304 + 8 * (u % 3)) ∧ d.w 675 = W 17984
    -- 1658: arrive on [%r494] expecting %r493 bytes
    | 1 => Loop P g u d ∧ d.p 37 = true ∧ d.w 323 = W ((u + 1) % 3) ∧
      d.w 786 = W (par (u + 1)) ∧ d.w 800 = W (P.sharedBase + 98304 + 8 * ((u + 1) % 3)) ∧
      d.w 799 = W 17984
    -- 1877: arrive on [%r623] expecting %r622 bytes
    | _ => Rem P g u d ∧ d.w 929 = W (P.sharedBase + 98304 + 8 * (u % 3)) ∧ d.w 928 = W 17984
  | .load c u i, d =>
    Lead P g d ∧
    (match c.val with
    | 0 => Loop P g u d ∧ d.p 37 = true ∧ d.w 2104 = W (par u) ∧ d.w 2105 = W (u % 3) ∧
      d.w 791 = W P.sharedBase ∧ Body P g u 793 680 682 685 681 717 d
    | 1 => Loop P g u d ∧ d.p 37 = true ∧ d.w 323 = W ((u + 1) % 3) ∧
      d.w 786 = W (par (u + 1)) ∧ Body P g (u + 1) 916 804 806 809 805 841 d
    | _ => Rem P g u d ∧ d.w 2091 = W P.total ∧ Body P g u 1043 933 935 938 934 970 d) ∧
    Consts c i.val d ∧ LoadAt P g c (tile c u) i.val d
  | .tail j, d =>
    tid g = 128 ∧ d.w 486 = W 1 ∧ d.w 1048 = W 10000000 ∧
    match j.val with
    -- 2081: poll [%r741] with parity %r1798; %r1799 is the stage `T % 3`
    | 0 => d.w 2105 = W (tilesOf P g % 3) ∧ d.w 2104 = W (par (tilesOf P g)) ∧
      d.w 1054 = W P.sharedBase ∧ d.w 1047 = W (P.sharedBase + 98328 + 8 * (tilesOf P g % 3))
    -- 2092: poll [%r743] with parity %r744; %r751 is the stage `(T + 1) % 3`
    | 1 => d.w 1057 = W ((tilesOf P g + 1) % 3) ∧ d.w 1050 = W (par (tilesOf P g + 1)) ∧
      d.w 1054 = W P.sharedBase ∧
      d.w 1049 = W (P.sharedBase + 98328 + 8 * ((tilesOf P g + 1) % 3))
    -- 2103: poll [%r745] with parity %r746
    | _ => d.w 1052 = W (par (tilesOf P g + 2)) ∧
      d.w 1051 = W (P.sharedBase + 98328 + 8 * ((tilesOf P g + 2) % 3))

/-- **The reference invariant of a state at a position.** -/
structure RefAt (P : Params) (g : Nat) (pos : Pos) (d : D) : Prop where
  site : d.site = pos.site
  pos : AtPos P g pos d

/-! ### The ledger -/

/-- **The ledger before a position.** At the entry it is the entry's; at the positions of the
load leader it is `ledAt a b n` with the tiles polled for, the tiles arrived for and the loads
issued: before the poll for tile `t` these are `t`, `t`, `70 t`; the poll adds one to the first,
the arrival to the second, each load to the third; the `j`-th tail poll has `T + j`, `T`,
`70 T`. -/
@[expose]
def led (P : Params) (g : Nat) : Pos → Led
  | .entry => ledEntry g
  | .poll c u => ledAt (tile c u) (tile c u) (70 * tile c u)
  | .arrive c u => ledAt (tile c u + 1) (tile c u) (70 * tile c u)
  | .load c u i => ledAt (tile c u + 1) (tile c u + 1) (70 * tile c u + i.val)
  | .tail j => ledAt (tilesOf P g + j.val) (tilesOf P g) (70 * tilesOf P g)

variable (P : Params) (L : Launch) (X : Execution) (g : Nat)

/-- **The invariant of the Producer phase** before the thread's event `k`. -/
@[expose]
def Inv (k : Nat) (d : D) : Prop :=
  ∃ pos, RefAt P g pos d ∧ ledOf L (g / L.block) ((X.tr g).take k) = led P g pos

/-- **The exit condition of the Producer phase** before the thread's event `k`. -/
@[expose]
def Out (k : Nat) (d : D) : Prop :=
  Exit P g d ∧ ledOf L (g / L.block) ((X.tr g).take k) = ledExit P g

/-- **A successor inside the phase or at its exit**: the state `d'` is at a position with its
invariant, or at the exit, and the ledger has advanced by `δ`. -/
@[expose]
def Succ (P : Params) (g : Nat) (pos : Pos) (δ : Led) (d' : D) : Prop :=
  (∃ pos', RefAt P g pos' d' ∧ led P g pos' = led P g pos + δ) ∨
    (Exit P g d' ∧ ledExit P g = led P g pos + δ)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end

end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32)

section

public section

/-! # The ledger of the Producer phase along the positions

The ledger of a position (`led`) is a function of the position; this file proves, once for all
sites, how it changes from a position to its successor: by the ledger of the event fired
between them. The events of the phase have five ledgers (`dBar`, `dPoll s`, `dArr s`, `dIss s`
and zero for a failed poll): a `bar.sync 0`, a successful poll of the "empty" mbarrier of
stage `s`, an arrival on the "full" mbarrier of stage `s`, a tensor load that completes on it.

The successor relations (one lemma each; `c` is the copy of the tile body, `u` the base index,
`T` the number of tiles):

| from | to | event |
|---|---|---|
| entry | `tail 0`, `poll 2 0`, `poll 0 0` (`T` = 0, 1, more), or the exit (not lane 0) | `dBar` |
| `poll c u` | `arrive c u` | `dPoll (tile % 3)` |
| `arrive c u` | `load c u 0` | `dArr (tile % 3)` |
| `load c u i` | `load c u (i + 1)` | `dIss (tile % 3)` |
| `load 0 u 69` | `poll 1 u` | `dIss` |
| `load 1 u 69` | `poll 0 (u + 2)`, `poll 2 (u + 2)` or `tail 0` (`T = u + 2`) | `dIss` |
| `load 2 u 69` | `tail 0` (`T = u + 1`) | `dIss` |
| `tail j` | `tail (j + 1)`, the exit after `tail 2` | `dPoll ((T + j) % 3)` |

Every proof is the same: unfold, split the fourteen fields, and decide each by linear
arithmetic with division by 3 and 70. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The ledger of a `bar.sync 0`. -/
@[expose]
def dBar : Led := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The ledger of an event that no class counts (a failed poll). -/
@[expose]
def dNone : Led := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The ledger of a successful poll of the "empty" mbarrier of stage `s`. -/
@[expose]
def dPoll (s : Nat) : Led :=
  ⟨0, 0, 0, 0, 1, if s = 0 then 1 else 0, if s = 1 then 1 else 0, if s = 2 then 1 else 0,
    0, 0, 0, 0, 0, 0⟩

/-- The ledger of an arrival on the "full" mbarrier of stage `s`. -/
@[expose]
def dArr (s : Nat) : Led :=
  ⟨0, 0, 1, 0, 0, 0, 0, 0, if s = 0 then 1 else 0, if s = 1 then 1 else 0,
    if s = 2 then 1 else 0, 0, 0, 0⟩

/-- The ledger of a tensor load that completes on the "full" mbarrier of stage `s`. -/
@[expose]
def dIss (s : Nat) : Led :=
  ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, if s = 0 then 1 else 0, if s = 1 then 1 else 0,
    if s = 2 then 1 else 0⟩

/-- `led_tac`: an equation between ledgers in closed form. -/
macro "led_tac" : tactic => `(tactic| (
  simp only [led, ledAt, ledEntry, ledExit, issuedOn, tile, dBar, dNone, dPoll, dArr, dIss,
    Led.add_def, Led.mk.injEq, PTX.Kernels.FlashKdaFwd.Proof.Ref.finVal, ↓reduceIte,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero, OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat,
    one_ne_zero, zero_ne_one, *]
  <;> (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first | trivial | omega | (split_ifs <;> (first | trivial | omega))))))

variable {P : Params} {g : Nat}

theorem led_poll_no (pos : Pos) : led P g pos = led P g pos + dNone := by
  simp [dNone, Led.add_def]

theorem led_entry_exit (h : tid g ≠ 128) : ledExit P g = led P g .entry + dBar := by
  led_tac

theorem led_entry_tail (h : tid g = 128) (hT : tilesOf P g = 0) :
    led P g (.tail 0) = led P g .entry + dBar := by
  led_tac

theorem led_entry_poll (h : tid g = 128) (c : Fin 3) (hc : c.val ≠ 1) :
    led P g (.poll c 0) = led P g .entry + dBar := by
  led_tac

theorem led_poll (c : Fin 3) (u : Nat) :
    led P g (.arrive c u) = led P g (.poll c u) + dPoll (tile c u % 3) := by
  led_tac

theorem led_arrive (c : Fin 3) (u : Nat) :
    led P g (.load c u 0) = led P g (.arrive c u) + dArr (tile c u % 3) := by
  led_tac

theorem led_load (c : Fin 3) (u : Nat) (i : Fin 70) (h : i.val + 1 < 70) :
    led P g (.load c u ⟨i.val + 1, h⟩) = led P g (.load c u i) + dIss (tile c u % 3) := by
  led_tac

theorem led_last_0 (u : Nat) :
    led P g (.poll 1 u) = led P g (.load 0 u 69) + dIss (tile 0 u % 3) := by
  led_tac

theorem led_last_1 (c : Fin 3) (hc : c.val ≠ 1) (u : Nat) :
    led P g (.poll c (u + 2)) = led P g (.load 1 u 69) + dIss (tile 1 u % 3) := by
  led_tac

theorem led_last_1_tail (u : Nat) (hT : tilesOf P g = u + 2) :
    led P g (.tail 0) = led P g (.load 1 u 69) + dIss (tile 1 u % 3) := by
  led_tac

theorem led_last_2 (u : Nat) (hT : tilesOf P g = u + 1) :
    led P g (.tail 0) = led P g (.load 2 u 69) + dIss (tile 2 u % 3) := by
  led_tac

theorem led_tail (j : Fin 3) (h : j.val + 1 < 3) :
    led P g (.tail ⟨j.val + 1, h⟩) = led P g (.tail j) + dPoll ((tilesOf P g + j.val) % 3) := by
  led_tac

theorem led_tail_exit (h : tid g = 128) :
    ledExit P g = led P g (.tail 2) + dPoll ((tilesOf P g + 2) % 3) := by
  led_tac

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32)

section

public section

/-! # The arithmetic of the Producer phase, in closed form

Each computation of the tile loop of the load leader, proved once: the code's term (in the
32-bit vocabulary of the generated thread machine) is the word of a number.

* launch words: the workspace capacity (parameter 16), the number of tokens (parameter 12) and
  the scale of the first coordinate of `v` (the 32-bit word at offset 128 of parameter object 0,
  which is 1);
* the stage and the parity of the next tile (`stage_word`, `par_word`): the code keeps the
  stage `t % 3` and flips the parity when the stage wraps;
* shared addresses of the stage `t % 3` of a tile `t`: its "empty" mbarrier (`emptyAddr`), its
  "full" mbarrier (`fullAddr`), its input buffer (`bufBase`);
* the tile's first token (`token_word`), the workspace slot of the block's first tile
  (`slotBase_word`, bound `slotBase_lt`), the first coordinate of the load of `beta`
  (`beta_word`), the scaled first coordinates of the loads of `v` (`scale_shl3` ...);
* the loop's bound: `max(T, 1) & 0x7FFFFFE` is `T` rounded down to an even number
  (`evenTiles`), `max(T, 1) & 1` its parity (`oddTiles`);
* ranges: the tiles of a sequence, its tokens and its workspace slots fit 31 bits. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup (cu ft cu_succ ft_succ cu_le ft_mono total_lt)

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

/-! ### Ranges -/

/-- The tokens of a sequence are tokens of the batch. -/
theorem len_le (hpre : Pre P L mem0) (g : Nat) :
    cu P (seqOf P g) + P.length (seqOf P g) ≤ P.total := by
  have h := cu_le P (show seqOf P g + 1 ≤ P.sequences from seqOf_lt hpre g)
  rwa [cu_succ] at h

/-- The number of tiles of a sequence is below `2 ^ 27`. -/
theorem tiles_lt (hpre : Pre P L mem0) (g : Nat) : tilesOf P g < 2 ^ 27 := by
  have h1 := len_le hpre g
  have h2 := total_lt hpre
  simp only [tilesOf, tiles]
  omega

/-- The first token of tile `t < T` of the block's sequence is a token of the sequence. -/
theorem token_lt (hpre : Pre P L mem0) {t : Nat} (ht : t < tilesOf P g) :
    cu P (seqOf P g) + 16 * t < P.total := by
  have h1 := len_le hpre g
  simp only [tilesOf, tiles] at ht
  omega

/-- The index of a tile's first token in the `[heads, tokens]` array of gate logits. -/
theorem beta_lt (hpre : Pre P L mem0) (hg : g < L.threads) {t : Nat} (ht : t < tilesOf P g) :
    P.total * headOf P g + (cu P (seqOf P g) + 16 * t) < P.heads * P.total := by
  have h1 := token_lt hpre ht
  have h3 := headOf_lt hpre hg
  have h4 : P.total * (headOf P g + 1) ≤ P.total * P.heads := Nat.mul_le_mul_left _ h3
  rw [Nat.mul_comm P.heads]
  rw [Nat.mul_add, Nat.mul_one] at h4
  omega

/-! ### Launch words -/

/-- Parameter 16 (the workspace capacity in tiles per head), as `ld.param.b32` reads it. -/
theorem tilesParam (hpre : Pre P L mem0) : r32 (paramBits L 16) = W P.totalTiles := by
  have h1 := hpre.slotsRange
  have h2 : P.totalTiles ≤ P.heads * P.totalTiles := Nat.le_mul_of_pos_left _ hpre.headsPos
  rw [paramBits, paramName_16, hpre.paramTiles]
  exact r32_W (by omega)

/-- Parameter 12 (the number of tokens of the batch), as `ld.param.b32` reads it. -/
theorem totalParam (hpre : Pre P L mem0) : r32 (paramBits L 12) = W P.total := by
  have h1 := total_lt hpre
  rw [paramBits, paramName_12, hpre.paramTokens]
  exact r32_W (by omega)

/-- The 32-bit word at offset 128 of parameter object 0 (the scale of the first coordinate of
the map of `v`) is 1. -/
theorem scaleWord (hpre : Pre P L mem0) : objField L 0 = W 1 := by
  have h := hpre.scaleV
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [Nat.add_zero] at h0
  have e0 : (leByte 1 0).toNat = 1 := by decide
  have e1 : (leByte 1 1).toNat = 0 := by decide
  have e2 : (leByte 1 2).toNat = 0 := by decide
  have e3 : (leByte 1 3).toNat = 0 := by decide
  simp only [objField, paramName_0, V5.Core.paramNat, Nat.reduceDiv, h0, h1, h2, h3,
    Option.getD_some, e0, e1, e2, e3, Nat.reduceAdd, Nat.mul_zero, Nat.add_zero]

/-! ### The stage and the parity of the next tile -/

theorem par_zero : par 0 = 1 := rfl

theorem par_lt (t : Nat) : par t < 2 := Nat.mod_lt _ (by decide)

/-- The stage of the next tile: `s + 1`, or 0 when that is 3. -/
theorem stage_word (t : Nat) :
    sel (scmpi .eq .b (addi (W (t % 3)) 1) 3) (i32 0) (addi (W (t % 3)) 1) =
      W ((t + 1) % 3) := by
  have h : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have h3 : (t + 1) % 3 = (t % 3 + 1) % 3 := by omega
  rw [h3]
  generalize t % 3 = s at h
  interval_cases s <;> decide

/-- The parity of the poll for the next tile: flipped when the stage wraps. -/
theorem par_word (t : Nat) :
    xor32 (W (par t)) (sel (scmpi .eq .b (addi (W (t % 3)) 1) 3) (i32 1) (i32 0)) =
      W (par (t + 1)) := by
  have h : t % 3 < 3 := Nat.mod_lt _ (by decide)
  have hp : par t < 2 := par_lt t
  have hn : par (t + 1) = if t % 3 = 2 then 1 - par t else par t := by
    unfold par
    split_ifs <;> omega
  rw [hn]
  generalize t % 3 = s at h
  generalize par t = q at hp
  interval_cases s <;> interval_cases q <;> decide

/-! ### Shared addresses of a stage

The stage is always held as `t % 3` for a tile index `t`; the lemmas are stated in that form,
without side conditions, so that they rewrite the code's terms directly. -/

/-- `shl.b32 %r, stage, 3`. -/
theorem shl3 (t : Nat) : shl (W (t % 3)) 3 = W (8 * (t % 3)) := by
  have h : t % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize t % 3 = s at h
  interval_cases s <;> decide

/-- The address of the "empty" mbarrier of the stage of tile `t`. -/
theorem emptyAddr (hpre : Pre P L mem0) (t : Nat) :
    addi (add32 (W P.sharedBase) (W (8 * (t % 3)))) 98328 =
      W (P.sharedBase + 98328 + 8 * (t % 3)) := by
  have h := shared_lt hpre
  have hs : t % 3 < 3 := Nat.mod_lt _ (by decide)
  word_norm
  congr 1
  omega

/-- The address of the "full" mbarrier of the stage of tile `t`. -/
theorem fullAddr (hpre : Pre P L mem0) (t : Nat) :
    addi (add32 (W P.sharedBase) (W (8 * (t % 3)))) 98304 =
      W (P.sharedBase + 98304 + 8 * (t % 3)) := by
  have h := shared_lt hpre
  have hs : t % 3 < 3 := Nat.mod_lt _ (by decide)
  word_norm
  congr 1
  omega

/-- The base of the input buffer of the stage of tile `t`, less 32768:
`stage * 18040 + (shared + 8 * stage)`. -/
theorem bufBase (hpre : Pre P L mem0) (t : Nat) :
    mad32 (W (t % 3)) (i32 18040) (add32 (W P.sharedBase) (W (8 * (t % 3)))) =
      W (P.sharedBase + 18048 * (t % 3)) := by
  have h := shared_lt hpre
  have hs : t % 3 < 3 := Nat.mod_lt _ (by decide)
  word_norm
  congr 1
  omega

/-- The constant 0 as the word of stage `0 % 3` (the stage register at the loop's entry). -/
theorem i32_zero_stage : i32 0 = W (0 % 3) := rfl

/-! ### The tile -/

/-- The workspace slot of the block's first tile fits 31 bits. -/
theorem slotBase_lt (hpre : Pre P L mem0) (hg : g < L.threads) :
    P.totalTiles * headOf P g + ft P (seqOf P g) + tilesOf P g ≤ P.heads * P.totalTiles := by
  have h1 := ft_mono P (show seqOf P g + 1 ≤ P.sequences from seqOf_lt hpre g)
  rw [ft_succ] at h1
  have h2 := hpre.tilesFit
  have h3 := headOf_lt hpre hg
  have h4 : P.totalTiles * (headOf P g + 1) ≤ P.totalTiles * P.heads :=
    Nat.mul_le_mul_left _ h3
  simp only [ft, tilesOf] at *
  rw [Nat.mul_comm P.heads]
  rw [Nat.mul_add, Nat.mul_one] at h4
  omega

/-- The workspace slot of tile `t < T` of the block is a slot of the workspace. -/
theorem slot_lt (hpre : Pre P L mem0) (hg : g < L.threads) {t : Nat} (ht : t < tilesOf P g) :
    P.totalTiles * headOf P g + ft P (seqOf P g) + t < P.heads * P.totalTiles := by
  have h := slotBase_lt hpre hg
  omega

/-- The workspace slot of the block's first tile: `total_tiles * head + tile_base`. -/
theorem slotBase_word (hpre : Pre P L mem0) (hg : g < L.threads) :
    mad32 (W P.totalTiles) (W (headOf P g)) (W (ft P (seqOf P g))) =
      W (P.totalTiles * headOf P g + ft P (seqOf P g)) := by
  have h1 := slotBase_lt hpre hg
  have h2 := hpre.slotsRange
  have h3 : P.totalTiles ≤ P.heads * P.totalTiles := Nat.le_mul_of_pos_left _ hpre.headsPos
  have h4 := hpre.headsLt
  have h5 := headOf_lt hpre hg
  exact mad32_W (by omega) (by omega) (by omega)

/-- The scaled first coordinates of the loads of `v`: `scale << k` with scale 1. -/
theorem scale_shl3 : shl (W 1) 3 = W 8 := by decide
theorem scale_shl4 : shl (W 1) 4 = W 16 := by decide
theorem scale_shl5 : shl (W 1) 5 = W 32 := by decide
theorem scale_shl6 : shl (W 1) 6 = W 64 := by decide


/-- The tile's first token: `(tile << 4) + cu_seqlens[seq]`. -/
theorem token_word (hpre : Pre P L mem0) {t : Nat} (ht : t < tilesOf P g) :
    add32 (shl (W t) 4) (low32 (W (cu P (seqOf P g)))) = W (cu P (seqOf P g) + 16 * t) := by
  have h1 := token_lt hpre ht
  have h2 := total_lt hpre
  have h3 : shl (W t) 4 = W (t * 2 ^ 4) := Ref.shl_word (k := 4) (by decide) (by omega)
  rw [h3, Startup.cu_r32 hpre (Nat.le_of_lt (seqOf_lt hpre g)), add32_W (by omega)]
  congr 1
  omega

/-- `and.b32 %r, %r, -8`: rounding down to a multiple of 8. -/
theorem andi_neg8 {a : Nat} (ha : a < 2 ^ 32) : andi (W a) (-8) = W (a - a % 8) := by
  rw [Ref.and_word ha (show i32 (-8) = W (2 ^ 32 - 2 ^ 3) from rfl),
    Ref.and_clear ha (by decide : 3 ≤ 32)]
  rfl

/-- The first coordinate of the load of `beta`: `(tokens * head + token) & -8`. -/
theorem beta_word (hpre : Pre P L mem0) (hg : g < L.threads) {t : Nat} (ht : t < tilesOf P g) :
    andi (mad32 (W P.total) (W (headOf P g)) (W (cu P (seqOf P g) + 16 * t))) (-8) =
      W (betaIdx P g t) := by
  have h1 := beta_lt hpre hg ht
  have h2 := hpre.headTokensRange
  have h3 := total_lt hpre
  have h4 := hpre.headsLt
  have h5 := headOf_lt hpre hg
  rw [mad32_W (by omega) (by omega) (by omega), andi_neg8 (by omega)]
  rfl

/-! ### The bound of the unrolled loop -/

/-- `max.s32 %r, tiles, 1` for a sequence with a tile. -/
theorem maxTiles {T : Nat} (h1 : 1 ≤ T) (hT : T < 2 ^ 27) : max32 (W T) (i32 1) = W T := by
  rw [show i32 1 = W 1 from rfl, Ref.max_word (by omega) (by omega)]
  congr 1
  omega

/-- `and.b32 %r, tiles, 134217726`: the number of tiles rounded down to an even number. -/
theorem evenTiles {T : Nat} (hT : T < 2 ^ 27) : andi (W T) 134217726 = W (T - T % 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : T &&& 134217726 = T - T % 2 := by
    have h2 : T &&& 134217727 = T := by
      rw [show 134217727 = 2 ^ 27 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt hT]
    have h3 := Ref.and_clear (a := T) (k := 1) (by omega) (by norm_num)
    have h4 : (134217727 : Nat) &&& (2 ^ 32 - 2 ^ 1) = 134217726 := by decide
    rw [← h4, ← Nat.and_assoc, h2, h3]
    norm_num
  have h5 : T - T % 2 < 2 ^ 64 := by omega
  have hi : (i32 134217726).toNat = 134217726 := by decide
  simp only [andi, BitVec.toNat_and, r32_W (show T < 2 ^ 32 by omega), hi,
    toNat_W (show T < 2 ^ 64 by omega), toNat_W h5, h1]

/-- `and.b32 %r, tiles, 1`: whether the number of tiles is odd. -/
theorem oddTiles {T : Nat} (hT : T < 2 ^ 27) : andi (W T) 1 = W (T % 2) :=
  Startup.and1 (by omega)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end

public section

/-! # The events of the Producer phase, in closed form

`Ev P L g pos e` says which event a thread fires at a position of the phase: kind, mbarrier,
parity, byte count, and for a tensor load the whole copy (`tileLoad`: tensor map, coordinates,
shared destination, completion mbarrier). `ev_bar`, `ev_poll`, `ev_arrive`, `ev_tile` prove it
for each class of instruction from the values of the operand registers; the events are *exact*:
none of these lemmas has an undefined-behaviour alternative or a hypothesis "the event is not
undefined behaviour", so they also say that the instruction's template is not undefined
behaviour at a state of the invariant.

* `stage t`: the input stage `t % 3` of tile `t`, as an index of the protocol layer's
  mbarriers (`emptyLoc L c (stage t)` is `(Bar.loadEmpty (stage t)).loc L c`).
* `coords P g t i`: the coordinates of the load at position `i` of tile `t`: for the values
  `v` (positions 0 to 15) the feature `8 i`, the tile's first token and the head; for the gate
  logits `beta` (16) the index `betaIdx`; for the workspace arrays the feature (or column), the
  row 0 and the workspace slot of the tile; for `g_total` (65) the feature 0 and the slot.
* `tileLoad P L g t i`: the copy of that load, `loadSpec` of `Ref/TensorLoad.lean` through the
  map of parameter object `mapFin i`, to byte `32768 + 18048 (t % 3) + (dstAbs i - 32768)` of the
  block's shared window, completing on the "full" mbarrier of stage `t % 3`.
* `ev_tile`: the event of the load at position `i` from its registers, by `tensorLoad_event`.
  The name equations of the parameter objects 0 to 7 are those of `Thread/ParamBridge.lean` and
  `Ref/ParamBridge.lean` (`mapName`).

The per-site lemmas that read the registers of the 210 load sites off the concrete state are
generated (`ShapesA.lean`, `ShapesB.lean`, `ShapesC.lean`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup (cu ft)
open PTX.Kernels.FlashKdaFwd.Protocol (Bar)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

/-! ### The closed forms -/

/-- The input stage of tile `t`. -/
@[expose]
def stage (t : Nat) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

/-- The parameter object of the tensor map of the load at position `i`. -/
@[expose]
def mapFin (i : Nat) : Fin 11 := ⟨mapOf i % 11, Nat.mod_lt _ (by decide)⟩

/-- The workspace slot of tile `t` of the block of thread `g`. -/
@[expose]
def slotOf (P : Params) (g t : Nat) : Nat :=
  P.totalTiles * headOf P g + ft P (seqOf P g) + t

/-- **The coordinates of the load at position `i` of tile `t`.** -/
@[expose]
def coords (P : Params) (g t i : Nat) : List Nat :=
  if i < 16 then [c0Tab i, cu P (seqOf P g) + 16 * t, headOf P g]
  else if i = 16 then [betaIdx P g t]
  else if i = 65 then [0, slotOf P g t]
  else [c0Tab i, 0, slotOf P g t]

/-- **The copy of the load at position `i` of tile `t`** of the block of thread `g`. -/
@[expose]
def tileLoad (P : Params) (L : Launch) (g t i : Nat) : TensorCopy.Spec :=
  loadSpec P (g / L.block) (mapFin i) (coords P g t i)
    (P.sharedBase + 18048 * (t % 3) + dstAbs i) (P.sharedBase + 98304 + 8 * (t % 3))

/-- **The event of a position**, in closed form. -/
@[expose]
def Ev (P : Params) (L : Launch) (g : Nat) : Pos → Event → Prop
  | .entry, e => e = ⟨1402, .bar 0 none .sync⟩
  | .poll c u, e => ∃ ok, e = ⟨(Pos.poll c u).site.pc,
      .wait (emptyLoc L (g / L.block) (stage (tile c u))) (par (tile c u)) ok true .cta⟩
  | .arrive c u, e => e = ⟨(Pos.arrive c u).site.pc,
      .arrive (fullLoc L (g / L.block) (stage (tile c u))) 17984 1 true .cta⟩
  | .load c u i, e => e = ⟨(Pos.load c u i).site.pc,
      .tensorIssue (P.objectBase (mapFin i.val)) (tileLoad P L g (tile c u) i.val)⟩
  | .tail j, e => ∃ ok, e = ⟨(Pos.tail j).site.pc,
      .wait (emptyLoc L (g / L.block) (stage (tilesOf P g + j.val)))
        (par (tilesOf P g + j.val)) ok true .cta⟩

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-! ### Mbarrier events -/

/-- No assumption of the kernel widens the scope of an mbarrier instruction. -/
theorem noWiden (pc : Nat) : Assumptions.all.any (·.clusterScopeMbar pc) = false := rfl

/-- The address register of the "empty" mbarrier of a stage names the mbarrier. -/
theorem emptyOk (hpre : Pre P L mem0) {r tt : Nat}
    (hr : t.regs r = some (.bits 32 (W (P.sharedBase + 98328 + 8 * (tt % 3))))) :
    mbarLoc L g t r 0 = .ok (emptyLoc L (g / L.block) (stage tt)) := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  have h3 : tt % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [mbarLoc_b32 hr (by omega) (by omega)]
  simp only [emptyLoc, Bar.loc, Bar.off, stage, hpre.sharedBase, Nat.add_assoc]

/-- The address register of the "full" mbarrier of a stage names the mbarrier. -/
theorem fullOk (hpre : Pre P L mem0) {r tt : Nat}
    (hr : t.regs r = some (.bits 32 (W (P.sharedBase + 98304 + 8 * (tt % 3))))) :
    mbarLoc L g t r 0 = .ok (fullLoc L (g / L.block) (stage tt)) := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  have h3 : tt % 3 < 3 := Nat.mod_lt _ (by decide)
  rw [mbarLoc_b32 hr (by omega) (by omega)]
  simp only [fullLoc, Bar.loc, Bar.off, stage, hpre.sharedBase, Nat.add_assoc]

/-- The "full" mbarrier of a stage as the completion mbarrier of a copy. -/
theorem fullLoc_eq (hpre : Pre P L mem0) (c tt : Nat) :
    (⟨.shared, c, P.sharedBase + 98304 + 8 * (tt % 3)⟩ : Loc) = fullLoc L c (stage tt) := by
  simp only [fullLoc, Bar.loc, Bar.off, stage, hpre.sharedBase, Nat.add_assoc]

/-- The parity a poll records is the parity register's low bit. -/
theorem par_toNat (tt : Nat) : (W (par tt)).toNat % 2 = par tt := by
  have h := par_lt tt
  rw [toNat_W (by omega)]
  omega

/-- **A poll** whose address register holds the "empty" mbarrier of the stage of tile `tt` and
whose parity register holds `par tt`. -/
theorem ev_poll (hpre : Pre P L mem0) {pc pr r q tt : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t (.mbarWait pr r 0 (.reg q) true .cta)) e o)
    (hr : t.regs r = some (.bits 32 (W (P.sharedBase + 98328 + 8 * (tt % 3)))))
    (hq : t.regs q = some (.bits 32 (W (par tt)))) :
    ∃ ok, e = ⟨pc, .wait (emptyLoc L (g / L.block) (stage tt)) (par tt) ok true .cta⟩ := by
  have h := par_lt tt
  exact waitEvent (P := fun e' => ∃ ok, e' =
      ⟨pc, .wait (emptyLoc L (g / L.block) (stage tt)) (par tt) ok true .cta⟩) hf
    (readBits_b32 hq (by omega)) (emptyOk hpre hr) (fun ok => ⟨ok, by rw [par_toNat]⟩)

/-- **An arrival** whose address register holds the "full" mbarrier of the stage of tile `tt`
and whose byte-count register holds 17984. -/
theorem ev_arrive (hpre : Pre P L mem0) {pc r q tt : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.mbarArrive r 0 (.reg q) (.imm 1) false true .cta none)) e o)
    (hr : t.regs r = some (.bits 32 (W (P.sharedBase + 98304 + 8 * (tt % 3)))))
    (hq : t.regs q = some (.bits 32 (W 17984))) :
    e = ⟨pc, .arrive (fullLoc L (g / L.block) (stage tt)) 17984 1 true .cta⟩ :=
  arriveEvent (P := fun e' => e' = _) hf (readBits_b32 hq (by decide)) rfl
    (fullOk hpre hr) rfl

/-! ### Tensor loads -/

/-- The name equations of the parameter objects of the eight tensor maps of the tile loads. -/
theorem mapName (i : Nat) (hi : i < 70) :
    paramName (mapFin i).val = param (objName (mapFin i)) := by
  have h : ∀ k : Fin 11, k.val < 8 → paramName k.val = param (objName k) := by
    intro k hk
    fin_cases k
    · exact Thread.paramName_0
    · exact Ref.paramName_1
    · exact Ref.paramName_2
    · exact Ref.paramName_3
    · exact Ref.paramName_4
    · exact Ref.paramName_5
    · exact Ref.paramName_6
    · exact Ref.paramName_7
    all_goals (exfalso; revert hk; decide)
  refine h (mapFin i) ?_
  interval_cases i <;> decide

/-- A destination offset is a multiple of 128 inside the input buffer. -/
theorem dstAbs_ok (i : Nat) (hi : i < 70) : dstAbs i % 128 = 0 ∧ dstAbs i ≤ 50560 := by
  interval_cases i <;> decide

theorem c0Tab_le (i : Nat) (hi : i < 70) : c0Tab i ≤ 120 ∧ c0Tab i % 8 = 0 := by
  interval_cases i <;> decide

/-- A load has as many coordinates as its map has dimensions. -/
theorem coords_len (P : Params) (g tt : Nat) (i : Nat) (hi : i < 70) :
    (coords P g tt i).length = (preMap P (mapFin i)).1 + 1 := by
  interval_cases i <;> rfl

/-- The coordinates of a load of a tile of the block fit 31 bits. -/
theorem coords_lt (hpre : Pre P L mem0) (hg : g < L.threads) {tt : Nat}
    (ht : tt < tilesOf P g) (i : Nat) (hi : i < 70) : ∀ v ∈ coords P g tt i, v < 2 ^ 31 := by
  have h1 := token_lt hpre ht
  have h2 := Startup.total_lt hpre
  have h3 := headOf_lt hpre hg
  have h4 := hpre.headsLt
  have h5 := slot_lt hpre hg ht
  have h6 := hpre.slotsRange
  have h7 := beta_lt hpre hg ht
  have h8 := hpre.headTokensRange
  have h9 := (c0Tab_le i hi).1
  intro v hv
  simp only [coords, slotOf, betaIdx] at hv
  split_ifs at hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;>
    rcases hv with rfl | rfl | rfl <;> omega

/-- The element size of the map of the load at position `i`: 4 bytes for `g_total`, else 2. -/
theorem fmtBytes (P : Params) (i : Nat) (hi : i < 70) :
    (preMap P (mapFin i)).2.format.bytes = if i = 65 then 4 else 2 := by
  interval_cases i <;> rfl

/-- The first coordinate of the load at position `i`. -/
theorem coords_first (P : Params) (g tt i : Nat) :
    (coords P g tt i).getD 0 0 =
      if i < 16 then c0Tab i else if i = 16 then betaIdx P g tt else if i = 65 then 0
      else c0Tab i := by
  unfold coords
  split_ifs <;> rfl

/-- The box of a load starts at a 16-byte boundary of its tensor. -/
theorem coords_box (P : Params) (g tt : Nat) (i : Nat) (hi : i < 70) :
    (coords P g tt i).getD 0 0 * (preMap P (mapFin i)).2.format.bytes % 16 = 0 := by
  have hb : betaIdx P g tt % 8 = 0 := by
    simp only [betaIdx]
    omega
  have hc := (c0Tab_le i hi).2
  rw [fmtBytes P i hi, coords_first]
  split_ifs <;> omega

/-- Register facts with the bounds of their values. -/
theorem forall₂_and {α β : Type} {R : α → β → Prop} {Q : β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (hq : ∀ v ∈ l₂, Q v) :
    List.Forall₂ (fun r v => R r v ∧ Q v) l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons hrv _ ih =>
    exact .cons ⟨hrv, hq _ List.mem_cons_self⟩ (ih fun v hv => hq v (List.mem_cons_of_mem _ hv))

/-- **The tensor load at position `i` of tile `tt`**, from its registers: the destination
register `dst`, the map register `rm`, the coordinate registers `rs`, the mbarrier register `mb`
and the policy register `pol`. -/
theorem ev_tile (hpre : Pre P L mem0) (hg : g < L.threads) {i : Nat} (hi : i < 70) {tt : Nat}
    (ht : tt < tilesOf P g) {pc dst rm mb pol : Nat} {rs : List Nat} {y : BitVec 64}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor true false dst 0 (.reg rm) (rs.map Opnd.reg) mb 0 none .tile (some (.reg pol))))
      e o)
    (hrm : t.regs rm = some (.ptr 64 true (.param (paramName (mapFin i).val)) 0))
    (hdst : t.regs dst = some (.bits 32 (W (P.sharedBase + 18048 * (tt % 3) + dstAbs i))))
    (hmb : t.regs mb = some (.bits 32 (W (P.sharedBase + 98304 + 8 * (tt % 3)))))
    (hpol : t.regs pol = some (.bits 64 y))
    (hcs : List.Forall₂ (fun r v => t.regs r = some (.bits 32 (W v))) rs (coords P g tt i)) :
    e = ⟨pc, .tensorIssue (P.objectBase (mapFin i)) (tileLoad P L g tt i)⟩ := by
  have hs := shared_lt hpre
  have ha := hpre.sharedAlignment
  have h3 : tt % 3 < 3 := Nat.mod_lt _ (by decide)
  obtain ⟨hd1, hd2⟩ := dstAbs_ok i hi
  exact (tensorLoad_event hpre hg (mapName i hi) hf hrm hdst (by omega) (by omega) hmb (by omega)
    (by omega) hpol (forall₂_and hcs (coords_lt hpre hg ht i hi))
    (hcs.length_eq.trans (coords_len P g tt i hi)) (coords_box P g tt i hi)).1

/-- **One good step from a position**: the event is the closed-form event, the machine has a
successor state, and that state is a successor of the position. -/
@[expose]
def Good (P : Params) (L : Launch) (g : Nat) (pos : Pos) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (e : Event) : Prop :=
  Ev P L g pos e ∧ ∃ d', Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some d') ∧
    Succ P g pos (ledEv L (g / L.block) e) d'

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end

end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32)

section

public section

/-! # The reference invariant of the Producer phase is kept: the sites outside the load family

One lemma per site that is not one of the 207 tensor loads followed by another load of the same
tile body (those are generated: `StepsA.lean`, `StepsB.lean`, `StepsC.lean`): from the invariant
at the site (`RefAt`), the state that the generated transition function gives is a successor
(`Succ`): at a position of the phase with its invariant, or at the phase's exit, and the ledger
there is the ledger of the site plus the ledger of the site's event.

* `st_entry`: the `bar.sync 0` at instruction 1402. A lane other than lane 0 of the load warp
  goes to the exit; the load leader goes to the first tail poll (no tile), to the poll of the
  remainder body (one tile) or to the poll of the unrolled loop (two tiles or more).
* `st_poll_no`, `st_poll0`, `st_poll1`, `st_poll2`: a failed poll stays; a successful poll goes
  to the arrival (the leader always arrives: it is the elected lane).
* `st_arrive0`, `st_arrive1`, `st_arrive2`: the arrival goes to the first load of the body, past
  the two breakpoints of the lane-0 check; the stage-level registers of the body are computed
  here.
* `st_last0`, `st_last1`, `st_last2`: the last load of a body. After copy 0: the poll of
  copy 1. After copy 1: the loop's back edge (the poll of copy 0 at base index `u + 2`), or the
  remainder, or the tail, past the breakpoint at instruction 2075. After copy 2: the tail.
* `st_tail_no`, `st_tail0`, `st_tail1`, `st_tail2`: the three polls of the tail; the last one
  leaves the phase.

Every proof has the same parts: the facts of the old position as a conjunction of equations
(`simp only [AtPos, …] at h`), the closed forms of the launch words and of the arithmetic
(`Arith.lean`) as rewrite rules, the decided branch conditions, then `prod_pos` (unfold the
transition function, read the rewritten file at literal registers, rewrite, normalize the
32-bit arithmetic) and `prod_close` (equalities between words whose numbers are equal by linear
arithmetic). No breakpoint site is a successor: in each proof the conditions in front of the
breakpoints are decided (`%p1 = false`, `%p2 = true`, `%p87 = false`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup (cu ft)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

theorem tile_0 (u : Nat) : tile 0 u = u := rfl
theorem tile_1 (u : Nat) : tile 1 u = u + 1 := rfl
theorem tile_2 (u : Nat) : tile 2 u = u := rfl

/-- `prod_pos [lemmas]`: the register facts of the successor. -/
syntax "prod_pos" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| prod_pos [$ls,*]) => `(tactic| (
      ref_facts [AtPos, Lead, Loop, Rem, Body, LoadAt, Consts, tile, dstReg, c0Reg, dstAbs, c0Tab,
        tile_0, tile_1, tile_2, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, true_implies,
        false_implies, Bool.not_false, Bool.not_true, Bool.or_false, Bool.false_or, Bool.or_true,
        Bool.true_or, decide_true, decide_false, cmpLit, $ls,*]))

/-- `prod_close`: the goals `prod_pos` leaves: a conjunction of equations between words of
numbers that are equal by linear arithmetic, and pure facts about the indices. -/
macro "prod_close" : tactic => `(tactic| all_goals (
  (try (repeat' apply And.intro)) <;>
    (first | rfl | omega | (congr 1; omega) | (congr 2; omega))))

/-- The load leader is lane 0 of warp 4. -/
theorem tid_128_iff {g : Nat} : tid g = 128 ↔ warp g = 4 ∧ lane g = 0 := by
  unfold warp tid lane; omega

/-- The comparison `setp.lt.s32 %p, %r8, 1`: the sequence is empty. -/
theorem len_lt1 {n : Nat} (hn : n < 2 ^ 31) : scmpi .lt .s (W n) 1 = decide (n < 1) := by
  rw [Ref.compare_s_word_imm _ (by decide) (by decide)]
  exact scmp_lt_W hn (by decide)

/-- The comparison `setp.lt.u32 %p, %r8, 17`: the sequence has one tile at most. -/
theorem len_lt17 {n : Nat} (hn : n < 2 ^ 31) : scmpi .lt .u (W n) 17 = decide (n < 17) := by
  rw [Ref.compare_u_word_imm .lt (by omega) (by decide) (by decide)]
  rfl

/-! ### The entry -/

theorem st_entry (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warp g = 4)
    (h : RefAt P g .entry ⟨.bar 5, w, p, x⟩) :
    Succ P g .entry dBar (after_bar_5 L g ⟨.bar 5, w, p, x⟩) := by
  obtain ⟨-, h⟩ := h
  simp only [AtPos, Startup.Scan] at h
  have hs := shared_lt hpre
  have e1 := sharedWord hpre
  have e2 := tidWord (g := g) hpre
  have hlen := len_le hpre g
  have htot := Startup.total_lt hpre
  have c31 : scmpi .ne .b (andi (W (tid g)) 224) 128 = false := by
    rw [tid_and224]; simp [hw]
  by_cases hl : lane g = 0
  · have ht : tid g = 128 := tid_128_iff.mpr ⟨hw, hl⟩
    have c32 : scmpi .eq .b (W 1) 0 = false := by decide
    have e2' : sreg ((L.tidOf g).get .x) = W 128 := by rw [e2, ht]
    have e3 := ctaidY hpre hg
    have e4 := tilesParam hpre
    have e5 := scaleWord hpre
    have e6 := slotBase_word hpre hg
    have e7 := totalParam hpre
    have c35 : scmpi .eq .b (andi (W 128) 31) 0 = true := by decide
    have c34 := len_lt1 (n := P.length (seqOf P g)) (by omega)
    have c36 := len_lt17 (n := P.length (seqOf P g)) (by omega)
    by_cases h0 : P.length (seqOf P g) < 1
    · have hT : tilesOf P g = 0 := by simp only [tilesOf, tiles]; omega
      refine .inl ⟨.tail 0, ⟨?_, ?_⟩, led_entry_tail ht hT⟩
      · ref_site [after_bar_5, h, hl, c31, c32, c34, h0, decide_true, Bool.not_false,
          Bool.or_false]
      · prod_pos [after_bar_5, h, hl, ht, hT, c31, c32, c34, h0, e1, i32_zero_stage, shl3,
          emptyAddr hpre, par_zero]
        prod_close
    · by_cases h17 : P.length (seqOf P g) < 17
      · have hT : tilesOf P g = 1 := by simp only [tilesOf, tiles]; omega
        refine .inl ⟨.poll 2 0, ⟨?_, ?_⟩, led_entry_poll ht 2 (by decide)⟩
        · ref_site [after_bar_5, tail_1412, h, hl, c31, c32, c34, c36, h0, h17, decide_true,
            decide_false, Bool.not_false, Bool.or_false]
        · prod_pos [after_bar_5, tail_1412, h, hl, ht, hT, c31, c32, c34, c36, h0, h17, e1, e2',
            e3, e4, e5, e6, c35, i32_zero_stage, shl3, emptyAddr hpre, par_zero]
          prod_close
      · have hT : 2 ≤ tilesOf P g := by simp only [tilesOf, tiles]; omega
        refine .inl ⟨.poll 0 0, ⟨?_, ?_⟩, led_entry_poll ht 0 (by decide)⟩
        · ref_site [after_bar_5, tail_1412, tail_1436, h, hl, c31, c32, c34, c36, h0, h17,
            decide_true, decide_false, Bool.not_false, Bool.or_false]
        · prod_pos [after_bar_5, tail_1412, tail_1436, h, hl, ht, c31, c32, c34, c36, h0, h17,
            e1, e2', e3, e4, e5, e6, e7, c35, i32_zero_stage, shl3, emptyAddr hpre, par_zero]
          prod_close
  · have ht : tid g ≠ 128 := fun h' => hl (tid_128_iff.mp h').2
    have hr := (warp_eq4_iff g).mp hw
    have c32 : scmpi .eq .b (W 0) 0 = true := by decide
    have c48 : scmpi .lt .u (W (tid g)) 128 = false := by rw [tid_lt128]; simp; omega
    have c49 : scmpi .lt .u (W (tid g)) 160 = true := by rw [tid_lt160]; simp; omega
    have c77 : scmpi .gt .u (W (tid g)) 127 = true := by
      rw [Ref.compare_u_word_imm .gt (by omega) (by decide) (by decide)]
      exact decide_eq_true (show 127 < tid g by omega)
    refine .inr ⟨⟨?_, ?_, ?_, ?_⟩, led_entry_exit ht⟩ <;>
      file_simp [after_bar_5, h, hl, c31, c32, e2, c48, c49, c77, ↓reduceIte, Bool.false_or,
        Arith32.sel, cmpLit, Bool.false_eq_true]

/-! ### Polls and arrivals of the three copies -/

/-- A failed poll stays at the poll. -/
theorem st_poll_no (c : Fin 3) (u : Nat) {d : D} (h : RefAt P g (.poll c u) d) :
    Succ P g (.poll c u) dNone d :=
  .inl ⟨.poll c u, h, led_poll_no _⟩

theorem st_poll0 (hpre : Pre P L mem0) {u : Nat}
    (h : RefAt P g (.poll 0 u) ⟨.mbarWait 1, w, p, x⟩) :
    Succ P g (.poll 0 u) (dPoll (tile 0 u % 3))
      (after_mbarWait_1 L g ⟨.mbarWait 1, w, p, x⟩ true) := by
  obtain ⟨-, h⟩ := h
  simp only [AtPos, finVal, Lead, Loop] at h
  have e1 := sharedWord hpre
  refine .inl ⟨.arrive 0 u, ⟨?_, ?_⟩, led_poll 0 u⟩
  · ref_site [after_mbarWait_1, h]
  · prod_pos [after_mbarWait_1, h, e1, fullAddr hpre]
    prod_close

theorem st_poll1 (hpre : Pre P L mem0) {u : Nat}
    (h : RefAt P g (.poll 1 u) ⟨.mbarWait 2, w, p, x⟩) :
    Succ P g (.poll 1 u) (dPoll (tile 1 u % 3))
      (after_mbarWait_2 L g ⟨.mbarWait 2, w, p, x⟩ true) := by
  obtain ⟨-, h⟩ := h
  simp only [AtPos, finVal, Lead, Loop] at h
  have e1 := sharedWord hpre
  refine .inl ⟨.arrive 1 u, ⟨?_, ?_⟩, led_poll 1 u⟩
  · ref_site [after_mbarWait_2, h]
  · prod_pos [after_mbarWait_2, h, e1, fullAddr hpre]
    prod_close

theorem st_poll2 (hpre : Pre P L mem0) {u : Nat}
    (h : RefAt P g (.poll 2 u) ⟨.mbarWait 3, w, p, x⟩) :
    Succ P g (.poll 2 u) (dPoll (tile 2 u % 3))
      (after_mbarWait_3 L g ⟨.mbarWait 3, w, p, x⟩ true) := by
  obtain ⟨-, h⟩ := h
  simp only [AtPos, finVal, Lead, Rem] at h
  have e1 := sharedWord hpre
  refine .inl ⟨.arrive 2 u, ⟨?_, ?_⟩, led_poll 2 u⟩
  · ref_site [after_mbarWait_3, h]
  · prod_pos [after_mbarWait_3, h, e1, fullAddr hpre]
    prod_close

theorem st_arrive0 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.arrive 0 u) ⟨.mbarArrive 1, w, p, x⟩) :
    Succ P g (.arrive 0 u) (dArr (tile 0 u % 3))
      (after_mbarArrive_1 L g ⟨.mbarArrive 1, w, p, x⟩) := by
  obtain ⟨-, h⟩ := h
  simp only [AtPos, finVal, Lead, Loop] at h
  have hs := shared_lt hpre
  have e1 := sharedWord hpre
  have e3 := ctaidY hpre hg
  have hsl := slotBase_lt hpre hg
  have hsr := hpre.slotsRange
  have tw := token_word hpre (g := g) (t := u) (by omega)
  refine .inl ⟨.load 0 u 0, ⟨?_, ?_⟩, led_arrive 0 u⟩
  · ref_site [after_mbarArrive_1, h, Bool.not_false]
  · prod_pos [after_mbarArrive_1, h, e1, e3, tw, shl3, fullAddr hpre, bufBase hpre]
    prod_close

theorem st_arrive1 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.arrive 1 u) ⟨.mbarArrive 2, w, p, x⟩) :
    Succ P g (.arrive 1 u) (dArr (tile 1 u % 3))
      (after_mbarArrive_2 L g ⟨.mbarArrive 2, w, p, x⟩) := by
  obtain ⟨-, h⟩ := h
  simp only [AtPos, finVal, Lead, Loop] at h
  have hs := shared_lt hpre
  have e1 := sharedWord hpre
  have e3 := ctaidY hpre hg
  have hsl := slotBase_lt hpre hg
  have hsr := hpre.slotsRange
  have htk := token_lt hpre (g := g) (t := u + 1) (by omega)
  have htot := Startup.total_lt hpre
  have tw := token_word hpre (g := g) (t := u) (by omega)
  refine .inl ⟨.load 1 u 0, ⟨?_, ?_⟩, led_arrive 1 u⟩
  · ref_site [after_mbarArrive_2, h]
  · prod_pos [after_mbarArrive_2, h, e1, e3, tw, shl3, fullAddr hpre, bufBase hpre]
    prod_close

theorem st_arrive2 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.arrive 2 u) ⟨.mbarArrive 3, w, p, x⟩) :
    Succ P g (.arrive 2 u) (dArr (tile 2 u % 3))
      (after_mbarArrive_3 L g ⟨.mbarArrive 3, w, p, x⟩) := by
  obtain ⟨-, h⟩ := h
  simp only [AtPos, finVal, Lead, Rem] at h
  have hs := shared_lt hpre
  have e1 := sharedWord hpre
  have e3 := ctaidY hpre hg
  have e7 := totalParam hpre
  have hsl := slotBase_lt hpre hg
  have hsr := hpre.slotsRange
  have tw := token_word hpre (g := g) (t := u) (by omega)
  refine .inl ⟨.load 2 u 0, ⟨?_, ?_⟩, led_arrive 2 u⟩
  · ref_site [after_mbarArrive_3, tail_1883, h, Bool.not_false]
  · prod_pos [after_mbarArrive_3, tail_1883, h, e1, e3, e7, tw, shl3, fullAddr hpre,
      bufBase hpre]
    prod_close

/-! ### The last load of each copy -/

set_option hygiene false in
/-- `load_facts`: the facts of a load position as a conjunction of equations. -/
macro "load_facts" : tactic => `(tactic| (
  simp only [AtPos, PTX.Kernels.FlashKdaFwd.Proof.Ref.finVal, Lead, Loop, Rem, Body, LoadAt,
    Consts, tile_0, tile_1, tile_2, dstReg, c0Reg, dstAbs, c0Tab,
    PTX.Kernels.FlashKdaFwd.Proof.Ref.getLit, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff,
    true_implies, false_implies] at h))

/-- `load_step [after]`: the step of a tensor load that is followed by another load of the same
tile body (the generated lemmas of `StepsA.lean`, `StepsB.lean`, `StepsC.lean`): the transition
`after` writes the destination and the first coordinate of the next load. -/
syntax "load_step" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| load_step [$ls,*]) => `(tactic| (
      obtain ⟨-, h⟩ := h
      have hs := shared_lt hpre
      load_facts
      refine ⟨rfl, ?_⟩
      prod_pos [$ls,*, h, scale_shl3, scale_shl4, scale_shl5, scale_shl6]
      prod_close))

theorem st_last0 (hpre : Pre P L mem0) {u : Nat}
    (h : RefAt P g (.load 0 u 69) ⟨.tensorCopy 85, w, p, x⟩) :
    Succ P g (.load 0 u 69) (dIss (tile 0 u % 3))
      (after_tensorCopy_85 L g ⟨.tensorCopy 85, w, p, x⟩) := by
  obtain ⟨-, h⟩ := h
  load_facts
  refine .inl ⟨.poll 1 u, ⟨rfl, ?_⟩, led_last_0 u⟩
  prod_pos [after_tensorCopy_85, h, stage_word, par_word, shl3, emptyAddr hpre]
  prod_close

theorem st_last1 (hpre : Pre P L mem0) {u : Nat}
    (h : RefAt P g (.load 1 u 69) ⟨.tensorCopy 155, w, p, x⟩) :
    Succ P g (.load 1 u 69) (dIss (tile 1 u % 3))
      (after_tensorCopy_155 L g ⟨.tensorCopy 155, w, p, x⟩) := by
  obtain ⟨-, h⟩ := h
  load_facts
  have e1 := sharedWord hpre
  have hT := tiles_lt hpre g
  have sw : sel (scmpi .eq .b (addi (W ((u + 1) % 3)) 1) 3) (i32 0)
      (addi (W ((u + 1) % 3)) 1) = W ((u + 2) % 3) := stage_word (u + 1)
  have pw : xor32 (W (par (u + 1)))
      (sel (scmpi .eq .b (addi (W ((u + 1) % 3)) 1) 3) (i32 1) (i32 0)) = W (par (u + 2)) :=
    par_word (u + 1)
  have a2 := Startup.addi2 (a := u) (by omega)
  have mx := maxTiles (T := tilesOf P g) (by omega) hT
  have ev := evenTiles hT
  have od := oddTiles hT
  have c40 := Startup.cmp_ne (a := u + 2) (b := tilesOf P g - tilesOf P g % 2) (by omega)
    (by omega)
  have c41 := Startup.cmp_ne0 (a := tilesOf P g % 2) (by omega)
  by_cases hne : u + 2 ≠ tilesOf P g - tilesOf P g % 2
  · have c40t := c40.trans (decide_eq_true hne)
    refine .inl ⟨.poll 0 (u + 2), ⟨?_, ?_⟩, led_last_1 0 (by decide) u⟩
    · ref_site [after_tensorCopy_155, h, a2, mx, ev, c40t]
    · prod_pos [after_tensorCopy_155, h, e1, sw, pw, a2, mx, ev, c40t, shl3, emptyAddr hpre]
      prod_close
  · have c40f := c40.trans (decide_eq_false hne)
    by_cases hodd : tilesOf P g % 2 ≠ 0
    · have c41t := c41.trans (decide_eq_true hodd)
      refine .inl ⟨.poll 2 (u + 2), ⟨?_, ?_⟩, led_last_1 2 (by decide) u⟩
      · ref_site [after_tensorCopy_155, h, a2, mx, ev, od, c40f, c41t, Bool.not_true]
      · prod_pos [after_tensorCopy_155, h, e1, sw, pw, a2, mx, ev, od, c40f, c41t, shl3,
          emptyAddr hpre]
        prod_close
    · have c41f := c41.trans (decide_eq_false hodd)
      have heq : u + 2 = tilesOf P g - tilesOf P g % 2 := not_not.mp hne
      have hev : tilesOf P g % 2 = 0 := not_not.mp hodd
      have hTu : tilesOf P g = u + 2 := by omega
      refine .inl ⟨.tail 0, ⟨?_, ?_⟩, led_last_1_tail u hTu⟩
      · ref_site [after_tensorCopy_155, h, a2, mx, ev, od, c40f, c41f, Bool.not_false]
      · prod_pos [after_tensorCopy_155, h, e1, sw, pw, a2, mx, ev, od, c40f, c41f, shl3,
          emptyAddr hpre]
        prod_close

theorem st_last2 (hpre : Pre P L mem0) {u : Nat}
    (h : RefAt P g (.load 2 u 69) ⟨.tensorCopy 225, w, p, x⟩) :
    Succ P g (.load 2 u 69) (dIss (tile 2 u % 3))
      (after_tensorCopy_225 L g ⟨.tensorCopy 225, w, p, x⟩) := by
  obtain ⟨-, h⟩ := h
  load_facts
  have e1 := sharedWord hpre
  have hTu : tilesOf P g = u + 1 := by omega
  refine .inl ⟨.tail 0, ⟨?_, ?_⟩, led_last_2 u hTu⟩
  · ref_site [after_tensorCopy_225, h, Bool.not_false]
  · prod_pos [after_tensorCopy_225, h, e1, stage_word, par_word, shl3, emptyAddr hpre]
    prod_close

/-! ### The tail -/

/-- A failed poll of the tail stays at the poll. -/
theorem st_tail_no (j : Fin 3) {d : D} (h : RefAt P g (.tail j) d) :
    Succ P g (.tail j) dNone d :=
  .inl ⟨.tail j, h, led_poll_no _⟩

theorem st_tail0 (hpre : Pre P L mem0) (h : RefAt P g (.tail 0) ⟨.mbarWait 4, w, p, x⟩) :
    Succ P g (.tail 0) (dPoll ((tilesOf P g + 0) % 3))
      (after_mbarWait_4 L g ⟨.mbarWait 4, w, p, x⟩ true) := by
  obtain ⟨-, h⟩ := h
  simp only [AtPos, finVal] at h
  refine .inl ⟨.tail 1, ⟨rfl, ?_⟩, led_tail 0 (by decide)⟩
  prod_pos [after_mbarWait_4, h, stage_word, par_word, shl3, emptyAddr hpre]
  prod_close

theorem st_tail1 (hpre : Pre P L mem0) (h : RefAt P g (.tail 1) ⟨.mbarWait 5, w, p, x⟩) :
    Succ P g (.tail 1) (dPoll ((tilesOf P g + 1) % 3))
      (after_mbarWait_5 L g ⟨.mbarWait 5, w, p, x⟩ true) := by
  obtain ⟨-, h⟩ := h
  simp only [AtPos, finVal] at h
  have sw : sel (scmpi .eq .b (addi (W ((tilesOf P g + 1) % 3)) 1) 3) (i32 0)
      (addi (W ((tilesOf P g + 1) % 3)) 1) = W ((tilesOf P g + 2) % 3) :=
    stage_word (tilesOf P g + 1)
  have pw : xor32 (W (par (tilesOf P g + 1)))
      (sel (scmpi .eq .b (addi (W ((tilesOf P g + 1) % 3)) 1) 3) (i32 1) (i32 0)) =
      W (par (tilesOf P g + 2)) := par_word (tilesOf P g + 1)
  refine .inl ⟨.tail 2, ⟨rfl, ?_⟩, led_tail 1 (by decide)⟩
  prod_pos [after_mbarWait_5, h, sw, pw, shl3, emptyAddr hpre]
  prod_close

/-- **The last poll of the tail leaves the phase.** -/
theorem st_tail2 (hpre : Pre P L mem0) (h : RefAt P g (.tail 2) ⟨.mbarWait 6, w, p, x⟩) :
    Succ P g (.tail 2) (dPoll ((tilesOf P g + 2) % 3))
      (after_mbarWait_6 L g ⟨.mbarWait 6, w, p, x⟩ true) := by
  obtain ⟨-, h⟩ := h
  simp only [AtPos, finVal] at h
  have ht := h.1
  have hl : lane g = 0 := (tid_128_iff.mp ht).2
  have e2 : sreg ((L.tidOf g).get .x) = W 128 := by rw [tidWord hpre, ht]
  have c48 : scmpi .lt .u (W 128) 128 = false := by decide
  have c49 : scmpi .lt .u (W 128) 160 = true := by decide
  have c77 : scmpi .gt .u (W 128) 127 = true := by decide
  refine .inr ⟨⟨?_, ?_, ?_, ?_⟩, led_tail_exit ht⟩ <;>
    file_simp [after_mbarWait_6, h, hl, ht, e2, c48, c49, c77, ↓reduceIte, Arith32.sel, cmpLit,
      Bool.false_eq_true]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32)

section

public section

/-! # One step of the Producer phase: event, successor and ledger together

`Good P L g pos w p x e` says that a position is good for the event `e` fired at it: the
thread machine has a successor state for `e` (it neither stops following the thread nor declares
it dead), and that state is a successor of the position (`Succ`) with the ledger advanced by the
ledger of `e` (`ledEv`). This file proves it for every position that is not a tensor load
(`good_entry`, `good_poll0` … `good_tail2`) and gives the two forms the generated case analysis
of the 210 load sites uses (`good_issue` for a load followed by a load of the same body,
`good_plain` with `ledEv_issue` for the last load of a body).

The ledger of an event in closed form: `ledEv_bar`, `ledEv_poll` (a successful poll of the
"empty" mbarrier of a stage counts for that stage only: the eleven mbarriers of a block are
distinct), `ledEv_fail`, `ledEv_arrive`, `ledEv_issue`. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence
open PTX.Kernels.FlashKdaFwd.Proof.Ref.Startup (cu ft)
open PTX.Kernels.FlashKdaFwd.Protocol (Bar)

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}
  {t : TState} {ins : Instr} {e : Event} {o : Option TState}

theorem good_plain {pos : Pos} {δ : Led} {aft : D} (hev : Ev P L g pos e)
    (hnx : Thread.next L g ⟨pos.site, w, p, x⟩ e = some (some aft)) (h : Succ P g pos δ aft)
    (hδ : ledEv L (g / L.block) e = δ) : Good P L g pos w p x e :=
  ⟨hev, aft, hnx, hδ ▸ h⟩

/-! ### The ledger of an event -/

theorem emptyLoc_inj {c : Nat} {s s' : Fin 3} : emptyLoc L c s = emptyLoc L c s' ↔ s = s' :=
  ⟨fun h => by cases (Bar.loc_inj h).1; rfl, fun h => h ▸ rfl⟩

theorem fullLoc_inj {c : Nat} {s s' : Fin 3} : fullLoc L c s = fullLoc L c s' ↔ s = s' :=
  ⟨fun h => by cases (Bar.loc_inj h).1; rfl, fun h => h ▸ rfl⟩

theorem empty_ne_full {c : Nat} {s s' : Fin 3} : emptyLoc L c s ≠ fullLoc L c s' := fun h => by
  cases (Bar.loc_inj h).1

theorem stage_eq (tt : Nat) (k : Fin 3) : stage tt = k ↔ tt % 3 = k.val := by
  simp only [stage, Fin.ext_iff]

theorem ledEv_bar (pc : Nat) : ledEv L (g / L.block) ⟨pc, .bar 0 none .sync⟩ = dBar := rfl

theorem ledEv_fail (pc q : Nat) (m : Loc) (acq : Bool) (sc : MbarScope) :
    ledEv L (g / L.block) ⟨pc, .wait m q false acq sc⟩ = dNone := rfl

theorem ledEv_poll (pc q tt : Nat) (acq : Bool) (sc : MbarScope) :
    ledEv L (g / L.block) ⟨pc, .wait (emptyLoc L (g / L.block) (stage tt)) q true acq sc⟩ =
      dPoll (tt % 3) := by
  simp only [ledEv, dPoll, Execution.isBarId, Startup.isInit, Startup.isArr, Startup.isIssue,
    Startup.isOkPoll, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, issuesTo,
    decide_eq_true_eq, emptyLoc_inj, stage_eq, Bool.false_eq_true, ↓reduceIte, Led.mk.injEq,
    true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> rfl

theorem ledEv_arrive (pc tx n tt : Nat) (rel : Bool) (sc : MbarScope) :
    ledEv L (g / L.block) ⟨pc, .arrive (fullLoc L (g / L.block) (stage tt)) tx n rel sc⟩ =
      dArr (tt % 3) := by
  simp only [ledEv, dArr, Execution.isBarId, Startup.isInit, Startup.isArr, Startup.isIssue,
    Startup.isOkPoll, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, issuesTo,
    decide_eq_true_eq, fullLoc_inj, stage_eq, Bool.false_eq_true, ↓reduceIte, Led.mk.injEq,
    true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> rfl

theorem ledEv_issue (hpre : Pre P L mem0) {c : Fin 3} {u : Nat} {i : Fin 70}
    (hev : Ev P L g (.load c u i) e) : ledEv L (g / L.block) e = dIss (tile c u % 3) := by
  rw [show e = _ from hev]
  simp only [ledEv, dIss, Execution.isBarId, Startup.isInit, Startup.isArr, Startup.isIssue,
    Startup.isOkPoll, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, issuesTo, tileLoad,
    loadSpec_mbar, fullLoc_eq hpre, decide_eq_true_eq, fullLoc_inj, stage_eq,
    Bool.false_eq_true, ↓reduceIte, Led.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- **A tensor load followed by another load of the same body.** -/
theorem good_issue (hpre : Pre P L mem0) {c : Fin 3} {u : Nat} {i : Fin 70}
    (hi : i.val + 1 < 70) {aft : D} (hev : Ev P L g (.load c u i) e)
    (hnx : Thread.next L g ⟨(Pos.load c u i).site, w, p, x⟩ e = some (some aft))
    (hst : RefAt P g (.load c u ⟨i.val + 1, hi⟩) aft) : Good P L g (.load c u i) w p x e :=
  good_plain hev hnx (.inl ⟨_, hst, led_load c u i hi⟩) (ledEv_issue hpre hev)

/-! ### The positions that are no tensor loads -/

theorem good_entry (hpre : Pre P L mem0) (hg : g < L.threads) (hw : warp g = 4)
    (h : RefAt P g .entry ⟨.bar 5, w, p, x⟩) (hc : kernel.code[(Site.bar 5).pc]? = some ins)
    (hf : Fires (Site.bar 5).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g .entry w p x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have hev : e = ⟨1402, .bar 0 none .sync⟩ := hf.1
  subst hev
  exact good_plain rfl (next_bar_5 w p x _) (st_entry hpre hg hw h) (ledEv_bar _)

/-- A poll: a failed one stays, a successful one is the step `hok`. -/
theorem good_wait {pos : Pos} {pc q tt : Nat} {aft : Bool → D}
    (hev : ∃ ok, e = ⟨pc, .wait (emptyLoc L (g / L.block) (stage tt)) q ok true .cta⟩)
    (hpos : (∃ ok, e = ⟨pc, .wait (emptyLoc L (g / L.block) (stage tt)) q ok true .cta⟩) →
      Ev P L g pos e)
    (hnx : ∀ ok, Thread.next L g ⟨pos.site, w, p, x⟩
      ⟨pc, .wait (emptyLoc L (g / L.block) (stage tt)) q ok true .cta⟩ = some (some (aft ok)))
    (hno : Succ P g pos dNone (aft false)) (hok : Succ P g pos (dPoll (tt % 3)) (aft true)) :
    Good P L g pos w p x e := by
  have hE := hpos hev
  obtain ⟨ok, rfl⟩ := hev
  cases ok
  · exact good_plain hE (hnx false) hno (ledEv_fail _ _ _ _ _)
  · exact good_plain hE (hnx true) hok (ledEv_poll _ _ _ _ _)

theorem good_poll0 (hpre : Pre P L mem0) {u : Nat}
    (h : RefAt P g (.poll 0 u) ⟨.mbarWait 1, w, p, x⟩)
    (hat : (code L g).AtD ⟨.mbarWait 1, w, p, x⟩ t)
    (hc : kernel.code[(Site.mbarWait 1).pc]? = some ins)
    (hf : Fires (Site.mbarWait 1).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.poll 0 u) w p x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 670) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 2104) (by lit_mem) (n := 32) rfl
  have hh := h.pos
  simp only [AtPos, finVal, Lead, Loop] at hh
  simp only [hh] at r1 r2
  exact good_wait (ev_poll hpre hf r1 r2) id (fun ok => next_mbarWait_1 w p x _)
    (st_poll_no 0 u h) (st_poll0 hpre h)

theorem good_poll1 (hpre : Pre P L mem0) {u : Nat}
    (h : RefAt P g (.poll 1 u) ⟨.mbarWait 2, w, p, x⟩)
    (hat : (code L g).AtD ⟨.mbarWait 2, w, p, x⟩ t)
    (hc : kernel.code[(Site.mbarWait 2).pc]? = some ins)
    (hf : Fires (Site.mbarWait 2).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.poll 1 u) w p x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 785) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 786) (by lit_mem) (n := 32) rfl
  have hh := h.pos
  simp only [AtPos, finVal, Lead, Loop] at hh
  simp only [hh] at r1 r2
  exact good_wait (ev_poll hpre hf r1 r2) id (fun ok => next_mbarWait_2 w p x _)
    (st_poll_no 1 u h) (st_poll1 hpre h)

theorem good_poll2 (hpre : Pre P L mem0) {u : Nat}
    (h : RefAt P g (.poll 2 u) ⟨.mbarWait 3, w, p, x⟩)
    (hat : (code L g).AtD ⟨.mbarWait 3, w, p, x⟩ t)
    (hc : kernel.code[(Site.mbarWait 3).pc]? = some ins)
    (hf : Fires (Site.mbarWait 3).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.poll 2 u) w p x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 923) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 2104) (by lit_mem) (n := 32) rfl
  have hh := h.pos
  simp only [AtPos, finVal, Lead, Rem] at hh
  simp only [hh] at r1 r2
  exact good_wait (ev_poll hpre hf r1 r2) id (fun ok => next_mbarWait_3 w p x _)
    (st_poll_no 2 u h) (st_poll2 hpre h)

theorem good_arrive0 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.arrive 0 u) ⟨.mbarArrive 1, w, p, x⟩)
    (hat : (code L g).AtD ⟨.mbarArrive 1, w, p, x⟩ t)
    (hc : kernel.code[(Site.mbarArrive 1).pc]? = some ins)
    (hf : Fires (Site.mbarArrive 1).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.arrive 0 u) w p x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 676) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 675) (by lit_mem) (n := 32) rfl
  have hh := h.pos
  simp only [AtPos, finVal, Lead, Loop] at hh
  simp only [hh] at r1 r2
  obtain rfl := ev_arrive hpre hf r1 r2
  exact good_plain rfl (next_mbarArrive_1 w p x _) (st_arrive0 hpre hg h) (ledEv_arrive _ _ _ _ _ _)

theorem good_arrive1 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.arrive 1 u) ⟨.mbarArrive 2, w, p, x⟩)
    (hat : (code L g).AtD ⟨.mbarArrive 2, w, p, x⟩ t)
    (hc : kernel.code[(Site.mbarArrive 2).pc]? = some ins)
    (hf : Fires (Site.mbarArrive 2).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.arrive 1 u) w p x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 800) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 799) (by lit_mem) (n := 32) rfl
  have hh := h.pos
  simp only [AtPos, finVal, Lead, Loop] at hh
  simp only [hh] at r1 r2
  obtain rfl := ev_arrive hpre hf r1 r2
  exact good_plain rfl (next_mbarArrive_2 w p x _) (st_arrive1 hpre hg h) (ledEv_arrive _ _ _ _ _ _)

theorem good_arrive2 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.arrive 2 u) ⟨.mbarArrive 3, w, p, x⟩)
    (hat : (code L g).AtD ⟨.mbarArrive 3, w, p, x⟩ t)
    (hc : kernel.code[(Site.mbarArrive 3).pc]? = some ins)
    (hf : Fires (Site.mbarArrive 3).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.arrive 2 u) w p x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 929) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 928) (by lit_mem) (n := 32) rfl
  have hh := h.pos
  simp only [AtPos, finVal, Lead, Rem] at hh
  simp only [hh] at r1 r2
  obtain rfl := ev_arrive hpre hf r1 r2
  exact good_plain rfl (next_mbarArrive_3 w p x _) (st_arrive2 hpre hg h) (ledEv_arrive _ _ _ _ _ _)

theorem good_tail0 (hpre : Pre P L mem0) (h : RefAt P g (.tail 0) ⟨.mbarWait 4, w, p, x⟩)
    (hat : (code L g).AtD ⟨.mbarWait 4, w, p, x⟩ t)
    (hc : kernel.code[(Site.mbarWait 4).pc]? = some ins)
    (hf : Fires (Site.mbarWait 4).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.tail 0) w p x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1047) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 2104) (by lit_mem) (n := 32) rfl
  have hh := h.pos
  simp only [AtPos, finVal] at hh
  simp only [hh] at r1 r2
  exact good_wait (tt := tilesOf P g + 0) (ev_poll hpre hf r1 r2) id
    (fun ok => next_mbarWait_4 w p x _) (st_tail_no 0 h) (st_tail0 hpre h)

theorem good_tail1 (hpre : Pre P L mem0) (h : RefAt P g (.tail 1) ⟨.mbarWait 5, w, p, x⟩)
    (hat : (code L g).AtD ⟨.mbarWait 5, w, p, x⟩ t)
    (hc : kernel.code[(Site.mbarWait 5).pc]? = some ins)
    (hf : Fires (Site.mbarWait 5).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.tail 1) w p x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1049) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 1050) (by lit_mem) (n := 32) rfl
  have hh := h.pos
  simp only [AtPos, finVal] at hh
  simp only [hh] at r1 r2
  exact good_wait (ev_poll hpre hf r1 r2) id (fun ok => next_mbarWait_5 w p x _)
    (st_tail_no 1 h) (st_tail1 hpre h)

theorem good_tail2 (hpre : Pre P L mem0) (h : RefAt P g (.tail 2) ⟨.mbarWait 6, w, p, x⟩)
    (hat : (code L g).AtD ⟨.mbarWait 6, w, p, x⟩ t)
    (hc : kernel.code[(Site.mbarWait 6).pc]? = some ins)
    (hf : Fires (Site.mbarWait 6).pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    Good P L g (.tail 2) w p x e := by
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have r1 := reg_w hat (r := 1051) (by lit_mem) (n := 32) rfl
  have r2 := reg_w hat (r := 1052) (by lit_mem) (n := 32) rfl
  have hh := h.pos
  simp only [AtPos, finVal] at hh
  simp only [hh] at r1 r2
  exact good_wait (ev_poll hpre hf r1 r2) id (fun ok => next_mbarWait_6 w p x _)
    (st_tail_no 2 h) (st_tail2 hpre h)

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32)

section

public section

/-! # The Producer invariant is kept by the tensor loads of copy 0 of the tile body

One lemma per tensor load that is followed by another load of the same body (positions 0 to
68; the last load of a body is in `Steps.lean`): from the invariant at position `i`, the state
the generated transition function gives is at position `i + 1`. The transition writes the
destination register and the first-coordinate register of the next load (and, before the loads
of `k_decayed`, the register of the next constant). Every proof is `load_step`
(`Steps.lean`); the step to the load of `beta` (position 16) also uses the closed form of its
coordinate (`beta_word`). The ledger of the step is `led_load` (`Ledger.lean`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

theorem st_load_16 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 0) ⟨.tensorCopy 16, w, p, x⟩) :
    RefAt P g (.load 0 u 1) (after_tensorCopy_16 L g ⟨.tensorCopy 16, w, p, x⟩) := by
  load_step [after_tensorCopy_16]

theorem st_load_17 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 1) ⟨.tensorCopy 17, w, p, x⟩) :
    RefAt P g (.load 0 u 2) (after_tensorCopy_17 L g ⟨.tensorCopy 17, w, p, x⟩) := by
  load_step [after_tensorCopy_17]

theorem st_load_18 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 2) ⟨.tensorCopy 18, w, p, x⟩) :
    RefAt P g (.load 0 u 3) (after_tensorCopy_18 L g ⟨.tensorCopy 18, w, p, x⟩) := by
  load_step [after_tensorCopy_18]

theorem st_load_19 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 3) ⟨.tensorCopy 19, w, p, x⟩) :
    RefAt P g (.load 0 u 4) (after_tensorCopy_19 L g ⟨.tensorCopy 19, w, p, x⟩) := by
  load_step [after_tensorCopy_19]

theorem st_load_20 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 4) ⟨.tensorCopy 20, w, p, x⟩) :
    RefAt P g (.load 0 u 5) (after_tensorCopy_20 L g ⟨.tensorCopy 20, w, p, x⟩) := by
  load_step [after_tensorCopy_20]

theorem st_load_21 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 5) ⟨.tensorCopy 21, w, p, x⟩) :
    RefAt P g (.load 0 u 6) (after_tensorCopy_21 L g ⟨.tensorCopy 21, w, p, x⟩) := by
  load_step [after_tensorCopy_21]

theorem st_load_22 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 6) ⟨.tensorCopy 22, w, p, x⟩) :
    RefAt P g (.load 0 u 7) (after_tensorCopy_22 L g ⟨.tensorCopy 22, w, p, x⟩) := by
  load_step [after_tensorCopy_22]

theorem st_load_23 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 7) ⟨.tensorCopy 23, w, p, x⟩) :
    RefAt P g (.load 0 u 8) (after_tensorCopy_23 L g ⟨.tensorCopy 23, w, p, x⟩) := by
  load_step [after_tensorCopy_23]

theorem st_load_24 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 8) ⟨.tensorCopy 24, w, p, x⟩) :
    RefAt P g (.load 0 u 9) (after_tensorCopy_24 L g ⟨.tensorCopy 24, w, p, x⟩) := by
  load_step [after_tensorCopy_24]

theorem st_load_25 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 9) ⟨.tensorCopy 25, w, p, x⟩) :
    RefAt P g (.load 0 u 10) (after_tensorCopy_25 L g ⟨.tensorCopy 25, w, p, x⟩) := by
  load_step [after_tensorCopy_25]

theorem st_load_26 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 10) ⟨.tensorCopy 26, w, p, x⟩) :
    RefAt P g (.load 0 u 11) (after_tensorCopy_26 L g ⟨.tensorCopy 26, w, p, x⟩) := by
  load_step [after_tensorCopy_26]

theorem st_load_27 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 11) ⟨.tensorCopy 27, w, p, x⟩) :
    RefAt P g (.load 0 u 12) (after_tensorCopy_27 L g ⟨.tensorCopy 27, w, p, x⟩) := by
  load_step [after_tensorCopy_27]

theorem st_load_28 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 12) ⟨.tensorCopy 28, w, p, x⟩) :
    RefAt P g (.load 0 u 13) (after_tensorCopy_28 L g ⟨.tensorCopy 28, w, p, x⟩) := by
  load_step [after_tensorCopy_28]

theorem st_load_29 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 13) ⟨.tensorCopy 29, w, p, x⟩) :
    RefAt P g (.load 0 u 14) (after_tensorCopy_29 L g ⟨.tensorCopy 29, w, p, x⟩) := by
  load_step [after_tensorCopy_29]

theorem st_load_30 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 14) ⟨.tensorCopy 30, w, p, x⟩) :
    RefAt P g (.load 0 u 15) (after_tensorCopy_30 L g ⟨.tensorCopy 30, w, p, x⟩) := by
  load_step [after_tensorCopy_30]

theorem st_load_31 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 15) ⟨.tensorCopy 31, w, p, x⟩) :
    RefAt P g (.load 0 u 16) (after_tensorCopy_31 L g ⟨.tensorCopy 31, w, p, x⟩) := by
  obtain ⟨-, h⟩ := h
  have hs := shared_lt hpre
  load_facts
  have eb := beta_word hpre hg (t := u) (by omega)
  refine ⟨rfl, ?_⟩
  prod_pos [after_tensorCopy_31, h, eb]
  prod_close

theorem st_load_32 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 16) ⟨.tensorCopy 32, w, p, x⟩) :
    RefAt P g (.load 0 u 17) (after_tensorCopy_32 L g ⟨.tensorCopy 32, w, p, x⟩) := by
  load_step [after_tensorCopy_32]

theorem st_load_33 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 17) ⟨.tensorCopy 33, w, p, x⟩) :
    RefAt P g (.load 0 u 18) (after_tensorCopy_33 L g ⟨.tensorCopy 33, w, p, x⟩) := by
  load_step [after_tensorCopy_33]

theorem st_load_34 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 18) ⟨.tensorCopy 34, w, p, x⟩) :
    RefAt P g (.load 0 u 19) (after_tensorCopy_34 L g ⟨.tensorCopy 34, w, p, x⟩) := by
  load_step [after_tensorCopy_34]

theorem st_load_35 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 19) ⟨.tensorCopy 35, w, p, x⟩) :
    RefAt P g (.load 0 u 20) (after_tensorCopy_35 L g ⟨.tensorCopy 35, w, p, x⟩) := by
  load_step [after_tensorCopy_35]

theorem st_load_36 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 20) ⟨.tensorCopy 36, w, p, x⟩) :
    RefAt P g (.load 0 u 21) (after_tensorCopy_36 L g ⟨.tensorCopy 36, w, p, x⟩) := by
  load_step [after_tensorCopy_36]

theorem st_load_37 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 21) ⟨.tensorCopy 37, w, p, x⟩) :
    RefAt P g (.load 0 u 22) (after_tensorCopy_37 L g ⟨.tensorCopy 37, w, p, x⟩) := by
  load_step [after_tensorCopy_37]

theorem st_load_38 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 22) ⟨.tensorCopy 38, w, p, x⟩) :
    RefAt P g (.load 0 u 23) (after_tensorCopy_38 L g ⟨.tensorCopy 38, w, p, x⟩) := by
  load_step [after_tensorCopy_38]

theorem st_load_39 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 23) ⟨.tensorCopy 39, w, p, x⟩) :
    RefAt P g (.load 0 u 24) (after_tensorCopy_39 L g ⟨.tensorCopy 39, w, p, x⟩) := by
  load_step [after_tensorCopy_39]

theorem st_load_40 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 24) ⟨.tensorCopy 40, w, p, x⟩) :
    RefAt P g (.load 0 u 25) (after_tensorCopy_40 L g ⟨.tensorCopy 40, w, p, x⟩) := by
  load_step [after_tensorCopy_40]

theorem st_load_41 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 25) ⟨.tensorCopy 41, w, p, x⟩) :
    RefAt P g (.load 0 u 26) (after_tensorCopy_41 L g ⟨.tensorCopy 41, w, p, x⟩) := by
  load_step [after_tensorCopy_41]

theorem st_load_42 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 26) ⟨.tensorCopy 42, w, p, x⟩) :
    RefAt P g (.load 0 u 27) (after_tensorCopy_42 L g ⟨.tensorCopy 42, w, p, x⟩) := by
  load_step [after_tensorCopy_42]

theorem st_load_43 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 27) ⟨.tensorCopy 43, w, p, x⟩) :
    RefAt P g (.load 0 u 28) (after_tensorCopy_43 L g ⟨.tensorCopy 43, w, p, x⟩) := by
  load_step [after_tensorCopy_43]

theorem st_load_44 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 28) ⟨.tensorCopy 44, w, p, x⟩) :
    RefAt P g (.load 0 u 29) (after_tensorCopy_44 L g ⟨.tensorCopy 44, w, p, x⟩) := by
  load_step [after_tensorCopy_44]

theorem st_load_45 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 29) ⟨.tensorCopy 45, w, p, x⟩) :
    RefAt P g (.load 0 u 30) (after_tensorCopy_45 L g ⟨.tensorCopy 45, w, p, x⟩) := by
  load_step [after_tensorCopy_45]

theorem st_load_46 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 30) ⟨.tensorCopy 46, w, p, x⟩) :
    RefAt P g (.load 0 u 31) (after_tensorCopy_46 L g ⟨.tensorCopy 46, w, p, x⟩) := by
  load_step [after_tensorCopy_46]

theorem st_load_47 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 31) ⟨.tensorCopy 47, w, p, x⟩) :
    RefAt P g (.load 0 u 32) (after_tensorCopy_47 L g ⟨.tensorCopy 47, w, p, x⟩) := by
  load_step [after_tensorCopy_47]

theorem st_load_48 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 32) ⟨.tensorCopy 48, w, p, x⟩) :
    RefAt P g (.load 0 u 33) (after_tensorCopy_48 L g ⟨.tensorCopy 48, w, p, x⟩) := by
  load_step [after_tensorCopy_48]

theorem st_load_49 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 33) ⟨.tensorCopy 49, w, p, x⟩) :
    RefAt P g (.load 0 u 34) (after_tensorCopy_49 L g ⟨.tensorCopy 49, w, p, x⟩) := by
  load_step [after_tensorCopy_49]

theorem st_load_50 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 34) ⟨.tensorCopy 50, w, p, x⟩) :
    RefAt P g (.load 0 u 35) (after_tensorCopy_50 L g ⟨.tensorCopy 50, w, p, x⟩) := by
  load_step [after_tensorCopy_50]

theorem st_load_51 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 35) ⟨.tensorCopy 51, w, p, x⟩) :
    RefAt P g (.load 0 u 36) (after_tensorCopy_51 L g ⟨.tensorCopy 51, w, p, x⟩) := by
  load_step [after_tensorCopy_51]

theorem st_load_52 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 36) ⟨.tensorCopy 52, w, p, x⟩) :
    RefAt P g (.load 0 u 37) (after_tensorCopy_52 L g ⟨.tensorCopy 52, w, p, x⟩) := by
  load_step [after_tensorCopy_52]

theorem st_load_53 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 37) ⟨.tensorCopy 53, w, p, x⟩) :
    RefAt P g (.load 0 u 38) (after_tensorCopy_53 L g ⟨.tensorCopy 53, w, p, x⟩) := by
  load_step [after_tensorCopy_53]

theorem st_load_54 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 38) ⟨.tensorCopy 54, w, p, x⟩) :
    RefAt P g (.load 0 u 39) (after_tensorCopy_54 L g ⟨.tensorCopy 54, w, p, x⟩) := by
  load_step [after_tensorCopy_54]

theorem st_load_55 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 39) ⟨.tensorCopy 55, w, p, x⟩) :
    RefAt P g (.load 0 u 40) (after_tensorCopy_55 L g ⟨.tensorCopy 55, w, p, x⟩) := by
  load_step [after_tensorCopy_55]

theorem st_load_56 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 40) ⟨.tensorCopy 56, w, p, x⟩) :
    RefAt P g (.load 0 u 41) (after_tensorCopy_56 L g ⟨.tensorCopy 56, w, p, x⟩) := by
  load_step [after_tensorCopy_56]

theorem st_load_57 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 41) ⟨.tensorCopy 57, w, p, x⟩) :
    RefAt P g (.load 0 u 42) (after_tensorCopy_57 L g ⟨.tensorCopy 57, w, p, x⟩) := by
  load_step [after_tensorCopy_57]

theorem st_load_58 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 42) ⟨.tensorCopy 58, w, p, x⟩) :
    RefAt P g (.load 0 u 43) (after_tensorCopy_58 L g ⟨.tensorCopy 58, w, p, x⟩) := by
  load_step [after_tensorCopy_58]

theorem st_load_59 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 43) ⟨.tensorCopy 59, w, p, x⟩) :
    RefAt P g (.load 0 u 44) (after_tensorCopy_59 L g ⟨.tensorCopy 59, w, p, x⟩) := by
  load_step [after_tensorCopy_59]

theorem st_load_60 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 44) ⟨.tensorCopy 60, w, p, x⟩) :
    RefAt P g (.load 0 u 45) (after_tensorCopy_60 L g ⟨.tensorCopy 60, w, p, x⟩) := by
  load_step [after_tensorCopy_60]

theorem st_load_61 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 45) ⟨.tensorCopy 61, w, p, x⟩) :
    RefAt P g (.load 0 u 46) (after_tensorCopy_61 L g ⟨.tensorCopy 61, w, p, x⟩) := by
  load_step [after_tensorCopy_61]

theorem st_load_62 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 46) ⟨.tensorCopy 62, w, p, x⟩) :
    RefAt P g (.load 0 u 47) (after_tensorCopy_62 L g ⟨.tensorCopy 62, w, p, x⟩) := by
  load_step [after_tensorCopy_62]

theorem st_load_63 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 47) ⟨.tensorCopy 63, w, p, x⟩) :
    RefAt P g (.load 0 u 48) (after_tensorCopy_63 L g ⟨.tensorCopy 63, w, p, x⟩) := by
  load_step [after_tensorCopy_63]

theorem st_load_64 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 48) ⟨.tensorCopy 64, w, p, x⟩) :
    RefAt P g (.load 0 u 49) (after_tensorCopy_64 L g ⟨.tensorCopy 64, w, p, x⟩) := by
  load_step [after_tensorCopy_64]

theorem st_load_65 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 49) ⟨.tensorCopy 65, w, p, x⟩) :
    RefAt P g (.load 0 u 50) (after_tensorCopy_65 L g ⟨.tensorCopy 65, w, p, x⟩) := by
  load_step [after_tensorCopy_65]

theorem st_load_66 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 50) ⟨.tensorCopy 66, w, p, x⟩) :
    RefAt P g (.load 0 u 51) (after_tensorCopy_66 L g ⟨.tensorCopy 66, w, p, x⟩) := by
  load_step [after_tensorCopy_66]

theorem st_load_67 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 51) ⟨.tensorCopy 67, w, p, x⟩) :
    RefAt P g (.load 0 u 52) (after_tensorCopy_67 L g ⟨.tensorCopy 67, w, p, x⟩) := by
  load_step [after_tensorCopy_67]

theorem st_load_68 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 52) ⟨.tensorCopy 68, w, p, x⟩) :
    RefAt P g (.load 0 u 53) (after_tensorCopy_68 L g ⟨.tensorCopy 68, w, p, x⟩) := by
  load_step [after_tensorCopy_68]

theorem st_load_69 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 53) ⟨.tensorCopy 69, w, p, x⟩) :
    RefAt P g (.load 0 u 54) (after_tensorCopy_69 L g ⟨.tensorCopy 69, w, p, x⟩) := by
  load_step [after_tensorCopy_69]

theorem st_load_70 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 54) ⟨.tensorCopy 70, w, p, x⟩) :
    RefAt P g (.load 0 u 55) (after_tensorCopy_70 L g ⟨.tensorCopy 70, w, p, x⟩) := by
  load_step [after_tensorCopy_70]

theorem st_load_71 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 55) ⟨.tensorCopy 71, w, p, x⟩) :
    RefAt P g (.load 0 u 56) (after_tensorCopy_71 L g ⟨.tensorCopy 71, w, p, x⟩) := by
  load_step [after_tensorCopy_71]

theorem st_load_72 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 56) ⟨.tensorCopy 72, w, p, x⟩) :
    RefAt P g (.load 0 u 57) (after_tensorCopy_72 L g ⟨.tensorCopy 72, w, p, x⟩) := by
  load_step [after_tensorCopy_72]

theorem st_load_73 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 57) ⟨.tensorCopy 73, w, p, x⟩) :
    RefAt P g (.load 0 u 58) (after_tensorCopy_73 L g ⟨.tensorCopy 73, w, p, x⟩) := by
  load_step [after_tensorCopy_73]

theorem st_load_74 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 58) ⟨.tensorCopy 74, w, p, x⟩) :
    RefAt P g (.load 0 u 59) (after_tensorCopy_74 L g ⟨.tensorCopy 74, w, p, x⟩) := by
  load_step [after_tensorCopy_74]

theorem st_load_75 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 59) ⟨.tensorCopy 75, w, p, x⟩) :
    RefAt P g (.load 0 u 60) (after_tensorCopy_75 L g ⟨.tensorCopy 75, w, p, x⟩) := by
  load_step [after_tensorCopy_75]

theorem st_load_76 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 60) ⟨.tensorCopy 76, w, p, x⟩) :
    RefAt P g (.load 0 u 61) (after_tensorCopy_76 L g ⟨.tensorCopy 76, w, p, x⟩) := by
  load_step [after_tensorCopy_76]

theorem st_load_77 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 61) ⟨.tensorCopy 77, w, p, x⟩) :
    RefAt P g (.load 0 u 62) (after_tensorCopy_77 L g ⟨.tensorCopy 77, w, p, x⟩) := by
  load_step [after_tensorCopy_77]

theorem st_load_78 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 62) ⟨.tensorCopy 78, w, p, x⟩) :
    RefAt P g (.load 0 u 63) (after_tensorCopy_78 L g ⟨.tensorCopy 78, w, p, x⟩) := by
  load_step [after_tensorCopy_78]

theorem st_load_79 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 63) ⟨.tensorCopy 79, w, p, x⟩) :
    RefAt P g (.load 0 u 64) (after_tensorCopy_79 L g ⟨.tensorCopy 79, w, p, x⟩) := by
  load_step [after_tensorCopy_79]

theorem st_load_80 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 64) ⟨.tensorCopy 80, w, p, x⟩) :
    RefAt P g (.load 0 u 65) (after_tensorCopy_80 L g ⟨.tensorCopy 80, w, p, x⟩) := by
  load_step [after_tensorCopy_80]

theorem st_load_81 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 65) ⟨.tensorCopy 81, w, p, x⟩) :
    RefAt P g (.load 0 u 66) (after_tensorCopy_81 L g ⟨.tensorCopy 81, w, p, x⟩) := by
  load_step [after_tensorCopy_81]

theorem st_load_82 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 66) ⟨.tensorCopy 82, w, p, x⟩) :
    RefAt P g (.load 0 u 67) (after_tensorCopy_82 L g ⟨.tensorCopy 82, w, p, x⟩) := by
  load_step [after_tensorCopy_82]

theorem st_load_83 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 67) ⟨.tensorCopy 83, w, p, x⟩) :
    RefAt P g (.load 0 u 68) (after_tensorCopy_83 L g ⟨.tensorCopy 83, w, p, x⟩) := by
  load_step [after_tensorCopy_83]

theorem st_load_84 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 0 u 68) ⟨.tensorCopy 84, w, p, x⟩) :
    RefAt P g (.load 0 u 69) (after_tensorCopy_84 L g ⟨.tensorCopy 84, w, p, x⟩) := by
  load_step [after_tensorCopy_84]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32)

section

public section

/-! # The Producer invariant is kept by the tensor loads of copy 1 of the tile body

One lemma per tensor load that is followed by another load of the same body (positions 0 to
68; the last load of a body is in `Steps.lean`): from the invariant at position `i`, the state
the generated transition function gives is at position `i + 1`. The transition writes the
destination register and the first-coordinate register of the next load (and, before the loads
of `k_decayed`, the register of the next constant). Every proof is `load_step`
(`Steps.lean`); the step to the load of `beta` (position 16) also uses the closed form of its
coordinate (`beta_word`). The ledger of the step is `led_load` (`Ledger.lean`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

theorem st_load_86 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 0) ⟨.tensorCopy 86, w, p, x⟩) :
    RefAt P g (.load 1 u 1) (after_tensorCopy_86 L g ⟨.tensorCopy 86, w, p, x⟩) := by
  load_step [after_tensorCopy_86]

theorem st_load_87 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 1) ⟨.tensorCopy 87, w, p, x⟩) :
    RefAt P g (.load 1 u 2) (after_tensorCopy_87 L g ⟨.tensorCopy 87, w, p, x⟩) := by
  load_step [after_tensorCopy_87]

theorem st_load_88 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 2) ⟨.tensorCopy 88, w, p, x⟩) :
    RefAt P g (.load 1 u 3) (after_tensorCopy_88 L g ⟨.tensorCopy 88, w, p, x⟩) := by
  load_step [after_tensorCopy_88]

theorem st_load_89 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 3) ⟨.tensorCopy 89, w, p, x⟩) :
    RefAt P g (.load 1 u 4) (after_tensorCopy_89 L g ⟨.tensorCopy 89, w, p, x⟩) := by
  load_step [after_tensorCopy_89]

theorem st_load_90 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 4) ⟨.tensorCopy 90, w, p, x⟩) :
    RefAt P g (.load 1 u 5) (after_tensorCopy_90 L g ⟨.tensorCopy 90, w, p, x⟩) := by
  load_step [after_tensorCopy_90]

theorem st_load_91 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 5) ⟨.tensorCopy 91, w, p, x⟩) :
    RefAt P g (.load 1 u 6) (after_tensorCopy_91 L g ⟨.tensorCopy 91, w, p, x⟩) := by
  load_step [after_tensorCopy_91]

theorem st_load_92 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 6) ⟨.tensorCopy 92, w, p, x⟩) :
    RefAt P g (.load 1 u 7) (after_tensorCopy_92 L g ⟨.tensorCopy 92, w, p, x⟩) := by
  load_step [after_tensorCopy_92]

theorem st_load_93 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 7) ⟨.tensorCopy 93, w, p, x⟩) :
    RefAt P g (.load 1 u 8) (after_tensorCopy_93 L g ⟨.tensorCopy 93, w, p, x⟩) := by
  load_step [after_tensorCopy_93]

theorem st_load_94 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 8) ⟨.tensorCopy 94, w, p, x⟩) :
    RefAt P g (.load 1 u 9) (after_tensorCopy_94 L g ⟨.tensorCopy 94, w, p, x⟩) := by
  load_step [after_tensorCopy_94]

theorem st_load_95 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 9) ⟨.tensorCopy 95, w, p, x⟩) :
    RefAt P g (.load 1 u 10) (after_tensorCopy_95 L g ⟨.tensorCopy 95, w, p, x⟩) := by
  load_step [after_tensorCopy_95]

theorem st_load_96 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 10) ⟨.tensorCopy 96, w, p, x⟩) :
    RefAt P g (.load 1 u 11) (after_tensorCopy_96 L g ⟨.tensorCopy 96, w, p, x⟩) := by
  load_step [after_tensorCopy_96]

theorem st_load_97 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 11) ⟨.tensorCopy 97, w, p, x⟩) :
    RefAt P g (.load 1 u 12) (after_tensorCopy_97 L g ⟨.tensorCopy 97, w, p, x⟩) := by
  load_step [after_tensorCopy_97]

theorem st_load_98 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 12) ⟨.tensorCopy 98, w, p, x⟩) :
    RefAt P g (.load 1 u 13) (after_tensorCopy_98 L g ⟨.tensorCopy 98, w, p, x⟩) := by
  load_step [after_tensorCopy_98]

theorem st_load_99 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 13) ⟨.tensorCopy 99, w, p, x⟩) :
    RefAt P g (.load 1 u 14) (after_tensorCopy_99 L g ⟨.tensorCopy 99, w, p, x⟩) := by
  load_step [after_tensorCopy_99]

theorem st_load_100 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 14) ⟨.tensorCopy 100, w, p, x⟩) :
    RefAt P g (.load 1 u 15) (after_tensorCopy_100 L g ⟨.tensorCopy 100, w, p, x⟩) := by
  load_step [after_tensorCopy_100]

theorem st_load_101 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 15) ⟨.tensorCopy 101, w, p, x⟩) :
    RefAt P g (.load 1 u 16) (after_tensorCopy_101 L g ⟨.tensorCopy 101, w, p, x⟩) := by
  obtain ⟨-, h⟩ := h
  have hs := shared_lt hpre
  load_facts
  have eb := beta_word hpre hg (t := u + 1) (by omega)
  refine ⟨rfl, ?_⟩
  prod_pos [after_tensorCopy_101, h, eb]
  prod_close

theorem st_load_102 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 16) ⟨.tensorCopy 102, w, p, x⟩) :
    RefAt P g (.load 1 u 17) (after_tensorCopy_102 L g ⟨.tensorCopy 102, w, p, x⟩) := by
  load_step [after_tensorCopy_102]

theorem st_load_103 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 17) ⟨.tensorCopy 103, w, p, x⟩) :
    RefAt P g (.load 1 u 18) (after_tensorCopy_103 L g ⟨.tensorCopy 103, w, p, x⟩) := by
  load_step [after_tensorCopy_103]

theorem st_load_104 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 18) ⟨.tensorCopy 104, w, p, x⟩) :
    RefAt P g (.load 1 u 19) (after_tensorCopy_104 L g ⟨.tensorCopy 104, w, p, x⟩) := by
  load_step [after_tensorCopy_104]

theorem st_load_105 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 19) ⟨.tensorCopy 105, w, p, x⟩) :
    RefAt P g (.load 1 u 20) (after_tensorCopy_105 L g ⟨.tensorCopy 105, w, p, x⟩) := by
  load_step [after_tensorCopy_105]

theorem st_load_106 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 20) ⟨.tensorCopy 106, w, p, x⟩) :
    RefAt P g (.load 1 u 21) (after_tensorCopy_106 L g ⟨.tensorCopy 106, w, p, x⟩) := by
  load_step [after_tensorCopy_106]

theorem st_load_107 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 21) ⟨.tensorCopy 107, w, p, x⟩) :
    RefAt P g (.load 1 u 22) (after_tensorCopy_107 L g ⟨.tensorCopy 107, w, p, x⟩) := by
  load_step [after_tensorCopy_107]

theorem st_load_108 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 22) ⟨.tensorCopy 108, w, p, x⟩) :
    RefAt P g (.load 1 u 23) (after_tensorCopy_108 L g ⟨.tensorCopy 108, w, p, x⟩) := by
  load_step [after_tensorCopy_108]

theorem st_load_109 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 23) ⟨.tensorCopy 109, w, p, x⟩) :
    RefAt P g (.load 1 u 24) (after_tensorCopy_109 L g ⟨.tensorCopy 109, w, p, x⟩) := by
  load_step [after_tensorCopy_109]

theorem st_load_110 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 24) ⟨.tensorCopy 110, w, p, x⟩) :
    RefAt P g (.load 1 u 25) (after_tensorCopy_110 L g ⟨.tensorCopy 110, w, p, x⟩) := by
  load_step [after_tensorCopy_110]

theorem st_load_111 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 25) ⟨.tensorCopy 111, w, p, x⟩) :
    RefAt P g (.load 1 u 26) (after_tensorCopy_111 L g ⟨.tensorCopy 111, w, p, x⟩) := by
  load_step [after_tensorCopy_111]

theorem st_load_112 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 26) ⟨.tensorCopy 112, w, p, x⟩) :
    RefAt P g (.load 1 u 27) (after_tensorCopy_112 L g ⟨.tensorCopy 112, w, p, x⟩) := by
  load_step [after_tensorCopy_112]

theorem st_load_113 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 27) ⟨.tensorCopy 113, w, p, x⟩) :
    RefAt P g (.load 1 u 28) (after_tensorCopy_113 L g ⟨.tensorCopy 113, w, p, x⟩) := by
  load_step [after_tensorCopy_113]

theorem st_load_114 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 28) ⟨.tensorCopy 114, w, p, x⟩) :
    RefAt P g (.load 1 u 29) (after_tensorCopy_114 L g ⟨.tensorCopy 114, w, p, x⟩) := by
  load_step [after_tensorCopy_114]

theorem st_load_115 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 29) ⟨.tensorCopy 115, w, p, x⟩) :
    RefAt P g (.load 1 u 30) (after_tensorCopy_115 L g ⟨.tensorCopy 115, w, p, x⟩) := by
  load_step [after_tensorCopy_115]

theorem st_load_116 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 30) ⟨.tensorCopy 116, w, p, x⟩) :
    RefAt P g (.load 1 u 31) (after_tensorCopy_116 L g ⟨.tensorCopy 116, w, p, x⟩) := by
  load_step [after_tensorCopy_116]

theorem st_load_117 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 31) ⟨.tensorCopy 117, w, p, x⟩) :
    RefAt P g (.load 1 u 32) (after_tensorCopy_117 L g ⟨.tensorCopy 117, w, p, x⟩) := by
  load_step [after_tensorCopy_117]

theorem st_load_118 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 32) ⟨.tensorCopy 118, w, p, x⟩) :
    RefAt P g (.load 1 u 33) (after_tensorCopy_118 L g ⟨.tensorCopy 118, w, p, x⟩) := by
  load_step [after_tensorCopy_118]

theorem st_load_119 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 33) ⟨.tensorCopy 119, w, p, x⟩) :
    RefAt P g (.load 1 u 34) (after_tensorCopy_119 L g ⟨.tensorCopy 119, w, p, x⟩) := by
  load_step [after_tensorCopy_119]

theorem st_load_120 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 34) ⟨.tensorCopy 120, w, p, x⟩) :
    RefAt P g (.load 1 u 35) (after_tensorCopy_120 L g ⟨.tensorCopy 120, w, p, x⟩) := by
  load_step [after_tensorCopy_120]

theorem st_load_121 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 35) ⟨.tensorCopy 121, w, p, x⟩) :
    RefAt P g (.load 1 u 36) (after_tensorCopy_121 L g ⟨.tensorCopy 121, w, p, x⟩) := by
  load_step [after_tensorCopy_121]

theorem st_load_122 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 36) ⟨.tensorCopy 122, w, p, x⟩) :
    RefAt P g (.load 1 u 37) (after_tensorCopy_122 L g ⟨.tensorCopy 122, w, p, x⟩) := by
  load_step [after_tensorCopy_122]

theorem st_load_123 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 37) ⟨.tensorCopy 123, w, p, x⟩) :
    RefAt P g (.load 1 u 38) (after_tensorCopy_123 L g ⟨.tensorCopy 123, w, p, x⟩) := by
  load_step [after_tensorCopy_123]

theorem st_load_124 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 38) ⟨.tensorCopy 124, w, p, x⟩) :
    RefAt P g (.load 1 u 39) (after_tensorCopy_124 L g ⟨.tensorCopy 124, w, p, x⟩) := by
  load_step [after_tensorCopy_124]

theorem st_load_125 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 39) ⟨.tensorCopy 125, w, p, x⟩) :
    RefAt P g (.load 1 u 40) (after_tensorCopy_125 L g ⟨.tensorCopy 125, w, p, x⟩) := by
  load_step [after_tensorCopy_125]

theorem st_load_126 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 40) ⟨.tensorCopy 126, w, p, x⟩) :
    RefAt P g (.load 1 u 41) (after_tensorCopy_126 L g ⟨.tensorCopy 126, w, p, x⟩) := by
  load_step [after_tensorCopy_126]

theorem st_load_127 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 41) ⟨.tensorCopy 127, w, p, x⟩) :
    RefAt P g (.load 1 u 42) (after_tensorCopy_127 L g ⟨.tensorCopy 127, w, p, x⟩) := by
  load_step [after_tensorCopy_127]

theorem st_load_128 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 42) ⟨.tensorCopy 128, w, p, x⟩) :
    RefAt P g (.load 1 u 43) (after_tensorCopy_128 L g ⟨.tensorCopy 128, w, p, x⟩) := by
  load_step [after_tensorCopy_128]

theorem st_load_129 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 43) ⟨.tensorCopy 129, w, p, x⟩) :
    RefAt P g (.load 1 u 44) (after_tensorCopy_129 L g ⟨.tensorCopy 129, w, p, x⟩) := by
  load_step [after_tensorCopy_129]

theorem st_load_130 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 44) ⟨.tensorCopy 130, w, p, x⟩) :
    RefAt P g (.load 1 u 45) (after_tensorCopy_130 L g ⟨.tensorCopy 130, w, p, x⟩) := by
  load_step [after_tensorCopy_130]

theorem st_load_131 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 45) ⟨.tensorCopy 131, w, p, x⟩) :
    RefAt P g (.load 1 u 46) (after_tensorCopy_131 L g ⟨.tensorCopy 131, w, p, x⟩) := by
  load_step [after_tensorCopy_131]

theorem st_load_132 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 46) ⟨.tensorCopy 132, w, p, x⟩) :
    RefAt P g (.load 1 u 47) (after_tensorCopy_132 L g ⟨.tensorCopy 132, w, p, x⟩) := by
  load_step [after_tensorCopy_132]

theorem st_load_133 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 47) ⟨.tensorCopy 133, w, p, x⟩) :
    RefAt P g (.load 1 u 48) (after_tensorCopy_133 L g ⟨.tensorCopy 133, w, p, x⟩) := by
  load_step [after_tensorCopy_133]

theorem st_load_134 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 48) ⟨.tensorCopy 134, w, p, x⟩) :
    RefAt P g (.load 1 u 49) (after_tensorCopy_134 L g ⟨.tensorCopy 134, w, p, x⟩) := by
  load_step [after_tensorCopy_134]

theorem st_load_135 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 49) ⟨.tensorCopy 135, w, p, x⟩) :
    RefAt P g (.load 1 u 50) (after_tensorCopy_135 L g ⟨.tensorCopy 135, w, p, x⟩) := by
  load_step [after_tensorCopy_135]

theorem st_load_136 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 50) ⟨.tensorCopy 136, w, p, x⟩) :
    RefAt P g (.load 1 u 51) (after_tensorCopy_136 L g ⟨.tensorCopy 136, w, p, x⟩) := by
  load_step [after_tensorCopy_136]

theorem st_load_137 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 51) ⟨.tensorCopy 137, w, p, x⟩) :
    RefAt P g (.load 1 u 52) (after_tensorCopy_137 L g ⟨.tensorCopy 137, w, p, x⟩) := by
  load_step [after_tensorCopy_137]

theorem st_load_138 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 52) ⟨.tensorCopy 138, w, p, x⟩) :
    RefAt P g (.load 1 u 53) (after_tensorCopy_138 L g ⟨.tensorCopy 138, w, p, x⟩) := by
  load_step [after_tensorCopy_138]

theorem st_load_139 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 53) ⟨.tensorCopy 139, w, p, x⟩) :
    RefAt P g (.load 1 u 54) (after_tensorCopy_139 L g ⟨.tensorCopy 139, w, p, x⟩) := by
  load_step [after_tensorCopy_139]

theorem st_load_140 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 54) ⟨.tensorCopy 140, w, p, x⟩) :
    RefAt P g (.load 1 u 55) (after_tensorCopy_140 L g ⟨.tensorCopy 140, w, p, x⟩) := by
  load_step [after_tensorCopy_140]

theorem st_load_141 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 55) ⟨.tensorCopy 141, w, p, x⟩) :
    RefAt P g (.load 1 u 56) (after_tensorCopy_141 L g ⟨.tensorCopy 141, w, p, x⟩) := by
  load_step [after_tensorCopy_141]

theorem st_load_142 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 56) ⟨.tensorCopy 142, w, p, x⟩) :
    RefAt P g (.load 1 u 57) (after_tensorCopy_142 L g ⟨.tensorCopy 142, w, p, x⟩) := by
  load_step [after_tensorCopy_142]

theorem st_load_143 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 57) ⟨.tensorCopy 143, w, p, x⟩) :
    RefAt P g (.load 1 u 58) (after_tensorCopy_143 L g ⟨.tensorCopy 143, w, p, x⟩) := by
  load_step [after_tensorCopy_143]

theorem st_load_144 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 58) ⟨.tensorCopy 144, w, p, x⟩) :
    RefAt P g (.load 1 u 59) (after_tensorCopy_144 L g ⟨.tensorCopy 144, w, p, x⟩) := by
  load_step [after_tensorCopy_144]

theorem st_load_145 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 59) ⟨.tensorCopy 145, w, p, x⟩) :
    RefAt P g (.load 1 u 60) (after_tensorCopy_145 L g ⟨.tensorCopy 145, w, p, x⟩) := by
  load_step [after_tensorCopy_145]

theorem st_load_146 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 60) ⟨.tensorCopy 146, w, p, x⟩) :
    RefAt P g (.load 1 u 61) (after_tensorCopy_146 L g ⟨.tensorCopy 146, w, p, x⟩) := by
  load_step [after_tensorCopy_146]

theorem st_load_147 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 61) ⟨.tensorCopy 147, w, p, x⟩) :
    RefAt P g (.load 1 u 62) (after_tensorCopy_147 L g ⟨.tensorCopy 147, w, p, x⟩) := by
  load_step [after_tensorCopy_147]

theorem st_load_148 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 62) ⟨.tensorCopy 148, w, p, x⟩) :
    RefAt P g (.load 1 u 63) (after_tensorCopy_148 L g ⟨.tensorCopy 148, w, p, x⟩) := by
  load_step [after_tensorCopy_148]

theorem st_load_149 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 63) ⟨.tensorCopy 149, w, p, x⟩) :
    RefAt P g (.load 1 u 64) (after_tensorCopy_149 L g ⟨.tensorCopy 149, w, p, x⟩) := by
  load_step [after_tensorCopy_149]

theorem st_load_150 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 64) ⟨.tensorCopy 150, w, p, x⟩) :
    RefAt P g (.load 1 u 65) (after_tensorCopy_150 L g ⟨.tensorCopy 150, w, p, x⟩) := by
  load_step [after_tensorCopy_150]

theorem st_load_151 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 65) ⟨.tensorCopy 151, w, p, x⟩) :
    RefAt P g (.load 1 u 66) (after_tensorCopy_151 L g ⟨.tensorCopy 151, w, p, x⟩) := by
  load_step [after_tensorCopy_151]

theorem st_load_152 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 66) ⟨.tensorCopy 152, w, p, x⟩) :
    RefAt P g (.load 1 u 67) (after_tensorCopy_152 L g ⟨.tensorCopy 152, w, p, x⟩) := by
  load_step [after_tensorCopy_152]

theorem st_load_153 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 67) ⟨.tensorCopy 153, w, p, x⟩) :
    RefAt P g (.load 1 u 68) (after_tensorCopy_153 L g ⟨.tensorCopy 153, w, p, x⟩) := by
  load_step [after_tensorCopy_153]

theorem st_load_154 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 1 u 68) ⟨.tensorCopy 154, w, p, x⟩) :
    RefAt P g (.load 1 u 69) (after_tensorCopy_154 L g ⟨.tensorCopy 154, w, p, x⟩) := by
  load_step [after_tensorCopy_154]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end

open PTX.V5 (okPoll arrivesOn arrivals)
open PTX.V5.Core (b32 readBits_b32 mbarLoc_b32 mbarClusterLoc_b32)

section

public section

/-! # The Producer invariant is kept by the tensor loads of copy 2 of the tile body

One lemma per tensor load that is followed by another load of the same body (positions 0 to
68; the last load of a body is in `Steps.lean`): from the invariant at position `i`, the state
the generated transition function gives is at position `i + 1`. The transition writes the
destination register and the first-coordinate register of the next load (and, before the loads
of `k_decayed`, the register of the next constant). Every proof is `load_step`
(`Steps.lean`); the step to the load of `beta` (position 16) also uses the closed form of its
coordinate (`beta_word`). The ledger of the step is `led_load` (`Ledger.lean`). -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32
open PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Kernels.FlashKdaFwd.Proof.Ref PTX.Kernels.FlashKdaFwd.Recurrence

noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 4000

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

theorem st_load_156 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 0) ⟨.tensorCopy 156, w, p, x⟩) :
    RefAt P g (.load 2 u 1) (after_tensorCopy_156 L g ⟨.tensorCopy 156, w, p, x⟩) := by
  load_step [after_tensorCopy_156]

theorem st_load_157 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 1) ⟨.tensorCopy 157, w, p, x⟩) :
    RefAt P g (.load 2 u 2) (after_tensorCopy_157 L g ⟨.tensorCopy 157, w, p, x⟩) := by
  load_step [after_tensorCopy_157]

theorem st_load_158 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 2) ⟨.tensorCopy 158, w, p, x⟩) :
    RefAt P g (.load 2 u 3) (after_tensorCopy_158 L g ⟨.tensorCopy 158, w, p, x⟩) := by
  load_step [after_tensorCopy_158]

theorem st_load_159 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 3) ⟨.tensorCopy 159, w, p, x⟩) :
    RefAt P g (.load 2 u 4) (after_tensorCopy_159 L g ⟨.tensorCopy 159, w, p, x⟩) := by
  load_step [after_tensorCopy_159]

theorem st_load_160 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 4) ⟨.tensorCopy 160, w, p, x⟩) :
    RefAt P g (.load 2 u 5) (after_tensorCopy_160 L g ⟨.tensorCopy 160, w, p, x⟩) := by
  load_step [after_tensorCopy_160]

theorem st_load_161 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 5) ⟨.tensorCopy 161, w, p, x⟩) :
    RefAt P g (.load 2 u 6) (after_tensorCopy_161 L g ⟨.tensorCopy 161, w, p, x⟩) := by
  load_step [after_tensorCopy_161]

theorem st_load_162 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 6) ⟨.tensorCopy 162, w, p, x⟩) :
    RefAt P g (.load 2 u 7) (after_tensorCopy_162 L g ⟨.tensorCopy 162, w, p, x⟩) := by
  load_step [after_tensorCopy_162]

theorem st_load_163 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 7) ⟨.tensorCopy 163, w, p, x⟩) :
    RefAt P g (.load 2 u 8) (after_tensorCopy_163 L g ⟨.tensorCopy 163, w, p, x⟩) := by
  load_step [after_tensorCopy_163]

theorem st_load_164 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 8) ⟨.tensorCopy 164, w, p, x⟩) :
    RefAt P g (.load 2 u 9) (after_tensorCopy_164 L g ⟨.tensorCopy 164, w, p, x⟩) := by
  load_step [after_tensorCopy_164]

theorem st_load_165 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 9) ⟨.tensorCopy 165, w, p, x⟩) :
    RefAt P g (.load 2 u 10) (after_tensorCopy_165 L g ⟨.tensorCopy 165, w, p, x⟩) := by
  load_step [after_tensorCopy_165]

theorem st_load_166 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 10) ⟨.tensorCopy 166, w, p, x⟩) :
    RefAt P g (.load 2 u 11) (after_tensorCopy_166 L g ⟨.tensorCopy 166, w, p, x⟩) := by
  load_step [after_tensorCopy_166]

theorem st_load_167 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 11) ⟨.tensorCopy 167, w, p, x⟩) :
    RefAt P g (.load 2 u 12) (after_tensorCopy_167 L g ⟨.tensorCopy 167, w, p, x⟩) := by
  load_step [after_tensorCopy_167]

theorem st_load_168 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 12) ⟨.tensorCopy 168, w, p, x⟩) :
    RefAt P g (.load 2 u 13) (after_tensorCopy_168 L g ⟨.tensorCopy 168, w, p, x⟩) := by
  load_step [after_tensorCopy_168]

theorem st_load_169 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 13) ⟨.tensorCopy 169, w, p, x⟩) :
    RefAt P g (.load 2 u 14) (after_tensorCopy_169 L g ⟨.tensorCopy 169, w, p, x⟩) := by
  load_step [after_tensorCopy_169]

theorem st_load_170 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 14) ⟨.tensorCopy 170, w, p, x⟩) :
    RefAt P g (.load 2 u 15) (after_tensorCopy_170 L g ⟨.tensorCopy 170, w, p, x⟩) := by
  load_step [after_tensorCopy_170]

theorem st_load_171 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 15) ⟨.tensorCopy 171, w, p, x⟩) :
    RefAt P g (.load 2 u 16) (after_tensorCopy_171 L g ⟨.tensorCopy 171, w, p, x⟩) := by
  obtain ⟨-, h⟩ := h
  have hs := shared_lt hpre
  load_facts
  have eb := beta_word hpre hg (t := u) (by omega)
  refine ⟨rfl, ?_⟩
  prod_pos [after_tensorCopy_171, h, eb]
  prod_close

theorem st_load_172 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 16) ⟨.tensorCopy 172, w, p, x⟩) :
    RefAt P g (.load 2 u 17) (after_tensorCopy_172 L g ⟨.tensorCopy 172, w, p, x⟩) := by
  load_step [after_tensorCopy_172]

theorem st_load_173 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 17) ⟨.tensorCopy 173, w, p, x⟩) :
    RefAt P g (.load 2 u 18) (after_tensorCopy_173 L g ⟨.tensorCopy 173, w, p, x⟩) := by
  load_step [after_tensorCopy_173]

theorem st_load_174 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 18) ⟨.tensorCopy 174, w, p, x⟩) :
    RefAt P g (.load 2 u 19) (after_tensorCopy_174 L g ⟨.tensorCopy 174, w, p, x⟩) := by
  load_step [after_tensorCopy_174]

theorem st_load_175 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 19) ⟨.tensorCopy 175, w, p, x⟩) :
    RefAt P g (.load 2 u 20) (after_tensorCopy_175 L g ⟨.tensorCopy 175, w, p, x⟩) := by
  load_step [after_tensorCopy_175]

theorem st_load_176 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 20) ⟨.tensorCopy 176, w, p, x⟩) :
    RefAt P g (.load 2 u 21) (after_tensorCopy_176 L g ⟨.tensorCopy 176, w, p, x⟩) := by
  load_step [after_tensorCopy_176]

theorem st_load_177 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 21) ⟨.tensorCopy 177, w, p, x⟩) :
    RefAt P g (.load 2 u 22) (after_tensorCopy_177 L g ⟨.tensorCopy 177, w, p, x⟩) := by
  load_step [after_tensorCopy_177]

theorem st_load_178 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 22) ⟨.tensorCopy 178, w, p, x⟩) :
    RefAt P g (.load 2 u 23) (after_tensorCopy_178 L g ⟨.tensorCopy 178, w, p, x⟩) := by
  load_step [after_tensorCopy_178]

theorem st_load_179 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 23) ⟨.tensorCopy 179, w, p, x⟩) :
    RefAt P g (.load 2 u 24) (after_tensorCopy_179 L g ⟨.tensorCopy 179, w, p, x⟩) := by
  load_step [after_tensorCopy_179]

theorem st_load_180 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 24) ⟨.tensorCopy 180, w, p, x⟩) :
    RefAt P g (.load 2 u 25) (after_tensorCopy_180 L g ⟨.tensorCopy 180, w, p, x⟩) := by
  load_step [after_tensorCopy_180]

theorem st_load_181 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 25) ⟨.tensorCopy 181, w, p, x⟩) :
    RefAt P g (.load 2 u 26) (after_tensorCopy_181 L g ⟨.tensorCopy 181, w, p, x⟩) := by
  load_step [after_tensorCopy_181]

theorem st_load_182 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 26) ⟨.tensorCopy 182, w, p, x⟩) :
    RefAt P g (.load 2 u 27) (after_tensorCopy_182 L g ⟨.tensorCopy 182, w, p, x⟩) := by
  load_step [after_tensorCopy_182]

theorem st_load_183 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 27) ⟨.tensorCopy 183, w, p, x⟩) :
    RefAt P g (.load 2 u 28) (after_tensorCopy_183 L g ⟨.tensorCopy 183, w, p, x⟩) := by
  load_step [after_tensorCopy_183]

theorem st_load_184 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 28) ⟨.tensorCopy 184, w, p, x⟩) :
    RefAt P g (.load 2 u 29) (after_tensorCopy_184 L g ⟨.tensorCopy 184, w, p, x⟩) := by
  load_step [after_tensorCopy_184]

theorem st_load_185 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 29) ⟨.tensorCopy 185, w, p, x⟩) :
    RefAt P g (.load 2 u 30) (after_tensorCopy_185 L g ⟨.tensorCopy 185, w, p, x⟩) := by
  load_step [after_tensorCopy_185]

theorem st_load_186 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 30) ⟨.tensorCopy 186, w, p, x⟩) :
    RefAt P g (.load 2 u 31) (after_tensorCopy_186 L g ⟨.tensorCopy 186, w, p, x⟩) := by
  load_step [after_tensorCopy_186]

theorem st_load_187 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 31) ⟨.tensorCopy 187, w, p, x⟩) :
    RefAt P g (.load 2 u 32) (after_tensorCopy_187 L g ⟨.tensorCopy 187, w, p, x⟩) := by
  load_step [after_tensorCopy_187]

theorem st_load_188 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 32) ⟨.tensorCopy 188, w, p, x⟩) :
    RefAt P g (.load 2 u 33) (after_tensorCopy_188 L g ⟨.tensorCopy 188, w, p, x⟩) := by
  load_step [after_tensorCopy_188]

theorem st_load_189 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 33) ⟨.tensorCopy 189, w, p, x⟩) :
    RefAt P g (.load 2 u 34) (after_tensorCopy_189 L g ⟨.tensorCopy 189, w, p, x⟩) := by
  load_step [after_tensorCopy_189]

theorem st_load_190 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 34) ⟨.tensorCopy 190, w, p, x⟩) :
    RefAt P g (.load 2 u 35) (after_tensorCopy_190 L g ⟨.tensorCopy 190, w, p, x⟩) := by
  load_step [after_tensorCopy_190]

theorem st_load_191 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 35) ⟨.tensorCopy 191, w, p, x⟩) :
    RefAt P g (.load 2 u 36) (after_tensorCopy_191 L g ⟨.tensorCopy 191, w, p, x⟩) := by
  load_step [after_tensorCopy_191]

theorem st_load_192 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 36) ⟨.tensorCopy 192, w, p, x⟩) :
    RefAt P g (.load 2 u 37) (after_tensorCopy_192 L g ⟨.tensorCopy 192, w, p, x⟩) := by
  load_step [after_tensorCopy_192]

theorem st_load_193 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 37) ⟨.tensorCopy 193, w, p, x⟩) :
    RefAt P g (.load 2 u 38) (after_tensorCopy_193 L g ⟨.tensorCopy 193, w, p, x⟩) := by
  load_step [after_tensorCopy_193]

theorem st_load_194 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 38) ⟨.tensorCopy 194, w, p, x⟩) :
    RefAt P g (.load 2 u 39) (after_tensorCopy_194 L g ⟨.tensorCopy 194, w, p, x⟩) := by
  load_step [after_tensorCopy_194]

theorem st_load_195 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 39) ⟨.tensorCopy 195, w, p, x⟩) :
    RefAt P g (.load 2 u 40) (after_tensorCopy_195 L g ⟨.tensorCopy 195, w, p, x⟩) := by
  load_step [after_tensorCopy_195]

theorem st_load_196 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 40) ⟨.tensorCopy 196, w, p, x⟩) :
    RefAt P g (.load 2 u 41) (after_tensorCopy_196 L g ⟨.tensorCopy 196, w, p, x⟩) := by
  load_step [after_tensorCopy_196]

theorem st_load_197 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 41) ⟨.tensorCopy 197, w, p, x⟩) :
    RefAt P g (.load 2 u 42) (after_tensorCopy_197 L g ⟨.tensorCopy 197, w, p, x⟩) := by
  load_step [after_tensorCopy_197]

theorem st_load_198 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 42) ⟨.tensorCopy 198, w, p, x⟩) :
    RefAt P g (.load 2 u 43) (after_tensorCopy_198 L g ⟨.tensorCopy 198, w, p, x⟩) := by
  load_step [after_tensorCopy_198]

theorem st_load_199 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 43) ⟨.tensorCopy 199, w, p, x⟩) :
    RefAt P g (.load 2 u 44) (after_tensorCopy_199 L g ⟨.tensorCopy 199, w, p, x⟩) := by
  load_step [after_tensorCopy_199]

theorem st_load_200 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 44) ⟨.tensorCopy 200, w, p, x⟩) :
    RefAt P g (.load 2 u 45) (after_tensorCopy_200 L g ⟨.tensorCopy 200, w, p, x⟩) := by
  load_step [after_tensorCopy_200]

theorem st_load_201 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 45) ⟨.tensorCopy 201, w, p, x⟩) :
    RefAt P g (.load 2 u 46) (after_tensorCopy_201 L g ⟨.tensorCopy 201, w, p, x⟩) := by
  load_step [after_tensorCopy_201]

theorem st_load_202 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 46) ⟨.tensorCopy 202, w, p, x⟩) :
    RefAt P g (.load 2 u 47) (after_tensorCopy_202 L g ⟨.tensorCopy 202, w, p, x⟩) := by
  load_step [after_tensorCopy_202]

theorem st_load_203 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 47) ⟨.tensorCopy 203, w, p, x⟩) :
    RefAt P g (.load 2 u 48) (after_tensorCopy_203 L g ⟨.tensorCopy 203, w, p, x⟩) := by
  load_step [after_tensorCopy_203]

theorem st_load_204 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 48) ⟨.tensorCopy 204, w, p, x⟩) :
    RefAt P g (.load 2 u 49) (after_tensorCopy_204 L g ⟨.tensorCopy 204, w, p, x⟩) := by
  load_step [after_tensorCopy_204]

theorem st_load_205 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 49) ⟨.tensorCopy 205, w, p, x⟩) :
    RefAt P g (.load 2 u 50) (after_tensorCopy_205 L g ⟨.tensorCopy 205, w, p, x⟩) := by
  load_step [after_tensorCopy_205]

theorem st_load_206 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 50) ⟨.tensorCopy 206, w, p, x⟩) :
    RefAt P g (.load 2 u 51) (after_tensorCopy_206 L g ⟨.tensorCopy 206, w, p, x⟩) := by
  load_step [after_tensorCopy_206]

theorem st_load_207 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 51) ⟨.tensorCopy 207, w, p, x⟩) :
    RefAt P g (.load 2 u 52) (after_tensorCopy_207 L g ⟨.tensorCopy 207, w, p, x⟩) := by
  load_step [after_tensorCopy_207]

theorem st_load_208 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 52) ⟨.tensorCopy 208, w, p, x⟩) :
    RefAt P g (.load 2 u 53) (after_tensorCopy_208 L g ⟨.tensorCopy 208, w, p, x⟩) := by
  load_step [after_tensorCopy_208]

theorem st_load_209 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 53) ⟨.tensorCopy 209, w, p, x⟩) :
    RefAt P g (.load 2 u 54) (after_tensorCopy_209 L g ⟨.tensorCopy 209, w, p, x⟩) := by
  load_step [after_tensorCopy_209]

theorem st_load_210 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 54) ⟨.tensorCopy 210, w, p, x⟩) :
    RefAt P g (.load 2 u 55) (after_tensorCopy_210 L g ⟨.tensorCopy 210, w, p, x⟩) := by
  load_step [after_tensorCopy_210]

theorem st_load_211 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 55) ⟨.tensorCopy 211, w, p, x⟩) :
    RefAt P g (.load 2 u 56) (after_tensorCopy_211 L g ⟨.tensorCopy 211, w, p, x⟩) := by
  load_step [after_tensorCopy_211]

theorem st_load_212 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 56) ⟨.tensorCopy 212, w, p, x⟩) :
    RefAt P g (.load 2 u 57) (after_tensorCopy_212 L g ⟨.tensorCopy 212, w, p, x⟩) := by
  load_step [after_tensorCopy_212]

theorem st_load_213 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 57) ⟨.tensorCopy 213, w, p, x⟩) :
    RefAt P g (.load 2 u 58) (after_tensorCopy_213 L g ⟨.tensorCopy 213, w, p, x⟩) := by
  load_step [after_tensorCopy_213]

theorem st_load_214 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 58) ⟨.tensorCopy 214, w, p, x⟩) :
    RefAt P g (.load 2 u 59) (after_tensorCopy_214 L g ⟨.tensorCopy 214, w, p, x⟩) := by
  load_step [after_tensorCopy_214]

theorem st_load_215 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 59) ⟨.tensorCopy 215, w, p, x⟩) :
    RefAt P g (.load 2 u 60) (after_tensorCopy_215 L g ⟨.tensorCopy 215, w, p, x⟩) := by
  load_step [after_tensorCopy_215]

theorem st_load_216 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 60) ⟨.tensorCopy 216, w, p, x⟩) :
    RefAt P g (.load 2 u 61) (after_tensorCopy_216 L g ⟨.tensorCopy 216, w, p, x⟩) := by
  load_step [after_tensorCopy_216]

theorem st_load_217 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 61) ⟨.tensorCopy 217, w, p, x⟩) :
    RefAt P g (.load 2 u 62) (after_tensorCopy_217 L g ⟨.tensorCopy 217, w, p, x⟩) := by
  load_step [after_tensorCopy_217]

theorem st_load_218 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 62) ⟨.tensorCopy 218, w, p, x⟩) :
    RefAt P g (.load 2 u 63) (after_tensorCopy_218 L g ⟨.tensorCopy 218, w, p, x⟩) := by
  load_step [after_tensorCopy_218]

theorem st_load_219 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 63) ⟨.tensorCopy 219, w, p, x⟩) :
    RefAt P g (.load 2 u 64) (after_tensorCopy_219 L g ⟨.tensorCopy 219, w, p, x⟩) := by
  load_step [after_tensorCopy_219]

theorem st_load_220 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 64) ⟨.tensorCopy 220, w, p, x⟩) :
    RefAt P g (.load 2 u 65) (after_tensorCopy_220 L g ⟨.tensorCopy 220, w, p, x⟩) := by
  load_step [after_tensorCopy_220]

theorem st_load_221 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 65) ⟨.tensorCopy 221, w, p, x⟩) :
    RefAt P g (.load 2 u 66) (after_tensorCopy_221 L g ⟨.tensorCopy 221, w, p, x⟩) := by
  load_step [after_tensorCopy_221]

theorem st_load_222 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 66) ⟨.tensorCopy 222, w, p, x⟩) :
    RefAt P g (.load 2 u 67) (after_tensorCopy_222 L g ⟨.tensorCopy 222, w, p, x⟩) := by
  load_step [after_tensorCopy_222]

theorem st_load_223 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 67) ⟨.tensorCopy 223, w, p, x⟩) :
    RefAt P g (.load 2 u 68) (after_tensorCopy_223 L g ⟨.tensorCopy 223, w, p, x⟩) := by
  load_step [after_tensorCopy_223]

theorem st_load_224 (hpre : Pre P L mem0) (hg : g < L.threads) {u : Nat}
    (h : RefAt P g (.load 2 u 68) ⟨.tensorCopy 224, w, p, x⟩) :
    RefAt P g (.load 2 u 69) (after_tensorCopy_224 L g ⟨.tensorCopy 224, w, p, x⟩) := by
  load_step [after_tensorCopy_224]

end

end PTX.Kernels.FlashKdaFwd.Proof.Ref.Producer

end
end
