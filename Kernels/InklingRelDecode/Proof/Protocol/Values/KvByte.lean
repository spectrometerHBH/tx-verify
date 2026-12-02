-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Lib.Strict5
public import Kernels.InklingRelDecode.Assumptions
public import Lemmas.Tensor.LoadBoxOnto
public import Lemmas.Tensor.LoadWritten
import Lemmas.Tcgen05.MmaBytePair
public import Kernels.InklingRelDecode.Proof.Epilogue.Strict.Lane
public import Kernels.InklingRelDecode.Proof.Common.Staged.Early
public import Kernels.InklingRelDecode.Proof.Lib.WarpVisits
public import Kernels.InklingRelDecode.Proof.Common.WorkerRefStep
public import Kernels.InklingRelDecode.Proof.Lib.FloatKinds
public import Lemmas.Tmem.AccessCp
public import Kernels.InklingRelDecode.Proof.Protocol.Tmem.DataStatic
public import Kernels.InklingRelDecode.Proof.Iface.Objects
public import Kernels.InklingRelDecode.Proof.Common.Export.EpiEntry
public import Kernels.InklingRelDecode.Proof.Lib.TcOperands
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.FinalWitness
import Kernels.InklingRelDecode.Proof.Mma.CoverHist
import Kernels.InklingRelDecode.Proof.Prologue.ValueHist
public import Kernels.InklingRelDecode.Proof.Common.LaunchLane
public import Kernels.InklingRelDecode.Proof.Lib.Frame5
import Mathlib.Tactic.IntervalCases
import Kernels.InklingRelDecode.Proof.Lib.RescaleSkip
import Lemmas.Tcgen05.MmaOperandObservations
import Lemmas.Tcgen05.TcMmaF16Sum
public import Kernels.InklingRelDecode.Proof.Protocol.Shared.GlobalInject
public import Kernels.InklingRelDecode.Proof.Protocol.Bar.Groups
public import Lemmas.V5.Machine
import Kernels.InklingRelDecode.Proof.Softmax.Soft.WinIn
import Lemmas.Protocol.PollLe
import Lemmas.Protocol.NotifyBlocker
import Lemmas.Protocol.SingleTmaRing.ItemCopy
import Kernels.InklingRelDecode.Proof.Loader.Export.BarCap
import Lemmas.Order.ReadSame
import Lemmas.Protocol.SingleTmaRing.RingFacts
public import Kernels.InklingRelDecode.Proof.Protocol.Tmem.BarRound
public import Lemmas.V5.Domain.Trace
public import Kernels.InklingRelDecode.Spec
public import Lemmas.Tcgen05.TcMmaSource
public import Lemmas.Tcgen05.TmemLatestSource
import Lemmas.Tcgen05.TcMmaZeroMask
import Lemmas.Tcgen05.TcProgramOrder

/-! ## Protocol.Values.KvByte -/

section

public section

/-! # The bytes of a K or V tensor copy

A copy of a box of a slab of a block that exists writes every byte of its destination
(`copy_onto`), and the byte at slot `(x, y, z)` of a notified copy is the byte `z` of the bf16
element of the cache that the box covers there (`copy_write_byte`): the cache is read only, so
the byte a copy read is the launch's. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A K/V copy writes every byte of its destination box.** -/
theorem copy_onto (Q : Params) (cta col row dst : Nat) (bar : Loc) {l : Loc}
    (hs : l.space = .shared) (hc : l.cta = cta) (lo : dst ≤ l.addr) (hi : l.addr < dst + 8192) :
    ∃ x y z, TensorCopy.writeLoc (Lib.kvCopySpec Q cta col row dst bar) x y z = some l :=
  TensorCopy.writeLoc_b128_64_onto
    (by simp [Lib.kvCopySpec, mapKv, TensorTile.count, TensorTile.step])
    (by simp [Lib.kvCopySpec, mapKv, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
      TensorTile.step])
    (by simp [Lib.kvCopySpec, mapKv, TensorDescriptor.Format.bytes]) rfl hs hc lo hi

/-- **The two bytes of an element are written at adjacent locations**: an even byte of an aligned
copy is the first byte of its slot's element, and the second byte follows it. -/
theorem copy_pair (Q : Params) (cta col row dst : Nat) (bar : Loc) {x y z : Nat} {l : Loc}
    (hal : dst % 2 = 0) (h : TensorCopy.writeLoc (Lib.kvCopySpec Q cta col row dst bar) x y z =
      some l) (even : l.addr % 2 = 0) :
    z = 0 ∧ TensorCopy.writeLoc (Lib.kvCopySpec Q cta col row dst bar) x y 1 =
      some ⟨l.space, l.cta, l.addr + 1⟩ := by
  have h0 : TensorTile.count (Lib.kvCopySpec Q cta col row dst bar).descriptor.box 0 = 64 := by
    simp [Lib.kvCopySpec, mapKv, TensorTile.count, TensorTile.step]
  have hR : TensorTile.rows (Lib.kvCopySpec Q cta col row dst bar).descriptor.box = 64 := by
    simp [Lib.kvCopySpec, mapKv, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
      TensorTile.step]
  have hfb : (Lib.kvCopySpec Q cta col row dst bar).descriptor.format.bytes = 2 := by
    simp [Lib.kvCopySpec, mapKv, TensorDescriptor.Format.bytes]
  obtain ⟨hx, hy, hz⟩ := TensorCopy.writeLoc_bounds h
  rw [h0] at hx
  rw [hR] at hy
  rw [hfb] at hz
  have hsw : (Lib.kvCopySpec Q cta col row dst bar).descriptor.swizzle = .b128 := rfl
  have e0 := Lib.box_writeLoc2 h0 hR hfb hsw hx hy hz
  rw [e0] at h
  cases Option.some.inj h
  have hb := TensorSwizzle.offset_byte .b128 dst (128 * y + 2 * x + z)
  have hz0 : z = 0 := by
    simp only [Lib.kvCopySpec] at even
    omega
  subst hz0
  refine ⟨rfl, ?_⟩
  rw [Lib.box_writeLoc2 h0 hR hfb hsw hx hy (by omega : 1 < 2)]
  have hs := TensorSwizzle.offset_succ .b128 dst (128 * y + 2 * x + 0) (by omega)
  simp only [Nat.add_zero] at hs ⊢
  simp only [Lib.kvCopySpec, hs]
  rw [Nat.add_assoc]

/-- **A K/V copy writes its first slot.** -/
theorem copy_first (Q : Params) (cta col row dst : Nat) (bar : Loc) :
    ∃ l, TensorCopy.writeLoc (Lib.kvCopySpec Q cta col row dst bar) 0 0 0 = some l :=
  ⟨_, Lib.box_writeLoc2 (R := 64)
    (by simp [Lib.kvCopySpec, mapKv, TensorTile.count, TensorTile.step])
    (by simp [Lib.kvCopySpec, mapKv, TensorTile.rows, TensorTile.rowsOf, TensorTile.count,
      TensorTile.step])
    (by simp [Lib.kvCopySpec, mapKv, TensorDescriptor.Format.bytes]) rfl (by omega) (by omega)
    (by omega)⟩

/-- **The byte a notified K/V copy writes** at slot `(x, y, z)` is byte `z` of the bf16 element of
the cache at the box's origin plus `(x, y)`. -/
theorem copy_write_byte (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (nub : ¬ Assumptions.inputReadOnly.ub L m X) {i : EvId} {addr : Nat}
    {o : TensorCopy.Observation} {r sl kvh isV hh cta dst : Nat} {bar : Loc} (hr : r < Q.b)
    (hs : sl < 2 * Q.blocks r) (hkvh : kvh < kvHeads) (hV : isV ≤ 1) (hH : hh ≤ 1)
    (ho : X.tensor i = some o) (hi : X.TensorIssue i addr o.spec)
    (hspec : o.spec = Lib.kvCopySpec Q cta (kvh * Q.headCols + 128 * isV + 64 * hh)
      (Q.page r sl * Q.pageRows + kvh * Q.headRows) dst bar)
    (hn : o.effects.notified = true) {x y z : Nat} (hx : x < 64) (hy : y < 64) (hz : z < 2) :
    TensorCopy.writeByte o x y z = some ((Value.float .bf16 (Q.kv
      (Q.page r sl * Q.pageRows + kvh * Q.headRows + y)
      (kvh * Q.headCols + (128 * isV + 64 * hh + x)))).byteAt z) := by
  have hno := Lib.kvbox_noOob hp hr hs hkvh hV hH cta dst bar
  obtain ⟨rr, cc, -, -, hl⟩ := Lib.kv_readLoc Q cta _ _ dst bar hno hx hy hz
  obtain ⟨-, -, hit⟩ := Lib.kvCopy_readLoc_input hp hr hs hkvh hV hH hl
  obtain ⟨-, -, -, hloc⟩ := Lib.kvCopy_readLoc_eq hp hr hs hkvh hV hH hl
  rw [hloc, ← hspec] at hl
  rw [hloc] at hit
  obtain ⟨w, hw⟩ := writeByte_of_notified hX ho hn hl
  have hc : 128 * isV + 64 * hh + x < 2 * headDim := by unfold headDim; omega
  have hm := hp.kvInput r hr sl hs kvh hkvh y hy _ hc z hz
  rw [show Q.kvBase + 2 * ((Q.page r sl * Q.pageRows + kvh * Q.headRows + y) * Q.slotStride +
    kvh * Q.headCols + (128 * isV + 64 * hh + x)) + z = Q.kvBase + 2 * (Q.slotStride *
      (Q.page r sl * Q.pageRows + kvh * Q.headRows + y) +
      (kvh * Q.headCols + 128 * isV + 64 * hh + x)) + z by ring] at hm
  have := tensor_writeByte_of_initial hX ho hi hl hw hm
    (fun w' dst' bytes hw' hc' => nub ⟨Q, w', dst', _, hp, hw'.intent, hc', rfl, rfl, hit⟩)
  rw [hw, this]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.ACellForm -/

section

public section

/-! # The cells of a PV issue's A operand

Pure geometry. Row `r = index / 32` of the A operand (Layout F, `M = 64`, half datapath) is in the
lane `16 (r / 16) * 2 + r % 16`, that is `32 (r / 16) + r % 16`, of the issue's CTA, and the byte
`index % 32` is in column `a + index % 32 / 4`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

/-- **The cell of a byte of a PV issue's A operand.** -/
theorem a_cell_form {s : OperandSpec} {a index : Nat} {cell : Cell} {b : Nat}
    (hv : s.descriptor = Lib.pvDesc) (haT : s.aTmem = some a) (ha : a < 2 ^ 16)
    (hcta : s.lowCta = s.highCta) (hc : aCell s index = some (cell, b)) :
    cell.cta = s.lowCta ∧ cell.lane = 32 * (index / 32 / 16) + index / 32 % 16 ∧
      cell.column = a + index % 32 / 4 ∧ index / 32 < 64 ∧ b = index % 32 % 4 := by
  unfold aCell at hc
  simp only [hv, haT, Option.bind_some] at hc
  split at hc
  · rename_i hcond
    obtain ⟨-, hrow, -, -⟩ := hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, hb⟩ := hc
    simp only [Lib.pvDesc, TcMma.Operand.rows, TcMma.Operand.extent, CtaGroup.size,
      TcMma.Kind.k, TcMma.Kind.width, halfDatapath] at hrow ⊢
    have ha0 : a / 2 ^ 16 = 0 := by omega
    have ham : a % 2 ^ 16 = a := by omega
    have hr : index / 32 < 64 := by simpa using hrow
    refine ⟨by simp [hcta], ?_, ?_, hr, ?_⟩
    · simp
      omega
    · simp
      omega
    · simp only [Lib.pvDesc, TcMma.Kind.k, TcMma.Kind.width] at hb
      omega
  · cases hc

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Values.EpiRun -/

section

public section

/-! # The epilogue's wait carries its flag and the zero word -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX

/-- **The state after the poll** carries the predicate 173 (no block) and the zero word. -/
theorem epi_wait_of {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) :
    EpiWait L X g (decide (Lib.blocksOf Q L (g / L.block) = 0)) :=
  fun _ hc hpc => Export.epi_wait hp hX hf hc hpc

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.EpiLseWord -/

section

-- domain: valid-rows
public section

/-! # The LSE words the epilogue stores

The word of `lse_store` (the normalizer of the carried maximum and the sum, or the `-inf` pattern
for a zero sum) is the specification's `lseWord`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.Proof Lib.SoftRow

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution} {g : Nat}

private theorem inf_bits : (FVal.inf true).toValue .f32 =
    .bits 32 (truncBits 32 (BitVec.ofInt 64 (-8388608))) := by
  decide

/-- **The LSE store of a row writes the bytes of `lseWord`.** -/
theorem lse_out_store (hX : Consistent L kernel Assumptions.all m X) (hsp : 0 < Q.splits)
    (hs : 0 < Q.scale) {z x tok h : Nat} {l mr : ℝ} (hl : 0 ≤ l) {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some (.float .f32 l))
    (entry2 : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → 0 < l →
      t.regs 1914 = some (.float .f32 mr) ∧
        t.regs 498 = some (.float .f32 (Q.scale * log2eF32)))
    (wait : EpiWait L X g b) (hlk : (kState Q z x tok h 0).l = l)
    (hmk : l ≠ 0 → mr = ((kState Q z x tok h 0).m).toReal)
    {k : Nat} {a : Acc} {bs : List Byte} (he : X.get (g, k) = some ⟨2682, .wr a bs⟩) :
    bs = (if rowSum Q z x tok h = 0 then (FVal.inf true).toValue .f32
      else Value.float .f32 (lsePart Q z x tok h)).toBytes := by
  rw [lse_store hX hl entry entry2 wait he, ← Lib.epiLse_eq Q hsp hs z x tok h 0]
  unfold lseV Lib.epiLseWord
  rw [hlk, inf_bits]
  by_cases hz : l = 0
  · simp [hz]
  · simp [hz, hmk hz]

/-- **The LSE store of a launch without a block writes the `-inf` pattern.** -/
theorem lse_out_store_zero (hX : Consistent L kernel Assumptions.all m X) {v : Value} {b : Bool}
    (entry : ∀ t, Iface.LaneState L X g t → t.pc = 2562 → t.regs 1915 = some v)
    (wait : EpiWait L X g b)
    (hz : Ref.Vals.okPred (Ref.Vals.setpE (.unord .eq) false v
      (.bits 32 (BitVec.ofNat 64 0))) = true)
    {k : Nat} {a : Acc} {bs : List Byte} (he : X.get (g, k) = some ⟨2682, .wr a bs⟩) :
    bs = ((FVal.inf true).toValue .f32).toBytes := by
  rw [lse_store_zero hX entry wait hz he, inf_bits]

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.RescaleCell -/

section

/-! # The rescale store of a thread

An event of pc 2328 that is not undefined behaviour is a `tcgen05.st` (`st_kind_2328`), and the
cell its word `jj` writes is the cell of its thread's half-split access (`st_cell`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.TcMma Tmem

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An event of pc 2328 without undefined behaviour is a `tcgen05.st`.** -/
public theorem st_kind_2328 (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {g j : Nat} {k : Kind}
    (he : X.get (g, j) = some ⟨2328, k⟩) (nu : ∀ f, k ≠ .ub f) :
    ∃ a vals sh, k = .tc (.st a vals sh) := by
  have hd := Lib.tcdata_event hX he nu
  have hd' : V5.Domain.isTcData ⟨2328, k⟩ = true := by
    rw [hd]
    simp [Lib.dataPcs]
  obtain ⟨kk, rfl⟩ : ∃ kk, k = .tc kk := by
    cases k <;> first | exact ⟨_, rfl⟩ | simp [V5.Domain.isTcData] at hd'
  have tc : isTcColl ⟨2328, .tc kk⟩ = true := by
    cases kk <;> simp [V5.Domain.isTcData, isTcColl] at hd' ⊢
  obtain ⟨i, w, -, -, -, sta⟩ := Export.st_round hp hX hf base he tc (.inr rfl)
  cases kk <;> simp [tcStatic, Lib.opStatic] at sta ⊢

/-- **The cell the rescale store of a thread writes**: the thread's lane, its half's column. -/
public theorem st_cell (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (base : Iface.BaseRead L X) {g j a : Nat} {sh : TcShape} {vals : List Value}
    (he : X.get (g, j) = some ⟨2328, .tc (.st a vals sh)⟩) (jj : Nat) :
    tcDataCell L g sh a jj = ⟨g / L.block, g % L.block / 32 % 4 * 32 + laneOf L g % 16,
      256 + (if laneOf L g < 16 then 0 else 64) + jj⟩ := by
  obtain ⟨i, kk, -, hs⟩ := st_static hp hX hf base he
  rcases hs with ⟨-, ha, hsh, -⟩ | ⟨h, -⟩
  · rw [ha, hsh]
    exact cell_split L g 256 64 kk jj (by omega)
  · exact absurd h (by decide)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end

/-! ## Protocol.Values.QueryCovered -/

section

public section

/-! # The query tile is covered by the prologue's query stores

Every lane of an MMA's CTA crosses the first barrier-one rendezvous (`first_arrival`) after all
its query stores (`query_before_sync`), and every byte of the tile is a byte of one store
(`qOff_onto`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX PTX.Proof

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **Every byte of the query tile of an MMA's CTA is covered by a query store.** -/
theorem query_covered (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {h f pc dst s acc mask l}
    (mma : X.get (h,f) = some ⟨pc,.tc (.mma dst s acc mask)⟩) (inq : Iface.InQ L l)
    (cta : l.cta = h / L.block) :
    ∃ g k a bs, ∃ i : Fin 8, X.get (g,k) = some ⟨526+6*i.val,.wr a bs⟩ ∧ a.Covers l := by
  obtain ⟨-,range,-⟩ := Mma.Export.operands_all hp hX hf mma
  have flen : f < (X.tr h).length := (List.getElem?_eq_some_iff.mp mma).1
  have late := Export.after_initialization hp hX mma
    (fun _ => nofun) (by
      simp only [Export.afterInit]; simp; omega)
  obtain ⟨space,qlo,qhi⟩ := inq
  obtain ⟨t,i,w,b,ht,hi,hw,hb,eq⟩ := Lib.qOff_onto (off := l.addr - (L.sharedBase + 196608))
    (by omega)
  have blk : L.block = 256 := hp.block
  obtain ⟨g, gdiv, gmod⟩ : ∃ g, g / L.block = h / L.block ∧ g % L.block = t :=
    ⟨h / L.block * L.block + t, by rw [blk]; omega, by rw [blk]; omega⟩
  obtain ⟨u,p,sync,zero⟩ := Shared.first_arrival (g := g) hp hX flen
    (by omega) gdiv
  have lo := Export.first_barrier_pc hp hX sync zero
    (by omega)
  subst lo
  obtain ⟨v,-,a,bs,get,loc,size⟩ := Prologue.Export.query_before_sync hp hX sync ⟨i,hi⟩ ⟨w,hw⟩
  refine ⟨g,v,a,bs,⟨i,hi⟩,get,?_⟩
  have bound := (Lib.qSwz_spec t ht).1
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [loc, size, gmod, gdiv] <;> omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.QueryTile -/

section

public section

/-! # The query tile as the prologue stores it

Every query store writes a word of two bf16 numbers or zero (`query_word`), no location is stored
twice (`query_once`), and every byte of the tile of an MMA's CTA is stored (`query_covered`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX

/-- **The query tile as the prologue stores it.** -/
theorem query_tile {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (words : RoleBytes L X) : Iface.QueryTile L X where
  word he := Prologue.Export.query_word hp hX hf he
  once he he' loc := Prologue.Export.query_once hp hX hf words he he' loc
  covered mma inq cta := query_covered hp hX hf mma inq cta

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.FinalWord -/

section

-- domain: complete
public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX

/-- An output scalar has an actual issuing store. All epilogue stores that
overlap any of its four bytes agree on that byte's value. -/
@[expose] def StoredWord (X : Execution) (l : Loc) (v : Value) : Prop :=
  (∃ i pc a bs, X.get i=some ⟨pc,.wr a bs⟩ ∧ a.loc=l ∧ a.size=4) ∧
  ∀ j<4, ∀ i pc a bs, X.get i=some ⟨pc,.wr a bs⟩ → pc ∈ Shared.outputSites →
    a.Covers (l.at j) → wbyte a bs (l.at j)=some (v.byteAt j)

/-- A strict order has a maximal element among the members of a list that satisfy `P`, when one
does. -/
private theorem exists_max_of_list {α : Type*} {r : α → α → Prop} (irrefl : ∀ x, ¬ r x x)
    (trans : ∀ x y z, r x y → r y z → r x z) (P : α → Prop) :
    ∀ (xs : List α), (∃ x ∈ xs, P x) → ∃ x ∈ xs, P x ∧ ∀ y ∈ xs, P y → ¬ r x y
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | x :: xs, h => by
    by_cases hx : ∃ y ∈ xs, P y
    · obtain ⟨z, hz, hPz, hmax⟩ := exists_max_of_list irrefl trans P xs hx
      by_cases hP : P x ∧ r z x
      · refine ⟨x, List.mem_cons_self, hP.1, fun y hy hPy hxy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact irrefl _ hxy
        · exact hmax y hy hPy (trans _ _ _ hP.2 hxy)
      · refine ⟨z, List.mem_cons_of_mem _ hz, hPz, fun y hy hPy hzy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hP ⟨hPy, hzy⟩
        · exact hmax y hy hPy hzy
    · obtain ⟨y, hy, hPy⟩ := h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨y, List.mem_cons_self, hPy, fun z hz hPz _ => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact irrefl _ ‹_›
          · exact hx ⟨z, hz, hPz⟩⟩
      · exact absurd ⟨y, hy, hPy⟩ hx

/-- **The memory after an execution holds the byte that all writers of a byte agree on**, when
the writers are finitely many (all in `ws`) and there is one. -/
private theorem final_agree {L : Launch} {mem0 : Mem0} {X : Execution} {m : FinalMem}
    (hf : IsFinal L mem0 X m) {l : Loc}
    {ws : List AsyncCopy.Ref} (hws : ∀ w a bs, X.MemWrites w a bs → a.Covers l → w ∈ ws)
    {w : AsyncCopy.Ref} {a : Acc} {bs : List Byte} (hw : X.MemWrites w a bs) (hc : a.Covers l)
    {v : Option Byte} (hv : ∀ w a bs, X.MemWrites w a bs → a.Covers l → wbyte a bs l = v) :
    m l = some v := by
  obtain ⟨co, hco, hf⟩ := hf
  refine (hf l).2.2 v ?_ fun w a bs hmax hw => hv w a bs hw ?_
  · obtain ⟨u, -, hu, hmax⟩ := exists_max_of_list hco.irrefl hco.trans
      (fun u => ∃ a bs, X.MemWrites u a bs ∧ a.Covers l) ws
      ⟨w, hws w a bs hw hc, a, bs, hw, hc⟩
    refine ⟨u, hu, fun w' a' bs' hw' hc' =>
      hmax w' (hws w' a' bs' hw' hc') ⟨a', bs', hw', hc'⟩⟩
  · obtain ⟨⟨a0, bs0, hw0, hc0⟩, -⟩ := hmax
    obtain ⟨hfp, rfl⟩ := hw0.unique hw
    obtain ⟨h1, h2⟩ := hc0
    refine ⟨?_, ?_⟩
    · rwa [← hfp.1]
    · rwa [← hfp.1, ← hfp.2]

/-- Coherence selects a maximal writer separately for each byte. All possible
writers belong to the finite traces of the launched threads. -/
theorem final_word {Q L m X mf l v} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : IsFinal L m X mf)
    (gl : l.space=.global) (word : StoredWord X l v) :
    ∀ j<4, mf (l.at j)=some (some (v.byteAt j)) := by
  intro j bound
  obtain ⟨⟨i,pc,a,bs,get,loc,size⟩,agree⟩ := word
  have covers : a.Covers (l.at j) := by simp [Acc.Covers,Loc.InRange,Loc.at,loc,size,bound]
  let writes := (List.range L.threads).flatMap fun g =>
    (List.range (X.tr g).length).map fun k => AsyncCopy.Ref.thread (g,k)
  refine final_agree hf (ws := writes) (w := .thread i) (a := a) (bs := bs)
    ?_ (.inl ⟨pc,get⟩) covers ?_
  · intro w a bs wr cov
    obtain ⟨⟨g,k⟩,pc,_,rfl,ev,_⟩ := Shared.global_writer hp hX wr.intent (cov.1.symm.trans gl)
    have hg := V5.Frame.lt_of_get hX ev
    have hk := (List.getElem?_eq_some_iff.mp ev).1
    unfold writes
    exact List.mem_flatMap.mpr ⟨g,List.mem_range.mpr hg,
      List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩
  · intro w dst data wr cov
    obtain ⟨i,pc,bytes,rfl,ev,site⟩ := Shared.global_writer hp hX wr.intent (cov.1.symm.trans gl)
    have eq := wr.unique (show X.MemWrites (.thread i) dst bytes from .inl ⟨pc,ev⟩)
    rw [eq.2]
    exact agree j bound i pc dst bytes ev site cov

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.QueryElement -/

section

public section

/-! # The A elements of a QK MMA are numbers

The A byte an MMA reads from the query tile is a byte of a query store covering it (its source is
a write of the byte, `Hidden` gives it one because a covering store precedes the read). The two
bytes of an element lie in one aligned four-byte word, and one store writes each location, so they
are two bytes of one `QueryWord`: half of two bf16 numbers or of the zero word. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX Protocol Protocol.Shared

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The A byte an MMA reads is the byte of a query store covering it.** -/
theorem query_byte (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (T : Iface.QueryTile L X) {g k pc dst s acc mask ops idx l}
    (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩)
    (hops : X.async.mmaOperands (g, k) = some ops) (hl : s.byteLoc .a idx = some l) :
    ∃ gs ks a bs, ∃ i : Fin 8, X.get (gs, ks) = some ⟨526 + 6 * i.val, .wr a bs⟩ ∧
      a.Covers l ∧ a.size = 4 ∧ a.loc.addr % 4 = 0 ∧ ops.a[idx]? = some (wbyte a bs l) := by
  obtain ⟨obs, hrd, hget⟩ := hX.mma_read_exists (isB := false) ⟨pc, he⟩ hops (by simpa using hl)
  obtain ⟨-, -, tile⟩ := Mma.Export.operands_all hp hX hf he
  obtain ⟨space, cta, lo, hi⟩ := tile .a idx l hl
  have inq : Iface.InQ L l := ⟨space, lo, hi⟩
  have memr : X.MemReads (.async (g, k) (.mmaRead false idx)) { loc := l, size := 1 } [obs] :=
    ⟨obs, hrd, rfl, rfl⟩
  have rintent : X.Intent (.async (g, k) (.mmaRead false idx)) { loc := l, size := 1 } false :=
    ⟨rfl, rfl, .inl ⟨dst, s, acc, mask, ⟨pc, he⟩, by simpa using hl⟩⟩
  have cov : ({ loc := l, size := 1 } : Acc).Covers l := by simp [Acc.Covers, Loc.InRange]
  have hat : l.at 0 = l := by simp [Loc.at]
  obtain ⟨gs, ks, a0, bs0, i0, get0, cov0⟩ := T.covered he inq cta
  have memw : X.MemWrites (.thread (gs, ks)) a0 bs0 := Or.inl ⟨_, get0⟩
  have hh := hX.hidden _ _ _ 0 _ _ _ memr (by simp) memw (by simpa [hat] using cov0)
    (by simpa [hat] using query_write_read hp hX hf memw.intent rintent cov0 cov inq)
  have hrf := (hX.rf _ _ _ memr).2 0 (by simp)
  cases hs : X.rf (.async (g, k) (.mmaRead false idx)) 0 with
  | none => simp [hs] at hh
  | some w =>
    rw [hs] at hrf
    obtain ⟨a', bs', hw, hc, hv⟩ := hrf
    rw [hat] at hc hv
    obtain ⟨g1, k1, bs1, i1, j1, rfl, get1, lane, loc, size⟩ :=
      query_store_facts hp hX hf hw.intent hc inq
    rcases hw with ⟨pc1, get1'⟩ | ⟨old, pc1, get1'⟩
    · rw [get1] at get1'
      obtain ⟨-, hk⟩ := Event.mk.inj (Option.some.inj get1')
      obtain ⟨-, rfl⟩ := Kind.wr.inj hk
      have hobs : obs = wbyte a' bs1 l := by simpa using hv
      have align := hp.sharedAlignment
      have swz := (Lib.qSwz_spec _ lane).2
      refine ⟨g1, k1, a', bs1, i1, get1, hc, size, ?_, hobs ▸ hget⟩
      rw [loc]
      simp only
      omega
    · rw [get1] at get1'
      cases Option.some.inj get1'

/-- **Every A element of a QK MMA is a number.** -/
theorem query_element (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (T : Iface.QueryTile L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g k pc dst s acc mask ops} (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩)
    (hq : s.aTmem = none) (hops : X.async.mmaOperands (g, k) = some ops) {row kk : Nat}
    (hrow : row < 64) (hk : kk < 16) :
    ∃ y, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row kk = .ok y := by
  obtain ⟨-, -, -, -, hEa, hEb, -, -, -, hloc⟩ := Mma.Export.issue_shape hp hX hf base he
  obtain ⟨-, -, -, b, hd⟩ := Mma.Export.columns hp hX hf base he
  have hw : s.descriptor.kind.width = 2 ∧ TcMma.Operand.bytes .a s.descriptor = 2048 := by
    rcases hd with ⟨j, -, -, -, hd⟩ | ⟨j, -, -, hat, -⟩
    · rw [hd]; exact ⟨rfl, rfl⟩
    · rw [hq] at hat; cases hat
  obtain ⟨hw2, hbytes⟩ := hw
  have hl0 : ∃ l0, s.byteLoc .a (2 * (row * 16 + kk)) = some l0 := by
    rcases hloc .a (2 * (row * 16 + kk)) (by omega) with h | ⟨-, h⟩
    · exact h
    · simp [TcMma.aCell, hq] at h
  obtain ⟨l0, hl0⟩ := hl0
  have hl1 : s.byteLoc .a (2 * (row * 16 + kk) + 1) = some ⟨l0.space, l0.cta, l0.addr + 1⟩ := by
    rw [TcMma.OperandSpec.byteLoc_pair s .a _ hw2 hEa hEb, hl0]
    rfl
  have even := TcMma.OperandSpec.byteLoc_even s .a _ hw2 hEa hEb hl0
  obtain ⟨g0, k0, a0, bs0, i0, get0, cov0, sz0, al0, ob0⟩ := query_byte hp hX hf T he hops hl0
  obtain ⟨g1, k1, a1, bs1, i1, get1, cov1, sz1, al1, ob1⟩ := query_byte hp hX hf T he hops hl1
  obtain ⟨sp0, ct0, lo0, hi0⟩ := cov0
  obtain ⟨sp1, ct1, lo1, hi1⟩ := cov1
  simp only at sp0 ct0 lo0 hi0 sp1 ct1 lo1 hi1
  have hloc : a0.loc = a1.loc := by
    have ext : ∀ x y : Loc, x.space = y.space → x.cta = y.cta → x.addr = y.addr → x = y :=
      fun ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2 h3 => by simp_all
    exact ext _ _ (sp0.symm.trans sp1) (ct0.symm.trans ct1) (by omega)
  obtain ⟨rfl, rfl⟩ := T.once get0 get1 hloc
  rw [get0] at get1
  obtain ⟨-, hk1⟩ := Event.mk.inj (Option.some.inj get1)
  obtain ⟨-, rfl⟩ := Kind.wr.inj hk1
  simp only [wbyte] at ob0 ob1
  have wd := T.word get0
  simp only [sz0] at hi0
  have e1 : l0.addr + 1 - a0.loc.addr = (l0.addr - a0.loc.addr) + 1 := by omega
  rw [← hloc, e1] at ob1
  rcases (by omega : l0.addr - a0.loc.addr = 0 ∨ l0.addr - a0.loc.addr = 2) with h | h <;>
    rw [h] at ob0 ob1 <;> rcases wd with ⟨x, y, hxy⟩ | hz
  · obtain ⟨x0, x1⟩ := hxy 0 (by omega)
    obtain ⟨y0, y1⟩ := hxy 1 (by omega)
    refine ⟨x, TcMma.element_of_bytes (Or.inr rfl) fun z hz => ?_⟩
    interval_cases z
    · simpa [ob0] using x0
    · simpa [ob1] using y0
  · refine ⟨0, Lib.zero_elem (p := 0) (Or.inl rfl) ?_ ?_⟩
    · rw [ob0]; simpa using hz 0 (by omega)
    · rw [ob1]; simpa using hz 1 (by omega)
  · obtain ⟨x0, x1⟩ := hxy 0 (by omega)
    obtain ⟨y0, y1⟩ := hxy 1 (by omega)
    refine ⟨y, TcMma.element_of_bytes (Or.inr rfl) fun z hz => ?_⟩
    interval_cases z
    · simpa [ob0] using x1
    · simpa [ob1] using y1
  · refine ⟨0, Lib.zero_elem (p := 2) (Or.inr rfl) ?_ ?_⟩
    · rw [ob0]; simpa using hz 2 (by omega)
    · rw [ob1]; simpa using hz 3 (by omega)

/-- **The A elements field of `Elements`**: every completed QK MMA's A elements are numbers. -/
theorem elements_q (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (T : Iface.QueryTile L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {i d s acc mask ops row k} (hi : X.MmaIssue i d s acc mask) (hq : s.aTmem = none)
    (hops : X.async.mmaOperands i = some ops) (hrow : row < 64) (hk : k < 16) :
    ∃ x, Assumption.idealMmaElement (.f16 .bf16 .f32) .a ops.a row k = .ok x := by
  obtain ⟨g, k'⟩ := i
  obtain ⟨pc, he⟩ := hi
  exact query_element hp hX hf T base he hq hops hrow hk

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Tmem.CommitCount -/

section

public section

/-! # The commits before a score commit

The score commit of block `b` is preceded by at most `b / 2` commits to the slot of its parity:
the blocks of one slot commit once each, in order. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar
open PTX PTX.MbarRing
open PTX.V5.Core (countP_take_mono)
open PTX.V5.Domain (commitsTo)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **At most `b / 2` score commits of the slot precede the commit of block `b`.** -/
public theorem commits_before_commit (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X)
    (words : RoleBytes L X) {c s y k sp b} (hy : y < L.threads) (warp : y%L.block/32 = 7)
    (he : X.get (y,k) = some ⟨2499,.tc (.commit sp)⟩)
    (hb : V5.pollRound 2462 ((X.tr y).take k) = b+1) (slot : s.val = b%2) :
    ((X.tr y).take k).countP (commitsTo ((Object.score s).loc L c)) ≤ b/2 := by
  apply Lib.count_le_tags (fun j => (V5.pollRound 2462 (((X.tr y).take k).take j) - 1)/2)
  · intro j e atJ kind
    obtain ⟨ji,atJ'⟩ := take_event atJ
    obtain ⟨sp1,get1,s1⟩ := score_receipt hp hX hf rows hy atJ' kind
    obtain ⟨pos,-,-⟩ := Mma.Export.score_polls hp hX hf warp get1
    have mono := countP_take_mono (V5.okPollAt 2462) (X.tr y) ji.le
    rw [List.take_take,Nat.min_eq_left ji.le]
    change V5.pollRound 2462 _ ≤ V5.pollRound 2462 _ at mono
    by_contra hne
    have heq : V5.pollRound 2462 ((X.tr y).take j) = b + 1 := by omega
    exact absurd (Mma.Export.score_unique hp hX hf words warp get1 he (by omega)) (by omega)
  · intro j j' e f ekh ek ejh ej eq
    obtain ⟨ji,ek'⟩ := take_event ekh
    obtain ⟨ji',ej'⟩ := take_event ejh
    obtain ⟨sp1,get1,s1⟩ := score_receipt hp hX hf rows hy ek' ek
    obtain ⟨sp2,get2,s2⟩ := score_receipt hp hX hf rows hy ej' ej
    obtain ⟨p1,-,-⟩ := Mma.Export.score_polls hp hX hf warp get1
    obtain ⟨p2,-,-⟩ := Mma.Export.score_polls hp hX hf warp get2
    rw [List.take_take,List.take_take,Nat.min_eq_left ji.le,Nat.min_eq_left ji'.le] at eq
    exact Mma.Export.score_unique hp hX hf words warp get1 get2 (by omega)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Scalar

end
end

/-! ## Protocol.P.Phase -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.P
open PTX PTX.V5.Progress PTX.MbarRing Scalar
open PTX.V5.Core (countP_take_mono)

/-- Lane zero's arrivals on a probability slot are bounded by a tag of the arrival's ordinal
among its publications. -/
theorem arrivals_le {Q L X c s y n} (rows : MbarRows Q L X) (hy : y<L.threads)
    (bound : ∀ k tx cnt rel sc,
      X.get (y,k)=some ⟨1013,.arrive ((Object.prob s).loc L c) tx cnt rel sc⟩ →
      s.val=((X.tr y).take k).countP (fun a => a.pc==1013)%2 →
      ((X.tr y).take k).countP (fun a => a.pc==1013)/2<n) :
    V5.arrivals ((Object.prob s).loc L c) (X.tr y)≤n := by
  let p (e : Event) := e.pc==1013
  let num (k : Nat) := ((X.tr y).take k).countP p
  apply Lib.count_le_tags (fun k => num k/2)
  · intro k e he use
    obtain ⟨tx,n,rel,sc,eq,slot⟩ := arrival_event rows hy he use
    exact bound k tx n rel sc (eq ▸ he) slot
  · intro k j e f he ue hf uf eq
    obtain ⟨_,_,_,_,tag,pos⟩ := arrival_event rows hy he ue
    obtain ⟨_,_,_,_,tag',pos'⟩ := arrival_event rows hy hf uf
    change s.val=num k%2 at pos
    change s.val=num j%2 at pos'
    have tags : num k=num j := by change num k/2=num j/2 at eq; omega
    have a := nthEv_eq (p := p) he (by simp [tag,p])
    have b := nthEv_eq (p := p) hf (by simp [tag',p])
    exact a.symm.trans ((congrArg (nthEv X p y) tags).trans b)

/-- The publisher can be ahead by one P arrival globally: each later publication
requires its own completed poll on the output of the preceding PV. -/
theorem arrival_bound {Q L m X c g s} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (init : Mbar.InitRows L X) (words : RoleBytes L X) (wait : Waiting L m X (.prob s) c g) :
    V5.arrivals ((Object.prob s).loc L c) (X.tr (c*L.block)) ≤
      (Object.prob s).visits (V5.pollRound 2510 (X.tr g)+1) := by
  have budget := done_count hp hX followed rows words wait
  obtain ⟨q,sc,hn⟩ := wait
  obtain ⟨Y,hY,_,get⟩ := id hn
  have hg := hn.lt
  obtain ⟨cta,_,_,_⟩ := wait_obj (rows Y hY) hg get
  have hc : c<L.grid := by rw [←cta]; apply Nat.div_lt_of_lt_mul; simpa [Launch.threads,
    Nat.mul_comm] using hg
  let y := c*L.block
  have cy : y/L.block=c := by simp [y,hp.block]
  have hy : y<L.threads := by simp only [y,hp.block,Launch.threads] at *; omega
  have obj := notification hp hX (followed X hX) (rows X hX) init (c := c) (.inr rfl)
  have live := Mbar.next_published hp hX hn (by decide : Export.afterInit 2510=true) (10 : Fin 12)
  change X.objects (Object.done.loc L (g/L.block))≠[] at live
  rw [cta] at live
  obtain ⟨st,state⟩ := Unit.final_of_init hX obj.init obj.noInval live
  have poll := okPolls_le_phase (g := y) hX obj.δ_le (obj.pclean hX) obj.noInval
    (fun _ _ _ _ _ he => obj.parity he) state
  have cap := obj.phase_le_commit_count hX state
  apply arrivals_le (rows X hX) hy
  intro k tx n rel sc get slot
  have cnt := (Softmax.Export.arrival_polls hp hX (followed X hX) get).1
  have ord := Scalar.count (rows X hX) hy Object.done k
  change V5.okPolls (Object.done.loc L (y/L.block)) ((X.tr y).take k)=
    (V5.pollRound 2239 ((X.tr y).take k)+1-1-0)/1 at ord
  simp only [Nat.add_sub_cancel,Nat.sub_zero,Nat.div_one,cy] at ord
  have mono := countP_take_mono (V5.okPoll (Object.done.loc L c)) (X.tr y)
    (List.getElem?_eq_some_iff.mp get).1.le
  rw [List.take_length] at mono
  change V5.okPolls _ ((X.tr y).take k)≤V5.okPolls _ (X.tr y) at mono
  rw [ord,cnt] at mono
  change ((X.tr y).take k).countP (fun a => a.pc==1013)/2<
    (V5.pollRound 2510 (X.tr g)+1+2-1-s.val)/2
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.P

end
end

/-! ## Protocol.P.Arrived -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.P
open PTX PTX.V5.Progress PTX.MbarRing Scalar MbarRow
open PTX.V5.Core (countP_take_mono)

/-- A thread that has succeeded in `r` PV polls has seen `r` published probability blocks: lane
zero has made an arrival whose ordinal is at least `r-1`. -/
theorem polls_arrive {Q L m X z k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (rows : MbarRows Q L X)
    (init : Mbar.InitRows L X) (free : ∀ l, ∀ r ∈ X.objects l, r.fault=none)
    (he : X.get (z,k)=some e) (nu : ∀ f, e.kind≠.ub f) (site : Export.afterInit e.pc)
    (pos : 0<V5.pollRound 2510 ((X.tr z).take k)) :
    ∃ i l tx cnt rel sc, X.get (z/L.block*L.block,i)=some ⟨1013,.arrive l tx cnt rel sc⟩ ∧
      V5.pollRound 2510 ((X.tr z).take k)≤((X.tr (z/L.block*L.block)).take i).countP
        (fun a => a.pc==1013)+1 := by
  by_contra none
  push Not at none
  have hz := V5.Frame.lt_of_get hX he
  let c := z/L.block
  let r := V5.pollRound 2510 ((X.tr z).take k)
  let s : Fin 2 := ⟨(r+1)%2,by omega⟩
  have hc : c<L.grid := Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hz)
  have hy : c*L.block<L.threads := by simp only [Launch.threads,hp.block] at *; omega
  have cnt := Scalar.count rows hz (Object.prob s) k
  change V5.okPolls ((Object.prob s).loc L c) ((X.tr z).take k)=(Object.prob s).visits r at cnt
  have obj := probability hX rows init (c := c) s
  have offset (u : Fin 2) : initOffset ⟨7+2*u.val,by have := u.isLt; omega⟩=Iface.pReady u := by
    fin_cases u <;> rfl
  have live := Mbar.event_published hp hX he nu site ⟨7+2*s.val,by have := s.isLt; omega⟩
  rw [offset s] at live
  obtain ⟨st,state⟩ := Unit.final_of_init hX obj.init obj.noInval live
  have poll := obj.okPolls_le hX z state
  have ceiling := Lib.unit_phase_le hX obj (free _) state
  have mono := countP_take_mono (V5.okPoll ((Object.prob s).loc L c)) (X.tr z)
    (List.getElem?_eq_some_iff.mp he).1.le
  rw [List.take_length] at mono
  change V5.okPolls _ ((X.tr z).take k)≤V5.okPolls _ (X.tr z) at mono
  have upper : V5.arrivals ((Object.prob s).loc L c) (X.tr (c*L.block))≤(r-s.val)/2 := by
    apply arrivals_le (rows) hy
    intro j tx n rel sc get slot
    have : ((X.tr (c*L.block)).take j).countP (fun a => a.pc==1013)+1<r :=
      none j _ tx n rel sc get
    change s.val=_%2 at slot
    change _/2<(r-s.val)/2
    omega
  have : (Object.prob s).visits r=(r+2-1-s.val)/2 := rfl
  have sv : s.val=(r+1)%2 := rfl
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.P

end
end

/-! ## Protocol.Values.KvCopies -/

section

public section

/-! # The copies of a use of a ring slot cover it

The ready barrier of a ring slot completes use `u` only when the eight copies of the use are
counted (`SingleTmaRing.consumer_observes`), and the eight boxes of 8192 bytes lie in the slot's
K and V tiles and are disjoint (two copies of one use that write one byte are one event), so they
cover the 65536 bytes of the two tiles. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX Protocol Protocol.Shared Lib

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A copy of the ready barrier of slot `σ` of CTA `c` writes bytes of that slot in that CTA.** -/
theorem copy_dest (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {gl kl pc a sp x y z l c} {σ : Fin 3}
    (he : X.get (gl, kl) = some ⟨pc, .tensorIssue a sp⟩) (hm : sp.mbar = Iface.kvReadyLoc L c σ)
    (hw : TensorCopy.writeLoc sp x y z = some l) : l.cta = c ∧ Iface.InSlot L σ.val l.addr := by
  have intent : X.Intent (.async (gl, kl) (.write (.load x y z))) { loc := l, size := 1 } true :=
    ⟨rfl, sp, a, ⟨pc, he⟩, hw, rfl⟩
  have cov : ({ loc := l, size := 1 } : Acc).Covers l := by simp [Acc.Covers, Loc.InRange]
  obtain ⟨g, k, pc', a', sp', x', y', z', σ', heq, he', bar, lcta, lslot, -⟩ :=
    copy_write_facts hp hX hf intent cov (fun _ _ => nofun)
  cases heq
  obtain ⟨-, -, rfl⟩ := Event.mk.inj (Option.some.inj (he.symm.trans he'))
  obtain ⟨-, hc, hs⟩ := Loc.mk.inj (hm.symm.trans bar)
  have hσ : σ' = σ := Fin.ext (by
    have : L.sharedBase + Iface.kvReady σ = L.sharedBase + Iface.kvReady σ' := hs
    simp only [Iface.kvReady] at this
    omega)
  exact ⟨lcta.trans hc.symm, hσ ▸ lslot⟩

/-- **A copy item of a use of slot `σ` of CTA `c`** is a notified copy of the use, of a box of a
slab of a block that exists, into the CTA. -/
theorem item_facts (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (form : Iface.KvCopyForm Q L X) {c u} {σ : Fin 3} (hcg : c < L.grid)
    {k : SingleTmaRing.Kind ((KV.decl Q L X c).slot σ)}
    (hx : (k, u) ∈ SingleTmaRing.SF X ((KV.decl Q L X c).slot σ)) (hk : k.val ≠ 0) :
    ∃ pc a sp o r sl kvh isV hh dst bar,
      X.get (SingleTmaRing.opF X ((KV.decl Q L X c).slot σ) k u) = some ⟨pc, .tensorIssue a sp⟩ ∧
      sp.mbar = Iface.kvReadyLoc L c σ ∧
      SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ)
        (SingleTmaRing.opF X ((KV.decl Q L X c).slot σ) k u) = u ∧
      X.tensor (SingleTmaRing.opF X ((KV.decl Q L X c).slot σ) k u) = some o ∧ o.spec = sp ∧
      o.effects.notified = true ∧ r < Q.b ∧ sl < 2 * Q.blocks r ∧ kvh < kvHeads ∧ isV ≤ 1 ∧
      hh ≤ 1 ∧ dst % 1024 = 0 ∧ sp = Lib.kvCopySpec Q c (kvh * Q.headCols + 128 * isV + 64 * hh)
        (Q.page r sl * Q.pageRows + kvh * Q.headRows) dst bar := by
  have ring := KV.ready_slot hp hX hf rows init hcg σ
  obtain ⟨pc, a, sp, o, he, hm, hu, ho, hos, hn⟩ := SingleTmaRing.item_copy hX ring hx hk
  generalize SingleTmaRing.opF X ((KV.decl Q L X c).slot σ) k u = e at he hu ho ⊢
  obtain ⟨gl, kl⟩ := e
  obtain ⟨r, sl, kvh, isV, hh, dst, bar, hr, hs, hkvh, hV, hH, hal, hsp⟩ := form he
  obtain ⟨l0, h0⟩ := copy_first Q (gl / L.block) (kvh * Q.headCols + 128 * isV + 64 * hh)
    (Q.page r sl * Q.pageRows + kvh * Q.headRows) dst bar
  have spec : sp = Lib.kvCopySpec Q (gl / L.block) (kvh * Q.headCols + 128 * isV + 64 * hh)
      (Q.page r sl * Q.pageRows + kvh * Q.headRows) dst bar := hsp
  obtain ⟨-, hc1, -⟩ := Lib.copy_foot Q _ _ _ dst bar h0
  rw [← spec] at h0
  obtain ⟨hc0, -⟩ := copy_dest hp hX hf he hm h0
  rw [← hc1, hc0] at spec
  exact ⟨pc, a, sp, o, r, sl, kvh, isV, hh, dst, bar, he, hm, hu, ho, hos, hn, hr, hs, hkvh, hV,
    hH, hal, spec⟩

private theorem slot_range {a : Nat} {σ : Fin 3} (h : Iface.InSlot L σ.val a) :
    (L.sharedBase + 32768 * σ.val ≤ a ∧ a < L.sharedBase + 32768 * σ.val + 32768) ∨
    (L.sharedBase + 98304 + 32768 * σ.val ≤ a ∧
      a < L.sharedBase + 98304 + 32768 * σ.val + 32768) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, lt_of_lt_of_eq h2 (by ring)⟩
  · exact .inr ⟨h1, lt_of_lt_of_eq h2 (by ring)⟩

/-- **A byte of slot `σ` of CTA `c` is written by a copy of any use the ready barrier completed.**
The copy's box is of a slab of a block that exists. -/
theorem ring_copy_exists (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X) (words : RoleBytes L X)
    (hu : NoUbOutside L X) (form : Iface.KvCopyForm Q L X) {c u l} {σ : Fin 3} (hcg : c < L.grid)
    (hsp : l.space = .shared) (hc : l.cta = c) (hs : Iface.InSlot L σ.val l.addr)
    (hpoll : u < V5.okPolls (KV.Ring.ready.obj L c σ) (X.tr (KV.leader L X c 7))) :
    ∃ gl kl pc a sp o x y z r sl kvh isV hh dst bar,
      X.get (gl, kl) = some ⟨pc, .tensorIssue a sp⟩ ∧ X.tensor (gl, kl) = some o ∧ o.spec = sp ∧
      o.effects.notified = true ∧ TensorCopy.writeLoc sp x y z = some l ∧
      copyUseOf X (ringSlot Q L X c σ) (.async (gl, kl) (.write (.load x y z))) = u ∧
      sp.mbar = Iface.kvReadyLoc L c σ ∧ r < Q.b ∧
      sl < 2 * Q.blocks r ∧ kvh < kvHeads ∧ isV ≤ 1 ∧ hh ≤ 1 ∧ dst % 1024 = 0 ∧
      sp = Lib.kvCopySpec Q c (kvh * Q.headCols + 128 * isV + 64 * hh)
        (Q.page r sl * Q.pageRows + kvh * Q.headRows) dst bar := by
  have ring := KV.ready_slot hp hX hf rows init hcg σ
  have fits := KV.slot_fits (Q := Q) (X := X) (L := L) (c := c) (s := σ)
  let kind : Fin 8 → SingleTmaRing.Kind ((KV.decl Q L X c).slot σ) := fun i =>
    ⟨i.val + 1, by have := i.isLt; change _ < 8 + 1; omega⟩
  have mem : ∀ i, (kind i, u) ∈ SingleTmaRing.SF X ((KV.decl Q L X c).slot σ) := fun i =>
    (SingleTmaRing.consumer_observes hX ring fits (b := 0) hpoll (kind i)).1
  have nz : ∀ i, (kind i).val ≠ 0 := fun i => by simp [kind]
  choose pc a sp o r sl kvh isV hh dst bar he hm hu' ho hos hn hr hs' hk hV hH hal hspec using
    fun i => item_facts hp hX hf rows init form hcg (mem i) (nz i)
  let e : Fin 8 → EvId := fun i => SingleTmaRing.opF X ((KV.decl Q L X c).slot σ) (kind i) u
  have hui : ∀ i, SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (e i) = u := hu'
  have einj : ∀ i j, e i = e j → i = j := fun i j h => Fin.ext (by
    have := congrArg Fin.val (SingleTmaRing.item_inj ring (mem i) (mem j) (nz i) (nz j) h)
    simpa [kind] using this)
  have onto : ∀ i t, t < 8192 → ∃ x y z, TensorCopy.writeLoc (sp i) x y z =
      some ⟨.shared, c, dst i + t⟩ := fun i t ht => by
    rw [hspec i]
    exact copy_onto Q c _ _ (dst i) (bar i) rfl rfl (by simp) (by simp; omega)
  have inslot : ∀ i t, t < 8192 → Iface.InSlot L σ.val (dst i + t) := fun i t ht => by
    obtain ⟨x, y, z, hw⟩ := onto i t ht
    exact (copy_dest hp hX hf (he i) (hm i) hw).2
  have intent : ∀ i x y z l, TensorCopy.writeLoc (sp i) x y z = some l →
      X.Intent (.async (e i) (.write (.load x y z))) { loc := l, size := 1 } true :=
    fun i x y z l hw => ⟨rfl, sp i, a i, ⟨pc i, he i⟩, hw, rfl⟩
  have cover : ∀ l : Loc, ({ loc := l, size := 1 } : Acc).Covers l := fun l => by
    simp [Acc.Covers, Loc.InRange]
  have hd : ∀ i j, i ≠ j → dst i + 8192 ≤ dst j ∨ dst j + 8192 ≤ dst i := by
    intro i j ne
    by_contra hov
    push Not at hov
    have ti : max (dst i) (dst j) - dst i < 8192 := by omega
    have tj : max (dst i) (dst j) - dst j < 8192 := by omega
    obtain ⟨xi, yi, zi, wi⟩ := onto i _ ti
    obtain ⟨xj, yj, zj, wj⟩ := onto j _ tj
    rw [show dst i + (max (dst i) (dst j) - dst i) = max (dst i) (dst j) by omega] at wi
    rw [show dst j + (max (dst i) (dst j) - dst j) = max (dst i) (dst j) by omega] at wj
    have hsl : Iface.InSlot L σ.val (max (dst i) (dst j)) := by
      have := inslot i _ ti
      rwa [show dst i + (max (dst i) (dst j) - dst i) = max (dst i) (dst j) by omega] at this
    have reg : InRing L ⟨.shared, c, max (dst i) (dst j)⟩ := by
      unfold Iface.InSlot at hsl
      have := σ.isLt
      exact ⟨rfl, show L.sharedBase ≤ max (dst i) (dst j) by omega,
        show max (dst i) (dst j) < L.sharedBase + 196608 by omega⟩
    rcases copies_use_order hp hX hf rows init words hu (intent i _ _ _ _ wi) (intent j _ _ _ _ wj)
      (cover _) (cover _) reg (fun _ _ => nofun) (fun _ _ => nofun) rfl hsl with h | h | h
    · obtain ⟨hlt, -⟩ := h
      change SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (e i) <
        SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (e j) at hlt
      rw [hui, hui] at hlt
      exact lt_irrefl _ hlt
    · simp only [AsyncCopy.Ref.async.injEq] at h
      exact ne (einj _ _ h.1)
    · obtain ⟨hlt, -⟩ := h
      change SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (e j) <
        SingleTmaRing.copyUse X ((KV.decl Q L X c).slot σ) (e i) at hlt
      rw [hui, hui] at hlt
      exact lt_irrefl _ hlt
  obtain ⟨i, lo, hi⟩ := Lib.boxes_cover (kb := L.sharedBase + 32768 * σ.val)
    (vb := L.sharedBase + 98304 + 32768 * σ.val) (by omega) dst
    (fun i t ht => slot_range (inslot i t ht)) hd (slot_range hs)
  obtain ⟨x, y, z, hw⟩ := copy_onto Q c _ _ (dst i) (bar i) hsp hc lo hi
  rw [← hspec i] at hw
  exact ⟨(e i).1, (e i).2, pc i, a i, sp i, o i, x, y, z, r i, sl i, kvh i, isV i, hh i, dst i,
    bar i, he i, ho i, hos i, hn i, hw, hu' i, hm i, hr i, hs' i, hk i, hV i, hH i, hal i, hspec i⟩

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.KvBlock -/

section

public section

/-! # A copy of the ring is the copy of one block, its use is the block over three

Every tensor copy to the ready barrier of slot `σ` is the copy of a box of the slab `h` of the
block `n` of its CTA's split, to the half `hh` of the K (`isV = 0`) or V tile, in slot `n % 3`
(the loader's copy at its loop counter `n`, or a prologue preload of block `n < 3`), and the use of
the slot it is a copy of is `n / 3`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX Protocol Protocol.Shared Lib

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The box a copy lands in is in one slot of the ring. -/
private theorem slot_of_box (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) {g k pc a sp σ s0 isV h hh col row} (_hV : isV ≤ 1) (_hH : h ≤ 1)
    (_hhh : hh ≤ 1) (s3 : s0 < 3) (he : X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩)
    (hm : sp.mbar = Iface.kvReadyLoc L (g / L.block) σ)
    (hsp : sp = Lib.kvCopySpec Q (g / L.block) col row
      (L.sharedBase + 32768 * s0 + 16384 * hh + 98304 * isV + 8192 * h) sp.mbar) :
    σ.val = s0 := by
  obtain ⟨l0, h0⟩ := copy_first Q (g / L.block) col row
    (L.sharedBase + 32768 * s0 + 16384 * hh + 98304 * isV + 8192 * h) sp.mbar
  rw [← hsp] at h0
  obtain ⟨-, -, lo, hi⟩ := Lib.copy_foot Q _ _ _ _ _ (hsp ▸ h0)
  obtain ⟨-, slot⟩ := copy_dest hp hX hf he hm h0
  unfold Iface.InSlot at slot
  have := σ.isLt
  omega

/-- **A tensor copy to the ready barrier of slot `σ` is the copy of a box of one block**. -/
theorem copy_block (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X) {g k pc a sp}
    {σ : Fin 3} (he : X.get (g, k) = some ⟨pc, .tensorIssue a sp⟩)
    (bar : sp.mbar = Iface.kvReadyLoc L (g / L.block) σ) :
    ∃ n isV h hh : Nat, n % 3 = σ.val ∧
      SingleTmaRing.copyUse X ((KV.decl Q L X (g / L.block)).slot σ) (g, k) = n / 3 ∧
      isV ≤ 1 ∧ h ≤ 1 ∧ hh ≤ 1 ∧
      2 * (Q.splits * n + (L.ctaidOf (g / L.block)).get .x) + h <
        2 * Q.blocks ((L.ctaidOf (g / L.block)).get .z) ∧
      sp = Lib.kvCopySpec Q (g / L.block)
        ((L.ctaidOf (g / L.block)).get .y * Q.headCols + 128 * isV + 64 * hh)
        (Q.page ((L.ctaidOf (g / L.block)).get .z)
          (2 * (Q.splits * n + (L.ctaidOf (g / L.block)).get .x) + h) * Q.pageRows +
          (L.ctaidOf (g / L.block)).get .y * Q.headRows)
        (L.sharedBase + 32768 * σ.val + 16384 * hh + 98304 * isV + 8192 * h) sp.mbar := by
  have hg := V5.Frame.lt_of_get hX he
  have hcg : g / L.block < L.grid :=
    Nat.div_lt_of_lt_mul (by simpa [Launch.threads, Nat.mul_comm] using hg)
  have hyp := KV.ready_slot hp hX hf rows init hcg σ
  have cls := hyp.issue he bar
  unfold SingleTmaRing.copyUse
  rcases cls with ⟨hcp, -⟩ | ⟨hδ, i, hi⟩
  · have warp : g % L.block / 32 = 6 := by
      have := (KV.leader_warp (X := X) hp hcg (by omega : 6 < 8)).2.2
      rw [hcp.trans rfl]
      exact this
    obtain ⟨site, pos, cnt, hσ⟩ := Loader.Export.copy_count hp hX hf he warp bar
    have site' : pc ∈ [2389, 2391, 2394, 2396, 2404, 2406, 2410, 2412] := site
    obtain ⟨j, D, hj, hD, hl, hsp⟩ := Loader.Export.copy_slab_at hp hX hf he site'
    have idx := Iface.copyIndex_lt site
    have nopre : ¬ (((KV.decl Q L X (g / L.block)).slot σ).δ = 1 ∧
        ∃ i, (g, k) = ((KV.decl Q L X (g / L.block)).slot σ).pCp i) := by
      rintro ⟨hδ, i, hi⟩
      exact (hyp.pre_ne hδ).2 i (by rw [← hi]; exact hcp)
    simp only [nopre, ↓reduceIte]
    have off : Iface.copyOff pc = 8192 * (Iface.copyIndex pc / 4) +
        98304 * (Iface.copyIndex pc / 2 % 2) + 16384 * (Iface.copyIndex pc % 2) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at site'
      rcases site' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    have hjσ : j % 3 = σ.val := by
      have : σ.val = (Iface.preloadCount Q L (g / L.block) +
        V5.pollRound 2374 ((X.tr g).take k) - 1) % 3 := hσ
      omega
    refine ⟨j, Iface.copyIndex pc / 2 % 2, Iface.copyIndex pc / 4, Iface.copyIndex pc % 2,
      hjσ, ?_, by omega, by omega, by omega, hl, ?_⟩
    · have bar' : sp.mbar = ((KV.decl Q L X (g / L.block)).slot σ).full := bar
      rw [bar'] at cnt
      change ((X.tr g).take k).countP (issuesTo ((KV.decl Q L X (g / L.block)).slot σ).full) /
        8 + KV.preload Q L (g / L.block) σ = j / 3
      rw [cnt]
      unfold Iface.ringVisits KV.preload
      have pc3 : Iface.preloadCount Q L (g / L.block) ≤ 3 := Nat.min_le_left _ _
      have := σ.isLt
      split_ifs <;> omega
    · have eq : D = L.sharedBase + 32768 * σ.val + 16384 * (Iface.copyIndex pc % 2) +
          98304 * (Iface.copyIndex pc / 2 % 2) + 8192 * (Iface.copyIndex pc / 4) := by
        rw [hD, hjσ, off]
        omega
      rw [eq] at hsp
      exact hsp
  · have hgl : g = KV.leader L X (g / L.block) (i.val / 4) := congrArg Prod.fst hi
    have ilt : i.val < 8 := i.isLt
    have warp : g % L.block / 32 < 2 := by
      have := (KV.leader_warp (X := X) hp hcg (by omega : i.val / 4 < 8)).2.2
      rw [← hgl] at this
      omega
    have pre : ((KV.decl Q L X (g / L.block)).slot σ).δ = 1 ∧
        ∃ i, (g, k) = ((KV.decl Q L X (g / L.block)).slot σ).pCp i := ⟨hδ, i, hi⟩
    simp only [pre, and_self, ↓reduceIte]
    have site : pc ∈ [211, 217, 226, 231, 253, 259, 268, 273, 295, 301, 310, 315] := by
      rcases Lib.tensor_issue_site hX he with h | h
      · exact h
      · have := Loader.Export.copy_warp hp hX hf he h
        omega
    obtain ⟨b, isV, h, hh, hV, hH, hhh, hl, hsp⟩ := Prologue.Export.preload_slab_at hp hX hf he site
    have hσb : σ.val = b.val :=
      slot_of_box hp hX hf hV hH hhh b.isLt he bar hsp
    have e : 2 * (Q.splits * b.val + (L.ctaidOf (g / L.block)).get .x) + h =
        2 * ((L.ctaidOf (g / L.block)).get .x + b.val * Q.splits) + h := by
      ring
    have := b.isLt
    refine ⟨b.val, isV, h, hh, by omega, by omega, hV, hH, hhh, by rw [e]; exact hl, ?_⟩
    rw [e, hσb]
    exact hsp

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.KvRead -/

section

public section

/-! # The operand bytes an MMA reads from a ring slot

The B operand byte an MMA reads is the byte of the tensor copy of its use that covers it: every
other write of the byte is a copy of an earlier use (before that copy), a copy of a later use
(after the read), or the allocation's store of the base word (before every copy). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX Protocol Protocol.Shared Lib

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The slot and use of an MMA's B operand reads**: the CTA `c` and slot `σ` of every byte it
reads, and its use of the slot, below the completed phases of the ready barrier. -/
theorem read_ctx (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (words : RoleBytes L X) {g k pc dst s acc mask}
    (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩) :
    ∃ c, ∃ σ : Fin 3, c < L.grid ∧ g = KV.leader L X c 7 ∧
      (∀ idx l, s.byteLoc .b idx = some l → l.cta = c ∧ Iface.InSlot L σ.val l.addr) ∧
      SingleTmaRing.readUse X ((KV.decl Q L X c).slot σ) (g, k) <
        V5.okPolls (KV.Ring.ready.obj L c σ) (X.tr g) := by
  obtain ⟨warp, elected, σ, hbyte, T, n, le, lt, slot, bound⟩ :=
    Mma.Export.read_slot hp hX hf words he
  have hg := V5.Frame.lt_of_get hX he
  have hcg : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by
    simpa [Launch.threads, Nat.mul_comm] using hg)
  have heq : KV.leader L X (g / L.block) 7 = g := by
    obtain ⟨ev, hev, rest⟩ := elected
    have := KV.leader_eq hX hg ⟨ev, (List.take_sublist k _).subset hev, rest⟩
    rwa [warp] at this
  have credit := KV.read_credit hp hX hf words rows hg warp rfl bound le lt slot (s := σ)
  refine ⟨g / L.block, σ, hcg, heq.symm, hbyte, ?_⟩
  have := SingleTmaRing.okPolls_take_le (KV.Ring.ready.obj L (g / L.block) σ) (X.tr g) k
  have h2 : SingleTmaRing.readUse X ((KV.decl Q L X (g / L.block)).slot σ) (g, k) + 1 ≤
      V5.okPolls (KV.Ring.ready.obj L (g / L.block) σ) ((X.tr g).take k) := credit
  exact lt_of_lt_of_le h2 this

/-- **Every write of a ring byte other than the copy of the read's use is before that copy or after
the read.** -/
theorem other_writes (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) {c l} {σ : Fin 3} (ring : InRing L l)
    (hc : l.cta = c) (hs : Iface.InSlot L σ.val l.addr) {gl kl x y z a}
    (w0 : X.Intent (.async (gl, kl) (.write (.load x y z))) a true) (ca : a.Covers l)
    {g k isB idx b} (rd : X.Intent (.async (g, k) (.mmaRead isB idx)) b false) (cb : b.Covers l)
    (use : copyUseOf X (ringSlot Q L X c σ) (.async (gl, kl) (.write (.load x y z))) =
      readUseOf X (ringSlot Q L X c σ) (.async (g, k) (.mmaRead isB idx))) {w' a'}
    (hw : X.Intent w' a' true) (ca' : a'.Covers l) :
    w' = .async (gl, kl) (.write (.load x y z)) ∨
      ByteCausality L X l w' (.async (gl, kl) (.write (.load x y z))) ∨
      ByteCausality L X l (.async (g, k) (.mmaRead isB idx)) w' := by
  have copy : (∀ g k, w' ≠ .thread (g, k)) → w' = .async (gl, kl) (.write (.load x y z)) ∨
      ByteCausality L X l w' (.async (gl, kl) (.write (.load x y z))) ∨
      ByteCausality L X l (.async (g, k) (.mmaRead isB idx)) w' := fun async => by
    rcases copies_use_order hp hX hf rows init words hu hw w0 ca' ca ring async
      (fun _ _ => nofun) hc hs with ⟨-, bc⟩ | heq | ⟨hgt, -⟩
    · exact .inr (.inl bc)
    · exact .inl heq
    · rcases copy_read_side hp hX hf rows init words hw rd ca' cb ring async ⟨_, _, _, rfl⟩ hc
        hs with ⟨hle, -⟩ | ⟨-, bc⟩
      · omega
      · exact .inr (.inr bc)
  by_cases base : l.addr < L.sharedBase + 4
  · rcases base_writer hp hX hw ca' ring.1 ring.2.1 base with ⟨g', k', bs, rfl, store⟩ | async
    · exact .inr (.inl (alloc_before_copy hp hX hf store ca' w0 ca (fun _ _ => nofun)
        ⟨ring.1, ring.2.1, base⟩))
    · exact copy async
  · exact copy (kv_async_write hp hX hw ca' ⟨ring.1, by omega, ring.2.2⟩)

/-- **The B operand byte an MMA reads from a ring slot is the byte of the copy of its use.** -/
theorem ring_byte (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) {g k pc dst s acc mask ops idx l c}
    {σ : Fin 3} (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩)
    (hops : X.async.mmaOperands (g, k) = some ops) (hl : s.byteLoc .b idx = some l)
    (hc : l.cta = c) (hs : Iface.InSlot L σ.val l.addr) {gl kl pcl a sp o x y z w}
    (hcp : X.get (gl, kl) = some ⟨pcl, .tensorIssue a sp⟩) (ho : X.tensor (gl, kl) = some o)
    (hosp : o.spec = sp) (hw : TensorCopy.writeLoc sp x y z = some l)
    (hb : TensorCopy.writeByte o x y z = some w)
    (use : copyUseOf X (ringSlot Q L X c σ) (.async (gl, kl) (.write (.load x y z))) =
      readUseOf X (ringSlot Q L X c σ) (.async (g, k) (.mmaRead true idx))) :
    ops.b[idx]? = some (some w) := by
  obtain ⟨obs, hrd, hget⟩ := hX.mma_read_exists (isB := true) ⟨pc, he⟩ hops (by simpa using hl)
  have memr : X.MemReads (.async (g, k) (.mmaRead true idx)) { loc := l, size := 1 } [obs] :=
    ⟨obs, hrd, rfl, rfl⟩
  have memw : X.MemWrites (.async (gl, kl) (.write (.load x y z))) { loc := l, size := 1 } [w] :=
    ⟨o, a, w, ho, hosp ▸ ⟨pcl, hcp⟩, hosp ▸ hw, hb, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have wintent := memw.intent
  have rintent : X.Intent (.async (g, k) (.mmaRead true idx)) { loc := l, size := 1 } false :=
    ⟨rfl, rfl, .inl ⟨dst, s, acc, mask, ⟨pc, he⟩, by simpa using hl⟩⟩
  have cov : ({ loc := l, size := 1 } : Acc).Covers l := by simp [Acc.Covers, Loc.InRange]
  have ring : InRing L l := by
    refine ⟨TcMma.OperandSpec.byteLoc_shared hl, ?_⟩
    have := hs
    unfold Iface.InSlot at this
    have h3 : 32768 * (σ.val + 1) ≤ 32768 * 3 := Nat.mul_le_mul_left _ σ.isLt
    generalize 32768 * (σ.val + 1) = P at *
    omega
  have before := copy_read_side hp hX hf rows init words wintent rintent cov cov ring
    (fun _ _ => nofun) ⟨_, _, _, rfl⟩ hc hs
  rcases before with ⟨-, bc⟩ | ⟨hlt, -⟩
  · have := read_byte_of_writers_hidden hX memr (k := 0) Nat.zero_lt_one
      (fun w' => w' = .async (gl, kl) (.write (.load x y z))) (some w) memw cov bc
      (fun w' d bs hW hw' hcv => by
        subst hW
        obtain ⟨hfp, rfl⟩ := memw.unique hw'
        simp [wbyte, ← hfp.1, Loc.at])
      (fun w' d bs hw' hcv => by
        rcases other_writes hp hX hf rows init words hu ring hc hs wintent cov rintent cov use
          hw'.intent hcv with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h))
    have hget' : ops.b[idx]? = some obs := hget
    rw [hget']
    exact congrArg some (Option.some.inj (by simpa using this))
  · omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.KvElement -/

section

public section

/-! # The B elements of an MMA are numbers

The two bytes of element `(row, k)` of the B operand of a QK or PV MMA are adjacent bytes of one
ring slot, written by one copy of the use (`ring_copy_exists`, `ring_byte`) at the two slots of
one element of the cache (`copy_pair`, `copy_write_byte`), so they are the two bytes of a bf16
number. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX Protocol Protocol.Shared

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- The bf16 element of the cache an MMA reads as the B element at `(x, y)` of the box of half `hh`
of the K (`isV = 0`) or V tile of the slab `h` of block `n` of the CTA `c`. -/
noncomputable abbrev kvElem (Q : Params) (L : Launch) (c n isV h hh x y : Nat) : ℝ :=
  Q.kv (Q.page ((L.ctaidOf c).get .z) (2 * (Q.splits * n + (L.ctaidOf c).get .x) + h) *
      Q.pageRows + (L.ctaidOf c).get .y * Q.headRows + y)
    ((L.ctaidOf c).get .y * Q.headCols + (128 * isV + 64 * hh + x))

/-- **Every B element of a completed MMA is the cache element of the copy that wrote it**: the
copy of block `n` of its slot's use, the box byte at `(x, y)` of the element's location. -/
theorem kv_b_fact (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g k pc dst s acc mask ops} (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩)
    (hops : X.async.mmaOperands (g, k) = some ops) {row kk : Nat} (hrow : row < 128)
    (hk : kk < 16) :
    ∃ c, ∃ σ : Fin 3, ∃ n isV h hh x y l0, c < L.grid ∧ g = KV.leader L X c 7 ∧
      s.byteLoc .b (2 * (row * 16 + kk)) = some l0 ∧ l0.cta = c ∧ Iface.InSlot L σ.val l0.addr ∧
      n % 3 = σ.val ∧ n / 3 = SingleTmaRing.readUse X ((KV.decl Q L X c).slot σ) (g, k) ∧
      isV ≤ 1 ∧ h ≤ 1 ∧ hh ≤ 1 ∧ x < 64 ∧ y < 64 ∧
      (∃ bar, TensorCopy.writeLoc (Lib.kvCopySpec Q c
        ((L.ctaidOf c).get .y * Q.headCols + 128 * isV + 64 * hh)
        (Q.page ((L.ctaidOf c).get .z) (2 * (Q.splits * n + (L.ctaidOf c).get .x) + h) *
          Q.pageRows + (L.ctaidOf c).get .y * Q.headRows)
        (L.sharedBase + 32768 * σ.val + 16384 * hh + 98304 * isV + 8192 * h) bar) x y 0 =
        some l0) ∧
      Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b row kk =
        .ok (kvElem Q L c n isV h hh x y) := by
  obtain ⟨-, -, -, -, hEa, hEb, -, -, -, hloc⟩ := Mma.Export.issue_shape hp hX hf base he
  obtain ⟨-, -, -, b, hd⟩ := Mma.Export.columns hp hX hf base he
  have hw : s.descriptor.kind.width = 2 ∧ s.descriptor.kind = .f16 .bf16 .f32 ∧
      TcMma.Operand.bytes .b s.descriptor = 4096 := by
    rcases hd with ⟨j, -, -, -, hd⟩ | ⟨j, -, -, -, hd⟩ <;> rw [hd] <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hw2, -, hbytes⟩ := hw
  have hl0 : ∃ l0, s.byteLoc .b (2 * (row * 16 + kk)) = some l0 := by
    rcases hloc .b (2 * (row * 16 + kk)) (by omega) with h | ⟨h, -⟩
    · exact h
    · cases h
  obtain ⟨l0, hl0⟩ := hl0
  have hl1 : s.byteLoc .b (2 * (row * 16 + kk) + 1) = some ⟨l0.space, l0.cta, l0.addr + 1⟩ := by
    rw [TcMma.OperandSpec.byteLoc_pair s .b _ hw2 hEa hEb, hl0]
    rfl
  have even := TcMma.OperandSpec.byteLoc_even s .b _ hw2 hEa hEb hl0
  obtain ⟨c, σ, hcg, hg, hbyte, hpoll⟩ := read_ctx hp hX hf rows words he
  obtain ⟨hc0, hs0⟩ := hbyte _ _ hl0
  obtain ⟨hc1, hs1⟩ := hbyte _ _ hl1
  subst hg
  obtain ⟨gl, kl, pcl, a, sp, o, x, y, z, -, -, -, -, -, -, -, hcp, ho, hos, hn, hwl,
    hu', hmb, -, -, -, -, -, -, -⟩ :=
    ring_copy_exists hp hX hf rows init words hu form hcg
    (TcMma.OperandSpec.byteLoc_shared hl0) hc0 hs0 hpoll
  have hgl : gl / L.block = c :=
    KV.use_cta (r := .ready) (s := σ) rows (V5.Frame.lt_of_get hX hcp) hcp hmb
  obtain ⟨n, isV, h, hh, hn3, hcu, hV, hH, hhh, hsl, hspec⟩ :=
    copy_block hp hX hf rows init hcp (by rw [hgl]; exact hmb)
  rw [hgl] at hspec hsl hcu
  obtain ⟨-, hy, hz⟩ := Lib.coordinate_bounds hp (V5.Frame.lt_of_get hX hcp)
  rw [hgl] at hy hz
  have al := hp.sharedAlignment
  have hwl' := hwl
  rw [hspec] at hwl'
  obtain ⟨rfl, hw1⟩ := copy_pair Q c _ _ _ sp.mbar (by omega) hwl' even
  have bnd : x < 64 ∧ y < 64 := by
    have := TensorCopy.writeLoc_bounds hwl'
    simp [Lib.kvCopySpec, mapKv, TensorTile.count, TensorTile.step, TensorTile.rows,
      TensorTile.rowsOf] at this
    exact ⟨this.1, this.2.1⟩
  have hi : X.TensorIssue (gl, kl) a o.spec := ⟨pcl, by rw [hos]; exact hcp⟩
  have byte : ∀ z', z' < 2 → TensorCopy.writeByte o x y z' = some ((Value.float .bf16
      (kvElem Q L c n isV h hh x y)).byteAt z') := fun z' hz' =>
    copy_write_byte hp hX nub hz hsl hy hV hhh ho hi (hos ▸ hspec) hn bnd.1 bnd.2 hz'
  have hw1' : TensorCopy.writeLoc sp x y 1 = some ⟨l0.space, l0.cta, l0.addr + 1⟩ := by
    rw [hspec]
    exact hw1
  have b0 := ring_byte hp hX hf rows init words hu he hops hl0 hc0 hs0 hcp ho hos hwl
    (byte 0 (by omega)) hu'
  have b1 := ring_byte hp hX hf rows init words hu he hops hl1 hc1 hs1 hcp ho hos hw1'
    (byte 1 (by omega)) hu'
  refine ⟨c, σ, n, isV, h, hh, x, y, l0, hcg, rfl, hl0, hc0, hs0, hn3, hcu.symm.trans hu', hV, hH,
    hhh, bnd.1, bnd.2, ⟨sp.mbar, hwl'⟩, TcMma.element_of_bytes (Or.inr rfl) (fun z' hz' => ?_)⟩
  interval_cases z'
  · simpa using b0
  · exact b1

/-- **Every B element of a completed MMA is a number.** -/
theorem kv_element (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g k pc dst s acc mask ops} (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩)
    (hops : X.async.mmaOperands (g, k) = some ops) {row kk : Nat} (hrow : row < 128)
    (hk : kk < 16) :
    ∃ y, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b row kk = .ok y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ :=
    kv_b_fact hp hX hf rows init words hu nub form base he hops hrow hk
  exact ⟨_, h⟩

/-- **The B elements field of `Elements`**: every completed MMA's B elements are numbers. -/
theorem elements_b (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {i d s acc mask ops row k} (hi : X.MmaIssue i d s acc mask)
    (hops : X.async.mmaOperands i = some ops) (hrow : row < 128) (hk : k < 16) :
    ∃ y, Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b row k = .ok y := by
  obtain ⟨g, k'⟩ := i
  obtain ⟨pc, he⟩ := hi
  exact kv_element hp hX hf rows init words hu nub form base he hops hrow hk

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Values.QkB -/

section

public section

/-! # The B element of a QK MMA is the key it names

The B operand of step `j` of the QK MMA of block `b` has, at row `r` and column `kk`, the cache
element of the key row `r % 64` of slab half `r / 64` of block `b`, column `16 (j % 4) + kk` of the
half `j / 4` of the K head: the copy that wrote it is the one of block `b` of its slot
(`kv_b_fact`, with the use counts of `qk_empty_count`), and the swizzle puts its bytes where the
copy wrote them (`qk_b_geom`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.Values
open PTX Protocol Protocol.Shared

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

theorem qk_b_elem (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (rows : MbarRows Q L X) (init : Mbar.InitRows L X)
    (words : RoleBytes L X) (hu : NoUbOutside L X) (nub : ¬ Assumptions.inputReadOnly.ub L m X)
    (form : Iface.KvCopyForm Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g k pc dst s acc mask ops} (he : X.get (g, k) = some ⟨pc, .tc (.mma dst s acc mask)⟩)
    (hops : X.async.mmaOperands (g, k) = some ops) {j : Fin 8} (hj : pc = Lib.qkIssue j)
    {row kk b : Nat} (hrow : row < 128) (hk : kk < 16)
    (hb : V5.pollRound 2462 ((X.tr g).take k) = b + 1) :
    Assumption.idealMmaElement (.f16 .bf16 .f32) .b ops.b row kk =
        .ok (kvElem Q L (g / L.block) b 0 (row / 64) (j.val / 4) (16 * (j.val % 4) + kk)
          (row % 64)) := by
  obtain ⟨b', -, hq, -, warp, desc⟩ := Mma.Export.qk_block hp hX hf base he ⟨j, hj⟩
  have eb : b = b' := by omega
  subst eb
  have ne : ∀ j j' : Fin 8, Lib.qkIssue j ≠ Lib.pvIssue j' := by decide
  obtain ⟨-, -, hbd⟩ := desc j hj
  obtain ⟨-, -, -, b2, hd⟩ := Mma.Export.columns hp hX hf base he
  have hD : s.descriptor = Lib.qkDesc := by
    rcases hd with ⟨j', -, -, -, hd⟩ | ⟨j', hpc, -, -, -⟩
    · exact hd
    · exact absurd (hj.symm.trans hpc) (ne j j')
  obtain ⟨c, σ, n, isV, h, hh, x, y, l0, hcg, hg, hl0, hc0, hs0, hn3, hn, hV, hH, hhh, hx, hy,
    ⟨bar, hwl⟩, hel⟩ := kv_b_fact hp hX hf rows init words hu nub form base he hops hrow hk
  have hgc : g / L.block = c := by
    have := (KV.leader_warp (X := X) (L := L) (m := m) hp hcg (by omega : 7 < 8)).2.1
    rwa [← hg] at this
  obtain ⟨cta, hloc⟩ := Lib.qk_b_addr (rw := row) (kk := kk) (byte := 0) hD hbd hrow hk (by omega)
  obtain rfl := Option.some.inj (hl0.symm.trans hloc)
  have al := hp.sharedAlignment
  have rng := Lib.b128_range 0 (((L.sharedBase + 32768 * (b % 3)) / 16 + (2 * (j.val % 4) +
    1024 * (j.val / 4))) * 16 + (128 * (row % 8) + 1024 * (row / 8) + 2 * kk) + 0)
  have jb := j.isLt
  have hσ : σ.val = b % 3 := by
    unfold Iface.InSlot at hs0
    dsimp only at hs0
    have := σ.isLt
    omega
  have used := KV.qk_empty_count hp hX hf words hu base he ⟨j, hj⟩ hb hσ
  rw [hgc] at used
  have hn' : n = b := by
    have := hn.trans used
    omega
  rw [hn'] at hwl hel
  have hcta : cta = c := hc0
  subst hcta
  have est : ((L.sharedBase + 32768 * (b % 3)) / 16 + (2 * (j.val % 4) + 1024 * (j.val / 4))) *
      16 = L.sharedBase + 32768 * σ.val + 32 * (j.val % 4) + 16384 * (j.val / 4) := by omega
  rw [est] at hwl
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := Lib.qk_b_geom al jb hrow hk (by omega) hV hH hhh hx hy
    (by omega) hwl
  exact hgc ▸ hel

end PTX.Kernels.InklingRelDecode.Proof.Protocol.Values

end
end

/-! ## Protocol.Tmem.FinalOrder -/

section

public section

/-! # The final rendezvous of two data lanes of a CTA is one barrier-0 generation

The final `bar.sync 0` of a data lane is its first event at a final position. Two data lanes of a
CTA at the same barrier ordinal are at the same pc, so a lane cannot have a final rendezvous at a
smaller barrier-0 ordinal than another lane's: its event of that ordinal would be at the other's
final pc, a second final rendezvous. The two final rendezvous therefore have the same ordinal and
(`Shared.scratch_handoff`) every earlier event of one is before every later event of the other. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

private theorem lt_false (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {x ix y iy px py}
    (cta : x / L.block = y / L.block) (lx : x % L.block < 128) (ly : y % L.block < 128)
    (hx : X.get (x,ix) = some ⟨px,.bar 0 none .sync⟩)
    (hy : X.get (y,iy) = some ⟨py,.bar 0 none .sync⟩) (fx : Lib.finalSync px = true)
    (fy : Lib.finalSync py = true)
    (lt : ((X.tr x).take ix).countP (Execution.isBarId 0) <
      ((X.tr y).take iy).countP (Execution.isBarId 0)) : False := by
  obtain ⟨j,ev,hj,hbj,hcj⟩ := MbarRing.Slot.exists_nth_countP (Execution.isBarId 0)
    (show ((X.tr x).take ix).countP (Execution.isBarId 0) + 1 ≤ _ from lt)
  have hji : j < iy := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_take] at this
    omega
  rw [List.take_take, Nat.min_eq_left hji.le] at hcj
  have hget : X.get (y,j) = some ev := by
    change (X.tr y)[j]? = some ev
    rw [← List.getElem?_take_of_lt hji]
    exact hj
  obtain ⟨pcj,kj⟩ := ev
  obtain ⟨cnt,md,rfl⟩ : ∃ cnt mode, kj = .bar 0 cnt mode := by
    cases kj <;> simp [Execution.isBarId] at hbj
    rename_i id c md
    cases id <;> simp at hbj
    exact ⟨c,md,rfl⟩
  have isb : Execution.isBar ⟨px,.bar 0 none .sync⟩ = true := by simp [Execution.isBar]
  have isb' : Execution.isBar ⟨pcj,.bar 0 cnt md⟩ = true := by simp [Execution.isBar]
  have ordB := Protocol.Bar.zero_count_isBar hp hX hf safe cta lx ly hx hget hcj.symm
  have pcs := Protocol.Bar.data_bar_agree hp hX hf safe cta lx ly hx hget isb isb' ordB
  subst pcs
  have none := Export.final_first hp hX hy fy
  have mem : (⟨px,.bar 0 cnt md⟩ : Event) ∈ (X.tr y).take iy :=
    List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hji]; exact hget)
  exact List.countP_eq_zero.mp none _ mem fx

/-- **The final rendezvous of two data lanes of a CTA have the same barrier-0 ordinal.** -/
theorem final_ordinal (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {x ix y iy px py}
    (cta : x / L.block = y / L.block) (lx : x % L.block < 128) (ly : y % L.block < 128)
    (hx : X.get (x,ix) = some ⟨px,.bar 0 none .sync⟩)
    (hy : X.get (y,iy) = some ⟨py,.bar 0 none .sync⟩) (fx : Lib.finalSync px = true)
    (fy : Lib.finalSync py = true) :
    ((X.tr x).take ix).countP (Execution.isBarId 0) =
      ((X.tr y).take iy).countP (Execution.isBarId 0) := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact lt_false hp hX hf safe cta lx ly hx hy fx fy lt
  · exact lt_false hp hX hf safe cta.symm ly lx hy hx fy fx gt

/-- **Every event of a data lane before its final rendezvous is before every event of another
data lane of the CTA after its final rendezvous.** -/
theorem before_final_after_final (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X) {y h w u u' v pcu pch}
    (cta : h / L.block = y / L.block) (ly : y % L.block < 128) (lh : h % L.block < 128)
    (hy : X.get (y,u) = some ⟨pcu,.bar 0 none .sync⟩)
    (hh : X.get (h,u') = some ⟨pch,.bar 0 none .sync⟩) (fy : Lib.finalSync pcu = true)
    (fh : Lib.finalSync pch = true) (hw : w < u) (hv : u' < v) (pres : v < (X.tr h).length) :
    baseCausality L X (y,w) (h,v) :=
  Protocol.Shared.scratch_handoff hp hX hy hh cta.symm ly lh
    (final_ordinal hp hX hf safe cta.symm ly lh hy hh fy fh) hw hv pres

/-- **A lane of the CTA of a passed final rendezvous has a final rendezvous.** -/
theorem final_of_passed (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    {h u' pch y} (hh : X.get (h,u') = some ⟨pch,.bar 0 none .sync⟩)
    (pass : u' + 1 < (X.tr h).length) (ord : 2 ≤ ((X.tr h).take u').countP (Execution.isBarId 0))
    (cta : y / L.block = h / L.block) :
    ∃ u p, X.get (y,u) = some ⟨p,.bar 0 none .sync⟩ ∧ Lib.finalSync p = true ∧
      2 ≤ ((X.tr y).take u).countP (Execution.isBarId 0) := by
  obtain ⟨⟨z,l⟩,eq,-,ev⟩ := Protocol.Shared.final_witness hp hX hh pass ord (h := y) cta
  change z = y at eq
  subst z
  rcases ev with ⟨pcx,ex⟩|⟨pcZ,mZ,hZ,hord⟩
  · obtain ⟨u,p,-,get,ord'⟩ := Export.exit_final_bar hp hX ex
    exact ⟨u,p,get,(Export.final_late hp hX get).mpr ord',ord'⟩
  · obtain ⟨md,_⟩ := Lib.recorded_bar hX hp.block hZ
    subst md
    exact ⟨l,pcZ,hZ,(Export.final_late hp hX hZ).mpr hord,hord⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.P.Ahead -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.P
open PTX

/-- A thread that has succeeded in `r` PV polls has seen `r` published probability blocks, so
every data lane of its CTA has polled `r` scores and `r-1` outputs. -/
theorem peers_ahead {Q L m X z k e g} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X) (rows : MbarRows Q L X)
    (init : Mbar.InitRows L X) (safe : ¬Race L X) (free : ∀ l, ∀ r ∈ X.objects l, r.fault=none)
    (he : X.get (z,k)=some e) (nu : ∀ f, e.kind≠.ub f) (site : Export.afterInit e.pc)
    (pos : 0<V5.pollRound 2510 ((X.tr z).take k)) (lg : g%L.block<128) (cta : g/L.block=z/L.block) :
    V5.pollRound 2510 ((X.tr z).take k)≤V5.pollRound 1257 (X.tr g) ∧
      V5.pollRound 2510 ((X.tr z).take k)≤V5.pollRound 2239 (X.tr g)+1 := by
  obtain ⟨i,l,tx,n,rel,sc,arr,bound⟩ := polls_arrive hp hX rows init free he nu site pos
  have lx : z/L.block*L.block%L.block<128 := by rw [Nat.mul_mod_left]; omega
  have := Shared.peer_polls hp hX hf safe arr lx lg (by rw [cta, Nat.mul_div_cancel _
    (by rw [hp.block]; decide)])
  dsimp only at this
  omega

end PTX.Kernels.InklingRelDecode.Proof.Protocol.P

end
end

/-! ## Protocol.Tmem.LdstBefore -/

section

/-! # A load or store is waited for before every deallocation of its CTA

The deallocation is a data lane's event after its final `bar.sync 0` (pc 2850). A load or store
is a data lane's, before its own final rendezvous, and followed by its wait (`Export.ld_wait`,
`Export.st_wait`). The final rendezvous of the two lanes have the same ordinal
(`final_ordinal`), so the wait is before the deallocation. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.Proof PTX.Tmem.Pair

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- Every event of a data lane before its final rendezvous is before the deallocation. -/
private theorem before_dealloc (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {h kd pc grp dst da n y ke ev}
    (hd : X.get (h,kd) = some ⟨pc,.tc (.resource grp dst (.dealloc da n))⟩)
    (cta : h / L.block = y / L.block) (ly : y % L.block < 128)
    (hy : X.get (y,ke) = some ev) (nu : ∀ f, ev.kind ≠ .ub f) (early : Lib.afterFinal ev.pc = 0)
    (other : Lib.finalSync ev.pc = false) :
    ∃ u p, ke < u ∧ X.get (y,u) = some ⟨p,.bar 0 none .sync⟩ ∧
      ∀ w, w < u → baseCausality L X (y,w) (h,kd) := by
  obtain ⟨lh,-,u',pch,hu',hh,fh,ord⟩ := dealloc_site hp hX hf base hd
  have len : kd < (X.tr h).length := (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨u,p,hyu,fy,ordy⟩ := final_of_passed hp hX hh (by omega) ord cta.symm
  refine ⟨u,p,Export.before_final_sync hp hX hyu ordy hy nu early other,hyu,fun w hw => ?_⟩
  exact before_final_after_final hp hX hf safe cta ly lh hyu hh fy fh hw hu' len

/-- **`LifeCp.ldst_before_dealloc`**: a load (store) is waited for before every deallocation of
its CTA. -/
public theorem ldst_before_dealloc (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬ Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {e d : EvId} {a : Nat} {vals : List Value}
    {sh : TcShape} {pc : Nat} {grp : CtaGroup} {dst : Option Loc} {da n : Nat}
    (hd : X.get d = some ⟨pc,.tc (.resource grp dst (.dealloc da n))⟩)
    (hc : d.1 / L.block = e.1 / L.block) :
    (X.TLd e a vals sh → TcMma.WaitBefore L X .waitLd e d) ∧
      (X.TSt e a vals sh → TcMma.WaitBefore L X .waitSt e d) := by
  obtain ⟨h,kd⟩ := d
  obtain ⟨y,ke⟩ := e
  refine ⟨fun ⟨pcl,hld⟩ => ?_,fun ⟨pcs,hst⟩ => ?_⟩
  · have ly := Export.tc_data_lane hp hX hf hld (by rfl)
    obtain ⟨i,k,-,hpc,-⟩ := ld_static hp hX hf base hld
    have hpc' : pcl = 1265 ∨ pcl = 2260 ∨ pcl = 2607 := by omega
    obtain ⟨u,p,hke,hyu,caus⟩ := before_dealloc hp hX hf safe base hd hc ly hld
      (fun f h => nomatch h) (by rcases hpc' with h|h|h <;> simp [h, Lib.afterFinal])
      (by rcases hpc' with h|h|h <;> simp [h, Lib.finalSync])
    have hlen : ke + 1 < (X.tr y).length := by
      have : u < (X.tr y).length := (List.getElem?_eq_some_iff.mp hyu).1
      omega
    obtain ⟨e1,g1⟩ : ∃ e1, X.get (y,ke+1) = some e1 :=
      ⟨_,(List.getElem?_eq_some_iff.mpr ⟨hlen,rfl⟩)⟩
    obtain ⟨pcw,rfl⟩ := Export.ld_wait hp hX hf (noUbUpto hX hyu nofun (by omega)) hpc' hld g1
    have lt : ke + 1 < u := by
      rcases Nat.lt_or_ge (ke + 1) u with h|h
      · exact h
      · obtain rfl : u = ke + 1 := by omega
        rw [g1] at hyu
        cases hyu
    exact ⟨(y,ke+1),⟨pcw,g1⟩,rfl,Nat.lt_succ_self _,.inl (caus _ lt)⟩
  · have ly := Export.tc_data_lane hp hX hf hst (by rfl)
    obtain ⟨i,k,-,hpc⟩ := st_static hp hX hf base hst
    have hpc' : pcs = 1009 ∨ pcs = 2328 := by omega
    obtain ⟨u,p,hke,hyu,caus⟩ := before_dealloc hp hX hf safe base hd hc ly hst
      (fun f h => nomatch h) (by rcases hpc' with h|h <;> simp [h, Lib.afterFinal])
      (by rcases hpc' with h|h <;> simp [h, Lib.finalSync])
    have hlen : ke + 1 < (X.tr y).length := by
      have : u < (X.tr y).length := (List.getElem?_eq_some_iff.mp hyu).1
      omega
    obtain ⟨e1,g1⟩ : ∃ e1, X.get (y,ke+1) = some e1 :=
      ⟨_,(List.getElem?_eq_some_iff.mpr ⟨hlen,rfl⟩)⟩
    obtain ⟨pcw,rfl⟩ := Export.st_wait hp hX hf (noUbUpto hX hyu nofun (by omega)) hpc' hst g1
    have lt : ke + 1 < u := by
      rcases Nat.lt_or_ge (ke + 1) u with h|h
      · exact h
      · obtain rfl : u = ke + 1 := by omega
        rw [g1] at hyu
        cases hyu
    exact ⟨(y,ke+1),⟨pcw,g1⟩,rfl,Nat.lt_succ_self _,.inl (caus _ lt)⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

/-! ## Protocol.ODone.Credit -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.ODone
open PTX PTX.V5.Progress PTX.MbarRing Scalar

/-- A data lane waiting on the output slot has polled all but the last one of the elected
lane's commits: each commit needs its PV polls, and every PV poll needs a publication of lane
zero, which follows the lane's own output poll of the previous round. -/
theorem done_credit {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (init : Mbar.InitRows L X) (words : RoleBytes L X) (safe : ¬Race L X)
    (free : ∀ l, ∀ r ∈ X.objects l, r.fault=none) :
    Credit L m X .done := by
  intro c g wait
  obtain ⟨q,sc,hn⟩ := wait
  have hg := hn.lt
  obtain ⟨Y,hY,pre,get⟩ := id hn
  have get' : Y.get (g,((X.tr g).length))=some
      ⟨2239,.wait (Object.done.loc L c) q false true sc⟩ := get
  obtain ⟨cta,use⟩ := uses (rows Y hY) hg get' rfl
  have lane : g%L.block/32<4 := by
    cases use with
    | init bad => cases bad
    | doneWait _ lane _ => exact lane
    | doneCommit _ _ bad => obtain ⟨_,kd,_⟩ := bad; cases kd
  have hc : c<L.grid := cta ▸ Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  generalize KV.leader L X c 7=y at hy cy wy ⊢
  have count := Scalar.count (rows X hX) hg Object.done (X.tr g).length
  simp only [MbarRow.roundAt,List.take_length,Object.pc] at count
  rw [cta] at count
  apply Lib.count_le_tags (fun k => V5.pollRound 2510 ((X.tr y).take k)-1)
  · intro k e atK kind
    obtain ⟨sp,get⟩ := P.done_receipt hp hX (followed X hX) (rows X hX) hy atK kind
    obtain ⟨pos,_⟩ := Mma.Export.done_shuffles hp hX (followed X hX) wy get
    have ahead := P.peers_ahead (g := g) hp hX (followed X hX) (rows X hX) init safe free get
      (fun _ => nofun) (show Export.afterInit 2548=true by decide) pos (by omega) (by rw [cta,cy])
    have visits : Object.done.visits (V5.pollRound 2239 (X.tr g))=V5.pollRound 2239 (X.tr g) := by
      simp [Object.visits,Object.width,Object.index]
    rw [←count] at visits
    omega
  · intro k j e f ekh ek ejh ej eq
    obtain ⟨sp,get⟩ := P.done_receipt hp hX (followed X hX) (rows X hX) hy ekh ek
    obtain ⟨sp',get'⟩ := P.done_receipt hp hX (followed X hX) (rows X hX) hy ejh ej
    have pos := (Mma.Export.done_shuffles hp hX (followed X hX) wy get).1
    have pos' := (Mma.Export.done_shuffles hp hX (followed X hX) wy get').1
    exact Mma.Export.done_unique hp hX (followed X hX) words wy get get'
      (by change _-1=_-1 at eq; omega)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.ODone

end
end

/-! ## Protocol.S.Credit -/

section

public section
namespace PTX.Kernels.InklingRelDecode.Proof.Protocol.S
open PTX PTX.V5.Progress PTX.MbarRing Scalar
open PTX.V5.Domain (commitsTo)

/-- A data lane waiting on a score slot has polled all but the last two scores of the elected
lane's commits to that slot: each commit needs two more PV polls than its ready ordinal has
rounds behind, and every PV poll needs a publication of lane zero. -/
theorem score_credit {Q L m X} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (followed : ∀ Y, Consistent L kernel Assumptions.all m Y → Follow Q L Y)
    (rows : ∀ Y, Consistent L kernel Assumptions.all m Y → MbarRows Q L Y)
    (init : Mbar.InitRows L X) (words : RoleBytes L X) (safe : ¬Race L X)
    (free : ∀ l, ∀ r ∈ X.objects l, r.fault=none) (s : Fin 2) :
    Credit L m X (.score s) := by
  intro c g wait
  obtain ⟨q,sc,hn⟩ := wait
  have hg := hn.lt
  obtain ⟨Y,hY,pre,get⟩ := id hn
  have get' : Y.get (g,((X.tr g).length))=some
      ⟨1257,.wait ((Object.score s).loc L c) q false true sc⟩ := get
  obtain ⟨cta,use⟩ := uses (rows Y hY) hg get' rfl
  have lane : g%L.block/32<4 := by
    cases use with
    | init bad => cases bad
    | scoreWait _ lane _ => exact lane
    | scoreCommit _ _ bad => obtain ⟨_,kd,_⟩ := bad; cases kd
  have hc : c<L.grid := cta ▸ Nat.div_lt_of_lt_mul (by simpa [Launch.threads,Nat.mul_comm] using hg)
  obtain ⟨hy,cy,wy⟩ := KV.leader_warp (X := X) hp hc (by decide : 7<8)
  generalize KV.leader L X c 7=y at hy cy wy ⊢
  have count := Scalar.count (rows X hX) hg (Object.score s) (X.tr g).length
  simp only [MbarRow.roundAt,List.take_length,Object.pc] at count
  rw [cta] at count
  have receipt {k e} (atK : (X.tr y)[k]?=some e) (kind : commitsTo ((Object.score s).loc L c) e) :
      ∃ sp, X.get (y,k)=some ⟨2499,.tc (.commit sp)⟩ ∧
        s.val=(V5.pollRound 2462 ((X.tr y).take k)-1)%2 := by
    obtain ⟨sp,kd,addr⟩ := Notify.commit_of_commitsTo kind
    obtain ⟨pc,knd⟩ := e
    cases kd
    have target := OFinal.target_zero hp hX (followed X hX) atK addr
    obtain ⟨_,use⟩ := uses (rows X hX) hy atK ⟨0,target⟩
    cases use with
    | init bad => cases bad
    | scoreWait _ _ h => obtain ⟨_,bad⟩ := h; cases bad
    | scoreCommit pc _ _ => cases pc; exact ⟨_,atK,rfl⟩
  apply Lib.count_le_tags (fun k => (V5.pollRound 2462 ((X.tr y).take k)-1)/2)
  · intro k e atK kind
    obtain ⟨sp,get,slot⟩ := receipt atK kind
    obtain ⟨pos,le,pv⟩ := Mma.Export.score_polls hp hX (followed X hX) wy get
    have visits : (Object.score s).visits (V5.pollRound 1257 (X.tr g))=
        (V5.pollRound 1257 (X.tr g)+2-1-s.val)/2 := rfl
    rw [←count] at visits
    by_cases small : V5.pollRound 2462 ((X.tr y).take k)≤2
    · omega
    · have ahead := P.peers_ahead (g := g) hp hX (followed X hX) (rows X hX) init safe free get
        (fun _ => nofun) (show Export.afterInit 2499=true by decide) (by omega) (by omega)
        (by rw [cta,cy])
      omega
  · intro k j e f ekh ek ejh ej eq
    obtain ⟨sp,get,slot⟩ := receipt ekh ek
    obtain ⟨sp',get',slot'⟩ := receipt ejh ej
    have pos := (Mma.Export.score_polls hp hX (followed X hX) wy get).1
    have pos' := (Mma.Export.score_polls hp hX (followed X hX) wy get').1
    exact Mma.Export.score_unique (g := y) hp hX (followed X hX) words wy get get'
      (by change (_-1)/2=(_-1)/2 at eq; omega)

end PTX.Kernels.InklingRelDecode.Proof.Protocol.S

end
end

/-! ## Protocol.Tmem.LdCand -/

section

public section

/-! # A load has a writer before it

The score load of round `r` follows its poll of the score slot with `r / 2` earlier polls, which
observes the score commit of block `r`; the QK steps of the block precede the commit in the MMA lane
and write every cell of the load, and they are done before it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.MbarRing PTX.TcMma Protocol.Scalar
open PTX.V5.Domain (commitsTo)
open PTX.V5.Core (countP_take_mono)

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A score load has a QK MMA before it that writes the cell**: of a block `b` of the load's
round's parity (any step `js`) with `r / 2 ≤ b / 2`. -/
public theorem ld_s_cand (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh j}
    (he : X.get (t,k0) = some ⟨1265,.tc (.ld a vals sh)⟩) (hj : j < vals.length)
    (js : Fin 8) :
    ∃ w, TmemWrite L X w (tcDataCell L t sh a j) ∧ WriteBefore L X w (t,k0) ∧
      ∃ r b, V5.pollRound 1257 ((X.tr t).take k0) = r+1 ∧ r/2 ≤ b/2 ∧ b%2 = r%2 ∧
        ∃ dst s acc mask, X.get w = some ⟨Lib.qkIssue js,.tc (.mma dst s acc mask)⟩ ∧
          V5.pollRound 2462 ((X.tr w.1).take w.2) = b+1 := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX he
  obtain ⟨r,hj64,lt,s1,-,cellEq⟩ := ld_s_cell hp hX hf base he hj
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  obtain ⟨jp,pcj,pj,acq,scj,hjk,hwj,hq⟩ := ld_s_poll rows ht s1
  obtain ⟨hy,cy,wy⟩ := Protocol.KV.leader_warp (X := X) hp hc (by decide : 7<8)
  have O := notification hp hX hf rows init (c := t/L.block) (.inl ⟨MbarRow.slot2 r,rfl⟩)
  obtain ⟨ic,pc',sp,rank,hget,hm,-,hcnt,-,-⟩ := O.observes hX
    (lane_reach hp hX hf safe rows init words hc lt rfl (.inl ⟨MbarRow.slot2 r,rfl⟩)) hwj hq
  obtain ⟨sp',get2,slot⟩ := score_receipt (c := t/L.block) (s := MbarRow.slot2 r) hp hX hf rows
    hy hget (by simp [commitsTo,hm])
  obtain ⟨kR,ltk,d',s',a',m',gw,q⟩ := Mma.Export.score_history hp hX hf words hu get2 js
  obtain ⟨b,hdb,q1,-,warp,-⟩ := Mma.Export.qk_block hp hX hf base gw ⟨js,rfl⟩
  obtain ⟨hmask,lo,hi,bc,qk|pv⟩ := Mma.Export.columns hp hX hf base gw
  swap
  · obtain ⟨j2,hpc2,-⟩ := pv
    have ne : ∀ j j' : Fin 8, Lib.qkIssue j ≠ Lib.pvIssue j' := by decide
    exact (ne js j2 hpc2).elim
  obtain ⟨j0,-,-,-,desc⟩ := qk
  have par : (MbarRow.slot2 r).val = r%2 := rfl
  have hpar : r%2 = b%2 := by
    rw [← par,slot]
    omega
  have cnt : r/2 ≤ b/2 := by
    have := Protocol.Scalar.commits_before_commit hp hX hf rows words (c := t/L.block)
      (s := MbarRow.slot2 r) hy wy get2 (b := b) (q.symm.trans q1) (by omega)
    exact (le_of_eq hcnt.symm).trans this
  refine ⟨(Protocol.KV.leader L X (t/L.block) 7,kR),.inl ?_,.of_done ?_,r,b,s1,cnt,hpar.symm,
    _,_,_,_,gw,q1⟩
  · have := mma_writes_cell (s := s') (d := d') (q := t%L.block/32%4) (l := laneOf L t % 16)
      (col := r%2*128 + (if laneOf L t < 16 then 0 else 64) + j) (cta := t/L.block)
      (by rw [desc]; exact Lib.qkDesc_valid) (by rw [desc]; rfl) (by rw [desc]; rfl)
      (by rw [desc]; rfl) (by rw [desc]; rfl) (by rw [lo,cy]) (by rw [hi,lo]) (by omega)
      (by omega) (by unfold laneOf; omega)
      (by split_ifs <;> omega) (by split_ifs <;> omega)
    obtain ⟨row,col,hw⟩ := this
    subst hmask
    rw [cellEq]
    exact ⟨d',s',a',[0,0,0,0],row,col,⟨_,gw⟩,hw⟩
  · have mono := countP_take_mono (commitsTo ((Object.score (MbarRow.slot2 r)).loc L (t/L.block)))
      (X.tr (Protocol.KV.leader L X (t/L.block) 7)) ltk.le
    exact ld_qk_done hp hX hf safe rows init he lt s1 gw cy.symm (mono.trans hcnt.le)

/-- **A PV issue of the CTA's MMA lane writes every cell of an accumulator load.** -/
theorem pv_cell_write (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some) {t j g kR d' s' a' m'}
    (gw : X.get (g,kR) = some ⟨Lib.pvIssue 7,.tc (.mma d' s' a' m')⟩) (cy : g/L.block = t/L.block)
    (hj : j < 64) :
    X.MmaCell (g,kR) ⟨t/L.block, t%L.block/32%4*32 + laneOf L t % 16,
      256 + (if laneOf L t < 16 then 0 else 64) + j⟩ := by
  obtain ⟨hmask,lo,hi,bc,qk|pv⟩ := Mma.Export.columns hp hX hf base gw
  · obtain ⟨j2,hpc2,-⟩ := qk
    have ne : ∀ j : Fin 8, Lib.pvIssue 7 ≠ Lib.qkIssue j := by decide
    exact (ne j2 hpc2).elim
  obtain ⟨j0,hpc0,hd0,-,desc⟩ := pv
  have := mma_writes_cell (s := s') (d := d') (q := t%L.block/32%4) (l := laneOf L t % 16)
    (col := 256 + (if laneOf L t < 16 then 0 else 64) + j) (cta := t/L.block)
    (by rw [desc]; exact Lib.pvDesc_valid) (by rw [desc]; rfl) (by rw [desc]; rfl)
    (by rw [desc]; rfl) (by rw [desc]; rfl) (by rw [lo,cy]) (by rw [hi,lo]) (by omega)
    (by omega) (by unfold laneOf; omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
  obtain ⟨row,col,hw⟩ := this
  subst hmask
  exact ⟨d',s',a',[0,0,0,0],row,col,⟨_,gw⟩,hw⟩

/-- **An accumulator load of round `r` has a PV MMA before it that writes the cell**: the last step
of block `r - 1`, done before the load by its poll of the done slot with `r - 1` earlier polls. -/
public theorem ld_o_cand (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh j}
    (he : X.get (t,k0) = some ⟨2260,.tc (.ld a vals sh)⟩) (hj : j < vals.length) :
    ∃ w, TmemWrite L X w (tcDataCell L t sh a j) ∧ WriteBefore L X w (t,k0) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX he
  have tc : isTcColl ⟨2260,.tc (.ld a vals sh)⟩ = true := rfl
  obtain ⟨r,wd,s1,s2,-,-,pos⟩ := Export.ld_round hp hX hf base he tc (.inr rfl)
  obtain ⟨kk,hk4,rfl,rfl,hj64,lt,cellEq⟩ := ld_o_cell hp hX hf base he (.inl rfl) hj
  have pos' := pos rfl
  simp at s2
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  have lpos := Protocol.Scalar.count rows ht Object.done k0
  change V5.okPolls (Object.done.loc L (t/L.block)) ((X.tr t).take k0) =
    Object.done.visits (V5.pollRound 2239 ((X.tr t).take k0)) at lpos
  rw [s2] at lpos
  have vis : Object.done.visits r = (r+1-1-0)/1 := rfl
  obtain ⟨jp,pcj,pj,acq,scj,hjk,hwj,hq⟩ := UnitHandoff.exists_poll
    (m := Object.done.loc L (t/L.block)) (h := t) (f := k0) (c := r-1) (by rw [lpos,vis]; omega)
  obtain ⟨hy,cy,wy⟩ := Protocol.KV.leader_warp (X := X) hp hc (by decide : 7<8)
  have O := notification hp hX hf rows init (c := t/L.block) (.inr rfl)
  obtain ⟨ic,pc',sp,rank,hget,hm,-,hcnt,-,-⟩ := O.observes hX
    (lane_reach hp hX hf safe rows init words hc lt rfl (.inr rfl)) hwj hq
  obtain ⟨sp',get2⟩ := Protocol.P.done_receipt (c := t/L.block) hp hX hf rows hy hget
    (by simp [commitsTo,hm])
  obtain ⟨kR,ltk,d',s',a',m',gw,q⟩ := Mma.Export.done_history hp hX hf words hu get2
  refine ⟨(Protocol.KV.leader L X (t/L.block) 7,kR),.inl ?_,.of_done ?_⟩
  · rw [cellEq]
    exact pv_cell_write hp hX hf base gw cy hj64
  · have mono := countP_take_mono (commitsTo (Object.done.loc L (t/L.block)))
      (X.tr (Protocol.KV.leader L X (t/L.block) 7)) ltk.le
    have lent : k0 < (X.tr t).length := (List.getElem?_eq_some_iff.mp he).1
    exact mma_done_lane hp hX hf safe rows init words hc (o := Object.done) (Or.inr rfl) lt rfl
      hwj hq gw rfl (mono.trans hcnt.le)
      (.single (.inl (po_of_source_not_access rfl hjk lent (by rw [hwj]; rfl))))

/-- **The epilogue's load has the last PV step of the last block before it**, done before the load
by the epilogue's poll of `o_final`. -/
public theorem ld_e_pv7 (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh}
    (he : X.get (t,k0) = some ⟨2607,.tc (.ld a vals sh)⟩) :
    ∃ g kR, g/L.block = t/L.block ∧
      (∃ d s a m, X.get (g,kR) = some ⟨Lib.pvIssue 7,.tc (.mma d s a m)⟩) ∧
      V5.pollRound 2510 ((X.tr g).take kR) = Lib.blocksOf Q L (t/L.block) ∧
      WriteBefore L X (g,kR) (t,k0) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  have ht := V5.Frame.lt_of_get hX he
  have tc : isTcColl ⟨2607,.tc (.ld a vals sh)⟩ = true := rfl
  obtain ⟨-,-,-,-,-,-,-,-,-,-,nz,-,-⟩ := Export.tc_counts hp hX hf he tc
  have hbl : 0 < L.block := by rw [hp.block]; decide
  have hc : t/L.block < L.grid := (Nat.div_lt_iff_lt_mul hbl).2 ht
  obtain ⟨hy,cy,wy⟩ := Protocol.KV.leader_warp (X := X) hp hc (by decide : 7<8)
  obtain ⟨jw,l,q,ac,sc,hjw,hpoll⟩ := Export.epilogue_event_poll hp hX hf he (fun _ => nofun)
    (by omega) (by omega)
  obtain ⟨ic,spi,rank,hgc,-,-,-⟩ := poll_observes hp hX hf rows init hpoll
  have nz' : Lib.blocksOf Q L (Protocol.KV.leader L X (t/L.block) 7/L.block) ≠ 0 := by
    rw [cy]; exact nz (.inl rfl)
  obtain ⟨kR,ltk,d',s',a',m',gw,ordk⟩ := Mma.Export.final_history_ord hp hX hf words hu hgc nz'
  have lent : k0 < (X.tr t).length := (List.getElem?_eq_some_iff.mp he).1
  refine ⟨Protocol.KV.leader L X (t/L.block) 7,kR,cy,⟨d',s',a',m',gw⟩,by rw [ordk,cy],
    .of_done ?_⟩
  exact mma_done_final hp hX hf rows init gw (.inr ⟨7,rfl⟩) hpoll cy.symm
    (.single (.inl (po_of_source_not_access rfl hjw lent (by rw [hpoll]; rfl))))

/-- **The epilogue's load has a PV MMA before it that writes the cell**: the last step of the
CTA's last block, done before the load by the epilogue's poll of `o_final`. -/
public theorem ld_e_cand (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X) {t k0 a vals sh j}
    (he : X.get (t,k0) = some ⟨2607,.tc (.ld a vals sh)⟩) (hj : j < vals.length) :
    ∃ w, TmemWrite L X w (tcDataCell L t sh a j) ∧ WriteBefore L X w (t,k0) := by
  obtain ⟨kk,hk4,rfl,rfl,hj64,lt,cellEq⟩ := ld_o_cell hp hX hf base he (.inr rfl) hj
  obtain ⟨g,kR,cy,⟨d',s',a',m',gw⟩,-,hb⟩ := ld_e_pv7 hp hX hf hu rows init he
  refine ⟨(g,kR),.inl ?_,hb⟩
  rw [cellEq]
  exact pv_cell_write hp hX hf base gw cy hj64

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end
end

/-! ## Protocol.Tmem.Sources -/

section

public section

section

/-! # The source of a Tensor Memory read is live

`TcMma.SourceLive` of a read by an MMA or a load: the reader is completed before every release of
an allocation covering the cell. A release is a deallocation of the cell's CTA (`release_info`);
every MMA is done before every deallocation of its CTA, and every load is waited for. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX Tmem.Pair TcMma Tmem.One Tmem.Access

variable {L : Launch} {m : Mem0} {X : Execution}

/-- **The source of a read by an MMA is live**, given that every MMA is done before every
deallocation of its CTA and the cell is of the MMA's CTA. -/
theorem source_live_mma (hX : Consistent L kernel Assumptions.all m X) (ht : Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X) {source e : EvId} {cell : Cell} {d : Nat}
    {s : TcMma.OperandSpec} {acc : Bool} {mask : List Nat}
    (he : X.MmaIssue e d s acc mask) (hc : cell.cta = e.1 / L.block) :
    SourceLive L X source e cell := by
  intro cta r hr hcov rel hrel
  refine .inl ?_
  obtain ⟨⟨pc, grp, a, n, hd⟩, hdc⟩ := release_info hX ht.toTmem1Ops hr hrel
  have hown := covers_owner hcov
  obtain ⟨hlc, -⟩ := record_info hX ht.toTmem1Ops hr
  have hcell : rel.1 / L.block = e.1 / L.block := by rw [hdc, ← hlc, ← hown, hc]
  obtain ⟨pce, hge⟩ := he
  refine ⟨fun ⟨a', vals, sh, pc', h⟩ => ?_,
    fun ⟨a', vals, sh, pc', h⟩ => ?_, fun _ => ?_⟩
  · rw [hge] at h
    cases h
  · rw [hge] at h
    cases h
  · exact hmd (.inl ⟨d, s, acc, mask, pce, hge⟩) hd hcell

/-- **The source of a load register is live**, given that every load is waited for before every
deallocation of its CTA and the cell is of the load's CTA. -/
theorem source_live_ld (hX : Consistent L kernel Assumptions.all m X) (ht : Tmem1Facts L X 0)
    (hwd : ∀ {e d : EvId} {a : Nat} {vals : List Value} {sh : TcShape} {pc : Nat}
      {grp : CtaGroup} {dst : Option Loc} {da n : Nat},
      X.get d = some ⟨pc, .tc (.resource grp dst (.dealloc da n))⟩ →
      d.1 / L.block = e.1 / L.block → X.TLd e a vals sh → WaitBefore L X .waitLd e d)
    {source e : EvId} {cell : Cell} {a : Nat} {vals : List Value} {sh : TcShape}
    (hld : X.TLd e a vals sh) (hc : cell.cta = e.1 / L.block) :
    SourceLive L X source e cell := by
  intro cta r hr hcov rel hrel
  refine .inl ?_
  obtain ⟨⟨pc, grp, a', n, hd⟩, hdc⟩ := release_info hX ht.toTmem1Ops hr hrel
  have hown := covers_owner hcov
  obtain ⟨hlc, -⟩ := record_info hX ht.toTmem1Ops hr
  have hcell : rel.1 / L.block = e.1 / L.block := by rw [hdc, ← hlc, ← hown, hc]
  obtain ⟨pce, hge⟩ := hld
  refine ⟨fun _ => hwd hd hcell ⟨pce, hge⟩,
    fun ⟨a', vals, sh, pc', h⟩ => ?_, fun h => ?_⟩
  · rw [hge] at h
    cases h
  · rcases h with ⟨d, s, acc, mask, pc', h⟩ | ⟨c, pc', h⟩ | ⟨s, pc', h⟩ <;>
      rw [hge] at h <;>
      cases h

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

section

/-! # A PV MMA's read of the probabilities has a source

The A read of a PV MMA of block `b` takes the cells of the score buffer of parity `(b - 1) % 2`,
written by the QK MMAs of block `b - 1` (every QK step writes the whole tile) and the probability
stores. The QK MMAs of block `b - 1` are done before the PV MMA; the latest write before it is the
source (`TcMma.readSourceOfCandidate`), every writer being ordered with the read
(`Tmem.a_read_order`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma Protocol.Scalar

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **A PV MMA's A read has a source**, and its issue is the accumulator-256 one. -/
public theorem a_read_source (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hWrites : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
    {r : EvId} {cell : Cell} (hr : X.MmaACell r cell) :
    ∃ source, ReadSource L X .a source r cell ∧
      ∃ pc d s acc mask, X.get r = some ⟨pc, .tc (.mma d s acc mask)⟩ ∧ d = 256 ∧
        cell.column < 192 := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  obtain ⟨g,kp⟩ := r
  obtain ⟨d,s,acc,mask,index,b0,⟨pc,he⟩,hac⟩ := id hr
  obtain ⟨hmask,lo,hi,bc,qk|pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j,-,-,none,-⟩ := qk
    simp [aCell,none] at hac
  obtain ⟨j,hpcj,hd256,-,hdesc⟩ := pv
  obtain ⟨b,-,pb,one,-,⟨j',hat⟩,warp,-⟩ := Mma.Export.pv_block hp hX hf base he ⟨j,hpcj⟩
  obtain ⟨-,qkPrior,-,-⟩ := Mma.Export.pv_prior hp hX hf words hu he hpcj
  obtain ⟨kq,ltq,d2,s2,a2,m2,gw,q⟩ := qkPrior 0
  obtain ⟨b2,hd2,q1,-,warp2,-⟩ := Mma.Export.qk_block hp hX hf base gw ⟨0,rfl⟩
  obtain ⟨hmask2,lo2,hi2,bc2,qk2|pv2⟩ := Mma.Export.columns hp hX hf base gw
  swap
  · obtain ⟨j2,hpc2,-⟩ := pv2
    have ne : ∀ j : Fin 8, Lib.qkIssue 0 ≠ Lib.pvIssue j := by decide
    exact (ne j2 hpc2).elim
  obtain ⟨-,-,-,-,hdesc2⟩ := qk2
  have hb2 : b2 + 1 = b := by omega
  have hwrite : X.MmaCell (g,kq) cell := by
    have hj8 := j'.isLt
    have cover := qk_writes_a (s := s2) (s' := s) (d := d2) (a := 128*((b-1)%2)+8*j'.val)
      (index := index) (cell := cell) (b := b0) hdesc2 hdesc hat (by rw [lo2, lo])
      (by rw [hi2, hi]) (by omega) (by omega) (by omega) (by omega) hac
    obtain ⟨row,col,hw⟩ := cover
    subst hmask2
    exact ⟨d2,s2,a2,[0,0,0,0],row,col,⟨_,gw⟩,hw⟩
  have hrange := mma_a_range hp hX hf base he hat hr
  have hmaster : ∀ w, TmemWrite L X w cell →
      WriteBefore L X w (g,kp) ∨ ReadBefore L X .a (g,kp) w := fun w hw => by
    rcases a_read_order hp hX hf safe base rows init hr hw with h | h | h
    · exact .inr (.inl h.symm)
    · exact .inl h
    · exact .inr h
  have hlive : ∀ w, TmemWrite L X w cell → WriteBefore L X w (g,kp) →
      SourceLive L X w (g,kp) cell := fun w _ _ =>
    source_live_mma hX ht hmd ⟨pc,he⟩ hrange.1
  have hwb : WriteBefore L X (g,kq) (g,kp) :=
    qk_wb_pv hp hX hf rows init words (V5.Frame.lt_of_get hX he) he gw ⟨0,rfl⟩ pb one q1 warp2
      (by omega) (by omega)
  obtain ⟨src,hsrc⟩ := readSourceOfCandidate hX hG hWrites hmaster hlive (.inl hwrite) hwb
  have hj8 := j'.isLt
  exact ⟨src, hsrc, pc, d, s, acc, mask, he, hd256, by omega⟩

/-- **A done PV MMA's A read has a source with a value.** -/
public theorem a_source (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hWrites : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
    {r : EvId} {cell : Cell}
    (hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask → X.MmaCell i cell →
      WriteBefore L X i r → CompletedValues L Assumptions.all X i)
    (hr : X.MmaACell r cell) :
    ∃ source value, ReadSource L X .a source r cell ∧
      Wrote L Assumptions.all X source cell value := by
  obtain ⟨src, hsrc, pc, d, s, acc, mask, he, hd256, hlt⟩ :=
    a_read_source hp hX hf hu safe base rows init hG hWrites ht hmd hr
  obtain ⟨value, hv⟩ :=
    wrote_of hX (fun d s acc mask hi hm => hCV _ d s acc mask hi hm hsrc.2.2.1)
    hsrc.2.1 fun hm => by
    obtain ⟨pcs, ds, ss, as, ms, hget, -, hdle, -⟩ := mma_write_cell hp hX hf base hm
    refine mma_done_of_wb hX hget he ?_ hsrc.2.2.1
    omega
  exact ⟨src, value, hsrc, hv⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

section

/-! # An accumulator read has a source

An accumulator read of a done MMA has a source with a value once one write is before it
(`TcMma.readSourceOfCandidate`; every writer is ordered with the read by `Tmem.reads_safe`). The
read of a step that accumulates into its own block's accumulator has the block's previous step as
its candidate: the same warp, the same accumulator, so pipelined (`Before.of_mma_po`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma Protocol.Scalar

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **An accumulator read with a candidate write has a source with a value.** -/
public theorem acc_source (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hWrites : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    (hmd : Tmem.AccessCp.AsyncDoneDealloc L X)
    {r : EvId} {cell : Cell}
    (hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask → X.MmaCell i cell →
      WriteBefore L X i r → CompletedValues L Assumptions.all X i)
    (hdr : X.async.mmaDone r = true) (hr : X.MmaReadCell r cell)
    (cand : ∃ w, TmemWrite L X w cell ∧ WriteBefore L X w r) :
    ∃ source value, ReadSource L X .acc source r cell ∧
      Wrote L Assumptions.all X source cell value := by
  have hsafe : ReadsSafe L X := not_not.mp
    (reads_safe hp hX hf safe base rows init)
  have hmaster : ∀ w, TmemWrite L X w cell →
      WriteBefore L X w r ∨ ReadBefore L X .acc r w := fun w hw => by
    rcases (readsSafe_iff.mp hsafe).1 r w cell hr hw with h | h | h
    · exact .inr (.inl h.symm)
    · exact .inl h
    · exact .inr h
  obtain ⟨g, kp⟩ := r
  obtain ⟨d, s, mask, row, col, ⟨pc, he⟩, -⟩ := id hr
  have hlive : ∀ w, TmemWrite L X w cell → WriteBefore L X w (g, kp) →
      SourceLive L X w (g, kp) cell := fun w _ _ =>
    source_live_mma hX ht hmd ⟨pc, he⟩ (mma_cells hp hX hf base (.inr (.inl hr))).1
  obtain ⟨w, hw, hwb⟩ := cand
  obtain ⟨src, hsrc⟩ := readSourceOfCandidate hX hG hWrites hmaster hlive hw hwb
  obtain ⟨value, hv⟩ :=
    wrote_of hX (fun d s acc mask hi hm => hCV _ d s acc mask hi hm hsrc.2.2.1)
    hsrc.2.1
    fun hm => acc_mma_done hp hX hf base hG hdr hr hsrc hm
  exact ⟨src, value, hsrc, hv⟩

/-- **An earlier MMA of the lane with the same accumulator is a write before the read.** -/
theorem step_candidate (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g kp kw pc pcw d dw : Nat} {s sw : OperandSpec} {acc aw : Bool} {mask mw : List Nat}
    {cell : Cell} (hr : X.MmaReadCell (g, kp) cell)
    (he : X.get (g, kp) = some ⟨pc, .tc (.mma d s acc mask)⟩)
    (hw : X.get (g, kw) = some ⟨pcw, .tc (.mma dw sw aw mw)⟩) (hlt : kw < kp) (hd : dw = d)
    (hdesc : sw.descriptor = s.descriptor) :
    TmemWrite L X (g, kw) cell ∧ WriteBefore L X (g, kw) (g, kp) := by
  obtain ⟨hmw, lo1, hi1, -⟩ := mma_class hp hX hf base hw
  subst hmw
  obtain ⟨-, lo2, hi2, c2⟩ := mma_class hp hX hf base he
  have hlo : sw.lowCta = s.lowCta := by rw [lo1, lo2]
  have hhi : sw.highCta = s.highCta := by rw [hi1, hi2]
  obtain ⟨d', s', mask', row, col, ⟨pc', he'⟩, hres⟩ := hr
  have e := get_tc_inj he he'
  simp only [TcKind.mma.injEq] at e
  obtain ⟨rfl, rfl, -, -⟩ := e
  have hshape : s.descriptor.group = .one ∧ s.descriptor.m = 64 := by
    rcases c2 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
  have hcell := writeCell_zeroMask hshape.1 hshape.2 hres
  refine ⟨.inl ⟨dw, sw, aw, [0, 0, 0, 0], row, col, ⟨_, hw⟩, ?_⟩, .inl (.inr ?_)⟩
  · rw [hd, ← writeCell_congr hdesc.symm hlo.symm hhi.symm]
    exact hcell
  · have hg : g < L.threads := V5.Frame.lt_of_get hX he
    refine ⟨TcMma.sameWarp_self hg, .inl (baseCausality_of_tc_po hw rfl hlt (len_of_get he)),
      _, _, _, _, _, _, _, _, ⟨_, hw⟩, ⟨_, he⟩, ?_⟩
    exact ⟨hd, by rw [hdesc], by rw [hdesc], hlo, hhi⟩

/-- **The previous step of a QK step that accumulates**: an earlier QK step of the lane, in the
same block, which writes the cell the step reads. -/
public theorem qk_prev_step (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g kp : Nat} {cell : Cell} (hr : X.MmaReadCell (g, kp) cell) {pc d s mask}
    (he : X.get (g, kp) = some ⟨pc, .tc (.mma d s true mask)⟩) {j : Fin 8}
    (hpcj : pc = Lib.qkIssue j) (j' : Fin 8) (hj' : j'.val + 1 = j.val) :
    ∃ kR, kR < kp ∧ (∃ d' s' a' m',
      X.get (g, kR) = some ⟨Lib.qkIssue j', .tc (.mma d' s' a' m')⟩) ∧
      V5.pollRound 2462 ((X.tr g).take kR) = V5.pollRound 2462 ((X.tr g).take kp) ∧
      TmemWrite L X (g, kR) cell ∧ WriteBefore L X (g, kR) (g, kp) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  obtain ⟨-, lo, hi, bc, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨-, -, hdst, -, hdesc⟩ := qk
    obtain ⟨b, hb, q1, -⟩ := Mma.Export.qk_block hp hX hf base he ⟨j, hpcj⟩
    obtain ⟨kR, lt, d', s', a', m', get, q⟩ := Mma.Export.qk_prior hp hX hf words hu he hpcj
      j' (by omega)
    obtain ⟨b', hb', q1', -⟩ := Mma.Export.qk_block hp hX hf base get ⟨_, rfl⟩
    obtain ⟨-, -, -, c⟩ := mma_class hp hX hf base get
    have hbb : b' = b := by omega
    have hd' : d' = d := by rw [hb', hb, hbb]
    have hdesc' : s'.descriptor = s.descriptor := by
      rcases c with ⟨-, e⟩ | ⟨h256, -⟩
      · rw [e, hdesc]
      · omega
    exact ⟨kR, lt, ⟨d', s', a', m', get⟩, q,
      step_candidate hp hX hf base hr he get lt hd' hdesc'⟩
  · obtain ⟨j'', hpc', -⟩ := pv
    exfalso
    have : Lib.qkIssue j = Lib.pvIssue j'' := hpcj.symm.trans hpc'
    revert this; fin_cases j <;> fin_cases j'' <;> decide

/-- **The previous step of a QK step that accumulates**: an earlier QK step of the lane, in the
same block, which writes the cell the step reads. -/
public theorem qk_prev (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g kp : Nat} {cell : Cell} (hr : X.MmaReadCell (g, kp) cell) {pc d s mask}
    (he : X.get (g, kp) = some ⟨pc, .tc (.mma d s true mask)⟩) {j : Fin 8}
    (hpcj : pc = Lib.qkIssue j) :
    ∃ kR, kR < kp ∧ (∃ j' : Fin 8, ∃ d' s' a' m',
      X.get (g, kR) = some ⟨Lib.qkIssue j', .tc (.mma d' s' a' m')⟩) ∧
      V5.pollRound 2462 ((X.tr g).take kR) = V5.pollRound 2462 ((X.tr g).take kp) ∧
      TmemWrite L X (g, kR) cell ∧ WriteBefore L X (g, kR) (g, kp) := by
  obtain ⟨-, lo, hi, bc, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j0, hpc0, -, -, -⟩ := qk
    obtain ⟨b, hb, q1, -, -, hacc⟩ := Mma.Export.qk_block hp hX hf base he ⟨j, hpcj⟩
    have hj1 : 1 ≤ j.val := by
      have h := (hacc j hpcj).1.symm
      simp at h
      exact Nat.pos_of_ne_zero fun e => h (Fin.ext e)
    obtain ⟨kR, lt, ⟨d', s', a', m', get⟩, q, w⟩ :=
      qk_prev_step hp hX hf hu base hr he hpcj ⟨j.val - 1, by omega⟩ (by simp; omega)
    exact ⟨kR, lt, ⟨_, d', s', a', m', get⟩, q, w⟩
  · obtain ⟨j'', hpc', -⟩ := pv
    exfalso
    have : Lib.qkIssue j = Lib.pvIssue j'' := hpcj.symm.trans hpc'
    revert this; fin_cases j <;> fin_cases j'' <;> decide

/-- **The candidate write of an accumulating step**: every accumulating step but the first PV
step of a block (which accumulates into the previous block's) follows the block's previous
step. -/
public theorem acc_prev (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g kp : Nat} {cell : Cell} (hr : X.MmaReadCell (g, kp) cell)
    (hnf : ∀ d s mask, X.get (g, kp) ≠ some ⟨Lib.pvIssue 0, .tc (.mma d s true mask)⟩) :
    ∃ w, TmemWrite L X w cell ∧ WriteBefore L X w (g, kp) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  obtain ⟨d, s, mask, row, col, ⟨pc, he⟩, -⟩ := id hr
  obtain ⟨-, lo, hi, bc, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j, hpcj, -, -, -⟩ := qk
    obtain ⟨kR, -, -, -, hw, hwb⟩ := qk_prev hp hX hf hu base hr he hpcj
    exact ⟨_, hw, hwb⟩
  · obtain ⟨j, hpcj, hdst, -, hdesc⟩ := pv
    obtain ⟨b, hb, pb, one, -, -, -, hacc⟩ := Mma.Export.pv_block hp hX hf base he ⟨j, hpcj⟩
    have hj1 : 1 ≤ j.val := by
      rcases hacc j hpcj rfl with h | h
      · exact h
      · by_contra h0
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hj0
        exact hnf d s mask (by rw [hpcj] at he; exact he)
    obtain ⟨-, -, hprior, -⟩ := Mma.Export.pv_prior hp hX hf words hu he hpcj
    obtain ⟨kR, lt, d', s', a', m', get, q⟩ := hprior ⟨j.val - 1, by omega⟩ (by simp; omega)
    obtain ⟨b', hd'', -⟩ := Mma.Export.pv_block hp hX hf base get ⟨_, rfl⟩
    obtain ⟨-, -, -, c⟩ := mma_class hp hX hf base get
    have hdesc' : s'.descriptor = s.descriptor := by
      rcases c with ⟨h256, -⟩ | ⟨-, e⟩
      · omega
      · rw [e, hdesc]
    exact ⟨_, step_candidate hp hX hf base hr he get lt (by omega) hdesc'⟩

/-- **The candidate write of the first PV step of a block**: the previous block's last PV step,
which writes the same accumulator. -/
public theorem acc_first (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    {g kp : Nat} {cell : Cell} (hr : X.MmaReadCell (g, kp) cell) {d s mask}
    (he : X.get (g, kp) = some ⟨Lib.pvIssue 0, .tc (.mma d s true mask)⟩) :
    ∃ w, TmemWrite L X w cell ∧ WriteBefore L X w (g, kp) := by
  have words : RoleBytes L X := fun h => Protocol.Shared.role_bytes hp hX h
  obtain ⟨-, lo, hi, bc, qk | pv⟩ := Mma.Export.columns hp hX hf base he
  · obtain ⟨j, hpcj, -⟩ := qk
    exfalso
    have hq : Lib.qkIssue j = Lib.pvIssue 0 := hpcj.symm
    fin_cases j <;> exact absurd hq (by decide)
  · obtain ⟨j, hpcj, hdst, -, hdesc⟩ := pv
    obtain ⟨b, hd0, pb, one, -, -, -, hacc⟩ := Mma.Export.pv_block hp hX hf base he ⟨0, rfl⟩
    have hb2 : 2 ≤ b := by
      rcases hacc 0 rfl rfl with h | h
      · omega
      · exact h
    obtain ⟨-, -, -, hlast⟩ := Mma.Export.pv_prior hp hX hf words hu he (j := 0) rfl
    obtain ⟨kR, lt, d', s', a', m', get, q⟩ := hlast (by omega)
    obtain ⟨b', hd'', -⟩ := Mma.Export.pv_block hp hX hf base get ⟨7, rfl⟩
    obtain ⟨-, -, -, c⟩ := mma_class hp hX hf base get
    have hj0 : j = 0 := by
      have : Lib.pvIssue j = Lib.pvIssue 0 := hpcj.symm
      fin_cases j <;> first | rfl | exact absurd this (by decide)
    subst hj0
    have hdesc' : s'.descriptor = s.descriptor := by
      rcases c with ⟨h256, -⟩ | ⟨-, e⟩
      · omega
      · rw [e, hdesc]
    exact ⟨_, step_candidate hp hX hf base hr he get lt (by omega) hdesc'⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

section

/-! # A load register has a source with a value

The load's candidate writer (`ld_s_cand`, `ld_o_cand`, `ld_e_cand`), the order of every writer with
the load (`ld_order`) and the liveness of the allocation (`source_live_ld`) give the latest write
before it as the read source (`TcMma.readSourceOfCandidate`); a done MMA or a store has a value. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Tmem
open PTX PTX.TcMma

variable {Q : Params} {L : Launch} {m : Mem0} {X : Execution}

/-- **The register of a load has a read source with a value**, and an MMA source is done. -/
public theorem ld_source_done (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (hf : Follow Q L X) (hu : NoUbOutside L X) (safe : ¬Race L X)
    (base : ∀ {g k a bs}, X.get (g, k) = some ⟨13, .rd a bs⟩ →
      a.loc = ⟨.shared, g / L.block, L.sharedBase⟩ → a.size = 4 →
      bs = (V5.Core.b32 0).toBytes.map some)
    (rows : MbarRows Q L X) (init : Protocol.Mbar.InitRows L X)
    (hG : SyncGuarded L kernel X) (hws : WritesSafe L X) (ht : Tmem.One.Tmem1Facts L X 0)
    {e : EvId} {j : Nat} {cell : Cell}
    (hCV : ∀ i d s acc mask, X.MmaIssue i d s acc mask → X.MmaCell i cell →
      WriteBefore L X i e → CompletedValues L Assumptions.all X i) (hl : LoadCell L X e j cell) :
    ∃ source value, ReadSource L X .ld source e cell ∧
      Wrote L Assumptions.all X source cell value ∧
        (X.MmaCell source cell → X.async.mmaDone source = true) := by
  obtain ⟨a,vals,sh,hld,hj,hcell⟩ := hl
  obtain ⟨t,k0⟩ := e
  obtain ⟨pc,he⟩ := id hld
  obtain ⟨i,k,-,hpa,-⟩ := ld_static hp hX hf base he
  have hpc : pc = 1265 ∨ pc = 2260 ∨ pc = 2607 := by omega
  subst hcell
  obtain ⟨w,hw,hb⟩ : ∃ w, TmemWrite L X w (tcDataCell L t sh a j) ∧
      WriteBefore L X w (t,k0) := by
    rcases hpc with rfl|rfl|rfl
    · obtain ⟨w, hw, hb, -⟩ := ld_s_cand hp hX hf hu safe base rows init he hj 0
      exact ⟨w, hw, hb⟩
    · exact ld_o_cand hp hX hf hu safe base rows init he hj
    · exact ld_e_cand hp hX hf hu base rows init he hj
  have hwd : ∀ {e d : EvId} {a : Nat} {vals : List Value} {sh : TcShape} {pc : Nat}
      {grp : CtaGroup} {dst : Option Loc} {da n : Nat},
      X.get d = some ⟨pc, .tc (.resource grp dst (.dealloc da n))⟩ →
      d.1 / L.block = e.1 / L.block → X.TLd e a vals sh → WaitBefore L X .waitLd e d :=
    fun hd hc hl => (ldst_before_dealloc hp hX hf safe base hd hc).1 hl
  obtain ⟨src,hrs⟩ := readSourceOfCandidate hX hG hws
    (fun w' hw' => ld_order hp hX hf safe base rows init he hpc hj hw')
    (fun w' _ _ => source_live_ld hX ht hwd hld rfl) hw hb
  have hdone : X.MmaCell src (tcDataCell L t sh a j) → X.async.mmaDone src = true := fun hm => by
    obtain ⟨d0,s0,a0,m0,row,col,⟨pc0,h0⟩,-⟩ := hm
    rcases hrs.2.2.1 with (hdn | hpl) | ⟨⟨a',vals',sh',⟨pcs,hst⟩⟩,-⟩ |
        ⟨-,-,c,d,s,acc,mask,-,-,⟨pc',hy⟩,-⟩
    · exact hdn.done hX.tcCommit
    · obtain ⟨-,-,d,s,acc,mask,d',s',acc',mask',-,⟨pc',hy⟩,-⟩ := hpl
      cases get_tc_inj he hy
    · cases get_tc_inj h0 hst
    · cases get_tc_inj he hy
  obtain ⟨value,hv⟩ :=
    wrote_of hX (fun d s acc mask hi hm => hCV _ d s acc mask hi hm hrs.2.2.1)
    hrs.2.1 hdone
  exact ⟨src,value,hrs,hv,hdone⟩

end PTX.Kernels.InklingRelDecode.Proof.Tmem

end

end
end
