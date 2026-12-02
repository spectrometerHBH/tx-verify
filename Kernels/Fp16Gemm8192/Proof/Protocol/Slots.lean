-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.Exec.Order.CausalThreadCount
public import Lemmas.Protocol.RingSlot
public import Lemmas.Hw.Tensor.TensorSwizzle

public section

/-! # The input ring's objects -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.InputRing
open PTX
/-- Slot `s`'s full barrier, in the leader CTA `2 * cluster`. -/
@[expose] def fullLoc (L : Launch) (cluster : Nat) (s : Fin 4) : Loc :=
  ⟨.shared, 2 * cluster, L.sharedBase + 8 + 8 * s.val⟩

/-- Slot `s`'s empty barrier in CTA `cta`. -/
@[expose] def emptyLoc (L : Launch) (cta : Nat) (s : Fin 4) : Loc :=
  ⟨.shared, cta, L.sharedBase + 40 + 8 * s.val⟩

/-- The slot of block `b` of a trip. -/
@[expose] def slotOf (b : Fin 8) : Fin 4 := ⟨b.val % 4, Nat.mod_lt _ (by decide)⟩

/-- The parity the loader polls block `b`'s empty barrier with. -/
@[expose] def producerParity (b : Fin 8) : Nat := if b.val < 4 then 1 else 0

theorem fullLoc_bar (L : Launch) (c : Nat) (s : Fin 4) :
    fullLoc L c s = Bar.loc L (2 * c) ⟨.input, s.val, true⟩ := by
  simp only [fullLoc, Bar.loc, Bar.off, Nat.add_assoc]

theorem emptyLoc_bar (L : Launch) (cta : Nat) (s : Fin 4) :
    emptyLoc L cta s = Bar.loc L cta ⟨.input, s.val, false⟩ := by
  simp only [emptyLoc, Bar.loc, Bar.off, Nat.add_assoc]
end PTX.Kernels.Fp16Gemm8192.Proof.InputRing

/-! # The input ring's slots as ring slots -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.InputRing
open PTX MBarrier AsyncCopy
noncomputable section
@[expose] def producerThread (L : Launch) (cluster : Nat) (a : Fin 2) (g : Nat) : Bool :=
  decide (g / L.block = 2 * cluster + a.val ∧ g % L.block / 32 = 11)

@[expose] def consumerThread (L : Launch) (cluster : Nat) (b : Fin 2) (g : Nat) : Bool :=
  decide (g / L.block = 2 * cluster ∧ g % L.block / 32 = 8 + b.val)

@[expose]
def notification (L : Launch) (cluster : Nat) (a : Fin 2) (b : Fin 2) (r : Record Ref) : Bool :=
  match r.id with
  | .async i (.tcNotify rank) =>
    consumerThread L cluster b i.1 && decide (rank = a.val ∧ r.action = .arrive 1 0)
  | _ => false

/-- Slot `s` of cluster `cluster`. -/
@[expose] def slot (L : Launch) (cluster : Nat) (s : Fin 4) : MbarRing.RingSlot 2 2 1 where
  full _ := Bar.loc L (2 * cluster) ⟨.input, s.val, true⟩
  empty a := Bar.loc L (2 * cluster + a.val) ⟨.input, s.val, false⟩
  owner _ := 0
  producer := producerThread L cluster
  consumer := consumerThread L cluster
  notification := notification L cluster
end
end PTX.Kernels.Fp16Gemm8192.Proof.InputRing

/-! # The input ring's stages -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.InputRing
open PTX
/-- The offset from the shared base of tile `j` of slot `s`: the A tile of MMA warp `8 + j`
(`j < 2`) or the B tile (`j = 2`). -/
@[expose]
def stageOff (s j : Nat) : Nat := if j = 2 then 132096 + 16384 * s else 1024 + 16384 * j + 32768 * s

/-- Byte `byte` of element `(x, y)` of a 64 x 128 FP16 tile at shared address `st` of CTA `cta`,
under the 128-byte swizzle. -/
@[expose] def stageByte (cta st x y byte : Nat) : Loc :=
  ⟨.shared, cta, st + TensorSwizzle.offset .b128 st (128 * y + 2 * x + byte)⟩

/-- The MMAs' instruction descriptor: a CTA pair, FP16 inputs with FP32 accumulation, 256 x 256. -/
@[expose] def mmaDescriptor : TcMma.Descriptor :=
  ⟨.two, .f16 .f16 .f32, 256, 256, false, false, false, false, false⟩

/-- The operands of K step `j` of slot `s` of MMA warp `8 + w % 2` issued from CTA `cta`: its A
tile and the B tile, in both CTAs of the pair. -/
@[expose] def mmaSpec (L : Launch) (cta w s j : Nat) : TcMma.OperandSpec :=
  ⟨mmaDescriptor, stepDescriptor (L.sharedBase + stageOff s (w % 2)) 0 j,
    stepDescriptor (L.sharedBase + stageOff s 2) 0 j, cta / 2 * 2, cta / 2 * 2 + 1, none, {}⟩
end PTX.Kernels.Fp16Gemm8192.Proof.InputRing

/-! # Which input-stage bytes the loads write and the MMAs read -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.InputRing
open PTX TensorDescriptor
/-- The tile an operand of MMA warp `8 + w % 2` reads: its own A tile or the B tile. -/
@[expose] def opTile (w : Nat) : TcMma.Operand → Nat
  | .a => w % 2
  | .b => 2

theorem mmaDescriptor_valid : TcMma.Valid mmaDescriptor := by decide

/-- A load's write location: an element of the 64 x 128 box, at its swizzled stage byte. -/
theorem copy_writeLoc {base stage cta x y byte : Nat} {cls : AllocationClass}
    {origin : Fin 2 → Int} {mbar : Loc} {ca : Bool} {grp : CtaGroup} {l : Loc}
    (h : TensorCopy.writeLoc (stageCopy (mapA base cls) origin cta stage mbar ca grp) x y byte =
      some l) :
    x < 64 ∧ y < 128 ∧ byte < 2 ∧ l = stageByte cta stage x y byte := by
  have hb3 : x < 64 ∧ y < 128 ∧ byte < 2 := by
    unfold TensorCopy.writeLoc TensorTransfer.slotAt at h
    split at h
    · rename_i hx
      split at h
      · rename_i hy
        split at h
        · rename_i hb
          simp only [stageCopy, mapA, encodeTiled, TensorTile.count, TensorTile.step,
            TensorTile.rows, TensorTile.rowsOf, TensorDescriptor.Format.bytes] at hx hy hb
          exact ⟨by simpa using hx, by simpa using hy, by simpa using hb⟩
        · simp at h
      · simp at h
    · simp at h
  obtain ⟨hx, hy, hb⟩ := hb3
  rw [box_writeLoc hx hy hb] at h
  exact ⟨hx, hy, hb, (Option.some.inj h).symm⟩

/-- The MMA of K step `j` reads row `128 r + y`, contraction `k`, byte `byte` of an operand at the
stage byte of element `(16 j + k, y)` of the operand's tile in CTA `r` of the pair. -/
theorem mma_byteLoc_cover (L : Launch) (cta w s j : Nat) (op : TcMma.Operand)
    {r y k byte : Nat} (hsb : L.sharedBase % 128 = 0) (hr : r < 2) (hy : y < 128) (hk : k < 16)
    (hb : byte < 2) :
    (mmaSpec L cta w s j).byteLoc op (32 * (128 * r + y) + 2 * k + byte) =
      some (stageByte (cta / 2 * 2 + r)
        (L.sharedBase + stageOff s (opTile w op)) (16 * j + k) y byte) := by
  have hdiv : (32 * (128 * r + y) + 2 * k + byte) / 32 = 128 * r + y := by omega
  have hkdiv : (32 * (128 * r + y) + 2 * k + byte) / 2 % 16 = k := by omega
  have hbmod : (32 * (128 * r + y) + 2 * k + byte) % 2 = byte := by omega
  have hlocal : (128 * r + y) % 128 = y := by omega
  have hextent : 128 * r + y < 256 := by omega
  have hcta : (if 128 * r + y < 128 then cta / 2 * 2 else cta / 2 * 2 + 1) = cta / 2 * 2 + r := by
    split_ifs <;> omega
  have hvalid := mmaDescriptor_valid
  unfold mmaDescriptor at hvalid
  have hst : ∀ q, (L.sharedBase + stageOff s q) % 128 = 0 := by
    intro q; unfold stageOff; split_ifs <;> omega
  have haddr : ∀ q, TcShared.byteAddress 2 .k (stepDescriptor (L.sharedBase + stageOff s q) 0 j)
      y k byte = some (L.sharedBase + stageOff s q + TensorSwizzle.offset .b128
        (L.sharedBase + stageOff s q) (128 * y + 2 * (16 * j + k) + byte)) := by
    intro q
    rw [stepDescriptor]
    exact TcShared.k128_tma_byte 2 _ (16 * j) 0 y k byte (hst q) hb
  cases op <;>
    simp only [TcMma.OperandSpec.byteLoc, mmaSpec, mmaDescriptor, TcMma.Kind.k, TcMma.Kind.width,
      TcMma.Operand.extent, CtaGroup.size, hdiv, hvalid, hextent, and_self, not_true_eq_false,
      ↓reduceIte, TcMma.Operand.major, hlocal, hkdiv, hbmod, hcta, Option.isSome_none,
      Bool.false_eq_true, and_false, reduceCtorEq, false_and, Option.pure_def, haddr,
      stageByte, opTile] <;> ring_nf <;> rfl

/-- Every byte an MMA of K step `j` reads is the stage byte of an element of its operand's tile in
one CTA of the pair. -/
theorem mma_byteLoc (L : Launch) (cta w s j : Nat) (op : TcMma.Operand) {idx : Nat} {l : Loc}
    (hsb : L.sharedBase % 128 = 0) (h : (mmaSpec L cta w s j).byteLoc op idx = some l) :
    idx / 32 < 256 ∧ l = stageByte (cta / 2 * 2 + idx / 32 / 128)
      (L.sharedBase + stageOff s (opTile w op)) (16 * j + idx / 2 % 16)
      (idx / 32 % 128) (idx % 2) := by
  have hrow : idx / 32 < 256 := by
    by_contra hn
    have hvalid := mmaDescriptor_valid
    unfold mmaDescriptor at hvalid
    cases op <;> simp [TcMma.OperandSpec.byteLoc, mmaSpec, mmaDescriptor, TcMma.Kind.k,
      TcMma.Kind.width, TcMma.Operand.extent, hvalid] at h <;> omega
  have hidx : idx = 32 * (128 * (idx / 32 / 128) + idx / 32 % 128) + 2 * (idx / 2 % 16) + idx % 2 :=
    by
    omega
  rw [hidx, mma_byteLoc_cover L cta w s j op hsb (by omega) (by omega) (by omega) (by omega)] at h
  exact ⟨hrow, (Option.some.inj h).symm⟩

/-- The tiles lie before the staging buffers. -/
theorem stageOff_lt {s j : Nat} (hs : s < 4) (hj : j < 3) : stageOff s j + 16384 ≤ 197632 := by
  unfold stageOff; split_ifs <;> omega

/-- Distinct tiles, and distinct elements of one tile, are distinct bytes. -/
theorem stageByte_inj {sb c c' s s' j j' x x' y y' b b' : Nat}
    (hs : s < 4) (hs' : s' < 4) (hj : j < 3) (hj' : j' < 3) (hx : x < 64) (hx' : x' < 64)
    (hy : y < 128) (hy' : y' < 128) (hb : b < 2) (hb' : b' < 2)
    (h : stageByte c (sb + stageOff s j) x y b = stageByte c' (sb + stageOff s' j') x' y' b') :
    c = c' ∧ s = s' ∧ j = j' ∧ x = x' ∧ y = y' ∧ b = b' := by
  simp only [stageByte, Loc.mk.injEq, true_and] at h
  obtain ⟨hc, ha⟩ := h
  have r1 := TensorSwizzle.offset_row .b128 (sb + stageOff s j) (128 * y + 2 * x + b)
  have r2 := TensorSwizzle.offset_row .b128 (sb + stageOff s' j') (128 * y' + 2 * x' + b')
  have hst : ∀ s j, stageOff s j = 1024 + 16384 * (if j = 2 then 8 + s else j + 2 * s) := by
    intro s j; unfold stageOff; split_ifs <;> omega
  have ht : (if j = 2 then 8 + s else j + 2 * s) = (if j' = 2 then 8 + s' else j' + 2 * s') := by
    simp only [hst] at ha r1 r2
    omega
  obtain ⟨rfl, rfl⟩ : s = s' ∧ j = j' := by split_ifs at ht <;> omega
  have hoff : 128 * y + 2 * x + b = 128 * y' + 2 * x' + b' :=
    TensorSwizzle.offset_injective .b128 (sb + stageOff s j) (by omega)
  exact ⟨hc, rfl, rfl, by omega, by omega, by omega⟩
end PTX.Kernels.Fp16Gemm8192.Proof.InputRing

/-! # The accumulator ring's buffers as ring slots -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.TmemRing
open PTX MBarrier AsyncCopy
noncomputable section
@[expose] def producerThread (L : Launch) (cluster : Nat) (j : Fin 2) (g : Nat) : Bool :=
  decide (g / L.block = 2 * cluster ∧ g % L.block / 32 = 8 + j.val)

/-- Consumer `b` of buffer `j`. -/
@[expose] def consumerOf (L : Launch) (cluster : Nat) (j : Fin 2) (b : Fin 256) : Nat :=
  (2 * cluster + b.val / 128) * L.block + 128 * j.val + b.val % 128

/-- Buffer `j` of cluster `cluster`. -/
@[expose] def slot (L : Launch) (cluster : Nat) (j : Fin 2) : MbarRing.RingSlot 1 256 2 where
  full k := Bar.loc L (2 * cluster + k.val) ⟨.acc, j.val, true⟩
  empty _ := Bar.loc L (2 * cluster) ⟨.acc, j.val, false⟩
  owner b := ⟨b.val / 128, by omega⟩
  producer _ := producerThread L cluster j
  consumer b g := decide (g = consumerOf L cluster j b)
  notification _ b := threadArrival (consumerOf L cluster j b)

/-- Consumer `b`'s CTA. -/
theorem consumerOf_div {L : Launch} (hb : 256 ≤ L.block) (cluster : Nat) (j : Fin 2)
    (b : Fin 256) : consumerOf L cluster j b / L.block = 2 * cluster + b.val / 128 := by
  have := j.isLt
  have := b.isLt
  simp only [consumerOf, Nat.add_assoc]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
    Nat.zero_add]

/-- Consumer `b`'s thread index in its CTA. -/
theorem consumerOf_mod {L : Launch} (hb : 256 ≤ L.block) (cluster : Nat) (j : Fin 2)
    (b : Fin 256) : consumerOf L cluster j b % L.block = 128 * j.val + b.val % 128 := by
  have := j.isLt
  have := b.isLt
  simp only [consumerOf, Nat.add_assoc]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The consumers of a buffer are distinct threads, when a CTA has at least 256 threads. -/
theorem consumerOf_inj {L : Launch} (hb : 256 ≤ L.block) {cluster : Nat} {j : Fin 2}
    {b q : Fin 256} (h : consumerOf L cluster j b = consumerOf L cluster j q) : b = q := by
  have h1 := consumerOf_div hb cluster j b
  have h2 := consumerOf_mod hb cluster j b
  rw [h, consumerOf_div hb] at h1
  rw [h, consumerOf_mod hb] at h2
  have := b.isLt
  have := q.isLt
  exact Fin.ext (by omega)

/-- A thread of warps `4 j` to `4 j + 3` of the cluster's CTAs is a consumer of buffer `j`. -/
theorem consumerOf_of {L : Launch} {cluster : Nat} {j : Fin 2} {g : Nat}
    (hc : g / L.block / 2 = cluster) (hw : g % L.block / 32 / 4 = j.val) :
    consumerOf L cluster j ⟨(g / L.block - 2 * cluster) * 128 + g % L.block % 128, by omega⟩ = g :=
      by
  have := j.isLt
  simp only [consumerOf]
  have h1 : (g / L.block - 2 * cluster) * 128 + g % L.block % 128 < 256 := by omega
  have h2 : ((g / L.block - 2 * cluster) * 128 + g % L.block % 128) / 128 = g / L.block - 2 *
    cluster := by omega
  have h3 : ((g / L.block - 2 * cluster) * 128 + g % L.block % 128) % 128 = g % L.block % 128 := by
    omega
  rw [h2, h3]
  have := Nat.div_add_mod g L.block
  have : 2 * cluster + (g / L.block - 2 * cluster) = g / L.block := by omega
  rw [this]
  have : g % L.block = 128 * j.val + g % L.block % 128 := by omega
  rw [Nat.add_assoc, ← this, Nat.mul_comm]
  exact Nat.div_add_mod g L.block
end
end PTX.Kernels.Fp16Gemm8192.Proof.TmemRing

/-! # The cluster launch control response as a ring slot -/
namespace PTX.Kernels.Fp16Gemm8192.Proof.ClcRing
open PTX MBarrier AsyncCopy
noncomputable section
/-- Consumer `b`'s CTA within the cluster. -/
@[expose] def ctaOf (b : Fin 10) : Nat := [0, 1, 0, 1, 0, 0, 0, 0, 1, 1].getD b.val 0

/-- Consumer `b`'s warp. -/
@[expose] def warpOf (b : Fin 10) : Nat := [11, 11, 10, 10, 8, 9, 0, 4, 0, 4].getD b.val 0

/-- Whether consumer `b` is lane 0 of its warp rather than the warp's elected lane. -/
@[expose] def laneZero (b : Fin 10) : Bool :=
  [false, false, false, false, false, false, true, true, true, true].getD b.val false

theorem ctaOf_lt : ∀ b, ctaOf b < 2 := by decide

/-- Consumers differ in CTA or warp. -/
theorem ctaOf_warpOf_inj : ∀ b q, ctaOf b = ctaOf q → warpOf b = warpOf q → b = q := by decide

/-- The threads of consumer `b`'s selector. -/
@[expose] def consumerSel (L : Launch) (cluster : Nat) (b : Fin 10) (g : Nat) : Bool :=
  decide (g / L.block = 2 * cluster + ctaOf b ∧ g % L.block / 32 = warpOf b ∧
    (laneZero b = true → g % 32 = 0))

/-- An arrival of a thread of a selector. -/
@[expose] def selectedArrival (sel : Nat → Bool) (r : Record Ref) : Bool :=
  match r.id, r.action with
  | .thread i, .arrive _ _ => sel i.1
  | _, _ => false

/-- The slot of cluster `cluster`. -/
@[expose] def slot (L : Launch) (cluster : Nat) : MbarRing.RingSlot 1 10 2 where
  full k := Bar.loc L (2 * cluster + k.val) ⟨.clc, 0, true⟩
  empty _ := Bar.loc L (2 * cluster) ⟨.clc, 0, false⟩
  owner b := ⟨ctaOf b, ctaOf_lt b⟩
  producer _ := consumerSel L cluster 2
  consumer := consumerSel L cluster
  notification _ b := selectedArrival (consumerSel L cluster b)

/-- Different consumers select different threads. -/
theorem consumerSel_disjoint {L : Launch} {cluster : Nat} {b q : Fin 10}
    {g : Nat} (hg : consumerSel L cluster b g = true) (hq : consumerSel L cluster q g = true) :
    b = q := by
  simp only [consumerSel, decide_eq_true_eq] at hg hq
  exact ctaOf_warpOf_inj b q (by omega) (hg.2.1.symm.trans hq.2.1)
end
end PTX.Kernels.Fp16Gemm8192.Proof.ClcRing
