-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Lemmas.V5.Core.Values

section

public section

/-! # The kernel's shared-memory regions: vocabulary

The byte layout of `SharedMemoryPlan` (`config.h:141-172`, `Data/Barriers.lean`), as offsets from
the dynamic shared base. The `u` union (bytes 0 to 204800) has two members: the `kv` member, two
dequantized `bf16` tiles of 64 × 512 (`dequant b` at `65536 b`) and two raw gather4 blocks of
64 rows of 576 bytes (`raw b` at `131072 + 36864 b`), and the `qo` member, the query tile and the
output staging buffer, which the kernel reuses inside the dequantized tiles' bytes (the query copy
source, then the output staging; the protocol layer orders the uses). The map below names the
`kv` member; the regions after the union are used for one purpose each.

| region | offset | bytes |
| - | - | - |
| `dequant b` | `65536 b` | 65536 |
| `raw b` | `131072 + 36864 b` | 36864 |
| `pExchange` | 204800 | 16384 |
| `rowMax` | 221184 | 512 |
| `tokenValid` | 221696 | 32 |
| `tmaCoord` | 221728 | 1024 |
| `tmemWord` | 222752 | 16 |
| `mbars` | 222768 | 184 |

`regionOf` names the region of a byte offset below 222952; `regionOf_cover` proves that the
region it names contains the offset (the regions cover `[0, 222952)` without gaps), and
`regionOf_lo` that a region's own bytes are named by it (no overlap). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **The named regions of the shared workspace.** -/
inductive Region where
  | dequant (b : Fin 2)
  | raw (b : Fin 2)
  | pExchange
  | rowMax
  | tokenValid
  | tmaCoord
  | tmemWord
  | mbars
  deriving DecidableEq, Repr

namespace Region

/-- The first byte, from the dynamic shared base. -/
@[expose]
def lo : Region → Nat
  | dequant b => 65536 * b.val
  | raw b => 131072 + 36864 * b.val
  | pExchange => 204800
  | rowMax => 221184
  | tokenValid => 221696
  | tmaCoord => 221728
  | tmemWord => 222752
  | mbars => 222768

/-- The number of bytes. -/
@[expose]
def size : Region → Nat
  | dequant _ => 65536
  | raw _ => 36864
  | pExchange => 16384
  | rowMax => 512
  | tokenValid => 32
  | tmaCoord => 1024
  | tmemWord => 16
  | mbars => 184

/-- The byte offset `off` lies in the region. -/
@[expose]
def Mem (r : Region) (off : Nat) : Prop := r.lo ≤ off ∧ off < r.lo + r.size

/-- The end of the mapped workspace: the last mbarrier's word ends here. -/
@[expose]
def top : Nat := 222952

/-- All regions, in the order of their offsets. -/
@[expose]
def all : List Region :=
  [dequant 0, dequant 1, raw 0, raw 1, pExchange, rowMax, tokenValid, tmaCoord, tmemWord, mbars]

theorem mem_all (r : Region) : r ∈ all := by
  cases r
  all_goals first
    | decide
    | (rename_i b; revert b; decide)

/-- Every region fits the dynamic shared size. -/
theorem fits (r : Region) : r.lo + r.size ≤ sharedBytes := by
  have h : ∀ r ∈ all, r.lo + r.size ≤ sharedBytes := by decide
  exact h r (mem_all r)

end Region

/-- **The region of a byte offset** of the mapped workspace. -/
@[expose]
def regionOf (off : Nat) : Region :=
  if off < 65536 then .dequant 0
  else if off < 131072 then .dequant 1
  else if off < 167936 then .raw 0
  else if off < 204800 then .raw 1
  else if off < 221184 then .pExchange
  else if off < 221696 then .rowMax
  else if off < 221728 then .tokenValid
  else if off < 222752 then .tmaCoord
  else if off < 222768 then .tmemWord
  else .mbars

/-- **Cover**: every byte offset below `top` lies in the region `regionOf` names. -/
theorem regionOf_cover {off : Nat} (h : off < Region.top) : (regionOf off).Mem off := by
  unfold regionOf Region.Mem Region.top at *
  repeat' split
  all_goals simp only [Region.lo, Region.size, Fin.val_zero, Fin.val_one]
  all_goals omega

namespace Region

/-- **The regions are pairwise disjoint.** -/
theorem disjoint {r r' : Region} {off : Nat} (h : r.Mem off) (h' : r'.Mem off) : r = r' := by
  have hall : ∀ r ∈ all, ∀ r' ∈ all, r ≠ r' →
      r.lo + r.size ≤ r'.lo ∨ r'.lo + r'.size ≤ r.lo := by decide
  by_contra hne
  rcases hall r (mem_all r) r' (mem_all r') hne with hl | hl
  · exact absurd (Nat.lt_of_lt_of_le h.2 hl) (Nat.not_lt.mpr h'.1)
  · exact absurd (Nat.lt_of_lt_of_le h'.2 hl) (Nat.not_lt.mpr h.1)

/-- Every region ends by `top`. -/
theorem le_top (r : Region) : r.lo + r.size ≤ top := by
  have h : ∀ r ∈ all, r.lo + r.size ≤ top := by decide
  exact h r (mem_all r)

end Region

/-- **The LSE output's bytes**: a global access inside `[lseBase, lseBase + lseBytes P)`. -/
@[expose]
def LseIn (P : Params) (a : Acc) : Prop :=
  a.loc.space = .global ∧ P.lseBase ≤ a.loc.addr ∧ a.loc.addr + a.size ≤ P.lseBase + lseBytes P

/-- The shared location of byte `off` of the workspace in CTA `cta`. -/
@[expose]
def wsLoc (L : Launch) (cta off : Nat) : Loc := ⟨.shared, cta, L.sharedBase + off⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

section
public section

/-! # The memory classification rows: vocabulary

The words the rows of `Iface/MemRows.lean` are written in. A row has the form "every
memory event of a lane of the role at a role pc is one of: …", each alternative an event kind
with the access's location described by the regions of `Iface/MemRows.lean`:

* `MemEvent e`: `e` touches memory (a read, a non-coherent read, a write or a read-modify-write);
* `SharedIn L cta r a`: access `a` lies, all its bytes, in region `r` of CTA `cta`'s workspace;
* `LocIn L cta r l`: byte `l` lies in region `r` of CTA `cta`'s workspace;
* `wsAcc L cta off n a`: access `a` is the `n` bytes at offset `off` of CTA `cta`'s workspace
  (an exact address, for rows whose addresses are fixed by the code). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

namespace MemRow

/-- The event touches memory. -/
@[expose]
def MemEvent (e : Event) : Prop :=
  (∃ a bs, e.kind = .rd a bs) ∨ (∃ a bs, e.kind = .nc a bs) ∨ (∃ a bs, e.kind = .wr a bs) ∨
    ∃ a o n, e.kind = .rmw a o n

/-- Access `a` lies in region `r` of CTA `cta`'s shared workspace. -/
@[expose]
def SharedIn (L : Launch) (cta : Nat) (r : Region) (a : Acc) : Prop :=
  a.loc.space = .shared ∧ a.loc.cta = cta ∧ L.sharedBase + r.lo ≤ a.loc.addr ∧
    a.loc.addr + a.size ≤ L.sharedBase + r.lo + r.size

/-- Byte `l` lies in region `r` of CTA `cta`'s shared workspace (an asynchronous footprint's
byte). -/
@[expose]
def LocIn (L : Launch) (cta : Nat) (r : Region) (l : Loc) : Prop :=
  l.space = .shared ∧ l.cta = cta ∧ L.sharedBase + r.lo ≤ l.addr ∧
    l.addr < L.sharedBase + r.lo + r.size

/-- Access `a` is the `n` bytes at offset `off` of CTA `cta`'s shared workspace. -/
@[expose]
def WsAcc (L : Launch) (cta off n : Nat) (a : Acc) : Prop := a.loc = wsLoc L cta off ∧ a.size = n

/-- An exact access of a region is in it. -/
theorem wsAcc_in {L : Launch} {cta off n : Nat} {r : Region} {a : Acc} (h : WsAcc L cta off n a)
    (hlo : r.lo ≤ off) (hhi : off + n ≤ r.lo + r.size) : SharedIn L cta r a := by
  obtain ⟨hl, rfl⟩ := h
  refine ⟨by rw [hl]; rfl, by rw [hl]; rfl, ?_, ?_⟩ <;> rw [hl] <;> dsimp only [wsLoc] <;> omega

end MemRow

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- iface: MemRow.Dequant producer=D status=row-proved domain=consistent
public section

/-! # Warpgroup 2: memory classification row

Every memory event of a lane of warpgroup 2 (warps 8–11) at a pc of its code (2606–3610) is one
of (`MemRow.Dequant`, proved by `memRow_dequant`, `Dequant/Export/Mem.lean`):

* a non-coherent global read (the two length reads, pcs 2620 and 2630);
* a shared read lying in a raw buffer `raw b` of the lane's CTA (the scale vectors and the raw
  words of the lane's four rows of the slot's block);
* a 16-byte shared write at exactly `dequant b`'s chunk `dqChunk i r s` (`i` the lane's index in
  its warpgroup, `r` the row, `s` the step): the 32 chunks of a lane and the chunks of different
  lanes are pairwise disjoint (`dqChunk_inj`, `dqChunk_al`), and all lie in `dequant b`
  (`dqChunk_lt`).

**What the row does not say** (the control machine does not give it): the read's slot `b` is not
related to the write's (both are the block's slot `j % 2`; the row quantifies `b` per event); the
length reads' addresses (the parameter pointers plus `4 · ctaid.y`) are not stated; and no value:
the bytes read and written are havocked by the control machine (the data registers are not
tracked), so the written chunk's relation to the words read needs the data thread machine. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace MemRow

/-- Lane `i`'s 16-byte column in a dequantized tile (`%r58`): row group `i / 8`, swizzled by the
lane's index `i % 8` within its group. -/
@[expose]
def dqCol (i : Nat) : Nat := i / 8 % 8 * 128 + i / 64 % 2 * 1024 + (i / 8 % 8 ^^^ i % 8) * 16

/-- Chunk `s` of row `r` of lane `i`, from the tile's first byte (`chunkW`). -/
@[expose]
def dqChunk (i r s : Nat) : Nat := dqCol i + 2048 * r + 8192 * s

/-- The columns of the 128 lanes are distinct, 16-aligned and below 2048. -/
theorem dqCol_table :
    ∀ i < 128, dqCol i % 16 = 0 ∧ dqCol i < 2048 ∧ ∀ i' < 128, dqCol i = dqCol i' → i = i' := by
  decide +kernel

theorem dqChunk_al {i r s : Nat} (hi : i < 128) : dqChunk i r s % 16 = 0 := by
  have := (dqCol_table i hi).1
  unfold dqChunk
  omega

theorem dqChunk_lt {i r s : Nat} (hi : i < 128) (hr : r < 4) (hs : s < 8) :
    dqChunk i r s + 16 ≤ 65536 := by
  have := (dqCol_table i hi).1
  have := (dqCol_table i hi).2.1
  unfold dqChunk
  omega

/-- **The chunks of a warpgroup are pairwise distinct** (so, 16-aligned, disjoint). -/
theorem dqChunk_inj {i i' r r' s s' : Nat} (hi : i < 128) (hi' : i' < 128) (hr : r < 4)
    (hr' : r' < 4) (h : dqChunk i r s = dqChunk i' r' s') : i = i' ∧ r = r' ∧ s = s' := by
  obtain ⟨-, h1, h2⟩ := dqCol_table i hi
  have h1' := (dqCol_table i' hi').2.1
  unfold dqChunk at h
  have hc : dqCol i = dqCol i' := by omega
  exact ⟨h2 i' hi' hc, by omega, by omega⟩

end MemRow

/-- **Row `MemRow.Dequant`**: a memory event of a lane of warpgroup 2 at a pc of its code is a
non-coherent read, a shared read in a raw buffer of its CTA, or a 16-byte write of one of its
chunks in a dequantized tile of its CTA. -/
@[expose]
def MemRow.Dequant (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → DequantAt L g e.pc →
    MemRow.MemEvent e →
    (∃ a bs, e.kind = .nc a bs) ∨
    (∃ (a : Acc) (bs : List (Option Byte)) (b : Fin 2), e.kind = .rd a bs ∧
      MemRow.SharedIn L (g / L.block) (.raw b) a) ∨
    ∃ (a : Acc) (bs : List Byte) (b : Fin 2) (r : Fin 4) (s : Fin 8), e.kind = .wr a bs ∧
      MemRow.WsAcc L (g / L.block) ((Region.dequant b).lo + MemRow.dqChunk (g % 128) r s) 16 a

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MemRow.Index producer=C status=row-proved domain=consistent ahead=1
public section

/-! # The index warp: memory classification row

The index warp's code (pcs 2332–2586) makes the length and index reads (non-coherent global
reads) and, per block, the stores of the lane's coordinate pair (4 bytes at
`221728 + 256 s + 8 (t % 32) + 4 j` of the lane's CTA's workspace, element `j < 2`, for the
block's slot `s < 4` and the lane's thread index `t`) and of the quad's validity byte (1 byte at
`221696 + 8 s + (t % 32) / 4`): `MemRow.Index` (`IxWr`), proved by `memRow_index`
(`Index/Export/Mem.lean`). So every write lies in `tmaCoord` or `tokenValid` (`ixWr_in`) and
ends below the mbarriers (`ixWr_below`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace MemRow

/-- **The index warp's write places**: lane `g`'s coordinate pair element `j` or validity byte
in slot `s` of its CTA. -/
@[expose]
def IxWr (L : Launch) (g : Nat) (a : Acc) : Prop :=
  (∃ s < 4, ∃ j < 2, WsAcc L (g / L.block)
    (221728 + 256 * s + 8 * ((L.tidOf g).x % 32) + 4 * j) 4 a) ∨
  ∃ s < 4, WsAcc L (g / L.block) (221696 + 8 * s + (L.tidOf g).x % 32 / 4) 1 a

/-- **An index write lies in `tmaCoord` or `tokenValid`** of the lane's CTA. -/
theorem ixWr_in {L : Launch} {g : Nat} {a : Acc} (h : IxWr L g a) :
    SharedIn L (g / L.block) .tmaCoord a ∨ SharedIn L (g / L.block) .tokenValid a := by
  rcases h with ⟨s, hs, j, hj, h⟩ | ⟨s, hs, h⟩
  · exact .inl (wsAcc_in h (by simp only [Region.lo]; omega)
      (by simp only [Region.lo, Region.size]; omega))
  · exact .inr (wsAcc_in h (by simp only [Region.lo]; omega)
      (by simp only [Region.lo, Region.size]; omega))

/-- **No index write reaches the mbarriers.** -/
theorem ixWr_below {L : Launch} {g : Nat} {a : Acc} (h : IxWr L g a) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo := by
  rcases ixWr_in h with ⟨hs, hc, hlo, hhi⟩ | ⟨hs, hc, hlo, hhi⟩ <;>
    refine ⟨hs, hc, by omega, ?_⟩ <;>
    simp only [Region.lo, Region.size] at hhi ⊢ <;> omega

end MemRow

/-- **Row `MemRow.Index`**: a memory event of the index warp is a non-coherent read, or a shared
write at the lane's pair or validity places (`IxWr`). -/
@[expose]
def MemRow.Index (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → IndexAt L g e.pc →
    MemRow.MemEvent e → (∃ a bs, e.kind = .nc a bs) ∨
    ∃ (a : Acc) (bs : List Byte), e.kind = .wr a bs ∧ MemRow.IxWr L g a

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MemRow.Mma producer=C status=row-proved domain=consistent ahead=1
-- iface: MemRow.MmaFoot producer=C status=row-proved domain=consistent
-- iface: MemRow.MmaLoad producer=C status=row-proved domain=consistent
public section

/-! # The MMA warp: memory classification row

The MMA warp's code (pcs 1850–2161) makes no shared access of its own (its operands are read by
the `tcgen05` instructions, which are no memory events here); its memory events are the two
length reads, non-coherent global reads (`Mma/Ev.lean`): `MemRow.Mma`, proved by `memRow_mma`
(`Mma/Export/Mem.lean`). The reads' addresses are not stated.

Its `tcgen05` operations read shared memory asynchronously (`Execution.MmaFootprint`): every
operand byte of an MMA and every source byte of a copy lies in the issuing CTA's dequantized
tile of a stage (the K/V operands, and the query tile in stage 0's bytes) or in the P tile
(`MemRow.MmaFoot`, proved by `memRow_mmaFoot`). Its eight tensor loads of the query write the
query tile, stage 0's dequantized bytes (`MemRow.MmaLoad`, proved by `memRow_mmaLoad`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

/-- **Row `MemRow.Mma`**: a memory event of the MMA warp is a non-coherent read. -/
@[expose]
def MemRow.Mma (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → MmaAt L g e.pc →
    MemRow.MemEvent e → ∃ a bs, e.kind = .nc a bs

/-- **Row `MemRow.MmaFoot`**: a shared byte an MMA or copy of the MMA warp reads lies in a
dequantized tile or the P tile of the issuing CTA. -/
@[expose]
def MemRow.MmaFoot (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → MmaAt L g e.pc →
    ∀ {isB : Bool} {idx : Nat} {l : Loc}, X.MmaFootprint (g, k) isB idx l →
      (∃ b, MemRow.LocIn L (g / L.block) (.dequant b) l) ∨
        MemRow.LocIn L (g / L.block) .pExchange l

/-- **Row `MemRow.MmaLoad`**: a tensor load of the MMA warp reads through the query map
(`Pre.mapQBind`), and a shared byte it writes lies in the issuing CTA's stage-0 dequantized tile
(the query tile). -/
@[expose]
def MemRow.MmaLoad (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → MmaAt L g e.pc →
    ∀ {a : Nat} {s : TensorCopy.Spec}, e.kind = .tensorIssue a s →
      (⟨s.outer, s.descriptor⟩ : Σ n, TensorDescriptor.Descriptor n) =
        ⟨3, mapQ P.qBase 512 32768 (P.s_q * 32768) P.s_q P.b .zero P.qClass⟩ ∧
      ∀ {x y b : Nat} {l : Loc}, TensorCopy.writeLoc s x y b = some l →
        MemRow.LocIn L (g / L.block) (.dequant 0) l

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MemRow.Startup producer=C status=row-proved domain=consistent ahead=1
public section

/-! # The startup: memory classification row

The startup's code (pcs 0–102) has two memory instructions (`Startup/Shape.lean`, from Core's
templates): `tcgen05.alloc`'s second step, lane 0's store of the allocated column to the four
bytes of the shared word `Region.tmemWord` (pc 91), and the read-back of that word (pc 92); both
only in warp 0 (`MemRow.Startup`, proved by `memRow_startup`, `Startup/Export/Mem.lean`).

Both name the same word: the read-back's address is the shared variable's byte `222752`
(`ld.shared [sym + 222752]`, no register). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

/-- **Row `MemRow.Startup`**: a memory event of the startup is warp 0's store of four bytes at
`Region.tmemWord`, or warp 0's read of the same four bytes at pc 92. -/
@[expose]
def MemRow.Startup (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → StartupAt e.pc →
    MemRow.MemEvent e → warp L g = 0 ∧
    ((∃ (a : Acc) (bs : List Byte), e.kind = .wr a bs ∧
        MemRow.WsAcc L (g / L.block) Region.tmemWord.lo 4 a) ∨
      (e.pc = 92 ∧ ∃ a bs, e.kind = .rd a bs ∧
        MemRow.WsAcc L (g / L.block) Region.tmemWord.lo 4 a))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MemRow.Tma producer=C status=row-proved domain=consistent ahead=1
public section

/-! # The TMA warp: memory classification row

The TMA warp's code (pcs 2162–2331) makes the two length reads (non-coherent global reads) and,
per block, the reads of the four coordinate words of each of the 16 quadruples of its slot
(`coord0`–`coord3`, shared `b32` reads): element `j < 4` of quadruple `q < 16` of slot `s < 4` is
the 4 bytes at `221728 + 256 s + 16 q + 4 j` of the lane's CTA's workspace (`TmaRd`), in
`tmaCoord` (`tmaRd_in`), below the mbarriers (`tmaRd_below`). Its gathers are tensor issues, no
memory events (`Tma/Ev.lean`): `MemRow.Tma`, proved by `memRow_tma` (`Tma/Export/Mem.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace MemRow

/-- **The TMA warp's read places**: element `j` of coordinate quadruple `q` of slot `s` of the
lane's CTA. -/
@[expose]
def TmaRd (L : Launch) (g : Nat) (a : Acc) : Prop :=
  ∃ s < 4, ∃ q < 16, ∃ j < 4, WsAcc L (g / L.block) (221728 + 256 * s + 16 * q + 4 * j) 4 a

/-- **A coordinate read lies in `tmaCoord`** of the lane's CTA. -/
theorem tmaRd_in {L : Launch} {g : Nat} {a : Acc} (h : TmaRd L g a) :
    SharedIn L (g / L.block) .tmaCoord a := by
  obtain ⟨s, hs, q, hq, j, hj, h⟩ := h
  exact wsAcc_in h (by simp only [Region.lo]; omega) (by simp only [Region.lo, Region.size]; omega)

/-- **No coordinate read reaches the mbarriers.** -/
theorem tmaRd_below {L : Launch} {g : Nat} {a : Acc} (h : TmaRd L g a) :
    a.loc.space = .shared ∧ a.loc.cta = g / L.block ∧ L.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo := by
  obtain ⟨hs, hc, hlo, hhi⟩ := tmaRd_in h
  refine ⟨hs, hc, by omega, ?_⟩
  simp only [Region.lo, Region.size] at hhi ⊢
  omega

end MemRow

/-- **Row `MemRow.Tma`**: a memory event of the TMA warp is a non-coherent read or a read of a
coordinate word (`TmaRd`). -/
@[expose]
def MemRow.Tma (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → TmaAt L g e.pc →
    MemRow.MemEvent e → (∃ a bs, e.kind = .nc a bs) ∨
      ∃ a bs, e.kind = .rd a bs ∧ MemRow.TmaRd L g a

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MemRow.Wg0 producer=W1 status=row-proved domain=consistent
public section

/-! # Warpgroup 0: memory classification row

Warpgroup 0's code (pcs 103–1841) makes non-coherent reads (the sink and the two lengths),
shared reads (the valid mask, the P exchange, the row sums), shared writes (the P tile stores,
the row-sum exchange, the output staging stores) and the LSE's global write (`Wg0/Ev.lean`), and
no read-modify-write: `MemRow.Wg0`, proved by `memRow_wg0` (`Wg0/Export/Mem.lean`).

## Inventory of the access sites (read from the PTX)

Notation: `S` the dynamic shared base, `t` the thread's index in the warpgroup (`%r5`, below 128),
`w = t / 32` the warp (`%r7`), `l = t % 32` the lane (`%r8`), `vs` the valid-mask slot (below 4),
`el` the element of a vector access. Offsets are bytes from `S`; regions are `Iface/MemRows.lean`'s.

Each entry: site, pc, kind and bytes, region, address as the code computes it.

* `sink` (156), `.nc` 4 B global: `sinkBase + 4 (t % 64)` (`%rd149`, pcs 150–155);
* `lenA` (168), `lenB` (181), `.nc` 4 B global: `topkLenBase + 4 ctaid.y`,
  `extraTopkLenBase + 4 ctaid.y` (`%rd151`, `%rd153`);
* `vm` (289), shared read 4 B, `tokenValid`: `221696 + 8 vs + 4 [w > 1]` (`%r543`);
* `pst k` (403 + 10 k), shared write 16 B (`b128`), `pExchange`:
  `204800 + 4096 (w ^^^ 2) + 16 l + 512 k` (`%r530 + k`: the other warp pair's quadrant);
* `pld k` (477 + 5 k), shared read 2 × 8 B (`v2.b64`), `pExchange`:
  `204800 + 4096 w + 16 l + 512 k + 8 el` (`%r17` plus the offset);
* `mst` (566) and `est` (1155), shared write 4 B, `rowMax`: `221184 + 4 t` (`%r13`);
* `mld` (572) and `eld` (1157), shared read 4 B, `rowMax`: `221184 + (4 t ^^^ 256)` (`%r14`,
  the other warp pair's row);
* `ost k` (704 + k), shared write 4 × 4 B (`v4.b32`), `pExchange` (the P tile, its first 8192
  bytes): `204800 + 4096 (w / 2) + 512 (w % 2) + 16 l + 1024 k + 4 el` (`%r16`);
* `lse` (1178), global write 4 B: `lseBase + 4 (s_q · 64 · ctaid.y + 64 · ctaid.x + t)`
  (`%rd585`);
* `ost2 c k` (`ost2Base c + k`), generic write to shared 4 × 4 B (`v4.b32`), `dequant 1` (the
  `qo` member's output staging): `65536 + 16384 (t / 64) + 128 (t % 64) + 16 (k ^^^ t % 8) +
  [0, 8192, 32768, 40960][c] + 4 el` (`%rd3 + k`: `cvta.shared` at 110, the swizzle 114–145);
* `otma c` (1358, 1516, 1673, 1831), tensor store reading 8192 B of shared, `dequant 1`:
  `65536 + 16384 w + [0, 8192, 32768, 40960][c]` (`%r25`; warps 0 and 1, the elected lane).

The rescale arm's loads and stores (`rld`, `rst`) and the score and output loads (`sld`, `old`)
are Tensor Memory accesses, not memory events. The mbarrier sites name objects in `mbars`
(`arrL` 222768, `wv`/`arrV` 222840/222872 + 8 vs, `wq`/`arrS`/`wsv` 222904/222920/222936 + 8 sl).
The two P writers of the `pExchange` bytes: `pst` writes the other warp pair's quadrant
(`w ^^^ 2`), `ost` the P tile `[204800, 212992)`, which overlaps quadrants 0 and 1; the protocol
orders them by the named barriers.

## The row

`MemRow.Wg0`: every memory event of a lane of warpgroup 0 at a pc of its code is a non-coherent
read (`sink`, `lenA`, `lenB`), a shared read at its exact place (`MemRow.Wg0Rd`: `vm`, `pld`,
`mld`, `eld`), a shared write at its exact place (`MemRow.Wg0Wr`: `pst`, `mst`, `est`, `ost`),
the LSE's global write at its word (`MemRow.Wg0Lse`; inside the LSE output for `t < 64`,
`wg0Lse_in`), or a staging store at its swizzled place (`MemRow.Wg0Stage`: in `dequant 1`,
`wg0Stage_in`; inside its chunk's TMA source box, `wg0Stage_box`; pairwise disjoint,
`wg0Ost2_inj`). The exact places lie in `tokenValid`, `pExchange` and
`rowMax`, below the mbarriers (`wg0Rd_in`, `wg0Wr_in`, `wg0Rd_below`, `wg0Wr_below`).

**What the row does not say**: the tensor stores' sources (`wg0_tensorStore_src`), the `.nc`
reads' addresses; that the LSE store's lane has `t < 64`; no value. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace MemRow

/-- The shared reads of warpgroup 0's lane `g` at pc `pc`, by site family (`t` the thread's index,
`w = t / 32` its warp, `t % 32` its lane): the valid-mask word of a slot `v`, the peer read `k`'s
element `el`, the other warp pair's row. -/
@[expose]
def Wg0Rd (L : Launch) (g pc : Nat) (a : Acc) : Prop :=
  (pc = 289 ∧ ∃ v < 4, WsAcc L (g / L.block)
    (221696 + 8 * v + 4 * ((L.tidOf g).x / 32 / 2)) 4 a) ∨
  (∃ k < 8, ∃ el < 2, pc = 477 + 5 * k ∧ WsAcc L (g / L.block)
    (204800 + 4096 * ((L.tidOf g).x / 32) + 16 * ((L.tidOf g).x % 32) + 512 * k + 8 * el) 8 a) ∨
  ((pc = 572 ∨ pc = 1157) ∧ WsAcc L (g / L.block) (221184 + (4 * (L.tidOf g).x ^^^ 256)) 4 a)

/-- The shared writes of warpgroup 0's lane `g` at pc `pc`, by site family: the peer store `k`
(the other warp pair's quadrant), the row maximum or sum, the P store `k`'s element `el`. -/
@[expose]
def Wg0Wr (L : Launch) (g pc : Nat) (a : Acc) : Prop :=
  (∃ k < 8, pc = 403 + 10 * k ∧ WsAcc L (g / L.block)
    (204800 + 4096 * ((L.tidOf g).x / 32 ^^^ 2) + 16 * ((L.tidOf g).x % 32) + 512 * k) 16 a) ∨
  ((pc = 566 ∨ pc = 1155) ∧ WsAcc L (g / L.block) (221184 + 4 * (L.tidOf g).x) 4 a) ∨
  (∃ k < 4, ∃ el < 4, pc = 704 + k ∧ WsAcc L (g / L.block)
    (204800 + 4096 * ((L.tidOf g).x / 32 / 2) + 512 * ((L.tidOf g).x / 32 % 2) +
      16 * ((L.tidOf g).x % 32) + 1024 * k + 4 * el) 4 a)

/-- The offset of output chunk `c`'s 8192-byte staging tile from the warp's (the TMA store's
source, `[0, 8192, 32768, 40960]`). -/
@[expose]
def wg0OutOff (c : Nat) : Nat := [0, 8192, 32768, 40960].getD c 0

/-- The staging stores of lane `g` at pc `pc`: chunk `c`'s store `k`, element `el`, at its row
of the warp quadrant `t / 64` (`t` the thread's index), its 16-byte chunk swizzled by the row's
three low bits (SW128). -/
@[expose]
def Wg0Stage (L : Launch) (g pc : Nat) (a : Acc) : Prop :=
  ∃ c < 4, ∃ k < 8, ∃ el < 4, pc = [1331, 1491, 1649, 1806].getD c 0 + k ∧
    WsAcc L (g / L.block) (65536 + 16384 * ((L.tidOf g).x / 64) + 128 * ((L.tidOf g).x % 64) +
      16 * (k ^^^ (L.tidOf g).x % 8) + wg0OutOff c + 4 * el) 4 a

/-- The LSE's global write of lane `g` (pc 1178): the 4-byte word of row
`64 (s_q ctaid.y + ctaid.x) + t` of the LSE output, as the 64-bit address word wraps it. -/
@[expose]
def Wg0Lse (P : Params) (L : Launch) (g pc : Nat) (a : Acc) : Prop :=
  pc = 1178 ∧ a.loc = ⟨.global, 0, (P.lseBase + 4 * (((L.ctaidOf (g / L.block)).y % 2 ^ 32 *
    P.s_q + (L.ctaidOf (g / L.block)).x % 2 ^ 32) * 64 + (L.tidOf g).x % 128)) % 2 ^ 64⟩ ∧
    a.size = 4

/-- A thread of the warpgroup has an index below 128. -/
theorem wg0_tid {L : Launch} {g : Nat} (h : warp L g < 4) : (L.tidOf g).x < 128 := by
  unfold warp at h
  omega

/-- **A read's place lies in its region**: `tokenValid`, `pExchange` or `rowMax`. -/
theorem wg0Rd_in {L : Launch} {g pc : Nat} {a : Acc} (hw : warp L g < 4) (h : Wg0Rd L g pc a) :
    SharedIn L (g / L.block) .tokenValid a ∨ SharedIn L (g / L.block) .pExchange a ∨
      SharedIn L (g / L.block) .rowMax a := by
  have ht := wg0_tid hw
  rcases h with ⟨-, v, hv, h⟩ | ⟨k, hk, el, hel, -, h⟩ | ⟨-, h⟩
  · exact .inl (wsAcc_in h (by simp only [Region.lo]; omega)
      (by simp only [Region.lo, Region.size]; omega))
  · exact .inr (.inl (wsAcc_in h (by simp only [Region.lo]; omega)
      (by simp only [Region.lo, Region.size]; omega)))
  · have hx : 4 * (L.tidOf g).x ^^^ 256 < 512 :=
      Nat.xor_lt_two_pow (n := 9) (by omega) (by omega)
    have h4 : (4 * (L.tidOf g).x ^^^ 256) % 2 ^ 2 = 0 := by
      rw [Nat.xor_mod_two_pow]
      simp only [Nat.reducePow, Nat.reduceMod, Nat.mul_mod_right, Nat.xor_self]
    exact .inr (.inr (wsAcc_in h (by simp only [Region.lo]; omega)
      (by simp only [Region.lo, Region.size]; omega)))

/-- **A write's place lies in its region**: `pExchange` or `rowMax`. -/
theorem wg0Wr_in {L : Launch} {g pc : Nat} {a : Acc} (hw : warp L g < 4) (h : Wg0Wr L g pc a) :
    SharedIn L (g / L.block) .pExchange a ∨ SharedIn L (g / L.block) .rowMax a := by
  have ht := wg0_tid hw
  rcases h with ⟨k, hk, -, h⟩ | ⟨-, h⟩ | ⟨k, hk, el, hel, -, h⟩
  · have hx : (L.tidOf g).x / 32 ^^^ 2 < 4 := Nat.xor_lt_two_pow (n := 2) (by omega) (by omega)
    exact .inl (wsAcc_in h (by simp only [Region.lo]; omega)
      (by simp only [Region.lo, Region.size]; omega))
  · exact .inr (wsAcc_in h (by simp only [Region.lo]; omega)
      (by simp only [Region.lo, Region.size]; omega))
  · exact .inl (wsAcc_in h (by simp only [Region.lo]; omega)
      (by simp only [Region.lo, Region.size]; omega))

/-- A place in `tokenValid`, `pExchange` or `rowMax` ends below the mbarriers. -/
theorem sharedIn_below {L : Launch} {c : Nat} {r : Region} {a : Acc} (h : SharedIn L c r a)
    (hr : r = .tokenValid ∨ r = .pExchange ∨ r = .rowMax) :
    a.loc.space = .shared ∧ a.loc.cta = c ∧ L.sharedBase ≤ a.loc.addr ∧
      a.loc.addr + a.size ≤ L.sharedBase + Region.mbars.lo := by
  obtain ⟨hs, hc, hlo, hhi⟩ := h
  refine ⟨hs, hc, by omega, ?_⟩
  rcases hr with rfl | rfl | rfl <;> simp only [Region.lo, Region.size] at hhi ⊢ <;> omega

/-- **The peer stores of a warpgroup are pairwise disjoint**: two threads' 16-byte stores `k`, `k'`
at the same place are the same thread's same store (so, 16-aligned, distinct places are
disjoint). -/
theorem wg0Pst_inj {t t' k k' : Nat} (ht : t < 128) (ht' : t' < 128) (hk : k < 8) (hk' : k' < 8)
    (h : 4096 * (t / 32 ^^^ 2) + 16 * (t % 32) + 512 * k =
      4096 * (t' / 32 ^^^ 2) + 16 * (t' % 32) + 512 * k') : t = t' ∧ k = k' := by
  have hw : ∀ u < 128, u / 32 ^^^ 2 = [2, 3, 0, 1].getD (u / 32) 0 := by
    intro u hu
    rcases (by omega : u / 32 = 0 ∨ u / 32 = 1 ∨ u / 32 = 2 ∨ u / 32 = 3) with e | e | e | e <;>
      simp [e]
  rw [hw t ht, hw t' ht'] at h
  rcases (by omega : t / 32 = 0 ∨ t / 32 = 1 ∨ t / 32 = 2 ∨ t / 32 = 3) with e | e | e | e <;>
  rcases (by omega : t' / 32 = 0 ∨ t' / 32 = 1 ∨ t' / 32 = 2 ∨ t' / 32 = 3) with
    e' | e' | e' | e' <;>
  simp only [e, e', List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at h <;> omega

/-- **The P stores of a warpgroup are pairwise disjoint**: two threads' 4-byte elements at the same
place are the same thread's same store and element. -/
theorem wg0Ost_inj {t t' k k' el el' : Nat} (ht : t < 128) (ht' : t' < 128) (hk : k < 4)
    (hk' : k' < 4) (he : el < 4) (he' : el' < 4)
    (h : 4096 * (t / 32 / 2) + 512 * (t / 32 % 2) + 16 * (t % 32) + 1024 * k + 4 * el =
      4096 * (t' / 32 / 2) + 512 * (t' / 32 % 2) + 16 * (t' % 32) + 1024 * k' + 4 * el') :
    t = t' ∧ k = k' ∧ el = el' := by
  omega

/-- **The LSE store lies in the LSE output** for a lane of the first two warps (the code stores
the LSE only there, `t < 64`) of a CTA of the `(s_q, b)` grid. -/
theorem wg0Lse_in {P : Params} {L : Launch} {g pc : Nat} {a : Acc}
    (hr : P.lseBase + lseBytes P ≤ 2 ^ 64) (hy : (L.ctaidOf (g / L.block)).y % 2 ^ 32 < P.b)
    (hx : (L.ctaidOf (g / L.block)).x % 2 ^ 32 < P.s_q) (ht : (L.tidOf g).x % 128 < 64)
    (h : Wg0Lse P L g pc a) : LseIn P a := by
  obtain ⟨-, hl, hs⟩ := h
  generalize (L.ctaidOf (g / L.block)).y % 2 ^ 32 = y at hy hl
  generalize (L.ctaidOf (g / L.block)).x % 2 ^ 32 = x at hx hl
  generalize (L.tidOf g).x % 128 = t at ht hl
  have hrow : (y * P.s_q + x) * 64 + t + 1 ≤ P.b * P.s_q * 64 := by
    have : y * P.s_q + x + 1 ≤ P.b * P.s_q := by
      calc y * P.s_q + x + 1 ≤ y * P.s_q + P.s_q := by omega
        _ = (y + 1) * P.s_q := by ring
        _ ≤ P.b * P.s_q := Nat.mul_le_mul_right _ hy
    nlinarith
  unfold lseBytes at hr
  have hlt : P.lseBase + 4 * ((y * P.s_q + x) * 64 + t) < 2 ^ 64 := by nlinarith
  rw [Nat.mod_eq_of_lt hlt] at hl
  refine ⟨by rw [hl], by rw [hl]; dsimp only; omega, ?_⟩
  rw [hl, hs]
  dsimp only
  unfold lseBytes
  nlinarith

/-- The swizzled chunk index is below 8. -/
theorem swz_lt {k t : Nat} (hk : k < 8) : k ^^^ t % 8 < 8 :=
  Nat.xor_lt_two_pow (n := 3) hk (Nat.mod_lt _ (by decide))

/-- **A staging store lies in `dequant 1`** (the `qo` member's output staging). -/
theorem wg0Stage_in {L : Launch} {g pc : Nat} {a : Acc} (hw : warp L g < 4)
    (h : Wg0Stage L g pc a) : SharedIn L (g / L.block) (.dequant 1) a := by
  have ht := wg0_tid hw
  obtain ⟨c, hc, k, hk, el, hel, -, h⟩ := h
  have hx := swz_lt (t := (L.tidOf g).x) hk
  have ho : wg0OutOff c ≤ 40960 := by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> decide
  exact wsAcc_in h (by simp only [Region.lo]; omega)
    (by simp only [Region.lo, Region.size]; omega)

/-- **The staging stores of a warpgroup are pairwise disjoint**: two threads' 4-byte elements at
the same place are the same thread's same chunk, store and element. -/
theorem wg0Ost2_inj {t t' c c' k k' el el' : Nat} (ht : t < 128) (ht' : t' < 128) (hc : c < 4)
    (hc' : c' < 4) (hk : k < 8) (hk' : k' < 8) (he : el < 4) (he' : el' < 4)
    (h : 16384 * (t / 64) + 128 * (t % 64) + 16 * (k ^^^ t % 8) + wg0OutOff c + 4 * el =
      16384 * (t' / 64) + 128 * (t' % 64) + 16 * (k' ^^^ t' % 8) + wg0OutOff c' + 4 * el') :
    t = t' ∧ c = c' ∧ k = k' ∧ el = el' := by
  have hx := swz_lt (t := t) hk
  have hx' := swz_lt (t := t') hk'
  have hcc : c = c' := by
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3) with rfl | rfl | rfl | rfl <;>
    simp only [wg0OutOff, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at h <;> omega
  subst hcc
  have htt : t = t' := by omega
  subst htt
  have hkk : k ^^^ t % 8 = k' ^^^ t % 8 := by omega
  have key : ∀ a < 8, ∀ b < 8, ∀ h < 8, a ^^^ h = b ^^^ h → a = b := by decide
  exact ⟨rfl, rfl, key k hk k' hk' (t % 8) (Nat.mod_lt _ (by decide)) hkk, by omega⟩

end MemRow

/-- **Row `MemRow.Wg0`**: a memory event of warpgroup 0 is a non-coherent read, a shared read or
write at its exact place, the LSE's global write at its word or a staging store at its swizzled
place; never a read-modify-write. -/
@[expose]
def MemRow.Wg0 (P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → Wg0At L g e.pc →
    MemRow.MemEvent e → (∃ a bs, e.kind = .nc a bs) ∨
      (∃ a bs, e.kind = .rd a bs ∧ MemRow.Wg0Rd L g e.pc a) ∨
      (∃ a bs, e.kind = .wr a bs ∧ MemRow.Wg0Wr L g e.pc a) ∨
      ∃ a bs, e.kind = .wr a bs ∧ (MemRow.Wg0Lse P L g e.pc a ∨ MemRow.Wg0Stage L g e.pc a)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MemRow.Wg1 producer=C status=row-proved domain=consistent ahead=1
public section

/-! # Warpgroup 1's head and idle code: memory classification row

The head (pcs 1842–1849) makes no memory access; the idle code (pcs 2587–2605) makes the two
length reads, non-coherent global reads of the launch's parameters (`Wg1/Shape.lean`, `IEv`):
`MemRow.Wg1`, proved by `memRow_wg1` (`Wg1/Export/Mem.lean`). The reads' addresses are not stated
(the shape table leaves them unconstrained). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

/-- **Row `MemRow.Wg1`**: a memory event of the head or the idle code is a non-coherent read. -/
@[expose]
def MemRow.Wg1 (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → Wg1At L g e.pc →
    MemRow.MemEvent e → ∃ a bs, e.kind = .nc a bs

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: MemRow.Place producer=C status=row-proved domain=consistent ahead=1
public section

/-! # The memory rows

The per-role rows (`MemRows/<Role>.lean`) and the dispatch's **`MemRow.Place`**: a memory event
of a launched lane is at a pc of one role's range whose lane condition the lane meets (as
`TmemRow.Place`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

/-- **Row `MemRow.Place`**: a memory event of a launched lane is at a pc of a role's code, and
the lane is of that role. -/
@[expose]
def MemRow.Place (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event}, g < L.threads → X.get (g, k) = some e → MemRow.MemEvent e →
    StartupAt e.pc ∨ Wg0At L g e.pc ∨ Wg1At L g e.pc ∨ MmaAt L g e.pc ∨ TmaAt L g e.pc ∨
      IndexAt L g e.pc ∨ DequantAt L g e.pc

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end

end

section

public section

/-! # The startup's read-back of the allocated address reads `0`

The startup (`Startup/Machine.lean`) allocates the CTA's 512 Tensor Memory columns in warp 0
(`tcgen05.alloc`, pc 91), whose second step is lane 0's store of the allocated column to the
shared allocation word; every lane of warp 0 then reads the word back (pc 92) and traps (pc 95)
unless it is `0` (no other warp reaches pc 92). `AllocRead` is that read's value, stated as
bytes ("reads as", lane rules, rule 10): the read of every launched lane at pc 92 reads the bytes
of the 32-bit word `0`.

It is a cross-lane fact: the bytes are those of the store the read reads from (lane 0's store at
pc 91, the allocation's second step, in the same warp), and the column is the allocator's result,
`0` for the CTA's only allocation of all its columns. Proved from `Follow` by `allocRead`
(`Protocol/Shared/AllocRead.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- **Row `AllocRead`**: the read at pc 92 of every launched lane reads the bytes of `b32 0`. -/
@[expose]
def AllocRead (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {a : Acc} {bs : List (Option Byte)}, g < L.threads →
    X.get (g, k) = some ⟨92, .rd a bs⟩ → bs = (PTX.V5.Core.b32 0).toBytes.map some

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
