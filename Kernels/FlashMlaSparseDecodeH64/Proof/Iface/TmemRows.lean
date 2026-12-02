-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
public import Lemmas.Hw.Tmem.PairProtocol
public import Kernels.FlashMlaSparseDecodeH64.Spec

section

section
public section

/-! # The Tensor Memory rows: vocabulary

The words the rows of `Iface/TmemRows.lean` are written in; lanes and pc regions are the
mbarrier rows' (`MbarRow.warp`, `MbarRow.<Role>At`).

* **The row.** `TcRow L X At Ok`: a `tcgen05` event (`.tc c`) of a launched lane `g` at a pc of
  its role (`At g pc`) has the role's form `Ok g e`. Only three roles have `tcgen05` sites: the
  startup (the allocation, pc 91, and the relinquishment, pc 96), warpgroup 0 (loads, stores,
  their waits, fences, the deallocation at pc 1840) and the MMA warp (fences, copies, MMAs,
  commits); the others' rows say `False`.
* **The recorded form.** A row states the event Core RECORDS, read off Core's step templates
  (`Lemmas/Flow/Resource.lean`, `Lemmas/Flow/TmemOperands.lean`, `Lemmas/Flow/TcAddr.lean`)
  through the roles' shape tables, not the operand text: the allocation records
  `.resource .one (some dst) (.alloc 512)`, the relinquishment `.resource .one none .relinquish`
  (`fires_tcRelinquish_some`), the deallocation `.resource .one none (.dealloc a n)` with `a`, `n`
  the values its registers read (`fires_tcDealloc_at`; here the moved constants 0 and 512,
  `dealloc_operands`), a `32x32b` load or store `.ld a vals .s32x32b` / `.st a vals .s32x32b` with
  `a` the column its address register holds.
* **The static check.** `regionOk code lo hi sites` decides that the `tcgen05` instructions of
  `[lo, hi)` (`tcOp`) are exactly at the pcs of `sites`, each of its tag's instruction form
  (`Tag.ok`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

noncomputable section

namespace TmemRow

/-- Whether an operation is a `tcgen05` instruction. -/
@[expose]
def tcOp : Op → Bool
  | .tcAlloc .. | .tcDealloc .. | .tcRelinquish .. | .tcMma .. | .tcCommit .. | .tcFenceBefore
  | .tcFenceAfter | .tcLd .. | .tcWaitLd | .tcSt .. | .tcWaitSt | .tcCp .. | .tcShift .. => true
  | _ => false

/-- The instruction form of a `tcgen05` site. -/
inductive Tag where
  | alloc | relinq | dealloc | ld | waitLd | st | waitSt | fenceB | fenceA | cp | mma | commit
  deriving DecidableEq, Repr

/-- Whether operation `op` has the form of tag `t` (group one; loads and stores `32x32b`). -/
@[expose]
def Tag.ok : Tag → Op → Bool
  | .alloc, .tcAlloc .one .. => true
  | .relinq, .tcRelinquish .one => true
  | .dealloc, .tcDealloc .one .. => true
  | .ld, .tcLd _ _ .s32x32b none => true
  | .waitLd, .tcWaitLd => true
  | .st, .tcSt _ _ .s32x32b => true
  | .waitSt, .tcWaitSt => true
  | .fenceB, .tcFenceBefore => true
  | .fenceA, .tcFenceAfter => true
  | .cp, .tcCp .one .s128x256b _ _ none => true
  | .mma, .tcMma _ => true
  | .commit, .tcCommit .one .. => true
  | _, _ => false

/-- **The `tcgen05` sites of `[lo, hi)` are exactly `sites`**, each of its tag's form. -/
@[expose]
def regionOk (code : List Instr) (lo hi : Nat) (sites : List (Nat × Tag)) : Bool :=
  code.zipIdx.all (fun x => !(lo ≤ x.2 && x.2 < hi && tcOp x.1.op) ||
      (sites.lookup x.2).any (fun t => t.ok x.1.op)) &&
    sites.all (fun s => lo ≤ s.1 && s.1 < hi && (code[s.1]?).any (fun i => s.2.ok i.op))

/-- **The row of a role**: a `tcgen05` event of a launched lane `g` at a pc of the role
(`At g pc`) has the role's form `Ok g e`. -/
@[expose]
def TcRow (L : Launch) (X : Execution) (At : Nat → Nat → Prop) (Ok : Nat → Event → Prop) :
    Prop :=
  ∀ {g k : Nat} {e : Event} {c : TcKind}, g < L.threads → X.get (g, k) = some e → At g e.pc →
    e.kind = .tc c → Ok g e

/-- A paired Tensor Memory operation (allocation, relinquishment, deallocation) of group `grp`. -/
@[expose]
def Res (e : Event) (grp : CtaGroup) (act : Tmem.Request) : Prop :=
  ∃ dst, e.kind = .tc (.resource grp dst act)

end TmemRow

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof
end
end

section
-- iface: TmemRow.Mma producer=B status=row-proved domain=consistent ahead=1
public section

/-! # The MMA warp: Tensor Memory row

The MMA warp's code (pcs 1850–2161) has these `tcgen05` sites (checked on the code by
`mma_sites`): the fences `after_thread_sync` at 1934, 1986, 2015, 2110; the sixteen
`tcgen05.cp.cta_group::1.128x256b` copies of the query (1936–1980); the commits at 1982, 2105,
2148; the MMAs (2027–2103 for QK, 2117–2146 for PV). The row states the RECORDED events
(`Mma/Ev.lean`): a copy `.cp s` of shape `128x256b` without decompression, a commit `.commit s`
of group one, an MMA `.mma d s acc mask`, the fence. No paired Tensor Memory operation. The
copies' and MMAs' Tensor Memory operands are exact (`MmaTc`): the machine's value table
(`Mma/Machine.lean`) gives every address and descriptor register. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace TmemRow

/-- **Static check**: the `tcgen05` sites of pcs 1850–2161. -/
theorem mma_sites : regionOk kernel.code 1850 2162
    ([(1934, .fenceA), (1986, .fenceA), (2015, .fenceA), (2110, .fenceA), (1982, .commit),
      (2105, .commit), (2148, .commit)] ++
     ([1936, 1939, 1942, 1945, 1948, 1951, 1954, 1957, 1959, 1962, 1965, 1968, 1971, 1974, 1977,
       1980].map (·, Tag.cp)) ++
     ([2027, 2033, 2038, 2043, 2048, 2053, 2058, 2063, 2068, 2073, 2078, 2083, 2088, 2093, 2098,
       2103, 2117, 2122, 2126, 2130, 2134, 2138, 2142, 2146].map (·, Tag.mma))) = true := by
  decide +kernel

end TmemRow

namespace TmemRow

/-- The pc of copy `k` of the query (`k < 16`). -/
@[expose]
def cpPc (k : Nat) : Nat := if k < 8 then 1936 + 3 * k else 1935 + 3 * k
/-- The pc of QK MMA `k` (`k < 16`) and of PV MMA `k` (`k < 8`). -/
@[expose]
def qkPc (k : Nat) : Nat := if k = 0 then 2027 else 2028 + 5 * k
@[expose]
def pvPc (k : Nat) : Nat := if k = 0 then 2117 else 2118 + 4 * k

/-- The descriptor words of the QK MMAs (M 64, N 128) and of the PV MMAs (M 64, N 256). -/
abbrev qkIdesc : Nat := 69207184
abbrev pvIdesc : Nat := 71369872

/-- An MMA's operands beyond its D column: A at `aT` (none: shared memory), the `.ws`
`cta_group::1` `kind::f16` descriptor of the word `i`, and the low and high CTA of the issuing
CTA's group. -/
@[expose]
def MmaOps (L : Launch) (g : Nat) (s : TcMma.OperandSpec) (aT : Option Nat) (i : Nat) : Prop :=
  s.aTmem = aT ∧ TcMma.decode .one true .f16 i = some s.descriptor ∧
    ∃ ctas, L.ctaGroup (g / L.block) s.descriptor.group = some ctas ∧
      ctas.head? = some s.lowCta ∧ ctas.getLast? = some s.highCta

end TmemRow

/-- The `tcgen05` events of the MMA warp's thread `g`: the fence; copy `k` (`k < 16`, at
`cpPc k`) of shape `128x256b`, no decompression, to column `256 + 8 k` in the CTA's group; a
commit of group one; QK MMA `k` (`k < 16`, at `qkPc k`): D at column 400, A at `256 + 8 k`,
accumulating iff `k ≠ 0`; PV MMA `k` (`k < 8`, at `pvPc k`): D at column `128 (k % 2)`, A in
shared memory, accumulating from `k = 2` (the first two accumulate unless it is the first block).
Every MMA enables every output lane. -/
@[expose]
def TmemRow.MmaTc (L : Launch) (g : Nat) (e : Event) : Prop :=
  e.kind = .tc .fenceAfter ∨
    (∃ s k, k < 16 ∧ e.pc = TmemRow.cpPc k ∧ e.kind = .tc (.cp s) ∧ s.shape = .s128x256b ∧
      s.fmt = none ∧ s.address = 256 + 8 * k ∧ L.ctaGroup (g / L.block) .one = some s.ctas) ∨
    (∃ s, e.kind = .tc (.commit s) ∧ s.group = .one) ∨
    (∃ s k, k < 16 ∧ e.pc = TmemRow.qkPc k ∧ e.kind = .tc (.mma 400 s (k != 0) [0, 0, 0, 0]) ∧
      TmemRow.MmaOps L g s (some (256 + 8 * k)) TmemRow.qkIdesc) ∨
    ∃ s acc k, k < 8 ∧ e.pc = TmemRow.pvPc k ∧
      e.kind = .tc (.mma (128 * (k % 2)) s acc [0, 0, 0, 0]) ∧ (2 ≤ k → acc = true) ∧
      TmemRow.MmaOps L g s none TmemRow.pvIdesc

/-- **Row `TmemRow.Mma`**: a `tcgen05` event of the MMA warp is one of `MmaTc`. -/
@[expose]
def TmemRow.Mma (_P : Params) (L : Launch) (X : Execution) : Prop :=
  TmemRow.TcRow L X (MmaAt L) fun g e => TmemRow.MmaTc L g e

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: TmemRow.Wg1 producer=A status=row-proved domain=consistent ahead=1
-- iface: TmemRow.Tma producer=A status=row-proved domain=consistent ahead=1
-- iface: TmemRow.Index producer=A status=row-proved domain=consistent ahead=1
-- iface: TmemRow.Dequant producer=D status=row-proved domain=consistent ahead=1
public section

/-! # The roles without Tensor Memory: their rows

Warpgroup 1's head and idle code (pcs 1842–1849, 2587–2605), the TMA lane's (2162–2331), the
index warp's (2332–2586) and warpgroup 2's (2606–3610) hold no `tcgen05` site (`quiet_sites`), and
the final `ret` (3611) is none. The rows: no `tcgen05` event at a pc of these roles. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace TmemRow

end TmemRow

/-- **Row `TmemRow.Wg1`**: warpgroup 1 fires no `tcgen05` event. -/
@[expose]
def TmemRow.Wg1 (_P : Params) (L : Launch) (X : Execution) : Prop :=
  TmemRow.TcRow L X (Wg1At L) fun _ _ => False

/-- **Row `TmemRow.Tma`**: the TMA lane fires no `tcgen05` event. -/
@[expose]
def TmemRow.Tma (_P : Params) (L : Launch) (X : Execution) : Prop :=
  TmemRow.TcRow L X (TmaAt L) fun _ _ => False

/-- **Row `TmemRow.Index`**: the index warp fires no `tcgen05` event. -/
@[expose]
def TmemRow.Index (_P : Params) (L : Launch) (X : Execution) : Prop :=
  TmemRow.TcRow L X (IndexAt L) fun _ _ => False

/-- **Row `TmemRow.Dequant`**: warpgroup 2 fires no `tcgen05` event. -/
@[expose]
def TmemRow.Dequant (_P : Params) (L : Launch) (X : Execution) : Prop :=
  TmemRow.TcRow L X (DequantAt L) fun _ _ => False

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: TmemRow.Startup producer=A status=row-proved domain=consistent ahead=1
public section

/-! # The startup: Tensor Memory row

The startup (pcs 0–102) has two `tcgen05` sites (checked on the code by `startup_sites`): warp 0's
`tcgen05.alloc` of 512 columns at pc 91, whose address goes to a shared word, and its
`tcgen05.relinquish_alloc_permit` at pc 96, both of CTA group 1. The row: a `tcgen05` event of the
startup is warp 0's, and records `.resource .one (some dst) (.alloc 512)` or
`.resource .one none .relinquish`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace TmemRow

/-- **Static check**: the `tcgen05` sites of pcs 0–102 are the allocation at 91 and the
relinquishment at 96. -/
theorem startup_sites : regionOk kernel.code 0 103 [(91, .alloc), (96, .relinq)] = true := by
  decide +kernel

end TmemRow

/-- **Row `TmemRow.Startup`**: a `tcgen05` event of the startup is warp 0's allocation of 512
columns or its relinquishment. -/
@[expose]
def TmemRow.Startup (_P : Params) (L : Launch) (X : Execution) : Prop :=
  TmemRow.TcRow L X (fun _ pc => StartupAt pc) fun g e => warp L g = 0 ∧
    ((∃ dst, e.kind = .tc (.resource .one (some dst) (.alloc 512))) ∨
      e.kind = .tc (.resource .one none .relinquish))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: TmemRow.Wg0 producer=W1 status=row-proved domain=consistent ahead=1
public section

/-! # Warpgroup 0: Tensor Memory row

Warpgroup 0's code (pcs 103–1841) has these `tcgen05` sites (checked on the code by `wg0_sites`):
the fences `after_thread_sync` at 275, 711, 1187 and `before_thread_sync` at 287, 1119; the four
score loads (278, 280, 283, 285) at columns 400 and 432 and their wait (286); per chunk `c < 4`
the rescale arm's load, wait, store and wait at column `64 c` and the output's load and wait at
column `64 c`; the deallocation at 1840, which only warp 0 reaches. All loads and stores are
`32x32b`. The row states the RECORDED events (`Wg0/Ev.lean`, from Core's templates): a load
`.ld a vals .s32x32b` with `a` its first column, a store `.st a vals .s32x32b`, the deallocation
`.resource .one dst act` (its operands are the moved constants 0 and 512, `dealloc_operands`;
the event's request is owed, `Top/Inputs.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

namespace TmemRow

/-- **Static check**: the `tcgen05` sites of pcs 103–1841. -/
theorem wg0_sites : regionOk kernel.code 103 1842
    ([(275, .fenceA), (711, .fenceA), (1187, .fenceA), (287, .fenceB), (1119, .fenceB),
      (278, .ld), (280, .ld), (283, .ld), (285, .ld), (286, .waitLd), (1840, .dealloc)] ++
     ([716, 817, 918, 1019, 1201, 1361, 1519, 1676].map (·, Tag.ld)) ++
     ([717, 818, 919, 1020, 1202, 1362, 1520, 1677].map (·, Tag.waitLd)) ++
     ([814, 915, 1016, 1117].map (·, Tag.st)) ++
     ([815, 916, 1017, 1118].map (·, Tag.waitSt))) = true := by
  decide +kernel

end TmemRow

/-- The `tcgen05` events of warpgroup 0: fences, waits, `32x32b` loads at the score columns
`400 + 32 k` and at the chunk columns `64 c`, stores at `64 c`, the deallocation at 1840. -/
@[expose]
def TmemRow.Wg0Tc (e : Event) : Prop :=
  e.kind = .tc .fenceAfter ∨ e.kind = .tc .fenceBefore ∨ e.kind = .tc .waitLd ∨
    e.kind = .tc .waitSt ∨
    (∃ (k : Fin 2) (vals : List Value), e.kind = .tc (.ld (400 + 32 * k.val) vals .s32x32b)) ∨
    (∃ (c : Fin 4) (vals : List Value), e.kind = .tc (.ld (64 * c.val) vals .s32x32b)) ∨
    (∃ (c : Fin 4) (vals : List Value), e.kind = .tc (.st (64 * c.val) vals .s32x32b)) ∨
    (e.pc = 1840 ∧ ∃ dst act, e.kind = .tc (.resource .one dst act))

/-- **Row `TmemRow.Wg0`**: a `tcgen05` event of warpgroup 0 is one of `Wg0Tc`. -/
@[expose]
def TmemRow.Wg0 (_P : Params) (L : Launch) (X : Execution) : Prop :=
  TmemRow.TcRow L X (Wg0At L) fun _ e => TmemRow.Wg0Tc e

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

-- iface: TmemRow.Place producer=A status=row-proved domain=consistent ahead=1
public section

/-! # The Tensor Memory rows

The per-role rows (`TmemRows/<Role>.lean`, `TmemRows/Quiet.lean`) and the dispatch's
**`TmemRow.Place`**: a `tcgen05` event of a launched lane is at a pc of one role's range whose
lane condition the lane meets (as `MbarRow.Place`, `BarRow.Place`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX MbarRow

noncomputable section

/-- **Row `TmemRow.Place`**: a `tcgen05` event of a launched lane is at a pc of a role's code,
and the lane is of that role. -/
@[expose]
def TmemRow.Place (_P : Params) (L : Launch) (X : Execution) : Prop :=
  ∀ {g k : Nat} {e : Event} {c : TcKind}, g < L.threads → X.get (g, k) = some e →
    e.kind = .tc c →
    StartupAt e.pc ∨ Wg0At L g e.pc ∨ Wg1At L g e.pc ∨ MmaAt L g e.pc ∨ TmaAt L g e.pc ∨
      IndexAt L g e.pc ∨ DequantAt L g e.pc

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
end

end

section

public section

/-! # The MMA lane's issue count: vocabulary

The MMA warp's loop issues 24 MMAs per block: QK MMA `k` (`k < 16`) is the `24 r + k`-th of block
`r`, PV MMA `k` (`k < 8`) the `24 r + 16 + k`-th. `mmaIssues` is the number of MMA events at the
pcs of the MMA warp's code (1853 to 2160) in a prefix of a lane's trace. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

/-- An MMA event at a pc of the MMA warp's code. -/
@[expose]
def isMmaIssue (e : Event) : Bool :=
  decide (1853 ≤ e.pc ∧ e.pc ≤ 2160) &&
    match e.kind with
    | .tc (.mma ..) => true
    | _ => false

/-- The number of MMA issues in a prefix of a lane's trace. -/
@[expose]
def mmaIssues (xs : List Event) : Nat := xs.countP isMmaIssue

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end
