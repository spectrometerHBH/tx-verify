-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Data.Params
public import Kernels.FlashMlaSparseDecodeH64.Data.Sites
public import Lemmas.V5.Cert.CodeCert
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard0
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard1
import Mathlib.Tactic.FinCases
import Tactics.KernelRfl

section

@[expose] public section

/-! Static audit of the FlashMLA assumptions' scopes: the instruction forms the numeric
assumptions name and the site lists of the pointer and store assumptions, checked against the
decoded program. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Audit

open PTX
open PTX.Kernels.FlashMlaSparseDecodeH64

/-- The pcs whose floating operation satisfies `f`. -/
def floatSites (f : FloatInstr → Bool) : List Nat :=
  sites fun op => match op with
    | .float i => f i
    | _ => false

/-- The pcs whose conversion satisfies `f`. -/
def cvtSites (f : CvtInstr → Bool) : List Nat :=
  sites fun op => match op with
    | .cvt c => f c
    | _ => false

def isEx2 (i : FloatInstr) : Bool :=
  i.op == .ex2 && i.mode == .approx && i.ty == ⟨.f32, 1⟩

def isDiv (i : FloatInstr) : Bool :=
  i.op == .div && i.mode == .approx && i.ty == ⟨.f32, 1⟩

def isLg2 (i : FloatInstr) : Bool :=
  i.op == .lg2 && i.mode == .approx && i.ty == ⟨.f32, 1⟩

def isMulBf16x2 (i : FloatInstr) : Bool :=
  i.op == .mul && i.ty == ⟨.bf16, 2⟩

def isCvtBf16x2 (c : CvtInstr) : Bool :=
  c.dst == .packed (.float .bf16) 2 && c.src == .float .f32 && c.rnd == some .rn

def isCvtE4m3x2 (c : CvtInstr) : Bool :=
  c.dst == .packed (.float .bf16) 2 && c.src == .packed (.float .e4m3) 2

def isCvtUe8m0x2 (c : CvtInstr) : Bool :=
  c.dst == .packed (.float .bf16) 2 && c.src == .packed (.float .ue8m0) 2

/-- The 34 `ex2.approx.ftz.f32` and the single `div.approx.ftz.f32`. -/
theorem approx_counts :
    (floatSites isEx2).length = 34 ∧ (floatSites isDiv).length = 1 := by
  decide +kernel

/-- The single `lg2.approx.ftz.f32`. -/
theorem lg2_count : (floatSites isLg2).length = 1 := by
  decide +kernel

/-- The 128 `mul.bf16x2`, 144 `cvt.rn.bf16x2.f32`, 128 `cvt.rn.bf16x2.e4m3x2` and 32
`cvt.rn.bf16x2.ue8m0x2`. -/
theorem bf16_counts :
    (floatSites isMulBf16x2).length = 128 ∧
      (cvtSites isCvtBf16x2).length = 144 ∧
      (cvtSites isCvtE4m3x2).length = 128 ∧
      (cvtSites isCvtUe8m0x2).length = 32 := by
  decide +kernel

/-- The 24 `tcgen05.mma` sites are the kernel's `.ws` MMAs. -/
theorem mma_count : (sites fun op => match op with | .tcMma _ => true | _ => false).length = 24 :=
  by decide +kernel

/-- The pointer assumption's sites are exactly the six descriptor additions and the three
tensormap prefetches. -/
theorem pointer_sites : paramPointerSites.length = 9 := by decide

/-- The store-drain assumption covers exactly the four tensor stores. -/
theorem store_sites : tensorStores.length = 4 := by decide

/-- The notification order selects just the final static MMA commit instruction. -/
theorem pv_commit_order_sites :
    Assumptions.pvCommitOrderSites = (sites isTcCommit).drop 2 :=
  Assumptions.pvCommitOrderSites_eq.trans (congrArg (·.drop 2) tcCommit_eq)

end PTX.Kernels.FlashMlaSparseDecodeH64.Audit

end

section

@[expose] public section

/-!
# `ld.param` audit of the frozen FlashMLA sparse decode head64 program

`Data/Params.lean` fixes the field offsets of `SparseAttnDecodeParams`, the read table
`param0Reads`, and the full list `paramAccesses_eq` of the program's parameter-space accesses,
and proves that set to be exactly the table (`param0Reads_complete`, `param0Reads_sound`). This
file adds the object-level facts of the audit: the decoded metadata declares the two by-value
objects of 304 and 1024 bytes, pc 0 loads `param_0`'s address into register 2991 and pc 1 loads
`param_1`'s address into register 2990, and the reads happen at the sites listed below. With
`param1_notRead` (no access uses `param_1`'s register), the 44 reads of `paramAccesses_eq` are
reads of `param_0`.

The check is static. A clobbered `param_0` register would not silently read another object:
`ld.param` through a register requires the parameter-space address of a launch parameter object
(THREAD-MOVE, `paramObjectOf`), so the program would be undefined instead of reading elsewhere.
A correctness proof must show register 2991 is unchanged at each read site.
-/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Audit

open PTX

/-- The two by-value parameter objects the PTX declares: `param_0`
(`SparseAttnDecodeParams`, 304 bytes, 8-byte aligned) and `param_1` (the `TmaParams`
tensor-map object, 1024 bytes, 128-byte aligned). -/
theorem paramObjects_eq :
    (Decoded.metadata.paramObjects.map fun o => (o.bytes, o.alignment)) =
      [(param0Bytes, 8), (param1Bytes, 128)] := by
  decide +kernel

/-- pc 0 is `mov.b64 %rd2, param_0`: it loads the address of the `SparseAttnDecodeParams`
object into register 2991, the base of every parameter-space access. -/
theorem param0Address :
    (Decoded.kernel.code[0]?).bind moveOf = some
      { kind := .scalar, ty := .int .b 64, dsts := [some param0AddrReg],
        srcs := [.paramSym param0Name] } := by
  decide +kernel

/-- pc 1 is `mov.b64 %rd1, param_1`: it loads the address of the tensor-map object into
register 2990, which no `ld.param` uses. -/
theorem param1Address :
    (Decoded.kernel.code[1]?).bind moveOf = some
      { kind := .scalar, ty := .int .b 64, dsts := [some param1AddrReg],
        srcs := [.paramSym param1Name] } := by
  decide +kernel

/-- The audit statement: every parameter-space access of the program is a load through
`param_0`'s address register, and its `(offset, width)` pair is a row of `param0Reads`.
`param0Reads_sound` (Data) gives the other direction, so the read set is exactly the table. -/
theorem param0_audit :
    (paramAccesses Decoded.kernel.code).all (fun a =>
        (a.kind == .load && a.base == .reg param0AddrReg 64) &&
          (param0Reads.map fun r => (r.1, r.2.1)).contains (a.off.toNat, a.width)) = true := by
  rw [paramAccesses_eq]
  decide

/-- The program positions of the 44 parameter-space reads, in program order. -/
theorem param0Sites :
    (paramAccesses Decoded.kernel.code).map (fun a => a.pc) =
      [146, 147, 151, 158, 163, 170, 176, 183, 1159, 1167, 1169, 1171, 1858, 1861, 1862,
      1863, 1864, 2170, 2173, 2174, 2175, 2176, 2332, 2335, 2336, 2337, 2338, 2339, 2340,
      2341, 2342, 2343, 2345, 2346, 2349, 2355, 2587, 2590, 2591, 2609, 2612, 2613, 2614,
      2615] := by
  rw [paramAccesses_eq]
  decide

end PTX.Kernels.FlashMlaSparseDecodeH64.Audit

end

section

@[expose] public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Audit

open PTX Assumptions

/-- Each selected widening, shift and merge has the modeled destination and ordered operands.
The two remaining operations of each group are ordinary Core pack and store. -/
theorem peerPack_matches (i : Fin 80) :
    match peerPack (394 + i.val) with
    | none => True
    | some p => kernel.code[394 + i.val]? = some ⟨none, p.op⟩ := by
  fin_cases i <;> first | exact True.intro | kernel_rfl

/-- The final ordinary pack and store use the sixteen bytes in source-score order. -/
theorem peerPack_stores (j : Fin 8) :
    kernel.code[402 + 10 * j.val]? = some ⟨none,
      .move ⟨.pack, .int .b 128, [some (4031 + j.val)],
        [.reg (3183 + 8 * j.val), .reg (3184 + 8 * j.val)]⟩⟩ ∧
    kernel.code[403 + 10 * j.val]? = some ⟨none, .mem
      { kind := .store, space := some (.shared .cta), sem := .weak, elem := .int .b 128,
        addr := ⟨.reg (988 + j.val) 32, 0⟩, srcs := [.reg (4031 + j.val)] }⟩ := by
  fin_cases j <;> constructor <;> kernel_rfl

end PTX.Kernels.FlashMlaSparseDecodeH64.Audit

end

section

@[expose] public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Audit
open PTX PTX.V5.Cert Assumptions Proof

/-- Program counters whose instructions read the given register, including guards. -/
def registerReadSites (r : Nat) : List Nat :=
  kernel.code.zipIdx.filterMap fun (ins, pc) =>
    if r ∈ instrReads ins then some pc else none

/-- Every selected move is followed by the unpack that discards the high half.
The unpack is the only reader of the packed word. -/
theorem deadPack_discards {site dst lo hi : Nat} (h : deadPackWords site = some (dst, lo, hi)) :
    kernel.code[site]? = some ⟨none, .move ⟨.pack, .int .b 64, [some dst], [.reg lo, .reg hi]⟩⟩ ∧
    (∃ d, kernel.code[site + 1]? =
      some ⟨none, .move ⟨.unpack, .int .b 64, [some d, none], [.reg dst]⟩⟩) ∧
    registerReadSites dst = [site + 1] := by
  unfold deadPackWords at h
  split at h
  · cases h
    exact ⟨codeSlice_at Shard0.shardCode_ok (i := 208) rfl,
      ⟨951, codeSlice_at Shard0.shardCode_ok (i := 209) rfl⟩, by decide +kernel⟩
  · cases h
    exact ⟨codeSlice_at Shard1.shardCode_ok (i := 200) rfl,
      ⟨1716, codeSlice_at Shard1.shardCode_ok (i := 201) rfl⟩, by decide +kernel⟩
  · contradiction


/-- The fallback pack reads the low operand without reading the unwritten register. -/
theorem deadPack_uses_low {L : Launch} {g : Nat} {t : TState} {dst lo hi : Nat}
    {v : Value} (hs : deadPackWords t.pc = some (dst, lo, hi))
    (hlo : t.regs lo = some v) (hv : v.bytes = 4) :
    deadPackRule L g t (.move ⟨.pack, .int .b 64, [some dst], [.reg lo, .reg hi]⟩) =
      some (.ok (next (setReg t dst (joinValue v (.bits 32 0))))) := by
  simp [deadPackRule, hs, readValue, readReg, hlo, hv, bind, Except.bind, pure, Except.pure]

end PTX.Kernels.FlashMlaSparseDecodeH64.Audit

end
