-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.LocalRules
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.ProbabilityWindow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Sites
public import Tactics.KernelRfl
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data.MaskWindow
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard2
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard3
public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs

section

-- domain: valid-rows
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0
open PTX PTX.Proof PTX.V5.Cert

noncomputable section

/-- The first registers for the accumulator inputs, packed output, and temporary product.
The first chunk skips the scale register after processing its first pair. -/
structure OutputChunk where
  input : Nat
  output : Nat
  firstProduct : Nat
  skipScale : Bool

namespace OutputChunk

abbrev factor : Nat := 3577

abbrev product (c : OutputChunk) (j : Nat) : Nat :=
  c.firstProduct + 2 * j + if c.skipScale && j != 0 then 1 else 0

abbrev packed (c : OutputChunk) (j : Nat) : Nat := c.output + 3 * j

/-- A pair of accumulator registers scales and narrows to one packed staging word. -/
@[expose]
def wordItems (c : OutputChunk) (j : Nat) : List WindowStep :=
  let a := c.input + 2 * j
  let product := c.product j
  let pair := product + 1
  let out := c.packed j
  let srcs : List Opnd := [.reg pair, .reg factor]
  [.base (.pack pair a (a + 1)),
    .fn (fOp mul2NI product srcs) product [pair, factor] (fF mul2NL srcs),
    .base (.unpack (out + 1) (out + 2) product),
    .fn (bfOp out [out + 2, out + 1]) out [out + 2, out + 1] bfE]

@[expose]
def items (c : OutputChunk) (start : Nat) : Nat → List WindowStep
  | 0 => []
  | n + 1 => c.wordItems start ++ c.items (start + 1) n

/-- The packed result of a single pair on the supplied register values. -/
@[expose]
def value (c : OutputChunk) (V : Nat → Value) (j : Nat) : Value :=
  let a := c.input + 2 * j
  let xy := joinValue (V a) (V (a + 1))
  let prod := okVal (.bits 32 0)
    (fF mul2NL [.reg (c.product j + 1), .reg factor] [xy, V factor])
  let parts := splitValue 64 prod
  okVal (.bits 32 0) (bfE [parts.2, parts.1])

/-- The unconsumed inputs, finished outputs, and live scale after a piece of eight words. -/
@[expose]
def facts (c : OutputChunk) (part : Nat) (V : Nat → Value) : List (Nat × Value) :=
  factsFrom (List.range' (c.input + 16 * part) (64 - 16 * part)) V ++
    (List.range (8 * part)).map (fun j => (c.packed j, c.value V j)) ++
    (if part < 4 then [(factor, V factor)] else [])

private theorem rulePc {pc : Nat} (hlo : 1203 ≤ pc) (hhi : pc < 1806) :
    w0Pc pc = true := by
  simp [w0Pc, paramAdds]
  omega

private theorem rules {L : Launch} {g : Nat} (c : OutputChunk) (start n pc : Nat)
    (hlo : 1203 ≤ pc) (hhi : pc + 4 * n ≤ 1806) :
    WindowRules Assumptions.all L g pc (c.items start n) := by
  induction n generalizing start pc with
  | zero => exact trivial
  | succ n ih =>
    simp only [items, wordItems, List.cons_append, List.nil_append, WindowRules]
    exact ⟨⟨w0SegFree _, rule_move _ (rulePc hlo (by omega))⟩,
      ⟨w0SegFree _, rule_mul2N _ (rulePc (by omega) (by omega))⟩,
      ⟨w0SegFree _, rule_move _ (rulePc (by omega) (by omega))⟩,
      ⟨w0SegFree _, rule_bf _ (rulePc (by omega) (by omega))⟩,
      ih (start + 1) (pc + 1 + 1 + 1 + 1) (by omega) (by omega)⟩

end OutputChunk

/-- Register layout of the four output chunks. -/
@[expose]
def outputChunk : Nat → OutputChunk
  | 0 => ⟨Regs.reg_tc_28_dst0, Regs.reg_store_15_src0, 3575, true⟩
  | 1 => ⟨Regs.reg_tc_30_dst0, Regs.reg_store_23_src0, 3640, false⟩
  | 2 => ⟨Regs.reg_tc_32_dst0, Regs.reg_store_31_src0, 3704, false⟩
  | _ => ⟨Regs.reg_tc_34_dst0, Regs.reg_store_39_src0, 3768, false⟩

@[expose]
def es0_facts0 (V : Nat → Value) : List (Nat × Value) := (outputChunk 0).facts 0 V

@[expose]
def es0_facts1 (V : Nat → Value) : List (Nat × Value) := (outputChunk 0).facts 1 V

@[expose]
def es0_facts2 (V : Nat → Value) : List (Nat × Value) := (outputChunk 0).facts 2 V

@[expose]
def es0_facts3 (V : Nat → Value) : List (Nat × Value) := (outputChunk 0).facts 3 V

@[expose]
def es0_facts4 (V : Nat → Value) : List (Nat × Value) := (outputChunk 0).facts 4 V

@[expose]
def es0_items0 : List WindowStep := (outputChunk 0).items 0 8

private theorem es0_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1203 (es0_facts0 V) 1235
      (es0_facts1 V) (windowCond (lookupD (es0_facts0 V)) es0_items0) :=
  certifiedWindow (items := es0_items0)
    (checkCodeSubpath Paths2.path_entry_113_ok 0 32)
    (OutputChunk.rules (outputChunk 0) 0 8 1203 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es0_items1 : List WindowStep := (outputChunk 0).items 8 8

private theorem es0_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1235 (es0_facts1 V) 1267
      (es0_facts2 V) (windowCond (lookupD (es0_facts1 V)) es0_items1) :=
  certifiedWindow (items := es0_items1)
    (checkCodeSubpath Paths2.path_entry_113_ok 32 32)
    (OutputChunk.rules (outputChunk 0) 8 8 1235 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es0_items2 : List WindowStep := (outputChunk 0).items 16 8

private theorem es0_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1267 (es0_facts2 V) 1299
      (es0_facts3 V) (windowCond (lookupD (es0_facts2 V)) es0_items2) :=
  certifiedWindow (items := es0_items2)
    (checkCodeSubpath Paths2.path_entry_113_ok 64 32)
    (OutputChunk.rules (outputChunk 0) 16 8 1267 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es0_items3 : List WindowStep := (outputChunk 0).items 24 8

private theorem es0_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1299 (es0_facts3 V) 1331
      (es0_facts4 V) (windowCond (lookupD (es0_facts3 V)) es0_items3) :=
  certifiedWindow (items := es0_items3)
    (checkCodeSubpath Paths2.path_entry_113_ok 96 32)
    (OutputChunk.rules (outputChunk 0) 24 8 1299 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es0_cond (V : Nat → Value) : Prop :=
  ((windowCond (lookupD (es0_facts0 V)) es0_items0 ∧
    windowCond (lookupD (es0_facts1 V)) es0_items1) ∧
    windowCond (lookupD (es0_facts2 V)) es0_items2) ∧
    windowCond (lookupD (es0_facts3 V)) es0_items3

theorem es0_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 128 1203 (es0_facts0 V) 1331
      (es0_facts4 V) (es0_cond V) :=
  (((es0_piece0 L g V).comp (es0_piece1 L g V)).comp (es0_piece2 L g V)).comp
    (es0_piece3 L g V)

@[expose]
def es1_facts0 (V : Nat → Value) : List (Nat × Value) := (outputChunk 1).facts 0 V

@[expose]
def es1_facts1 (V : Nat → Value) : List (Nat × Value) := (outputChunk 1).facts 1 V

@[expose]
def es1_facts2 (V : Nat → Value) : List (Nat × Value) := (outputChunk 1).facts 2 V

@[expose]
def es1_facts3 (V : Nat → Value) : List (Nat × Value) := (outputChunk 1).facts 3 V

@[expose]
def es1_facts4 (V : Nat → Value) : List (Nat × Value) := (outputChunk 1).facts 4 V

@[expose]
def es1_items0 : List WindowStep := (outputChunk 1).items 0 8

private theorem es1_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1363 (es1_facts0 V) 1395
      (es1_facts1 V) (windowCond (lookupD (es1_facts0 V)) es1_items0) :=
  certifiedWindow (items := es1_items0)
    (checkCodeSubpath Paths2.path_entry_120_ok 0 32)
    (OutputChunk.rules (outputChunk 1) 0 8 1363 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es1_items1 : List WindowStep := (outputChunk 1).items 8 8

private theorem es1_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1395 (es1_facts1 V) 1427
      (es1_facts2 V) (windowCond (lookupD (es1_facts1 V)) es1_items1) :=
  certifiedWindow (items := es1_items1)
    (checkCodeSubpath Paths2.path_entry_120_ok 32 32)
    (OutputChunk.rules (outputChunk 1) 8 8 1395 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es1_items2 : List WindowStep := (outputChunk 1).items 16 8

private theorem es1_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1427 (es1_facts2 V) 1459
      (es1_facts3 V) (windowCond (lookupD (es1_facts2 V)) es1_items2) :=
  certifiedWindow (items := es1_items2)
    (checkCodeSubpath Paths2.path_entry_120_ok 64 32)
    (OutputChunk.rules (outputChunk 1) 16 8 1427 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es1_items3 : List WindowStep := (outputChunk 1).items 24 8

private theorem es1_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1459 (es1_facts3 V) 1491
      (es1_facts4 V) (windowCond (lookupD (es1_facts3 V)) es1_items3) :=
  certifiedWindow (items := es1_items3)
    (checkCodeSubpath Paths2.path_entry_120_ok 96 32)
    (OutputChunk.rules (outputChunk 1) 24 8 1459 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es1_cond (V : Nat → Value) : Prop :=
  ((windowCond (lookupD (es1_facts0 V)) es1_items0 ∧
    windowCond (lookupD (es1_facts1 V)) es1_items1) ∧
    windowCond (lookupD (es1_facts2 V)) es1_items2) ∧
    windowCond (lookupD (es1_facts3 V)) es1_items3

theorem es1_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 128 1363 (es1_facts0 V) 1491
      (es1_facts4 V) (es1_cond V) :=
  (((es1_piece0 L g V).comp (es1_piece1 L g V)).comp (es1_piece2 L g V)).comp
    (es1_piece3 L g V)

@[expose]
def es2_facts0 (V : Nat → Value) : List (Nat × Value) := (outputChunk 2).facts 0 V

@[expose]
def es2_facts1 (V : Nat → Value) : List (Nat × Value) := (outputChunk 2).facts 1 V

@[expose]
def es2_facts2 (V : Nat → Value) : List (Nat × Value) := (outputChunk 2).facts 2 V

@[expose]
def es2_facts3 (V : Nat → Value) : List (Nat × Value) := (outputChunk 2).facts 3 V

@[expose]
def es2_facts4 (V : Nat → Value) : List (Nat × Value) := (outputChunk 2).facts 4 V

@[expose]
def es2_items0 : List WindowStep := (outputChunk 2).items 0 8

private theorem es2_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1521 (es2_facts0 V) 1553
      (es2_facts1 V) (windowCond (lookupD (es2_facts0 V)) es2_items0) :=
  certifiedWindow (items := es2_items0)
    (checkCodeSubpath Paths2.path_entry_127_ok 0 32)
    (OutputChunk.rules (outputChunk 2) 0 8 1521 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es2_items1 : List WindowStep := (outputChunk 2).items 8 8

private theorem es2_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1553 (es2_facts1 V) 1585
      (es2_facts2 V) (windowCond (lookupD (es2_facts1 V)) es2_items1) :=
  certifiedWindow (items := es2_items1)
    (checkCodeSubpath Paths2.path_entry_127_ok 32 32)
    (OutputChunk.rules (outputChunk 2) 8 8 1553 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es2_items2 : List WindowStep := (outputChunk 2).items 16 8

private theorem es2_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1585 (es2_facts2 V) 1617
      (es2_facts3 V) (windowCond (lookupD (es2_facts2 V)) es2_items2) :=
  certifiedWindow (items := es2_items2)
    (checkCodeSubpath Paths2.path_entry_127_ok 64 32)
    (OutputChunk.rules (outputChunk 2) 16 8 1585 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es2_items3 : List WindowStep := (outputChunk 2).items 24 8

private theorem es2_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1617 (es2_facts3 V) 1649
      (es2_facts4 V) (windowCond (lookupD (es2_facts3 V)) es2_items3) :=
  certifiedWindow (items := es2_items3)
    (checkCodeSubpath Paths2.path_entry_127_ok 96 32)
    (OutputChunk.rules (outputChunk 2) 24 8 1617 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es2_cond (V : Nat → Value) : Prop :=
  ((windowCond (lookupD (es2_facts0 V)) es2_items0 ∧
    windowCond (lookupD (es2_facts1 V)) es2_items1) ∧
    windowCond (lookupD (es2_facts2 V)) es2_items2) ∧
    windowCond (lookupD (es2_facts3 V)) es2_items3

theorem es2_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 128 1521 (es2_facts0 V) 1649
      (es2_facts4 V) (es2_cond V) :=
  (((es2_piece0 L g V).comp (es2_piece1 L g V)).comp (es2_piece2 L g V)).comp
    (es2_piece3 L g V)

@[expose]
def es3_facts0 (V : Nat → Value) : List (Nat × Value) := (outputChunk 3).facts 0 V

@[expose]
def es3_facts1 (V : Nat → Value) : List (Nat × Value) := (outputChunk 3).facts 1 V

@[expose]
def es3_facts2 (V : Nat → Value) : List (Nat × Value) := (outputChunk 3).facts 2 V

@[expose]
def es3_facts3 (V : Nat → Value) : List (Nat × Value) := (outputChunk 3).facts 3 V

@[expose]
def es3_facts4 (V : Nat → Value) : List (Nat × Value) := (outputChunk 3).facts 4 V

@[expose]
def es3_items0 : List WindowStep := (outputChunk 3).items 0 8

private theorem es3_piece0 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1678 (es3_facts0 V) 1710
      (es3_facts1 V) (windowCond (lookupD (es3_facts0 V)) es3_items0) :=
  certifiedWindow (items := es3_items0)
    (checkCodeSubpath Paths3.path_entry_134_ok 0 32)
    (OutputChunk.rules (outputChunk 3) 0 8 1678 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es3_items1 : List WindowStep := (outputChunk 3).items 8 8

private theorem es3_piece1 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1710 (es3_facts1 V) 1742
      (es3_facts2 V) (windowCond (lookupD (es3_facts1 V)) es3_items1) :=
  certifiedWindow (items := es3_items1)
    (checkCodeSubpath Paths3.path_entry_134_ok 32 32)
    (OutputChunk.rules (outputChunk 3) 8 8 1710 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es3_items2 : List WindowStep := (outputChunk 3).items 16 8

private theorem es3_piece2 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1742 (es3_facts2 V) 1774
      (es3_facts3 V) (windowCond (lookupD (es3_facts2 V)) es3_items2) :=
  certifiedWindow (items := es3_items2)
    (checkCodeSubpath Paths3.path_entry_134_ok 64 32)
    (OutputChunk.rules (outputChunk 3) 16 8 1742 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es3_items3 : List WindowStep := (outputChunk 3).items 24 8

private theorem es3_piece3 (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 32 1774 (es3_facts3 V) 1806
      (es3_facts4 V) (windowCond (lookupD (es3_facts3 V)) es3_items3) :=
  certifiedWindow (items := es3_items3)
    (checkCodeSubpath Paths3.path_entry_134_ok 96 32)
    (OutputChunk.rules (outputChunk 3) 24 8 1774 (by decide) (by decide))
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

@[expose]
def es3_cond (V : Nat → Value) : Prop :=
  ((windowCond (lookupD (es3_facts0 V)) es3_items0 ∧
    windowCond (lookupD (es3_facts1 V)) es3_items1) ∧
    windowCond (lookupD (es3_facts2 V)) es3_items2) ∧
    windowCond (lookupD (es3_facts3 V)) es3_items3

theorem es3_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD kernel Assumptions.all L g 128 1678 (es3_facts0 V) 1806
      (es3_facts4 V) (es3_cond V) :=
  (((es3_piece0 L g V).comp (es3_piece1 L g V)).comp (es3_piece2 L g V)).comp
    (es3_piece3 L g V)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0

/-! # Certified arithmetic for the epilogue

The path certificates check the row statistics, log-sum-exp and output factor against the
kernel before the chunk loads and staging stores. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen
open PTX PTX.Proof PTX.Assumption PTX.V5.Cert

noncomputable section

/-! ## `e1`: pcs 1147–1153 -/

@[expose]
def e1_op1148 : Op :=
  PTX.Op.cvt
      { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
        ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
        scaled := false, pack := false, d := 1724, ext := PTX.MemExt.same,
        srcs := [PTX.Opnd.reg 452] }
@[expose]
def e1_op1149 : Op :=
  PTX.Op.int
      { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
        dsts := [some 2954], srcs := [PTX.Opnd.reg 1724, PTX.Opnd.imm 255] }
@[expose]
def e1_op1152 : Op :=
  PTX.Op.move
      { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1725],
        srcs := [PTX.Opnd.imm 9] }
@[expose]
def e1_op1153 : Op :=
  PTX.Op.move
      { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1726],
        srcs := [PTX.Opnd.imm 128] }
@[expose]
def e1_v1147 (V : Nat → Value) : Value :=
  .pred (okPred (setpE (.ord .eq) true (V 2885) (.bits 32 (BitVec.ofNat 64 4286578688))))
@[expose]
def e1_v1148 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF e1_op1148 [452] [V 452])
@[expose]
def e1_v1149 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF e1_op1149 [1724] [e1_v1148 V])
@[expose]
def e1_v1150 (V : Nat → Value) : Value :=
  if predOf (e1_v1147 V) then opndVal V (.f32imm 0) else V 2955
@[expose]
def e1_v1151 (V : Nat → Value) : Value :=
  if predOf (e1_v1147 V) then opndVal V (.f32imm 4286578688) else V 2950
@[expose]
def e1_v1152 (_V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF e1_op1152 [] [])
@[expose]
def e1_v1153 (_V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF e1_op1153 [] [])

/-- The facts at pc 1147. -/
@[expose]
def e1_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (452, V 452),
  (2885, V 2885),
  (2950, V 2950),
  (2955, V 2955)
]

/-- The facts at pc 1154. -/
@[expose]
def e1_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (138, e1_v1147 V),
  (481, e1_v1151 V),
  (1727, e1_v1150 V)
]

@[expose]
def e1_items0 : List WindowStep := [
  .base (.setp (.ord .eq) true 138 2885 4286578688),
  .fn e1_op1148 1724 [452] (coreF e1_op1148 [452]),
  .fn e1_op1149 2954 [1724] (coreF e1_op1149 [1724]),
  .base (.selp 1727 (.f32imm 0) (.reg 2955) 138),
  .base (.selp 481 (.f32imm 4286578688) (.reg 2950) 138),
  .fn e1_op1152 1725 [] (coreF e1_op1152 []),
  .fn e1_op1153 1726 [] (coreF e1_op1153 [])
]

/-- The no-fault condition for `e1`. -/
@[expose]
def e1_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (e1_facts0 V)) e1_items0

theorem e1_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 7 1147 (e1_facts0 V) 1154
      (e1_facts1 V) (e1_cond V) :=
  certifiedWindow (items := e1_items0)
    (checkCodeTable_of_slice_extractAt Shard2.shardCode_ok
      (pcs := List.range' 1147 7) (by kernel_rfl))
    ⟨⟨w0SegFree 1147,
          rule_w0 1147 rfl⟩,
     ⟨w0SegFree 1148, rule_coreCvtInt 1148 rfl e1_op1148 rfl rfl rfl rfl rfl⟩,
     ⟨w0SegFree 1149, rule_coreAnd 1149 rfl rfl⟩,
     ⟨w0SegFree 1150,
         rule_move 1150 rfl⟩,
     ⟨w0SegFree 1151,
         rule_move 1151 rfl⟩,
     ⟨w0SegFree 1152, rule_coreMov 1152 rfl rfl⟩,
     ⟨w0SegFree 1153, rule_coreMov 1153 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-! ## `e3`: pcs 1158–1158 -/

@[expose]
def e3_v1158 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (addI true) [V 1727, V 1728])

/-- The facts at pc 1158. -/
@[expose]
def e3_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (1727, V 1727),
  (1728, V 1728)
]

/-- The facts at pc 1159. -/
@[expose]
def e3_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (482, e3_v1158 V)
]

@[expose]
def e3_items0 : List WindowStep := [
  .base (.add true 482 1727 1728)
]

/-- The no-fault condition for `e3`. -/
@[expose]
def e3_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (e3_facts0 V)) e3_items0

theorem e3_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 1 1158 (e3_facts0 V) 1159
      (e3_facts1 V) (e3_cond V) :=
  certifiedWindow (items := e3_items0)
    (checkCodeSubpath Paths2.path_entry_105_ok 0 1)
    ⟨⟨w0SegFree 1158,
          rule_w0 1158 rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-! ## `e4`: pcs 1162–1166 -/

@[expose]
def e4_v1162 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.lg2E [V 482])
@[expose]
def e4_v1163 (V : Nat → Value) : Value :=
  okVal (.bits 32 0)
      (((Wg0.fF (Wg0.mulL true) [(.reg 1730), (.f32imm 1060205080)])) [e4_v1162 V])
@[expose]
def e4_v1164 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (((Wg0.fF (floatE (fmaI .rn true)) [(.reg 481),
            (.f32imm 1060205080), (.reg 1731)])) [V 481, e4_v1163 V])
@[expose]
def e4_v1165 (V : Nat → Value) : Value :=
  .pred (okPred (setpE (.ord .eq) true (e4_v1164 V) (.bits 32 (BitVec.ofNat 64 4286578688))))
@[expose]
def e4_v1166 (V : Nat → Value) : Value :=
  if predOf (e4_v1165 V) then opndVal V (.f32imm 2139095040) else e4_v1164 V

/-- The facts at pc 1162. -/
@[expose]
def e4_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (481, V 481),
  (482, V 482)
]

/-- The facts at pc 1167. -/
@[expose]
def e4_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (119, e4_v1165 V),
  (1730, e4_v1162 V),
  (1731, e4_v1163 V),
  (1732, e4_v1164 V),
  (1733, e4_v1166 V)
]

@[expose]
def e4_items0 : List WindowStep := [
  .fn (PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.lg2Op 1730 [482]) 1730
      [482] PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.lg2E,
  .fn ((Wg0.fOp (mulI true) 1731 [(.reg 1730), (.f32imm 1060205080)])) 1731 [1730]
      ((Wg0.fF (Wg0.mulL true) [(.reg 1730), (.f32imm 1060205080)])),
  .fn ((Wg0.fOp (fmaI .rn true) 1732 [(.reg 481), (.f32imm 1060205080), (.reg 1731)]))
      1732 [481, 1731] ((Wg0.fF (floatE (fmaI .rn true)) [(.reg 481),
          (.f32imm 1060205080), (.reg 1731)])),
  .base (.setp (.ord .eq) true 119 1732 4286578688),
  .base (.selp 1733 (.f32imm 2139095040) (.reg 1732) 119)
]

/-- The no-fault condition for `e4`. -/
@[expose]
def e4_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (e4_facts0 V)) e4_items0

theorem e4_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 5 1162 (e4_facts0 V) 1167
      (e4_facts1 V) (e4_cond V) :=
  certifiedWindow (items := e4_items0)
    (checkCodeSubpath Paths2.path_entry_106_ok 0 5)
    ⟨⟨w0SegFree 1162,
          rule_lg2 1162 rfl⟩,
     ⟨w0SegFree 1163,
         rule_mulF 1163 rfl rfl⟩,
     ⟨w0SegFree 1164,
         rule_fmaF 1164 rfl rfl⟩,
     ⟨w0SegFree 1165,
         rule_w0 1165 rfl⟩,
     ⟨w0SegFree 1166,
         rule_move 1166 rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-! ## `e5`: pcs 1189–1190 -/

@[expose]
def e5_op1190 : Op :=
  PTX.Op.move
      { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2956],
        srcs := [PTX.Opnd.imm 0] }
@[expose]
def e5_v1189 (V : Nat → Value) : Value :=
  .pred (okPred (setpE (.ord .eq) true (V 482) (.bits 32 (BitVec.ofNat 64 0))))
@[expose]
def e5_v1190 (_V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF e5_op1190 [] [])

/-- The facts at pc 1189. -/
@[expose]
def e5_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (482, V 482)
]

/-- The facts at pc 1191. -/
@[expose]
def e5_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (120, e5_v1189 V),
  (2956, e5_v1190 V)
]

@[expose]
def e5_items0 : List WindowStep := [
  .base (.setp (.ord .eq) true 120 482 0),
  .fn e5_op1190 2956 [] (coreF e5_op1190 [])
]

/-- The no-fault condition for `e5`. -/
@[expose]
def e5_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (e5_facts0 V)) e5_items0

theorem e5_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 2 1189 (e5_facts0 V) 1191
      (e5_facts1 V) (e5_cond V) :=
  certifiedWindow (items := e5_items0)
    (checkCodeSubpath Paths2.path_entry_110_ok 1 2)
    ⟨⟨w0SegFree 1189,
          rule_w0 1189 rfl⟩,
     ⟨w0SegFree 1190, rule_coreMov 1190 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-! ## `e6`: pcs 1192–1196 -/

@[expose]
def e6_v1192 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (subE true (V 2880) (V 481))
@[expose]
def e6_v1193 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (ex2E true (e6_v1192 V))
@[expose]
def e6_v1194 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (floatE (addI true) [V 482, e6_v1193 V])
@[expose]
def e6_v1195 (_V : Nat → Value) : Value :=
  (.bits 32 (BitVec.ofNat 64 1065353216))
@[expose]
def e6_v1196 (V : Nat → Value) : Value :=
  okVal (.bits 32 0) (
      ((Wg0.fF (approxE (divI true)) [(.reg 1744), (.reg 1743)])) [e6_v1195
        V, e6_v1194 V])

/-- The facts at pc 1192. -/
@[expose]
def e6_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (481, V 481),
  (482, V 482),
  (2880, V 2880)
]

/-- The facts at pc 1197. -/
@[expose]
def e6_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (1741, e6_v1192 V),
  (1742, e6_v1193 V),
  (1743, e6_v1194 V),
  (1744, e6_v1195 V),
  (2956, e6_v1196 V)
]

@[expose]
def e6_items0 : List WindowStep := [
  .base (.sub true 1741 2880 481),
  .base (.ex2 true 1742 1741),
  .base (.add true 1743 482 1742),
  .base (.movImm 1744 1065353216),
  .fn ((Wg0.fOp (divI true) 2956 [(.reg 1744), (.reg 1743)])) 2956 [1744, 1743]
      ((Wg0.fF (approxE (divI true)) [(.reg 1744), (.reg 1743)]))
]

/-- The no-fault condition for `e6`. -/
@[expose]
def e6_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (e6_facts0 V)) e6_items0

theorem e6_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 5 1192 (e6_facts0 V) 1197
      (e6_facts1 V) (e6_cond V) :=
  certifiedWindow (items := e6_items0)
    Paths2.path_entry_111_ok
    ⟨⟨w0SegFree 1192,
          rule_w0 1192 rfl⟩,
     ⟨w0SegFree 1193,
         rule_w0ex2 1193 rfl⟩,
     ⟨w0SegFree 1194,
         rule_w0 1194 rfl⟩,
     ⟨w0SegFree 1195,
         rule_move 1195 rfl⟩,
     ⟨w0SegFree 1196,
         rule_divF 1196 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

/-! ## `e7`: pcs 1199–1200 -/

@[expose]
def e7_op1200 : Op :=
  PTX.Op.move
      { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1809],
        srcs := [PTX.Opnd.imm 0] }
@[expose]
def e7_v1199 (V : Nat → Value) : Value :=
  joinValue (V 2956) (V 2956)
@[expose]
def e7_v1200 (_V : Nat → Value) : Value :=
  okVal (.bits 32 0) (coreF e7_op1200 [] [])

/-- The facts at pc 1199. -/
@[expose]
def e7_facts0 (V : Nat → Value) : List (Nat × Value) := [
  (2956, V 2956)
]

/-- The facts at pc 1201. -/
@[expose]
def e7_facts1 (V : Nat → Value) : List (Nat × Value) := [
  (3577, e7_v1199 V)
]

@[expose]
def e7_items0 : List WindowStep := [
  .base (.pack 3577 2956 2956),
  .fn e7_op1200 1809 [] (coreF e7_op1200 [])
]

/-- The no-fault condition for `e7`. -/
@[expose]
def e7_cond (V : Nat → Value) : Prop :=
  windowCond (lookupD (e7_facts0 V)) e7_items0

theorem e7_run (L : Launch) (g : Nat) (V : Nat → Value) :
    SegD PTX.Kernels.FlashMlaSparseDecodeH64.kernel
        PTX.Kernels.FlashMlaSparseDecodeH64.Assumptions.all L g 2 1199 (e7_facts0 V) 1201
      (e7_facts1 V) (e7_cond V) :=
  certifiedWindow (items := e7_items0)
    (checkCodeSubpath Paths2.path_entry_112_ok 2 2)
    ⟨⟨w0SegFree 1199,
          rule_move 1199 rfl⟩,
     ⟨w0SegFree 1200, rule_coreMov 1200 rfl rfl⟩,
     trivial⟩
    rfl (by kernel_rfl) rfl (by kernel_rfl) (by kernel_rfl)

end

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Gen

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

/-- The facts at the epilogue's first barrier (pc 1154) from the block's end values: the
zero-maximum predicate `%p138`, the masked maximum `%r23`, the masked sum `%r1269` (the run `e1`)
and the sink word. -/
@[expose]
def f_exit (V : Nat → Value) : List (Nat × Value) :=
  Gen.e1_facts1 V ++ [(2880, V 2880)]

/-- The values at the row-sum read's end (pc 1158): the facts of the barriers and the peer's
word (`%r1270`, id 1728). -/
@[expose]
def f_ex1 (V : Nat → Value) (pe : Value) : Nat → Value :=
  lookupD (f_exit V ++ [(1728, pe)])

/-- The facts after the row sum `%r24 = %r1269 + %r1270` (pc 1158): the sum (id 482), the
masked maximum (`%r23`, id 481) and the sink word. -/
@[expose]
def f_ew (V : Nat → Value) (pe : Value) : List (Nat × Value) :=
  Gen.e3_facts1 (f_ex1 V pe) ++ [(481, f_ex1 V pe 481), (2880, f_ex1 V pe 2880)]

/-- The facts at the LSE store (pc 1178): the LSE word `%r1275` (id 1733, the run `e4`: `lg2` of
the sum times `ln 2`, plus the maximum times `ln 2`, `+inf` where that is `-inf`) with the
intermediate words, and the facts of the final sum. -/
@[expose]
def f_lse (V : Nat → Value) (pe : Value) : List (Nat × Value) :=
  Gen.e4_facts1 (lookupD (f_ew V pe)) ++ f_ew V pe

/-- The factor word `%r2498` (id 2956) at the join of the zero-sum test (pc 1197): zero when the
sum is zero (the branch at pc 1191), else `1 / (sum + 2^(sink - maximum))` (the run `e6`). -/
@[expose]
def f_zj (V : Nat → Value) (pe : Value) : Value :=
  if predOf (Gen.e5_v1189 (lookupD (f_ew V pe))) then Gen.e5_v1190 (lookupD (f_ew V pe))
  else Gen.e6_v1196 (lookupD (f_ew V pe))

/-- The facts at the first output load (pc 1201): the factor, as the pair `%rd588`. -/
@[expose]
def f_fac (V : Nat → Value) (pe : Value) : List (Nat × Value) :=
  Gen.e7_facts1 (lookupD [(2956, f_zj V pe)])

/-- The registers of the words of output chunk `c` (the load's 64 destinations). -/
@[expose]
def eRegs (c : Nat) : List Nat := List.range' (outputChunk c).input 64

/-- The facts after output chunk `c`'s load (its wait): the factor pair and the loaded words `o`. -/
@[expose]
def f_ow (c : Nat) (V : Nat → Value) (pe : Value) (o : List Value) : List (Nat × Value) :=
  f_fac V pe ++ factsFrom (eRegs c) (lookupD ((eRegs c).zip o))

/-- The scaled words of output chunk `c` (its run's end facts: 32 packed bf16 pairs). -/
@[expose]
def es_out (c : Nat) (W : Nat → Value) : List (Nat × Value) := (outputChunk c).facts 4 W

/-- The facts at the staging stores of output chunk `c`: the packed words and the factor pair. -/
@[expose]
def f_os (c : Nat) (V : Nat → Value) (pe : Value) (o : List Value) : List (Nat × Value) :=
  es_out c (lookupD (f_ow c V pe o)) ++ f_fac V pe

/-- **The facts of the epilogue's sites** from the facts of the loop's end `V` and the block's
reads. -/
@[expose]
def wFe (V : Nat → Value) (s : Site) (b : Blk) : List (Nat × Value) :=
  match s with
  | .ebar0 => f_exit V
  | .lse => f_lse V b.pe
  | .wsv => f_ew V b.pe
  | .old _ => f_fac V b.pe
  | .oldw c => f_ow c.val V b.pe b.o
  | .ost2 c _ => f_os c.val V b.pe b.o
  | _ => []

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof PTX.Kernels.FlashMlaSparseDecodeH64

noncomputable section

/-- The scale's pair (`%rd254`, pcs 208–210): the low half of the dead pack of `%r9`, twice. -/
@[expose]
def scPair (x : BitVec 64) : Value :=
  joinValue (.bits (64 / 2) (truncBits (64 / 2) (x ||| (0 <<< 32))))
    (.bits (64 / 2) (truncBits (64 / 2) (x ||| (0 <<< 32))))

/-! The links of the chain's data facts, in chain order. -/

@[expose]
def f_set (x : BitVec 64) (sk : Value) : List (Nat × Value) :=
  [(467, .bits 32 x), (2880, sk)]

@[expose]
def s_sink (x : BitVec 64) (sk v : Value) : List (Nat × Value) :=
  f_set x sk ++ [932].zip [v]

@[expose]
def f_car (x : BitVec 64) (m l mx sk : Value) : List (Nat × Value) :=
  [(467, .bits 32 x), (3243, scPair x), (2950, m), (2955, l), (2885, mx),
    (2880, sk)]

@[expose]
def f_sld1F (x : BitVec 64) (m l mx sk : Value) (hi : List Value) : List (Nat × Value) :=
  f_car x m l mx sk ++ factsFrom hiRegs (lookupD (hiRegs.zip hi))

@[expose]
def f_sld1T (x : BitVec 64) (m l mx sk : Value) (lo : List Value) : List (Nat × Value) :=
  factsFrom loRegs (lookupD (loRegs.zip lo)) ++ f_car x m l mx sk

@[expose]
def f_sldw (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) : List (Nat × Value) :=
  factsFrom loRegs (lookupD (loRegs.zip lo)) ++ f_sld1F x m l mx sk hi

@[expose]
def s_vm (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  f_sldw x m l mx sk lo hi ++ [1002].zip [mw]

@[expose]
def m_vm (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  Gen.mask_facts4 (lookupD (s_vm x m l mx sk lo hi mw)) ++
    factsFrom
      [2886, 2887, 2888, 2889, 2890, 2891, 2892, 2893, 2894, 2895,
      2896, 2897, 2898, 2899, 2900, 2901, 2902, 2903, 2904, 2905,
      2906, 2907, 2908, 2909, 2910, 2911, 2912, 2913, 2914, 2915,
      2916, 2917, 467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (s_vm x m l mx sk lo hi mw))

/-- Between peer packs we keep the masked scores, unread low words, and carried statistics. -/
@[expose]
def peerPackLive (n : Nat) : List Nat :=
  (List.range 32).map PeerSum.word ++ List.range' (2886 + 4 * n) (32 - 4 * n) ++
    [467, 3243, 2950, 2955, 2885, 2880]

/-- Facts after `n` V5 peer-pack windows, starting with the mask window's facts. -/
@[expose]
def peerPacked (F : List (Nat × Value)) : Nat → List (Nat × Value)
  | 0 => F
  | k + 1 =>
    let V := lookupD (peerPacked F k)
    peerPackOutputs (2886 + 4 * k) (3177 + 8 * k) (4031 + k) V ++
      factsFrom (peerPackLive (k + 1)) V

@[expose]
def f_pst0 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  peerPacked (m_vm x m l mx sk lo hi mw) 1

@[expose]
def f_pst1 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  peerPacked (m_vm x m l mx sk lo hi mw) 2

@[expose]
def f_pst2 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  peerPacked (m_vm x m l mx sk lo hi mw) 3

@[expose]
def f_pst3 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  peerPacked (m_vm x m l mx sk lo hi mw) 4

@[expose]
def f_pst4 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  peerPacked (m_vm x m l mx sk lo hi mw) 5

@[expose]
def f_pst5 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  peerPacked (m_vm x m l mx sk lo hi mw) 6

@[expose]
def f_pst6 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  peerPacked (m_vm x m l mx sk lo hi mw) 7

@[expose]
def f_pst7 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  peerPacked (m_vm x m l mx sk lo hi mw) 8

@[expose]
def f_pld0 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value) :
    List (Nat × Value) :=
  pk476_facts1 (lookupD (f_pst7 x m l mx sk lo hi mw)) ++
    factsFrom
      [1011, 1012, 1013, 1014, 1015, 1016, 1018, 1019, 1020, 1021,
      1022, 1023, 1024, 1025, 1027, 1028, 1029, 1030, 1031, 1032,
      1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043,
      467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (f_pst7 x m l mx sk lo hi mw))

@[expose]
def s_pld0 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 : Value × Value) :
    List (Nat × Value) :=
  (f_pld0 x m l mx sk lo hi mw) ++ [(3146, p0.1), (3148, p0.2)]

@[expose]
def f_pld1 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 : Value × Value) :
    List (Nat × Value) :=
  PeerSum.outputs 0 (lookupD (s_pld0 x m l mx sk lo hi mw p0)) ++
    factsFrom
      [1015, 1016, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025,
      1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1036, 1037,
      1038, 1039, 1040, 1041, 1042, 1043, 467, 3243, 2950, 2955,
      2885, 2880]
      (lookupD (s_pld0 x m l mx sk lo hi mw p0))

@[expose]
def s_pld1 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 : Value × Value) :
    List (Nat × Value) :=
  (f_pld1 x m l mx sk lo hi mw p0) ++ [(3150, p1.1), (3152, p1.2)]

@[expose]
def f_pld2 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 : Value × Value) :
    List (Nat × Value) :=
  PeerSum.outputs 1 (lookupD (s_pld1 x m l mx sk lo hi mw p0 p1)) ++
    factsFrom
      [3242, 3247, 1020, 1021, 1022, 1023, 1024, 1025, 1027, 1028,
      1029, 1030, 1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039,
      1040, 1041, 1042, 1043, 467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (s_pld1 x m l mx sk lo hi mw p0 p1))

@[expose]
def s_pld2 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 : Value × Value) :
    List (Nat × Value) :=
  (f_pld2 x m l mx sk lo hi mw p0 p1) ++ [(3154, p2.1), (3156, p2.2)]

@[expose]
def f_pld3 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 : Value × Value) :
    List (Nat × Value) :=
  PeerSum.outputs 2 (lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2)) ++
    factsFrom
      [3252, 3256, 3242, 3247, 1024, 1025, 1027, 1028, 1029, 1030,
      1031, 1032, 1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041,
      1042, 1043, 467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (s_pld2 x m l mx sk lo hi mw p0 p1 p2))

@[expose]
def s_pld3 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 : Value × Value) :
    List (Nat × Value) :=
  (f_pld3 x m l mx sk lo hi mw p0 p1 p2) ++ [(3158, p3.1), (3160, p3.2)]

@[expose]
def f_pld4 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 : Value × Value) :
    List (Nat × Value) :=
  PeerSum.outputs 3 (lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3)) ++
    factsFrom
      [3260, 3264, 3252, 3256, 3242, 3247, 1029, 1030, 1031, 1032,
      1033, 1034, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043,
      467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (s_pld3 x m l mx sk lo hi mw p0 p1 p2 p3))

@[expose]
def s_pld4 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 : Value × Value) :
    List (Nat × Value) :=
  (f_pld4 x m l mx sk lo hi mw p0 p1 p2 p3) ++ [(3162, p4.1), (3164, p4.2)]

@[expose]
def f_pld5 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 : Value × Value) :
    List (Nat × Value) :=
  PeerSum.outputs 4 (lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4)) ++
    factsFrom
      [3268, 3272, 3260, 3264, 3252, 3256, 3242, 3247, 1033, 1034,
      1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 467, 3243,
      2950, 2955, 2885, 2880]
      (lookupD (s_pld4 x m l mx sk lo hi mw p0 p1 p2 p3 p4))

@[expose]
def s_pld5 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 : Value × Value) :
    List (Nat × Value) :=
  (f_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4) ++ [(3166, p5.1), (3168, p5.2)]

@[expose]
def f_pld6 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 : Value × Value) :
    List (Nat × Value) :=
  PeerSum.outputs 5 (lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5)) ++
    factsFrom
      [3276, 3280, 3268, 3272, 3260, 3264, 3252, 3256, 3242, 3247,
      1038, 1039, 1040, 1041, 1042, 1043, 467, 3243, 2950, 2955,
      2885, 2880]
      (lookupD (s_pld5 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5))

@[expose]
def s_pld6 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 : Value × Value) :
    List (Nat × Value) :=
  (f_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5) ++ [(3170, p6.1), (3172, p6.2)]

@[expose]
def f_pld7 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 : Value × Value) :
    List (Nat × Value) :=
  PeerSum.outputs 6 (lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6)) ++
    factsFrom
      [3284, 3288, 3276, 3280, 3268, 3272, 3260, 3264, 3252, 3256,
      3242, 3247, 1042, 1043, 467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (s_pld6 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6))

@[expose]
def s_pld7 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) :
    List (Nat × Value) :=
  (f_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6) ++ [(3174, p7.1), (3176, p7.2)]

@[expose]
def f_pld8 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) :
    List (Nat × Value) :=
  PeerSum.outputs 7 (lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)) ++
    factsFrom
      [3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272, 3260, 3264,
      3252, 3256, 3242, 3247, 467, 3243, 2950, 2955, 2885, 2880]
      (lookupD (s_pld7 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7))

@[expose]
def f_mst (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) :
    List (Nat × Value) :=
  Gen.rmax_facts2 (lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7)) ++
    factsFrom
      [3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272,
      3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2950, 2955,
      2885, 2880]
      (lookupD (f_pld8 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7))

@[expose]
def s_mld (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) :
    List (Nat × Value) :=
  (f_mst x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7) ++ [1110].zip [pm]

@[expose]
def f_vote (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) :
    List (Nat × Value) :=
  mld_facts1 (lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)) ++
    factsFrom
      [3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268, 3272,
      3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2950, 2955,
      2880]
      (lookupD (s_mld x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm))

@[expose]
def f_vh (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) :
    List (Nat × Value) :=
  (2951, .bits 32 (BitVec.ofNat 64 1065353216)) ::
    factsFrom
      [109, 479, 1112, 2885, 3300, 3304, 3292, 3296, 3284, 3288,
      3276, 3280, 3268, 3272, 3260, 3264, 3252, 3256, 3242, 3247,
      467, 3243, 2950, 2955, 2880]
      (lookupD (f_vote x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm))

@[expose]
def f_vt (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) :
    List (Nat × Value) :=
  vt_facts1 (lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm)) ++
    factsFrom
      [2885, 3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268,
      3272, 3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2955,
      2880]
      (lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm))

@[expose]
def f_join (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    List (Nat × Value) :=
  let V := (lookupD (f_vh x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm))
  [(2950, if vt then vt_v585 V else V 2950),
    (2951, if vt then vt_v584 V else V 2951)] ++
    factsFrom
      [2885, 3300, 3304, 3292, 3296, 3284, 3288, 3276, 3280, 3268,
      3272, 3260, 3264, 3252, 3256, 3242, 3247, 467, 3243, 2955,
      2880]
      V

@[expose]
def f_ost (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    List (Nat × Value) :=
  Gen.pw_facts4 (lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) ++
    factsFrom
      [2950, 2951, 2885, 467, 3243, 2880]
      (lookupD (f_join x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))

@[expose]
def f_fin (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    List (Nat × Value) :=
  factsFrom
      [2951, 467, 3243, 2950, 2955, 2885, 2880]
    (lookupD (f_ost x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt))

@[expose]
def f_a0 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    List (Nat × Value) :=
  (3565, joinValue ((lookupD (f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) 2951)
      (.bits 32 0)) ::
    (f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)

@[expose]
def f_blk (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) :
    List (Nat × Value) :=
  alpha_facts1 (lookupD (f_a0 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)) ++
    (f_fin x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)

@[expose]
def f_rldw0 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) (o : List Value) :
    List (Nat × Value) :=
  (f_blk x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) ++
    factsFrom (oRegs 0) (lookupD ((oRegs 0).zip o))

@[expose]
def f_rs0 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) (o : List Value) :
    List (Nat × Value) :=
  rs0_facts3 (lookupD (f_rldw0 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt o)) ++
    (f_blk x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)

@[expose]
def f_rldw1 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) (o : List Value) :
    List (Nat × Value) :=
  (f_blk x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) ++
    factsFrom (oRegs 1) (lookupD ((oRegs 1).zip o))

@[expose]
def f_rs1 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) (o : List Value) :
    List (Nat × Value) :=
  rs1_facts3 (lookupD (f_rldw1 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt o)) ++
    (f_blk x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)

@[expose]
def f_rldw2 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) (o : List Value) :
    List (Nat × Value) :=
  (f_blk x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) ++
    factsFrom (oRegs 2) (lookupD ((oRegs 2).zip o))

@[expose]
def f_rs2 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) (o : List Value) :
    List (Nat × Value) :=
  rs2_facts3 (lookupD (f_rldw2 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt o)) ++
    (f_blk x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)

@[expose]
def f_rldw3 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) (o : List Value) :
    List (Nat × Value) :=
  (f_blk x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt) ++
    factsFrom (oRegs 3) (lookupD ((oRegs 3).zip o))

@[expose]
def f_rs3 (x : BitVec 64) (m l mx sk : Value) (lo hi : List Value) (mw : Value)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Value × Value) (pm : Value) (vt : Bool) (o : List Value) :
    List (Nat × Value) :=
  rs3_facts3 (lookupD (f_rldw3 x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt o)) ++
    (f_blk x m l mx sk lo hi mw p0 p1 p2 p3 p4 p5 p6 p7 pm vt)

/-- The facts of a class of sites from the block's reads. -/
@[expose]
def wFc (x : BitVec 64) : Site → Blk → List (Nat × Value)
  | s, b => match s with
    | .sink => f_set x b.sk
    | .bar0 => f_car x b.m b.l b.mx b.sk
    | .sld false 1 => f_sld1F x b.m b.l b.mx b.sk b.hi
    | .sld true 1 => f_sld1T x b.m b.l b.mx b.sk b.lo
    | .sldw | .tcfb | .vm => f_sldw x b.m b.l b.mx b.sk b.lo b.hi
    | .pst k => peerPacked (m_vm x b.m b.l b.mx b.sk b.lo b.hi b.mw) (k.val + 1)
    | .bar1 => f_pst7 x b.m b.l b.mx b.sk b.lo b.hi b.mw
    | .pld 0 => f_pld0 x b.m b.l b.mx b.sk b.lo b.hi b.mw
    | .pld 1 => f_pld1 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0)
    | .pld 2 => f_pld2 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1)
    | .pld 3 => f_pld3 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2)
    | .pld 4 => f_pld4 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
    | .pld 5 => f_pld5 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4)
    | .pld 6 => f_pld6 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5)
    | .pld 7 => f_pld7 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6)
    | .mst => f_mst x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4)
        (b.pw 5) (b.pw 6) (b.pw 7)
    | .vote => f_vote x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm
    | .ost _ => f_ost x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt
    | .fpx => f_fin x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3) (b.pw 4)
        (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt
    | .rld _ => f_blk x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt
    | .rldw 0 => f_rldw0 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt b.o
    | .rldw 1 => f_rldw1 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt b.o
    | .rldw 2 => f_rldw2 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt b.o
    | .rldw 3 => f_rldw3 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt b.o
    | .rst 0 => f_rs0 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt b.o
    | .rst 1 => f_rs1 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt b.o
    | .rst 2 => f_rs2 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt b.o
    | .rst 3 => f_rs3 x b.m b.l b.mx b.sk b.lo b.hi b.mw (b.pw 0) (b.pw 1) (b.pw 2) (b.pw 3)
        (b.pw 4) (b.pw 5) (b.pw 6) (b.pw 7) b.pm b.vt b.o
    | s' => wFe (lookupD (f_car x b.m b.l b.mx b.sk)) s' b

/-- The class of a site: the set-up sites share the scale, the loop head's sites the carried
statistics. -/
@[expose]
def wcls : Site → Site
  | .lenA | .lenB | .bwait | .arrL => .sink
  | .wv | .wq | .tcfa | .sld _ 0 => .bar0
  | .bar2 | .arrV | .mld => .mst
  | .ost _ => .ost 0
  | .rsf | .rsfb | .arrS => .fpx
  | .est | .ebar1 | .eld => .ebar0
  | .efa => .wsv
  | .ost2 c _ => .ost2 c 0
  | .old _ | .ofpx _ | .obar _ | .oel _ | .otma _ => .old 0
  | .rld _ => .rld 0
  | .rstw c => .rst c
  | s => s

/-- **The facts of a site** from the scale's bits and the block's reads. -/
@[expose]
def wF (x : BitVec 64) (s : Site) (b : Blk) : List (Nat × Value) := wFc x (wcls s) b

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end

section

-- domain: consistent
public section

/-! # Lookups in the chain of data facts

The facts of a site are a run's end facts followed by the registers still live (`factsFrom`). A
register in `K` that is live and is no key of the run's facts keeps its value (`lk_frame`); a key
of the run's facts has its value (`lk_head`); a register that is no key of the two appended
pair of new words has the value of the facts before them (`lk_snoc2`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data
open PTX PTX.Proof

noncomputable section

theorem lookup_append_none {A B : List (Nat × Value)} {r : Nat} (h : A.lookup r = none) :
    (A ++ B).lookup r = B.lookup r := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨q, v⟩ := p
    by_cases e : r = q
    · subst e; simp [List.lookup] at h
    · have hb : (r == q) = false := by simpa using e
      simp only [List.cons_append, List.lookup, hb] at h ⊢
      exact ih h

theorem lookup_none_of_notin {A : List (Nat × Value)} {r : Nat} (h : r ∉ A.map Prod.fst) :
    A.lookup r = none := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨q, v⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hb : (r == q) = false := by simpa using h.1
    simp only [List.lookup, hb]
    exact ih h.2

theorem lookup_factsFrom_mem {live : List Nat} {V : Nat → Value} {r : Nat} (h : r ∈ live) :
    (factsFrom live V).lookup r = some (V r) := by
  induction live with
  | nil => cases h
  | cons q live ih =>
    by_cases e : r = q
    · subst e; simp [factsFrom]
    · have hm : r ∈ live := (List.mem_cons.mp h).resolve_left e
      have hb : (r == q) = false := by simpa using e
      simp only [factsFrom, List.map_cons, List.lookup, hb] at ih ⊢
      exact ih hm

/-- A live register that is no key of the run's facts keeps its value. -/
theorem lk_frame {A : List (Nat × Value)} {L : List Nat} {V : Nat → Value} {K : List Nat}
    (hsub : ∀ r ∈ K, r ∈ L) (hk : ∀ r ∈ K, r ∉ A.map Prod.fst) {r : Nat} (hr : r ∈ K) :
    lookupD (A ++ factsFrom L V) r = V r := by
  unfold lookupD
  rw [lookup_append_none (lookup_none_of_notin (hk r hr)), lookup_factsFrom_mem (hsub r hr)]
  rfl

/-- A key of the run's facts has its value. -/
theorem lk_head {A B : List (Nat × Value)} {r : Nat} {v : Value} (h : A.lookup r = some v) :
    lookupD (A ++ B) r = v := by
  unfold lookupD
  have : (A ++ B).lookup r = some v := by
    induction A with
    | nil => cases h
    | cons p A ih =>
      obtain ⟨q, w⟩ := p
      by_cases e : r = q
      · subst e; simpa [List.lookup] using h
      · have hb : (r == q) = false := by simpa using e
        simp only [List.cons_append, List.lookup, hb] at h ⊢
        exact ih h
  rw [this]; rfl

/-- Appended words change no other register. -/
theorem lk_snoc {F T : List (Nat × Value)} {r : Nat} (h : r ∉ T.map Prod.fst) :
    lookupD (F ++ T) r = lookupD F r := by
  have hT := lookup_none_of_notin h
  unfold lookupD
  have key : ∀ G : List (Nat × Value), (G ++ T).lookup r = G.lookup r := by
    intro G
    induction G with
    | nil => simpa using hT
    | cons p G ih =>
      obtain ⟨q, w⟩ := p
      by_cases e : r = q
      · subst e; simp [List.lookup]
      · have hb' : (r == q) = false := by simpa using e
        simp only [List.cons_append, List.lookup, hb'] at ih ⊢
        exact ih
  rw [key]

/-- A key of the appended words, not a key of the facts before them, has its value. -/
theorem lk_snoc_head {F T : List (Nat × Value)} {r : Nat} {v : Value} (hF : r ∉ F.map Prod.fst)
    (hT : T.lookup r = some v) : lookupD (F ++ T) r = v := by
  unfold lookupD
  rw [lookup_append_none (lookup_none_of_notin hF), hT]
  rfl

/-- A key of the run's facts has the value the run's facts give. -/
theorem lk_head' {A B : List (Nat × Value)} {r : Nat} (h : (A.lookup r).isSome = true) :
    lookupD (A ++ B) r = lookupD A r := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [lk_head hv]
  unfold lookupD; rw [hv]; rfl

/-- The register `s + c` of a zipped list holds the `c`th word. -/
theorem lookup_range_zip (s : Nat) : ∀ (hs : List Value) (c : Nat) (h : c < hs.length),
    ((List.range' s hs.length).zip hs).lookup (s + c) = some (hs[c]) := by
  intro hs
  induction hs generalizing s with
  | nil => intro c h; simp at h
  | cons a hs ih =>
    intro c h
    cases c with
    | zero => simp [List.range'_succ]
    | succ c =>
      have hne : (s + (c + 1) == s) = false := by simp
      rw [List.length_cons, List.range'_succ]
      simp only [List.zip_cons_cons, List.lookup, hne]
      have := ih (s + 1) c (by simpa using h)
      rw [show s + 1 + c = s + (c + 1) by omega] at this
      simpa using this

theorem lookup_isSome_of_mem {A : List (Nat × Value)} {r : Nat} (h : r ∈ A.map Prod.fst) :
    (A.lookup r).isSome = true := by
  induction A with
  | nil => simp at h
  | cons p A ih =>
    obtain ⟨q, w⟩ := p
    by_cases e : r = q
    · subst e; simp [List.lookup]
    · have hb : (r == q) = false := by simpa using e
      have hm : r ∈ A.map Prod.fst := by simpa [e] using h
      simp only [List.lookup, hb]
      exact ih hm

/-- A register that is a key of the run's facts has the run's value. -/
theorem lk_head_mem {A B : List (Nat × Value)} {r : Nat} (h : r ∈ A.map Prod.fst) :
    lookupD (A ++ B) r = lookupD A r :=
  lk_head' (lookup_isSome_of_mem h)

/-- A register that is no key of the first part has the second's value. -/
theorem lk_skip {A B : List (Nat × Value)} {r : Nat} (h : r ∉ A.map Prod.fst) :
    lookupD (A ++ B) r = lookupD B r := by
  unfold lookupD
  rw [lookup_append_none (lookup_none_of_notin h)]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Data

end
