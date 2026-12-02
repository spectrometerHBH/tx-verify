-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.ClearExcept
import Kernels.InklingRelDecode.Proof.Cert.Paths0
import Kernels.InklingRelDecode.Proof.Cert.Paths1
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit

/-! ## Ref.PrologueV5Scan -/

section

public section

/-! # The prologue's query scan and query loads (pcs 316 to 525)

The preload ends at pc 316 (`$L__BB0_26`), reached from the preload gate when the CTA preloads no
block and after the last copy of the last preloaded block. The code loads the token count, the
output and LSE bases, computes the softmax's TMEM column base and the 64 query addresses, and
zeroes the query halves (pcs 316 to 387); then each group of 16 guarded query loads (`Site.ldq`,
pcs 388 + 2 j, each but the last followed by a `mov` zeroing the next destination) runs when its
row is valid (`querySite`), and the store addresses follow (pcs 515 to 525). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section
set_option maxRecDepth 65536

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## The code of the query loads -/

/-- Query load `j`: `@%p ld.global.b16` of address register `2077 + j`, guarded by the row group's
predicate. -/
@[expose] def qLoad (j : Nat) : Instr :=
  ⟨some (81 + j / 16, false), .mem ⟨.load, some .global, .weak, none, .int .b 16, 1, .same, false,
    false, ⟨none, none, none, none, none⟩, ⟨.reg (2077 + j) 64, 0⟩,
    [some (if j = 0 then 198 else 199 + j)], [], false⟩⟩

/-- The `mov.u16` zeroing the destination of query load `j + 1`. -/
@[expose] def qMov (j : Nat) : Instr :=
  ⟨none, .move ⟨.scalar, .int .u 16, [some (200 + j)], [.reg 199]⟩⟩

private theorem q_code' : ∀ (n : Nat) (h : n < 64),
    kernel.code[Site.pc (.ldq ⟨n, h⟩)]? = some (qLoad n)
  | 0, _ => Cert.Shard0.code_load_10
  | 1, _ => Cert.Shard0.code_load_11
  | 2, _ => Cert.Shard0.code_load_12
  | 3, _ => Cert.Shard0.code_load_13
  | 4, _ => Cert.Shard0.code_load_14
  | 5, _ => Cert.Shard0.code_load_15
  | 6, _ => Cert.Shard0.code_load_16
  | 7, _ => Cert.Shard0.code_load_17
  | 8, _ => Cert.Shard0.code_load_18
  | 9, _ => Cert.Shard0.code_load_19
  | 10, _ => Cert.Shard0.code_load_20
  | 11, _ => Cert.Shard0.code_load_21
  | 12, _ => Cert.Shard0.code_load_22
  | 13, _ => Cert.Shard0.code_load_23
  | 14, _ => Cert.Shard0.code_load_24
  | 15, _ => Cert.Shard0.code_load_25
  | 16, _ => Cert.Shard0.code_load_26
  | 17, _ => Cert.Shard0.code_load_27
  | 18, _ => Cert.Shard0.code_load_28
  | 19, _ => Cert.Shard0.code_load_29
  | 20, _ => Cert.Shard0.code_load_30
  | 21, _ => Cert.Shard0.code_load_31
  | 22, _ => Cert.Shard0.code_load_32
  | 23, _ => Cert.Shard0.code_load_33
  | 24, _ => Cert.Shard0.code_load_34
  | 25, _ => Cert.Shard0.code_load_35
  | 26, _ => Cert.Shard0.code_load_36
  | 27, _ => Cert.Shard0.code_load_37
  | 28, _ => Cert.Shard0.code_load_38
  | 29, _ => Cert.Shard0.code_load_39
  | 30, _ => Cert.Shard0.code_load_40
  | 31, _ => Cert.Shard0.code_load_41
  | 32, _ => Cert.Shard0.code_load_42
  | 33, _ => Cert.Shard0.code_load_43
  | 34, _ => Cert.Shard0.code_load_44
  | 35, _ => Cert.Shard0.code_load_45
  | 36, _ => Cert.Shard0.code_load_46
  | 37, _ => Cert.Shard0.code_load_47
  | 38, _ => Cert.Shard0.code_load_48
  | 39, _ => Cert.Shard0.code_load_49
  | 40, _ => Cert.Shard0.code_load_50
  | 41, _ => Cert.Shard0.code_load_51
  | 42, _ => Cert.Shard0.code_load_52
  | 43, _ => Cert.Shard0.code_load_53
  | 44, _ => Cert.Shard0.code_load_54
  | 45, _ => Cert.Shard0.code_load_55
  | 46, _ => Cert.Shard0.code_load_56
  | 47, _ => Cert.Shard0.code_load_57
  | 48, _ => Cert.Shard0.code_load_58
  | 49, _ => Cert.Shard0.code_load_59
  | 50, _ => Cert.Shard0.code_load_60
  | 51, _ => Cert.Shard0.code_load_61
  | 52, _ => Cert.Shard0.code_load_62
  | 53, _ => Cert.Shard0.code_load_63
  | 54, _ => Cert.Shard0.code_load_64
  | 55, _ => Cert.Shard0.code_load_65
  | 56, _ => Cert.Shard0.code_load_66
  | 57, _ => Cert.Shard0.code_load_67
  | 58, _ => Cert.Shard0.code_load_68
  | 59, _ => Cert.Shard0.code_load_69
  | 60, _ => Cert.Shard0.code_load_70
  | 61, _ => Cert.Shard0.code_load_71
  | 62, _ => Cert.Shard1.code_load_72
  | 63, _ => Cert.Shard1.code_load_73
  | _ + 64, h => absurd h (by omega)

theorem q_code (j : Fin 64) : kernel.code[Site.pc (.ldq j)]? = some (qLoad j.val) :=
  q_code' j.val j.isLt

private theorem m_code' : ∀ (n : Nat) (_ : n < 63), kernel.code[389 + 2 * n]? = some (qMov n)
  | 0, _ => codeTable_getElem? Cert.Paths0.path_entry_51_ok (List.mem_singleton_self _)
  | 1, _ => codeTable_getElem? Cert.Paths0.path_entry_52_ok (List.mem_singleton_self _)
  | 2, _ => codeTable_getElem? Cert.Paths0.path_entry_53_ok (List.mem_singleton_self _)
  | 3, _ => codeTable_getElem? Cert.Paths0.path_entry_54_ok (List.mem_singleton_self _)
  | 4, _ => codeTable_getElem? Cert.Paths0.path_entry_55_ok (List.mem_singleton_self _)
  | 5, _ => codeTable_getElem? Cert.Paths0.path_entry_56_ok (List.mem_singleton_self _)
  | 6, _ => codeTable_getElem? Cert.Paths0.path_entry_57_ok (List.mem_singleton_self _)
  | 7, _ => codeTable_getElem? Cert.Paths0.path_entry_58_ok (List.mem_singleton_self _)
  | 8, _ => codeTable_getElem? Cert.Paths0.path_entry_59_ok (List.mem_singleton_self _)
  | 9, _ => codeTable_getElem? Cert.Paths0.path_entry_60_ok (List.mem_singleton_self _)
  | 10, _ => codeTable_getElem? Cert.Paths0.path_entry_61_ok (List.mem_singleton_self _)
  | 11, _ => codeTable_getElem? Cert.Paths0.path_entry_62_ok (List.mem_singleton_self _)
  | 12, _ => codeTable_getElem? Cert.Paths0.path_entry_63_ok (List.mem_singleton_self _)
  | 13, _ => codeTable_getElem? Cert.Paths0.path_entry_64_ok (List.mem_singleton_self _)
  | 14, _ => codeTable_getElem? Cert.Paths0.path_entry_65_ok (List.mem_singleton_self _)
  | 15, _ => codeTable_getElem? Cert.Paths0.path_entry_66_ok (List.mem_singleton_self _)
  | 16, _ => codeTable_getElem? Cert.Paths0.path_entry_67_ok (List.mem_singleton_self _)
  | 17, _ => codeTable_getElem? Cert.Paths0.path_entry_68_ok (List.mem_singleton_self _)
  | 18, _ => codeTable_getElem? Cert.Paths0.path_entry_69_ok (List.mem_singleton_self _)
  | 19, _ => codeTable_getElem? Cert.Paths0.path_entry_70_ok (List.mem_singleton_self _)
  | 20, _ => codeTable_getElem? Cert.Paths0.path_entry_71_ok (List.mem_singleton_self _)
  | 21, _ => codeTable_getElem? Cert.Paths0.path_entry_72_ok (List.mem_singleton_self _)
  | 22, _ => codeTable_getElem? Cert.Paths0.path_entry_73_ok (List.mem_singleton_self _)
  | 23, _ => codeTable_getElem? Cert.Paths0.path_entry_74_ok (List.mem_singleton_self _)
  | 24, _ => codeTable_getElem? Cert.Paths0.path_entry_75_ok (List.mem_singleton_self _)
  | 25, _ => codeTable_getElem? Cert.Paths0.path_entry_76_ok (List.mem_singleton_self _)
  | 26, _ => codeTable_getElem? Cert.Paths0.path_entry_77_ok (List.mem_singleton_self _)
  | 27, _ => codeTable_getElem? Cert.Paths0.path_entry_78_ok (List.mem_singleton_self _)
  | 28, _ => codeTable_getElem? Cert.Paths0.path_entry_79_ok (List.mem_singleton_self _)
  | 29, _ => codeTable_getElem? Cert.Paths0.path_entry_80_ok (List.mem_singleton_self _)
  | 30, _ => codeTable_getElem? Cert.Paths0.path_entry_81_ok (List.mem_singleton_self _)
  | 31, _ => codeTable_getElem? Cert.Paths0.path_entry_82_ok (List.mem_singleton_self _)
  | 32, _ => codeTable_getElem? Cert.Paths0.path_entry_83_ok (List.mem_singleton_self _)
  | 33, _ => codeTable_getElem? Cert.Paths0.path_entry_84_ok (List.mem_singleton_self _)
  | 34, _ => codeTable_getElem? Cert.Paths0.path_entry_85_ok (List.mem_singleton_self _)
  | 35, _ => codeTable_getElem? Cert.Paths0.path_entry_86_ok (List.mem_singleton_self _)
  | 36, _ => codeTable_getElem? Cert.Paths0.path_entry_87_ok (List.mem_singleton_self _)
  | 37, _ => codeTable_getElem? Cert.Paths0.path_entry_88_ok (List.mem_singleton_self _)
  | 38, _ => codeTable_getElem? Cert.Paths0.path_entry_89_ok (List.mem_singleton_self _)
  | 39, _ => codeTable_getElem? Cert.Paths0.path_entry_90_ok (List.mem_singleton_self _)
  | 40, _ => codeTable_getElem? Cert.Paths0.path_entry_91_ok (List.mem_singleton_self _)
  | 41, _ => codeTable_getElem? Cert.Paths0.path_entry_92_ok (List.mem_singleton_self _)
  | 42, _ => codeTable_getElem? Cert.Paths0.path_entry_93_ok (List.mem_singleton_self _)
  | 43, _ => codeTable_getElem? Cert.Paths0.path_entry_94_ok (List.mem_singleton_self _)
  | 44, _ => codeTable_getElem? Cert.Paths0.path_entry_95_ok (List.mem_singleton_self _)
  | 45, _ => codeTable_getElem? Cert.Paths0.path_entry_96_ok (List.mem_singleton_self _)
  | 46, _ => codeTable_getElem? Cert.Paths0.path_entry_97_ok (List.mem_singleton_self _)
  | 47, _ => codeTable_getElem? Cert.Paths0.path_entry_98_ok (List.mem_singleton_self _)
  | 48, _ => codeTable_getElem? Cert.Paths0.path_entry_99_ok (List.mem_singleton_self _)
  | 49, _ => codeTable_getElem? Cert.Paths0.path_entry_100_ok (List.mem_singleton_self _)
  | 50, _ => codeTable_getElem? Cert.Paths0.path_entry_101_ok (List.mem_singleton_self _)
  | 51, _ => codeTable_getElem? Cert.Paths0.path_entry_102_ok (List.mem_singleton_self _)
  | 52, _ => codeTable_getElem? Cert.Paths0.path_entry_103_ok (List.mem_singleton_self _)
  | 53, _ => codeTable_getElem? Cert.Paths0.path_entry_104_ok (List.mem_singleton_self _)
  | 54, _ => codeTable_getElem? Cert.Paths0.path_entry_105_ok (List.mem_singleton_self _)
  | 55, _ => codeTable_getElem? Cert.Paths0.path_entry_106_ok (List.mem_singleton_self _)
  | 56, _ => codeTable_getElem? Cert.Paths0.path_entry_107_ok (List.mem_singleton_self _)
  | 57, _ => codeTable_getElem? Cert.Paths0.path_entry_108_ok (List.mem_singleton_self _)
  | 58, _ => codeTable_getElem? Cert.Paths0.path_entry_109_ok (List.mem_singleton_self _)
  | 59, _ => codeTable_getElem? Cert.Paths0.path_entry_110_ok (List.mem_singleton_self _)
  | 60, _ => codeTable_getElem? Cert.Paths0.path_entry_111_ok (List.mem_singleton_self _)
  | 61, _ => codeTable_getElem? Cert.Paths0.path_entry_112_ok (List.mem_singleton_self _)
  | 62, _ => codeTable_getElem? Cert.Paths1.path_entry_113_ok (List.mem_singleton_self _)
  | _ + 63, h => absurd h (by omega)

theorem m_code (j : Fin 63) : kernel.code[389 + 2 * j.val]? = some (qMov j.val) :=
  m_code' j.val j.isLt

theorem m_plain : ∀ j : Fin 63, plainU (389 + 2 * j.val) (qMov j.val) = true := by decide

/-! ## The query states -/

/-- The registers of `Post5`. -/
abbrev post5Regs : List Nat :=
  [478, 479, 480, 610, 481, 482, 483, 484, 485, 636, 486, 487, 488, 490, 40, 81, 82, 83, 84, 666,
    613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 492, 493, 1912, 177, 533, 2024,
    2023, 491, 199, 489, 1951, 1952, 1953, 1954]

theorem lane_keep {t t' : TState} (h : QLanes Q L g d t)
    (hk : ∀ r, 2077 ≤ r → r < 2141 → t'.regs r = t.regs r) : QLanes Q L g d t' := by
  intro j
  have := h j
  rw [rLane] at this ⊢
  exact (hk _ (by omega) (by omega)).trans this

/-- A concrete state of the query part at `pc`: the frame and the registers of `Post5`. -/
@[expose] def QAt (Q : Params) (L : Launch) (g : Nat) (w : Value) (R0 : Nat → Option Value)
    (d : D) (pc : Nat) (t : TState) : Prop :=
  t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Entry Q L g w R0 ∧ Frame R0 t ∧
    Post5 Q L g w d t ∧ QLanes Q L g d t

section Q
variable {R0 : Nat → Option Value} {d : D}

theorem qat_pc {pc pc' : Nat} {t : TState} (he : pc = pc') (h : QAt Q L g w R0 d pc t) :
    QAt Q L g w R0 d pc' t := by subst he; exact h

/-- `Post5` and the frame survive a write of a prologue register outside `Post5`. -/
theorem qat_write {pc r : Nat} {v : Value} {t : TState} (hw : r ∈ prologueWrites)
    (hn : r ∉ post5Regs) (hl : r < 2077) (h : QAt Q L g w R0 d pc t) :
    QAt Q L g w R0 d (pc + 1) (PTX.next (setReg t r v)) := by
  obtain ⟨hpc, hs, ha, hf, hR, hF, ⟨hco, hrq, hmb, hpl, htl⟩, hql⟩ := h
  have hk : ∀ r' ∈ post5Regs, (PTX.next (setReg t r v)).regs r' = t.regs r' := fun r' hr' =>
    Function.update_of_ne (fun h => hn (by subst h; exact hr')) _ _
  have k : ∀ l : List Nat, (∀ r' ∈ l, r' ∈ post5Regs) →
      ∀ r' ∈ l, (PTX.next (setReg t r v)).regs r' = t.regs r' := fun l hl r' hr' =>
    hk r' (hl r' hr')
  refine ⟨by simp [PTX.next, setReg, hpc], hs, ha, hf, hR, fun r' hr' => ?_,
    ⟨coords_keep hco (k _ (by decide)), request_keep hrq (k _ (by decide)),
    mbars_keep hmb (k _ (by decide)), preload_keep hpl (k _ (by decide)),
    tail_keep htl (k _ (by decide))⟩, lane_keep hql fun r' h1 _ =>
      Function.update_of_ne (by omega) _ _⟩
  have hne : r' ≠ r := fun h => hr' (h ▸ hw)
  exact (Function.update_of_ne hne _ _).trans (hF r' hr')

theorem qat_skip {pc : Nat} {t : TState} (h : QAt Q L g w R0 d pc t) :
    QAt Q L g w R0 d (pc + 1) (skip t) := by
  obtain ⟨hpc, -, -, hf, hR, hF, hp5⟩ := h
  exact ⟨by simp [skip, hpc], rfl, rfl, hf, hR, hF, hp5⟩

/-- The query guard of row group `k`. -/
theorem qat_guard {pc : Nat} {t : TState} (k : Fin 4) (h : QAt Q L g w R0 d pc t) :
    t.regs (81 + k.val) = some (.pred (queryOn (g % L.block) k.val d)) := by
  obtain ⟨-, -, -, -, -, -, ⟨-, hrq, -⟩, -⟩ := h
  have := hrq.2.2.2.2.2.2.2.2.2.2.2.2.1 k
  rwa [rQry] at this

theorem qmov_write (j : Nat) (hj : j < 63) : 200 + j ∈ prologueWrites ∧ 200 + j ∉ post5Regs := by
  refine ⟨?_, by simp only [post5Regs, List.mem_cons, List.not_mem_nil, or_false]; omega⟩
  rw [writes_eq]
  revert j
  decide

theorem qload_write (j : Nat) (hj : j < 64) :
    (if j = 0 then 198 else 199 + j) ∈ prologueWrites ∧
      (if j = 0 then 198 else 199 + j) ∉ post5Regs := by
  refine ⟨?_, by simp only [post5Regs, List.mem_cons, List.not_mem_nil, or_false]; split <;> omega⟩
  rw [writes_eq]
  revert j
  decide

/-- A skipped query load. -/
theorem qskip (j : Fin 64) {t : TState} (h : QAt Q L g w R0 d (388 + 2 * j.val) t)
    (hg : queryOn (g % L.block) (j.val / 16) d = false) :
    Reach L g t (QAt Q L g w R0 d (389 + 2 * j.val)) := by
  have hr := qat_guard ⟨j.val / 16, by omega⟩ h
  rw [hg] at hr
  refine walk_reach (Step.checkCodeTable_cons (q_code j) Step.checkCodeTable_nil)
    (walk_skip h.1 h.2.2.2.1 hr rfl (walk_nil (qat_pc (by omega) (qat_skip h))))

/-- The `mov` after query load `j`. -/
theorem qmov (j : Fin 63) {t : TState} (h : QAt Q L g w R0 d (389 + 2 * j.val) t) :
    Reach L g t (QAt Q L g w R0 d (390 + 2 * j.val)) := by
  obtain ⟨hw, hn⟩ := qmov_write j.val j.isLt
  refine walk_reach (Step.checkCodeTable_cons (m_code j) Step.checkCodeTable_nil)
    (walk_write h.1 (m_plain j) h.2.2.2.1 rfl
      (fun u1 hu1 => local_move_shape rfl rfl (by simp) hu1) fun v => walk_nil ?_)
  exact qat_pc (by omega) (qat_write hw hn (by omega) h)

/-- Skipped query loads `j` to `j + n - 1`. -/
theorem qskips (n : Nat) : ∀ (j : Nat) {t : TState}, j + n < 64 →
    (∀ i, j ≤ i → i < j + n → queryOn (g % L.block) (i / 16) d = false) →
    QAt Q L g w R0 d (388 + 2 * j) t → Reach L g t (QAt Q L g w R0 d (388 + 2 * (j + n))) := by
  induction n with
  | zero => intro j t _ _ h; exact reach_here h
  | succ n ih =>
    intro j t hj hg h
    refine reach_trans (reach_mono (fun t1 h1 => ?_) (qskip ⟨j, by omega⟩ h (hg j le_rfl
      (by omega))))
    refine reach_trans (reach_mono (fun t2 h2 => ?_) (qmov ⟨j, by omega⟩ h1))
    have := ih (j + 1) (by omega) (fun i h1 h2 => hg i (by omega) (by omega))
      (qat_pc (by simp; omega) h2)
    exact reach_mono (fun t3 h3 => qat_pc (by omega) h3) this

end Q

/-- The state at pc 316, where the preload ends: the frame and the registers of the preload. -/
@[expose] def At316 (Q : Params) (L : Launch) (g : Nat) (w : Value) (R0 : Nat → Option Value)
    (d : D) (t : TState) : Prop :=
  t.pc = 316 ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Entry Q L g w R0 ∧ Frame R0 t ∧
    Coords L g t ∧ Request Q L g d t ∧ Mbars L 12 t ∧ Preload Q L g d t

private theorem trunc64 (x : BitVec 64) : truncBits 64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, BitVec.toNat_ofNat, Nat.mod_mod]
  exact Nat.mod_eq_of_lt x.isLt

/-- An integer instruction writing a register whose value no later state names. -/
local macro "pw_any" : tactic => `(tactic| (
  apply walk_write
  · rfl
  · decide
  · rfl
  · rfl
  · intro u1 hu1
    exact local_int_shape rfl rfl rfl hu1
  intro _
  pnorm))

/-- Read a register through an overlay and match the evaluation lemma's operand. -/
local macro "prd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (pread [$ts,*] <;> try exact rfl))

theorem qLaneN_eq (d : D) (j : Nat) : qLaneN Q L g d j =
    qPtrN Q L g d (j / 16) + 16 * (g % L.block % 8) + (2 * (j % 16 % 8) + 128 * (j % 16 / 8)) :=
  rfl

set_option hygiene false in
/-- A query load address, by the numbers. -/
local macro "plane" : tactic => `(tactic| (
  rw [qLaneN_eq]
  simp only [b64, Option.some.injEq, Value.bits.injEq, true_and, Nat.reduceDiv, Nat.reduceMod,
    Nat.reduceMul, Nat.reduceAdd]
  generalize qPtrN Q L g d 0 = P0 at *
  generalize qPtrN Q L g d 1 = P1 at *
  generalize qPtrN Q L g d 2 = P2 at *
  generalize qPtrN Q L g d 3 = P3 at *
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, tidOf]
  omega))

set_option linter.unusedSimpArgs false in
/-- **The scan** (pcs 316 to 387): the token count, the output and LSE bases, the TMEM column base,
the query addresses and the zero halves. -/
theorem scan50 (hp : Pre Q L m) {R0 : Nat → Option Value} {d : D} {t : TState}
    (h : At316 Q L g w R0 d t) : Reach L g t (QAt Q L g w R0 d 388) := by
  obtain ⟨hpc, hs, ha, hf, hR, hF, hco, hrq, hmb, hpl⟩ := h
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 316 := hpc
  obtain rfl : sub = 0 := hs
  obtain rfl : acc = [] := ha
  obtain rfl : fault = none := hf
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, -, h463, -⟩ := entry_regs (regs := regs) hR hF
  have h25 : L.params "_rel_verify_kernel_param_25" = some (BitVec.ofNat 64 Q.nTok) :=
    hp.paramNTok
  have h11 : L.params "_rel_verify_kernel_param_11" = some (BitVec.ofNat 64 Q.lseBase) :=
    hp.paramLse
  have h10 : L.params "_rel_verify_kernel_param_10" = some (BitVec.ofNat 64 Q.oBase) :=
    hp.paramO
  refine walk_reach Cert.Paths0.path_entry_50_ok ?_
  dsimp only [Cert.Paths0.path_entry_50]
  rw [regs_over' regs]
  iterate 3 pwalk_step [h25, h11, h10, DType.width]
  refine walk_det _ rfl (by decide) rfl rfl (fun u1 hu => by
    have hrule : (Op.int ⟨.add, .int .s 32, false, [some 491], [.reg 463, .imm 256]⟩).rule =
        some .threadInt := rfl
    simp only [execLocal, hrule] at hu
    exact add_base (v := w) (by pread [h463]) (by decide) hu) ?_
  pnorm
  have hqp := (request_iff.mp hrq).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨h489, hptr⟩ := hqp
  rw [rLaneCol] at h489
  change regs 489 = _ at h489
  have h1951 := hptr 0
  have h1952 := hptr 1
  have h1953 := hptr 2
  have h1954 := hptr 3
  simp only [rQPtr, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, Nat.reduceAdd] at h1951 h1952 h1953 h1954
  pwalk_step []
  pex_step (ex_mulwu (k := 2) (by prd [h489, b32]) (by decide))
  pex_step (ex_add64 (by prd [h1951, b64]) (by prd []))
  iterate 15 pex_step (ex_add64i (by prd []))
  pex_step (ex_add64 (by prd [h1952, b64]) (by prd []))
  iterate 15 pex_step (ex_add64i (by prd []))
  pex_step (ex_add64 (by prd [h1953, b64]) (by prd []))
  iterate 15 pex_step (ex_add64i (by prd []))
  pex_step (ex_add64 (by prd [h1954, b64]) (by prd []))
  iterate 15 pex_step (ex_add64i (by prd []))
  iterate 2 pwalk_step [Nat.reduceEqDiff]
  apply walk_nil
  refine ⟨rfl, rfl, rfl, rfl, hR, by pframe hF, ⟨coords_keep hco (by pkeep),
    request_keep hrq (by pkeep), mbars_keep hmb (by pkeep), preload_keep hpl (by pkeep), ?_⟩,
    ?_⟩
  · rw [tail_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · pval []
    · pval [trunc64]
    · pval [trunc64]
    · pval []
    · pval []
      rfl
  · intro j
    rw [rLane]
    fin_cases j <;> (pread []; plane)

/-- The swizzle of the query stores' lane base (pcs 515 to 519), by evaluation. -/
private theorem swz_eval : ∀ t : Fin 256, truncBits 32 (truncBits 32 (truncBits 32
    (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 4)).toNat then 0 else truncBits 32
      (BitVec.ofNat 64 (t.val % 2 ^ 32) <<< (truncBits 32 (BitVec.ofInt 64 4)).toNat)) &&&
    truncBits 32 (BitVec.ofInt 64 2032)) ^^^ truncBits 32 (truncBits 32
    (if 32 ≤ (truncBits 32 (BitVec.ofInt 64 1)).toNat then 0 else truncBits 32
      (BitVec.ofNat 64 (t.val % 2 ^ 32) <<< (truncBits 32 (BitVec.ofInt 64 1)).toNat)) &&&
    truncBits 32 (BitVec.ofInt 64 112))) = BitVec.ofNat 64 (qSwz t.val) := by decide +kernel

private theorem qswz_lt : ∀ t : Fin 256, qSwz t.val < 2048 := by decide +kernel

set_option linter.unusedSimpArgs false in
/-- The store addresses (pcs 515 to 525) and the first store. -/
theorem qstores {R0 : Nat → Option Value} {d : D} {t : TState} (htid : g % L.block < 256)
    (h : QAt Q L g w R0 d 515 t) :
    Reach L g t (AtR Q L g w R0 {d with site := .stq 0 0}) := by
  obtain ⟨hpc, hs, ha, hf, hR, hF, ⟨hco, hrq, hmb, hpl, htl⟩, -⟩ := h
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 515 := hpc
  obtain rfl : sub = 0 := hs
  obtain rfl : acc = [] := ha
  obtain rfl : fault = none := hf
  replace hF : ∀ r, r ∉ prologueWrites → regs r = R0 r := hF
  obtain ⟨-, h462, -⟩ := entry_regs (regs := regs) hR hF
  have h666 : regs 666 = some (u32 L.sharedBase) := (mbars_iff.mp hmb).1
  refine walk_reach Cert.Paths1.path_entry_114_ok ?_
  dsimp only [Cert.Paths1.path_entry_114]
  rw [regs_over' regs]
  pwalk [h462, h666, u32, Nat.reduceEqDiff]
  apply walk_nil
  have hs := qswz_lt ⟨_, htid⟩
  refine ⟨rfl, rfl, rfl, rfl, hR, by pframe hF, ⟨coords_keep hco (by pkeep),
    request_keep hrq (by pkeep), mbars_keep hmb (by pkeep), preload_keep hpl (by pkeep),
    tail_keep htl (by pkeep)⟩, ?_, ?_⟩
  all_goals
    first | rw [rQBase] | rw [rStq]
    pval []
    rw [swz_eval ⟨_, htid⟩]
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt, qStoreAddr,
      qGroup, tidOf, Int.reduceToNat, Int.reduceMod, Nat.cast_ofNat, Fin.isValue, Fin.val_zero]
      at hs ⊢
    omega

section Groups
variable {R0 : Nat → Option Value} {d : D}

/-- The successor states of the query part. -/
abbrev QGoal (Q : Params) (L : Launch) (g : Nat) (w : Value) (d : D) (s : Site) (t : TState) :
    Prop :=
  AtD Q L g w {d with site := s} t ∧ inv L g {d with site := s}

theorem qgoal_ldq (j : Fin 64) {t : TState} (h : QAt Q L g w R0 d (Site.pc (.ldq j)) t)
    (hq : queryOn (g % L.block) (j.val / 16) d = true) (hpay : Payload d)
    (h130 : 130 ≤ d.site.pc) : QGoal Q L g w d (.ldq j) t :=
  ⟨⟨R0, h⟩, hq, payload_keep hpay h130 rfl rfl⟩

theorem qgoal_stq {t : TState} (htid : g % L.block < 256) (h : QAt Q L g w R0 d 515 t)
    (hpay : Payload d)
    (h130 : 130 ≤ d.site.pc) : Reach L g t (QGoal Q L g w d (.stq 0 0)) :=
  reach_mono (fun _ ha => ⟨⟨R0, ha⟩, trivial, payload_keep hpay h130 rfl rfl⟩) (qstores htid h)

theorem fg3 {t : TState} (htid : g % L.block < 256) (h : QAt Q L g w R0 d 484 t)
    (hpay : Payload d)
    (h130 : 130 ≤ d.site.pc) :
    Reach L g t (QGoal Q L g w d (querySite (g % L.block) d 3)) := by
  by_cases hq : queryOn (g % L.block) 3 d = true
  · have hs : querySite (g % L.block) d 3 = .ldq 48 := by simp [querySite, hq]
    rw [hs]
    exact reach_here (qgoal_ldq 48 h hq hpay h130)
  · have hq' : queryOn (g % L.block) 3 d = false := by simpa using hq
    have hs : querySite (g % L.block) d 3 = .stq 0 0 := by simp [querySite, hq']
    rw [hs]
    refine reach_trans (reach_mono (fun t1 h1 => ?_) (qskips 15 48 (by omega)
      (fun i h1 h2 => by rw [show i / 16 = 3 by omega]; exact hq') h))
    exact reach_trans (reach_mono (fun t2 h2 => qgoal_stq htid h2 hpay h130)
      (qskip 63 h1 hq'))

theorem fg_succ (k : Nat) (hk : k < 3) {t : TState}
    (h : QAt Q L g w R0 d (388 + 32 * k) t) (hpay : Payload d) (h130 : 130 ≤ d.site.pc)
    (hnext : ∀ t', QAt Q L g w R0 d (388 + 32 * (k + 1)) t' →
      Reach L g t' (QGoal Q L g w d (querySite (g % L.block) d (k + 1)))) :
    Reach L g t (QGoal Q L g w d (querySite (g % L.block) d k)) := by
  by_cases hq : queryOn (g % L.block) k d = true
  · have hs : querySite (g % L.block) d k = .ldq ⟨16 * k, by omega⟩ := by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals simp_all [querySite]
    rw [hs]
    exact reach_here (qgoal_ldq ⟨16 * k, by omega⟩ (qat_pc (by simp [Site.pc]; omega) h)
      (by simpa [show 16 * k / 16 = k by omega] using hq) hpay h130)
  · have hq' : queryOn (g % L.block) k d = false := by simpa using hq
    have hs : querySite (g % L.block) d k = querySite (g % L.block) d (k + 1) := by
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals simp_all [querySite]
    rw [hs]
    refine reach_trans (reach_mono (fun t1 h1 => hnext t1 (qat_pc (by omega) h1))
      (qskips 16 (16 * k) (by omega) (fun i h1 h2 => by
        rw [show i / 16 = k by omega]; exact hq') (qat_pc (by omega) h)))

theorem fg (k : Nat) (hk : k < 4) {t : TState} (htid : g % L.block < 256)
    (h : QAt Q L g w R0 d (388 + 32 * k) t) (hpay : Payload d) (h130 : 130 ≤ d.site.pc) :
    Reach L g t (QGoal Q L g w d (querySite (g % L.block) d k)) := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact fg_succ 0 (by omega) h hpay h130 fun t1 h1 => fg_succ 1 (by omega) h1 hpay h130
      fun t2 h2 => fg_succ 2 (by omega) h2 hpay h130 fun t3 h3 => fg3 htid h3 hpay h130
  · exact fg_succ 1 (by omega) h hpay h130
      fun t2 h2 => fg_succ 2 (by omega) h2 hpay h130 fun t3 h3 => fg3 htid h3 hpay h130
  · exact fg_succ 2 (by omega) h hpay h130 fun t3 h3 => fg3 htid h3 hpay h130
  · exact fg3 htid h hpay h130

end Groups

/-- **From the end of the preload to the first query load or the first store.** -/
theorem reach_query (hp : Pre Q L m) {R0 : Nat → Option Value} {d : D} {t : TState}
    (h : At316 Q L g w R0 d t) (hpay : Payload d) (h130 : 130 ≤ d.site.pc) :
    Reach L g t (fun t' => AtD Q L g w {d with site := querySite (g % L.block) d 0} t' ∧
      inv L g {d with site := querySite (g % L.block) d 0}) :=
  reach_trans (reach_mono (fun _ h1 => fg 0 (by omega)
    (by rw [hp.block]; exact Nat.mod_lt _ (by decide)) h1 hpay h130) (scan50 hp h))

/-! ## The query loads -/

/-- **Query load `j`**: the next load of its group, the first valid load of a later group, or the
first store. -/
theorem step_ldq (hp : Pre Q L m) (j : Fin 64) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.ldq j, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := qLoad j.val) (q_code j) rfl
    (fun hi => .inr ⟨rfl, by show _ = some (guardAt _, false); rw [guard_ldq, rQry]; rfl,
      hi.1⟩) ?_
  intro t ev u ha hi hf
  obtain ⟨acc, bs, rfl, rfl⟩ := load_fires rfl rfl rfl rfl rfl rfl hf
  have htid : g % L.block < 256 := by rw [hp.block]; exact Nat.mod_lt _ (by decide)
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  have hq0 : QAt Q L g w R0 ⟨.ldq j, a, b, c, e, f⟩ (388 + 2 * j.val) t :=
    ⟨hpc, hsub, hacc, hfl, hR, hF, hr⟩
  obtain ⟨pc, regs, cf, sub, acc', fault⟩ := t
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc' = [] := hacc
  cases hv : rebuild 3 bs with
  | error f' => exact post_fault rfl (afterLoad_fault hv)
  | ok v =>
    obtain ⟨hw, hn⟩ := qload_write j.val j.isLt
    have hq1 := qat_write (v := v) hw hn (by split <;> omega) hq0
    have hu : afterLoad ⟨pc, regs, cf, 0, [], fault⟩ [if j.val = 0 then 198 else 199 + j.val] bs =
        PTX.next (setReg ⟨pc, regs, cf, 0, [], fault⟩ (if j.val = 0 then 198 else 199 + j.val)
          v) := by
      rw [afterLoad_ok rfl rfl hv]; rfl
    refine post_walk (d' := ⟨afterQuery ⟨.ldq j, a, b, c, e, f⟩ (g % L.block) j, a, b, c, e, f⟩)
      rfl Step.checkCodeTable_nil fun _ => ?_
    show Reach L g (afterLoad _ [if j.val = 0 then 198 else 199 + j.val] bs) _
    rw [hu]
    have h130 : 130 ≤ (Site.ldq j).pc := by simp only [Site.pc]; omega
    have hpay := hi.2
    by_cases h63 : j.val = 63
    · have hs : afterQuery ⟨.ldq j, a, b, c, e, f⟩ (g % L.block) j = .stq 0 0 := by
        simp [afterQuery, h63]
      rw [hs]
      exact qgoal_stq htid (qat_pc (by omega) hq1) hpay h130
    · refine reach_trans (reach_mono (fun t1 h1 => ?_) (qmov ⟨j.val, by omega⟩
        (qat_pc (by dsimp only; omega) hq1)))
      by_cases hb : (j.val + 1) % 16 = 0
      · have hs : afterQuery ⟨.ldq j, a, b, c, e, f⟩ (g % L.block) j =
            querySite (g % L.block) ⟨.ldq j, a, b, c, e, f⟩ ((j.val + 1) / 16) := by
          simp [afterQuery, hb, show j.val + 1 < 64 by omega]
        rw [hs]
        exact fg _ (by omega) htid (qat_pc (by simp; omega) h1) hpay h130
      · have hs : afterQuery ⟨.ldq j, a, b, c, e, f⟩ (g % L.block) j =
            .ldq ⟨j.val + 1, by omega⟩ := by
          simp [afterQuery, hb, show j.val + 1 < 64 by omega]
        rw [hs]
        refine reach_here (qgoal_ldq ⟨j.val + 1, by omega⟩ (qat_pc (by simp [Site.pc]; omega) h1)
          ?_ hpay h130)
        have := hi.1
        rwa [show (j.val + 1) / 16 = j.val / 16 by omega]

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end
