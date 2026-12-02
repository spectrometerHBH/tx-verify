-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.InklingRelDecode.Proof.Cert.Paths0
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit

/-! ## Ref.PrologueV5Init -/

section

public section

/-! # The prologue's V5 steps: the twelve elections and mbarrier initializations

Warp 0 initializes the twelve mbarriers: before mbarrier `j` the four data warps elect a lane
(`elect.sync`, `Site.el j`), `p = (warp == 0) && elected` guards the `mbarrier.init` (`Site.init j`)
of the address `global_smem + mbarOff j`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section
set_option maxRecDepth 8192

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## The code of the elections -/

/-- The election's lane register (`%r204`, `%r206`, ..., `%r216`). -/
private def elDst (j : Fin 12) : Nat := if j.val = 0 then 665 else 666 + j.val

private def elIns : Fin 12 → Instr
  | 0 => Cert.Shard0.instr_elect_0 | 1 => Cert.Shard0.instr_elect_1
  | 2 => Cert.Shard0.instr_elect_2 | 3 => Cert.Shard0.instr_elect_3
  | 4 => Cert.Shard0.instr_elect_4 | 5 => Cert.Shard0.instr_elect_5
  | 6 => Cert.Shard0.instr_elect_6 | 7 => Cert.Shard0.instr_elect_7
  | 8 => Cert.Shard0.instr_elect_8 | 9 => Cert.Shard0.instr_elect_9
  | 10 => Cert.Shard0.instr_elect_10 | 11 => Cert.Shard0.instr_elect_11

private theorem el_code : ∀ j : Fin 12, kernel.code[Site.pc (.el j)]? = some (elIns j)
  | 0 => Cert.Shard0.code_elect_0 | 1 => Cert.Shard0.code_elect_1
  | 2 => Cert.Shard0.code_elect_2 | 3 => Cert.Shard0.code_elect_3
  | 4 => Cert.Shard0.code_elect_4 | 5 => Cert.Shard0.code_elect_5
  | 6 => Cert.Shard0.code_elect_6 | 7 => Cert.Shard0.code_elect_7
  | 8 => Cert.Shard0.code_elect_8 | 9 => Cert.Shard0.code_elect_9
  | 10 => Cert.Shard0.code_elect_10 | 11 => Cert.Shard0.code_elect_11

private theorem el_op (j : Fin 12) :
    (elIns j).op = .warp ⟨.elect, none, [some (elDst j), some (41 + j.val)], [],
      some (.imm (-1))⟩ := by
  fin_cases j <;> rfl

private def initIns : Fin 12 → Instr
  | 0 => Cert.Shard0.instr_mbarInit_0 | 1 => Cert.Shard0.instr_mbarInit_1
  | 2 => Cert.Shard0.instr_mbarInit_2 | 3 => Cert.Shard0.instr_mbarInit_3
  | 4 => Cert.Shard0.instr_mbarInit_4 | 5 => Cert.Shard0.instr_mbarInit_5
  | 6 => Cert.Shard0.instr_mbarInit_6 | 7 => Cert.Shard0.instr_mbarInit_7
  | 8 => Cert.Shard0.instr_mbarInit_8 | 9 => Cert.Shard0.instr_mbarInit_9
  | 10 => Cert.Shard0.instr_mbarInit_10 | 11 => Cert.Shard0.instr_mbarInit_11

private theorem init_code : ∀ j : Fin 12, kernel.code[Site.pc (.init j)]? = some (initIns j)
  | 0 => Cert.Shard0.code_mbarInit_0 | 1 => Cert.Shard0.code_mbarInit_1
  | 2 => Cert.Shard0.code_mbarInit_2 | 3 => Cert.Shard0.code_mbarInit_3
  | 4 => Cert.Shard0.code_mbarInit_4 | 5 => Cert.Shard0.code_mbarInit_5
  | 6 => Cert.Shard0.code_mbarInit_6 | 7 => Cert.Shard0.code_mbarInit_7
  | 8 => Cert.Shard0.code_mbarInit_8 | 9 => Cert.Shard0.code_mbarInit_9
  | 10 => Cert.Shard0.code_mbarInit_10 | 11 => Cert.Shard0.code_mbarInit_11

private theorem init_ins (j : Fin 12) :
    initIns j = ⟨some (26 + j.val, false), .mbarInit (613 + j.val) 0 (.imm 1)⟩ := by
  fin_cases j <;> rfl

/-- The local instructions from election `j` to the guarded initialization. -/
private def elPath : Fin 12 → List (Nat × Instr)
  | 0 => Cert.Paths0.path_entry_8 | 1 => Cert.Paths0.path_entry_9
  | 2 => Cert.Paths0.path_entry_10 | 3 => Cert.Paths0.path_entry_11
  | 4 => Cert.Paths0.path_entry_12 | 5 => Cert.Paths0.path_entry_13
  | 6 => Cert.Paths0.path_entry_14 | 7 => Cert.Paths0.path_entry_15
  | 8 => Cert.Paths0.path_entry_16 | 9 => Cert.Paths0.path_entry_17
  | 10 => Cert.Paths0.path_entry_18 | 11 => Cert.Paths0.path_entry_19

private theorem elPath_ok : ∀ j : Fin 12, checkCodeTable kernel (elPath j)
  | 0 => Cert.Paths0.path_entry_8_ok | 1 => Cert.Paths0.path_entry_9_ok
  | 2 => Cert.Paths0.path_entry_10_ok | 3 => Cert.Paths0.path_entry_11_ok
  | 4 => Cert.Paths0.path_entry_12_ok | 5 => Cert.Paths0.path_entry_13_ok
  | 6 => Cert.Paths0.path_entry_14_ok | 7 => Cert.Paths0.path_entry_15_ok
  | 8 => Cert.Paths0.path_entry_16_ok | 9 => Cert.Paths0.path_entry_17_ok
  | 10 => Cert.Paths0.path_entry_18_ok | 11 => Cert.Paths0.path_entry_19_ok

/-- The guarded initialization of mbarrier `j`, skipped. -/
private theorem initSkip (j : Fin 12) :
    checkCodeTable kernel (elPath j ++ [(Site.pc (.init j), initIns j)]) :=
  Step.checkCodeTable_append (elPath_ok j) (Step.checkCodeTable_cons (init_code j)
    Step.checkCodeTable_nil)

/-! ## The election steps -/

private theorem el_next_init {j : Fin 12} {a b c : Value} {e : Bool} {f : Value} {mask inst : Nat}
    {leader : Nat} (hw : (decide (g % L.block < 32) && (laneOf L g == leader)) = true) :
    next Q L g ⟨.el j, a, b, c, e, f⟩ ⟨Site.pc (.el j), .elect mask inst leader⟩ =
      some (some ⟨.init j, a, b, c, laneOf L g == leader, f⟩) := by
  simp [next, hw]

private theorem el_next_skip {j : Fin 12} {a b c : Value} {e : Bool} {f : Value} {mask inst : Nat}
    {leader : Nat} (hw : (decide (g % L.block < 32) && (laneOf L g == leader)) = false) :
    next Q L g ⟨.el j, a, b, c, e, f⟩ ⟨Site.pc (.el j), .elect mask inst leader⟩ =
      some (some ⟨afterInit j, a, b, c, laneOf L g == leader, f⟩) := by
  simp [next, hw]

set_option hygiene false in
/-- The walk from election `j` to its guarded initialization, and the concrete state there. -/
local macro "el_init" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  dsimp only [elPath, Cert.Paths0.path_entry_8, Cert.Paths0.path_entry_9,
    Cert.Paths0.path_entry_10, Cert.Paths0.path_entry_11, Cert.Paths0.path_entry_12,
    Cert.Paths0.path_entry_13, Cert.Paths0.path_entry_14, Cert.Paths0.path_entry_15,
    Cert.Paths0.path_entry_16, Cert.Paths0.path_entry_17, Cert.Paths0.path_entry_18,
    Cert.Paths0.path_entry_19]
  pwalk [h40, $ts,*]
  apply walk_nil
  refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, ?_⟩
  · refine ⟨coords_keep hco (by pkeep), request_keep hrq (by pkeep), ?_, ?_⟩
    · refine mbars_succ (by decide) hmb ?_ ?_ ?_
      · pval [$ts,*]
      · pword [mbarOff, $ts,*]
      · pkeepm
    · simp only [rInitG]
      pval []
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    exact ⟨(show Inv _ _ from ⟨hw.1, by simp [hw.2]⟩), payload_keep hpay h130 rfl rfl⟩))

set_option hygiene false in
/-- The walk from election `j` over its skipped initialization to the next site. -/
local macro "el_skip" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  dsimp only [elPath, initIns, Cert.Paths0.path_entry_8, Cert.Paths0.path_entry_9,
    Cert.Paths0.path_entry_10, Cert.Paths0.path_entry_11, Cert.Paths0.path_entry_12,
    Cert.Paths0.path_entry_13, Cert.Paths0.path_entry_14, Cert.Paths0.path_entry_15,
    Cert.Paths0.path_entry_16, Cert.Paths0.path_entry_17, Cert.Paths0.path_entry_18,
    Cert.Paths0.path_entry_19, Cert.Shard0.instr_mbarInit_0, Cert.Shard0.instr_mbarInit_1,
    Cert.Shard0.instr_mbarInit_2, Cert.Shard0.instr_mbarInit_3, Cert.Shard0.instr_mbarInit_4,
    Cert.Shard0.instr_mbarInit_5, Cert.Shard0.instr_mbarInit_6, Cert.Shard0.instr_mbarInit_7,
    Cert.Shard0.instr_mbarInit_8, Cert.Shard0.instr_mbarInit_9, Cert.Shard0.instr_mbarInit_10,
    Cert.Shard0.instr_mbarInit_11, List.cons_append, List.nil_append]
  pwalk [h40, hw, $ts,*]
  apply walk_nil
  refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, ?_⟩
  · simp only [afterInit, Regs, Fin.isValue, Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte]
    refine ⟨coords_keep hco (by pkeep), request_keep hrq (by pkeep), ?_⟩
    first
      | exact fun _ => mbars_succ (by decide) hmb (by pval [$ts,*]) (by pword [mbarOff, $ts,*])
          (by pkeepm)
      | exact mbars_succ (by decide) hmb (by pval [$ts,*]) (by pword [mbarOff, $ts,*])
          (by pkeepm)
  · exact ⟨by simp [Inv, afterInit], payload_keep hpay h130 rfl rfl⟩))

/-- The walks after election `j`, from the state the election leaves. -/
private def ElWalk (Q : Params) (L : Launch) (g : Nat) (w : Value) (j : Fin 12) : Prop :=
  ∀ {R0 regs : Nat → Option Value} {cf : Option Bool} {leader : Nat} {a b c : Value} {e : Bool}
    {f : Value}, Entry Q L g w R0 →
    Frame R0 ⟨Site.pc (.el j), regs, cf, 0, [], none⟩ →
    Coords L g ⟨Site.pc (.el j), regs, cf, 0, [], none⟩ →
    Request Q L g ⟨.el j, a, b, c, e, f⟩ ⟨Site.pc (.el j), regs, cf, 0, [], none⟩ →
    (j.val ≠ 0 → Mbars L j.val ⟨Site.pc (.el j), regs, cf, 0, [], none⟩) →
    (j.val ≠ 0 → regs 666 = some (u32 L.sharedBase)) →
    regs 40 = some (.pred (decide (tidOf L g < 32))) →
    Payload ⟨.el j, a, b, c, e, f⟩ → 130 ≤ Site.pc (.el j) →
    ((decide (g % L.block < 32) && (laneOf L g == leader)) = true →
      Walk L g (elPath j) ⟨Site.pc (.el j) + 1, toRegsOver [(41 + j.val,
        .pred (laneOf L g == leader)), (elDst j, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0,
        [], none⟩ (fun t' => AtD Q L g w ⟨.init j, a, b, c, laneOf L g == leader, f⟩ t' ∧
          inv L g ⟨.init j, a, b, c, laneOf L g == leader, f⟩)) ∧
    ((decide (g % L.block < 32) && (laneOf L g == leader)) = false →
      Walk L g (elPath j ++ [(Site.pc (.init j), initIns j)]) ⟨Site.pc (.el j) + 1,
        toRegsOver [(41 + j.val, .pred (laneOf L g == leader)),
          (elDst j, .bits 32 (BitVec.ofNat 64 leader))] regs, cf, 0, [], none⟩
        (fun t' => AtD Q L g w ⟨afterInit j, a, b, c, laneOf L g == leader, f⟩ t' ∧
          inv L g ⟨afterInit j, a, b, c, laneOf L g == leader, f⟩))

private theorem elWalk0 : ElWalk Q L g w 0 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    el_init []
  · intro hw
    el_skip []

private theorem elWalk1 : ElWalk Q L g w 1 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk2 : ElWalk Q L g w 2 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk3 : ElWalk Q L g w 3 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk4 : ElWalk Q L g w 4 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk5 : ElWalk Q L g w 5 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk6 : ElWalk Q L g w 6 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk7 : ElWalk Q L g w 7 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk8 : ElWalk Q L g w 8 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk9 : ElWalk Q L g w 9 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk10 : ElWalk Q L g w 10 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk11 : ElWalk Q L g w 11 := by
  intro R0 regs cf leader a b c e f hR hF hco hrq hmb hmb' h40 hpay h130
  constructor
  · intro hw
    have h666 := hmb' (by decide)
    el_init [h666]
  · intro hw
    have h666 := hmb' (by decide)
    el_skip [h666]

private theorem elWalk_all : ∀ j : Fin 12, ElWalk Q L g w j
  | 0 => elWalk0
  | 1 => elWalk1
  | 2 => elWalk2
  | 3 => elWalk3
  | 4 => elWalk4
  | 5 => elWalk5
  | 6 => elWalk6
  | 7 => elWalk7
  | 8 => elWalk8
  | 9 => elWalk9
  | 10 => elWalk10
  | 11 => elWalk11

/-- **Election `j`**: the elected lane of warp 0 goes to the initialization of mbarrier `j`, the
others skip it. -/
theorem step_el (j : Fin 12) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.el j, a, b, c, e, f⟩ := by
  refine stepAt_reach (el_code j) (by rw [el_op]; rfl) (fun _ => .inl (by fin_cases j <;> rfl))
    ?_
  intro t ev u ha hi hf
  rw [el_op] at hf
  obtain ⟨mask, inst, leader, rfl, rfl⟩ := elect_fires hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, hrq, hmb⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = Site.pc (.el j) := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h40, -⟩ := request_iff.mp hrq
  have hmb' : j.val ≠ 0 → regs 666 = some (u32 L.sharedBase) := fun h =>
    (mbars_iff.mp (hmb h)).1
  rw [next_setReg2_over]
  have h130 : 130 ≤ Site.pc (.el j) := by fin_cases j <;> decide
  obtain ⟨hinit, hskip⟩ := elWalk_all j hR hF hco hrq hmb hmb' h40 hi.2 h130
    (leader := leader)
  by_cases hw : (decide (g % L.block < 32) && (laneOf L g == leader)) = true
  · exact post_walk (el_next_init hw) (elPath_ok j) (hinit hw)
  · simp only [Bool.not_eq_true] at hw
    exact post_walk (el_next_skip hw) (initSkip j) (hskip hw)

/-- **Initialization `j`** (warp 0's elected lane): the next election, or the fence. -/
theorem step_init (j : Fin 12) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.init j, a, b, c, e, f⟩ := by
  refine stepAt_reach (init_code j) (by rw [init_ins]; rfl) (fun hi => .inr ⟨rfl, ?_, ?_⟩) ?_
  · show (initIns j).guard = some (regInitG j, false)
    rw [init_ins, rInitG]
  · obtain ⟨⟨h1, h2⟩, -⟩ := hi
    have h2' : e = true := h2
    simp only [guardVal, decide_eq_true h1, h2', Bool.and_self]
  intro t ev u ha hi hf
  rw [init_ins] at hf
  obtain rfl := init_fires hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hco, hrq, hmb, -⟩ := ha
  have h130 : 130 ≤ Site.pc (.init j) := by fin_cases j <;> decide
  refine .inr (.inl ⟨⟨afterInit j, a, b, c, e, f⟩, rfl, reach_here ⟨⟨R0, ?_, ?_, hacc,
    hfl, hR, hF, ?_⟩, ?_, payload_keep hi.2 h130 rfl rfl⟩⟩)
  · show t.pc + 1 = _
    rw [hpc]
    fin_cases j <;> rfl
  · show t.sub = _
    rw [hsub]
    fin_cases j <;> rfl
  · fin_cases j <;> first
      | exact ⟨hco, hrq, fun _ => hmb⟩
      | exact ⟨hco, hrq, hmb⟩
  · fin_cases j <;> exact trivial

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end
