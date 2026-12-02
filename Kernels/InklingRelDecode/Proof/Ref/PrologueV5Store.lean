-- SPDX-License-Identifier: Apache-2.0
module

public import Lemmas.V5.Cert.TypedRun
public import Lemmas.Hw.Register.EventRegFrame
import Lemmas.Hw.Cluster.Unit
import Kernels.InklingRelDecode.Proof.Cert.Paths1
public import Kernels.InklingRelDecode.Proof.Ref.PrologueKit

/-! ## Ref.PrologueV5Store -/

section

public section

/-! # The prologue's V5 steps: the query stores and the hand-off

Eight `st.shared.v4.b32` (`Site.stq i j`, one sub-step per element) store the query rows; the
proxy fence (`Site.fnc1`), the role word (`Site.st8`) and the block counts (`Site.st9 j`) follow,
then `barrier.sync 1` (`Site.bar18`) and the softmax's `setmaxnreg` (`Site.exit`). -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue
open PTX PTX.V5 PTX.V5.Core PTX.V5.Cert
open Proof.Prologue
open Proof.Prologue.Control (D)

noncomputable section
set_option maxRecDepth 8192

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {m : Mem0}

/-! ## The code of the stores -/

private def storeIns : Fin 8 → Instr
  | 0 => Cert.Shard1.instr_store_0 | 1 => Cert.Shard1.instr_store_1
  | 2 => Cert.Shard1.instr_store_2 | 3 => Cert.Shard1.instr_store_3
  | 4 => Cert.Shard1.instr_store_4 | 5 => Cert.Shard1.instr_store_5
  | 6 => Cert.Shard1.instr_store_6 | 7 => Cert.Shard1.instr_store_7

private theorem store_code : ∀ (i : Fin 8) (j : Fin 4),
    kernel.code[Site.pc (.stq i j)]? = some (storeIns i)
  | 0, _ => Cert.Shard1.code_store_0 | 1, _ => Cert.Shard1.code_store_1
  | 2, _ => Cert.Shard1.code_store_2 | 3, _ => Cert.Shard1.code_store_3
  | 4, _ => Cert.Shard1.code_store_4 | 5, _ => Cert.Shard1.code_store_5
  | 6, _ => Cert.Shard1.code_store_6 | 7, _ => Cert.Shard1.code_store_7

private theorem store_shape (i : Fin 8) :
    ∃ a, storeIns i = ⟨none, .mem a⟩ ∧ a.kind = .store ∧ a.srcs.length = 4 ∧
      (Op.mem a).isLocal = false := by
  fin_cases i <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- The local instructions after store `i` (`i < 7`). -/
private def storePath : Fin 8 → List (Nat × Instr)
  | 0 => Cert.Paths1.path_entry_115 | 1 => Cert.Paths1.path_entry_116
  | 2 => Cert.Paths1.path_entry_117 | 3 => Cert.Paths1.path_entry_118
  | 4 => Cert.Paths1.path_entry_119 | 5 => Cert.Paths1.path_entry_120
  | 6 => Cert.Paths1.path_entry_121 | 7 => []

private theorem storePath_ok : ∀ i : Fin 8, checkCodeTable kernel (storePath i)
  | 0 => Cert.Paths1.path_entry_115_ok | 1 => Cert.Paths1.path_entry_116_ok
  | 2 => Cert.Paths1.path_entry_117_ok | 3 => Cert.Paths1.path_entry_118_ok
  | 4 => Cert.Paths1.path_entry_119_ok | 5 => Cert.Paths1.path_entry_120_ok
  | 6 => Cert.Paths1.path_entry_121_ok | 7 => Step.checkCodeTable_nil

private theorem regs_over (regs : Nat → Option Value) : regs = toRegsOver [] regs := rfl

/-- The walk after the last element of store `i`. -/
private def StoreWalk (Q : Params) (L : Launch) (g : Nat) (w : Value) (i : Fin 8) : Prop :=
  ∀ {R0 regs : Nat → Option Value} {cf : Option Bool} {a b c : Value} {e : Bool} {f : Value},
    Entry Q L g w R0 → Frame R0 ⟨Site.pc (.stq i 3) + 1, regs, cf, 0, [], none⟩ →
    Regs Q L g w ⟨.stq i 3, a, b, c, e, f⟩ ⟨Site.pc (.stq i 3) + 1, regs, cf, 0, [], none⟩ →
    Payload ⟨.stq i 3, a, b, c, e, f⟩ →
    Walk L g (storePath i) ⟨Site.pc (.stq i 3) + 1, toRegsOver [] regs, cf, 0, [], none⟩
      (fun t' => AtD Q L g w ⟨afterStore i 3, a, b, c, e, f⟩ t' ∧
        inv L g ⟨afterStore i 3, a, b, c, e, f⟩)

set_option hygiene false in
local macro "store_walk" : tactic => `(tactic| (
  intro R0 regs cf a b c e f hR hF hr hpay
  obtain ⟨⟨hco, hrq, hmb, hpl, htl⟩, h791, -⟩ := hr
  rw [rQBase] at h791
  change regs 791 = _ at h791
  simp only [storePath, Cert.Paths1.path_entry_115, Cert.Paths1.path_entry_116,
    Cert.Paths1.path_entry_117, Cert.Paths1.path_entry_118, Cert.Paths1.path_entry_119,
    Cert.Paths1.path_entry_120, Cert.Paths1.path_entry_121]
  pwalk [h791]
  apply walk_nil
  refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ⟨coords_keep hco (by pkeep),
    request_keep hrq (by pkeep), mbars_keep hmb (by pkeep), preload_keep hpl (by pkeep),
    tail_keep htl (by pkeep)⟩, ?_, ?_⟩, trivial, payload_keep hpay (by simp [Site.pc]) rfl rfl⟩
  · rw [rQBase]; pval [h791]
  · rw [rStq]
    pval [h791]
    apply BitVec.eq_of_toNat_eq
    simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt, qStoreAddr,
      qGroup, Int.reduceToNat, Int.reduceMod, Nat.cast_ofNat, Fin.isValue, Fin.val_zero]
    omega))

set_option linter.unusedSimpArgs false in
private theorem storeWalk0 : StoreWalk Q L g w 0 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk1 : StoreWalk Q L g w 1 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk2 : StoreWalk Q L g w 2 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk3 : StoreWalk Q L g w 3 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk4 : StoreWalk Q L g w 4 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk5 : StoreWalk Q L g w 5 := by store_walk
set_option linter.unusedSimpArgs false in
private theorem storeWalk6 : StoreWalk Q L g w 6 := by store_walk
private theorem storeWalk7 : StoreWalk Q L g w 7 := by
  intro R0 regs cf a b c e f hR hF hr hpay
  apply walk_nil
  exact ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr.1⟩, trivial,
    payload_keep hpay (by simp [Site.pc]) rfl rfl⟩

private theorem storeWalk_all : ∀ i : Fin 8, StoreWalk Q L g w i
  | 0 => storeWalk0 | 1 => storeWalk1 | 2 => storeWalk2 | 3 => storeWalk3
  | 4 => storeWalk4 | 5 => storeWalk5 | 6 => storeWalk6 | 7 => storeWalk7

/-- **Element `j` of store `i`**: the next element, or the next store (the fence after the
last). -/
theorem step_stq (i : Fin 8) (j : Fin 4) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.stq i j, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hk, hlen, hloc⟩ := store_shape i
  refine stepAt_reach (store_code i j) (by rw [hins]; exact hloc) (fun _ => .inl (by rw [hins])) ?_
  intro t ev u ha hi hf
  rw [hins] at hf
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : sub = j.val := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  obtain rfl : pc = Site.pc (.stq i j) := hpc
  have h130 : 130 ≤ Site.pc (.stq i j) := by simp only [Site.pc]; omega
  by_cases hj : j.val + 1 < 4
  · have hn : next Q L g ⟨.stq i j, a, b, c, e, f⟩ ev =
        some (some ⟨.stq i ⟨j.val + 1, hj⟩, a, b, c, e, f⟩) := by
      simp [next, afterStore, hj]
    have hu : PTX.afterStore ⟨Site.pc (.stq i j), regs, cf, j.val, [], none⟩ mm.srcs =
        ⟨Site.pc (.stq i ⟨j.val + 1, hj⟩), regs, cf, j.val + 1, [], none⟩ := by
      simp [PTX.afterStore, hlen, hj, Site.pc]
    rw [hu]
    exact .inr (.inl ⟨_, hn, reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr⟩, trivial,
      payload_keep hi.2 h130 rfl rfl⟩⟩)
  · have hj3 : j = 3 := Fin.ext (by simp; omega)
    subst hj3
    have hn : next Q L g ⟨.stq i 3, a, b, c, e, f⟩ ev =
        some (some ⟨afterStore i 3, a, b, c, e, f⟩) := by
      simp [next]
    have hu : PTX.afterStore ⟨Site.pc (.stq i 3), regs, cf, (3 : Fin 4).val, [], none⟩
        mm.srcs =
        ⟨Site.pc (.stq i 3) + 1, regs, cf, 0, [], none⟩ := by
      simp [PTX.afterStore, hlen]
    rw [hu, regs_over regs]
    exact post_walk hn (storePath_ok i) (storeWalk_all i hR hF hr hi.2)

/-! ## The hand-off -/

theorem step_fnc1 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.fnc1, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := Cert.Shard1.instr_fence_1) Cert.Shard1.code_fence_1 rfl
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  rw [tmpl_fence_proxy Cert.Shard1.code_fence_1 Cert.Shard1.code_fence_1] at hf
  obtain ⟨-, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 569 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  exact .inr (.inl ⟨_, rfl, reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr⟩, trivial,
    payload_keep hi.2 (by simp [Site.pc]) rfl rfl⟩⟩)

private theorem store8_shape : ∃ a, Cert.Shard1.instr_store_8 = ⟨none, .mem a⟩ ∧
    a.kind = .store ∧ a.srcs.length = 1 ∧ (Op.mem a).isLocal = false :=
  ⟨_, rfl, rfl, rfl, rfl⟩

private theorem store9_shape : ∃ a, Cert.Shard1.instr_store_9 = ⟨none, .mem a⟩ ∧
    a.kind = .store ∧ a.srcs.length = 2 ∧ (Op.mem a).isLocal = false :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem step_st8 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.st8, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hk, hlen, hloc⟩ := store8_shape
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ Cert.Shard1.code_store_8) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 570 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  have hu : PTX.afterStore ⟨570, regs, cf, 0, [], none⟩ mm.srcs = ⟨571, regs, cf, 0, [], none⟩ := by
    simp [PTX.afterStore, hlen]
  rw [hu]
  exact .inr (.inl ⟨_, rfl, reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr⟩, trivial,
    payload_keep hi.2 (by simp [Site.pc]) rfl rfl⟩⟩)

theorem step_st9 (j : Fin 2) (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.st9 j, a, b, c, e, f⟩ := by
  obtain ⟨mm, hins, hk, hlen, hloc⟩ := store9_shape
  refine stepAt_reach (ins := ⟨none, .mem mm⟩) (hins ▸ Cert.Shard1.code_store_9) hloc
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  obtain ⟨_, _, -, rfl⟩ := fires_st hk hf
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 571 := hpc
  obtain rfl : sub = j.val := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  fin_cases j
  · have hu : PTX.afterStore ⟨571, regs, cf, 0, [], none⟩ mm.srcs =
        ⟨571, regs, cf, 1, [], none⟩ := by
      simp [PTX.afterStore, hlen]
    rw [hu]
    exact .inr (.inl ⟨_, rfl, reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr⟩, trivial,
      payload_keep hi.2 (by simp [Site.pc]) rfl rfl⟩⟩)
  · obtain ⟨hco, hrq, hmb, hpl, htl⟩ := hr
    have h666 : regs 666 = some (u32 L.sharedBase) := (mbars_iff.mp hmb).1
    refine post_walk rfl Cert.Paths1.path_entry_122_ok ?_
    simp only [PTX.afterStore, hlen, Nat.reduceAdd, lt_self_iff_false, ↓reduceIte]
    rw [regs_over regs]
    simp only [Cert.Paths1.path_entry_122]
    pwalk [h666]
    apply walk_nil
    refine ⟨⟨R0, rfl, rfl, rfl, rfl, hR, by pframe hF, ?_⟩, trivial,
      payload_keep hi.2 (by simp [Site.pc]) rfl rfl⟩
    refine ⟨⟨coords_keep hco (by pkeep), request_keep hrq (by pkeep), mbars_keep hmb (by pkeep),
      preload_keep hpl (by pkeep), tail_keep htl (by pkeep)⟩, ?_⟩
    rw [final_iff]
    pword [h666]

theorem step_bar18 (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.bar18, a, b, c, e, f⟩ := by
  refine stepAt_reach (ins := Cert.Shard1.instr_bar_18) Cert.Shard1.code_bar_18 rfl
    (fun _ => .inl rfl) ?_
  intro t ev u ha hi hf
  rw [tmpl_bar_sync Cert.Shard1.code_bar_18 Cert.Shard1.code_bar_18
    (readBits_imm (n := 1) (by decide)) (by decide)] at hf
  obtain ⟨-, hu⟩ := hf
  obtain rfl := Option.some.inj hu
  obtain ⟨R0, hpc, hsub, hacc, hfl, hR, hF, hr⟩ := ha
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  obtain rfl : pc = 573 := hpc
  obtain rfl : sub = 0 := hsub
  obtain rfl : acc = [] := hacc
  obtain rfl : fault = none := hfl
  exact .inr (.inl ⟨_, rfl, reach_here ⟨⟨R0, rfl, rfl, rfl, rfl, hR, hF, hr⟩, trivial,
    payload_keep hi.2 (by simp [Site.pc]) rfl rfl⟩⟩)

theorem step_exit (a b c : Value) (e : Bool) (f : Value) :
    StepAtR Q L g w ⟨.exit, a, b, c, e, f⟩ :=
  stepAt_reach (ins := Cert.Shard1.instr_setMaxReg_1) Cert.Shard1.code_setMaxReg_1 rfl
    (fun _ => .inl rfl) fun _ _ _ => .inl rfl

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.Prologue

end

end
