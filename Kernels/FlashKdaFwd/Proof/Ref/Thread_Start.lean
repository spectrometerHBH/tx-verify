-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.FlashKdaFwd.Proof.Ref.Thread_Code
import Kernels.FlashKdaFwd.Proof.Ref.ParamNamesObjects
import Kernels.FlashKdaFwd.Proof.Ref.ParamNamesLaunch
import Kernels.FlashKdaFwd.Proof.Cert.Paths0
import Kernels.FlashKdaFwd.Proof.Cert.Regs
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Step.Combinators

section

public section

/-! # The entry of the thread machine, and its launch facts

From a thread's first state, local steps reach its first site with the file `init` states
(`start`). The launch facts the machine needs (`Launched`: the scalar parameters the code loads
and two fields of by-value parameter objects) follow from the specification's precondition
(`Launched.of_pre`), so the step obligations and the entry need the precondition only. -/

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.PCC PTX.PCC.Arith32

noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {L : Launch} {g : Nat}

/-- A field of four bytes the launch gives as an integer is supplied. -/
theorem supplied_of_intBytes {x : Nat} {p : String} (h : intBytes x 128 p L) :
    V5.Core.ParamSupplied L p 128 (32 / 8) :=
  fun k hk => ⟨_, h k hk⟩

/-- **The launch facts of the thread machine hold under the specification's precondition.** -/
theorem Launched.of_pre {P : Params} {mem0 : Mem0} (h : Pre P L mem0) : Launched L where
  param := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by rw [paramName_11]; exact h.paramOutput⟩
    · exact ⟨_, by rw [paramName_12]; exact h.paramTokens⟩
    · exact ⟨_, by rw [paramName_13]; exact h.paramHeads⟩
    · exact ⟨_, by rw [paramName_15]; exact h.paramOffsets⟩
    · exact ⟨_, by rw [paramName_16]; exact h.paramTiles⟩
  obj := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, by rw [paramName_0]; exact h.object0, by decide, by decide⟩
    · exact ⟨_, _, by rw [paramName_10]; exact h.object10, by decide, by decide⟩
  bytes := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rw [paramName_0]; exact supplied_of_intBytes h.scaleV
    · rw [paramName_10]; exact supplied_of_intBytes h.scaleOut

/-- A thread's first site is a first event: sub-step 0. -/
theorem init_sub (L : Launch) (g : Nat) : (init L g).site.sub = 0 := by
  simp only [init, entry]
  split_ifs <;> rfl

/-- A thread's first site is a first event: an empty accumulator. -/
theorem init_acc (L : Launch) (g : Nat) : (init L g).site.acc = [] := by
  simp only [init, entry]
  split_ifs <;> rfl

section EntryPath
open PTX.PCC.Arith32 PTX.V5.Cert

set_option maxRecDepth 100000

private def beforeRole (L : Launch) (R : Nat → Option Value) : Nat → Option Value :=
  toRegsOver [(2262, .bits 64 (r64 (paramBits L 15)))] R

private def atRole (L : Launch) (g : Nat) (R : Nat → Option Value) : Nat → Option Value :=
  let tid := sreg ((L.tidOf g).get .x)
  toRegsOver [(5, .pred (scmpi .lt .u tid 160)), (4, .pred (scmpi .lt .u tid 128)),
    (308, .bits 32 (shru tid 5)), (307, .bits 32 tid),
    (2247, .bits 64 (r64 (r64 (paramBits L 15))))] (beforeRole L R)

private theorem roleSetup (L : Launch) (g : Nat) (R : Nat → Option Value) (cf : Option Bool) :
    execPath Assumptions.all L g ((Paths0.path_entry_0.drop 12).take 5)
      ⟨12, beforeRole L R, cf, 0, [], none⟩ = some ⟨17, atRole L g R, cf, 0, [], none⟩ := by
  change some _ = some _
  congr 1
  simp only [PTX.next, setReg, atRole]
  congr 1
  funext r
  simp only [toRegsOver_cons, toRegsOver_nil, Function.update, beq_iff_eq]
  have hs : ¬ (truncBits 32 (BitVec.ofInt 64 5)).toNat ≥ 32 := by decide
  simp only [DType.width, DType.kind?, scmpi, shru, i32, r32, r64,
    V5.Core.truncBits_idem, hs, ↓reduceIte]
  split_ifs <;> subst_vars <;> rfl

private def rolePath (compute load : Bool) : List (Nat × Instr) :=
  Paths0.path_entry_0.drop 17 ++ if compute then Paths0.path_entry_4
    else Paths0.path_entry_1 ++ if load then Paths0.path_entry_2 else []

private def roleInputs (compute load : Bool) (R : Nat → Option Value) : Nat → Option Value :=
  toRegsOver [(5, .pred load), (4, .pred compute)] R

private def roleEnd (L : Launch) (g : Nat) (R : Nat → Option Value) (cf : Option Bool)
    (compute load : Bool) : TState :=
  (execPath Assumptions.all L g (rolePath compute load)
    ⟨17, roleInputs compute load R, cf, 0, [], none⟩).getD {}

private theorem roleExec (L : Launch) (g : Nat) (R : Nat → Option Value) (cf : Option Bool)
    (compute load : Bool) :
    execPath Assumptions.all L g (rolePath compute load)
      ⟨17, roleInputs compute load R, cf, 0, [], none⟩ =
      some (roleEnd L g R cf compute load) := by
  cases compute <;> cases load <;> rfl

private theorem roleFacts (L : Launch) (g : Nat) (R : Nat → Option Value) (cf : Option Bool)
    (hR : PTX.Proof.Holds R (factsAt 11 (init L g))) :
    let tid := sreg ((L.tidOf g).get .x)
    let c := scmpi .lt .u tid 128
    let a := scmpi .lt .u tid 160
    V5.Cert.At (roleEnd L g (atRole L g R) cf c a) (init L g).site.pc (facts (init L g)) := by
  dsimp only
  cases hc : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 128 <;>
    cases ha : scmpi .lt .u (sreg ((L.tidOf g).get .x)) 160
  all_goals
    simp only [init, entry, hc, ha, sel, Bool.false_eq_true, ↓reduceIte]
    simp only [scmpi_eq_setp, cmpLit, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, hR⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hR⟩

private theorem roleLoad {L : Launch} {g : Nat} (hL : Launched L) (R : Nat → Option Value)
    (cf : Option Bool) :
    execPath Assumptions.all L g ((Paths0.path_entry_0.drop 11).take 1)
      ⟨11, R, cf, 0, [], none⟩ = some ⟨12, beforeRole L R, cf, 0, [], none⟩ := by
  refine execPath_step (t1 := ⟨12, beforeRole L R, cf, 0, [], none⟩) rfl ?_ rfl
  refine execInstr_unguarded rfl rfl ?_
  change (match L.params (paramName 15) with
    | some v => Except.ok (PTX.next (setReg ⟨11, R, cf, 0, [], none⟩ 2262 (.bits 64 (r64 v))))
    | none => Except.error Fault.badParam) = Except.ok ⟨12, beforeRole L R, cf, 0, [], none⟩
  rw [hL.p15]
  change Except.ok (PTX.next (setReg ⟨11, R, cf, 0, [], none⟩ 2262
    (.bits 64 (r64 (paramBits L 15))))) = Except.ok ⟨12, beforeRole L R, cf, 0, [], none⟩
  rw [setReg_over]
  rfl

private theorem entrySliceCode (offset len : Nat) :
    checkCodeTable kernel ((Paths0.path_entry_0.drop offset).take len) := by
  have h := congrArg (fun entries => (entries.drop offset).take len) Paths0.path_entry_0_ok
  simpa only [checkCodeTable, List.map_take, List.map_drop] using h

private theorem roleCode (c a : Bool) : checkCodeTable kernel (rolePath c a) := by
  have h₀ : checkCodeTable kernel (Paths0.path_entry_0.drop 17) := by
    have h := congrArg (List.drop 17) Paths0.path_entry_0_ok
    simpa only [checkCodeTable, List.map_drop] using h
  apply V5.Step.checkCodeTable_append h₀
  cases c
  · cases a
    · exact Paths0.path_entry_1_ok
    · exact V5.Step.checkCodeTable_append Paths0.path_entry_1_ok Paths0.path_entry_2_ok
  · exact Paths0.path_entry_4_ok

private theorem startV5 {L : Launch} {g : Nat} (hL : Launched L) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      V5.Cert.At t (init L g).site.pc (facts (init L g)) := by
  let path := Paths0.path_entry_0.take 11
  let t := (execPath Assumptions.all L g path {}).getD {}
  have he : execPath Assumptions.all L g path {} = some t := by kernel_rfl
  have ht : V5.Cert.At t 11 (factsAt 11 (init L g)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals (repeat' first | rfl | constructor)
  have hstart := V5.Core.run_rtg (runPath_generic (entrySliceCode 0 11) he)
  have hload := roleLoad (g := g) hL t.regs t.cf
  have ht11 : t = ⟨11, t.regs, t.cf, 0, [], none⟩ := rfl
  rw [← ht11] at hload
  have hprefix := V5.Core.run_rtg (runPath_generic (entrySliceCode 11 1) hload)
  have hsetup := V5.Core.run_rtg (runPath_generic (entrySliceCode 12 5)
    (roleSetup L g t.regs t.cf))
  let tid := sreg ((L.tidOf g).get .x)
  let c := scmpi .lt .u tid 128
  let a := scmpi .lt .u tid 160
  let R := atRole L g t.regs
  have hrole := roleExec L g R t.cf c a
  have hi : roleInputs c a R = R := toRegsOver_eq_of_holds ⟨rfl, rfl, trivial⟩
  rw [hi] at hrole
  have hlast := V5.Core.run_rtg (runPath_generic (roleCode c a) hrole)
  exact ⟨_, ((hstart.trans hprefix).trans hsetup).trans hlast,
    roleFacts L g t.regs t.cf ht.2.2.2.2⟩

end EntryPath

set_option maxRecDepth 100000 in
/-- The entry loads the parameters, then follows the certified path for the thread's role. -/
theorem start (hL : Launched L) (_hg : g < L.threads) :
    ∃ t, Relation.ReflTransGen (Tau kernel Assumptions.all L g) {} t ∧
      (code L g).AtD (code L g).init t ∧ (code L g).inv (code L g).init := by
  obtain ⟨t, hr, ht⟩ := startV5 (g := g) hL
  have holds (F : List (Nat × Value)) (h : V5.Cert.Holds t.regs F) : Holds t.regs F := by
    induction F with
    | nil => trivial
    | cons _ _ ih => exact ⟨h.1, ih h.2⟩
  refine ⟨t, hr, ⟨ht.1, ht.2.1.trans (init_sub L g).symm, ht.2.2.1.trans (init_acc L g).symm,
    ht.2.2.2.1, ?_⟩, trivial⟩
  change Holds t.regs (facts (init L g))
  exact holds _ ht.2.2.2.2

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end
