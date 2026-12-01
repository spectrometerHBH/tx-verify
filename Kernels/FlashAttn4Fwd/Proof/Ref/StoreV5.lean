-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.StoreDef
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard2
import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths0
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths1
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths2
import Kernels.FlashAttn4Fwd.Proof.Cert.Paths7
import Lemmas.V5.Arith
import Lemmas.V5.Step.Combinators
import Tactics.PccClose
public import Lemmas.V5.ThreadKit

public section

/-! # The idle warp and the store warp: steps and entries (V5)

Each step evaluates the certified local paths after the site's event on the overlay of the
site's registers (`regsL`), and closes the next site's registers. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.StoreV5
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert

noncomputable section
set_option maxRecDepth 8192

/-- The segment sites of the kernel's assumptions. -/
abbrev segPcs : List Nat := Assumptions.swExp2Sites ++ (Assumptions.peerBitSites ++ [])

private instance asms_plain : PlainNonFloatOffSeg asms segPcs := by
  unfold asms Assumptions.all Assumptions.idealArith Assumptions.clusterMbar Assumptions.approx
    Assumptions.swExp2 Assumptions.peerBit Assumptions.tcLd Assumptions.commitOrder
    Assumptions.pollAgree
  infer_instance

/-- Away from the segment sites, a plain local step is Core's. -/
private theorem local_core {L : Launch} {g : Nat} {t : TState} {op : Op} (hpc : t.pc ∉ segPcs)
    (hnf : Assumption.FloatForm.ofOp op = none) (hna : Assumption.ApproxForm.ofOp op = none) :
    execLocalA asms L g t op = execLocal L g t op :=
  execLocalA_eq_execLocal_of_not_mem hnf hna hpc

private abbrev appT := @Step.checkCodeTable_append

/-- A certified path from `t` to a state satisfying `Q`, as local steps. -/
private theorem run_lands {L : Launch} {g : Nat} {path : List (Nat × Instr)} {t : TState}
    {Q : TState → Prop} (hc : checkCodeTable kernel path)
    (h : ∃ u, execPath asms L g path t = some u ∧ Q u) :
    ∃ u, Relation.ReflTransGen (Tau kernel asms L g) t u ∧ Q u := by
  obtain ⟨u, hu, hq⟩ := h
  exact ⟨u, run_rtg (runPath_generic hc hu), hq⟩

/-- Evaluate a concrete, non-float certified path under `asms` (store and idle warps). -/
macro "sv_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    (try pcc_over_init)
    repeat
      apply execPath_step
      · first | rfl | (simp only [PTX.next, setReg, PTX.skip, $ts,*]; done)
      · first
        | apply execInstr_unguarded rfl rfl
          rw [local_core (by dsimp only; decide) (by rfl)
            (by rfl)]
          pcc_local_eval_sym [$ts,*]
          done
        | apply execInstr_guarded_skip_mk
          pcc_read_eval [$ts,*]
          done
        | apply execInstr_guarded_take rfl
          · pcc_read_eval [$ts,*]
            done
          · rfl
          · rw [local_core (by dsimp only; decide)
              (by rfl) (by rfl)]
            pcc_local_eval_sym [$ts,*]
            done
    try rfl))

end
end PTX.Kernels.FlashAttn4Fwd.Proof.StoreV5

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Idle
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert Cert StoreV5

noncomputable section
set_option maxRecDepth 8192

private theorem warp_idle {w : Nat} (h : RoleKind.ofWarp w = .idle) : w = 15 := by
  unfold RoleKind.ofWarp at h
  split_ifs at h
  simp_all

/-- **The idle warp's entry**: the prologue's hand-off at its `setmaxnreg`. -/
theorem entry {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (_hpre : Pre P L mem0)
    (_hg : g < L.threads) (hw : RoleKind.ofWarp (warpOf L g) = .idle) {t : TState}
    (he : Entry L g .idle t) : (machine L g).AtD start t ∧ (machine L g).inv start :=
  ⟨⟨he.pc, he.sub, he.acc, he.fault, he.base.warp⟩, warp_idle hw⟩

/-- The role tests after the `setmaxnreg`, to the exit. -/
private theorem tests {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {t : TState}
    (_hpre : Pre P L mem0) (h : AtD L g start t) (hw : warpOf L g = 15) :
    Step.Lands (machine L g) (Paths0.path_entry_49 ++ (Paths1.path_entry_139 ++
      (Paths2.path_entry_256 ++ (Paths2.path_entry_270 ++ Paths7.path_entry_319))))
      ⟨.exit⟩ (PTX.next t) := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := h
  change t.regs rWarp = some (b32 (warpOf L g)) at hr
  rw [hw] at hr
  have ht : t = ⟨Site.setMaxReg.pc, toRegsOver [(rWarp, b32 15)] t.regs, t.cf, 0, [], none⟩ := by
    rw [toRegsOver_eq_of_holds (m := [(rWarp, b32 15)]) ⟨hr, trivial⟩]
    obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
    simp only at hpc hs ha hf
    subst hpc hs ha hf
    rfl
  rw [ht]
  simp only [next_mk]
  apply Exists.intro
  refine ⟨?_, ?_, hw⟩
  · dsimp only [Paths0.path_entry_49, Paths1.path_entry_139, Paths2.path_entry_256,
      Paths2.path_entry_270, Paths7.path_entry_319, List.cons_append, List.nil_append]
    sv_run []
  · exact ⟨rfl, rfl, rfl, rfl, trivial⟩

/-- **Every idle state satisfies its obligation.** -/
theorem steps {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (_hg : g < L.threads) : ∀ d, (machine L g).StepAt d := by
  rintro ⟨s⟩
  cases s with
  | setMaxReg =>
    refine Step.stepAt_advance (C := machine L g) (d := ⟨.setMaxReg⟩) (d' := ⟨.exit⟩)
      Shard0.code_setMaxReg_0 rfl
      (fun _ _ => rfl) (appT Paths0.path_entry_49_ok (appT Paths1.path_entry_139_ok
        (appT Paths2.path_entry_256_ok (appT Paths2.path_entry_270_ok Paths7.path_entry_319_ok))))
      (fun _ _ => rfl) fun h hi _ => ⟨rfl, tests hpre h hi⟩
  | exit =>
    exact Step.stepAt_exit (C := machine L g) (d := ⟨.exit⟩) Shard9.code_exit_0 (.inl rfl)
      (fun _ _ => rfl)

/-- No idle site's template is undefined behaviour. -/
theorem tmplOk (L : Launch) (g : Nat) : (machine L g).TmplOk := by
  rintro ⟨s⟩ t ins _ _ hc f
  cases s with
  | setMaxReg =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard0.code_setMaxReg_0)
    simp [eventTmpl, Shard0.instr_setMaxReg_0, SetMaxNReg.tmpl, SetMaxNReg.validCount]
  | exit =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard9.code_exit_0)
    simp [eventTmpl, Shard9.instr_exit_0]

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Idle

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Store
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Cert Cert StoreV5 Work
open Prologue (sb)

noncomputable section
set_option maxRecDepth 100000

/-! ### Register overlays -/

@[expose] def startL (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rWarp, b32 13), (rSmem, sb L 0), (rPar, b32 (rank L g)), (rCluster, b32 (cid L g)),
   (rTot, b32 (totOf L)), (rNb, b32 (nb L)), (rNbMul, b32 (nbMul L)), (rH, b32 (heads L)),
   (rHMul, b32 (hMul L)), (rNbS1h, .bits 16 (BitVec.ofNat 64 (nbS1 L))),
   (rNbS2h, .bits 16 (BitVec.ofNat 64 (nbS2 L))), (rHS1h, .bits 16 (BitVec.ofNat 64 (hS1 L))),
   (rHS2h, .bits 16 (BitVec.ofNat 64 (hS2 L))), (rStaged0, sb L 256), (rFree0, sb L 272),
   (rMapA, .ptr 64 false (.param (param "7")) 0)]

private theorem start_iff {L : Launch} {g : Nat} {t : TState} :
    StartRegs L g t ↔ Holds t.regs (startL L g) := by
  simp only [StartRegs, startL, Holds, and_true]

private theorem start_over {L : Launch} {g : Nat} {t : TState} (h : AtD L g ⟨.setMaxReg, 0⟩ t) :
    t = ⟨Site.setMaxReg.pc, toRegsOver (startL L g) t.regs, t.cf, 0, [], none⟩ := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := h
  rw [toRegsOver_eq_of_holds (start_iff.1 hr)]
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hs ha hf
  subst hpc hs ha hf
  rfl

@[expose] def loopL (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rWarp, b32 13), (rTot, b32 (totOf L)), (rNb, b32 (nb L)), (rNbMul, b32 (nbMul L)),
   (rH, b32 (heads L)), (rHMul, b32 (hMul L)), (rNbS1, .bits 32 (nbS1W L)),
   (rNbS2, .bits 32 (nbS2W L)), (rHS1, .bits 32 (hS1W L)), (rHS2, .bits 32 (hS2W L)),
   (rSrc00, sb L 3072), (rSrc01, sb L 19456), (rSrc10, sb L 35840), (rSrc11, sb L 52224),
   (rGrid, .bits 32 (GW L)), (rFree1, sb L 280),
   (rRowHi, .bits 32 (shlW (BitVec.ofNat 64 (rank L g)) (BitVec.ofInt 64 7))),
   (rStaged0, sb L 256), (rStaged1, sb L 264), (rFree0, sb L 272),
   (rMapA, .ptr 64 false (.param (param "7")) 0)]

@[expose] def itemL (L : Launch) (g i : Nat) : List (Nat × Value) :=
  [(rWork, .bits 32 (workW L g i)), (rBatch, .bits 32 (batchW L g i)),
   (rHead, .bits 32 (headW L g i)), (rPhase, .bits 32 (phaseW i))]

@[expose] def tmaL (L : Launch) (g i : Nat) : List (Nat × Value) :=
  [(rRow, .bits 32 (orowW L g i)), (rMap, .ptr 64 true (.param (param "7")) 0),
   (rPolicy, .bits 64 (truncBits 64 (BitVec.ofInt 64 0))), (rCol0, .bits 32 (immW 0))]

@[expose] def tma1L (L : Launch) (g i : Nat) : List (Nat × Value) :=
  tmaL L g i ++ [(rCol1, .bits 32 (immW 64))]

@[expose] def regsL (L : Launch) (g : Nat) (d : D) : List (Nat × Value) :=
  match d.site with
  | .setMaxReg => startL L g
  | .wait 0 => loopL L g ++ itemL L g d.i ++ [(rRow, .bits 32 (orowW L g d.i))]
  | .tma 0 0 => loopL L g ++ itemL L g d.i ++ tmaL L g d.i
  | .tma 0 1 | .commit 0 | .wait 1 => loopL L g ++ itemL L g d.i ++ tma1L L g d.i
  | .tma 1 _ => loopL L g ++ itemL L g d.i ++ tma1L L g d.i ++
    [(rRow1, .bits 32 (orW (orowW L g d.i) (BitVec.ofInt 64 256)))]
  | .commit 1 | .drain 0 => loopL L g ++ itemL L g d.i
  | .free _ | .drain 1 => loopL L g ++ itemL L g d.i ++ [(rOne, .bits 32 (immW 1))]
  | .exit => []

private theorem holds_append {R : Nat → Option Value} :
    ∀ {a b : List (Nat × Value)}, Holds R (a ++ b) ↔ Holds R a ∧ Holds R b
  | [], _ => by simp [Holds]
  | (r, v) :: a, b => by
    simp only [List.cons_append, Holds, holds_append, and_assoc]

private theorem regs_iff {L : Launch} {g : Nat} {t : TState} (d : D) :
    Regs L g d t ↔ Holds t.regs (regsL L g d) := by
  obtain ⟨s, i⟩ := d
  cases s with
  | wait st => fin_cases st <;> simp [Regs, regsL, LoopRegs, loopL, ItemRegs, itemL,
      TmaRegs, tmaL, Tma1Regs, tma1L, Holds, and_assoc]
  | tma st h => fin_cases st <;> fin_cases h <;> simp [Regs, regsL, LoopRegs, loopL,
      ItemRegs, itemL, TmaRegs, tmaL, Tma1Regs, tma1L, Holds, and_assoc]
  | commit st => fin_cases st <;> simp [Regs, regsL, LoopRegs, loopL, ItemRegs, itemL,
      TmaRegs, tmaL, Tma1Regs, tma1L, Holds, and_assoc]
  | drain r => fin_cases r <;> simp [Regs, regsL, LoopRegs, loopL, ItemRegs, itemL,
      Holds, and_assoc]
  | free st => fin_cases st <;> simp [Regs, regsL, LoopRegs, loopL, ItemRegs, itemL,
      Holds, and_assoc]
  | setMaxReg => exact start_iff
  | exit => simp [Regs, regsL, Holds]

/-- A state at a store site as the overlay of the site's registers on its register file. -/
private theorem atD_over {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t) :
    t = ⟨d.site.pc, toRegsOver (regsL L g d) t.regs, t.cf, 0, [], none⟩ := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := h
  rw [toRegsOver_eq_of_holds ((regs_iff d).1 hr)]
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hs ha hf
  subst hpc hs ha hf
  rfl

/-! ### The events of the store sites -/

section
variable {A : List Assumption} {L : Launch} {g pc : Nat} {t u : TState} {e : Event}

private theorem fires_arrive_cont {b : Nat} {off : Int} {tx c : Opnd} {cl rel : Bool}
    {sc : MbarScope} {st : Option Nat}
    (hf : Fires pc (eventTmpl A L g t (.mbarArrive b off tx c cl rel sc st)) e (some u)) :
    u = PTX.next (mbarStateDest t st) ∧ ∃ m x y r s, e.kind = .arrive m x y r s := by
  have h : (∃ f, tmaTmpl L g t (.mbarArrive b off tx c cl rel sc st) = .ub f) ∨
      ∃ m x y, tmaTmpl L g t (.mbarArrive b off tx c cl rel sc st) =
        .arrive m x (PTX.next (mbarStateDest t st)) y rel sc := by
    simp only [tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec]
    cases cl <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    [rcases mbarLoc L g t b off with f | m; rcases mbarClusterLoc L g t b off with f | m] <;>
    (try exact .inl ⟨f, rfl⟩) <;>
    rcases readBits L g t 32 tx with f | x <;> (try exact .inl ⟨f, rfl⟩) <;>
    rcases readBits L g t 32 c with f | y <;> (try exact .inl ⟨f, rfl⟩) <;>
    exact .inr ⟨m, _, _, rfl⟩
  simp only [eventTmpl] at hf
  rcases h with ⟨f, h⟩ | ⟨m, x, y, h⟩ <;> rw [h] at hf
  · simp [widenMbarScope, Fires] at hf
  · obtain ⟨sc', hw⟩ : ∃ sc', widenMbarScope A t.pc
        (.arrive m x (PTX.next (mbarStateDest t st)) y rel sc) =
        .arrive m x (PTX.next (mbarStateDest t st)) y rel sc' := by
      unfold widenMbarScope; split_ifs <;> cases rel <;> cases sc <;> exact ⟨_, rfl⟩
    rw [hw] at hf
    exact ⟨(Option.some.inj hf.2), _, _, _, _, _, by rw [hf.1]⟩

private theorem fires_wait_cont {p b : Nat} {off : Int} {par : Opnd} {acq : Bool}
    {sc : MbarScope}
    (hf : Fires pc (eventTmpl A L g t (.mbarWait p b off par acq sc)) e (some u)) :
    ∃ ok, u = PTX.next (setReg t p (.pred ok)) ∧ ∃ m q a s, e.kind = .wait m q ok a s := by
  have h : (∃ f, tmaTmpl L g t (.mbarWait p b off par acq sc) = .ub f) ∨
      ∃ m q, tmaTmpl L g t (.mbarWait p b off par acq sc) =
        .wait m q (fun ok => PTX.next (setReg t p (.pred ok))) acq sc := by
    simp only [tmaTmpl, bind, Except.bind, pure, Except.pure, ofExec]
    rcases mbarLoc L g t b off with f | m
    · exact .inl ⟨f, rfl⟩
    rcases readBits L g t 32 par with f | x
    · exact .inl ⟨f, rfl⟩
    exact .inr ⟨m, _, rfl⟩
  simp only [eventTmpl] at hf
  rcases h with ⟨f, h⟩ | ⟨m, q, h⟩ <;> rw [h] at hf
  · simp [widenMbarScope, Fires] at hf
  · obtain ⟨sc', hw⟩ : ∃ sc', widenMbarScope A t.pc
        (.wait m q (fun ok => PTX.next (setReg t p (.pred ok))) acq sc) =
        .wait m q (fun ok => PTX.next (setReg t p (.pred ok))) acq sc' := by
      unfold widenMbarScope; split_ifs <;> cases acq <;> cases sc <;> exact ⟨_, rfl⟩
    rw [hw] at hf
    obtain ⟨ok, rfl, hu⟩ := hf
    exact ⟨ok, Option.some.inj hu, _, _, _, _, rfl⟩

/-- A TMA store that continues fired a tensor store and continues at the next instruction. -/
private theorem fires_tensorStore {map : Opnd} {src : Nat} {cs : List Opnd} {off : Int}
    {policy : Option Opnd} {mode : TensorMode} {reduce : Option AtomOp}
    (hf : Fires pc (eventTmpl A L g t (.cpTensorStore map cs src off policy mode reduce)) e
      (some u)) :
    u = PTX.next t ∧ ∃ a sp, e.kind = .tensorStore a sp := by
  simp only [eventTmpl, tensorStoreTmpl, bind, Except.bind, pure, Except.pure] at hf
  cases h : tensorStoreSpec L g t map cs src off policy mode reduce with
  | error f => simp [h, ofExec, Fires] at hf
  | ok p =>
    obtain ⟨a, sp⟩ := p
    simp only [h, ofExec, Fires] at hf
    exact ⟨Option.some.inj hf.2, a, sp, by rw [hf.1]⟩

/-- A bulk wait continues at the next instruction and fires its wait. -/
private theorem fires_bulkWait {mode : BulkGroup.WaitMode} {n : Nat}
    (hf : Fires pc (eventTmpl A L g t (.bulkWait mode n)) e (some u)) :
    u = PTX.next t ∧ e = ⟨pc, .bulkWait mode n⟩ := by
  simp only [eventTmpl, tensorStoreTmpl, Fires] at hf
  exact ⟨Option.some.inj hf.2, hf.1⟩

/-- A bulk commit continues at the next instruction and fires its commit. -/
private theorem fires_bulkCommit
    (hf : Fires pc (eventTmpl A L g t .bulkCommit) e (some u)) :
    u = PTX.next t ∧ e = ⟨pc, .bulkCommit⟩ := by
  simp only [eventTmpl, tensorStoreTmpl, Fires] at hf
  exact ⟨Option.some.inj hf.2, hf.1⟩

private theorem fires_setMaxReg {inc : Bool} {n : Nat}
    (hf : Fires pc (eventTmpl A L g t (.setMaxReg inc n)) e (some u)) : u = PTX.next t := by
  simp only [eventTmpl, SetMaxNReg.tmpl] at hf
  split_ifs at hf
  · obtain ⟨_, -, hu⟩ := hf; exact Option.some.inj hu
  · exact absurd hf.2 (by simp)

end

/-! ### The steps -/

/-- What a store event owes. -/
abbrev SStep (L : Launch) (g : Nat) (d : D) (e : Event) (u : TState) : Prop :=
  next L g d e = some none ∨ ∃ d' t', next L g d e = some (some d') ∧
    Relation.ReflTransGen (Tau kernel asms L g) u t' ∧ AtD L g d' t' ∧ Inv L g d'

private theorem sstep {L : Launch} {g : Nat} {d d' : D} {e : Event} {u : TState}
    (hn : next L g d e = some (some d')) (hi : Inv L g d')
    (h : ∃ t', Relation.ReflTransGen (Tau kernel asms L g) u t' ∧ AtD L g d' t') :
    SStep L g d e u :=
  let ⟨t', hr, ha⟩ := h
  .inr ⟨d', t', hn, hr, ha, hi⟩

private theorem inv_keep {L : Launch} {g : Nat} {d : D} (s : Site) (hi : Inv L g d)
    (hd : d.site ≠ .exit) : Inv L g ⟨s, d.i⟩ := fun _ => hi hd

set_option hygiene false in
/-- Close a store site's registers at an overlay state. -/
macro "st_atd" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [AtD, Regs, StartRegs, LoopRegs, ItemRegs, TmaRegs, Tma1Regs, $ts,*]
    and_intros
    all_goals first
      | rfl
      | (pcc_read_eval [b32, sb, $ts,*]; done)
      | (pcc_read_eval [b32, sb, $ts,*]; pcc_norm [b32, sb, $ts,*]; done)
      | (pcc_read_eval [b32, sb, $ts,*]; w_rfl_deep [orowW, ctaOf, Work.rank]; done)))

set_option hygiene false in
/-- Run a certified path from an overlay state and close the target site's registers. -/
macro "st_land" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply Exists.intro
  constructor
  · sv_run [pcc_arith, $ts,*]
  · st_atd [$ts,*]))

/-- Rewrite a state at a store site to its overlay. -/
macro "st_over" h:ident : tactic => `(tactic| (
  rw [atD_over $h]
  simp only [regsL, loopL, itemL, tmaL, tma1L, startL, List.cons_append, List.nil_append,
    List.append_assoc, setReg_mk_toRegsOver, next_mk]))

set_option hygiene false in
/-- Read the registers of an overlay state. -/
macro "st_read" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [PTX.V5.Tactics.reduceToRegs, PTX.V5.Tactics.reduceToRegsOver,
    PTX.V5.Tactics.reduceToRegsSym, PTX.V5.Tactics.reduceToRegsOverSym,
    PTX.V5.Cert.ite_bits, PTX.V5.Cert.ite_pred, Bool.bne_false, Bool.bne_true,
    PTX.V5.Tactics.reduceInsReg, PTX.V5.Cert.toRegsOver_insReg_apply,
    PTX.V5.Cert.toRegs_insReg_apply,
    PTX.next, PTX.skip, PTX.setReg, PTX.V5.Cert.update_toRegs, PTX.V5.Cert.update_toRegsOver,
    Nat.reduceBEq, Bool.false_eq_true, Bool.not_true, Bool.not_false,
    beq_self_eq_true, ↓reduceIte, $ts,*]))

set_option hygiene false in
/-- Normalize both sides of a register equation over the schedule's word terms. -/
macro "st_val" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [Option.some.injEq, Value.bits.injEq, true_and, b32, batchW, headW, mblkW,
    quotW, remW, shrW, shlW, orW, xorW, addW, subW, mulLoW, mulHiW, cvtW, nbS1W, nbS2W,
    hS1W, hS2W, GW, G, immW, phaseW, orowW, rd, pow32, truncBits_idem, ge_iff_le, beq_iff_eq,
    reduceCtorEq, Bool.false_eq_true, ↓reduceIte, $ts,*]))

set_option hygiene false in
/-- Close a store site's registers at an overlay state, with word terms. -/
macro "st_atdw" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    "[" vs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [Regs, StartRegs, LoopRegs, ItemRegs, TmaRegs, Tma1Regs]
    and_intros
    all_goals try with_reducible rfl
    all_goals try st_read [$ts,*]
    all_goals try with_reducible rfl
    all_goals first
      | (simp only [b32]; done)
      | (st_val [$vs,*]; done)
      | (pcc_norm [b32, sb, $ts,*]; done)))

private theorem step_tma {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (st hh : Fin 2)
    (hs : d.site = .tma st hh) (hi : Inv L g d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : SStep L g d e u := by
  obtain ⟨site, i⟩ := d
  simp only at hs
  subst hs
  have hiv : ∀ s, Inv L g ⟨s, i⟩ := fun s => inv_keep (d := ⟨.tma st hh, i⟩) s hi (by simp)
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  fin_cases st <;> fin_cases hh
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_10)
    obtain ⟨rfl, a, sp, hk⟩ := fires_tensorStore hf
    refine sstep (d' := ⟨.tma 0 1, i⟩) (by simp [next, hk]) (hiv _) ?_
    st_over h
    apply run_lands Paths2.path_entry_264_ok
    dsimp only [Paths2.path_entry_264]
    st_land []
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_11)
    obtain ⟨rfl, a, sp, hk⟩ := fires_tensorStore hf
    refine sstep (d' := ⟨.commit 0, i⟩) (by simp [next, hk]) (hiv _) ?_
    st_over h
    exact ⟨_, .refl, by st_atd []⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_13)
    obtain ⟨rfl, a, sp, hk⟩ := fires_tensorStore hf
    refine sstep (d' := ⟨.tma 1 1, i⟩) (by simp [next, hk]) (hiv _) ?_
    st_over h
    exact ⟨_, .refl, by st_atd []⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_14)
    obtain ⟨rfl, a, sp, hk⟩ := fires_tensorStore hf
    refine sstep (d' := ⟨.commit 1, i⟩) (by simp [next, hk]) (hiv _) ?_
    st_over h
    exact ⟨_, .refl, by st_atd []⟩


private theorem step_commit {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (st : Fin 2)
    (hs : d.site = .commit st) (hi : Inv L g d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : SStep L g d e u := by
  obtain ⟨site, i⟩ := d
  simp only at hs
  subst hs
  have hiv : ∀ s, Inv L g ⟨s, i⟩ := fun s => inv_keep (d := ⟨.commit st, i⟩) s hi (by simp)
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  fin_cases st
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_12)
    obtain ⟨rfl, rfl⟩ := fires_bulkCommit hf
    refine sstep (d' := ⟨.wait 1, i⟩) (by simp [next]) (hiv _) ?_
    st_over h
    exact ⟨_, .refl, by st_atd []⟩
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_15)
    obtain ⟨rfl, rfl⟩ := fires_bulkCommit hf
    refine sstep (d' := ⟨.drain 0, i⟩) (by simp [next]) (hiv _) ?_
    st_over h
    exact ⟨_, .refl, by st_atd []⟩

private theorem step_drain {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (r : Fin 2)
    (hs : d.site = .drain r) (hi : Inv L g d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : SStep L g d e u := by
  obtain ⟨site, i⟩ := d
  simp only at hs
  subst hs
  have hiv : ∀ s, Inv L g ⟨s, i⟩ := fun s => inv_keep (d := ⟨.drain r, i⟩) s hi (by simp)
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  fin_cases r
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_16)
    obtain ⟨rfl, rfl⟩ := fires_bulkWait hf
    refine sstep (d' := ⟨.free 0, i⟩) (by simp [next]) (hiv _) ?_
    st_over h
    apply run_lands Paths2.path_entry_268_ok
    dsimp only [Paths2.path_entry_268]
    st_land []
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_17)
    obtain ⟨rfl, rfl⟩ := fires_bulkWait hf
    refine sstep (d' := ⟨.free 1, i⟩) (by simp [next]) (hiv _) ?_
    st_over h
    exact ⟨_, .refl, by st_atd []⟩

private theorem step_free0 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .free 0) (hi : Inv L g d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : SStep L g d e u := by
  obtain ⟨site, i⟩ := d
  simp only at hs
  subst hs
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_mbarArrive_8)
  obtain ⟨rfl, m, x, y, r, sc, hk⟩ := fires_arrive_cont hf
  refine sstep (d' := ⟨.drain 1, i⟩) (by simp [next, hk])
    (inv_keep (d := ⟨.free 0, i⟩) _ hi (by simp)) ?_
  st_over h
  exact ⟨_, .refl, by st_atd [mbarStateDest, Function.update_apply]⟩

private theorem step_wait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (st : Fin 2)
    (hs : d.site = .wait st) (hi : Inv L g d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : SStep L g d e u := by
  obtain ⟨site, i⟩ := d
  simp only at hs
  subst hs
  have hiv : ∀ s, Inv L g ⟨s, i⟩ := fun s => inv_keep (d := ⟨.wait st, i⟩) s hi (by simp)
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  fin_cases st
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_mbarWait_28)
    obtain ⟨ok, rfl, m, q, a, sc, hk⟩ := fires_wait_cont hf
    cases ok
    · refine sstep (d' := ⟨.wait 0, i⟩) (by simp [next, hk]) (hiv _) ?_
      st_over h
      apply run_lands (appT Paths2.path_entry_261_ok Paths2.path_entry_262_ok)
      dsimp only [Paths2.path_entry_261, Paths2.path_entry_262, List.cons_append,
        List.nil_append]
      st_land []
    · refine sstep (d' := ⟨.tma 0 0, i⟩) (by simp [next, hk]) (hiv _) ?_
      st_over h
      apply run_lands (appT Paths2.path_entry_261_ok Paths2.path_entry_263_ok)
      dsimp only [Paths2.path_entry_261, Paths2.path_entry_263, List.cons_append,
        List.nil_append]
      st_land []
  · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_mbarWait_29)
    obtain ⟨ok, rfl, m, q, a, sc, hk⟩ := fires_wait_cont hf
    cases ok
    · refine sstep (d' := ⟨.wait 1, i⟩) (by simp [next, hk]) (hiv _) ?_
      st_over h
      apply run_lands (appT Paths2.path_entry_265_ok Paths2.path_entry_266_ok)
      dsimp only [Paths2.path_entry_265, Paths2.path_entry_266, List.cons_append,
        List.nil_append]
      st_land []
    · refine sstep (d' := ⟨.tma 1 0, i⟩) (by simp [next, hk]) (hiv _) ?_
      st_over h
      apply run_lands (appT Paths2.path_entry_265_ok Paths2.path_entry_267_ok)
      dsimp only [Paths2.path_entry_265, Paths2.path_entry_267, List.cons_append,
        List.nil_append]
      st_land []


/-! ### The schedule under `Pre` -/

section
variable {P : Params} {L : Launch} {mem0 : Mem0}

private theorem G_eq (hpre : Pre P L mem0) : G L = P.clusters := by
  simp only [G, hpre.grid, hpre.cluster]
  omega

private theorem cid_lt (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) :
    cid L g < P.clusters := by
  have hb := hpre.block
  have hgr := hpre.grid
  simp only [Launch.threads] at hg
  simp only [cid, clusterOf, ctaOf, Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hpre.cluster]
  have : g / L.block < L.grid := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hg)
  omega

private theorem items_lt (hpre : Pre P L mem0) : P.items < 2 ^ 31 := by
  have := hpre.scheduleRange
  have := hpre.clustersPos
  omega

private theorem totOf_eq' (hpre : Pre P L mem0) : totOf L = P.items := by
  have h := items_lt hpre
  simp only [totOf, hpre.paramItems, Option.getD_some, BitVec.toNat_ofNat]
  omega

private theorem rd_ofNat {a : Nat} (ha : a < 2 ^ 32) : rd (BitVec.ofNat 64 a) = BitVec.ofNat 64 a :=
  PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) ha

private theorem toSigned_of_lt {a : Nat} (ha : a < 2 ^ 31) :
    toSigned 32 (BitVec.ofNat 64 a) = a :=
  PTX.V5.Arith.toSigned_ofNat_of_lt (by decide) ha

/-- Item `i` exists (`i < T`) exactly when its index is below the item count. -/
private theorem lt_T_iff {g i : Nat} (hpre : Pre P L mem0) :
    i < T L g ↔ cid L g + i * G L < P.items := by
  have hG : 0 < G L := by rw [G_eq hpre]; exact hpre.clustersPos
  have htot : totOf L = P.items := totOf_eq' hpre
  simp only [T, StaticSchedule.count, htot]
  constructor
  · intro h
    have h1 : (i + 1) * G L ≤ P.items - cid L g + G L - 1 :=
      (Nat.le_div_iff_mul_le hG).mp h
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  · intro h
    apply (Nat.le_div_iff_mul_le hG).mpr
    rw [Nat.succ_mul]
    omega

/-- The item register of item `i` is its index while that index fits a word. -/
private theorem workW_eq {g : Nat} (hpre : Pre P L mem0) :
    ∀ i, cid L g + i * G L < 2 ^ 32 → workW L g i = BitVec.ofNat 64 (cid L g + i * G L)
  | 0, _ => by simp [workW]
  | i + 1, h => by
    have he : (i + 1) * G L = i * G L + G L := Nat.succ_mul i (G L)
    have hG : G L < 2 ^ 32 := by omega
    have hi : cid L g + i * G L < 2 ^ 32 := by omega
    rw [workW, workW_eq hpre i hi, GW, addW, rd_ofNat hi,
      PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) hG, rd_ofNat hG, ← BitVec.ofNat_add, he,
      ← Nat.add_assoc]
    exact PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega)

/-- The branch past the item loop at the start: the cluster has no item. -/
private theorem start_branch {g : Nat} (hpre : Pre P L mem0) (hg : g < L.threads) :
    decide (toSigned 32 (truncBits 32 (BitVec.ofNat 64 (totOf L))) ≤
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (cid L g)))) = decide ¬ 0 < T L g := by
  have hc := cid_lt hpre hg
  have hit := items_lt hpre
  have hcl : P.items + P.clusters ≤ 2 ^ 31 := hpre.scheduleRange
  have h0 := lt_T_iff (g := g) (i := 0) hpre
  rw [Nat.zero_mul, Nat.add_zero] at h0
  rw [totOf_eq' hpre, PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega),
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega), toSigned_of_lt (by omega),
    toSigned_of_lt (by omega)]
  simp only [h0, Nat.cast_le, not_lt]

end

/-- A thread at `pc` whose registers satisfy the overlay `m`. -/
def OverAt (pc : Nat) (m : List (Nat × Value)) (t : TState) : Prop :=
  t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ Holds t.regs m

private theorem overAt_eq {pc : Nat} {m : List (Nat × Value)} {t : TState} (h : OverAt pc m t) :
    t = ⟨pc, toRegsOver m t.regs, t.cf, 0, [], none⟩ := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := h
  rw [toRegsOver_eq_of_holds hr]
  obtain ⟨pc, regs, cf, sub, acc, fault⟩ := t
  simp only at hpc hs ha hf
  subst hpc hs ha hf
  rfl

/-- `%r392`, `%r393`: the first quotient and its product with `nb`; `%r982` the next item's. -/
abbrev rQb : Nat := 392
abbrev rQbNb : Nat := 393
abbrev rQb1 : Nat := 982

/-- The registers at the start's branch past the loop. -/
@[expose] def midL (L : Launch) (g : Nat) : List (Nat × Value) :=
  [(rWarp, b32 13), (rSmem, sb L 0), (rPar, b32 (rank L g)), (rCluster, b32 (cid L g)),
   (rTot, b32 (totOf L)), (rNb, b32 (nb L)), (rNbMul, b32 (nbMul L)), (rH, b32 (heads L)),
   (rHMul, b32 (hMul L)), (rStaged0, sb L 256), (rFree0, sb L 272),
   (rMapA, .ptr 64 false (.param (param "7")) 0), (rNbS1, .bits 32 (nbS1W L)),
   (rNbS2, .bits 32 (nbS2W L)), (rHS1, .bits 32 (hS1W L)), (rHS2, .bits 32 (hS2W L)),
   (rQb, .bits 32 (qbW L g 0)), (rQbNb, .bits 32 (mulLoW (qbW L g 0) (BitVec.ofNat 64 (nb L)))),
   (rBatch, .bits 32 (batchW L g 0))]

/-- The registers after the next item's index and query block at an item's end. -/
@[expose] def nextL (L : Launch) (g i : Nat) : List (Nat × Value) :=
  loopL L g ++ [(rPhase, .bits 32 (phaseW (i + 1))), (rWork, .bits 32 (workW L g (i + 1))),
    (rQb1, .bits 32 (qbW L g (i + 1))), (rMblk, .bits 32 (mblkW L g (i + 1)))]

set_option hygiene false in
/-- Close an overlay predicate at a run's end state. -/
macro "st_over_close" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    "[" vs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [Holds, loopL, itemL, midL, nextL, List.cons_append, List.nil_append, and_true]
    and_intros
    all_goals try with_reducible rfl
    all_goals try st_read [$ts,*]
    all_goals try with_reducible rfl
    all_goals first
      | (simp only [b32]; done)
      | (st_val [$vs,*]; done)
      | (pcc_norm [b32, sb, $ts,*]; done)))

private theorem start_a {P : Params} {L : Launch} {mem0 : Mem0} {g i : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hT : 0 < T L g)
    (h : AtD L g ⟨.setMaxReg, i⟩ t) :
    ∃ u, execPath asms L g Paths2.path_entry_258 (PTX.next t) = some u ∧
      OverAt 1148 (midL L g) u := by
  have hb := start_branch hpre hg
  simp only [hT, not_true_eq_false, decide_false] at hb
  st_over h
  dsimp only [Paths2.path_entry_258]
  apply Exists.intro
  constructor
  · sv_run [hb]
  · st_over_close [] [qbW, workW, Int.mul_comm]

private theorem start_b {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {u : TState}
    (hpre : Pre P L mem0) (h : OverAt 1148 (midL L g) u) :
    ∃ v, execPath asms L g (Paths2.path_entry_259 ++ Paths2.path_entry_260) u = some v ∧
      AtD L g ⟨.wait 0, 0⟩ v := by
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  rw [overAt_eq h]
  simp only [midL]
  dsimp only [Paths2.path_entry_259, Paths2.path_entry_260, List.cons_append, List.nil_append]
  apply Exists.intro
  constructor
  · sv_run []
  · st_atdw [Launch.oneDim_nclusteridOf hpre.oneDimLaunch.1, Dim3.get]
      [Launch.oneDim_nclusteridOf hpre.oneDimLaunch.1, Dim3.get, qbW, workW]

private theorem start_enter {P : Params} {L : Launch} {mem0 : Mem0} {g i : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hT : 0 < T L g)
    (h : AtD L g ⟨.setMaxReg, i⟩ t) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      AtD L g ⟨.wait 0, 0⟩ t' := by
  apply run_lands (appT Paths2.path_entry_258_ok (appT Paths2.path_entry_259_ok
    Paths2.path_entry_260_ok))
  obtain ⟨u, hu, hu'⟩ := start_a hpre hg hT h
  obtain ⟨v, hv, hv'⟩ := start_b hpre hu'
  exact ⟨v, by rw [execPath_append, hu]; exact hv, hv'⟩

private theorem start_exit {P : Params} {L : Launch} {mem0 : Mem0} {g i : Nat} {t : TState}
    (hpre : Pre P L mem0) (hg : g < L.threads) (hT : ¬ 0 < T L g)
    (h : AtD L g ⟨.setMaxReg, i⟩ t) :
    ∃ t', Relation.ReflTransGen (Tau kernel asms L g) (PTX.next t) t' ∧
      AtD L g ⟨.exit, 0⟩ t' := by
  have hb := start_branch hpre hg
  simp only [hT, not_false_eq_true, decide_true] at hb
  st_over h
  apply run_lands (appT Paths2.path_entry_258_ok (appT Paths2.path_entry_270_ok
    Paths7.path_entry_319_ok))
  dsimp only [Paths2.path_entry_258, Paths2.path_entry_270, Paths7.path_entry_319,
    List.cons_append, List.nil_append]
  apply Exists.intro
  constructor
  · sv_run [hb]
  · exact ⟨rfl, rfl, rfl, rfl, trivial⟩

/-- The branch back into the item loop after item `i`: item `i + 1` exists. -/
private theorem loop_branch {P : Params} {L : Launch} {mem0 : Mem0} {g i : Nat}
    (hpre : Pre P L mem0) (hi : i < T L g) :
    decide (toSigned 32 (truncBits 32 (workW L g (i + 1))) <
      toSigned 32 (truncBits 32 (BitVec.ofNat 64 (totOf L)))) = decide (i + 1 < T L g) := by
  have hit := items_lt hpre
  have hcl : P.items + P.clusters ≤ 2 ^ 31 := hpre.scheduleRange
  have h0 := (lt_T_iff (g := g) hpre).mp hi
  have h1 := lt_T_iff (g := g) (i := i + 1) hpre
  have hG := G_eq hpre
  have hw : cid L g + (i + 1) * G L < 2 ^ 31 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [totOf_eq' hpre, workW_eq hpre (i + 1) (by omega),
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega),
    PTX.V5.Arith.truncBits_ofNat_of_lt (by decide) (by omega), toSigned_of_lt hw,
    toSigned_of_lt (by omega)]
  simp only [h1, Nat.cast_lt]

private theorem holds_update_none {R : Nat → Option Value} {r : Nat} :
    ∀ {m : List (Nat × Value)}, (∀ p ∈ m, p.1 ≠ r) → Holds R m →
      Holds (Function.update R r none) m
  | [], _, _ => trivial
  | (k, v) :: m, hn, h => by
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, holds_update_none (fun p hp => hn p (List.mem_cons_of_mem _ hp)) h2⟩
    rw [Function.update_of_ne (hn _ List.mem_cons_self)]
    exact h1

private theorem free1_at {L : Launch} {g i : Nat} {t : TState}
    (h : AtD L g ⟨.free 1, i⟩ t) :
    OverAt 1185 (loopL L g ++ itemL L g i) (PTX.next (mbarStateDest t (some 4102))) := by
  obtain ⟨hpc, hs, ha, hf, hr⟩ := h
  have hH := (holds_append.1 ((regs_iff _).1 hr)).1
  refine ⟨by simp only [PTX.next, mbarStateDest, hpc]; rfl, hs, ha, hf, ?_⟩
  exact holds_update_none (by simp [loopL, itemL]) hH

private theorem free1_a {P : Params} {L : Launch} {mem0 : Mem0} {g i : Nat} {u : TState}
    (_hpre : Pre P L mem0) (h : OverAt 1185 (loopL L g ++ itemL L g i) u) :
    ∃ v, execPath asms L g (Paths2.path_entry_269.take 9) u = some v ∧
      OverAt 1194 (nextL L g i) v := by
  rw [overAt_eq h]
  simp only [loopL, itemL, List.cons_append, List.nil_append]
  simp only [Paths2.path_entry_269, List.take_succ_cons, List.take_zero]
  apply Exists.intro
  constructor
  · sv_run []
  · st_over_close [] [qbW, workW, Int.mul_comm]

private theorem free1_loop {P : Params} {L : Launch} {mem0 : Mem0} {g i : Nat} {u : TState}
    (hpre : Pre P L mem0) (hi : i < T L g) (hT : i + 1 < T L g)
    (h : OverAt 1194 (nextL L g i) u) :
    ∃ v, execPath asms L g (Paths2.path_entry_269.drop 9 ++ Paths2.path_entry_260) u = some v ∧
      AtD L g ⟨.wait 0, i + 1⟩ v := by
  have hb := loop_branch hpre hi
  simp only [hT, decide_true] at hb
  have hp := of_decide_eq_true hb
  rw [overAt_eq h]
  simp only [nextL, loopL, List.cons_append, List.nil_append]
  simp only [Paths2.path_entry_269, Paths2.path_entry_260, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append]
  apply Exists.intro
  constructor
  · sv_run [hp, decide_true]
  · st_atdw [] []

private theorem free1_exit {P : Params} {L : Launch} {mem0 : Mem0} {g i : Nat} {u : TState}
    (hpre : Pre P L mem0) (hi : i < T L g) (hT : ¬ i + 1 < T L g)
    (h : OverAt 1194 (nextL L g i) u) :
    ∃ v, execPath asms L g (Paths2.path_entry_269.drop 9 ++ (Paths2.path_entry_270 ++
      Paths7.path_entry_319)) u = some v ∧ AtD L g ⟨.exit, i⟩ v := by
  have hb := loop_branch hpre hi
  simp only [hT, decide_false] at hb
  have hp := of_decide_eq_false hb
  rw [overAt_eq h]
  simp only [nextL, loopL, List.cons_append, List.nil_append]
  simp only [Paths2.path_entry_269, Paths2.path_entry_270, Paths7.path_entry_319,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  apply Exists.intro
  constructor
  · sv_run [hp, decide_false]
  · exact ⟨rfl, rfl, rfl, rfl, trivial⟩

private theorem step_free1 {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0)
    (hs : d.site = .free 1) (hi : Inv L g d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : SStep L g d e u := by
  obtain ⟨site, i⟩ := d
  simp only at hs
  subst hs
  have hiT : i < T L g := hi (by simp)
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_mbarArrive_9)
  obtain ⟨rfl, m, x, y, r, sc, hk⟩ := fires_arrive_cont hf
  obtain ⟨u1, hu1, hu1'⟩ := free1_a hpre (free1_at h)
  have hsplit := List.take_append_drop 9 Paths2.path_entry_269
  by_cases hT : i + 1 < T L g
  · refine sstep (d' := ⟨.wait 0, i + 1⟩) (by simp [next, itemEnd, hT, hk]) (fun _ => hT) ?_
    apply run_lands (appT Paths2.path_entry_269_ok Paths2.path_entry_260_ok)
    obtain ⟨v, hv, hv'⟩ := free1_loop hpre hiT hT hu1'
    refine ⟨v, ?_, hv'⟩
    rw [← hsplit, List.append_assoc, execPath_append, hu1]
    exact hv
  · refine sstep (d' := ⟨.exit, i⟩) (by simp [next, itemEnd, hT, hk]) (fun h => absurd rfl h) ?_
    apply run_lands (appT Paths2.path_entry_269_ok (appT Paths2.path_entry_270_ok
      Paths7.path_entry_319_ok))
    obtain ⟨v, hv, hv'⟩ := free1_exit hpre hiT hT hu1'
    refine ⟨v, ?_, hv'⟩
    rw [← hsplit, List.append_assoc, execPath_append, hu1]
    exact hv

private theorem step_start {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D}
    {t u : TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .setMaxReg) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : SStep L g d e u := by
  obtain ⟨site, i⟩ := d
  simp only at hs
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_setMaxReg_3)
  obtain rfl := fires_setMaxReg hf
  by_cases hT : 0 < T L g
  · exact sstep (d' := ⟨.wait 0, 0⟩) (by simp [next, hT]) (fun _ => hT)
      (start_enter hpre hg hT h)
  · exact sstep (d' := ⟨.exit, 0⟩) (by simp [next, hT]) (fun h => absurd rfl h)
      (start_exit hpre hg hT h)

/-- Each store site is an unguarded event instruction. -/
theorem site_ok (d : D) :
    ∃ ins, kernel.code[d.site.pc]? = some ins ∧ ins.op.isLocal = false ∧ ins.guard = none := by
  obtain ⟨s, i⟩ := d
  cases s with
  | setMaxReg => exact ⟨_, Shard2.code_setMaxReg_3, rfl, rfl⟩
  | wait st =>
    fin_cases st
    · exact ⟨_, Shard2.code_mbarWait_28, rfl, rfl⟩
    · exact ⟨_, Shard2.code_mbarWait_29, rfl, rfl⟩
  | tma st h =>
    fin_cases st <;> fin_cases h
    · exact ⟨_, Shard2.code_bulkCopy_10, rfl, rfl⟩
    · exact ⟨_, Shard2.code_bulkCopy_11, rfl, rfl⟩
    · exact ⟨_, Shard2.code_bulkCopy_13, rfl, rfl⟩
    · exact ⟨_, Shard2.code_bulkCopy_14, rfl, rfl⟩
  | commit st =>
    fin_cases st
    · exact ⟨_, Shard2.code_bulkCopy_12, rfl, rfl⟩
    · exact ⟨_, Shard2.code_bulkCopy_15, rfl, rfl⟩
  | drain r =>
    fin_cases r
    · exact ⟨_, Shard2.code_bulkCopy_16, rfl, rfl⟩
    · exact ⟨_, Shard2.code_bulkCopy_17, rfl, rfl⟩
  | free st =>
    fin_cases st
    · exact ⟨_, Shard2.code_mbarArrive_8, rfl, rfl⟩
    · exact ⟨_, Shard2.code_mbarArrive_9, rfl, rfl⟩
  | exit => exact ⟨_, Shard9.code_exit_0, rfl, rfl⟩

/-- Every event fired at a store state steps to its successor. -/
theorem step {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {d : D} {t u : TState} {e : Event} {ins : Instr}
    (hi : d.site = .setMaxReg ∨ Inv L g d) (h : AtD L g d t)
    (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl asms L g t ins.op) e (some u)) : SStep L g d e u := by
  rcases hi with hs | hi
  · exact step_start hpre hg hs h hc hf
  obtain ⟨s, i⟩ := d
  cases s with
  | setMaxReg => exact step_start hpre hg rfl h hc hf
  | wait st => exact step_wait hpre st rfl hi h hc hf
  | tma st hh => exact step_tma hpre st hh rfl hi h hc hf
  | commit st => exact step_commit hpre st rfl hi h hc hf
  | drain r => exact step_drain hpre r rfl hi h hc hf
  | free st =>
    fin_cases st
    · exact step_free0 hpre rfl hi h hc hf
    · exact step_free1 hpre rfl hi h hc hf
  | exit =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard9.code_exit_0)
    simp [eventTmpl, Fires, Shard9.instr_exit_0] at hf

/-- **Every store state satisfies its obligation.** -/
theorem steps {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) : ∀ d, (machine L g).StepAt d := fun d =>
  { site := fun _ => by
      obtain ⟨ins, hc, hl, hgd⟩ := site_ok d
      exact ⟨ins, hc, hl, fun _ _ => by rw [hgd]; rfl⟩
    step := fun ins h hi hc hf => by
      rcases step hpre hg hi h hc hf with hn | ⟨d', t', hn, hr, ha, hi'⟩
      · exact .inl (.inl hn)
      · exact .inl (.inr ⟨d', t', hn, hr, SiteMachine.good_of_atD ha (.inr hi')⟩) }

private theorem warp_store {w : Nat} (h : RoleKind.ofWarp w = .store) : w = 13 := by
  unfold RoleKind.ofWarp at h
  split_ifs at h
  simp_all

/-- **The store warp's entry**: the prologue's hand-off at its `setmaxnreg`. -/
theorem entry {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (_hpre : Pre P L mem0)
    (_hg : g < L.threads) (hw : RoleKind.ofWarp (warpOf L g) = .store) {t : TState}
    (he : Entry L g .store t) : (machine L g).AtD start t ∧ (machine L g).inv start := by
  have hb := he.base
  rw [warp_store hw] at hb
  exact ⟨⟨he.pc, he.sub, he.acc, he.fault, hb.warp, hb.smem, hb.parity, hb.cluster,
    he.tot 3905 rfl, hb.nbDiv, hb.nbMul, hb.hDiv, hb.hMul, hb.nbS1, hb.nbS2, hb.hS1, hb.hS2,
    hb.bar256, hb.bar272, hb.map7⟩, .inl rfl⟩

/-! ### The store warp's events by state -/

/-- The store warp's phase register holds the parity of the item index. -/
theorem phaseW_eq : ∀ i, Work.phaseW i = BitVec.ofNat 64 (i % 2)
  | 0 => by decide
  | i + 1 => by
    rw [Work.phaseW, phaseW_eq i]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [h, show (i + 1) % 2 = 1 by omega]
      decide
    · rw [h, show (i + 1) % 2 = 0 by omega]
      decide

theorem phase_par (i : Nat) : (truncBits 32 (Work.phaseW i)).toNat % 2 = i % 2 := by
  rw [phaseW_eq]
  simp only [truncBits, BitVec.toNat_ofNat]
  omega

/-- A register a store state names, read off its register list. -/
private theorem reg_of {L : Launch} {g : Nat} {d : D} {t : TState} (h : AtD L g d t)
    {r : Nat} {v : Value} (hv : ∀ R, toRegsOver (regsL L g d) R r = some v) :
    t.regs r = some v := by
  rw [← toRegsOver_eq_of_holds ((regs_iff d).1 h.2.2.2.2)]
  exact hv _

private theorem noWiden (pc : Nat) (h : pc ∈ [1163, 1173, 1182, 1184]) :
    asms.any (·.clusterScopeMbar pc) = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem wait_shape {P : Params} {L : Launch} {mem0 : Mem0} {g pc p r par k i : Nat}
    {t : TState} {e : Event} {o : Option TState} (hpre : Pre P L mem0)
    (hcl : asms.any (·.clusterScopeMbar t.pc) = false) (hb : t.regs r = some (sb L k))
    (hk : k < 512) (h8 : k % 8 = 0) (hp : t.regs par = some (.bits 32 (phaseW i)))
    (hf : Fires pc (eventTmpl asms L g t (.mbarWait p r 0 (.reg par) true .cta)) e o) :
    ∃ ok, e.kind = .wait ⟨.shared, g / L.block, L.sharedBase + k⟩ (i % 2) ok true .cta := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hm := mbarLoc_b32 (L := L) (g := g) hb (by omega) (by omega)
  simp only [eventTmpl, tmaTmpl, hm, bind, Except.bind, readBits, readReg, hp, pure,
    Except.pure, ofExec, phase_par, widenMbarScope_eq_self hcl] at hf
  obtain ⟨ok, rfl, -⟩ := hf
  exact ⟨ok, rfl⟩

private theorem arrive_shape {P : Params} {L : Launch} {mem0 : Mem0} {g pc r k : Nat}
    {st : Option Nat} {t : TState} {e : Event} {o : Option TState} (hpre : Pre P L mem0)
    (hcl : asms.any (·.clusterScopeMbar t.pc) = false) (hb : t.regs r = some (sb L k))
    (hk : k < 512) (h8 : k % 8 = 0) (hn : t.regs rOne = some (.bits 32 (immW 1)))
    (hf : Fires pc (eventTmpl asms L g t (.mbarArrive r 0 (.imm 0) (.reg rOne) false true .cta
      st)) e o) :
    e.kind = .arrive ⟨.shared, g / L.block, L.sharedBase + k⟩ 0 1 true .cta := by
  have hbase := hpre.sharedRange
  have hal := hpre.sharedAlignment
  unfold sharedBytes at hbase
  have hm := mbarLoc_b32 (L := L) (g := g) hb (by omega) (by omega)
  simp only [eventTmpl, tmaTmpl, hm, bind, Except.bind, readBits, readReg, hn, pure,
    Except.pure, ofExec, widenMbarScope_eq_self hcl, Bool.false_eq_true, ↓reduceIte] at hf
  rw [hf.1]
  rfl

private theorem tma_shape {L : Launch} {g pc : Nat} {op : Op} {t : TState} {e : Event}
    {o : Option TState} (hop : ∃ map cs src off pol mode red,
      op = .cpTensorStore map cs src off pol mode red)
    (hf : Fires pc (eventTmpl asms L g t op) e o) :
    (∃ a sp, e.kind = .tensorStore a sp) ∨ ∃ f, e.kind = .ub f := by
  obtain ⟨map, cs, src, off, pol, mode, red, rfl⟩ := hop
  simp only [eventTmpl, tensorStoreTmpl, bind, Except.bind, pure, Except.pure] at hf
  cases h : tensorStoreSpec L g t map cs src off pol mode red with
  | error f =>
    simp only [h, ofExec, Fires] at hf
    exact .inr ⟨f, by rw [hf.1]⟩
  | ok p =>
    obtain ⟨a, sp⟩ := p
    simp only [h, ofExec, Fires] at hf
    exact .inl ⟨a, sp, by rw [hf.1]⟩

/-- **The event a store state fires is the event of its site.** -/
theorem site_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (_hg : g < L.threads) : Shape (machine L g) (Ev P L g) := by
  intro d t ins e o h _ hc hf
  obtain ⟨s, i⟩ := d
  have hc : kernel.code[(Site.pc s)]? = some ins := hc
  have hf : Fires s.pc (eventTmpl asms L g t ins.op) e o := hf
  cases s with
  | setMaxReg =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_setMaxReg_3)
    simp only [eventTmpl, Shard2.instr_setMaxReg_3, Fires] at hf
    obtain ⟨inst, rfl, -⟩ := hf
    exact ⟨_, _, inst, rfl⟩
  | wait st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_mbarWait_28)
      exact wait_shape (k := 256) hpre (by rw [h.1]; exact noWiden 1163 (by decide))
        (reg_of h fun _ => rfl)
        (by decide) (by decide) (reg_of h fun _ => rfl) hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_mbarWait_29)
      exact wait_shape (k := 264) hpre (by rw [h.1]; exact noWiden 1173 (by decide))
        (reg_of h fun _ => rfl)
        (by decide) (by decide) (reg_of h fun _ => rfl) hf
  | tma st hh =>
    fin_cases st <;> fin_cases hh
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_10)
      exact tma_shape ⟨_, _, _, _, _, _, _, rfl⟩ hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_11)
      exact tma_shape ⟨_, _, _, _, _, _, _, rfl⟩ hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_13)
      exact tma_shape ⟨_, _, _, _, _, _, _, rfl⟩ hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_14)
      exact tma_shape ⟨_, _, _, _, _, _, _, rfl⟩ hf
  | commit st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_12)
      simp only [eventTmpl, Shard2.instr_bulkCopy_12, tensorStoreTmpl, Fires] at hf
      rw [hf.1]
      rfl
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_15)
      simp only [eventTmpl, Shard2.instr_bulkCopy_15, tensorStoreTmpl, Fires] at hf
      rw [hf.1]
      rfl
  | drain r =>
    fin_cases r
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_16)
      simp only [eventTmpl, Shard2.instr_bulkCopy_16, tensorStoreTmpl, Fires] at hf
      rw [hf.1]
      rfl
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_bulkCopy_17)
      simp only [eventTmpl, Shard2.instr_bulkCopy_17, tensorStoreTmpl, Fires] at hf
      rw [hf.1]
      rfl
  | free st =>
    fin_cases st
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_mbarArrive_8)
      exact arrive_shape (k := 272) hpre (by rw [h.1]; exact noWiden 1182 (by decide))
        (reg_of h fun _ => rfl)
        (by decide) (by decide) (reg_of h fun _ => rfl) hf
    · obtain rfl := Option.some.inj (hc.symm.trans Shard2.code_mbarArrive_9)
      exact arrive_shape (k := 280) hpre (by rw [h.1]; exact noWiden 1184 (by decide))
        (reg_of h fun _ => rfl)
        (by decide) (by decide) (reg_of h fun _ => rfl) hf
  | exit =>
    obtain rfl := Option.some.inj (hc.symm.trans Shard9.code_exit_0)
    simp only [eventTmpl, Shard9.instr_exit_0, Fires] at hf
    rw [hf.1]
    rfl

/-- The old name of the store warp's event-shape table. -/
theorem shape {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) : Shape (machine L g) (Ev P L g) :=
  site_event hpre hg

/-! ### The registers a TMA store site reads -/

/-- **The registers of a TMA store site** of item `i`: the generic O map, the cache policy, the
column coordinates, the stage rows, the item's head and batch, the staging buffers. -/
theorem atD_tma {L : Launch} {g : Nat} {st hh : Fin 2} {i : Nat} {t : TState}
    (h : AtD L g ⟨.tma st hh, i⟩ t) :
    t.regs rMap = some (.ptr 64 true (.param (param "7")) 0) ∧
    t.regs rPolicy = some (.bits 64 (truncBits 64 (BitVec.ofInt 64 0))) ∧
    t.regs rCol0 = some (.bits 32 (immW 0)) ∧ t.regs rRow = some (.bits 32 (orowW L g i)) ∧
    t.regs rBatch = some (.bits 32 (batchW L g i)) ∧
    t.regs rHead = some (.bits 32 (headW L g i)) ∧
    t.regs rSrc00 = some (sb L 3072) ∧ t.regs rSrc01 = some (sb L 19456) ∧
    t.regs rSrc10 = some (sb L 35840) ∧ t.regs rSrc11 = some (sb L 52224) ∧
    (st.val = 1 ∨ hh.val = 1 → t.regs rCol1 = some (.bits 32 (immW 64))) ∧
    (st.val = 1 → t.regs rRow1 = some (.bits 32 (orW (orowW L g i) (BitVec.ofInt 64 256)))) := by
  fin_cases st <;> fin_cases hh
  · exact ⟨reg_of h fun _ => rfl, reg_of h fun _ => rfl, reg_of h fun _ => rfl,
      reg_of h fun _ => rfl, reg_of h fun _ => rfl, reg_of h fun _ => rfl,
      reg_of h fun _ => rfl, reg_of h fun _ => rfl, reg_of h fun _ => rfl,
      reg_of h fun _ => rfl, fun hc => by simp at hc, fun hc => by simp at hc⟩
  · exact ⟨reg_of h fun _ => rfl, reg_of h fun _ => rfl, reg_of h fun _ => rfl,
      reg_of h fun _ => rfl, reg_of h fun _ => rfl, reg_of h fun _ => rfl,
      reg_of h fun _ => rfl, reg_of h fun _ => rfl, reg_of h fun _ => rfl,
      reg_of h fun _ => rfl, fun _ => reg_of h fun _ => rfl, fun hc => by simp at hc⟩
  all_goals exact ⟨reg_of h fun _ => rfl, reg_of h fun _ => rfl, reg_of h fun _ => rfl,
      reg_of h fun _ => rfl, reg_of h fun _ => rfl, reg_of h fun _ => rfl,
      reg_of h fun _ => rfl, reg_of h fun _ => rfl, reg_of h fun _ => rfl,
      reg_of h fun _ => rfl, fun _ => reg_of h fun _ => rfl, fun _ => reg_of h fun _ => rfl⟩

end
end PTX.Kernels.FlashAttn4Fwd.Proof.Store
