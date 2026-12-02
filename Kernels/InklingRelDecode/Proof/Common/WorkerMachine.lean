-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Tactics.KernelRfl
public import Lemmas.V5.Progress.BarPhased
import Lemmas.Hw.Step.BarArrival
import Lemmas.Hw.Step.BulkWait
public import Kernels.InklingRelDecode.Proof.Dispatch.Machine
public import Kernels.InklingRelDecode.Proof.Lib.Word32
import Kernels.InklingRelDecode.Proof.Ref.DispatchV5
public import Kernels.InklingRelDecode.Proof.Ref.Loader
import Kernels.InklingRelDecode.Proof.Ref.LoaderV5
import Kernels.InklingRelDecode.Proof.Ref.MmaV5
import Kernels.InklingRelDecode.Proof.Ref.StartupV5
public import Kernels.InklingRelDecode.Proof.Startup.Machine

/-! ## Common.WorkerMachine5 -/

section

public section

namespace PTX.Kernels.InklingRelDecode.Proof
open PTX PTX.Proof PTX.V5

noncomputable section

inductive Worker where
  | loader (round : Nat)
  | mma (round : Nat)

@[expose] def workerEntry (d : Dispatch.D) : Option Worker :=
  match d.site with
  | .loaderEntry => some (.loader d.round)
  | .mmaEntry => some (.mma d.round)
  | _ => none

@[expose] def startRegs (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64) :=
  Startup.valueOf Q L g ⟨.enter .worker, 0, x, w⟩

@[expose] def dispatchRegs (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64) :=
  Dispatch.valueOf L g x (startRegs Q L g w x)

/-- Register values established at the startup exit and kept by the worker roles. -/
@[expose] def workerRegs5 (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64)
    (r : Nat) : Option Value := some (dispatchRegs Q L g w x r)

/-- The registers shared across dispatch rounds and required by the two worker roles. -/
@[expose] def workerKeep5 (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64)
    (regs : Nat → Option Value) : Prop :=
  ∀ r ∈ Ref.Mma.keepRegs, regs r = workerRegs5 Q L g w x r

@[expose, reducible] def dispatchHead5 (Q : Params) (L : Launch) (g : Nat)
    (w : Value) (x : BitVec 64) : V5.SiteMachine .deferred kernel Assumptions.all L g :=
  Ref.Dispatch.machine (workerKeep5 Q L g w x) L g x.toNat 0

@[expose, reducible] def workerFrag5 (Q : Params) (L : Launch) (g : Nat)
    (w : Value) (x : BitVec 64) : Worker → V5.SiteMachine .deferred kernel Assumptions.all L g
  | .loader _ => Ref.Loader.machineFor Q L g (workerKeep5 Q L g w x)
  | .mma _ => Ref.Mma.machine (workerRegs5 Q L g w x) L g

/-- Each native worker role returns to the next round of the dispatch loop. -/
@[expose] def workerBack5 (Q : Params) (L : Launch) (g : Nat) (w : Value) (x : BitVec 64) :
    (i : Worker) → (workerFrag5 Q L g w x i).D → Option Dispatch.D
  | .loader n, d => if d.site = .dispatch then some ⟨.head, n + 1⟩ else none
  | .mma n, d => if d.site = .dispatch then some ⟨.head, n + 1⟩ else none

/-- Worker dispatch, the selected role, and its return to dispatch. -/
@[expose, reducible] def workerCode5 (Q : Params) (L : Launch) (g : Nat)
    (w : Value) (x : BitVec 64) : V5.SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.loop (dispatchHead5 Q L g w x) (workerFrag5 Q L g w x) workerEntry
    (workerBack5 Q L g w x)

variable {Q : Params} {L : Launch} {g : Nat} {w : Value} {x : BitVec 64} {m : Mem0}

local notation "Keep" => workerKeep5 Q L g w x
local notation "expected" => workerRegs5 Q L g w x
local notation "head5" => dispatchHead5 Q L g w x
local notation "roles5" => workerFrag5 Q L g w x

private theorem noDispatchWrites : ∀ r ∈ Ref.Mma.keepRegs, r ∉ Ref.Dispatch.dispatchWrites := by
  decide +kernel

private theorem noLoaderWrites : ∀ r ∈ Ref.Mma.keepRegs, r ∉ Ref.Loader.loaderWrites := by
  decide +kernel

private theorem keep_stable : Ref.Dispatch.KeepStable Keep := by
  intro regs r v hr hkeep k hk
  have hne : k ≠ r := fun e => noDispatchWrites k hk (e ▸ hr)
  rw [Function.update_of_ne hne]
  exact hkeep k hk

private theorem splits_shift (n : Nat) :
    Value.bits 32 (Loader.Word32.shl (BitVec.ofNat 64 (n % 2 ^ 32)) 7) =
      V5.Core.b32 (n * 128 % 2 ^ 32) := by
  have hi : (Loader.Word32.i32 (7 : Int)).toNat = 7 := by decide
  simp only [Loader.Word32.shl]
  rw [hi]
  simp only [show ¬ (7 ≥ 32) by decide, ite_false, V5.Core.b32, Value.bits.injEq, true_and]
  apply BitVec.eq_of_toNat_eq
  simp only [truncBits, Loader.Word32.r32, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  omega

/-- The registers the dispatch keeps are the loader's entry contract. -/
theorem workerKeep5_entry {R : Nat → Option Value} (h : Keep R) :
    Ref.Loader.Entry Q L g R := by
  constructor
  · rw [show Ref.Loader.rTid = 462 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rSplits7 = 466 by kernel_rfl, h _ (by decide +kernel)]
    exact congrArg some (splits_shift _)
  · rw [show Ref.Loader.rStrideBt = 528 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rPageRows = 529 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rHeadRows = 530 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rHeadCols = 531 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rSplits = 532 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rBt = 2020 by kernel_rfl, h _ (by decide +kernel)]
    rfl
  · rw [show Ref.Loader.rMap = 1949 by kernel_rfl, h _ (by decide +kernel)]
    rfl

/-- The dispatch hands the TMEM base word `w` over in `%r463`. -/
theorem workerRegs5_463 : expected 463 = some w := rfl

/-- The dispatch hands the warp index over in `%r464`, a 32-bit word. -/
theorem workerRegs5_464 : ∃ y, expected 464 = some (.bits 32 y) := ⟨_, rfl⟩

theorem worker_enter5 : SiteMachine.Handoff head5 roles5 workerEntry := by
  rintro ⟨s, n⟩ i t hs ha _
  cases s <;> simp only [workerEntry, reduceCtorEq, Option.some.injEq] at hs
  · subst i
    obtain ⟨hpc, hsub, hacc, hf, hkeep, -⟩ := ha
    have hinit := Ref.Loader.atD_init_self (Q := Q) (L := L) (g := g) hpc hsub hacc hf
    exact ⟨⟨t.regs, hkeep, hinit⟩, nofun⟩
  · subst i
    obtain ⟨hpc, hsub, hacc, hf, hkeep, _, _, hb⟩ := ha
    have heq : Ref.Dispatch.regSmemBase = Ref.Mma.regSmem := by kernel_rfl
    exact ⟨⟨hpc, hsub, hacc, hf, hkeep, heq ▸ hb, trivial⟩, rfl⟩

private theorem expected_base (hp : Pre Q L m) :
    expected 534 = some (V5.Core.b32 L.sharedBase) := by
  simp only [workerRegs5, dispatchRegs, Dispatch.valueOf, Nat.add_zero, V5.Core.b32]
  have h := hp.sharedRange
  unfold sharedBytes at h
  rw [Startup.trunc32, Nat.mod_eq_of_lt (by omega)]

private theorem expected_word : expected 465 = some (V5.Core.b32 x.toNat) := by
  change some (Value.bits 32 x) = some (Value.bits 32 (BitVec.ofNat 64 x.toNat))
  have hx : BitVec.ofNat 64 x.toNat = x := by simp
  rw [hx]

/-- The worker dispatch begins in the register state supplied by the startup exit. -/
theorem worker_start5 (hp : Pre Q L m) {tm : Nat} {t : TState}
    (h : Ref.Startup.AtD Q L g ⟨.enter .worker, tm, x, w⟩ t) :
    (workerCode5 Q L g w x).AtD (workerCode5 Q L g w x).init t ∧
      (workerCode5 Q L g w x).inv (workerCode5 Q L g w x).init := by
  obtain ⟨hpc, hsub, hacc, hf, hcommon, hworker⟩ := h
  obtain ⟨a3, a462, a532, a531, a530, a529, a528, a2020, a1949, a534, a463, a464, a465, _,
    _, _, _, _, _, _, a466⟩ := Ref.Startup.anchors
  obtain ⟨c3, c462, c532, c531, c530, c529, c528, c2020, c1949, c534⟩ := hcommon
  obtain ⟨c463, c464, c465, c466⟩ := hworker
  rw [a3] at c3
  rw [a462] at c462
  rw [a532] at c532
  rw [a531] at c531
  rw [a530] at c530
  rw [a529] at c529
  rw [a528] at c528
  rw [a2020] at c2020
  rw [a1949] at c1949
  rw [a534] at c534
  rw [a463] at c463
  rw [a464] at c464
  rw [a465] at c465
  rw [a466] at c466
  have sc := hp.scalarsRange
  have ss := hp.splitsRange
  have hk : Keep t.regs := by
    intro r hr
    rw [Ref.Mma.keepRegs_eq] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals first
      | exact c3
      | exact c462
      | exact c463
      | exact c464
      | exact c465
      | exact c2020
      | exact c1949
      | exact c534.trans (expected_base hp).symm
      | exact c466.trans (congrArg some (splits_shift _)).symm
      | simp only [workerRegs5, dispatchRegs, Dispatch.valueOf, startRegs, Startup.valueOf,
          Startup.values, Startup.table, Startup.tableRegisters_eq, List.zip_cons_cons,
          List.zip_nil_left, List.lookup, Nat.reduceBEq, Option.getD_some]
        rwa [Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨hpc, hsub, hacc, hf, hk, ?_, ?_, ?_⟩, nofun, rfl⟩
  · rw [show Ref.Dispatch.regLow = 3 by kernel_rfl]
    exact hk 3 (by decide +kernel)
  · rw [show Ref.Dispatch.regWarpWord = 465 by kernel_rfl]
    exact (hk 465 (by decide +kernel)).trans expected_word
  · rw [show Ref.Dispatch.regSmemBase = 534 by kernel_rfl]
    exact (hk 534 (by decide +kernel)).trans (expected_base hp)

theorem worker_return5 (hp : Pre Q L m) :
    SiteMachine.Back head5 roles5 (workerBack5 Q L g w x) := by
  intro i d p t he ha _
  cases i with
  | loader n =>
    change (if d.site = .dispatch then some _ else none) = some p at he
    split at he
    next hs =>
      obtain rfl := Option.some.inj he
      obtain ⟨R, hkeep, hat⟩ := ha
      obtain ⟨hpc, hsub, hacc, hf, hF⟩ := Ref.Loader.exit_contract hs hat
      have hk : Keep t.regs := fun r hr => (hF r (noLoaderWrites r hr)).trans (hkeep r hr)
      refine ⟨⟨hpc, hsub, hacc, hf, hk, ?_, ?_, ?_⟩, nofun⟩
      · rw [show Ref.Dispatch.regLow = 3 by kernel_rfl]
        exact hk 3 (by decide +kernel)
      · rw [show Ref.Dispatch.regWarpWord = 465 by kernel_rfl]
        exact (hk 465 (by decide +kernel)).trans expected_word
      · rw [show Ref.Dispatch.regSmemBase = 534 by kernel_rfl]
        exact (hk 534 (by decide +kernel)).trans (expected_base hp)
    next => cases he
  | mma n =>
    change (if d.site = .dispatch then some _ else none) = some p at he
    split at he
    next hs =>
      obtain rfl := Option.some.inj he
      exact ⟨Ref.Mma.exit_dispatch ha hs (fun _ h => h) rfl expected_word, nofun⟩
    next => cases he

theorem worker_steps5 (hp : Pre Q L m) (d : (workerCode5 Q L g w x).D) :
    (workerCode5 Q L g w x).StepAt d := by
  apply SiteMachine.loop_steps (fun d _ => Ref.Dispatch.stepAt keep_stable d) _
    worker_enter5 (worker_return5 hp) _ d
  · rintro (n | n) s _
    · exact Ref.Loader.stepAt_machineFor hp (fun _ => workerKeep5_entry)
        ⟨expected, fun _ _ => rfl⟩ s
    · exact Ref.Mma.stepAt hp s
  · rintro (n | n) <;> rfl

/-- The words a strict step of a loader state needs: the loop's counter and limit at the loop
test, the page words a read returns. -/
@[expose] def LoaderTyped (s : Ref.Loader.D) (e : Event) : Prop :=
  (s.site = .beginBar → (Ref.Loader.wordOf s.counter).isSome ∧
    (Ref.Loader.wordOf s.limit).isSome) ∧
  ((∃ u, s.site = .page u) →
    ∀ a bs v, e.kind = .rd a bs → rebuild 3 bs = .ok v → ∃ p, v = .bits 32 p)

/-- The words a strict step of an MMA state needs: the loaded iteration count at the loop entry,
the words the broadcasts deliver. -/
@[expose] def MmaTyped (s : Ref.Mma.D) (e : Event) : Prop :=
  (s.site = .bar0 → (Ref.Mma.wordBits s.word).isSome) ∧
  ((s.site = .qkShfl ∨ s.site = .pvShfl) →
    ∀ a b c y ok, e.kind = .shfl .idx a b c y ok → (Ref.Mma.wordBits y).isSome)

/-- **The native worker machine steps strictly** when the TMEM base word is a `b32` and the
words its loader and MMA states read are words. -/
theorem worker_stepFor5 (hp : Pre Q L m) (h463 : ∃ n, expected 463 = some (V5.Core.b32 n))
    (d : (workerCode5 Q L g w x).D) (e : Event)
    (hload : ∀ r s, d = .inr ⟨.loader r, s⟩ → LoaderTyped s e)
    (hmma : ∀ r s, d = .inr ⟨.mma r, s⟩ → MmaTyped s e) :
    (workerCode5 Q L g w x).StepFor d e := by
  have hinit : ∀ i, workerBack5 Q L g w x i (roles5 i).init = none := by
    rintro (n | n) <;> rfl
  intro t u ins ha hi hc hf
  rcases d with s | ⟨i, s⟩
  · exact SiteMachine.loop_inl_stepFor (P := head5) (R := roles5) (exit := workerEntry)
      (back := workerBack5 Q L g w x) (fun _ => Ref.Dispatch.stepFor keep_stable s e)
      worker_enter5 hinit ins ha hi hc hf
  · cases i with
    | loader r =>
      obtain ⟨hw, hty⟩ := hload r s rfl
      exact SiteMachine.loop_inr_stepFor (P := head5) (R := roles5) (exit := workerEntry)
        (back := workerBack5 Q L g w x) (i := .loader r)
        (fun _ => Ref.Loader.stepFor_machineFor hp (fun _ => workerKeep5_entry) s e hw hty)
        worker_enter5 (worker_return5 hp) hinit ins ha hi hc hf
    | mma r =>
      obtain ⟨hw, hty⟩ := hmma r s rfl
      exact SiteMachine.loop_inr_stepFor (P := head5) (R := roles5) (exit := workerEntry)
        (back := workerBack5 Q L g w x) (i := .mma r)
        (fun _ => Ref.Mma.stepFor hp s e h463 hw hty)
        worker_enter5 (worker_return5 hp) hinit ins ha hi hc hf


end
end PTX.Kernels.InklingRelDecode.Proof

end
end
