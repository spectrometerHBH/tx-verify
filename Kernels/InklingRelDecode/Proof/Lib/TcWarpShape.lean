-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Lemmas.V5.Step.Matrix
public import Lemmas.V5.Progress.Warp
public import Lemmas.V5.Domain.Trace
public import Lemmas.Hw.Tmem.PairProtocol
public import Lemmas.V5.Step.OutRun
public import Lemmas.V5.Kernel.Next
public import Kernels.InklingRelDecode.Assumptions

/-! ## Lib.WarpShape5 -/

section

public section

/-! # An instruction's warp collective, and its static part (V5)

The facts of `Lemmas/Flow/NotWarpColl.lean` the kernel uses, over the V5 warp collectives
(`V5.Progress.isWarpColl`, `V5.Progress.CollShape`): a warp collective is fired only by a warp
instruction (`warp_of_coll`, from `V5.fires_eventClass`), and when the operands of the static part
are immediates, the static part is a function of the instruction (`opShapeV`, `warpOp_tmplV`). -/

namespace PTX.Kernels.InklingRelDecode.Proof

open PTX PTX.V5.Progress

/-- Whether an operation is a warp instruction. -/
@[expose] def isWarpInstruction : Op → Bool
  | .warp _ => true
  | _ => false

/-- The value of an immediate 32-bit operand. -/
@[expose] def immNat : Opnd → Option Nat
  | .imm v => some (truncBits 32 (BitVec.ofInt 64 v)).toNat
  | _ => none

/-- The static part of a warp instruction with immediate operands. -/
@[expose] def opShapeV : Op → Option CollShape
  | .warp w => match w.kind, w.srcs, w.mask with
    | .shfl m, [_, b, c], _ => match immNat b, immNat c with
      | some b', some c' => some (.shfl m b' c')
      | _, _ => none
    | .elect, _, some mask => (immNat mask).map .elect
    | .barWarp, _, some mask => (immNat mask).map .warpBar
    | .vote .ballot _, _, some mask => (immNat mask).map .vote
    | _, _, _ => none
  | _ => none

theorem readBits_immNat {L : Launch} {g : Nat} {t : TState} {o : Opnd} {x : BitVec 64} {n : Nat}
    (h : readBits L g t 32 o = .ok x) (hi : immNat o = some n) : x.toNat = n := by
  cases o <;> simp [immNat] at hi
  simp only [readBits, pure, Except.pure, Except.ok.injEq] at h
  rw [← hi, ← h]

/-- **The static part of a warp instruction's template** is the instruction's. -/
theorem warpTmpl_shapeV {L : Launch} {g : Nat} {t : TState} {w : WarpInstr} {s s' : CollShape}
    (hs : opShapeV (.warp w) = some s) (hm : tmplShape (warpTmpl L g t w) = some s') :
    s' = s := by
  unfold warpTmpl at hm
  split at hm
  · rename_i m d p a b c mask hr hk hd hsr hmk
    simp only [opShapeV, hk, hsr] at hs
    unfold shflTmpl at hm
    split at hm
    · rename_i x1 x2 x3 x4 e1 e2 e3 e4
      split at hm
      · split at hm
        · simp only [tmplShape, Option.some.injEq] at hm
          cases hb : immNat b <;> cases hc : immNat c <;> simp [hb, hc] at hs
          rw [← hm, ← hs, readBits_immNat e3 hb, readBits_immNat e4 hc]
        · cases hm
      · cases hm
    all_goals cases hm
  · rename_i neg d a mask hr hk hd hsr hmk
    simp only [opShapeV, hk, hmk] at hs
    unfold voteTmpl at hm
    split at hm
    · rename_i x1 x2 e1 e2
      split at hm
      · simp only [tmplShape, Option.some.injEq] at hm
        cases hb : immNat mask <;> simp [hb] at hs
        rw [← hm, ← hs, readBits_immNat e1 hb]
      · cases hm
    all_goals cases hm
  · unfold voteModeTmpl at hm
    split at hm
    · split at hm
      · split at hm <;> cases hm
      · cases hm
    all_goals cases hm
  · unfold reduxTmpl at hm
    repeat' split at hm
    all_goals cases hm
  · unfold matchTmpl at hm
    repeat' split at hm
    all_goals cases hm
  · simp [activemaskTmpl, tmplShape] at hm
  · rename_i d p mask hr hk hd hsr hmk
    simp only [opShapeV, hk, hmk] at hs
    unfold electTmpl at hm
    split at hm
    · cases hm
    · rename_i x1 e1
      split at hm
      · simp only [tmplShape, Option.some.injEq] at hm
        cases hb : immNat mask <;> simp [hb] at hs
        rw [← hm, ← hs, readBits_immNat e1 hb]
      · cases hm
  · rename_i mask hr hk hd hsr hmk
    simp only [opShapeV, hk, hmk] at hs
    unfold warpBarTmpl at hm
    split at hm
    · cases hm
    · rename_i x1 e1
      split at hm
      · simp only [tmplShape, Option.some.injEq] at hm
        cases hb : immNat mask <;> simp [hb] at hs
        rw [← hm, ← hs, readBits_immNat e1 hb]
      · cases hm
  · cases hm

/-- The template at a warp instruction with a static part. -/
theorem warpOp_tmplV {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {op : Op}
    {s : CollShape} (hs : opShapeV op = some s) :
    (∃ f, eventTmpl A L g t op = .ub f) ∨ tmplShape (eventTmpl A L g t op) = some s := by
  cases op <;> simp only [opShapeV, reduceCtorEq] at hs
  rename_i w
  rcases V5.Domain.eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) (.warp w) with hf | hm
  · exact .inl hf
  · right
    have key : ∃ s', tmplShape (eventTmpl A L g t (.warp w)) = some s' := by
      simp only [V5.Domain.OpEv] at hm
      cases hk : w.kind <;> simp only [hk] at hm
      case shfl | elect | barWarp =>
        all_goals first
          | (obtain ⟨_, _, _, _, _, hm⟩ := hm; rw [hm]; exact ⟨_, rfl⟩)
          | (obtain ⟨_, _, hm⟩ := hm; rw [hm]; exact ⟨_, rfl⟩)
      case vote md neg =>
        cases md <;> simp only at hm
        case ballot => obtain ⟨_, _, _, hm⟩ := hm; rw [hm]; exact ⟨_, rfl⟩
        all_goals simp [hk] at hs
      all_goals simp [hk] at hs
    obtain ⟨s', hs'⟩ := key
    rw [hs', warpTmpl_shapeV (L := L) (g := g) (t := t) hs hs']

/-- The class of a warp collective's kind. -/
private theorem class_of_coll {c : V5.EventClass} {e : Event} (hc : isWarpColl e = true)
    (h : V5.EventInClass c e.kind) :
    c = .shfl ∨ c = .elect ∨ c = .warpBar ∨ c = .vote := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp only [isWarpColl, Bool.false_eq_true] at hc <;>
    cases c <;> simp_all [V5.EventInClass]

/-- An instruction of a warp-collective class is a warp instruction. -/
private theorem warp_of_class {op : Op}
    (h : V5.opEventClass op = .shfl ∨ V5.opEventClass op = .elect ∨
      V5.opEventClass op = .warpBar ∨ V5.opEventClass op = .vote) : ∃ w, op = .warp w := by
  cases op
  case warp w => exact ⟨w, rfl⟩
  case mem a => cases ha : a.kind <;> simp [V5.opEventClass, ha] at h
  case fence f => cases f <;> simp [V5.opEventClass] at h
  all_goals simp [V5.opEventClass] at h

/-- **A warp collective is fired only by a warp instruction.** -/
theorem warp_of_coll {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} (hf : Fires pc (eventTmpl A L g t op) e o)
    (hc : isWarpColl e = true) : ∃ w, op = .warp w :=
  warp_of_class (class_of_coll hc (V5.fires_eventClass hf))

end PTX.Kernels.InklingRelDecode.Proof

end
end
