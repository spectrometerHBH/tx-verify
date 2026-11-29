-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Mma.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code3
import Kernels.TmlFa4Fwd.Proof.Cert.Code4
import Kernels.TmlFa4Fwd.Proof.Cert.Code5
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Epilogue.Base
import Kernels.TmlFa4Fwd.Proof.Mma.Base
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepMma

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Mma
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat} {ent : Nat → Value}

open Epilogue (scmp headsW ctaW batchOf i32 addi min32 mul32 reqOf)

private theorem stepAt_wd_first (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : d.site = .word .first ∨ d.site = .down .first) :
    (code p L g ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  mma_sites s

private theorem stepAt_up_first (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ j, d.site = .up .first j) :
    (code p L g ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  mma_sites s

private theorem total_first_exit0 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (i32 0) (batchOf p false) = true) :
    (code p L g ent).Lands d 1981 ((7198, .bits 32 x) :: (code p L g ent).facts d)
      (scAt d (.relinq false) fun c => { c with tot := x }) := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem total_first_vote0 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (i32 0) (batchOf p false) = true) :
    (code p L g ent).Lands d 1981 ((7198, .bits 32 x) :: (code p L g ent).facts d)
      (scAt d (.vote false) fun c =>
        { c with tot := x, gx := i32 0, cur := mul32 x (headsW p) }) := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem total_first_exit1 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (batchOf p false) = true)
    (h3 : scmp .ge .s (min32 (addi (i32 0) 31) (batchOf p false)) (batchOf p false) = true) :
    (code p L g ent).Lands d 1981 ((7198, .bits 32 x) :: (code p L g ent).facts d)
      (scAt d (.relinq false) fun c => { c with tot := x }) := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem total_first_vote1 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (batchOf p false) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (i32 0) 31) (batchOf p false)) (batchOf p false) = true) :
    (code p L g ent).Lands d 1981 ((7198, .bits 32 x) :: (code p L g ent).facts d)
      (scAt d (.vote false) fun c =>
        { c with
          tot := x, gx := min32 (addi (i32 0) 31) (batchOf p false),
          cur := addi (ctaW L g) 1 }) := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem total_first_down (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (batchOf p false) = true)
    (h3 : scmp .gt .s (reqOf L g (i32 0)) (batchOf p false) = true) :
    (code p L g ent).Lands d 1981 ((7198, .bits 32 x) :: (code p L g ent).facts d)
      (scAt d (.down .loop) fun c =>
        { c with tot := x, grp := i32 0, acc := mul32 x (headsW p), w := i32 0 }) := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem total_first_word (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (batchOf p false) = true)
    (h3 : ¬scmp .gt .s (reqOf L g (i32 0)) (batchOf p false) = true) :
    (code p L g ent).Lands d 1981 ((7198, .bits 32 x) :: (code p L g ent).facts d)
      (scAt d (.word .loop) fun c =>
        { c with tot := x, grp := i32 0, acc := mul32 x (headsW p) }) := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem stepAt_total_first (hp : Pre p L m) (hg : g < L.threads) (d : D)
    (hs : d.site = .total .first) :
    (code p L g ent).StepAt d := by
  obtain ⟨s, v⟩ := d
  cases hs
  let d0 : D := ⟨.total .first, v⟩
  refine Code.StepAt.of (by site_event (trivial)) ?_
  refine Code.step_shfl_sel
    (nv := fun val => word32 val (afterTotal p L g .first d0))
    Flow.code_1980 (by fact_free) (fun _ _ _ _ _ _ => rfl) rfl rfl
    (fun val => by unfold word32; split <;> simp) ?_
  intro val d' hv
  unfold word32 at hv
  split at hv
  · simp only [Option.some.injEq] at hv
    subst hv
    simp only [afterTotal, Epilogue.Scan.late, scanExit, loopHead, Epilogue.loopOf,
      Bool.false_eq_true, ↓reduceIte]
    rename_i x
    by_cases h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : scmp .ge .s (i32 0) (batchOf p false) = true
      · simp only [h2, ↓reduceIte]; exact total_first_exit0 hp hg d0 x rfl h1 h2
      · simp only [h2]; exact total_first_vote0 hp hg d0 x rfl h1 h2
    · simp only [h1]
      by_cases h2 : scmp .ge .s (addi (i32 0) 31) (batchOf p false) = true
      · simp only [h2, ↓reduceIte]
        by_cases h3 : scmp .ge .s (min32 (addi (i32 0) 31) (batchOf p false))
            (batchOf p false) = true
        · simp only [h3, ↓reduceIte]; exact total_first_exit1 hp hg d0 x rfl h1 h2 h3
        · simp only [h3]; exact total_first_vote1 hp hg d0 x rfl h1 h2 h3
      · simp only [h2]
        by_cases h3 : scmp .gt .s (reqOf L g (i32 0)) (batchOf p false) = true
        · simp only [h3, ↓reduceIte]; exact total_first_down hp hg d0 x rfl h1 h2 h3
        · simp only [h3]; exact total_first_word hp hg d0 x rfl h1 h2 h3
  · simp at hv

theorem stepAt_scan_first (hp : Pre p L m) (hg : g < L.threads) (d : D)
    (hs : d.site = .word .first ∨ d.site = .down .first ∨ (∃ j, d.site = .up .first j) ∨
      d.site = .total .first) :
    (code p L g ent).StepAt d := by
  rcases hs with h | h | h | h
  · exact stepAt_wd_first hp hg d (Or.inl h)
  · exact stepAt_wd_first hp hg d (Or.inr h)
  · exact stepAt_up_first hp hg d h
  · exact stepAt_total_first hp hg d h

end
end PTX.Kernels.TmlFa4Fwd.Proof.Mma
