-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Epilogue.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code5
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Epilogue.Base
import Lemmas.Flow.Step.SiteCases
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepEpilogue

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Epilogue
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat} {ent : Nat → Value}

theorem stepAt_start (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : d.site = .start) :
    (code p L g ent).StepAt d := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  site_cases s skip_by (simp at hs)
    trans [succ, word32, tlOf, afterTotal, loopHead, scanExit, loopOf, Scan.late, storeNext]
    seg_by (ep_seg) inv_by (exact fun _ => trivial) guard_by (trivial)

theorem stepAt_word_first (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : d.site = .word .first) :
    (code p L g ent).StepAt d := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  site_cases s skip_by (simp at hs)
    trans [succ, word32, tlOf, afterTotal, loopHead, scanExit, loopOf, Scan.late, storeNext]
    seg_by (ep_seg) inv_by (exact fun _ => trivial) guard_by (trivial)

theorem stepAt_down_first (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : d.site = .down .first) :
    (code p L g ent).StepAt d := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  site_cases s skip_by (simp at hs)
    trans [succ, word32, tlOf, afterTotal, loopHead, scanExit, loopOf, Scan.late, storeNext]
    seg_by (ep_seg) inv_by (exact fun _ => trivial) guard_by (trivial)

theorem stepAt_up_first (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ j, d.site = .up .first j) :
    (code p L g ent).StepAt d := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  site_cases s skip_by (simp at hs)
    trans [succ, word32, tlOf, afterTotal, loopHead, scanExit, loopOf, Scan.late, storeNext]
    seg_by (ep_seg) inv_by (exact fun _ => trivial) guard_by (trivial)

private theorem total_first_exit0 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (i32 0) (batchOf p false) = true) :
    (code p L g ent).Lands d 2817 ((7222, .bits 32 x) :: (code p L g ent).facts d)
      { d with tot := x, site := .exit false } := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem total_first_vote0 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (i32 0) (batchOf p false) = true) :
    (code p L g ent).Lands d 2817 ((7222, .bits 32 x) :: (code p L g ent).facts d)
      { d with tot := x, site := .vote false, gx := i32 0, cur := mul32 x (headsW p) } := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem total_first_exit1 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (batchOf p false) = true)
    (h3 : scmp .ge .s (min32 (addi (i32 0) 31) (batchOf p false)) (batchOf p false) = true) :
    (code p L g ent).Lands d 2817 ((7222, .bits 32 x) :: (code p L g ent).facts d)
      { d with tot := x, site := .exit false } := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem total_first_vote1 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : scmp .ge .s (addi (i32 0) 31) (batchOf p false) = true)
    (h3 : ¬scmp .ge .s (min32 (addi (i32 0) 31) (batchOf p false)) (batchOf p false) = true) :
    (code p L g ent).Lands d 2817 ((7222, .bits 32 x) :: (code p L g ent).facts d)
      ({ d with
        tot := x, site := .vote false,
        gx := min32 (addi (i32 0) 31) (batchOf p false), cur := addi (ctaW L g) 1 }) := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem total_first_down (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (batchOf p false) = true)
    (h3 : scmp .gt .s (reqOf L g (i32 0)) (batchOf p false) = true) :
    (code p L g ent).Lands d 2817 ((7222, .bits 32 x) :: (code p L g ent).facts d)
      ({ d with
        tot := x, site := .down .loop, grp := i32 0,
        acc := mul32 x (headsW p), w := i32 0 }) := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem total_first_word (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .total .first)
    (h1 : ¬scmp .gt .s (mul32 x (headsW p)) (ctaW L g) = true)
    (h2 : ¬scmp .ge .s (addi (i32 0) 31) (batchOf p false) = true)
    (h3 : ¬scmp .gt .s (reqOf L g (i32 0)) (batchOf p false) = true) :
    (code p L g ent).Lands d 2817 ((7222, .bits 32 x) :: (code p L g ent).facts d)
      { d with tot := x, site := .word .loop, grp := i32 0, acc := mul32 x (headsW p) } := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  lands_auto (ep_seg) (exact fun _ => trivial)

theorem stepAt_total_first (hp : Pre p L m) (hg : g < L.threads) (d : D)
    (hs : d.site = .total .first) :
    (code p L g ent).StepAt d := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  let d0 : D := ⟨.total .first, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv,
    nt, c0, c1⟩
  refine Code.StepAt.of (by site_event (trivial)) ?_
  refine Code.step_shfl_sel
    (nv := fun v => word32 v (afterTotal p L g .first d0))
    Flow.code_2816 (by fact_free) (fun _ _ _ _ _ _ => rfl) rfl rfl
    (fun v => by unfold word32; split <;> simp) ?_
  intro v d' hv
  unfold word32 at hv
  split at hv
  · simp only [Option.some.injEq] at hv
    subst hv
    simp only [afterTotal, Scan.late, scanExit, loopHead, loopOf, Bool.false_eq_true, ↓reduceIte]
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

end
end PTX.Kernels.TmlFa4Fwd.Proof.Epilogue
