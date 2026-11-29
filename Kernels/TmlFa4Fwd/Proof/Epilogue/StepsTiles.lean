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

private theorem tiles_first_q0 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .tiles false)
    (h1 : divOk (coords p L g { d with nt := x }).n1 (coords p L g { d with nt := x }).d1 = true)
    (h2 : divOk (coords p L g { d with nt := x }).n2 (coords p L g { d with nt := x }).d2 = true)
    (h3 : scmp .lt .s (chosen { d with nt := x }) (paramW p.batch) = true) :
    (code p L g ent).Lands d 2899 ((2355, .bits 32 x) :: (code p L g ent).facts d)
      { d with nt := x, site := .q0 } := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  simp only [coords] at h1 h2
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem tiles_first_exit (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .tiles false)
    (h1 : divOk (coords p L g { d with nt := x }).n1 (coords p L g { d with nt := x }).d1 = true)
    (h2 : divOk (coords p L g { d with nt := x }).n2 (coords p L g { d with nt := x }).d2 = true)
    (h3 : ¬scmp .lt .s (chosen { d with nt := x }) (paramW p.batch) = true) :
    (code p L g ent).Lands d 2899 ((2355, .bits 32 x) :: (code p L g ent).facts d)
      { d with nt := x, site := .exit false } := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  simp only [coords] at h1 h2
  lands_auto (ep_seg) (exact fun _ => trivial)

private theorem tiles_first_dead2 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .tiles false)
    (h1 : divOk (coords p L g { d with nt := x }).n1 (coords p L g { d with nt := x }).d1 = true)
    (h2 : ¬divOk (coords p L g { d with nt := x }).n2
      (coords p L g { d with nt := x }).d2 = true) :
    DeadFrom kernel Assumptions.all L g 2899 ((2355, .bits 32 x) :: (code p L g ent).facts d) := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  simp only [coords] at h1 h2
  dead_close (ep_seg)

private theorem tiles_first_dead1 (hp : Pre p L m) (_hg : g < L.threads) (d : D) (x : BitVec 64)
    (hs : d.site = .tiles false)
    (h1 : ¬divOk (coords p L g { d with nt := x }).n1
      (coords p L g { d with nt := x }).d1 = true) :
    DeadFrom kernel Assumptions.all L g 2899 ((2355, .bits 32 x) :: (code p L g ent).facts d) := by
  have hparams := params hp
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  simp only [coords] at h1
  dead_close (ep_seg)

theorem stepAt_tiles_first (hp : Pre p L m) (hg : g < L.threads) (d : D)
    (hs : d.site = .tiles false) :
    (code p L g ent).StepAt d := by
  obtain ⟨s, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv, nt, c0, c1⟩ := d
  cases hs
  let d0 : D := ⟨.tiles false, w, dn, tl, u1, u2, u4, u8, u16, tot, grp, acc, gx, cur, bal, pv,
    nt, c0, c1⟩
  refine Code.StepAt.of (by site_event (trivial)) ?_
  refine Code.step_shfl_dead
    (nv := fun v => match v with
      | .bits 32 x => (afterTiles p L g d0 x).map some
      | _ => some none)
    Flow.code_2898 (by fact_free) (fun _ _ _ _ _ _ => rfl) rfl rfl ?_ ?_
  · intro v d' hv
    split at hv
    · simp only [afterTiles] at hv
      split_ifs at hv with h1 h2 h3
      · simp only [Option.map_some, Option.some.injEq] at hv; subst hv
        exact tiles_first_q0 hp hg d0 _ rfl h1 h2 h3
      · simp only [Option.map_some, Option.some.injEq] at hv; subst hv
        exact tiles_first_exit hp hg d0 _ rfl h1 h2 h3
      · simp at hv
      · simp at hv
    · simp at hv
  · intro v hv _
    split at hv
    · rename_i x
      simp only [afterTiles] at hv
      by_cases h1 : divOk (coords p L g { d0 with nt := x }).n1
          (coords p L g { d0 with nt := x }).d1 = true
      · simp only [h1, ↓reduceIte] at hv
        by_cases h2 : divOk (coords p L g { d0 with nt := x }).n2
            (coords p L g { d0 with nt := x }).d2 = true
        · simp only [h2, ↓reduceIte] at hv; simp at hv
        · exact tiles_first_dead2 hp hg d0 x rfl h1 h2
      · exact tiles_first_dead1 hp hg d0 x rfl h1
    · simp at hv

end
end PTX.Kernels.TmlFa4Fwd.Proof.Epilogue
