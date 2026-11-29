-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Correction.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code16
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Correction.Base
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepCorrection

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem lands_tiles_f (hp : Pre p L m) (v : V) (x : BitVec 64)
    (h1 : Epilogue.divOk (coords p L g { v.sc with nt := x }).n1
      (coords p L g { v.sc with nt := x }).d1 = true)
    (h2 : Epilogue.divOk (coords p L g { v.sc with nt := x }).n2
      (coords p L g { v.sc with nt := x }).d2 = true)
    (hb : Epilogue.scmp .lt .s (Epilogue.chosen { v.sc with nt := x }) (Epilogue.paramW p.batch) =
      false) :
    (code p L g).Lands ⟨.tiles false, v, 0⟩ 7885
      ((5916, .bits 32 x) :: (code p L g).facts ⟨.tiles false, v, 0⟩)
      (D.mk' (.wend false) { v with sc := { v.sc with nt := x } }) := by
  have hparams := params hp
  simp only [coords] at h1 h2
  lands_auto (corr_seg) (corr_inv)

private theorem lands_tiles_t (hp : Pre p L m) (v : V) (x : BitVec 64)
    (h1 : Epilogue.divOk (coords p L g { v.sc with nt := x }).n1
      (coords p L g { v.sc with nt := x }).d1 = true)
    (h2 : Epilogue.divOk (coords p L g { v.sc with nt := x }).n2
      (coords p L g { v.sc with nt := x }).d2 = true)
    (hb : Epilogue.scmp .lt .s (Epilogue.chosen { v.sc with nt := x }) (Epilogue.paramW p.batch) =
      true) :
    (code p L g).Lands ⟨.tiles false, v, 0⟩ 7885
      ((5916, .bits 32 x) :: (code p L g).facts ⟨.tiles false, v, 0⟩)
      (D.mk' .q0 { v with sc := { v.sc with nt := x } }) := by
  have hparams := params hp
  simp only [coords] at h1 h2
  lands_auto (corr_seg) (corr_inv)

private theorem dead_tiles_1 (hp : Pre p L m) (v : V) (x : BitVec 64)
    (h1 : ¬Epilogue.divOk (coords p L g { v.sc with nt := x }).n1
      (coords p L g { v.sc with nt := x }).d1 = true) :
    PTX.Flow.DeadFrom kernel Assumptions.all L g 7885
      ((5916, .bits 32 x) :: (code p L g).facts ⟨.tiles false, v, 0⟩) := by
  have hparams := params hp
  simp only [coords] at h1
  dead_close (corr_seg)

private theorem dead_tiles_2 (hp : Pre p L m) (v : V) (x : BitVec 64)
    (h1 : Epilogue.divOk (coords p L g { v.sc with nt := x }).n1
      (coords p L g { v.sc with nt := x }).d1 = true)
    (h2 : ¬Epilogue.divOk (coords p L g { v.sc with nt := x }).n2
      (coords p L g { v.sc with nt := x }).d2 = true) :
    PTX.Flow.DeadFrom kernel Assumptions.all L g 7885
      ((5916, .bits 32 x) :: (code p L g).facts ⟨.tiles false, v, 0⟩) := by
  have hparams := params hp
  simp only [coords] at h1 h2
  dead_close (corr_seg)

theorem stepAt_tiles (hp : Pre p L m) (_hg : g < L.threads) (d : D) (hk : d.k = 0)
    (hs : d.site = .tiles false) :
    (code p L g).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  subst hs
  refine PTX.Flow.Code.StepAt.of (by site_event (trivial)) ?_
  refine' PTX.Flow.Code.step_shfl_dead
    (nv := fun recv => match recv with
      | .bits 32 x => (afterTiles p L g ⟨.tiles false, v, 0⟩ x).map some
      | _ => some none)
    ?hc ?hr ?hn rfl rfl ?hl ?hdead
  case hc => code_lookup
  case hr => fact_free
  case hn => intro _ _ _ _ _ _; rfl
  case hl =>
    intro rv d' hv
    split at hv
    · rename_i x
      simp only [afterTiles, D.mk', D.ite] at hv
      split at hv
      · rename_i h1
        split at hv
        · rename_i h2
          simp only [Option.map_some, Option.some.injEq] at hv
          subst hv
          cases hb : Epilogue.scmp .lt .s (Epilogue.chosen { v.sc with nt := x })
              (Epilogue.paramW p.batch)
          · simp only [Bool.false_eq_true, ite_false]
            exact lands_tiles_f hp v x h1 h2 hb
          · simp only [ite_true]
            exact lands_tiles_t hp v x h1 h2 hb
        · simp at hv
      · simp at hv
    · simp at hv
  case hdead =>
    intro rv hv _
    split at hv
    · rename_i x
      simp only [afterTiles, D.mk', D.ite] at hv
      split at hv
      · rename_i h1
        split at hv
        · simp at hv
        · rename_i h2
          exact dead_tiles_2 hp v x h1 h2
      · rename_i h1
        exact dead_tiles_1 hp v x h1
    · simp at hv

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction
