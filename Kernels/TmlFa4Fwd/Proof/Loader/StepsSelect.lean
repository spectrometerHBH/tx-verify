-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Loader.Machine
import Kernels.TmlFa4Fwd.Proof.Cert.Code0
import Kernels.TmlFa4Fwd.Proof.Cert.Code1
import Kernels.TmlFa4Fwd.Proof.Cert.Code2
import Kernels.TmlFa4Fwd.Proof.Cert.Code3
import Kernels.TmlFa4Fwd.Proof.Cert.Code5
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Epilogue.Base
import Kernels.TmlFa4Fwd.Proof.Loader.Base
import Lemmas.Flow.Step.SiteIte
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepEarly

public section

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (scmp chosen paramW)

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_select_vote (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (l : Bool) (v : V) : (code p L g w ent).StepAt ⟨.vote l, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites l

private theorem stepAt_select_pre (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (l : Bool) (v : V) : (code p L g w ent).StepAt ⟨.pre l, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites l

private theorem stepAt_select_tilesT (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.tiles true, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem tiles_false_q0 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : Epilogue.divOk (coords p L g { v.sc with nt := x }).n1
      (coords p L g { v.sc with nt := x }).d1 = true)
    (h2 : Epilogue.divOk (coords p L g { v.sc with nt := x }).n2
      (coords p L g { v.sc with nt := x }).d2 = true)
    (h3 : scmp .lt .s (chosen { v.sc with nt := x }) (paramW p.batch) = true) :
    (code p L g w ent).Lands ⟨.tiles false, v, 0⟩ 309
      ((1754, .bits 32 x) :: (code p L g w ent).facts ⟨.tiles false, v, 0⟩)
      (D.mk' .q0 (drain0 ({ v with
        sc := { v.sc with nt := x },
        co := coords p L g { v.sc with nt := x } }))) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [coords] at h1 h2
  refine ⟨?seg, rfl, rfl, ?inv⟩
  case inv => site_norm; load_inv
  case seg => intro _; site_norm; seg_sym using load_seg

private theorem tiles_false_dw0 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : Epilogue.divOk (coords p L g { v.sc with nt := x }).n1
      (coords p L g { v.sc with nt := x }).d1 = true)
    (h2 : Epilogue.divOk (coords p L g { v.sc with nt := x }).n2
      (coords p L g { v.sc with nt := x }).d2 = true)
    (h3 : ¬scmp .lt .s (chosen { v.sc with nt := x }) (paramW p.batch) = true) :
    (code p L g w ent).Lands ⟨.tiles false, v, 0⟩ 309
      ((1754, .bits 32 x) :: (code p L g w ent).facts ⟨.tiles false, v, 0⟩)
      (D.mk' (.dw 0) (drain0 ({ v with
        sc := { v.sc with nt := x },
        co := coords p L g { v.sc with nt := x } }))) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [coords] at h1 h2
  refine ⟨?seg, rfl, rfl, ?inv⟩
  case inv => site_norm; load_inv
  case seg => intro _; site_norm; seg_sym using load_seg

private theorem tiles_false_dead2 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : Epilogue.divOk (coords p L g { v.sc with nt := x }).n1
      (coords p L g { v.sc with nt := x }).d1 = true)
    (h2 : ¬Epilogue.divOk (coords p L g { v.sc with nt := x }).n2
      (coords p L g { v.sc with nt := x }).d2 = true) :
    DeadFrom kernel Assumptions.all L g 309
      ((1754, .bits 32 x) :: (code p L g w ent).facts ⟨.tiles false, v, 0⟩) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [coords] at h1 h2
  dead_close (load_seg)

private theorem tiles_false_dead1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : ¬Epilogue.divOk (coords p L g { v.sc with nt := x }).n1
      (coords p L g { v.sc with nt := x }).d1 = true) :
    DeadFrom kernel Assumptions.all L g 309
      ((1754, .bits 32 x) :: (code p L g w ent).facts ⟨.tiles false, v, 0⟩) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [coords] at h1
  dead_close (load_seg)

private theorem stepAt_select_tilesF (hp : Pre p L m) (hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.tiles false, v, 0⟩ := by
  refine Code.StepAt.of (by site_event (trivial)) ?_
  refine Code.step_shfl_dead
    (nv := fun val => match val with
      | .bits 32 x => (afterTiles p L g ⟨.tiles false, v, 0⟩ x).map some
      | _ => some none)
    Flow.code_308 (by fact_free) (fun _ _ _ _ _ _ => rfl) rfl rfl ?_ ?_
  · intro val d' hv
    split at hv
    · simp only [afterTiles, D.mk', D.ite] at hv
      split_ifs at hv with h1 h2 h3
      · simp only [Option.map_some, Option.some.injEq] at hv; subst hv
        exact tiles_false_q0 hp hg hw v _ h1 h2 h3
      · simp only [Option.map_some, Option.some.injEq] at hv; subst hv
        exact tiles_false_dw0 hp hg hw v _ h1 h2 h3
      · simp at hv
      · simp at hv
    · simp at hv
  · intro val hv _
    split at hv
    · simp only [afterTiles, D.mk'] at hv
      split_ifs at hv with h1 h2
      · simp at hv
      · exact tiles_false_dead2 hp hg hw v _ (by simpa using h1) (by simpa using h2)
      · exact tiles_false_dead1 hp hg hw v _ (by simpa using h1)
    · simp at hv

theorem stepAt_select (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hk : d.k = 0)
    (hs : (∃ l, d.site = .vote l) ∨ (∃ l, d.site = .pre l) ∨ d.site = .tiles true ∨
      d.site = .tiles false) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl | rfl
  · exact stepAt_select_vote hp _hg hw l v
  · exact stepAt_select_pre hp _hg hw l v
  · exact stepAt_select_tilesT hp _hg hw v
  · exact stepAt_select_tilesF hp _hg hw v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
