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
import Std.Tactic.BVDecide.Normalize.Prop
import Kernels.TmlFa4Fwd.Proof.Ref.StepEarly

public section

/-! # The page-table loop of a warm block

Both rounds' page loads, page stores and row stores. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (i32)

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_pg_warm_ld (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (it : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.pgLd .warm it, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites it

private theorem stepAt_pg_warm_pgSt (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (it : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.pgSt .warm it, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites it

private theorem rwSt_warm0_pgSt (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (h1 : rowCond p L g v .warm 1 = true) :
    (code p L g w ent).Lands ⟨.rwSt .warm 0, v, 0⟩ 954
      ((code p L g w ent).facts ⟨.rwSt .warm 0, v, 0⟩)
      (D.mk' (.pgSt .warm 1) { v with pw := i32 0 }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [rowCond, reduceCtorEq, ↓reduceIte] at h1
  refine ⟨?seg, rfl, rfl, ?inv⟩
  case inv => site_norm; load_inv
  case seg => intro _; site_norm; seg_sym using load_seg

private theorem rwSt_warm0_pgLd_1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) :
    ∃ n, Seg kernel Assumptions.all L g n 954
      ((code p L g w ent).facts ⟨.rwSt .warm 0, v, 0⟩) 921
      (Flow.factsFrom (Flow.live 921) (fun r => if r = 775 then .pred false else
        valueOf p L g w ent (D.mk' (.pgLd .warm 1) v) r)) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem rwSt_warm0_pgLd_2a1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) :
    ∃ n, Seg kernel Assumptions.all L g n 921
      (Flow.factsFrom (Flow.live 921) (fun r => if r = 775 then .pred false else
        valueOf p L g w ent (D.mk' (.pgLd .warm 1) v) r)) 930
      (Flow.factsFrom (Flow.live 930) (valueOf p L g w ent (D.mk' (.pgLd .warm 1) v))) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem rwSt_warm0_pgLd_2a2 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) :
    ∃ n, Seg kernel Assumptions.all L g n 930
      (Flow.factsFrom (Flow.live 930) (valueOf p L g w ent (D.mk' (.pgLd .warm 1) v))) 937
      (Flow.factsFrom (Flow.live 937) (valueOf p L g w ent (D.mk' (.pgLd .warm 1) v))) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem rwSt_warm0_pgLd_2a3 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (r60 : BitVec 64) (h1 : ¬geW r60 v.ukw = true) :
    ∃ n, Seg kernel Assumptions.all L g n 937
      (Flow.factsFrom (Flow.live 937) (fun r => if r = 1120 then .bits 32 r60 else
        valueOf p L g w ent (D.mk' (.pgLd .warm 1) v) r)) 940
      (Flow.factsFrom (Flow.live 940) (fun r => if r = 1120 then .bits 32 r60 else
        valueOf p L g w ent (D.mk' (.pgLd .warm 1) v) r)) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem rwSt_warm0_pgLd_2b (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) :
    ∃ n, Seg kernel Assumptions.all L g n 940
      (Flow.factsFrom (Flow.live 940) (valueOf p L g w ent (D.mk' (.pgLd .warm 1) v)))
      (Site.pgLd .warm 1).pc
      ((code p L g w ent).facts (D.mk' (.pgLd .warm 1) v)) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  seg_sym using load_seg

private theorem val_1120 (v : V) :
    (fun r => if r = 1120 then .bits 32 (row0 p L g v .warm 1) else
      valueOf p L g w ent (D.mk' (.pgLd .warm 1) v) r) =
    valueOf p L g w ent (D.mk' (.pgLd .warm 1) v) := by
  funext r
  split_ifs with h
  · subst h; rfl
  · rfl

private theorem rwSt_warm0_pgLd (hp : Pre p L m) (hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (h1 : ¬rowCond p L g v .warm 1 = true) :
    (code p L g w ent).Lands ⟨.rwSt .warm 0, v, 0⟩ 954
      ((code p L g w ent).facts ⟨.rwSt .warm 0, v, 0⟩)
      (D.mk' (.pgLd .warm 1) v) := by
  refine ⟨?seg, rfl, rfl, ?inv⟩
  case inv => site_norm; load_inv
  case seg =>
    intro _
    simp only [rowCond, reduceCtorEq, ↓reduceIte] at h1
    have h2a3 := rwSt_warm0_pgLd_2a3 (ent := ent) hp hg hw v (row0 p L g v .warm 1) h1
    rw [val_1120] at h2a3
    exact Seg.comp_ex (rwSt_warm0_pgLd_1 hp hg hw v)
      (Seg.comp_ex (rwSt_warm0_pgLd_2a1 hp hg hw v)
        (Seg.comp_ex (rwSt_warm0_pgLd_2a2 hp hg hw v)
          (Seg.comp_ex h2a3 (rwSt_warm0_pgLd_2b hp hg hw v))))

private theorem stepAt_pg_warm_rwSt0 (hp : Pre p L m) (hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.rwSt .warm 0, v, 0⟩ := by
  refine Code.StepAt.of (by site_event (trivial)) ?_
  refine Code.step_vec_last (dn := pgEnter p L g ⟨.rwSt .warm 0, v, 0⟩ .warm 1)
    Flow.code_953 rfl (by simp) (fun _ => rfl) rfl ?_
  simp only [pgEnter, D.iteS]
  split_ifs with h1
  · exact rwSt_warm0_pgSt hp hg hw v h1
  · exact rwSt_warm0_pgLd hp hg hw v h1

private theorem stepAt_pg_warm_rwSt1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.rwSt .warm 1, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

theorem stepAt_pg_warm (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hk : d.k = 0)
    (hs : (∃ it, d.site = .pgLd .warm it) ∨ (∃ it, d.site = .pgSt .warm it) ∨
      ∃ it, d.site = .rwSt .warm it) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with ⟨it, rfl⟩ | ⟨it, rfl⟩ | ⟨it, rfl⟩
  · exact stepAt_pg_warm_ld hp _hg hw it v
  · exact stepAt_pg_warm_pgSt hp _hg hw it v
  · fin_cases it
    · exact stepAt_pg_warm_rwSt0 hp _hg hw v
    · exact stepAt_pg_warm_rwSt1 hp _hg hw v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
