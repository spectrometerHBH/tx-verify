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

/-! # The used-K read and the first block's page-table loop

The used-K read (`uk`, whose segment computes the tile's setup and enters the first round), and
the page loads and the two local stores of both rounds. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (i32)

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem uk_pgSt (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : rowCond p L g (withSetup p L g { v with ukw := x }) .prime 0 = true) :
    (code p L g w ent).Lands ⟨.uk, v, 0⟩ 386
      ((1086, .bits 32 x) :: Code.dropReg 1086 ((code p L g w ent).facts ⟨.uk, v, 0⟩))
      (D.mk' (.pgSt .prime 0) { withSetup p L g { v with ukw := x } with pw := i32 0 }) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [rowCond, ↓reduceIte] at h1
  lands_auto (load_seg) (load_inv)

private theorem uk_pgLd_1 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64) :
    ∃ n, Seg kernel Assumptions.all L g n 386
      ((1086, .bits 32 x) :: Code.dropReg 1086 ((code p L g w ent).facts ⟨.uk, v, 0⟩)) 488
      (Flow.factsFrom (Flow.live 488) (fun r => if r = 772 then .pred true else
        valueOf p L g w ent (D.mk' (.pgLd .prime 0) (withSetup p L g { v with ukw := x })) r)) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  site_norm
  try drop_norm
  seg_sym using load_seg

private theorem uk_pgLd_2 (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : ¬rowCond p L g (withSetup p L g { v with ukw := x }) .prime 0 = true) :
    ∃ n, Seg kernel Assumptions.all L g n 488
      (Flow.factsFrom (Flow.live 488) (fun r => if r = 772 then .pred true else
        valueOf p L g w ent (D.mk' (.pgLd .prime 0) (withSetup p L g { v with ukw := x })) r))
      (Site.pgLd .prime 0).pc
      ((code p L g w ent).facts
        (D.mk' (.pgLd .prime 0) (withSetup p L g { v with ukw := x }))) := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  simp only [rowCond, ↓reduceIte] at h1
  site_norm
  seg_sym using load_seg

private theorem uk_pgLd (hp : Pre p L m) (hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) (x : BitVec 64)
    (h1 : ¬rowCond p L g (withSetup p L g { v with ukw := x }) .prime 0 = true) :
    (code p L g w ent).Lands ⟨.uk, v, 0⟩ 386
      ((1086, .bits 32 x) :: Code.dropReg 1086 ((code p L g w ent).facts ⟨.uk, v, 0⟩))
      (D.mk' (.pgLd .prime 0) (withSetup p L g { v with ukw := x })) := by
  refine ⟨?seg, rfl, rfl, ?inv⟩
  case inv => site_norm; load_inv
  case seg =>
    intro _
    exact Seg.comp_ex (uk_pgLd_1 hp hg hw v x) (uk_pgLd_2 hp hg hw v x h1)

private theorem stepAt_pg_prime_uk (hp : Pre p L m) (hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (v : V) : (code p L g w ent).StepAt ⟨.uk, v, 0⟩ := by
  refine Code.StepAt.of (by site_event (trivial)) ?_
  refine Code.step_load_sel
    (nv := fun val => word32 val fun x =>
      pgEnter p L g (D.mk' .uk (withSetup p L g { v with ukw := x })) .prime 0)
    Flow.code_385 rfl rfl rfl rfl
    (fun _ _ _ h => by simp [code, succ, h])
    (fun _ _ _ h => Or.inl (by simp [code, succ, h]))
    rfl rfl (fun val => by unfold word32; split <;> simp) ?_
  intro val d' hv
  unfold word32 at hv
  split at hv
  · simp only [Option.some.injEq] at hv
    subst hv
    simp only [pgEnter, D.iteS]
    split_ifs with h1
    · exact uk_pgSt hp hg hw v _ h1
    · exact uk_pgLd hp hg hw v _ h1
  · simp at hv

private theorem stepAt_pg_prime_ld (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (it : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.pgLd .prime it, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites it

private theorem stepAt_pg_prime_pgSt (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (it : Fin 2) (v : V) : (code p L g w ent).StepAt ⟨.pgSt .prime it, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites it

private theorem stepAt_pg_prime_rwSt0 (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V) : (code p L g w ent).StepAt ⟨.rwSt .prime 0, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

private theorem stepAt_pg_prime_rwSt1 (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (v : V) : (code p L g w ent).StepAt ⟨.rwSt .prime 1, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_step

theorem stepAt_pg_prime (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15) (d : D)
    (hk : d.k = 0)
    (hs : d.site = .uk ∨ (∃ it, d.site = .pgLd .prime it) ∨
      (∃ it, d.site = .pgSt .prime it) ∨ ∃ it, d.site = .rwSt .prime it) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with rfl | ⟨it, rfl⟩ | ⟨it, rfl⟩ | ⟨it, rfl⟩
  · exact stepAt_pg_prime_uk hp _hg hw v
  · exact stepAt_pg_prime_ld hp _hg hw it v
  · exact stepAt_pg_prime_pgSt hp _hg hw it v
  · fin_cases it
    · exact stepAt_pg_prime_rwSt0 hp _hg hw v
    · exact stepAt_pg_prime_rwSt1 hp _hg hw v

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
