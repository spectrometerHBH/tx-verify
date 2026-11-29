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

/-! # The high-word shuffles of the first block's K packet

Per row the shuffle of the high word of its address (the other shuffle and the copies
are `StepsRowsPrimeKL.lean`, `StepsRowsPrimeKC.lean`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem stepAt_rows_primeK_xh_0 (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 4) (v : V) :
    (code p L g w ent).StepAt ⟨.xh .prime false ⟨i.val, by omega⟩, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

private theorem stepAt_rows_primeK_xh_1 (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 4) (v : V) :
    (code p L g w ent).StepAt ⟨.xh .prime false ⟨i.val + 4, by omega⟩, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

private theorem stepAt_rows_primeK_xh_2a (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.xh .prime false ⟨i.val + 8, by omega⟩, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

private theorem stepAt_rows_primeK_xh_2b (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.xh .prime false ⟨i.val + 10, by omega⟩, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

private theorem stepAt_rows_primeK_xh_3a (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.xh .prime false ⟨i.val + 12, by omega⟩, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

private theorem stepAt_rows_primeK_xh_3b (hp : Pre p L m) (_hg : g < L.threads)
    (hw : w = 14 ∨ w = 15) (i : Fin 2) (v : V) :
    (code p L g w ent).StepAt ⟨.xh .prime false ⟨i.val + 14, by omega⟩, v, 0⟩ := by
  have hparams := Epilogue.params hp
  obtain ⟨_h13, _h12, _h7, _h8⟩ := warp_facts hw
  load_sites i

theorem stepAt_rows_primeK_xh (hp : Pre p L m) (_hg : g < L.threads) (hw : w = 14 ∨ w = 15)
    (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xh .prime false i) :
    (code p L g w ent).StepAt d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  rcases hs with ⟨i, rfl⟩
  if h0 : i.val < 4 then
    exact stepAt_rows_primeK_xh_0 hp _hg hw ⟨i.val, h0⟩ v
  else if h1 : i.val < 8 then
    have h := stepAt_rows_primeK_xh_1 (ent := ent) hp _hg hw ⟨i.val - 4, by omega⟩ v
    have heq : (⟨(i.val - 4) + 4, by omega⟩ : Fin 16) = i := by ext; dsimp; omega
    rwa [heq] at h
  else if h2 : i.val < 10 then
    have h := stepAt_rows_primeK_xh_2a (ent := ent) hp _hg hw ⟨i.val - 8, by omega⟩ v
    have heq : (⟨(i.val - 8) + 8, by omega⟩ : Fin 16) = i := by ext; dsimp; omega
    rwa [heq] at h
  else if h3 : i.val < 12 then
    have h := stepAt_rows_primeK_xh_2b (ent := ent) hp _hg hw ⟨i.val - 10, by omega⟩ v
    have heq : (⟨(i.val - 10) + 10, by omega⟩ : Fin 16) = i := by ext; dsimp; omega
    rwa [heq] at h
  else if h4 : i.val < 14 then
    have h := stepAt_rows_primeK_xh_3a (ent := ent) hp _hg hw ⟨i.val - 12, by omega⟩ v
    have heq : (⟨(i.val - 12) + 12, by omega⟩ : Fin 16) = i := by ext; dsimp; omega
    rwa [heq] at h
  else
    have h := stepAt_rows_primeK_xh_3b (ent := ent) hp _hg hw ⟨i.val - 14, by omega⟩ v
    have heq : (⟨(i.val - 14) + 14, by omega⟩ : Fin 16) = i := by ext; dsimp; omega
    rwa [heq] at h

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
