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

private theorem stepAt_eq0 (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : d.site = .eq 0) :
    (code p L g ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  mma_sites s

private theorem stepAt_eq1 (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : d.site = .eq 1) :
    (code p L g ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  mma_sites s

private theorem stepAt_qk0 (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ j, d.site = .qk 0 j) :
    (code p L g ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  mma_sites s

private theorem stepAt_qk1 (hp : Pre p L m) (_hg : g < L.threads) (d : D)
    (hs : ∃ j, d.site = .qk 1 j) :
    (code p L g ent).StepAt d := by
  have hparams := Epilogue.params hp
  obtain ⟨s, v⟩ := d
  mma_sites s

theorem stepAt_qk01 (hp : Pre p L m) (hg : g < L.threads) (d : D)
    (hs : (∃ b, b.val < 2 ∧ d.site = .eq b) ∨ ∃ b j, b.val < 2 ∧ d.site = .qk b j) :
    (code p L g ent).StepAt d := by
  rcases hs with ⟨b, hb, h⟩ | ⟨b, j, hb, h⟩
  · fin_cases b
    · exact stepAt_eq0 hp hg d h
    · exact stepAt_eq1 hp hg d h
    · simp at hb
    · simp at hb
  · fin_cases b
    · exact stepAt_qk0 hp hg d ⟨j, h⟩
    · exact stepAt_qk1 hp hg d ⟨j, h⟩
    · simp at hb
    · simp at hb

end
end PTX.Kernels.TmlFa4Fwd.Proof.Mma
