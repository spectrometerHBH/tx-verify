-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Shape
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code7
import Kernels.TmlFa4Fwd.Proof.Cert.Code8
import Kernels.TmlFa4Fwd.Proof.Cert.Code9
import Kernels.TmlFa4Fwd.Proof.Cert.Code10
import Kernels.TmlFa4Fwd.Proof.Cert.Code11
import Kernels.TmlFa4Fwd.Proof.Cert.Code12
import Kernels.TmlFa4Fwd.Proof.Cert.Code13
import Kernels.TmlFa4Fwd.Proof.Cert.Code14
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Softmax.ShapeBiasBar
import Kernels.TmlFa4Fwd.Proof.Softmax.ShapeBiasPoll
import Kernels.TmlFa4Fwd.Proof.Softmax.ShapePArrive
import Kernels.TmlFa4Fwd.Proof.Softmax.ShapePElect
import Std.Tactic.BVDecide.Normalize.Prop

public section

/-! # The softmax warps' shape table at the control sites -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem shapeAt_ctl1 (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : d.site = .setmax ∨ d.site = .bar1 ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk ∨
      d.site = .wq) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk
  soft_shape

private theorem shapeAt_ctl3 (_hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ b, d.site = .stat b) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk
  soft_shape except [.stat _ => (by soft_st)]

private theorem shapeAt_ctl5 (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : (∃ r, d.site = .pwend r) ∨ ∃ k, d.site = .fin k) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk
  soft_shape except [.fin _ => (by soft_st)]

set_option hygiene false in
local macro "soft_narr" : tactic => `(tactic| (
  intro t ins e o hat hi hc hf
  obtain rfl := Option.some.inj (hc.symm.trans (by code_lookup))
  have hr : t.regs 5127 = some (.bits 32 (nbW L g)) :=
    (PTX.Flow.regs_of_factsFrom hat.2.2.2.2 (by lit_mem)).trans
      (by simp only [valueOf, values, valuesStart, valuesRole, valuesTile, valuesP1, valuesBias,
        valuesPlain, valuesFin, lookupLit, Option.getD_some, Option.getD_none] <;> rfl)
  refine PTX.Flow.shape_barArriveR hf (by simp only [readBits, readReg, hr] <;> rfl)
    (nbW_tlt ‹Pre _ _ _›) (by simp only [readBits] <;> rfl) (by decide) (by decide)
    (by rw [‹Pre _ _ _›.block]; decide) ?_
  all_goals simp only [Ev, nbW_tval ‹Pre _ _ _›, trunc_imm64]))

private theorem shapeAt_ctl6 (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : (∃ r, d.site = .narr r) ∨ d.site = .finarr) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk
  cases s <;> simp at hs
  · rename_i r
    cases r <;> soft_narr
  · soft_narr

private theorem shapeAt_ctl7 (_hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ r k, d.site = .pwst r k) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk
  soft_shape

private theorem shapeAt_ctl8 (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : (∃ l, d.site = .wend l) ∨ (∃ l, d.site = .barEnd l) ∨ (∃ l, d.site = .exit l)) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k, acc⟩ := d
  cases hk
  soft_shape

theorem shapeAt_ctl (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : d.site = .setmax ∨ d.site = .bar1 ∨ d.site = .q0 ∨ d.site = .q1 ∨ d.site = .uk ∨
      d.site = .wq ∨ (∃ r, d.site = .ws r) ∨ (∃ b, d.site = .wb b) ∨ (∃ b, d.site = .fence b) ∨
      (∃ b, d.site = .bsync b) ∨ (∃ b, d.site = .barr b) ∨ (∃ b, d.site = .stat b) ∨
      (∃ r, d.site = .narr r) ∨ (∃ r k, d.site = .pwst r k) ∨ (∃ r, d.site = .parr r) ∨
      (∃ r, d.site = .pws r) ∨ (∃ r, d.site = .pel r) ∨ (∃ r, d.site = .parr2 r) ∨
      (∃ r, d.site = .pwend r) ∨ (∃ k, d.site = .fin k) ∨ d.site = .finarr ∨
      (∃ l, d.site = .wend l) ∨ (∃ l, d.site = .barEnd l) ∨ (∃ l, d.site = .exit l)) :
    (code p L g).ShapeAt (Ev p L g) d := by
  obtain ⟨s, v, k, acc⟩ := d
  simp only at hk hs
  cases s <;>
    first
    | (refine shapeAt_ctl1 hp _ hk ?_; simp; done)
    | (refine @shapeAt_biasPoll p L m g hp _ hk ?_; simp; done)
    | (refine @shapeAt_biasBar p L m g hp _ hk ?_; simp; done)
    | (refine shapeAt_ctl3 hp _ hk ?_; simp; done)
    | (refine @shapeAt_pArrive p L m g hp _ hk ?_; simp; done)
    | (refine @shapeAt_pElect p L m g hp _ hk ?_; simp; done)
    | (refine shapeAt_ctl5 hp _ hk ?_; simp; done)
    | (refine shapeAt_ctl6 hp _ hk ?_; simp; done)
    | (refine shapeAt_ctl7 hp _ hk ?_; simp; done)
    | (refine shapeAt_ctl8 hp _ hk ?_; simp; done)
    | (simp at hs)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax
