-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Loader.Shape
import Kernels.TmlFa4Fwd.Proof.Cert.Code0
import Kernels.TmlFa4Fwd.Proof.Cert.Code1
import Kernels.TmlFa4Fwd.Proof.Cert.Code2
import Kernels.TmlFa4Fwd.Proof.Cert.Code3
import Kernels.TmlFa4Fwd.Proof.Cert.Code5
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Lemmas.Flow.Step.ShapeAsync
import Std.Tactic.BVDecide.Normalize.Prop

public section

/-! # The loader warps' events by state: the rows of the steady period's packets

The shuffles of each row's address words (`load_shape`) and its two `cp.async` copies
(`load_cp`), in the K and V packets (`Shape.lean`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem shapeAt_xlSteadyF (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xl .steady false i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

private theorem shapeAt_xlSteadyT (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xl .steady true i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

private theorem shapeAt_xhSteadyF (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xh .steady false i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

private theorem shapeAt_xhSteadyT (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xh .steady true i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

theorem shapeAt_shflSteady (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : (∃ b i, d.site = .xl .steady b i) ∨ ∃ b i, d.site = .xh .steady b i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  rcases hs with ⟨false | true, i, h⟩ | ⟨false | true, i, h⟩
  · exact shapeAt_xlSteadyF hp d hk ⟨i, h⟩
  · exact shapeAt_xlSteadyT hp d hk ⟨i, h⟩
  · exact shapeAt_xhSteadyF hp d hk ⟨i, h⟩
  · exact shapeAt_xhSteadyT hp d hk ⟨i, h⟩

private theorem shapeAt_cpSteadyF0 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .steady false i 0, v, 0⟩ := by
  fin_cases i <;> load_cp

private theorem shapeAt_cpSteadyF1 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .steady false i 1, v, 0⟩ := by
  fin_cases i <;> load_cp

private theorem shapeAt_cpSteadyT0 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .steady true i 0, v, 0⟩ := by
  fin_cases i <;> load_cp

private theorem shapeAt_cpSteadyT1 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .steady true i 1, v, 0⟩ := by
  fin_cases i <;> load_cp

theorem shapeAt_cpSteady (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ b i c, d.site = .cp .steady b i c) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  obtain ⟨b, i, c, hs⟩ := hs
  cases hs
  cases b <;> fin_cases c
  · exact shapeAt_cpSteadyF0 hp v i
  · exact shapeAt_cpSteadyF1 hp v i
  · exact shapeAt_cpSteadyT0 hp v i
  · exact shapeAt_cpSteadyT1 hp v i

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
