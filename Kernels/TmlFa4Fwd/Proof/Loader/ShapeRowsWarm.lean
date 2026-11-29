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

/-! # The loader warps' events by state: the rows of the warm period's packets

The shuffles of each row's address words (`load_shape`) and its two `cp.async` copies
(`load_cp`), in the K and V packets (`Shape.lean`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem shapeAt_xlWarmF (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xl .warm false i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

private theorem shapeAt_xlWarmT (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xl .warm true i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

private theorem shapeAt_xhWarmF (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xh .warm false i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

private theorem shapeAt_xhWarmT (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xh .warm true i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

theorem shapeAt_shflWarm (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : (∃ b i, d.site = .xl .warm b i) ∨ ∃ b i, d.site = .xh .warm b i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  rcases hs with ⟨false | true, i, h⟩ | ⟨false | true, i, h⟩
  · exact shapeAt_xlWarmF hp d hk ⟨i, h⟩
  · exact shapeAt_xlWarmT hp d hk ⟨i, h⟩
  · exact shapeAt_xhWarmF hp d hk ⟨i, h⟩
  · exact shapeAt_xhWarmT hp d hk ⟨i, h⟩

private theorem shapeAt_cpWarmF0 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .warm false i 0, v, 0⟩ := by
  fin_cases i <;> load_cp

private theorem shapeAt_cpWarmF1 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .warm false i 1, v, 0⟩ := by
  fin_cases i <;> load_cp

private theorem shapeAt_cpWarmT0 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .warm true i 0, v, 0⟩ := by
  fin_cases i <;> load_cp

private theorem shapeAt_cpWarmT1 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .warm true i 1, v, 0⟩ := by
  fin_cases i <;> load_cp

theorem shapeAt_cpWarm (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ b i c, d.site = .cp .warm b i c) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  obtain ⟨b, i, c, hs⟩ := hs
  cases hs
  cases b <;> fin_cases c
  · exact shapeAt_cpWarmF0 hp v i
  · exact shapeAt_cpWarmF1 hp v i
  · exact shapeAt_cpWarmT0 hp v i
  · exact shapeAt_cpWarmT1 hp v i

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
