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

/-! # The loader warps' events by state: the rows of the prime period's packets

The shuffles of each row's address words (`load_shape`) and its two `cp.async` copies
(`load_cp`), in the K and V packets (`Shape.lean`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000

variable {p : Params} {L : Launch} {m : Mem0} {g w : Nat} {ent : Nat → Value}

private theorem shapeAt_xlPrimeF (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xl .prime false i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

private theorem shapeAt_xlPrimeT (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xl .prime true i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

private theorem shapeAt_xhPrimeF (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xh .prime false i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

private theorem shapeAt_xhPrimeT (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ i, d.site = .xh .prime true i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d; cases hk; load_shape

theorem shapeAt_shflPrime (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : (∃ b i, d.site = .xl .prime b i) ∨ ∃ b i, d.site = .xh .prime b i) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  rcases hs with ⟨false | true, i, h⟩ | ⟨false | true, i, h⟩
  · exact shapeAt_xlPrimeF hp d hk ⟨i, h⟩
  · exact shapeAt_xlPrimeT hp d hk ⟨i, h⟩
  · exact shapeAt_xhPrimeF hp d hk ⟨i, h⟩
  · exact shapeAt_xhPrimeT hp d hk ⟨i, h⟩

private theorem shapeAt_cpPrimeF0 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .prime false i 0, v, 0⟩ := by
  fin_cases i <;> load_cp

private theorem shapeAt_cpPrimeF1 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .prime false i 1, v, 0⟩ := by
  fin_cases i <;> load_cp

private theorem shapeAt_cpPrimeT0 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .prime true i 0, v, 0⟩ := by
  fin_cases i <;> load_cp

private theorem shapeAt_cpPrimeT1 (hp : Pre p L m) (v : V) (i : Fin 16) :
    (code p L g w ent).ShapeAt (Ev p L g w) ⟨.cp .prime true i 1, v, 0⟩ := by
  fin_cases i <;> load_cp

theorem shapeAt_cpPrime (hp : Pre p L m) (d : D) (hk : d.k = 0)
    (hs : ∃ b i c, d.site = .cp .prime b i c) :
    (code p L g w ent).ShapeAt (Ev p L g w) d := by
  obtain ⟨s, v, k⟩ := d
  cases hk
  obtain ⟨b, i, c, hs⟩ := hs
  cases hs
  cases b <;> fin_cases c
  · exact shapeAt_cpPrimeF0 hp v i
  · exact shapeAt_cpPrimeF1 hp v i
  · exact shapeAt_cpPrimeT0 hp v i
  · exact shapeAt_cpPrimeT1 hp v i

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader
