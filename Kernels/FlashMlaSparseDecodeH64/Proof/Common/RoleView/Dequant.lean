-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Cnt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Control.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Ref
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Shape
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Base
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.DequantWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where

public section

/-! # Role-scoped view of the thread machine for warpgroup 2 (dequant)

Exposes warpgroup 2's state and firing lemmas on top of `Common.Follow` and `Dequant.*`, hiding
`Common.{Roles,Where,DequantWords}` behind private imports so edits to other roles do not rebuild
`Dequant/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof PTX.Flow MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of warpgroup 2's code** is fired from a warpgroup-2 state whose
reference invariant holds at the thread's prefix counts. -/
theorem dequant_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2606 ≤ e.pc ∧ e.pc < 3611) :
    ∃ d, Dequant.Ref L g d (fun c => ((X.tr g).take k).countP (Dequant.cls c)) ∧
      Dequant.Ev L g d e ∧ 8 ≤ warp L g ∧ warp L g < 12 :=
  Proof.dequant_at hp hX hFw he hub hr

/-- **Warpgroup 2 firing view** for `Dequant/Export/Nc.lean`. -/
theorem dequant_fired_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2606 ≤ e.pc ∧ e.pc < 3611) :
    ∃ d : Dequant.Control.D, Dequant.Ev L g d e ∧
      (d.site = .lenA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false) ∧
      (d.site = .lenB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false) ∧
      ∃ t, ∃ ins : Instr, ∃ o, (Dequant.Control.code P L g (warpW L g)).AtD d t ∧
        (Dequant.Control.code P L g (warpW L g)).inv d ∧
        kernel.code[(Dequant.Control.code P L g (warpW L g)).pc d]? = some ins ∧
        Fires ((Dequant.Control.code P L g (warpW L g)).pc d)
          (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, -, -⟩ := dequant_state hp hJ hi hev hpcσ hr
  have hok := deq_words hp hX hσ d n rfl
  obtain ⟨t, ins, o, hat', hinv, hc', hf⟩ := deq_fired hp hX he hub hσ
  refine ⟨d, hE, ?_, ?_, t, ins, o, hat', hinv, hc', hf⟩
  · intro hs; simp only [deqWordsOk, hs] at hok; exact hok.1
  · intro hs; simp only [deqWordsOk, hs] at hok; exact hok.1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
