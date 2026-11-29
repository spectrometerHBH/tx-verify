-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Base
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Cnt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Gather
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Ref
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.Shape
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Sound
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.TmaLen
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.TmaWon
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where

public section

/-! # Role-scoped view of the thread machine for the TMA warp

Exposes the TMA warp's state, election, and firing lemmas on top of `Common.Follow` and `Tma.*`,
hiding `Common.{Roles,Where,Sound,TmaWon}` behind private imports so edits to other roles do not
rebuild `Tma/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof PTX.Flow MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of the TMA code** is fired from a TMA state whose reference invariant
holds at the thread's prefix counts. -/
theorem tma_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2162 ≤ e.pc ∧ e.pc < 2332) :
    ∃ d, Tma.Ref L g d (fun c => ((X.tr g).take k).countP (Tma.cls c)) ∧
      Tma.SiteOk P L g d ∧ Tma.Ev L g d e ∧ (∀ i, d.site ≠ .leave i) ∧ warp L g = 5 :=
  Proof.tma_at hp hX hFw he hub hr

/-- **A TMA event past the election** was preceded by a winning election of the lane. -/
theorem tma_won (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2165 < e.pc ∧ e.pc < 2332) :
    ∃ j < k, ∃ inst,
      X.get (g, j) = some ⟨2165, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ :=
  Proof.tma_won hp hX hFw he hub hr

/-- **TMA firing view** for `Tma/Export/Nc.lean`. -/
theorem tma_fired_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 2162 ≤ e.pc ∧ e.pc < 2332) :
    ∃ d, Tma.SiteOk P L g d ∧ Tma.Ev L g d e ∧ (∀ i, d.site ≠ .leave i) ∧
      ∃ t, ∃ ins : Instr, ∃ o, (Tma.code P L g).AtD d t ∧
        kernel.code[(Tma.code P L g).pc d]? = some ins ∧
        Fires ((Tma.code P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hok, hE, hl, -⟩ := tma_state hJ hi hev hpcσ hr
  obtain ⟨t, ins, o, hat', -, hc', hf⟩ :=
    Frame.fired_siteU (C := thread P L) (fun _ _ => thread_sound hp) hX he hσ hub
  exact ⟨d, hok, hE, hl, t, ins, o, hat', hc', hf⟩

/-- **TMA gather state and firing view.** -/
theorem tma_gather_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hr : 2165 < e.pc ∧ e.pc < 2332)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    ∃ d t, ∃ ins : Instr, ∃ o kk, (Tma.code P L g).AtD d t ∧ d.site = .gather kk ∧
      kernel.code[(Tma.code P L g).pc d]? = some ins ∧
      Fires ((Tma.code P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o ∧
      (Tma.isMain d = true ∨ P.extra_topk ≠ 0) ∧ Tma.LoopOk d ∧ Tma.Ev L g d e ∧
      ∀ c, c ≠ .ub → ((X.tr g).take k).countP (Tma.cls c) =
        Tma.cntAt (Tma.objs L g) 3 d.cnt.toNat d.site.stage d.site.rdN d.site.gN false c :=
  Proof.tma_gather_at hp hX hFw he hr hk

/-- **A TMA gather moves 2304 bytes.** -/
theorem tma_gather_bytes (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hr : 2165 < e.pc ∧ e.pc < 2332)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    TensorTransfer.bytes s.descriptor = 2304 :=
  Proof.tma_gather_bytes hp hX hFw he hr hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
