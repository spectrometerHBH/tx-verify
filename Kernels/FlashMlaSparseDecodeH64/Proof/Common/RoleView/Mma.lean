-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarRows.Base
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Rounds
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Cnt
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Ref
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Shape
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Won
public import Lemmas.Kernel.Progress.NextEv
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.MmaExit
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.MmaWon
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.MmaWords
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where

public section

/-! # Role-scoped view of the thread machine for the MMA warp

Exposes only the MMA warp's state, election, rounds, firing, and exit lemmas on top of
`Common.Follow` and `Mma.*`, hiding `Common.{Roles,Where,View,Sound,MmaWon,MmaWords,MmaExit}`
behind private imports so edits to other roles do not rebuild `Mma/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof PTX.Flow MbarRow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a pc of the MMA code** is fired from an MMA state whose reference invariant
holds at the thread's prefix counts. -/
theorem mma_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1850 ≤ e.pc ∧ e.pc < 2162) :
    ∃ d, Mma.Ref L g d (fun c => ((X.tr g).take k).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      (∀ i, d.site ≠ .leave i) ∧ warp L g = 4 :=
  Proof.mma_at hp hX hFw he hub hr

/-- **The MMA state behind a next event** at a pc of the MMA code. -/
theorem next_mma (hp : Pre P L m) (hFw : Follow P L X)
    (hn : Sched.NextEv L kernel Assumptions.all m X g e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1850 ≤ e.pc ∧ e.pc < 2162) :
    ∃ d, Mma.Ref L g d (fun c => (X.tr g).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      (∀ i, d.site ≠ .leave i) ∧ (X.tr g).countP (Mma.cls .ub) = 0 :=
  Proof.next_mma hp hFw hn hub hr

/-- **An MMA event past the election** was preceded by a winning election of the lane. -/
theorem mma_won (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) :
    ∃ j < k, ∃ inst,
      X.get (g, j) = some ⟨1853, .elect (2 ^ 32 - 1) inst (PTX.laneOf L g)⟩ :=
  Proof.mma_won hp hX hFw he hub hr

/-- **An MMA event at or after a post-election event** is in a post-election MMA state. -/
theorem post_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) {j : Nat} {e0 : Event} (he0 : X.get (g, j) = some e0)
    (hu0 : ∀ f, e0.kind ≠ .ub f) (hr : 1853 < e0.pc ∧ e0.pc < 2162) (hjk : j ≤ k)
    (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f) :
    ∃ d, Mma.Ref L g d (fun c => ((X.tr g).take k).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      Mma.Post d.site :=
  Proof.post_at hp hX hFw he0 hu0 hr hjk he hub

/-- **Counts at exit** for an MMA lane that passed its election. -/
theorem mma_exit_full (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) {x pc : Nat} (hx : X.get (g, x) = some ⟨pc, .exit⟩) :
    ∀ c, c ≠ .ub → ((X.tr g).take x).countP (Mma.cls c) =
      Mma.cntAt (Mma.objs L g) 31 (blocksOf P L (g / L.block)) 0 true c :=
  Proof.mma_exit_full hp hX hFw he hu hr hx

/-- **MMA state with rounds**: combines `mma_at` with `mma_rounds` for `SvCount` and `SvLast`. -/
theorem mma_at_rounds (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1853 < e.pc ∧ e.pc < 2162) :
    ∃ d, Mma.Ref L g d (fun c => ((X.tr g).take k).countP (Mma.cls c)) ∧ Mma.Ev L g d e ∧
      (∀ i, d.site ≠ .leave i) ∧ warp L g = 4 ∧
      (d.site ≠ .loadTopk → d.site ≠ .loadExtra →
        Mma.rounds d.l0 d.l1 = blocksOf P L (g / L.block)) := by
  obtain ⟨σ, hσ, hJ, hi, hev, hpc⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, hR, hE, hl, hw⟩ := mma_state hJ hi hev hpc ⟨by omega, hr.2⟩
  have hR := hR (state_ub hX hσ he)
  have hc : (fun c => n (.mma c)) = fun c => ((X.tr g).take k).countP (Mma.cls c) :=
    funext fun c => state_count hσ (.mma c)
  rw [hc] at hR
  exact ⟨d, hR, hE, hl, hw, fun ht hx => mma_rounds hp hX hFw he hub hr le_rfl hσ ht hx⟩

/-- **MMA firing view** for `Mma/Export/Nc.lean`. -/
theorem mma_fired_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hr : 1850 ≤ e.pc ∧ e.pc < 2162) :
    ∃ d, Mma.Ev L g d e ∧ (∀ i, d.site ≠ .leave i) ∧ Mma.SiteOk P L g d ∧
      ∃ t, ∃ ins : Instr, ∃ o, (Mma.code P L g).AtD d t ∧
        kernel.code[(Mma.code P L g).pc d]? = some ins ∧
        Fires ((Mma.code P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o := by
  have hg := Frame.lt_of_get hX he
  obtain ⟨σ, hσ, hJ, hi, hev, hpcσ⟩ := ev_at hp hX hFw he hub
  obtain ⟨d, n, rfl, -, hE, hl, -⟩ := mma_state hJ hi hev hpcσ hr
  obtain ⟨-, ⟨-, -, ⟨-, hso⟩, -⟩, -, -⟩ := (follow_iff.mp hFw g hg k).2 _ hσ
  obtain ⟨t, ins, o, hat', hc', hf⟩ := mma_fired hp hX he hub hσ
  exact ⟨d, hE, hl, hso, t, ins, o, hat', hc', hf⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
