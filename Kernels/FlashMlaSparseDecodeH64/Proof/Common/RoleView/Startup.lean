-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MbarInit
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Ref
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Shape
public import Lemmas.Tmem.PairProtocol
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.TmemCnt
import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Where

public section

/-! # Role-scoped view of the thread machine for the startup

Exposes startup state and TMEM-count lemmas on top of `Common.Follow` and `Startup.*`, hiding
`Common.{Roles,Where,TmemCnt}` behind private imports so edits to other roles do not rebuild
`Startup/Export/*`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
open PTX PTX.Proof PTX.Flow

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {X : Execution} {g k : Nat} {e : Event}

/-- **A trace event at a startup pc** is fired from a startup state with its reference and warp
invariants. -/
theorem startup_at (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc < 103) :
    ∃ d sh, Startup.Ref d (((X.tr g).take k).countP isMbInit) 0 ∧ Startup.RefW L g d sh ∧
      Startup.Ev L g d e ∧ Startup.exitOf d = none ∧ e.pc = d.site.pc := by
  obtain ⟨d, hR, hW, hE, hx, -, hpc'⟩ := Proof.startup_at hp hX hFw he hub hpc
  exact ⟨d, _, hR, hW, hE, hx, hpc'⟩

/-- **Startup state before any barrier-0 event.** -/
theorem startup_view (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (h0 : ((X.tr g).take k).countP isBar0 = 0) :
    ∃ d, Startup.Ref d (((X.tr g).take k).countP isMbInit) 0 ∧ Startup.Ev L g d e ∧
      Startup.exitOf d = none :=
  Proof.startup_view hp hX hFw he hub h0

/-- **Startup state with TMEM-op and warp invariants.** -/
theorem startup_tmemW (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc < 103) :
    ∃ d sh, Startup.RefT d (Tmem.Pair.tmemOps ((X.tr g).take k)) ∧ Startup.RefW L g d sh ∧
      Startup.Ev L g d e ∧ Startup.exitOf d = none :=
  Proof.startup_tmemW hp hX hFw he hub hpc

/-- **Startup state with TMEM-op invariant.** -/
theorem startup_tmem (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X)
    (hFw : Follow P L X) (he : X.get (g, k) = some e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc : e.pc < 103) :
    ∃ d, Startup.RefT d (Tmem.Pair.tmemOps ((X.tr g).take k)) ∧ Startup.Ev L g d e ∧
      Startup.exitOf d = none :=
  Proof.startup_tmem hp hX hFw he hub hpc

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.RoleView
