-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Cert.Shard0
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Regs
import Lemmas.V5.Step.Combinators
import Tactics.KernelRfl

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref

open Thread

set_option maxRecDepth 4096

variable {L : Launch} {g : Nat} {d0 : D}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

/-- A synchronization with no local instructions before the next site. -/
private theorem adjacent_sync {d d' : D} {ins : Instr}
    (hc : kernel.code[d.site.pc]? = some ins) (hloc : ins.op.isLocal = false)
    (hguard : Flow.Code.GuardTrue (facts d) ins.guard)
    (hpc : d.site.pc + 1 = d'.site.pc) (hsub : d.site.sub = d'.site.sub)
    (hacc : d.site.acc = d'.site.acc)
    (hregs : ∀ R, PTX.Proof.Holds R (facts d) → PTX.Proof.Holds R (facts d'))
    (hn : ∀ e, Thread.next L g d e = some (some d'))
    (hf : ∀ {t e u}, Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e (some u) →
      u = PTX.next t) : (siteMachine (codeFrom L g d0)).StepAt d := by
  refine V5.Step.stepAt_of_post hc hloc hguard ?_
  intro t e u ht _ hfire
  obtain rfl := hf hfire
  refine V5.Step.Post.here (hn e) ?_ trivial
  obtain ⟨htpc, htsub, htacc, htf, htr⟩ := ht
  exact ⟨(congrArg (· + 1) htpc).trans hpc, htsub.trans hsub, htacc.trans hacc, htf,
    hregs _ htr⟩

/-- The initialization fence is followed immediately by the startup CTA barrier. -/
theorem startup_fence_step :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.fenceMbarInit 1, w, p, x⟩ := by
  refine adjacent_sync (d' := ⟨.bar 1, w, p, x⟩) Shard0.code_fence_1 rfl trivial
    rfl rfl rfl ?_ (fun _ => rfl) ?_
  · intro R h
    exact holds_sub (live := live (Site.fenceMbarInit 1).pc)
      (keys := live (Site.bar 1).pc) h (by kernel_rfl)
  · intro t e u hf
    exact Option.some.inj hf.2

/-- The compute barrier advances to the proxy fence with its live registers preserved. -/
theorem compute_bar_step :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.bar 6, w, p, x⟩ := by
  refine adjacent_sync (d' := ⟨.fenceProxy 2, w, p, x⟩) Shard5.code_bar_6 rfl trivial
    rfl rfl rfl ?_ (fun _ => rfl) ?_
  · intro R h
    exact holds_sub (live := live (Site.bar 6).pc)
      (keys := live (Site.fenceProxy 2).pc) h (by kernel_rfl)
  · intro t e u hf
    change Fires _ (barTmpl L g t (.reg Regs.reg_bar_6_src0)
      (some (.reg Regs.reg_bar_6_src1))) e (some u) at hf
    cases ha : readBits L g t 32 (.reg Regs.reg_bar_6_src0) with
    | error f => simp [barTmpl, ha, Fires] at hf
    | ok id =>
      cases hb : readBits L g t 32 (.reg Regs.reg_bar_6_src1) with
      | error f =>
        simp only [barTmpl, ha, hb] at hf
        split at hf <;> cases hf.2
      | ok n =>
        simp only [barTmpl, ha, hb] at hf
        split_ifs at hf <;> first | exact Option.some.inj hf.2 | cases hf.2

end PTX.Kernels.FlashKdaFwd.Proof.Ref
