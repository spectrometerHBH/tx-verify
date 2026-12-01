-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Regs
import Lemmas.V5.Step.Combinators
import Tactics.KernelRfl

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
open PTX PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX.Flow (valueEx holds_of_pointwise mem_factsFrom)

noncomputable section

private theorem fence_live : live 1402 = live 1401 := by
  kernel_rfl

private theorem fence_facts (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    facts ⟨.bar 5, w, p, x⟩ = facts ⟨.fenceProxy 1, w, p, x⟩ :=
  congrArg (fun regs => regs.map fun r => (r, valueOf ⟨.bar 5, w, p, x⟩ r)) fence_live

/-- The carry-load proxy fence advances to the CTA barrier without changing the register file. -/
theorem fence_step (L : Launch) (g : Nat) (d0 : D) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.fenceProxy 1, w, p, x⟩ := by
  refine V5.Step.stepAt_advance (C := siteMachine (codeFrom L g d0))
    (path := []) (d' := ⟨.bar 5, w, p, x⟩) Shard2.code_fence_4 rfl trivial rfl ?_ ?_
  · intros
    rfl
  · intro t e hat _ _
    obtain ⟨hpc, hsub, hacc, hfault, hregs⟩ := hat
    refine ⟨rfl, PTX.next t, rfl, ⟨?_, hsub, hacc, hfault, ?_⟩, trivial⟩
    · exact congrArg (· + 1) hpc
    · change PTX.Proof.Holds t.regs (facts ⟨.bar 5, w, p, x⟩)
      rw [fence_facts]
      exact hregs

variable {L : Launch} {g : Nat} {d0 : D}
  {w : Nat → BitVec 64} {p : Nat → Bool} {x : Nat → Value}

private abbrev finalDst : Nat := Regs.reg_load_generic_137_dst

private theorem next_live (r : Nat) (hr : r ∈ live Shard2.pc_fence_4)
    (hne : r ≠ finalDst) : r ∈ live Shard2.pc_load_generic_137 := by
  have hb : ((live Shard2.pc_fence_4).filter (· != finalDst)).all
      (live Shard2.pc_load_generic_137).contains = true := by kernel_rfl
  exact List.contains_iff_mem.mp <| List.all_eq_true.mp hb r <|
    List.mem_filter.mpr ⟨hr, by simp [hne]⟩

/-- The final carry load writes its register and advances to the proxy fence. -/
theorem last_load_step : (siteMachine (codeFrom L g d0)).StepAt ⟨.load 158, w, p, x⟩ := by
  let d : D := ⟨.load 158, w, p, x⟩
  refine V5.Step.stepAt_of_post (C := siteMachine (codeFrom L g d0)) (d := d)
    Shard2.code_load_generic_137 rfl trivial ?_
  intro t e u hat _ hf
  obtain ⟨a, bs, he, hu⟩ := fires_load_any rfl rfl hf
  subst e u
  obtain ⟨hpc, hsub, hacc, hfault, hregs⟩ := hat
  change t.sub = 0 at hsub
  change t.acc = [] at hacc
  change V5.Step.Post (siteMachine (codeFrom L g d0)) d ⟨d.site.pc, .rd a bs⟩
    (afterAccessLoad t .same 32 [finalDst] bs)
  cases hvalue : rebuild 3 bs with
  | error f =>
    apply V5.Step.Post.fault (f := f)
    · change (match rebuild 3 bs with
        | .ok v => some (some (⟨.fenceProxy 1, w, p, valueEx x [(finalDst, v)]⟩ : D))
        | .error _ => none) = none
      rw [hvalue]
    · unfold afterAccessLoad
      rw [hvalue]
      rfl
  | ok v =>
    have hnext : afterAccessLoad t .same 32 [finalDst] bs =
        setReg (PTX.next t) finalDst v := by
      unfold afterAccessLoad
      rw [hvalue]
      cases t with
      | mk pc regs cf sub acc fault =>
        change sub = 0 at hsub
        change acc = [] at hacc
        subst sub acc
        rfl
    rw [hnext]
    let d' : D := ⟨.fenceProxy 1, w, p, valueEx x [(finalDst, v)]⟩
    refine V5.Step.Post.here (d' := d') ?_ ⟨congrArg (· + 1) hpc, hsub, hacc, hfault, ?_⟩
      trivial
    · change (match rebuild 3 bs with
        | .ok u => some (some ⟨.fenceProxy 1, w, p, valueEx x [(finalDst, u)]⟩)
        | .error _ => none) = some (some d')
      rw [hvalue]
    · change PTX.Proof.Holds (Function.update t.regs finalDst (some v)) (facts d')
      apply holds_of_pointwise
      intro r hr
      have hval : valueOf d' r = valueEx (valueOf d) [(finalDst, v)] r :=
        congrFun (valueOf_ex (by kernel_rfl)) r
      rw [hval]
      by_cases heq : r = finalDst
      · subst r
        exact Function.update_self ..
      · rw [Function.update_of_ne heq]
        have hm := mem_factsFrom (val := valueOf d) (next_live r hr heq)
        have hnot : r ∉ [(finalDst, v)].map Prod.fst := by simp [heq]
        rw [valueEx_of_not_mem hnot]
        exact PTX.Proof.holds_mem hregs hm

end
end PTX.Kernels.FlashKdaFwd.Proof.Ref.CarryLoad
