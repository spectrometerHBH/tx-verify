-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Ref.Machine

public section

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- **A thread whose run ends in a machine state fires the event of its site's kind**: after
local steps it is at a concrete state of the machine state, whose template is undefined
behaviour or of the site's kind. -/
theorem fire_fact {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
    (hpre : Pre P L mem0) (hg : g < L.threads) {d : ThreadD} {t : TState}
    (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hr : Run kernel Prod L g {} (X.tr g) (some t)) :
    ∃ t1 m, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧ (code L g).AtD d t1 ∧
      out kernel Prod L g t1 = .ev m ∧ ((∃ f, m = .ub f) ∨ KindTmpl L g (nextKind d) m) := by
  obtain ⟨t1, ins, hl, hat, -, hc, hout⟩ := Frame.end_at (fun _ => sound hpre) hg hr hσ (.inl rfl)
  refine ⟨t1, _, hl, hat, hout, ?_⟩
  rcases eventTmpl_opTmpl (A := Prod) (L := L) (g := g) (t := t1) ins.op with hub | hev
  · exact .inl hub
  refine .inr (kindTmpl_of (site_kindOp d hc) hev ?_)
  intro grp b o nc hop
  obtain ⟨p, rfl, hs⟩ := alloc_site hc (by rw [hop]; rfl)
  have hsub : t1.sub = Prologue.sub p := hat.2.1
  rw [hop]
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hs' : p.site = .allocWrite := by
      rcases hs with hs | hs
      · simp [nextKind, prologueKind, hs] at hk
      · exact hs
    intro grp' dst act u hw
    rcases eventTmpl_alloc_store (A := Prod) (L := L) (g := g) (t := t1)
      (group := grp) (base := b) (off := o) (nc := nc)
      (by simp [hsub, Prologue.sub, hs']) with ⟨_, h⟩ | ⟨_, _, h⟩ <;>
      rw [h] at hw <;> cases hw
  · have hs' : p.site = .alloc := by
      rcases hs with hs | hs
      · exact hs
      · simp [nextKind, prologueKind, hs] at hk
    intro dst t hw
    have h := tmemTmpl_alloc (A := Prod) (L := L) (g := g) (group := grp) (base := b) (off := o)
      (nc := nc) (t := t1) (by simp [hsub, Prologue.sub, hs'])
    rw [hw] at h
    exact h

end
end PTX.Kernels.Fp16Gemm8192.Proof
