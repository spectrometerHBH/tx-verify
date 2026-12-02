-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsAlpha
public import Kernels.InklingRelDecode.Proof.Softmax.Data.ExponentFront
import Kernels.InklingRelDecode.Proof.Cert.Shard3

/-! ## Softmax.Export.AlphaDecl -/

section

/-! # The rescale difference and products are not declined

Pcs 1842 (`m - mu`), 1843 (`scale * (m - mu)`) and 1848 (`1525 * -scale`) lie in the run from the
shuffle of pc 1838: the state is the one after a prefix of the run's items (the rescale run and
the first two items of the exponent window), whose registers are typed by the window's inputs. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Softmax.Export
open RegisterFacts (holds_mem mem_factsFrom)
open PTX PTX.Proof PTX.Assumption Data

variable {Q : Params} {L : Launch} {g : Nat}

set_option maxRecDepth 100000

private theorem alpha_forward {u v : TState}
    (h : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v)
    (hu : 1839 ≤ u.pc) (hu' : u.pc ≤ 2234) :
    u.pc ≤ v.pc ∧ (v.pc = u.pc → v = u) := by
  have f := Lib.entryOk_fwd exp_entry_ok
  exact ⟨(Lib.rtg_fwd f h hu hu').1, Lib.rtg_fwd_unique f h hu hu'⟩

private theorem keep_neg_scale :
    Ref.SoftmaxVals.ClosedX [(1839, 9)] [] [1848] [499] = true := by decide +kernel

/-- **The difference and the products of the rescale and the first exponent items are not
declined.** -/
public theorem alpha_decl {m : Mem0} {X : Execution} {t : TState}
    (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (hS : ∀ k a vals sh, X.get (g, k) = some ⟨1265, .tc (.ld a vals sh)⟩ →
      ∀ x ∈ vals, SK.fl.Has x)
    (h5 : g % L.block < 128 → ∀ k mode sent b c recv ok,
      X.get (g, k) = some ⟨1838, .shfl mode sent b c recv ok⟩ → SK.ni.Has sent ∧ SK.ni.Has recv)
    (hl : Iface.LaneState L X g t) (h1 : 1839 ≤ t.pc) (h2 : t.pc ≤ 1848)
    (hpc : t.pc = 1842 ∨ t.pc = 1843 ∨ t.pc = 1848) {i : Instr}
    (hc : kernel.code[t.pc]? = some i) : execIdealFloat L g t i.op ≠ none := by
  obtain ⟨m, sent, recv, vH, V, t0, hm, -, -, hE, hV, hAt, ht⟩ :=
    exp_front hp hX hf hS h5 hl h1 (by omega)
  obtain ⟨h0, hsub, hacc, hft, hF⟩ := hAt
  have hAlpha : Ref.SoftmaxVals.AlphaIn L m sent recv t0.regs :=
    ⟨holds_mem hF (by simp), holds_mem hF (by simp),
      holds_mem hF (by simp), holds_mem hF (by simp)⟩
  let A0 := Lib.alphaVal (scaleW L) m (Lib.mxWord m sent recv)
  have fromV {r : Nat} (hr : r ∈ kE0) (hd : r = 168 ∨ r = 498 ∨ r = 1914 ∨ r = 1523) :
      V r = A0 r := by simpa [A0, hd] using hV r hr
  have hV1523 : V 1523 = A0 1523 := fromV (by decide +kernel) (by simp)
  have hV168 : V 168 = A0 168 := fromV (by decide +kernel) (by simp)
  have hV1914 : V 1914 = m := (fromV (by decide +kernel) (by simp)).trans (alphaVal_m ..)
  have hV499 : V 499 = vH 499 := by simpa using hV 499 (by decide +kernel)
  obtain ⟨hpre2, hpre3, hpre7⟩ :=
    Ref.SoftmaxVals.alpha_prefixes (L := L) (g := g) m sent recv
  have hnext u (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u) :
      t.pc ≤ u.pc ∧ (u.pc = t.pc → u = t) := alpha_forward hr h1 (by omega)
  have hprev u (hu : u.pc = t.pc)
      (hr : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t) : u = t :=
    ((alpha_forward hr (by omega) (by omega)).2 hu.symm).symm
  rcases hpc with e | e | e
  · obtain ⟨-, -, -, hm', hmux⟩ := hpre2.at_of_forward h0 hsub hacc hft hAlpha e ht hnext
      (fun u hu hr => hprev u (hu.trans e.symm) hr)
    change t.regs 1523 = some (A0 1523) at hmux
    rw [← hV1523] at hmux
    rw [e, (show kernel.code[1842]? = _ from (code_at% 1842))] at hc
    cases hc
    exact decl_sub hm' hmux hm hE.mu
  · obtain ⟨-, -, -, hs', hd⟩ := hpre3.at_of_forward h0 hsub hacc hft hAlpha e ht hnext
      (fun u hu hr => hprev u (hu.trans e.symm) hr)
    have hdelta : A0 1524 =
        Ref.Vals.okVal (.bits 32 0) (Ref.Vals.subE false m (A0 1523)) := by
      simp [A0, Lib.alphaVal, Lib.alphaIn]
    change t.regs 1524 = some (A0 1524) at hd
    rw [hdelta, ← hV1523] at hd
    have hd' : SK.ni.Has (Ref.Vals.okVal (.bits 32 0) (Ref.Vals.subE false m (V 1523))) := by
      exact sub_has hm hE.mu
    rw [e, (show kernel.code[1843]? = _ from (code_at% 1843))] at hc
    cases hc
    exact decl_mul_pw hs' hd (scaleW_has hp) hd'
  · obtain ⟨u, h0u, hu | ⟨hbefore, f, huf⟩⟩ := hpre7 t0 h0 hsub hacc hft hAlpha
    swap
    · rcases V5.Core.rtg_tau_total ht h0u with htu | hut
      · have hp := (hnext u htu).1
        omega
      · rcases Relation.ReflTransGen.cases_head hut with rfl | ⟨w, huw, _⟩
        · omega
        · exact (V5.Core.not_tau_of_stops ⟨_, huf⟩ huw).elim
    obtain ⟨h7, -, -, huf, hmu, facts⟩ := hu
    have hut : Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t := by
      rcases V5.Core.rtg_tau_total h0u ht with hut | htu
      · exact hut
      · have hp := (hnext u htu).1
        omega
    have hmax : u.regs 1914 = some (V 1914) := by
      rw [hV1914]
      exact facts (1914, m) (by simp [Ref.SoftmaxVals.dFS])
    have hkeep : u.regs 168 = some (V 168) := by
      rw [hV168]
      exact facts (168, A0 168) (by simp [Ref.SoftmaxVals.dFS, alphaFacts, inRound, A0])
    have hmux : u.regs 1523 = some (V 1523) := by rw [hV1523]; exact hmu
    have hs := Gen.exponentSelect_exec (L := L) (g := g) h7 hmax hmux hkeep
    have hsCode := (code_at% 1847)
    rw [← h7] at hsCode
    rcases Relation.ReflTransGen.cases_head hut with rfl | ⟨v, huv, hvt⟩
    · omega
    cases hw : Gen.selectFloat (V 1914) (V 1523) (V 168) with
    | error f =>
      have he := V5.Core.out_ub huf hsCode rfl rfl (by rw [hs, hw]; rfl)
      exact (V5.Core.not_tau_of_stops ⟨_, he⟩ huv).elim
    | ok w =>
      have ev := tau_eq_of_execLocal hsCode rfl (by rw [hs, hw]; rfl) huv
      have h8 : v.pc = 1848 := by simp [ev, PTX.next, setReg, h7]
      have eq : t = v := (alpha_forward hvt (by omega) (by omega)).2 (e.trans h8.symm)
      have wval : Gen.ex1_v1847 V = w := by rw [Gen.ex1_v1847, hw]; rfl
      have h1525 : t.regs 1525 = some (Gen.ex1_v1847 V) := by
        simp [eq, ev, wval, PTX.next, setReg]
      have start499 : t0.regs 499 = some (V 499) := by
        rw [hV499]
        exact holds_mem hF
          (List.mem_append_right _ (mem_factsFrom (show 499 ∈ kHx by decide +kernel)))
      have ini : (Ref.SoftmaxVals.inIvs [(1839, 9)] t0.pc || ([] : List Nat).contains t0.pc) =
          true := by rw [h0]; rfl
      have p499 := Ref.SoftmaxVals.closedX_run keep_neg_scale ini ⟨hsub, hacc, hft⟩ ht
      have h499 : t.regs 499 = some (V 499) := by
        rcases p499 with ⟨_, regs⟩ | ⟨x, hxt, hx, -, regs⟩
        · exact (regs 499 (by simp)).trans start499
        · have hxp : x.pc = 1848 := by simpa using hx
          have ex : t = x := (alpha_forward hxt (by omega) (by omega)).2 (e.trans hxp.symm)
          rw [ex]
          exact (regs 499 (by simp)).trans start499
      rw [e, (show kernel.code[1848]? = _ from (code_at% 1848))] at hc
      cases hc
      exact decl_mul_fl h1525 h499 (selectFloat_has hE.pm hE.mu) hE.ng

end PTX.Kernels.InklingRelDecode.Proof.Softmax.Export

end
