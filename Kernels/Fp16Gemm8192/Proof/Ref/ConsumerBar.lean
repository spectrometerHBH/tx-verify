-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Contracts
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerOut
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4

public section

/-! # A consumer at a named barrier can arrive

A consumer thread at its group's CLC barrier or at a slice's output barrier can perform the
arrival there, on a barrier below 16 with its group's 128 threads (`cons_bar_fire`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Consumer

variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}

private theorem code_barA : ∀ k : Fin 8,
    kernel.code[(Site.barA k).pc]? = some Cert.Shard4.instr_bar_4
  | 0 => Cert.Shard4.code_bar_4 | 1 => Cert.Shard4.code_bar_6
  | 2 => Cert.Shard4.code_bar_8 | 3 => Cert.Shard4.code_bar_10
  | 4 => Cert.Shard4.code_bar_12 | 5 => Cert.Shard4.code_bar_14
  | 6 => Cert.Shard4.code_bar_16 | 7 => Cert.Shard4.code_bar_18

private theorem code_barB : ∀ k : Fin 8,
    kernel.code[(Site.barB k).pc]? = some Cert.Shard4.instr_bar_4
  | 0 => Cert.Shard4.code_bar_5 | 1 => Cert.Shard4.code_bar_7
  | 2 => Cert.Shard4.code_bar_9 | 3 => Cert.Shard4.code_bar_11
  | 4 => Cert.Shard4.code_bar_13 | 5 => Cert.Shard4.code_bar_15
  | 6 => Cert.Shard4.code_bar_17 | 7 => Cert.Shard4.code_bar_19

/-- At a named barrier site the arrival's template is the arrival on the site's barrier. -/
theorem bar_tmpl (hpre : Pre P L mem0) {d : D} {t : TState}
    (hat : (code L g).AtD (.inr (.cons d)) t)
    (hs : d.site = .clcBar ∨ (∃ k, d.site = .barA k) ∨ ∃ k, d.site = .barB k) :
    ∃ ins id t', kernel.code[d.site.pc]? = some ins ∧
      eventTmpl Prod L g t ins.op = .bar id t' (some 128) := by
  have hblock := hpre.block
  have htid : tidOf L g < 384 := by rw [← hblock]; exact Nat.mod_lt _ (by omega)
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs hat ⊢
  rcases hs with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h145 : t.regs 145 = some (PTX.V5.Core.b32 (tidOf L g / 32 / 4 + 1)) := by
      have hreg : rClcBarId = 145 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.1.2.1
    obtain ⟨t', ht'⟩ := tmpl_barN (A := Prod) (L := L) (g := g) (t := t) (r := 145)
      (id := tidOf L g / 32 / 4 + 1) (n := 128) h145 (by omega) (by decide) (by decide)
      (by decide) (by omega)
    exact ⟨_, _, t', Cert.Shard4.code_bar_3, ht'⟩
  · have h435 : t.regs 435 = some (PTX.V5.Core.b32 (tidOf L g / 32 / 4 + 10)) := by
      have hreg : rOutBarId = 435 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.1.2.2.1
    obtain ⟨t', ht'⟩ := tmpl_barN (A := Prod) (L := L) (g := g) (t := t) (r := 435)
      (id := tidOf L g / 32 / 4 + 10) (n := 128) h435 (by omega) (by decide) (by decide)
      (by decide) (by omega)
    exact ⟨_, _, t', code_barA k, ht'⟩
  · have h435 : t.regs 435 = some (PTX.V5.Core.b32 (tidOf L g / 32 / 4 + 10)) := by
      have hreg : rOutBarId = 435 := by decide +kernel
      rw [← hreg]; exact hat.2.2.2.2.2.1.2.2.1
    obtain ⟨t', ht'⟩ := tmpl_barN (A := Prod) (L := L) (g := g) (t := t) (r := 435)
      (id := tidOf L g / 32 / 4 + 10) (n := 128) h435 (by omega) (by decide) (by decide)
      (by decide) (by omega)
    exact ⟨_, _, t', code_barB k, ht'⟩

end Consumer

/-- **A consumer at a named barrier can arrive on it.** -/
theorem cons_bar_fire {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {es : List Event} {c : Consumer.D} {t : TState}
    (hσ : (code L g).toMachine.after (some (code L g).init) es = some (some (.inr (.cons c))))
    (hs : c.site = .clcBar ∨ (∃ k, c.site = .barA k) ∨ ∃ k, c.site = .barB k)
    (hr : Run kernel Prod L g {} es (some t)) :
    ∃ t1 u id, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧
      EStep kernel Prod L g t1 ⟨t1.pc, .bar id (some 128)⟩ (some u) := by
  obtain ⟨t1, hl, hgood⟩ := SiteMachine.end_good (sound hpre hg) hr hσ
  have hout := SiteMachine.out_eq_of (sound hpre hg) hgood
  obtain ⟨ins, id, t', hc, ht'⟩ := Consumer.bar_tmpl hpre hgood.1 hs
  change kernel.code[(code L g).pc (.inr (.cons c))]? = some ins at hc
  simp only [SiteMachine.tmpl, hc, ht'] at hout
  exact ⟨t1, t', id, hl, _, hout, rfl, rfl⟩

end
end PTX.Kernels.Fp16Gemm8192.Proof
