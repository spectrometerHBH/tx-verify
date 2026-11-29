-- SPDX-License-Identifier: Apache-2.0
module
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerEntry_Base
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerEntry_Simple
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerEntry_tile_seg
public import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerEntry_step_clcBar
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Cert.Sites
import Kernels.Fp16Gemm8192.Proof.Cert.SiteAliases

public section

/-! # The consumer warps' step lemmas

Each lemma takes the consumer's abstract state `d` at its site, the instruction there and the
event that fires, and gives the successor of `next` with its concrete state: the local steps
between the event and the next site are evaluated by `cons_seg`, the branches are split with
`run_bra`, and the address arithmetic is closed by bounded lemmas. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Consumer
open PTX PTX.Proof PTX.Flow
noncomputable section
set_option maxRecDepth 100000

set_option maxRecDepth 100000
/-- The CLC poll: a failed poll returns to it, a successful one reads the response. -/
theorem step_clcWait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcWait) (hi : Inv d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    entry_cont L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_707)
  rw [← h.1] at hf
  obtain ⟨mb, parity, ok, sc, rfl, rfl⟩ := fires_wait hf
  have h1 := At.set (r := 1026) (v := .pred ok) h
    (Flow.not_mem_factsFrom (live := Ref.refLive Site.clcWait.pc) (by table_decide))
  cases ok with
  | false =>
    obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g 2
        (PTX.next (setReg t 1026 (.pred false))) = some t' ∧
        At t' Site.clcWait.pc (facts L g ⟨.clcWait, m, n, m', n', cp, ap, resp, x, acc, base⟩) := by
      cons_seg h1 hpre
    right
    refine ⟨⟨.clcWait, m, n, m', n', cp, ap, resp, x, acc, base⟩, t', ?_, run_rtg hr, ht',
      ⟨hi.1, hi.2, hi.3, hi.4, hi.5, hi.6, hi.7⟩⟩
    simp [next]
  | true =>
    obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g 2
        (PTX.next (setReg t 1026 (.pred true))) = some t' ∧
        At t' Site.clcLoad.pc (facts L g ⟨.clcLoad, m, n, m', n', cp, ap, resp, x, acc, base⟩) := by
      cons_seg h1 hpre
    right
    refine ⟨⟨.clcLoad, m, n, m', n', cp, ap, resp, x, acc, base⟩, t', ?_, run_rtg hr, ht',
      ⟨hi.1, hi.2, hi.3, hi.4, hi.5, hi.6, hi.7⟩⟩
    simp [next]

set_option maxRecDepth 100000
/-- The response read: a response value reaches the status query. -/
theorem step_clcLoad {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr} (_hpre : Pre P L mem0) (hs : d.site = .clcLoad) (hi : Inv d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    (next L g d e = some none ∨
      ∃ d' t', next L g d e = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ At t' d'.site.pc (facts L g d') ∧
          Inv d') ∨
    (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_711)
  obtain ⟨a, bs, rfl, rfl⟩ := fires_load rfl rfl hf
  have hr := Flow.response_step (K := kernel) (A := Prod) (L := L) (g := g) (bs := bs)
    (pc := Site.clcLoad.pc) (by decide) Flow.code_712 Flow.code_713 Flow.code_714 h.1 h.2.1
    h.2.2.1 h.2.2.2.1 prod_noUnpack128 prod_noPack128
  cases hq : Flow.responseOf bs with
  | none => exact .inr ⟨by simp [next, hq], hr.2 (Flow.responseOf_none.mp hq)⟩
  | some rr =>
    obtain ⟨t', hl, hpc, hsub, hacc, hf', hd, hframe⟩ := hr.1 rr (Flow.responseOf_some.mp hq)
    refine .inl (.inr ⟨⟨.clcStatus, m, n, m', n', cp, ap, .clc rr, x, acc, base⟩, t',
      by simp [next, hq], hl, ⟨by rw [hpc]; rfl, hsub, hacc, hf', ?_⟩,
      ⟨hi.1, hi.2, hi.3, hi.4, hi.5, hi.6, hi.7⟩⟩)
    frame_fp h.2.2.2.2, hframe
    refine ⟨?_, trivial⟩
    rw [hd]
    cons_values

set_option maxRecDepth 100000
/-- The status query: a cancelling response reaches the first-CTA query, any other the fence. -/
theorem step_clcStatus {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcStatus) (hi : Inv d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    entry_cont L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_714)
  obtain ⟨r, v, hr, hq, rfl, rfl⟩ := fires_clcQuery hf
  have hresp := resp_of (d := ⟨.clcStatus, m, n, m', n', cp, ap, resp, x, acc, base⟩) h
    (show 969 ∈ Ref.refLive Site.clcStatus.pc by table_decide) hr
  simp only at hresp
  subst hresp
  simp only [clcQueryValue] at hq
  cases hq
  have h1 := At.set (r := 1027) (v := .pred r.firstCta.isSome) h
    (Flow.not_mem_factsFrom (live := Ref.refLive Site.clcStatus.pc) (by table_decide))
  have hix : Inv ⟨.clcFirst, m, n, m', n', cp, ap, .clc r, Loader.none32, acc, base⟩ :=
    ⟨hi.1, hi.2, hi.3, hi.4, hi.5, hi.6, by show Loader.none32 < 2 ^ 32; decide⟩
  cases hc : r.firstCta with
  | some c =>
    rw [hc] at h1
    obtain ⟨t', hr', ht'⟩ : ∃ t', run kernel Prod L g 3
        (PTX.next (setReg t 1027 (.pred true))) = some t' ∧
        At t' Site.clcFirst.pc
          (facts L g ⟨.clcFirst, m, n, m', n', cp, ap, .clc r, Loader.none32, acc, base⟩) := by
      cons_seg h1 hpre
    right
    refine ⟨⟨.clcFirst, m, n, m', n', cp, ap, .clc r, Loader.none32, acc, base⟩, t', ?_,
      run_rtg hr', ht', hix⟩
    simp [next, hc]
  | none =>
    rw [hc] at h1
    obtain ⟨t', hr', ht'⟩ : ∃ t', run kernel Prod L g 4
        (PTX.next (setReg t 1027 (.pred false))) = some t' ∧
        At t' Site.clcFence.pc
          (facts L g ⟨.clcFence, m, n, m', n', cp, ap, .clc r, Loader.none32, acc, base⟩) := by
      cons_seg h1 hpre
    right
    refine ⟨⟨.clcFence, m, n, m', n', cp, ap, .clc r, Loader.none32, acc, base⟩, t', ?_,
      run_rtg hr', ht', ⟨hix.1, hix.2, hix.3, hix.4, hix.5, hix.6, hix.7⟩⟩
    simp [next, hc]

set_option maxRecDepth 100000

/-- The first-CTA query records the claimed CTA and reaches the fence. -/
theorem step_clcFirst {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcFirst) (hi : Inv d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    entry_cont L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_718)
  obtain ⟨r, v, hr, hq, rfl, rfl⟩ := fires_clcQuery hf
  have hresp := resp_of (d := ⟨.clcFirst, m, n, m', n', cp, ap, resp, x, acc, base⟩) h
    (show 969 ∈ Ref.refLive Site.clcFirst.pc by table_decide) hr
  simp only at hresp
  subst hresp
  obtain ⟨⟨cx, cy, cz⟩, hcf⟩ : ∃ c, r.firstCta = some c := by
    cases hc : r.firstCta with
    | none => simp [clcQueryValue, hc] at hq
    | some c => exact ⟨c, rfl⟩
  simp only [clcQueryValue, hcf, pure, Except.pure] at hq
  cases hq
  have hx : cx.toNat < 2 ^ 32 := cx.isLt
  have h0 : At t Site.clcFirst.pc (Flow.factsFrom ((Ref.refLive Site.clcFirst.pc).erase 143)
      (valueOf L g ⟨.clcFirst, m, n, m', n', cp, ap, .clc r, x, acc, base⟩)) :=
    At.mono h (Flow.holds_factsFrom_mono (live := Ref.refLive Site.clcFirst.pc) h.2.2.2.2
      (by table_decide))
  have h1 := At.set (r := 143) (v := b32 cx.toNat) h0 (Flow.not_mem_factsFrom (by table_decide))
  obtain ⟨t', hr', ht'⟩ : ∃ t', run kernel Prod L g 0
      (PTX.next (setReg t 143 (b32 cx.toNat))) = some t' ∧
      At t' Site.clcFence.pc
        (facts L g ⟨.clcFence, m, n, m', n', cp, ap, .clc r, cx.toNat, acc, base⟩) := by
    cons_seg h1 hpre
  right
  refine ⟨⟨.clcFence, m, n, m', n', cp, ap, .clc r, cx.toNat, acc, base⟩, t', ?_, run_rtg hr',
    ht', ⟨hi.1, hi.2, hi.3, hi.4, hi.5, hi.6, hx⟩⟩
  simp [next, hcf]

set_option maxRecDepth 100000
/-- The fence reaches the group barrier. -/
theorem step_clcFence {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .clcFence) (hi : Inv d)
    (h : At t d.site.pc (facts L g d)) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e (some u)) :
    entry_cont L g d e u := by
  obtain ⟨s, m, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  simp only at hs h hc hf hi ⊢
  subst hs
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_719)
  obtain rfl := fires_next (show AdvancesOp (.fence (.proxy (.async (some (.shared .cta))))) from
    trivial) hf
  have h1 := At.next h
  obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g 0 (PTX.next t) = some t' ∧
      At t' Site.clcBar.pc (facts L g ⟨.clcBar, m, n, m', n', cp, ap, resp, x, acc, base⟩) := by
    cons_seg h1 hpre
  right
  refine ⟨⟨.clcBar, m, n, m', n', cp, ap, resp, x, acc, base⟩, t', ?_, run_rtg hr, ht',
    ⟨hi.1, hi.2, hi.3, hi.4, hi.5, hi.6, hi.7⟩⟩
  simp [next]

end
end PTX.Kernels.Fp16Gemm8192.Proof.Consumer
