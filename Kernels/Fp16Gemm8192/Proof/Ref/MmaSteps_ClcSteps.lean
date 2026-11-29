-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.MmaSteps_Base
import Kernels.Fp16Gemm8192.Proof.Support.Cluster
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Cert.Sites
import Kernels.Fp16Gemm8192.Proof.Cert.SiteAliases

public section

/-! The MMA warps' CLC response steps (poll, load, status, first, fence). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Mma
open PTX PTX.Proof PTX.Flow
noncomputable section
set_option maxRecDepth 100000

set_option maxRecDepth 100000
/-- A poll of the CLC barrier: a failed poll returns to it, a successful one reaches the
response read. -/
theorem step_clcWait {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} {base par : Nat} (hpre : Pre P L mem0) (hs : d.site = .clcWait) (hi : Inv d)
    (h : At t d.site.pc (facts L g d))
    (hf : Fires d.site.pc
      (eventTmpl Prod L g t (.mbarWait 1001 base 0 (.reg par) true .cta)) e (some u)) :
    mma_cont L g d e u := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  simp only at hs h hf hi ⊢
  subst hs
  rw [← h.1] at hf
  obtain ⟨mb, parity, ok, sc, rfl, rfl⟩ := fires_wait hf
  have h1 := At.set (r := 1001) (v := .pred ok) h
    (facts_ne (show 1001 ∉ Ref.refLive Site.clcWait.pc by table_decide))
  right
  cases ok with
  | false =>
    obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g 2
        (PTX.next (setReg t 1001 (.pred false))) = some t' ∧
        At t' Site.clcWait.pc (facts L g ⟨.clcWait, w, q, fp, ap, cp, resp, x⟩) := by
      mseg h1 hpre
    exact ⟨⟨.clcWait, w, q, fp, ap, cp, resp, x⟩, t', by simp [next], run_rtg hr, ht',
      ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, hi.x⟩⟩
  | true =>
    obtain ⟨t', hr, ht'⟩ : ∃ t', run kernel Prod L g 2
        (PTX.next (setReg t 1001 (.pred true))) = some t' ∧
        At t' Site.clcLoad.pc (facts L g ⟨.clcLoad, w, q, fp, ap, cp, resp, x⟩) := by
      mseg h1 hpre
    exact ⟨⟨.clcLoad, w, q, fp, ap, cp, resp, x⟩, t', by simp [next], run_rtg hr, ht',
      ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, hi.x⟩⟩

set_option maxRecDepth 100000
/-- The response read: a response value reaches the status query. -/
theorem step_clcLoad {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} (_hpre : Pre P L mem0) (hs : d.site = .clcLoad) (hi : Inv d)
    (h : At t d.site.pc (facts L g d))
    (hf : Fires d.site.pc (eventTmpl Prod L g t
      (.mem { kind := .load, space := some (.shared .cta), sem := .acquire,
              scope := some .cta, elem := .int .b 128, addr := ⟨.reg 851 32, 0⟩,
              dsts := [some 974] })) e (some u)) :
    (next L g d e = some none ∨ ∃ d' t', next L g d e = some (some d') ∧
      Relation.ReflTransGen (Tau kernel Prod L g) u t' ∧ At t' d'.site.pc (facts L g d') ∧
        Inv d') ∨
    (next L g d e = none ∧ Machine.Dead (K := kernel) (A := Prod) (L := L) (g := g) u) := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  simp only at hs h hf hi ⊢
  subst hs
  obtain ⟨a, bs, rfl, rfl⟩ := fires_load rfl rfl hf
  have hr := Flow.response_step (K := kernel) (A := Prod) (L := L) (g := g) (bs := bs)
    (pc := Site.clcLoad.pc) (by decide) Flow.code_499 Flow.code_500 Flow.code_501 h.1 h.2.1
    h.2.2.1 h.2.2.2.1 prod_noUnpack128 prod_noPack128
  cases hq : Flow.responseOf bs with
  | none => exact .inr ⟨by simp [next, hq], hr.2 (Flow.responseOf_none.mp hq)⟩
  | some rr =>
    obtain ⟨t', hl, hpc, hsub, hacc, hf', hd, hframe⟩ := hr.1 rr (Flow.responseOf_some.mp hq)
    refine .inl (.inr ⟨⟨.clcStatus, w, q, fp, ap, cp, .clc rr, x⟩, t', by simp [next, hq], hl,
      ⟨by rw [hpc]; rfl, hsub, hacc, hf', ?_⟩, ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, hi.x⟩⟩)
    frame_fp h.2.2.2.2, hframe
    refine ⟨?_, trivial⟩
    rw [hd]
    simp only [valueOf, values, List.cons_append, List.lookup_cons, Nat.reduceBEq,
      Option.getD_some]

set_option maxRecDepth 100000
/-- The status query: a cancelling response reaches the first-CTA query, any other the fence. -/
theorem step_clcStatus {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} (hpre : Pre P L mem0) (hs : d.site = .clcStatus) (hi : Inv d)
    (h : At t d.site.pc (facts L g d))
    (hf : Fires d.site.pc (eventTmpl Prod L g t
      (.clcQuery .isCanceled 1002 (.reg 975))) e (some u)) :
    mma_cont L g d e u := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  simp only at hs h hf hi ⊢
  subst hs
  obtain ⟨r, v, hr, hq, rfl, rfl⟩ := fires_clcQuery hf
  have hresp := resp_of (d := ⟨.clcStatus, w, q, fp, ap, cp, resp, x⟩) h
    (show 975 ∈ Ref.refLive Site.clcStatus.pc by table_decide) hr
  simp only at hresp
  subst hresp
  simp only [clcQueryValue] at hq
  cases hq
  have h1 := At.set (r := 1002) (v := .pred r.firstCta.isSome) h
    (facts_ne (show 1002 ∉ Ref.refLive Site.clcStatus.pc by table_decide))
  have hix : Inv ⟨.clcFence, w, q, fp, ap, cp, .clc r, Loader.none32⟩ :=
    ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, by show Loader.none32 < 2 ^ 32; decide⟩
  right
  cases hc : r.firstCta with
  | some c =>
    rw [hc] at h1
    obtain ⟨t', hr', ht'⟩ : ∃ t', run kernel Prod L g 3
        (PTX.next (setReg t 1002 (.pred true))) = some t' ∧
        At t' Site.clcFirst.pc (facts L g ⟨.clcFirst, w, q, fp, ap, cp, .clc r, Loader.none32⟩) :=
          by
      mseg h1 hpre
    refine ⟨⟨.clcFirst, w, q, fp, ap, cp, .clc r, Loader.none32⟩, t', ?_, run_rtg hr', ht', ?_⟩
    · simp [next, hc]
    · exact ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, by show Loader.none32 < 2 ^ 32; decide⟩
  | none =>
    rw [hc] at h1
    obtain ⟨t', hr', ht'⟩ : ∃ t', run kernel Prod L g 4
        (PTX.next (setReg t 1002 (.pred false))) = some t' ∧
        At t' Site.clcFence.pc (facts L g ⟨.clcFence, w, q, fp, ap, cp, .clc r, Loader.none32⟩) :=
          by
      mseg h1 hpre
    refine ⟨⟨.clcFence, w, q, fp, ap, cp, .clc r, Loader.none32⟩, t', ?_, run_rtg hr', ht', hix⟩
    simp [next, hc]

set_option maxRecDepth 100000
/-- The first-CTA query records the claimed CTA and reaches the fence. -/
theorem step_clcFirst {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} (hpre : Pre P L mem0) (hs : d.site = .clcFirst) (hi : Inv d)
    (h : At t d.site.pc (facts L g d))
    (hf : Fires d.site.pc (eventTmpl Prod L g t
      (.clcQuery (.first .x) 852 (.reg 975))) e (some u)) :
    mma_cont L g d e u := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  simp only at hs h hf hi ⊢
  subst hs
  obtain ⟨r, v, hr, hq, rfl, rfl⟩ := fires_clcQuery hf
  have hresp := resp_of (d := ⟨.clcFirst, w, q, fp, ap, cp, resp, x⟩) h
    (show 975 ∈ Ref.refLive Site.clcFirst.pc by table_decide) hr
  simp only at hresp
  subst hresp
  obtain ⟨⟨cx, cy, cz⟩, hc⟩ : ∃ c, r.firstCta = some c := by
    cases hc : r.firstCta with
    | none => simp [clcQueryValue, hc] at hq
    | some c => exact ⟨c, rfl⟩
  simp only [clcQueryValue, hc, pure, Except.pure] at hq
  cases hq
  have hx : cx.toNat < 2 ^ 32 := cx.isLt
  -- the query overwrites the claimed-CTA register: drop its old value, record the new one
  have h0 : At t Site.clcFirst.pc (Flow.factsFrom ((Ref.refLive Site.clcFirst.pc).erase 852)
      (valueOf L g ⟨.clcFirst, w, q, fp, ap, cp, .clc r, x⟩)) :=
    At.mono h (Flow.holds_factsFrom_mono (live := Ref.refLive Site.clcFirst.pc) h.2.2.2.2
      (by table_decide))
  have h1 := At.set (r := 852) (v := .bits 32 (BitVec.ofNat 64 cx.toNat)) h0
    (not_mem_factsFrom (by table_decide))
  obtain ⟨t', hr', ht'⟩ : ∃ t', run kernel Prod L g 0
      (PTX.next (setReg t 852 (.bits 32 (BitVec.ofNat 64 cx.toNat)))) = some t' ∧
      At t' Site.clcFence.pc (facts L g ⟨.clcFence, w, q, fp, ap, cp, .clc r, cx.toNat⟩) := by
    mseg h1 hpre
  right
  refine ⟨⟨.clcFence, w, q, fp, ap, cp, .clc r, cx.toNat⟩, t', ?_, run_rtg hr', ht',
    ⟨hi.w, hi.q, hi.q4, hi.fp, hi.ap, hi.cp, hx⟩⟩
  simp [next, hc]

set_option maxRecDepth 100000
/-- The fence, the `mapa` of the acknowledgement barrier to the leader CTA, and the
zeroing of the trip count; then the acknowledgement's arrival is the next event. -/
theorem step_clcFence {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t u : TState}
    {e : Event} (hpre : Pre P L mem0) (hg : g < L.threads) (hs : d.site = .clcFence) (hi : Inv d)
    (h : At t d.site.pc (facts L g d))
    (hf : Fires d.site.pc (eventTmpl Prod L g t (.fence (.proxy (.async (some (.shared .cta))))))
      e (some u)) :
    mma_cont L g d e u := by
  obtain ⟨site, w, q, fp, ap, cp, resp, x⟩ := d
  simp only at hs h hf hi ⊢
  subst hs
  have hadv : AdvancesOp (.fence (.proxy (.async (some (.shared .cta))))) := trivial
  obtain rfl := fires_next hadv hf
  have h1 := At.next h
  have hbase := hpre.sharedRange
  unfold sharedBytes at hbase
  have hcta := cta_lt hpre hg
  -- the two instructions after the fence: the address `%r808` and the zeroed trip count
  obtain ⟨t1, hr1, ht1⟩ : ∃ t1, run kernel Prod L g 2 (PTX.next t) = some t1 ∧
      At t1 (Site.clcFence.pc + 3) (factsX L g (Site.clcFence.pc + 3)
        ⟨.clcFence, w, q, fp, ap, cp, resp, x⟩
        [(854, b32 (L.sharedBase + 128)), (884, b32 0)]) := by
    mseg h1 hpre
  have hl808 : 854 ∈ Ref.refLive (Site.clcFence.pc + 3) := by table_decide
  have hl838 : 884 ∈ Ref.refLive (Site.clcFence.pc + 3) := by table_decide
  have h808 := holds_mem ht1.2.2.2.2 (Flow.mem_factsFrom (val := valueX L g
    ⟨.clcFence, w, q, fp, ap, cp, resp, x⟩ [(854, b32 (L.sharedBase + 128)), (884, b32 0)])
    hl808)
  have h838 := holds_mem ht1.2.2.2.2 (Flow.mem_factsFrom (val := valueX L g
    ⟨.clcFence, w, q, fp, ap, cp, resp, x⟩ [(854, b32 (L.sharedBase + 128)), (884, b32 0)])
    hl838)
  simp only [valueX, List.lookup_cons, Nat.reduceBEq, Option.getD_some] at h808 h838
  have hr2 := Flow.run_mapa (K := kernel) (A := Prod) (L := L) (g := g) Flow.code_509 ht1
    (Flow.readSharedAddress_b32 hg hcta (by omega) h808)
    (show readBits L g t1 32 (.reg 884) = .ok 0 by
      simp [readBits, readReg, h838, b32, truncBits, bind, Except.bind, pure, Except.pure])
    (map_zero hpre hg _)
    (hL := prod_localRule_none (by simp [Assumption.FloatForm.ofOp]) L g t1)
  have h2 := At.set (r := 855) (v := ackPtr L g) ht1
    (factsX_ne (show 855 ∉ Ref.refLive (Site.clcFence.pc + 3) by table_decide))
  obtain ⟨t3, hr3, ht3⟩ : ∃ t3, run kernel Prod L g 2
      (PTX.next (setReg t1 855 (ackPtr L g))) = some t3 ∧
      At t3 Site.ack.pc (facts L g ⟨.ack, w, 0, fp, ap, cp, resp, x⟩) := by
    mseg h2 hpre
  right
  refine ⟨⟨.ack, w, 0, fp, ap, cp, resp, x⟩, t3, ?_,
    run_rtg (run_comp hr1 (run_comp hr2 hr3)), ht3,
    ⟨hi.w, show 0 < 128 by omega, rfl, hi.fp, hi.ap, hi.cp, hi.x⟩⟩
  simp [next]

end
end PTX.Kernels.Fp16Gemm8192.Proof.Mma
