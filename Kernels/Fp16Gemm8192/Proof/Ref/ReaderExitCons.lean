-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Ref.ReaderExit
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerAcc
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Entry
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst

public section

/-! # A consumer that read a non-claiming response never polls the response barrier again

The consumer's version of `ReaderExit`: from its status query on, a consumer that read a response
claiming no CTA is on its no-return path; its claimed first CTA `x` is `none32` from its proxy
fence on, and it re-enters its response wait only at the drain commit, which takes the exit when
`x = none32` (`Consumer.next`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option maxRecDepth 100000

namespace Consumer

variable {L : Launch} {g : Nat} {P : Params} {mem0 : Mem0}

/-- The consumer's states after its read of a non-claiming response: from its status query on, with
`x = none32` from the fence on. -/
@[expose]
def NcSite (d : D) : Prop :=
  match d.site with
  | .setMaxReg | .clcWait | .clcLoad => False
  | .clcStatus | .clcFirst => True
  | _ => d.x = Loader.none32

/-- The consumer's read facts: the poll-and-read exclusion, the last event at the load, and the held
response at the queries. -/
@[expose]
def ReadInv (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  FailRel L g (NcSite d) (d.site = .clcLoad) es ∧
  (d.site = .clcLoad → LastPoll L g es) ∧
  ((d.site = .clcStatus ∨ d.site = .clcFirst) →
    ∃ rr, d.resp = .clc rr ∧ Scheduler.HeldRead L g es rr)

/-- One step of the consumer's read facts. -/
theorem read_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} {pre : List Event} (hi : Inv d)
    (hat : (code L g).AtD (.inr (.cons d)) t)
    (hc : kernel.code[Ref.refPcs.consPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.consPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d'))
    (hq : ReadInv L g d pre) : ReadInv L g d' (pre ++ [e]) := by
  have hW : d.site ≠ .clcWait → okPoll (clcResp L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form h
      exact h1 ((clc_sites hpre hg hi hat hc hf).1 p true acq sc hk).1
  unfold ReadInv at hq ⊢
  obtain ⟨hF, hLd, hSt⟩ := hq
  obtain ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩ := d
  cases site
  case clcWait =>
    obtain ⟨k, sc, htm⟩ := Consumer.tmpl_clcWait hpre rfl hi hat hc
    rw [htm] at hf
    obtain ⟨ok, rfl, -⟩ := hf
    simp only [next] at hn
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
      subst hn
      refine ⟨FailRel.step _ hF (by simp) (by simp [okPoll, sourceWaitSuccess]) id, by simp, by
        simp⟩
    · simp only [↓reduceIte, Option.some.injEq] at hn
      subst hn
      refine ⟨FailRel.poll hF (by simp [NcSite]) rfl, fun _ => ?_, by simp⟩
      exact ⟨Ref.refPcs.consPc .clcWait, cp, true, sc, by simp⟩
  case clcLoad =>
    obtain ⟨k, htm⟩ := Consumer.tmpl_clcLoad hpre rfl hat hc
    rw [htm] at hf
    obtain ⟨bs, -, rfl, -⟩ := hf
    simp only [next, Option.map_eq_some_iff, Option.some.injEq] at hn
    obtain ⟨rr, hrr, rfl⟩ := hn
    obtain ⟨pc, p, acq, sc, hl⟩ := hLd rfl
    refine ⟨FailRel.read hF (fun h => by simp [NcSite] at h ⊢) (by simp [NcSite]), by simp,
      fun _ => ⟨rr, rfl, heldRead_of_read hl rfl rfl hrr⟩⟩
  case clcStatus =>
    obtain ⟨rr0, hres0, hH⟩ := hSt (Or.inl rfl)
    simp only [next] at hn
    split at hn
    · rename_i q' r hk
      simp only [Option.some.injEq] at hn
      subst hn
      obtain ⟨t', htm⟩ := Consumer.tmpl_clcStatus rfl hres0 hat hc
      rw [htm] at hf
      obtain ⟨rfl, -⟩ := hf
      obtain ⟨rfl, rfl⟩ := Kind.clcQuery.inj hk
      have hq0 : okPoll (clcResp L g) ⟨Ref.refPcs.consPc .clcStatus, .clcQuery .isCanceled rr0⟩ =
          false := hW (by simp)
      split_ifs with hfc
      · exact ⟨FailRel.step _ hF (by simp) hq0 (fun _ => by simp [NcSite]), by simp,
          fun _ => ⟨rr0, hres0, hH.snoc hq0⟩⟩
      · exact ⟨FailRel.step _ hF (by simp) hq0 (fun _ => by simp [NcSite]), by simp, by simp⟩
    · cases hn
  case clcFirst =>
    obtain ⟨rr0, hres0, hH⟩ := hSt (Or.inr rfl)
    simp only [next] at hn
    split at hn
    · rename_i q' r hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hrr : r = rr0 := by
        cases hcf : rr0.firstCta with
        | some c =>
          obtain ⟨t', htm⟩ := Consumer.tmpl_clcFirst rfl hres0 hcf hat hc
          rw [htm] at hf; obtain ⟨rfl, -⟩ := hf
          exact (Kind.clcQuery.inj hk).2.symm
        | none =>
          obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_clc_8)
          have hresp : t.regs Cert.Regs.reg_clc_8_val = some (.clc rr0) := by
            have hreg : Consumer.rClcResp = Cert.Regs.reg_clc_8_val := by decide +kernel
            have h := hat.2.2.2.2.2.2.2.1
            rw [hreg, hres0] at h; exact h
          simp only [Cert.Shard4.instr_clc_8, eventTmpl, clcTmpl, readValue, readReg,
            hresp, clcQueryValue, hcf,
            ofExec, Fires, pure, Except.pure, bind, Except.bind] at hf
          rw [hf.1] at hk; cases hk
      subst hrr
      have hq0 : okPoll (clcResp L g) e = false := hW (by simp)
      refine ⟨FailRel.step_dep _ hF (by simp) hq0 ?_, by simp, by simp⟩
      intro j pc p acq sc pcr src bs rr hj hr' hl hs hrr' hcl _
      obtain ⟨hT, -⟩ := hF.1 j pc p acq sc pcr src bs rr hj hr' hl hs hrr' hcl
      have := heldRead_nc hH hj hr' hT hrr' hcl
      simp only [NcSite]
      exact this
    · cases hn
  all_goals clear hat hc hf
  all_goals simp only [next] at hn
  clc_sweep hn
  all_goals exact ⟨FailRel.step _ hF (by simp) (hW (by simp)) (by simp_all [NcSite]), by simp, by
    simp⟩

end Consumer

end
end PTX.Kernels.Fp16Gemm8192.Proof
