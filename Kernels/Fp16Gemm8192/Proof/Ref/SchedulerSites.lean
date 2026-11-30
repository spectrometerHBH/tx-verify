-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.Scheduler
import Kernels.Fp16Gemm8192.Proof.Cert.Shard2
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerV5

public section

/-! # Where the scheduler uses the CLC barriers

The elected lane of warp 10 runs the task loop of its CTA. A leader CTA polls the
acknowledgement barrier of its own CTA with the parity `ap` and, on success, requests the next
CTA; then every scheduler arrives on its own CTA's CLC response barrier and polls it with the
parity `cp`. After the response is read, the scheduler acknowledges on the leader CTA's
acknowledgement barrier. These are its only polls, arrivals and requests (`wait_site`,
`arrive_site`, `clcIssue_site`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

namespace Scheduler

open Cert.Shard2 Cert.Shard4

/-- The sites whose instruction uses an mbarrier object or issues a cluster launch control
request. -/
@[expose]
def Site.object : Site → Bool
  | .ackWait | .tryCancel | .arriveTx | .clcWait | .ack => true
  | _ => false

/-- The instruction of a site that uses no mbarrier object. -/
theorem code_object (s : Site) (hs : s.object = false) {ins : Instr}
    (hc : kernel.code[Ref.refPcs.schedPc s]? = some ins) :
    isMbarObjectClass (opEventClass ins.op) = false := by
  cases s with
  | ackWait | tryCancel | arriveTx | clcWait | ack =>
    simp only [Site.object, Bool.true_eq_false] at hs
  | elect => obtain rfl := Option.some.inj (hc.symm.trans code_elect_2); rfl
  | clcLoad => obtain rfl := Option.some.inj (hc.symm.trans code_load_1); rfl
  | clcStatus => obtain rfl := Option.some.inj (hc.symm.trans code_clc_3); rfl
  | clcFirst => obtain rfl := Option.some.inj (hc.symm.trans code_clc_4); rfl
  | clcFence => obtain rfl := Option.some.inj (hc.symm.trans code_fence_3); rfl
  | exitArrive => obtain rfl := Option.some.inj (hc.symm.trans code_bar_20); rfl
  | exitWait => obtain rfl := Option.some.inj (hc.symm.trans code_bar_21); rfl
  | exit => obtain rfl := Option.some.inj (hc.symm.trans code_exit_0); rfl

/-- An instruction outside the mbarrier-object classes fires no poll. -/
private theorem wait_absurd {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}
    {op : Op} {e : Event} {o : Option TState} (hop : isMbarObjectClass (opEventClass op) = false)
    (hf : Fires pc (eventTmpl A L g t op) e o) {m : Loc} {p : Nat} {ok acq : Bool}
    {sc : MbarScope} (hk : e.kind = .wait m p ok acq sc) : False := by
  have h := fires_eventClass hf
  rw [hk] at h
  cases hc : opEventClass op <;> rw [hc] at h hop <;>
    simp [EventInClass, isMbarObjectClass] at h hop

/-- An instruction outside the mbarrier-object classes fires no arrival. -/
private theorem arrive_absurd {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState}
    {op : Op} {e : Event} {o : Option TState} (hop : isMbarObjectClass (opEventClass op) = false)
    (hf : Fires pc (eventTmpl A L g t op) e o) {m : Loc} {tx c : Nat} {rel : Bool}
    {sc : MbarScope} (hk : e.kind = .arrive m tx c rel sc) : False := by
  have h := fires_eventClass hf
  rw [hk] at h
  cases hc : opEventClass op <;> rw [hc] at h hop <;>
    simp [EventInClass, isMbarObjectClass] at h hop

/-- The acknowledgement poll names the own CTA's acknowledgement barrier and polls with `ap`. -/
theorem ackWait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hi : Inv d)
    (hs : d.site = .ackWait) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨Ref.refPcs.schedPc d.site, .wait (ackBar L g) d.ap ok acq sc⟩ := by
  obtain ⟨ok, sc, he, -⟩ := ackWait_event_v5 hpre hi hs h hc hf
  exact ⟨ok, true, sc, by rw [hs]; exact he⟩

/-- The CLC poll names the own CTA's CLC response barrier and polls with `cp`. -/
theorem clcWait_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hi : Inv d)
    (hs : d.site = .clcWait) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ ok acq sc, e = ⟨Ref.refPcs.schedPc d.site, .wait (respBar L g) d.cp ok acq sc⟩ := by
  obtain ⟨ok, sc, he, -⟩ := clcWait_event_v5 hpre hi hs h hc hf
  exact ⟨ok, true, sc, by rw [hs]; exact he⟩

/-- The response arrival is on the own CTA's CLC response barrier. -/
theorem arriveTx_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hs : d.site = .arriveTx)
    (h : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ tx c rel sc, e = ⟨Ref.refPcs.schedPc d.site, .arrive (respBar L g) tx c rel sc⟩ := by
  obtain ⟨sc, he, -⟩ := arriveTx_event_v5 hpre hs h hc hf
  exact ⟨16, 1, true, sc, by rw [hs]; exact he⟩

/-- The acknowledgement is an arrival on the leader CTA's acknowledgement barrier. -/
theorem ack_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (h : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o) :
    ∃ tx c rel sc, e = ⟨Ref.refPcs.schedPc d.site, .arrive (leadAck L g) tx c rel sc⟩ := by
  obtain ⟨sc, he, -⟩ := ack_event_v5 hpre hg hs h hc hf
  exact ⟨0, 1, true, sc, by rw [hs]; exact he⟩

/-! ## The steps, site by site -/

theorem wait_site {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState} (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {m : Loc} {p : Nat} {ok acq : Bool} {sc : MbarScope} (hk : e.kind = .wait m p ok acq sc) :
    (d.site = .ackWait ∧ m = ackBar L g ∧ p = d.ap) ∨
      (d.site = .clcWait ∧ m = respBar L g ∧ p = d.cp) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  simp only at hi hat hc hf hk ⊢
  cases hs : site.object
  · exact (wait_absurd (code_object site hs hc) hf hk).elim
  cases site <;> simp only [Site.object, Bool.false_eq_true] at hs
  · obtain ⟨ok', acq', sc', he⟩ := ackWait_event hpre hi rfl hat hc hf
    rw [he] at hk; simp only [Kind.wait.injEq] at hk
    exact .inl ⟨rfl, hk.1.symm, hk.2.1.symm⟩
  · obtain rfl := Option.some.inj (hc.symm.trans code_clc_2)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_clc_2, opEventClass, EventInClass] at h
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_9)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarArrive_9, opEventClass, EventInClass] at h
  · obtain ⟨ok', acq', sc', he⟩ := clcWait_event hpre hi rfl hat hc hf
    rw [he] at hk; simp only [Kind.wait.injEq] at hk
    exact .inr ⟨rfl, hk.1.symm, hk.2.1.symm⟩
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_10)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarArrive_10, opEventClass, EventInClass] at h

/-- A response arrival is on the own CTA's response barrier, and an acknowledgement is on the
leader CTA's acknowledgement barrier. -/
theorem arrive_site {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {m : Loc} {tx c : Nat} {rel : Bool} {sc : MbarScope} (hk : e.kind = .arrive m tx c rel sc) :
    (d.site = .arriveTx ∧ m = respBar L g) ∨ (d.site = .ack ∧ m = leadAck L g) := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  simp only at hat hc hf ⊢
  cases hs : site.object
  · exact (arrive_absurd (code_object site hs hc) hf hk).elim
  cases site <;> simp only [Site.object, Bool.false_eq_true] at hs
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_13)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarWait_13, opEventClass, EventInClass] at h
  · obtain rfl := Option.some.inj (hc.symm.trans code_clc_2)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_clc_2, opEventClass, EventInClass] at h
  · obtain ⟨tx', c', rel', sc', he⟩ :=
      arriveTx_event (d := ⟨.arriveTx, ap, cp, resp, x⟩) hpre rfl hat hc hf
    rw [he] at hk; simp only [Kind.arrive.injEq] at hk
    exact .inl ⟨rfl, hk.1.symm⟩
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_14)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarWait_14, opEventClass, EventInClass] at h
  · obtain ⟨tx', c', rel', sc', he⟩ :=
      ack_event (d := ⟨.ack, ap, cp, resp, x⟩) hpre hg rfl hat hc hf
    rw [he] at hk; simp only [Kind.arrive.injEq] at hk
    exact .inr ⟨rfl, hk.1.symm⟩

/-- A cancellation request is issued at the scheduler's cancellation site. -/
theorem clcIssue_site {L : Launch} {g : Nat} {d : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (_hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    {sp : Clc.Spec} {tg : List Nat} (hk : e.kind = .clcIssue sp tg) : d.site = .tryCancel := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  simp only at hc hf ⊢
  cases hs : site.object
  · exfalso
    have hq := (quiet (code_object site hs hc) hf sp.mbar).2.2.2.2
    have hk' : clcIssuesTo sp.mbar e = true := by simp [clcIssuesTo, hk]
    rw [hk'] at hq
    exact absurd hq (by decide)
  cases site <;> simp only [Site.object, Bool.false_eq_true] at hs
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_13)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarWait_13, opEventClass, EventInClass] at h
  · rfl
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_9)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarArrive_9, opEventClass, EventInClass] at h
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarWait_14)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarWait_14, opEventClass, EventInClass] at h
  · obtain rfl := Option.some.inj (hc.symm.trans code_mbarArrive_10)
    have h := fires_eventClass hf
    rw [hk] at h
    simp [instr_mbarArrive_10, opEventClass, EventInClass] at h

end Scheduler

end
end PTX.Kernels.Fp16Gemm8192.Proof
