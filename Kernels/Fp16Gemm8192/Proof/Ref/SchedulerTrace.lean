-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Protocol.ClcRing.Ring
public import Kernels.Fp16Gemm8192.Proof.Ref.ClcTrace
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Ref.MmaCounts
public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support
public import Lemmas.V5.Frame
import Kernels.Fp16Gemm8192.Proof.Cert.Regs
import Kernels.Fp16Gemm8192.Proof.Cert.Shard1
import Kernels.Fp16Gemm8192.Proof.Cert.Shard4
import Kernels.Fp16Gemm8192.Proof.Ref.ConsumerV5Entry
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderTasks
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueTrace
import Kernels.Fp16Gemm8192.Proof.Ref.RingTrace
import Kernels.Fp16Gemm8192.Proof.Ref.SchedulerV5

public section

/-! ## SchedulerCount -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Scheduler
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The acknowledgement barrier as the gate of the leader's requests. -/
@[expose]
def D.ackView (d : D) : GateView :=
  ⟨if d.site = .tryCancel then 1 else 0, 0, if d.site = .elect then 0 else d.ap + 1,
    match d.site with | .exitArrive | .exitWait | .exit => false | _ => true⟩

/-- The response barrier as the gate of the scheduler's own response arrivals. -/
@[expose]
def D.respView (d : D) : GateView :=
  ⟨0, if d.site = .clcWait then 1 else 0, if d.site = .elect then 0 else d.cp,
    match d.site with | .exitArrive | .exitWait | .exit => false | _ => true⟩

/-- The request in flight: from the request to the successful poll of its response. -/
@[expose]
def D.pending (d : D) : Nat := if d.site = .arriveTx ∨ d.site = .clcWait then 1 else 0

/-- The scheduler is still in its task loop: it has not decided to exit. -/
@[expose]
def D.Live (d : D) : Prop := match d.site with
  | .exitArrive | .exitWait | .exit => False
  | .clcStatus | .clcFirst => ∀ rr, d.resp = .clc rr → Loader.claims rr
  | .clcFence | .ack => d.x ≠ Loader.none32
  | _ => True

/-- The event at `i` reads the response buffer, decoding to a response that names a first CTA. -/
@[expose]
def ReadOk (L : Launch) (g : Nat) (es : List Event) (i : Nat) : Prop :=
  ∃ pcr, ∃ src : Acc, ∃ bs rr, es[i]? = some ⟨pcr, .rd src bs⟩ ∧ src.loc = respLoc L g ∧
    src.size = 16 ∧ responseOf bs = some rr ∧ Loader.claims rr

/-- The scheduler's requests and reads along its run. -/
@[expose]
def StopRel (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  es.countP (clcIssuesTo (clcResp L g)) ≤ okPolls (clcResp L g) es + d.pending ∧
  (∀ pc p acq sc, es.getLast? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ →
    d.site = .clcLoad) ∧
  (∀ j pc p acq sc, j + 1 < es.length → es[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ →
    d.Live → ReadOk L g es (j + 1))

theorem StopRel.step {d d' : D} {pre : List Event} {e : Event} (h : StopRel L g d pre)
    (hI : (pre ++ [e]).countP (clcIssuesTo (clcResp L g)) ≤
      okPolls (clcResp L g) (pre ++ [e]) + d'.pending)
    (hW : ∀ pc p acq sc, e = ⟨pc, .wait (clcResp L g) p true acq sc⟩ → d'.site = .clcLoad)
    (hnew : ∀ pc p acq sc, pre.getLast? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ →
      d'.Live → ReadOk L g (pre ++ [e]) pre.length)
    (hlive : d'.Live → d.Live) : StopRel L g d' (pre ++ [e]) := by
  refine ⟨hI, fun pc p acq sc hl => hW pc p acq sc (by simp at hl; exact hl), ?_⟩
  intro j pc p acq sc hj hw hL
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge (j + 1) pre.length with hlt | hge
  · rw [List.getElem?_append_left (by omega)] at hw
    obtain ⟨pcr, src, bs, rr, hr, h1, h2, h3, h4⟩ := h.2.2 j pc p acq sc hlt hw (hlive hL)
    exact ⟨pcr, src, bs, rr, by rw [List.getElem?_append_left hlt]; exact hr, h1, h2, h3, h4⟩
  · have hj' : j + 1 = pre.length := by omega
    rw [List.getElem?_append_left (by omega)] at hw
    rw [hj']
    refine hnew pc p acq sc ?_ hL
    rw [List.getLast?_eq_getElem?, show pre.length - 1 = j by omega]
    exact hw

theorem counts_snoc (pre : List Event) (e : Event) :
    (pre ++ [e]).countP (clcIssuesTo (clcResp L g)) =
      pre.countP (clcIssuesTo (clcResp L g)) + (if clcIssuesTo (clcResp L g) e then 1 else 0) ∧
    okPolls (clcResp L g) (pre ++ [e]) =
      okPolls (clcResp L g) pre + (if okPoll (clcResp L g) e then 1 else 0) := by
  simp [okPolls, List.countP_append, List.countP_singleton]

/-- The leader's requests and response arrivals along its run: on the leader CTA, the requests
exceed the arrivals by one exactly at `arriveTx`. -/
@[expose]
def LeadRel (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  Loader.leader L g = true →
    es.countP (clcIssuesTo (clcResp L g)) =
      arrivals (clcResp L g) es + (if d.site = .arriveTx then 1 else 0)

/-- The request the scheduler has open: from its request to the poll of its response. -/
@[expose]
def D.reqOpen (d : D) : Nat :=
  if d.site = .tryCancel ∨ d.site = .arriveTx ∨ d.site = .clcWait then 1 else 0

/-- On the leader CTA, the acknowledgement polls exceed the response polls by the open request:
a leader has one more acknowledgement poll than response polls exactly while its request is open. -/
@[expose]
def AckRel (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  Lead L g d ∧ (Loader.leader L g = true →
    okPolls (ackBar L g) es = okPolls (clcResp L g) es + d.reqOpen)

/-- A leader's step off the request sites opens no request. -/
theorem reqOpen_next {L : Launch} {g : Nat} (hl : Loader.leader L g = true) {d d' : D} {e : Event}
    (hd : d.site ≠ .ackWait ∧ d.site ≠ .tryCancel ∧ d.site ≠ .arriveTx ∧ d.site ≠ .clcWait)
    (hn : next L g d e = some (some d')) : d'.reqOpen = 0 := by
  obtain ⟨site, ap, cp, resp, x⟩ := d
  obtain ⟨h1, h2, h3, h4⟩ := hd
  simp only at h1 h2 h3 h4 hn
  cases site <;> simp only [next, loopHead, hl, ↓reduceIte] at hn <;> clc_sweep hn <;>
    simp_all [D.reqOpen]

/-- One step of the leader's acknowledgement polls, response polls and open request. -/
theorem ack_step (hpre : Pre P L mem0) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {pre : List Event} (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d'))
    (hq : AckRel L g d pre) : AckRel L g d' (pre ++ [e]) := by
  obtain ⟨hL, hR⟩ := hq
  refine ⟨next_lead hL hn, fun hl => ?_⟩
  have hq' := hR hl
  have hWa : d.site ≠ .ackWait → okPoll (ackBar L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form h
      rcases wait_site hpre hi hat hc hf hk with ⟨hs, -⟩ | ⟨-, hm, -⟩
      · exact h1 hs
      · simp [ackBar, respBar, Bar.loc, Bar.off] at hm
  have hWc : d.site ≠ .clcWait → okPoll (clcResp L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form h
      rcases wait_site hpre hi hat hc hf hk with ⟨-, hm, -⟩ | ⟨hs, -⟩
      · simp [ackBar, Bar.loc, Bar.off] at hm
      · exact h1 hs
  rw [okPolls_snoc, okPolls_snoc]
  by_cases hA : d.site = .ackWait
  · obtain ⟨ok, acq, sc, he⟩ := ackWait_event hpre hi hA hat hc hf
    subst he
    simp only [next, hA] at hn
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn <;> subst hn
    · simp [okPoll_wait rfl, ackBar, clcResp, Bar.loc, Bar.off, hA, D.reqOpen] at hq' ⊢
      omega
    · simp [okPoll_wait rfl, ackBar, clcResp, Bar.loc, Bar.off, hA, D.reqOpen] at hq' ⊢
      omega
  by_cases hT : d.site = .tryCancel
  · simp only [next, hT, Option.some.injEq] at hn
    subst hn
    have h1 := hWa hA
    have h2 := hWc (by simp [hT])
    simp [h1, h2, hT, D.reqOpen] at hq' ⊢
    omega
  by_cases hR0 : d.site = .arriveTx
  · simp only [next, hR0, Option.some.injEq] at hn
    subst hn
    have h1 := hWa hA
    have h2 := hWc (by simp [hR0])
    simp [h1, h2, hR0, D.reqOpen] at hq' ⊢
    omega
  by_cases hCW : d.site = .clcWait
  · obtain ⟨ok, acq, sc, he⟩ := clcWait_event hpre hi hCW hat hc hf
    subst he
    simp only [next, hCW] at hn
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn <;> subst hn
    · simp [okPoll_wait rfl, ackBar, clcResp, respBar, Bar.loc, Bar.off, hCW, D.reqOpen] at hq' ⊢
      omega
    · simp [okPoll_wait rfl, ackBar, clcResp, respBar, Bar.loc, Bar.off, hCW, D.reqOpen] at hq' ⊢
      omega
  have h1 := hWa hA
  have h2 := hWc hCW
  have h3 := reqOpen_next hl ⟨hA, hT, hR0, hCW⟩ hn
  rw [h3]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  simp [D.reqOpen, hT, hR0, hCW] at hq'
  omega

/-- The scheduler's response arrivals are exactly its successful response polls, plus one at its
response wait: the arrival that opens a wait comes just before it. -/
@[expose]
def ArrRel (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  arrivals (clcResp L g) es = okPolls (clcResp L g) es + (if d.site = .clcWait then 1 else 0)

/-- A step into the response wait comes from the arrival that opens it, or from the wait itself. -/
theorem next_clcWait {d d' : D} {e : Event} (hn : next L g d e = some (some d'))
    (hd : d'.site = .clcWait) : d.site = .arriveTx ∨ d.site = .clcWait := by
  obtain ⟨site, ap, cp, r, x⟩ := d
  cases site <;> simp only [next, loopHead] at hn
  all_goals (try split at hn)
  all_goals (try split at hn)
  all_goals (try split at hn)
  all_goals (try simp only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at hn)
  all_goals (try obtain ⟨a, -, hn⟩ := hn)
  all_goals (try subst hn)
  all_goals simp_all

/-- One step of the exact response arrivals. -/
theorem arr_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {pre : List Event} (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d'))
    (hq : ArrRel L g d pre) : ArrRel L g d' (pre ++ [e]) := by
  have hW : d.site ≠ .clcWait → okPoll (clcResp L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form h
      rcases wait_site hpre hi hat hc hf hk with ⟨-, hm, -⟩ | ⟨hs, -⟩
      · have := congrArg Loc.addr hm
        simp [ackBar, clcResp, Bar.loc, Bar.off] at this
      · exact h1 hs
  have hA : d.site ≠ .arriveTx → arrivesOn (clcResp L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨tx, c, rel, sc, hk⟩ := arrivesOn_form h
      rcases arrive_site hpre hg hat hc hf hk with ⟨hs, -⟩ | ⟨-, hm⟩
      · exact h1 hs
      · have := congrArg Loc.addr hm
        simp [clcResp, leadAck, Bar.loc, Bar.off] at this
  unfold ArrRel at hq ⊢
  rw [arrivals_snoc, okPolls_snoc]
  by_cases h1 : d.site = .arriveTx
  · obtain ⟨tx, c, rel, sc, he⟩ := arriveTx_event hpre h1 hat hc hf
    have hAr : arrivesOn (clcResp L g) e = true := by
      rw [arrivesOn_arrive he]
      simp [respBar, clcResp]
    have hPo : okPoll (clcResp L g) e = false := hW (by simp [h1])
    have hd' : d'.site = .clcWait := by
      simp only [next, h1] at hn
      cases hn
      rfl
    simp [hAr, hPo, hd', h1] at hq ⊢
    omega
  by_cases h2 : d.site = .clcWait
  · obtain ⟨ok, acq, sc, he⟩ := clcWait_event hpre hi h2 hat hc hf
    have hAo : arrivesOn (clcResp L g) e = false := hA (by simp [h2])
    cases ok
    · have hPo : okPoll (clcResp L g) e = false := by
        rw [okPoll_wait he]
        simp [respBar, clcResp]
      have hd' : d'.site = .clcWait := by
        simp only [next, h2, he] at hn
        cases hn
        exact h2
      simp [hAo, hPo, hd', h2] at hq ⊢
      omega
    · have hPo : okPoll (clcResp L g) e = true := by
        rw [okPoll_wait he]
        simp [respBar, clcResp]
      have hd' : d'.site = .clcLoad := by
        simp only [next, h2, he] at hn
        cases hn
        rfl
      simp [hAo, hPo, hd', h2] at hq ⊢
      omega
  have hAo : arrivesOn (clcResp L g) e = false := hA h1
  have hPo : okPoll (clcResp L g) e = false := hW h2
  have hd' : d'.site ≠ .clcWait := fun hc' => by
    rcases next_clcWait hn hc' with h | h
    · exact h1 h
    · exact h2 h
  simp [hAo, hPo, hd', h2] at hq ⊢
  omega

/-- The first-CTA word of a response: `Loader.none32` when it names no CTA. -/
@[expose]
def firstX (rr : ClcResponse) : Nat := (rr.firstCta.map fun c => c.1.toNat).getD Loader.none32

/-- The scheduler holds the response `rr`: its successful response poll `j` is followed by the read
of `rr` from its CTA's response buffer. -/
@[expose]
def HeldRead (L : Launch) (g : Nat) (es : List Event) (rr : ClcResponse) : Prop :=
  ∃ j pc p acq sc pcr, ∃ src : Acc, ∃ bs,
    okPolls (clcResp L g) (es.take j) + 1 = okPolls (clcResp L g) es ∧
    es[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ ∧
    es[j + 1]? = some ⟨pcr, .rd src bs⟩ ∧
    src.loc = respLoc L g ∧ src.size = 16 ∧ responseOf bs = some rr

/-- The scheduler's exit facts along its run: nothing is polled before the election; at its
response load the last event is a successful poll; from the read on it holds the response; in the
acknowledgement and exit stages its word `x` is the held response's; an exit stage that has polled
holds a response with word `none32`. -/
@[expose]
def ExitRel (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop :=
  (d.site = .elect → okPolls (clcResp L g) es = 0) ∧
  (d.site = .clcLoad → ∃ pc p acq sc, es.getLast? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩) ∧
  ((d.site = .clcStatus ∨ d.site = .clcFirst) → ∃ rr, d.resp = .clc rr ∧ HeldRead L g es rr) ∧
  ((d.site = .clcFence ∨ d.site = .ack) → ∃ rr, d.resp = .clc rr ∧ HeldRead L g es rr ∧
    d.x = firstX rr) ∧
  ((d.site = .exitArrive ∨ d.site = .exitWait ∨ d.site = .exit) →
    okPolls (clcResp L g) es = 0 ∨
      ∃ rr, HeldRead L g es rr ∧ d.x = firstX rr ∧ d.x = Loader.none32)

theorem HeldRead.snoc {L : Launch} {g : Nat} {es : List Event} {rr : ClcResponse}
    (h : HeldRead L g es rr) {e : Event} (hw : okPoll (clcResp L g) e = false) :
    HeldRead L g (es ++ [e]) rr := by
  unfold HeldRead at h ⊢
  obtain ⟨j, pc, p, acq, sc, pcr, src, bs, hc, hj, hr, h1, h2, h3⟩ := h
  have hl : j + 1 < es.length := (List.getElem?_eq_some_iff.mp hr).1
  have hcnt := (counts_snoc (L := L) (g := g) es e).2
  rw [hw] at hcnt
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
  refine ⟨j, pc, p, acq, sc, pcr, src, bs, ?_, ?_, ?_, h1, h2, h3⟩
  · rw [hcnt, List.take_append_of_le_length (by omega)]
    exact hc
  · rw [List.getElem?_append_left (by omega)]
    exact hj
  · rw [List.getElem?_append_left hl]
    exact hr

/-- One step of the exit facts. -/
theorem exit_step (hpre : Pre P L mem0) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {pre : List Event} (hi : Inv d)
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d'))
    (hq : ExitRel L g d pre) : ExitRel L g d' (pre ++ [e]) := by
  have hW : d.site ≠ .clcWait → okPoll (clcResp L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form h
      rcases wait_site hpre hi hat hc hf hk with ⟨-, hm, -⟩ | ⟨hs, -⟩
      · have := congrArg Loc.addr hm
        simp [ackBar, clcResp, Bar.loc, Bar.off] at this
      · exact h1 hs
  have hcnt := (counts_snoc (L := L) (g := g) pre e).2
  unfold ExitRel at hq ⊢
  obtain ⟨hE, hLd, hSt, hFe, hEx⟩ := hq
  obtain ⟨site, ap, cp, resp, x⟩ := d
  cases site
  case elect =>
    have h0 : okPoll (clcResp L g) e = false := hW (by simp)
    rw [h0] at hcnt
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
    simp only [next] at hn
    split at hn
    · split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        refine ⟨by simp [loopHead]; split <;> simp, by simp [loopHead]; split <;> simp,
          by simp [loopHead]; split <;> simp, by simp [loopHead]; split <;> simp,
          by simp [loopHead]; split <;> simp⟩
      · simp only [Option.some.injEq] at hn
        subst hn
        refine ⟨by simp, by simp, by simp, by simp, ?_⟩
        intro _
        left
        rw [hcnt]
        exact hE rfl
    · cases hn
  case ackWait =>
    simp only [next] at hn
    split at hn
    · split at hn
      · simp only [Option.some.injEq] at hn
        subst hn
        refine ⟨by simp, by simp, by simp, by simp, by simp⟩
      · simp only [Option.some.injEq] at hn
        subst hn
        refine ⟨by simp, by simp, by simp, by simp, by simp⟩
    · cases hn
  case tryCancel =>
    simp only [next, Option.some.injEq] at hn
    subst hn
    exact ⟨by simp, by simp, by simp, by simp, by simp⟩
  case arriveTx =>
    simp only [next, Option.some.injEq] at hn
    subst hn
    exact ⟨by simp, by simp, by simp, by simp, by simp⟩
  case clcWait =>
    obtain ⟨ok, acq, sc, rfl⟩ := clcWait_event hpre hi rfl hat hc hf
    simp only [next] at hn
    cases ok
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn
      subst hn
      exact ⟨by simp, by simp, by simp, by simp, by simp⟩
    · simp only [↓reduceIte, Option.some.injEq] at hn
      subst hn
      refine ⟨by simp, ?_, by simp, by simp, by simp⟩
      intro _
      exact ⟨Ref.refPcs.schedPc .clcWait, cp, acq, sc, by simp [respBar, clcResp]⟩
  case clcLoad =>
    obtain ⟨bs, -, rfl, -⟩ := clcLoad_event hpre rfl hat hc hf
    simp only [next, Option.map_eq_some_iff, Option.some.injEq] at hn
    obtain ⟨rr, hrr, rfl⟩ := hn
    obtain ⟨pc, p, acq, sc, hl⟩ := hLd rfl
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    have hwok : okPoll (clcResp L g) ⟨pc, .wait (clcResp L g) p true acq sc⟩ = true := by
      simp [okPoll, sourceWaitSuccess]
    have hread : okPoll (clcResp L g)
        ⟨Ref.refPcs.schedPc .clcLoad,
          .rd { loc := respLoc L g, size := 16, acquire := true, scope := .cta } bs⟩ = false := by
      simp [okPoll, sourceWaitSuccess]
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    intro _
    refine ⟨rr, rfl, ?_⟩
    unfold HeldRead
    refine ⟨ys.length, pc, p, acq, sc, Ref.refPcs.schedPc .clcLoad,
      { loc := respLoc L g, size := 16, acquire := true, scope := .cta }, bs, ?_, ?_, ?_,
      rfl, rfl, hrr⟩
    · have htake : (ys ++ [(⟨pc, .wait (clcResp L g) p true acq sc⟩ : Event)] ++
          [(⟨Ref.refPcs.schedPc .clcLoad,
            .rd { loc := respLoc L g, size := 16, acquire := true, scope := .cta } bs⟩ :
            Event)]).take ys.length = ys := by simp
      have hcnt2 := (counts_snoc (L := L) (g := g)
        (ys ++ [(⟨pc, .wait (clcResp L g) p true acq sc⟩ : Event)])
        ⟨Ref.refPcs.schedPc .clcLoad,
          .rd { loc := respLoc L g, size := 16, acquire := true, scope := .cta } bs⟩).2
      rw [hread] at hcnt2
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt2
      rw [htake, hcnt2]
      have hcnt3 := (counts_snoc (L := L) (g := g) ys
        (⟨pc, .wait (clcResp L g) p true acq sc⟩ : Event)).2
      rw [hwok] at hcnt3
      simp only [↓reduceIte] at hcnt3
      rw [hcnt3]
    · simp
    · simp
  case clcStatus =>
    obtain ⟨rr0, hres0, hH⟩ := hSt (Or.inl rfl)
    simp only [next] at hn
    split at hn
    · rename_i q r hk
      simp only [Option.some.injEq] at hn
      subst hn
      obtain ⟨he, -⟩ := clcStatus_event rfl hres0 hat hc hf
      rw [he] at hk
      obtain ⟨rfl, rfl⟩ := Kind.clcQuery.inj hk
      have hq0 : okPoll (clcResp L g) e = false := hW (by simp)
      by_cases hfc : rr0.firstCta.isSome = true
      · simp only [hfc, ite_true]
        refine ⟨by simp, by simp, ?_, by simp, by simp⟩
        intro _
        exact ⟨rr0, hres0, hH.snoc hq0⟩
      · have hfc' : rr0.firstCta = none := by simpa using hfc
        simp only [hfc, ite_false, Bool.false_eq_true]
        refine ⟨by simp, by simp, by simp, ?_, by simp⟩
        intro _
        exact ⟨rr0, hres0, hH.snoc hq0, by simp [firstX, hfc']⟩
    · cases hn
  case clcFirst =>
    obtain ⟨rr0, hres0, hH⟩ := hSt (Or.inr rfl)
    simp only [next] at hn
    split at hn
    · rename_i q r hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hrr := clcFirst_resp_eq rfl hres0 hat hc hf hk
      subst hrr
      have hq0 : okPoll (clcResp L g) e = false := hW (by simp)
      refine ⟨by simp, by simp, by simp, ?_, by simp⟩
      intro _
      exact ⟨r, hres0, hH.snoc hq0, rfl⟩
    · cases hn
  case clcFence =>
    obtain ⟨rr0, hres0, hH, hx⟩ := hFe (Or.inl rfl)
    simp only [next, Option.some.injEq] at hn
    subst hn
    have hq0 : okPoll (clcResp L g) e = false := hW (by simp)
    exact ⟨by simp, by simp, by simp, fun _ => ⟨rr0, hres0, hH.snoc hq0, hx⟩, by simp⟩
  case ack =>
    obtain ⟨rr0, hres0, hH, hx⟩ := hFe (Or.inr rfl)
    have hq0 : okPoll (clcResp L g) e = false := hW (by simp)
    simp only [next] at hn
    split at hn
    · rename_i hxn
      simp only [Option.some.injEq] at hn
      subst hn
      refine ⟨by simp, by simp, by simp, by simp, ?_⟩
      intro _
      exact Or.inr ⟨rr0, hH.snoc hq0, hx, hxn⟩
    · simp only [Option.some.injEq] at hn
      subst hn
      refine ⟨by simp [loopHead]; split <;> simp, by simp [loopHead]; split <;> simp,
        by simp [loopHead]; split <;> simp, by simp [loopHead]; split <;> simp,
        by simp [loopHead]; split <;> simp⟩
  case exitArrive =>
    have hq0 : okPoll (clcResp L g) e = false := hW (by simp)
    simp only [next, Option.some.injEq] at hn
    subst hn
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro _
    rcases hEx (Or.inl rfl) with h | ⟨rr, hH, hx, hn0⟩
    · left
      rw [hcnt, h, hq0]
      simp
    · exact Or.inr ⟨rr, hH.snoc hq0, hx, hn0⟩
  case exitWait =>
    have hq0 : okPoll (clcResp L g) e = false := hW (by simp)
    simp only [next, Option.some.injEq] at hn
    subst hn
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro _
    rcases hEx (Or.inr (Or.inl rfl)) with h | ⟨rr, hH, hx, hn0⟩
    · left
      rw [hcnt, h, hq0]
      simp
    · exact Or.inr ⟨rr, hH.snoc hq0, hx, hn0⟩
  case exit =>
    simp [next] at hn

/-- One scheduler step keeps the exit-stage facts. -/
theorem exitQ_step {s s' : D} {es : List Event} {e : Event} (h : ExitQ L g s es)
    (hn : next L g s e = some (some s')) : ExitQ L g s' (es ++ [e]) := by
  obtain ⟨hA, hB⟩ := h
  obtain ⟨site, ap, cp, resp, x⟩ := s
  obtain ⟨pc, kind⟩ := e
  simp only [ExitQ] at hA hB ⊢
  cases site <;> simp only [next, loopHead] at hn
  · -- elect: a lane that is not the elected one leaves for the exit stage at once
    cases kind <;> simp only [reduceCtorEq] at hn
    rename_i a b c
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      refine ⟨fun hs => by simp only at hs; split_ifs at hs <;> simp at hs,
        fun hs => by simp only at hs; split_ifs at hs <;> simp at hs⟩
    · rename_i hne
      simp only [Option.some.injEq] at hn
      subst hn
      refine ⟨fun _ => Or.inr ⟨es.length, ⟨pc, .elect a b c⟩, by simp, a, b, c, rfl,
        fun heq => hne heq.symm⟩, fun hs => by simp at hs⟩
  · -- ackWait
    cases kind <;> simp only [reduceCtorEq] at hn
    rename_i w p' ok acq sc
    split at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;> simp
  · -- tryCancel
    simp only [Option.some.injEq] at hn
    subst hn
    simp
  · -- arriveTx
    simp only [Option.some.injEq] at hn
    subst hn
    simp
  · -- clcWait
    cases kind <;> simp only [reduceCtorEq] at hn
    rename_i w p' ok acq sc
    split at hn <;> simp only [Option.some.injEq] at hn <;> subst hn <;> simp
  · -- clcLoad
    cases kind <;> simp only [reduceCtorEq] at hn
    rename_i w bs
    cases hr : responseOf bs <;> simp only [hr, Option.map_none, Option.map_some,
      Option.some.injEq, reduceCtorEq] at hn
    subst hn
    simp
  · -- clcStatus: the query decides between the first-CTA query and the fence
    cases kind <;> simp only [reduceCtorEq] at hn
    rename_i q r
    by_cases hf : r.firstCta.isSome = true
    · simp only [hf, ite_true, Option.some.injEq] at hn
      subst hn
      simp
    · have hf' : r.firstCta.isSome = false := by simpa using hf
      have hnone : r.firstCta = none := by simpa using hf'
      simp only [hf', Bool.false_eq_true, ite_false, Option.some.injEq] at hn
      subst hn
      refine ⟨fun hs => by simp at hs, fun _ hx => noClaimQ_snoc rfl ?_⟩
      simp [Loader.claims, hnone]
  · -- clcFirst: the second query names the first CTA
    cases kind <;> simp only [reduceCtorEq] at hn
    rename_i q r
    simp only [Option.some.injEq] at hn
    subst hn
    refine ⟨fun hs => by simp at hs, fun _ hx => noClaimQ_snoc rfl ?_⟩
    simp only [Loader.claims, ne_eq, not_not]
    exact hx
  · -- clcFence: the acknowledgement keeps the fence's value
    simp only [Option.some.injEq] at hn
    subst hn
    refine ⟨fun hs => by simp at hs, fun _ hx => ?_⟩
    exact NoClaimQ.append ⟨pc, kind⟩ (hB (Or.inl rfl) hx)
  · -- ack: the no-CTA value leads to the exit stage, otherwise back to the loop
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      refine ⟨fun _ => Or.inl (NoClaimQ.append _ ?_), fun hs => by simp at hs⟩
      exact hB (Or.inr rfl) ‹_›
    · simp only [Option.some.injEq] at hn
      subst hn
      refine ⟨fun hs => by simp only at hs; split_ifs at hs <;> simp at hs,
        fun hs => by simp only at hs; split_ifs at hs <;> simp at hs⟩
  · -- exitArrive
    simp only [Option.some.injEq] at hn
    subst hn
    refine ⟨fun _ => ?_, fun hs => by simp at hs⟩
    rcases hA (Or.inl rfl) with h1 | h1
    · exact Or.inl (NoClaimQ.append _ h1)
    · exact Or.inr (ElectOut.append _ h1)
  · -- exitWait
    simp only [Option.some.injEq] at hn
    subst hn
    refine ⟨fun _ => ?_, fun hs => by simp at hs⟩
    rcases hA (Or.inr (Or.inl rfl)) with h1 | h1
    · exact Or.inl (NoClaimQ.append _ h1)
    · exact Or.inr (ElectOut.append _ h1)
  · -- exit: no further step
    simp at hn

/-- The scheduler's run facts at its state `d` after the events `es`. -/
structure Run (L : Launch) (g : Nat) (d : D) (es : List Event) : Prop where
  ackGate : GateRel (ackBar L g) (clcIssuesTo (clcResp L g)) d.ackView es
  respGate : GateRel (clcResp L g) (arrivesOn (clcResp L g)) d.respView es
  lead : LeadRel L g d es
  stop : StopRel L g d es
  ack : AckRel L g d es
  arr : ArrRel L g d es
  exit : ExitRel L g d es
  exitQ : ExitQ L g d es

/-- The scheduler's run facts along a thread's run. The prologue is quiet, and the other roles are
not constrained. -/
@[expose]
def SchedInv (L : Launch) (g : Nat) : ThreadD → List Event → Prop
  | .inl _, es => Quiet es
  | .inr (.sched s), es => Run L g s es
  | _, _ => True

theorem sched_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d')) :
    GateStep (ackBar L g) (clcIssuesTo (clcResp L g)) d.ackView e d'.ackView ∧
      GateStep (clcResp L g) (arrivesOn (clcResp L g)) d.respView e d'.respView := by
  have hW : ∀ m, d.site ≠ .ackWait → d.site ≠ .clcWait → okPoll m e = false := fun m h1 h2 =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form h
      rcases wait_site hpre hi hat hc hf hk with ⟨hs, -⟩ | ⟨hs, -⟩ <;> contradiction
  have hA : d.site ≠ .arriveTx → arrivesOn (clcResp L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨tx, c, rel, sc, hk⟩ := arrivesOn_form h
      rcases arrive_site hpre hg hat hc hf hk with ⟨hs, -⟩ | ⟨-, hm⟩
      · contradiction
      · have := congrArg Loc.addr hm
        simp [clcResp, leadAck, Bar.loc, Bar.off] at this
  have hI : ∀ m, d.site ≠ .tryCancel → clcIssuesTo m e = false := fun m h1 =>
    Bool.eq_false_iff.mpr fun h => h1 (by
      unfold clcIssuesTo at h
      split at h
      · exact clcIssue_site hat hc hf ‹_›
      · cases h)
  have hA' := hA
  have hI' := hI (clcResp L g)
  obtain ⟨site, ap, cp, r, x⟩ := d
  have hap : ap < 2 := hi.ap
  have hcp : cp < 2 := hi.cp
  cases site
  case ackWait =>
    obtain ⟨ok, acq, sc, rfl⟩ := ackWait_event hpre hi rfl hat hc hf
    simp only [next] at hn
    cases ok <;> simp only [Option.some.injEq, ↓reduceIte, Bool.false_eq_true] at hn <;>
      subst hn <;> simp [GateStep, D.ackView, D.respView, clcIssuesTo, arrivesOn,
        sourceArrive, okPoll, sourceWaitSuccess, ackBar, clcResp, Bar.loc, Bar.off]
    omega
  case clcWait =>
    obtain ⟨ok, acq, sc, rfl⟩ := clcWait_event hpre hi rfl hat hc hf
    simp only [next] at hn
    cases ok <;> simp only [Option.some.injEq, ↓reduceIte, Bool.false_eq_true] at hn <;>
      subst hn <;> simp [GateStep, D.ackView, D.respView, clcIssuesTo, arrivesOn,
        sourceArrive, okPoll, sourceWaitSuccess, ackBar, clcResp, respBar, Bar.loc, Bar.off]
    omega
  all_goals have hok1 := hW (ackBar L g) (by simp) (by simp)
  all_goals have hok2 := hW (clcResp L g) (by simp) (by simp)
  all_goals clear hW hA hI hat hc hf
  all_goals dsimp only at hA' hI'
  all_goals simp only [ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false, forall_const,
    IsEmpty.forall_iff] at hA' hI'
  all_goals simp only [next, loopHead] at hn
  clc_sweep hn
  all_goals (simp only [GateStep, D.ackView, D.respView, hok1, hok2]; split_ifs <;> simp_all)

set_option maxRecDepth 100000 in
/-- One step of the leader's requests and response arrivals. -/
theorem lead_step (hpre : Pre P L mem0) (hg : g < L.threads) {d d' : D} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState} {pre : List Event}
    (hat : AtD L g d t) (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d'))
    (hq : LeadRel L g d pre) : LeadRel L g d' (pre ++ [e]) := by
  unfold LeadRel at hq ⊢
  intro hl
  have hq' := hq hl
  have hI : d.site ≠ .tryCancel → clcIssuesTo (clcResp L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => h1 (by
      unfold clcIssuesTo at h
      split at h
      · exact clcIssue_site hat hc hf ‹_›
      · cases h)
  have hA : d.site ≠ .arriveTx → arrivesOn (clcResp L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨tx, c, rel, sc, hk⟩ := arrivesOn_form h
      rcases arrive_site hpre hg hat hc hf hk with ⟨hs, -⟩ | ⟨-, hm⟩
      · exact h1 hs
      · have := congrArg Loc.addr hm
        simp [clcResp, leadAck, Bar.loc, Bar.off] at this
  simp only [arrivals, List.countP_append, List.countP_singleton] at hq' ⊢
  obtain ⟨site, ap, cp, resp, x⟩ := d
  cases site
  case tryCancel =>
    simp only [next, Option.some.injEq] at hn
    subst hn
    obtain ⟨he, -⟩ := tryCancel_event hpre rfl hat hc hf
    have hcl : clcIssuesTo (clcResp L g) e = true := by
      simp [clcIssuesTo, he, respBar, clcResp]
    have hna : arrivesOn (clcResp L g) e = false := by
      simp [arrivesOn, he, sourceArrive]
    simp only [hcl, hna, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, reduceCtorEq] at hq' ⊢
    omega
  case arriveTx =>
    simp only [next, Option.some.injEq] at hn
    subst hn
    obtain ⟨tx, c, rel, sc, he⟩ := arriveTx_event hpre rfl hat hc hf
    have hna : clcIssuesTo (clcResp L g) e = false := by simp [clcIssuesTo, he]
    have hyes : arrivesOn (clcResp L g) e = true := by
      rw [arrivesOn_arrive he]
      simp [respBar, clcResp]
    simp only [hna, hyes, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, reduceCtorEq] at hq' ⊢
    omega
  all_goals have h1 := hI (by simp)
  all_goals have h2 := hA (by simp)
  all_goals clear hI hA
  all_goals simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hq' ⊢
  all_goals try simp only [next, loopHead, hl, ↓reduceIte] at hn
  clc_sweep hn
  all_goals simp_all

theorem stop_step (hpre : Pre P L mem0) {d d' : D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} {pre : List Event} (hi : Inv d) (hat : AtD L g d t)
    (hc : kernel.code[Ref.refPcs.schedPc d.site]? = some ins)
    (hf : Fires (Ref.refPcs.schedPc d.site) (eventTmpl Prod L g t ins.op) e o)
    (hn : next L g d e = some (some d'))
    (hq : StopRel L g d pre) : StopRel L g d' (pre ++ [e]) := by
  have hW : d.site ≠ .clcWait → okPoll (clcResp L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => by
      obtain ⟨p, acq, sc, hk⟩ := okPoll_wait_form h
      rcases wait_site hpre hi hat hc hf hk with ⟨-, hm, -⟩ | ⟨hs, -⟩
      · have := congrArg Loc.addr hm
        simp [clcResp, ackBar, Bar.loc, Bar.off] at this
      · exact h1 hs
  have hI : d.site ≠ .tryCancel → clcIssuesTo (clcResp L g) e = false := fun h1 =>
    Bool.eq_false_iff.mpr fun h => h1 (by
      unfold clcIssuesTo at h
      split at h
      · exact clcIssue_site hat hc hf ‹_›
      · cases h)
  have hWk : d.site ≠ .clcWait → ∀ pc p acq sc, e ≠ ⟨pc, .wait (clcResp L g) p true acq sc⟩ :=
    fun h1 pc p acq sc he => by
      have := hW h1
      rw [okPoll_wait he] at this
      simp at this
  have hold : d.site ≠ .clcLoad → ∀ pc p acq sc,
      pre.getLast? ≠ some ⟨pc, .wait (clcResp L g) p true acq sc⟩ :=
    fun h1 pc p acq sc hl => h1 (hq.2.1 pc p acq sc hl)
  obtain ⟨hc1, hc2⟩ := counts_snoc (L := L) (g := g) pre e
  have hI0 := hq.1
  obtain ⟨site, ap, cp, resp, x⟩ := d
  cases site
  case clcWait =>
    obtain ⟨ok, acq, sc, rfl⟩ := clcWait_event hpre hi rfl hat hc hf
    have hok := okPoll_wait (m := clcResp L g)
      (rfl : (⟨Ref.refPcs.schedPc .clcWait, .wait (respBar L g) cp ok acq sc⟩ : Event) = _)
    have hiss := hI (by simp)
    simp only [next] at hn
    cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hn <;> subst hn
    · refine hq.step ?_ (fun _ _ _ _ h => by cases h) (fun _ _ _ _ hl =>
      absurd hl (hold (by simp) _ _ _ _))
        id
      simp only [hok, hiss, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2
      rw [hc1, hc2]
      exact hI0
    · refine hq.step ?_ (fun _ _ _ _ _ => rfl)
        (fun _ _ _ _ hl => absurd hl (hold (by simp) _ _ _ _)) (fun _ => trivial)
      simp only [hok, hiss, Bool.true_and, decide_true, ↓reduceIte, Bool.false_eq_true,
        Nat.add_zero] at hc1 hc2
      rw [hc1, hc2]
      simp [D.pending] at hI0 ⊢
      omega
  case clcLoad =>
    obtain ⟨bs, -, rfl, -⟩ := clcLoad_event hpre rfl hat hc hf
    simp only [next, Option.map_eq_some_iff, Option.some.injEq] at hn
    obtain ⟨rr, hrr, rfl⟩ := hn
    refine hq.step ?_ (fun _ _ _ _ h => by cases h) ?_ (fun _ => trivial)
    · have h1 := hI (by simp)
      have h2 := hW (by simp)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2
      rw [hc1, hc2]
      exact hI0
    · intro _ _ _ _ _ hL
      exact ⟨Ref.refPcs.schedPc .clcLoad,
        { loc := respLoc L g, size := 16, acquire := true, scope := .cta }, bs, rr,
        by simp, rfl, rfl, hrr, hL rr rfl⟩
  case tryCancel =>
    simp only [next, Option.some.injEq] at hn
    subst hn
    have h2 := hW (by simp)
    refine hq.step ?_ (fun _ _ _ _ h => absurd h (hWk (by simp) _ _ _ _))
      (fun _ _ _ _ hl => absurd hl (hold (by simp) _ _ _ _)) (fun _ => trivial)
    rw [hc1, hc2]
    simp only [h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    simp [D.pending] at hI0 ⊢
    split <;> omega
  case clcFirst =>
    simp only [next] at hn
    split at hn
    · rename_i q r hk
      simp only [Option.some.injEq] at hn
      subst hn
      have hrr : ∀ r0, resp = .clc r0 → r = r0 := fun r0 hr0 =>
        clcFirst_resp_eq rfl hr0 hat hc hf hk
      have h1 := hI (by simp)
      have h2 := hW (by simp)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2
      refine hq.step (by rw [hc1, hc2]; exact hI0) (fun _ _ _ _ h =>
        absurd h (hWk (by simp) _ _ _ _))
        (fun _ _ _ _ hl => absurd hl (hold (by simp) _ _ _ _)) ?_
      intro hL rr' hr'
      simp only at hr'
      rw [← hrr rr' hr']
      exact hL
    · cases hn
  all_goals have h1 := hI (by simp)
  all_goals have h2 := hW (by simp)
  all_goals have h3 := hWk (by simp)
  all_goals have h4 := hold (by simp)
  all_goals clear hW hI hWk hold hat hc hf
  all_goals simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc1 hc2
  all_goals simp only [next, loopHead] at hn
  clc_sweep hn
  all_goals refine hq.step ?_ (fun _ _ _ _ h => absurd h (h3 _ _ _ _))
                (fun _ _ _ _ hl => absurd hl (h4 _ _ _ _)) ?_
  all_goals first
    | (rw [hc1, hc2]; simp [D.pending] at hI0 ⊢; omega)
    | simp_all [D.Live]

/-- Along a thread's run, its scheduler's run facts satisfy `SchedInv`. -/
theorem schedInv (hpre : Pre P L mem0) (hg : g < L.threads) {es : List Event}
    (htr : (code L g).toMachine.Trace (some (code L g).init) es) :
    ∀ j d, (code L g).toMachine.after (some (code L g).init) (es.take j) = some (some d) →
      SchedInv L g d (es.take j) := by
  refine SiteMachine.run_inv (sound hpre hg) htr (SchedInv L g) quiet_nil ?_ (.inl rfl)
  intro d d' pre e t ins o hq hat hinv hc hf hn
  rcases d with p | (l | m | sd | cs)
  · have hq' := hq.snoc (Prologue.fires_quiet hc hf)
    change Prologue.next L g p e = some (some d') at hn
    rcases d' with p' | (l' | m' | sd' | cs')
    · exact hq'
    all_goals try trivial
    obtain rfl := Prologue.next_sched hn
    have hA := hq' (ackBar L g)
    have hR := hq' (clcResp L g)
    have hnone : ∀ (j pc p : Nat) (acq : Bool) (sc : MbarScope),
        (pre ++ [e])[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ → False := by
      intro j pc p acq sc hj
      have hmem := List.mem_of_getElem? hj
      have : 0 < okPolls (clcResp L g) (pre ++ [e]) :=
        List.countP_pos_iff.mpr ⟨_, hmem, by simp [okPoll, sourceWaitSuccess]⟩
      omega
    refine ⟨GateRel.start hR.2.2.2.2 hA.1 (by simp [D.ackView, Prologue.schedStart])
        (by simp [D.ackView, Prologue.schedStart]),
      GateRel.start hR.2.1 hR.1 rfl (by simp [D.respView, Prologue.schedStart]),
      fun _ => by simp [Prologue.schedStart, hR.2.1, hR.2.2.2.2],
      ⟨(by rw [hR.2.2.2.2, hR.1]; omega), fun pc p acq sc hl => ?_,
        fun j pc p acq sc _ hj => (hnone j pc p acq sc hj).elim⟩,
      ⟨fun h => by simp [Prologue.schedStart] at h,
        fun _ => by rw [hA.1, hR.1]; simp [D.reqOpen, Prologue.schedStart]⟩,
      by unfold ArrRel; rw [hR.2.1, hR.1]; simp [Prologue.schedStart],
      ⟨fun _ => hR.1, fun h => by simp [Prologue.schedStart] at h,
        fun h => by simp [Prologue.schedStart] at h, fun h => by simp [Prologue.schedStart] at h,
        fun h => by simp [Prologue.schedStart] at h⟩,
      by simp [ExitQ, Prologue.schedStart]⟩
    rw [List.getLast?_eq_getElem?] at hl
    exact (hnone _ pc p acq sc hl).elim
  · obtain ⟨l', -, rfl⟩ := next_of_loader hn; trivial
  · obtain ⟨m', -, rfl⟩ := next_of_mma hn; trivial
  · obtain ⟨s', hs, rfl⟩ := next_of_sched hn
    have hq : Run L g sd pre := hq
    obtain ⟨h1, h2⟩ := sched_step hpre hg hinv.1 hat hc hf hs
    exact (⟨GateRel.step hq.ackGate h1, GateRel.step hq.respGate h2,
      lead_step hpre hg hat hc hf hs hq.lead, stop_step hpre hinv.1 hat hc hf hs hq.stop,
      ack_step hpre hinv.1 hat hc hf hs hq.ack, arr_step hpre hg hinv.1 hat hc hf hs hq.arr,
      exit_step hpre hinv.1 hat hc hf hs hq.exit, exitQ_step hq.exitQ hs⟩ : Run L g s' _)
  · obtain ⟨c', -, rfl⟩ := next_of_cons hn; trivial

/-- The scheduler's run facts at a state of its run. -/
theorem run_of {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {s : D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.sched s)))) : Run L g s ((X.tr g).take k) :=
  schedInv hpre hg (V5.Frame.trace (fun _ => sound hpre) hX hg) k _ hσ

/-- The scheduler's run facts at the end of its trace. -/
theorem run_end {X : Execution} (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {s : D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.sched s)))) : Run L g s (X.tr g) := by
  have h := run_of hpre hX hg (k := (X.tr g).length) (by rw [List.take_length]; exact hσ)
  rwa [List.take_length] at h

/-- The scheduler's state and site at one of its events. -/
private theorem at_event {X : Execution} (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads) {k : Nat} {e : Event}
    (he : X.get (g, k) = some e) {s : D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.sched s)))) :
    ∃ t ins o, Inv s ∧ AtD L g s t ∧ kernel.code[Ref.refPcs.schedPc s.site]? = some ins ∧
      Fires (Ref.refPcs.schedPc s.site) (eventTmpl Prod L g t ins.op) e o ∧
      Run L g s ((X.tr g).take k) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  exact ⟨t, ins, o, hinv.1, hat, hc, hfire, run_of hpre hX hg hσ⟩
end Scheduler

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
/-- The leader's acknowledgement poll uses the parity after its successful polls. -/
theorem Scheduler.ack_poll_parity (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {s : Scheduler.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.sched s))))
    {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hk : e.kind = .wait (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) p ok acq sc) :
    p % 2 = (okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) ((X.tr g).take k) + 1) % 2 := by
  obtain ⟨t, ins, o, hi, hat, hc, hf, hr⟩ := Scheduler.at_event hpre hX hg he hσ
  have h := hr.ackGate
  rcases Scheduler.wait_site hpre hi hat hc hf hk with ⟨hs, -, rfl⟩ | ⟨-, hm, -⟩
  · have := h.2 (by simp [Scheduler.D.ackView, hs])
    simp only [Scheduler.D.ackView, hs, reduceCtorEq, ↓reduceIte, Scheduler.ackBar] at this
    have := hi.ap
    omega
  · have := congrArg Loc.addr hm
    simp [Scheduler.respBar, Bar.loc, Bar.off] at this

/-- A response arrival follows the scheduler's observation of every earlier response. -/
theorem Scheduler.response_budget (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {s : Scheduler.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.sched s))))
    {tx n : Nat} {rel : Bool} {sc : MbarScope}
    (hk : e.kind = .arrive (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) tx n rel sc) :
    arrivals (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) ≤
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) := by
  obtain ⟨t, ins, o, hi, hat, hc, hf, hr⟩ := Scheduler.at_event hpre hX hg he hσ
  rcases Scheduler.arrive_site hpre hg hat hc hf hk with ⟨hs, -⟩ | ⟨-, hm⟩
  · have := hr.respGate.1
    simp only [Scheduler.D.respView, hs, reduceCtorEq, ↓reduceIte] at this
    exact this
  · have := congrArg Loc.addr hm
    simp [Scheduler.leadAck, Bar.loc, Bar.off] at this

/-- A request follows more successful acknowledgement polls than earlier requests. -/
theorem Scheduler.cancel_budget (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {s : Scheduler.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.sched s))))
    {sp : Clc.Spec} {tg : List Nat} (hk : e.kind = .clcIssue sp tg)
    (hm : sp.mbar = Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) :
    ((X.tr g).take k).countP (clcIssuesTo sp.mbar) + 1 ≤
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) ((X.tr g).take k) := by
  obtain ⟨t, ins, o, hi, hat, hc, hf, hr⟩ := Scheduler.at_event hpre hX hg he hσ
  have h := hr.ackGate
  have hs := Scheduler.clcIssue_site hat hc hf hk
  rw [hm]
  exact GateRel.budget h (by simp [Scheduler.D.ackView, hs]) rfl

/-- A leader scheduler at its acknowledgement poll has polled its acknowledgement barrier as often
as
its response barrier: each earlier request was answered by one successful response poll and one
acknowledgement poll. -/
theorem Scheduler.sched_ack_count (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {s : Scheduler.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.sched s))))
    (hs : s.site = .ackWait) :
    okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) (X.tr g) =
      okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  obtain ⟨hL, hR⟩ := (Scheduler.run_end hpre hX hg hσ).ack
  have h2 := hR (hL (Or.inl hs))
  rw [h2]
  simp [D.reqOpen, hs]

/-- At a scheduler's response wait it has arrived on its CTA's response barrier once more than it
has
polled that barrier successfully (`sched_arrive_clc`). -/
theorem Scheduler.sched_arrive (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {s : Scheduler.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.sched s)))) (hs : s.site = .clcWait) :
    arrivals (clcResp L g) (X.tr g) = okPolls (clcResp L g) (X.tr g) + 1 := by
  have h2 := (Scheduler.run_end hpre hX hg hσ).arr
  unfold Scheduler.ArrRel at h2
  rw [h2, hs]
  simp

/-- At a request, the scheduler has requested at most once per observed response, and each of
its earlier successful response polls was followed by a read of a response that claims a CTA. -/
theorem Scheduler.sched_issue (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {k : Nat} {e : Event} (he : X.get (g, k) = some e) {s : Scheduler.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.sched s))))
    {sp : Clc.Spec} {tg : List Nat} (hk : e.kind = .clcIssue sp tg) :
    ((X.tr g).take k).countP (clcIssuesTo (clcResp L g)) ≤ okPolls (clcResp L g) ((X.tr g).take k) ∧
    ∀ j pc p acq sc, j < k → X.get (g, j) = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ →
      ∃ pcr, ∃ src : Acc, ∃ bs rr, X.get (g, j + 1) = some ⟨pcr, .rd src bs⟩ ∧
        src.loc = respLoc L g ∧ src.size = 16 ∧ responseOf bs = some rr ∧
        Loader.claims rr := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hs := Scheduler.clcIssue_site hat hc hfire hk
  have h := (Scheduler.run_of hpre hX hg hσ).stop
  have hk' : k ≤ (X.tr g).length := (List.getElem?_eq_some_iff.mp he).1.le
  refine ⟨by simpa [Scheduler.D.pending, hs] using h.1, fun j pc p acq sc hj hw => ?_⟩
  have hw' : ((X.tr g).take k)[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ := by
    rw [List.getElem?_take_of_lt hj]; exact hw
  have hj1 : j + 1 < k := by
    by_contra hn
    have hl : ((X.tr g).take k).getLast? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ := by
      rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left hk',
        show k - 1 = j by omega]
      exact hw'
    have := h.2.1 _ _ _ _ hl
    rw [hs] at this
    cases this
  obtain ⟨pcr, src, bs, rr, hr, h1, h2, h3, h4⟩ :=
    h.2.2 j pc p acq sc (by simp only [List.length_take, Nat.min_eq_left hk']; omega) hw'
      (by simp [Scheduler.D.Live, hs])
  rw [List.getElem?_take_of_lt hj1] at hr
  exact ⟨pcr, src, bs, rr, hr, h1, h2, h3, h4⟩

/-- **The scheduler's exit holds the response that claims no CTA.** A scheduler in its exit stage
that has polled successfully holds, after its last successful response poll, a read of a response
that claims no CTA. -/
theorem Scheduler.sched_exit (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {s : Scheduler.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.sched s))))
    (hs : s.site = .exitArrive ∨ s.site = .exitWait ∨ s.site = .exit)
    (hk : 0 < okPolls (clcResp L g) (X.tr g)) :
    ∃ j pc p acq sc pcr, ∃ src : Acc, ∃ bs rr,
      okPolls (clcResp L g) ((X.tr g).take j) + 1 = okPolls (clcResp L g) (X.tr g) ∧
      (X.tr g)[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ ∧
      (X.tr g)[j + 1]? = some ⟨pcr, .rd src bs⟩ ∧
      src.loc = respLoc L g ∧ src.size = 16 ∧ responseOf bs = some rr ∧ ¬ Loader.claims rr :=
        by
  obtain ⟨-, -, -, -, h5⟩ := (Scheduler.run_end hpre hX hg hσ).exit
  rcases h5 hs with h0 | ⟨rr, hH, hx, hn⟩
  · omega
  · obtain ⟨j, pc, p, acq, sc, pcr, src, bs, h1, h2', h3, h4, h5', h6⟩ := hH
    refine ⟨j, pc, p, acq, sc, pcr, src, bs, rr, h1, h2', h3, h4, h5', h6, ?_⟩
    have hf : Scheduler.firstX rr = Loader.none32 := hx.symm.trans hn
    unfold Scheduler.firstX at hf
    exact fun hc => hc hf

/-- **A scheduler at its response wait has read no non-claiming response after a successful
response poll**: a read of a response after a successful poll claims a CTA while the scheduler waits
for its next response (`StopRel`, the scheduler being live there). -/
theorem Scheduler.sched_fail_wait (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {s : Scheduler.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.sched s))))
    (hs : s.site = .clcWait) :
    ∀ j pc p acq sc pcr src bs rr, (X.tr g)[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ →
      (X.tr g)[j + 1]? = some ⟨pcr, .rd src bs⟩ → src.loc = respLoc L g → src.size = 16 →
      responseOf bs = some rr → Loader.claims rr := by
  intro j pc p acq sc pcr src bs rr ha hb _ _ hr
  obtain ⟨pcr', src', bs', rr', hb', -, -, hr', hc⟩ := (Scheduler.run_end hpre hX hg hσ).stop.2.2 j
    pc p acq sc (List.getElem?_eq_some_iff.mp hb).1 ha (by simp [Scheduler.D.Live, hs])
  rw [hb] at hb'
  simp only [Option.some.injEq, Event.mk.injEq, Kind.rd.injEq] at hb'
  obtain ⟨-, -, rfl⟩ := hb'
  rw [hr] at hr'
  cases hr'
  exact hc
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ReaderExit -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
namespace Scheduler
theorem okPolls_take_mono {L : Launch} {g : Nat} (es : List Event) {j k : Nat} (h : j ≤ k) :
    okPolls (clcResp L g) (es.take j) ≤ okPolls (clcResp L g) (es.take k) := by
  induction k, h using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih =>
    refine le_trans ih ?_
    unfold okPolls
    rw [List.take_add_one, List.countP_append]
    exact Nat.le_add_right _ _

theorem okPolls_take_succ_of {L : Launch} {g : Nat} {es : List Event} {j pc p : Nat} {acq : Bool}
    {sc : MbarScope} (hj : es[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩) :
    okPolls (clcResp L g) (es.take (j + 1)) = okPolls (clcResp L g) (es.take j) + 1 := by
  unfold okPolls
  rw [List.take_add_one, List.countP_append, hj]
  simp [okPoll, sourceWaitSuccess]

/-- Two successful polls both followed by the count of all the successful polls are one poll. -/
theorem okPolls_last_eq {L : Launch} {g : Nat} {es : List Event} {j k pc p pc' p' : Nat}
    {acq acq' : Bool} {sc sc' : MbarScope}
    (hj : es[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩)
    (hk : es[k]? = some ⟨pc', .wait (clcResp L g) p' true acq' sc'⟩)
    (hjT : okPolls (clcResp L g) (es.take j) + 1 = okPolls (clcResp L g) es)
    (hkT : okPolls (clcResp L g) (es.take k) + 1 = okPolls (clcResp L g) es) : j = k := by
  rcases Nat.lt_trichotomy j k with h | h | h
  · exfalso
    have h1 := okPolls_take_succ_of (L := L) (g := g) hj
    have h2 := okPolls_take_mono (L := L) (g := g) es (show j + 1 ≤ k from h)
    omega
  · exact h
  · exfalso
    have h1 := okPolls_take_succ_of (L := L) (g := g) hk
    have h2 := okPolls_take_mono (L := L) (g := g) es (show k + 1 ≤ j from h)
    omega

/-- The read of a non-claiming response after the last successful poll is the response the held
read gives: the two reads are the same event, so their responses agree. -/
theorem heldRead_eq_of_fail {L : Launch} {g : Nat} {es : List Event} {rr rr' : ClcResponse}
    (hH : HeldRead L g es rr') {j pc p acq sc pcr src bs} (hj : es[j]? =
      some ⟨pc, .wait (clcResp L g) p true acq sc⟩)
    (hr : es[j + 1]? = some ⟨pcr, .rd src bs⟩)
    (hT : okPolls (clcResp L g) (es.take j) + 1 = okPolls (clcResp L g) es)
    (hbs : responseOf bs = some rr) : rr' = rr := by
  unfold HeldRead at hH
  obtain ⟨j', pc', p', acq', sc', pcr', src', bs', hT', hj', hr', -, -, hrr'⟩ := hH
  have hjj := okPolls_last_eq (L := L) (g := g) hj hj' hT hT'
  subst hjj
  rw [hr] at hr'
  have h2 := Option.some.inj hr'
  simp only [Event.mk.injEq, Kind.rd.injEq] at h2
  obtain ⟨-, rfl, rfl⟩ := h2
  exact Option.some.inj (hrr'.symm.trans hbs)

theorem getElem?_snoc_split {es : List Event} {e : Event} {j : Nat} {a b : Event}
    (ha : (es ++ [e])[j]? = some a) (hb : (es ++ [e])[j + 1]? = some b) :
    (j + 1 < es.length ∧ es[j]? = some a ∧ es[j + 1]? = some b) ∨
      (j + 1 = es.length ∧ es[j]? = some a ∧ e = b) := by
  rcases Nat.lt_or_ge (j + 1) es.length with h | h
  · left
    refine ⟨h, ?_, ?_⟩
    · rw [List.getElem?_append_left (by omega)] at ha
      exact ha
    · rw [List.getElem?_append_left h] at hb
      exact hb
  · right
    have hlt := (List.getElem?_eq_some_iff.mp hb).1
    simp only [List.length_append, List.length_singleton] at hlt
    have hj : j + 1 = es.length := by omega
    refine ⟨hj, ?_, ?_⟩
    · rw [List.getElem?_append_left (by omega)] at ha
      exact ha
    · rw [hj] at hb
      simpa using hb

theorem getLast?_of_getElem?_last {es : List Event} {j : Nat} {a : Event}
    (hlen : j + 1 = es.length) (h : es[j]? = some a) : es.getLast? = some a := by
  rw [List.getLast?_eq_getElem?, show es.length - 1 = j by omega]
  exact h

/-- The last event of `pre ++ [e]` is not a successful poll when `e` is not one. -/
theorem last_not_success {L : Launch} {g : Nat} {e : Event} {pre : List Event}
    (hw : okPoll (clcResp L g) e = false) :
    ∀ pc p acq sc, (pre ++ [e]).getLast? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ → False :=
      by
  intro pc p acq sc hl
  have he : (pre ++ [e]).getLast? = some e := by simp
  rw [he] at hl
  have hpe := Option.some.inj hl
  subst hpe
  simp [okPoll, sourceWaitSuccess] at hw
end Scheduler

/-- A read of a non-claiming response right after a successful response poll is after the last
such poll, and at a state where `nc` holds; the last event is a successful response poll only where
`ld` holds. -/
@[expose]
def FailRel (L : Launch) (g : Nat) (nc ld : Prop) (es : List Event) : Prop :=
  (∀ j pc p acq sc pcr src bs rr, es[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ →
    es[j + 1]? = some ⟨pcr, .rd src bs⟩ → src.loc = respLoc L g → src.size = 16 →
    responseOf bs = some rr → ¬ Loader.claims rr →
    okPolls (clcResp L g) (es.take j) + 1 = okPolls (clcResp L g) es ∧ nc) ∧
  (∀ pc p acq sc, es.getLast? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ → ld)

/-- The last event is a successful response poll. -/
@[expose]
def LastPoll (L : Launch) (g : Nat) (es : List Event) : Prop :=
  ∃ pc p acq sc, es.getLast? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩

variable {L : Launch} {g : Nat}
/-- A step off the poll and the read: the old non-claiming reads carry `nc` to `nc'` (given their
data), and the last event is no poll. -/
theorem FailRel.step_dep {nc ld nc' : Prop} (ld' : Prop) {pre : List Event} {e : Event}
    (h : FailRel L g nc ld pre) (hld : ¬ ld) (hw : okPoll (clcResp L g) e = false)
    (hnc : ∀ j pc p acq sc pcr src bs rr, pre[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ →
      pre[j + 1]? = some ⟨pcr, .rd src bs⟩ → src.loc = respLoc L g → src.size = 16 →
      responseOf bs = some rr → ¬ Loader.claims rr → nc → nc') :
    FailRel L g nc' ld' (pre ++ [e]) := by
  have hcnt := (Scheduler.counts_snoc (L := L) (g := g) pre e).2
  rw [hw] at hcnt
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
  refine ⟨fun j pc p acq sc pcr src bs rr ha hb hl hs hr hc => ?_,
    fun pc p acq sc hl => (Scheduler.last_not_success hw pc p acq sc hl).elim⟩
  rcases Scheduler.getElem?_snoc_split ha hb with ⟨hlt, ha', hb'⟩ | ⟨hlen, ha', -⟩
  · obtain ⟨hT, hn⟩ := h.1 j pc p acq sc pcr src bs rr ha' hb' hl hs hr hc
    refine ⟨?_, hnc j pc p acq sc pcr src bs rr ha' hb' hl hs hr hc hn⟩
    rw [hcnt, List.take_append_of_le_length (by omega)]
    exact hT
  · exact absurd (h.2 _ _ _ _ (Scheduler.getLast?_of_getElem?_last hlen ha')) hld

theorem FailRel.step {nc ld nc' : Prop} (ld' : Prop) {pre : List Event} {e : Event}
    (h : FailRel L g nc ld pre) (hld : ¬ ld) (hw : okPoll (clcResp L g) e = false)
    (hnc : nc → nc') : FailRel L g nc' ld' (pre ++ [e]) :=
  h.step_dep ld' hld hw fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn => hnc hn

/-- A successful response poll when no read of a non-claiming response has happened. -/
theorem FailRel.poll {nc ld nc' ld' : Prop} {pre : List Event} {pc p : Nat} {acq : Bool}
    {sc : MbarScope} (h : FailRel L g nc ld pre) (hn : ¬ nc) (hld' : ld') :
    FailRel L g nc' ld' (pre ++ [⟨pc, .wait (clcResp L g) p true acq sc⟩]) := by
  refine ⟨fun j pc' p' acq' sc' pcr src bs rr ha hb hl hs hr hc => ?_,
    fun _ _ _ _ _ => hld'⟩
  rcases Scheduler.getElem?_snoc_split ha hb with ⟨hlt, ha', hb'⟩ | ⟨hlen, ha', hb'⟩
  · exact (hn (h.1 j pc' p' acq' sc' pcr src bs rr ha' hb' hl hs hr hc).2).elim
  · simp at hb'

/-- A read of the response buffer, right after the last successful response poll. -/
theorem FailRel.read {nc ld nc' ld' : Prop} {pre : List Event} {epc : Nat} {a : Acc}
    {bs : List (Option Byte)} (h : FailRel L g nc ld pre) (hnc : nc → nc') (hn' : nc') :
    FailRel L g nc' ld' (pre ++ [⟨epc, .rd a bs⟩]) := by
  have hread : okPoll (clcResp L g) (⟨epc, .rd a bs⟩ : Event) = false := by
    simp [okPoll, sourceWaitSuccess]
  have hcnt := (Scheduler.counts_snoc (L := L) (g := g) pre ⟨epc, .rd a bs⟩).2
  rw [hread] at hcnt
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt
  refine ⟨fun j pc p acq sc pcr src bs' rr ha hb hl' hs hr hc => ?_,
    fun pc p acq sc hl' => (Scheduler.last_not_success hread pc p acq sc hl').elim⟩
  rcases Scheduler.getElem?_snoc_split ha hb with ⟨hlt, ha', hb'⟩ | ⟨hlen, ha', -⟩
  · obtain ⟨hT, hn⟩ := h.1 j pc p acq sc pcr src bs' rr ha' hb' hl' hs hr hc
    refine ⟨?_, hnc hn⟩
    rw [hcnt, List.take_append_of_le_length (by omega)]
    exact hT
  · refine ⟨?_, hn'⟩
    rw [hcnt, List.take_append_of_le_length (by omega)]
    have h1 := Scheduler.okPolls_take_succ_of (L := L) (g := g) ha'
    rw [List.take_of_length_le (by omega)] at h1
    omega

/-- Before any successful response poll no read follows one. -/
theorem FailRel.of_quiet {nc ld : Prop} {es : List Event} (h : okPolls (clcResp L g) es = 0) :
    FailRel L g nc ld es := by
  have hnone : ∀ (j pc p : Nat) (acq : Bool) (sc : MbarScope),
      es[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩ → False := by
    intro j pc p acq sc hj
    have hmem := List.mem_of_getElem? hj
    have : 0 < okPolls (clcResp L g) es :=
      List.countP_pos_iff.mpr ⟨_, hmem, by simp [okPoll, sourceWaitSuccess]⟩
    omega
  refine ⟨fun j pc p acq sc pcr src bs rr ha _ _ _ _ _ => (hnone j pc p acq sc ha).elim, ?_⟩
  intro pc p acq sc hl
  rw [List.getLast?_eq_getElem?] at hl
  exact (hnone _ pc p acq sc hl).elim

/-- The read after the last successful response poll holds the response it names. -/
theorem heldRead_of_read {pre : List Event} {pc p : Nat} {acq : Bool} {sc : MbarScope} {epc : Nat}
    {a : Acc} {bs : List (Option Byte)} {rr : ClcResponse}
    (hl : pre.getLast? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩) (ha : a.loc = respLoc L g)
    (hs : a.size = 16) (hrr : responseOf bs = some rr) :
    Scheduler.HeldRead L g (pre ++ [⟨epc, .rd a bs⟩]) rr := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  have hwok : okPoll (clcResp L g) ⟨pc, .wait (clcResp L g) p true acq sc⟩ = true := by
    simp [okPoll, sourceWaitSuccess]
  have hread : okPoll (clcResp L g) (⟨epc, .rd a bs⟩ : Event) = false := by
    simp [okPoll, sourceWaitSuccess]
  refine ⟨ys.length, pc, p, acq, sc, epc, a, bs, ?_, ?_, ?_, ha, hs, hrr⟩
  · have htake : (ys ++ [(⟨pc, .wait (clcResp L g) p true acq sc⟩ : Event)] ++
        [(⟨epc, .rd a bs⟩ : Event)]).take ys.length = ys := by simp
    have hcnt2 := (Scheduler.counts_snoc (L := L) (g := g)
      (ys ++ [(⟨pc, .wait (clcResp L g) p true acq sc⟩ : Event)]) ⟨epc, .rd a bs⟩).2
    rw [hread] at hcnt2
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcnt2
    rw [htake, hcnt2]
    have hcnt3 := (Scheduler.counts_snoc (L := L) (g := g) ys
      (⟨pc, .wait (clcResp L g) p true acq sc⟩ : Event)).2
    rw [hwok] at hcnt3
    simp only [↓reduceIte] at hcnt3
    rw [hcnt3]
  · simp
  · simp

/-- A non-claiming read that is after the last poll names the held response, when a held read
exists. -/
theorem heldRead_nc {es : List Event} {rr0 rr : ClcResponse} (hH : Scheduler.HeldRead L g es rr0)
    {j pc p acq sc pcr src bs}
    (hj : es[j]? = some ⟨pc, .wait (clcResp L g) p true acq sc⟩)
    (hr : es[j + 1]? = some ⟨pcr, .rd src bs⟩)
    (hT : okPolls (clcResp L g) (es.take j) + 1 = okPolls (clcResp L g) es)
    (hbs : responseOf bs = some rr) (hc : ¬ Loader.claims rr) :
    (rr0.firstCta.map fun c => c.1.toNat).getD Loader.none32 = Loader.none32 := by
  have := Scheduler.heldRead_eq_of_fail hH hj hr hT hbs
  subst this
  unfold Loader.claims at hc
  exact not_not.mp hc
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ReaderExitCons -/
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

/-! ## RingCounts -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The input barriers in the loader's and the MMA thread's own terms. -/
theorem input_empty_bar (L : Launch) (g : Nat) (s : Fin 4) :
    Bar.loc L (g / L.block) ⟨.input, s.val, false⟩ = Loader.emptyOf L g s :=
  (InputRing.emptyLoc_bar L _ s).symm

theorem input_full_bar (L : Launch) (g : Nat) (s : Fin 4) :
    Bar.loc L (2 * (g / L.block / 2)) ⟨.input, s.val, true⟩ = Loader.fullOf L g s :=
  (InputRing.fullLoc_bar L _ s).symm

theorem mma_full_bar (L : Launch) (g : Nat) (s : Fin 4) :
    Bar.loc L (g / L.block) ⟨.input, s.val, true⟩ = Mma.fullOf L g s := by
  simp only [Bar.loc, Bar.off, Mma.fullOf, Loc.mk.injEq, true_and]
  omega

theorem mma_empty_bar (L : Launch) (g : Nat) (s : Fin 4) :
    Bar.loc L (g / L.block) ⟨.input, s.val, false⟩ = emptyAt L g s := by
  simp only [Bar.loc, Bar.off, emptyAt, Loc.mk.injEq, true_and]
  omega

/-- A poll of a ring barrier uses the parity of the thread's own successful polls on it, after
them on an empty barrier. -/
theorem poll_parity (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    {e : Event} {d : ThreadD} {b : Bar} {cta p : Nat} {ok acq : Bool} {sc : MbarScope}
    (hg : g < L.threads) (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k =
      some (some d))
    (hk : e.kind = .wait (b.loc L cta) p ok acq sc) (hb : b.Valid) :
    p % 2 = (okPolls (b.loc L cta) ((X.tr g).take k) + b.pollOffset) % 2 := by
  obtain ⟨hby, rfl⟩ := (ring_event hpre hX hg he hσ).wait _ _ _ _ _ _ hk hb
  obtain ⟨r, s, f⟩ := b
  simp only [Bar.Valid] at hb
  cases r <;> cases f <;> simp only [Ring.slots] at hb
  · obtain ⟨l, rfl⟩ := hby
    rw [input_empty_bar L g ⟨s, hb⟩] at hk ⊢
    exact RingPolls.producer_poll_parity hpre hX hg he hσ hk
  · obtain ⟨mm, rfl⟩ := hby
    rw [mma_full_bar L g ⟨s, hb⟩] at hk ⊢
    exact RingPolls.consumer_poll_parity hpre hX hg he hσ hk
  · obtain ⟨mm, rfl, -⟩ := hby
    exact Mma.acc_poll_parity hpre hX hg he hσ hb hk
  · obtain ⟨⟨cs, rfl⟩, -⟩ := hby
    exact Consumer.acc_poll_parity hpre hX hg he hσ hb hk
  · obtain ⟨sd, rfl⟩ := hby
    obtain rfl : s = 0 := by omega
    exact Scheduler.ack_poll_parity hpre hX hg he hσ hk
  · obtain ⟨r, rfl⟩ := hby
    obtain rfl : s = 0 := by omega
    simp only [Bar.pollOffset, ↓reduceIte, Nat.add_zero]
    exact (clc_counts hpre hX hg he hσ).1 _ _ _ _ hk

/-- An arrival on a ring barrier is preceded by enough successful polls of its gate in the
thread's CTA (`Bar.gate`, `Bar.gateSlack`). -/
theorem arrival_budget (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    {e : Event} {d : ThreadD} {b : Bar} {cta tx c : Nat} {rel : Bool} {sc : MbarScope}
    (hg : g < L.threads) (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k =
      some (some d))
    (hk : e.kind = .arrive (b.loc L cta) tx c rel sc) (hb : b.Valid) :
    arrivals (b.loc L cta) ((X.tr g).take k) + b.gateSlack ≤
      okPolls (b.gate.loc L (g / L.block)) ((X.tr g).take k) := by
  obtain ⟨hby, rfl, -, -⟩ := (ring_event hpre hX hg he hσ).arrive _ _ _ _ _ _ hk hb
  obtain ⟨r, s, f⟩ := b
  simp only [Bar.Valid] at hb
  cases r <;> cases f <;> simp only [Ring.slots, Bar.arriveBy] at hb hby <;>
    simp only [Bar.arriveCta, Bar.arriveLeader, Bar.gate, Bar.gateSlack, ↓reduceIte,
      Bool.false_eq_true] at hk ⊢
  · obtain ⟨⟨l, rfl⟩, -⟩ := hby
    rw [input_full_bar L g ⟨s, hb⟩] at hk ⊢
    rw [input_empty_bar L g ⟨s, hb⟩]
    exact InputRing.arrival_budget hpre hX hg he hσ hk
  · obtain ⟨⟨cs, rfl⟩, -⟩ := hby
    exact Consumer.acc_arrival_budget hpre hX hg he hσ hb hk
  · obtain rfl : s = 0 := by omega
    obtain ⟨r, rfl⟩ : ∃ r, d = .inr r := by
      rcases hby with ⟨l, rfl⟩ | ⟨⟨m, rfl⟩, -⟩ | ⟨s, rfl⟩ | ⟨⟨c, rfl⟩, -⟩ <;> exact ⟨_, rfl⟩
    exact ((clc_counts hpre hX hg he hσ).2 _ _ _ _ hk).1
  · obtain rfl : s = 0 := by omega
    obtain ⟨sd, rfl⟩ := hby
    simpa using Scheduler.response_budget hpre hX hg he hσ hk

/-- A commit to a ring barrier is preceded by more successful polls of its partner than
earlier commits to it. -/
theorem commit_budget (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    {e : Event} {d : ThreadD} {sp : TcCommit.Spec} {rank : Fin 16} {b : Bar} {cta : Nat}
    (hg : g < L.threads) (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k =
      some (some d))
    (hk : e.kind = .tc (.commit sp)) (ht : TcCommit.target sp rank = some (b.loc L cta))
    (hb : b.Valid) :
    ((X.tr g).take k).countP (commitsTo sp.mbar) + 1 ≤
      okPolls (b.partner.loc L (g / L.block)) ((X.tr g).take k) := by
  obtain ⟨hby, -, -, -, hmb⟩ := (ring_event hpre hX hg he hσ).commit _ _ _ _ hk ht hb
  obtain ⟨r, s, f⟩ := b
  simp only [Bar.Valid] at hb
  cases r <;> cases f <;> simp only [Ring.slots, Bar.commitBy] at hb hby
  · obtain ⟨mm, rfl⟩ := hby
    rw [mma_empty_bar L g ⟨s, hb⟩] at hmb
    rw [show Bar.partner ⟨.input, s, false⟩ = ⟨.input, s, true⟩ from rfl, mma_full_bar L g ⟨s, hb⟩,
      hmb]
    exact InputRing.commit_budget hpre hX hg he hσ hk hmb
  · obtain ⟨mm, rfl, -⟩ := hby
    exact Mma.acc_commit_budget hpre hX hg he hσ hb hk hmb

/-- A copy completing on a ring barrier is preceded by fewer earlier such copies than the
barrier's copies per successful poll of its partner. -/
theorem issue_budget (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    {e : Event} {d : ThreadD} {b : Bar} {cta : Nat} (hg : g < L.threads)
    (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k = some (some d))
    (hi : issuesTo (b.loc L cta) e = true) (hb : b.Valid) :
    ((X.tr g).take k).countP (issuesTo (b.loc L cta)) + 1 ≤
      b.issues * okPolls (b.partner.loc L (g / L.block)) ((X.tr g).take k) := by
  obtain ⟨a, sp, hk, hm⟩ : ∃ a sp, e.kind = .tensorIssue a sp ∧ sp.mbar = b.loc L cta := by
    unfold issuesTo at hi
    split at hi
    · exact ⟨_, _, ‹_›, of_decide_eq_true hi⟩
    · cases hi
  obtain ⟨hby, rfl, -⟩ := (ring_event hpre hX hg he hσ).tensor _ _ _ _ hk hm hb
  obtain ⟨r, s, f⟩ := b
  simp only [Bar.Valid] at hb
  cases r <;> cases f <;> simp only [Ring.slots, Bar.copyBy] at hb hby
  obtain ⟨l, rfl⟩ := hby
  rw [input_full_bar L g ⟨s, hb⟩] at hi ⊢
  rw [show Bar.partner ⟨.input, s, true⟩ = ⟨.input, s, false⟩ from rfl, input_empty_bar L g ⟨s, hb⟩]
  exact InputRing.issue_budget hpre hX hg he hσ hi

/-- A cancellation request completing on a ring barrier is preceded by more successful polls of
its partner than earlier such requests. -/
theorem clc_budget (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g k : Nat}
    {e : Event} {d : ThreadD} {sp : Clc.Spec} {tg : List Nat} {b : Bar}
    (hg : g < L.threads) (he : X.get (g, k) = some e) (hσ : V5.Frame.stateAt (code L) X g k =
      some (some d))
    (hk : e.kind = .clcIssue sp tg) (hm : sp.mbar = b.loc L (g / L.block)) (hb : b.Valid) :
    ((X.tr g).take k).countP (clcIssuesTo sp.mbar) + 1 ≤
      b.issues * okPolls (b.partner.loc L (g / L.block)) ((X.tr g).take k) := by
  obtain ⟨b', hb', hby, hm', -, -⟩ := (ring_event hpre hX hg he hσ).clc _ _ hk
  obtain ⟨rfl, -⟩ := Bar.loc_inj hb hb' (hm.symm.trans hm')
  obtain ⟨r, s, f⟩ := b
  simp only [Bar.Valid] at hb
  cases r <;> cases f <;> simp only [Ring.slots, Bar.clcBy] at hb hby
  obtain rfl : s = 0 := by omega
  obtain ⟨⟨sd, rfl⟩, -⟩ := hby
  simpa [Bar.issues, Bar.partner] using Scheduler.cancel_budget hpre hX hg he hσ hk hm
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## SchedulerLead -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
/-- A leader scheduler's response arrival follows one more of its requests on that response
barrier than its earlier response arrivals: the request it expects is issued first. -/
theorem Scheduler.lead_arrive_after_issue (hpre : Pre P L mem0)
    (hX : Consistent L kernel Prod mem0 X) {k : Nat} {e : Event} {sd : Scheduler.D}
    {tx n : Nat} {rel : Bool} {sc : MbarScope} (hg : g < L.threads)
    (he : X.get (g, k) = some e)
    (hσ : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take k) =
      some (some (.inr (.sched sd))))
    (hl : Loader.leader L g = true)
    (hk : e.kind = .arrive (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) tx n rel sc) :
    arrivals (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) ((X.tr g).take k) + 1 ≤
      ((X.tr g).take k).countP (clcIssuesTo (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩)) := by
  change arrivals (clcResp L g) ((X.tr g).take k) + 1 ≤
    ((X.tr g).take k).countP (clcIssuesTo (clcResp L g))
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hL : Scheduler.LeadRel L g sd ((X.tr g).take k) := (Scheduler.run_of hpre hX hg hσ).lead
  obtain ⟨t, ins, o, hat, -, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  have hcount := hL hl
  rcases arrive_site hpre hg hat hc hfire hk with ⟨hs, -⟩ | ⟨-, hm⟩
  · simp only [hs, ↓reduceIte] at hcount
    omega
  · have := congrArg Loc.addr hm
    simp [leadAck, Bar.loc, Bar.off] at this
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## SchedulerTime -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
namespace Scheduler
variable {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat}
/-- The sites after a successful response poll of the scheduler, before its exit. -/
@[expose]
def PostSite : Site → Prop
  | .clcLoad | .clcStatus | .clcFirst | .clcFence | .ack => True
  | _ => False

/-- **The scheduler's time is at most the block of its arrivals, plus four.** A scheduler outside
its exit stage at its state `s` ranks at most `blockAt A + 4`, where `A` is its arrivals on its
CTA's
response barrier: the table of `Scheduler.vtime` is one block per successful poll, and its arrivals
are its polls plus one at its response wait. -/
theorem sched_time (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) (hg : g < L.threads)
    {s : Scheduler.D} (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.sched s)))) (hx : Scheduler.exitOff s = none) :
    Scheduler.vtime (okPolls (clcResp L g) (X.tr g)) s ≤
      blockAt (arrivals (clcResp L g) (X.tr g)) + 4 := by
  have hR := run_end hpre hX hg hσ
  have hA' : arrivals (clcResp L g) (X.tr g) =
      okPolls (clcResp L g) (X.tr g) + (if s.site = .clcWait then 1 else 0) := hR.arr
  have hP' : PostSite s.site → 0 < okPolls (clcResp L g) (X.tr g) := by
    obtain ⟨-, hLd, hSt, hFe, -⟩ := hR.exit
    have hH : ∀ rr, HeldRead L g (X.tr g) rr → 0 < okPolls (clcResp L g) (X.tr g) := by
      rintro rr ⟨j, -, -, -, -, -, -, -, hc, -⟩
      omega
    intro hp
    cases hs : s.site <;> rw [hs] at hp <;> simp only [PostSite] at hp
    · obtain ⟨pc, p, acq, sc, hl⟩ := hLd hs
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
      rw [hys, okPolls_snoc]
      simp [okPoll, sourceWaitSuccess]
    · obtain ⟨rr, -, h⟩ := hSt (.inl hs)
      exact hH rr h
    · obtain ⟨rr, -, h⟩ := hSt (.inr hs)
      exact hH rr h
    · obtain ⟨rr, -, h, -⟩ := hFe (.inl hs)
      exact hH rr h
    · obtain ⟨rr, -, h, -⟩ := hFe (.inr hs)
      exact hH rr h
  rw [hA']
  rcases s with ⟨site, ap, cp, resp, x⟩
  cases site <;> simp_all [Scheduler.vtime, Scheduler.exitOff, PostSite, blockAt, blockSpan] <;>
    omega

/-- **The scheduler's arrivals are its successful response polls, plus one at its response wait**,
at
every state of its run: the exact response arrivals (`Run.arr`) at the state `s`. -/
theorem sched_arrivals (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {s : Scheduler.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.sched s)))) :
    arrivals (clcResp L g) (X.tr g) =
      okPolls (clcResp L g) (X.tr g) + (if s.site = .clcWait then 1 else 0) := by
  exact (run_end hpre hX hg hσ).arr

/-- **A scheduler outside its exit stage whose arrivals are at most `n` ranks at most
`blockAt n + 4`.**
Its time is at most the block of its arrivals (`sched_time`), and blocks grow with their index. -/
theorem sched_time_le (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    (hg : g < L.threads) {s : Scheduler.D}
    (hσ : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.sched s))))
    (hx : Scheduler.exitOff s = none) {n : Nat}
    (hn : arrivals (clcResp L g) (X.tr g) ≤ n) :
    Scheduler.vtime (okPolls (clcResp L g) (X.tr g)) s ≤ blockAt n + 4 := by
  have h := sched_time hpre hX hg hσ hx
  have hmono : blockAt (arrivals (clcResp L g) (X.tr g)) ≤ blockAt n := by
    unfold blockAt blockSpan
    omega
  omega
end Scheduler

/-! ## The unelected warp-10 thread -/
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- The scheduler warp's register count is followed by its scheduler's first state (warp 10 has no
role election: its register count leads straight to the scheduler). -/
theorem schedPath6 (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) (hw : Prologue.warpOf L g = 10) (h5 : 5 < (X.tr g).length) :
    V5.Frame.stateAt (code L) X g 6 = some (some (.inr (.sched Prologue.schedStart))) := by
  obtain ⟨e, he⟩ : ∃ e, (X.tr g)[5]? = some e := ⟨_, List.getElem?_eq_getElem h5⟩
  show V5.Frame.stateAt (code L) X g (5 + 1) = _
  rw [stateAt_succ_inl he (mmaPath5 hpre hX hg (by omega) (by omega) (by omega))]
  simp [Prologue.next, hw]

/-- **A warp-10 thread without an election is before its scheduler election.** Its trace has at most
six events: a seventh would fire the scheduler's election, which the full mask makes an election
event. Its final state is a prologue state (time at most 54) or the scheduler's first state
(its election, time 58); neither exits. -/
theorem sched_unelected_thm (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) :
    ∀ {g : Nat}, g < L.threads → g % L.block / 32 = 10 →
    (∀ j pc mask inst leader, ¬ X.Elect (g, j) pc mask inst leader) →
    ∃ d, V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d) ∧
      ((∃ p, d = .inl p) ∨ d = .inr (.sched Prologue.schedStart)) ∧ d.exitOff = none ∧
      d.vtime L g (X.tr g) ≤ 58 := by
  intro g hg hw hnoel
  have hw10 : Prologue.warpOf L g = 10 := hw
  -- A seventh event would fire the scheduler's election, which the full mask makes an election.
  have hn6 : (X.tr g).length ≤ 6 := by
    by_contra hlt
    obtain ⟨e6, he6⟩ : ∃ e, (X.tr g)[6]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hs6 := schedPath6 hpre hX hg hw10 (by omega)
    obtain ⟨t, ins, _, hat, -, hc, hfire⟩ :=
      V5.Frame.fired_site (fun _ => sound hpre) hX he6 hs6 (.inl rfl)
    obtain ⟨inst, leader, he, -⟩ := Scheduler.elect_event rfl hat hc hfire
    rw [he] at he6
    exact hnoel 6 _ _ inst leader he6
  rcases (show (X.tr g).length = 0 ∨ (X.tr g).length = 1 ∨ (X.tr g).length = 2 ∨
      (X.tr g).length = 3 ∨ (X.tr g).length = 4 ∨ (X.tr g).length = 5 ∨
      (X.tr g).length = 6 by omega) with h | h | h | h | h | h | h
  · refine ⟨.inl ⟨.shfl, 0⟩, ?_, Or.inl ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact stateAt_zero L X g
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.fence, Prologue.warpOf L g⟩, ?_, Or.inl ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact mmaPath1 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.fenceInit, Prologue.warpOf L g⟩, ?_, Or.inl ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact mmaPath2 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.arrive, Prologue.warpOf L g⟩, ?_, Or.inl ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact mmaPath3 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.wait, Prologue.warpOf L g⟩, ?_, Or.inl ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact mmaPath4 hpre hX hg (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inl ⟨.setMaxReg, Prologue.warpOf L g⟩, ?_, Or.inl ⟨_, rfl⟩, rfl, ?_⟩
    · rw [h]
      exact mmaPath5 hpre hX hg (by omega) (by omega) (by omega)
    · simp [ThreadD.vtime, Prologue.Site.vtime]
  · refine ⟨.inr (.sched Prologue.schedStart), ?_, Or.inr rfl, rfl, ?_⟩
    · rw [h]
      exact schedPath6 hpre hX hg hw10 (by omega)
    · simp [ThreadD.vtime, Scheduler.vtime, Prologue.schedStart]
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## ElectOnce -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
set_option maxRecDepth 100000
/-- Whether an instruction is an election. -/
@[expose]
def electOp : Op → Bool
  | .warp w => w.kind == .elect
  | _ => false

/-- The kernel's elections are at its four election sites (decided on the code). -/
theorem kernel_elect_pcs : OpPcs kernel.code electOp
    [Prologue.Site.elect.pc, Prologue.Site.roleElect.pc,
      Scheduler.Site.elect.pc, Mma.Site.elect.pc] = true :=
  OpPcsFast.opPcs (by decide +kernel)

/-- A scheduler site at an election position is the election. -/
theorem Scheduler.site_elect {s : Scheduler.Site}
    (h : s.pc ∈ [Prologue.Site.elect.pc, Prologue.Site.roleElect.pc,
      Scheduler.Site.elect.pc, Mma.Site.elect.pc]) : s = .elect := by
  cases s <;> first | rfl | (exfalso; revert h; decide)

/-- No consumer site is at an election position. -/
theorem Consumer.site_pc_ne (s : Consumer.Site) :
    s.pc ∉ [Prologue.Site.elect.pc, Prologue.Site.roleElect.pc,
      Scheduler.Site.elect.pc, Mma.Site.elect.pc] := by
  cases s <;> simp only [Consumer.Site.pc]
  case load j => revert j; decide +kernel
  case loadWait j => revert j; decide +kernel
  case drain k => revert k; decide +kernel
  case barA k => revert k; decide +kernel
  case store k i el => revert k i el; decide +kernel
  case barB k => revert k; decide +kernel
  case fence k => revert k; decide +kernel
  case tma k => revert k; decide +kernel
  case commit k => revert k; decide +kernel
  all_goals decide +kernel

/-- The successor of a scheduler state is no election state. -/
theorem Scheduler.next_site_ne_elect {L : Launch} {g : Nat} {s s' : Scheduler.D} {e : Event}
    (hn : Scheduler.next L g s e = some (some s')) : s'.site ≠ .elect := by
  obtain ⟨site, ap, cp, r, x⟩ := s
  obtain ⟨s', ap', cp', r', x'⟩ := s'
  cases site <;> simp only [Scheduler.next, Scheduler.loopHead] at hn <;> (repeat' split at hn) <;>
    (intro h; subst h; simp_all)

namespace Loader
/-- No loader site's instruction is an election. -/
theorem notElect_site (s : Site) {ins : Instr} (hc : kernel.code[s.pc]? = some ins) :
    ∀ w : WarpInstr, ins.op = .warp w → w.kind ≠ .elect := by
  intro w h
  cases s with
  | wait b =>
    rw [code_wait_ops b] at hc
    obtain rfl := Option.some.inj hc
    cases h
  | load b j =>
    obtain ⟨dst, map, cs, hc'⟩ := code_load_op b j
    rw [hc'] at hc
    obtain rfl := Option.some.inj hc
    cases h
  | arrive b =>
    rw [code_arrive_ops b] at hc
    obtain rfl := Option.some.inj hc
    cases h
  | clcWait =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_mbarWait_8)
    cases h
  | clcLoad =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_load_0)
    cases h
  | clcStatus =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_clc_0)
    cases h
  | clcFirst =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_clc_1)
    cases h
  | clcFence =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_fence_2)
    cases h
  | ack =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard1.code_mbarArrive_8)
    cases h
  | drain i =>
    rw [code_drain_ops i] at hc
    obtain rfl := Option.some.inj hc
    cases h
  | exitArrive =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_20)
    cases h
  | exitWait =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_bar_21)
    cases h
  | exit =>
    obtain rfl := Option.some.inj (hc.symm.trans Cert.Shard4.code_exit_0)
    cases h
end Loader

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {g : Nat}
/-- A scheduler state's successor along the thread's run. -/
theorem stateAt_sched {k : Nat} {e : Event} {s : Scheduler.D} (he : (X.tr g)[k]? = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.sched s)))) :
    V5.Frame.stateAt (code L) X g (k + 1) = (Scheduler.next L g s e).map
      (Option.map fun s' => (Sum.inr (Prologue.Role.sched s') : ThreadD)) := by
  rw [V5.Frame.stateAt_succ he, hσ]
  rfl

/-- Along the run from the seventh state on, every scheduler state is no election. -/
theorem sched_run (ht : V5.Frame.Tracked (code L) X) (hg : g < L.threads)
    (base : V5.Frame.stateAt (code L) X g 7 = none ∨
      ∃ s7, V5.Frame.stateAt (code L) X g 7 = some (some (.inr (.sched s7))) ∧ s7.site ≠ .elect) :
    ∀ n, 7 + n ≤ (X.tr g).length → V5.Frame.stateAt (code L) X g (7 + n) = none ∨
      ∃ s, V5.Frame.stateAt (code L) X g (7 + n) = some (some (.inr (.sched s))) ∧ s.site ≠
        .elect :=
        by
  intro n
  induction n with
  | zero => intro _; exact base
  | succ n ih =>
    intro hn
    obtain ⟨e, he⟩ : ∃ e, (X.tr g)[7 + n]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [show 7 + (n + 1) = 7 + n + 1 by omega]
    rcases ih (by omega) with hnone | ⟨s, hσ, hsite⟩
    · exact Or.inl (by rw [V5.Frame.stateAt_succ he, hnone]; rfl)
    · have hsucc := stateAt_sched he hσ
      cases hn' : Scheduler.next L g s e with
      | none => exact Or.inl (by rw [hsucc, hn']; rfl)
      | some o =>
        cases o with
        | none => exact absurd (by rw [hsucc, hn']; rfl) (ht g _ hg)
        | some s' =>
          exact Or.inr ⟨s', by rw [hsucc, hn']; rfl, Scheduler.next_site_ne_elect hn'⟩

/-- An election instruction. -/
theorem op_elect_form {op : Op} (h : electOp op = true) :
    ∃ w : WarpInstr, op = .warp w ∧ w.kind = .elect := by
  cases op <;> simp [electOp] at h
  exact ⟨_, rfl, h⟩

/-- An election event fires from an election instruction. -/
theorem electOp_of_fires {A : List Assumption} {t : TState} {op : Op} {pc : Nat} {e : Event}
    {o : Option TState} {mask inst leader : Nat} (hf : Fires pc (eventTmpl A L g t op) e o)
    (he : e.kind = .elect mask inst leader) : electOp op = true := by
  by_contra h
  exact fires_notElect_op (fun w h' hk => h (by simp [electOp, h', hk])) hf mask inst leader he

/-- **Every election event of a thread is at event 1 (warp 0) or event 6 (the other warps).** -/
theorem elect_pos (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {j pc mask inst leader : Nat} (hg : g < L.threads)
    (hj : X.get (g, j) = some ⟨pc, .elect mask inst leader⟩) :
    (j = 1 ∧ Prologue.warpOf L g = 0) ∨ (j = 6 ∧ Prologue.warpOf L g ≠ 0) := by
  have hjlt : j < (X.tr g).length := len_of_get hj
  obtain ⟨d, hτ⟩ := V5.Frame.event_state (fun _ => sound hpre) hX (tracked hpre hX) hj nofun
  obtain ⟨t, ins, o, -, -, hc, hf⟩ := V5.Frame.fired_site (fun _ => sound hpre) hX hj hτ (.inl rfl)
  have hop := electOp_of_fires hf rfl
  have hpcm := OpPcs.mem kernel_elect_pcs hc hop
  have hjle : j ≤ (X.tr g).length := by omega
  have hon := onPath_all hpre hX hg j hjle
  have hw12 := Prologue.warpOf_lt hpre g
  cases d with
  | inl p =>
    obtain ⟨hidx, hwp, hcan⟩ := hon.1 p hτ
    have hs : p.site = .elect ∨ p.site = .roleElect := by
      by_contra hne
      push Not at hne
      exact prologue_not_elect hpre hX hg hj hτ hne.1 hne.2 mask inst leader rfl
    rcases hs with hs | hs
    · have hw0 : p.w = 0 := hcan.1 (Or.inl hs)
      have hj1 : j = 1 := by rw [hidx]; simp [Prologue.index, hs]
      subst hj1
      exact Or.inl ⟨rfl, by rw [← hwp (by omega)]; exact hw0⟩
    · have hw11 : p.w = 11 := hcan.2.2.2.2 hs
      have hwo : Prologue.warpOf L g = 11 := by
        rw [← hwp (by rw [hidx]; simp [Prologue.index, hs])]; exact hw11
      refine Or.inr ⟨?_, by omega⟩
      rw [hidx]
      simp [Prologue.index, hs, Prologue.fenceIdx, hw11]
  | inr r =>
    have hrw := role_warp hpre hX hg j hjle r hτ
    have hwait := hon.2 r hτ
    cases r with
    | loader l =>
      obtain ⟨w, h, hk⟩ := op_elect_form hop
      exact (Loader.notElect_site l.site hc w h hk).elim
    | cons c => exact (Consumer.site_pc_ne c.site hpcm).elim
    | mma m =>
      have hs : m.site = .elect := by
        by_contra hne
        obtain ⟨w, h, hk⟩ := op_elect_form hop
        exact Mma.notElect_site hne hc w h hk
      simp only [roleWarp] at hrw
      obtain ⟨-, hw89⟩ := hrw
      have hw0 : Prologue.warpOf L g ≠ 0 := by omega
      refine Or.inr ⟨?_, hw0⟩
      have h4 : 4 < j := by
        have := hwait
        simp only [Prologue.index, Prologue.fenceIdx, hw0, ↓reduceIte] at this
        omega
      rcases Nat.lt_or_ge j 7 with hj7 | hj7
      · rcases Nat.lt_or_ge j 6 with hj6 | hj6
        · exfalso
          have hj5 : j = 5 := by omega
          subst hj5
          rw [mmaPath5 hpre hX hg hw0 (by omega) (by omega)] at hτ
          cases hτ
        · omega
      · exfalso
        have hs6 := mmaPath6 hpre hX hg hw89 (by omega)
        obtain ⟨e6, he6⟩ : ∃ e, (X.tr g)[6]? = some e :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hrun := mma_run (stateAt_seven hs6 he6) (j - 7) (by omega)
        rw [show 7 + (j - 7) = j by omega] at hrun
        rcases hrun with hdead | ⟨m', hσ, hsite⟩
        · rw [hdead] at hτ
          cases hτ
        · rw [hσ] at hτ
          cases hτ
          exact hsite hs
    | sched sc =>
      have hs : sc.site = .elect := Scheduler.site_elect hpcm
      simp only [roleWarp] at hrw
      have hw0 : Prologue.warpOf L g ≠ 0 := by omega
      refine Or.inr ⟨?_, hw0⟩
      have h4 : 4 < j := by
        have := hwait
        simp only [Prologue.index, Prologue.fenceIdx, hw0, ↓reduceIte] at this
        omega
      rcases Nat.lt_or_ge j 7 with hj7 | hj7
      · rcases Nat.lt_or_ge j 6 with hj6 | hj6
        · exfalso
          have hj5 : j = 5 := by omega
          subst hj5
          rw [mmaPath5 hpre hX hg hw0 (by omega) (by omega)] at hτ
          cases hτ
        · omega
      · exfalso
        have hs6 := schedPath6 hpre hX hg (by omega) (by omega)
        obtain ⟨e6, he6⟩ : ∃ e, (X.tr g)[6]? = some e :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hbase : V5.Frame.stateAt (code L) X g 7 = none ∨
            ∃ s7, V5.Frame.stateAt (code L) X g 7 = some (some (.inr (.sched s7))) ∧ s7.site ≠
              .elect := by
          have h7 := stateAt_sched he6 hs6
          cases hn : Scheduler.next L g Prologue.schedStart e6 with
          | none => exact Or.inl (by rw [h7, hn]; rfl)
          | some o =>
            cases o with
            | none => exact absurd (by rw [h7, hn]; rfl) (tracked hpre hX g 7 hg)
            | some s7 =>
              exact Or.inr ⟨s7, by rw [h7, hn]; rfl, Scheduler.next_site_ne_elect hn⟩
        have hrun := sched_run (tracked hpre hX) hg hbase (j - 7) (by omega)
        rw [show 7 + (j - 7) = j by omega] at hrun
        rcases hrun with hdead | ⟨s', hσ, hsite⟩
        · rw [hdead] at hτ
          cases hτ
        · rw [hσ] at hτ
          cases hτ
          exact hsite hs

/-- **A thread has at most one election event.** -/
theorem elect_once_thm (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {j j' pc pc' mask mask' inst inst' leader leader' : Nat} (hg : g < L.threads)
    (h : X.Elect (g, j) pc mask inst leader) (h' : X.Elect (g, j') pc' mask' inst' leader') :
    j = j' := by
  rcases elect_pos hpre hX hg h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases elect_pos hpre hX hg h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- **An elected loader in its exit stage has polled.** Without empty polls it would have been left
idle by an election of another lane (`LoaderTasks.Idle`), a second election. With them, its response
polls are positive (`CountOK`). -/
theorem loader_elected_polled (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {k : Nat} {l : Loader.D} (hg : g < L.threads)
    (hel : ∃ j pc mask inst, X.Elect (g, j) pc mask inst (laneOf L g))
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.loader l)))) (hd : l.site.done
      = true) :
    0 < lcount L g ((X.tr g).take k) ∧ 0 < okPolls (clcResp L g) ((X.tr g).take k) := by
  obtain ⟨hc, -, -, hidle⟩ : LoaderTasks.AlongT L g (.inr (.loader l)) ((X.tr g).take k) :=
    LoaderTasks.runT hpre hg (V5.Frame.trace (fun _ => sound hpre) hX hg) k _ hσ
  have hN : 0 < lcount L g ((X.tr g).take k) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨i, ⟨pce, ke⟩, hi, x, y, leader, hk, hne⟩ := hidle hd h0
    simp only at hk
    subst hk
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    simp only [List.length_take] at hlt
    rw [List.getElem?_take_of_lt (by omega)] at hi
    obtain ⟨j, pc, mask, inst, hj⟩ := hel
    have hij := elect_once_thm hpre hX hg (show X.Elect (g, i) pce x y leader from hi) hj
    subst hij
    have := Option.some.inj ((show X.get (g, i) = _ from hi).symm.trans hj)
    simp only [Event.mk.injEq, Kind.elect.injEq] at this
    exact hne this.2.2.2
  refine ⟨hN, ?_⟩
  have hr := hc.resp
  obtain ⟨site, m, n, q, cp, resp, x⟩ := l
  cases site <;> simp_all [LoaderTasks.CountOK, Loader.Site.done] <;> omega

/-- **An elected loader in its exit stage has polled**, at the end of its trace. -/
theorem loader_elected_exit_fact (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {l : Loader.D} (hg : g < L.threads) (_hw : g % L.block / 32 = 11)
    (hel : ∃ j pc mask inst, X.Elect (g, j) pc mask inst (laneOf L g))
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.loader l))))
    (hd : l.site.done = true) :
    0 < loaderCount L g (X.tr g) ∧ 0 < okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) :=
      by
  have h := loader_elected_polled hpre hX hg hel hσ hd
  rw [List.take_length] at h
  rw [loaderCount_eq]
  exact h
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## AckSites -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- A scheduler's wait on the acknowledgement barrier is its acknowledgement poll. -/
theorem sched_ack_site_of_wait (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g k : Nat} {e : Event} {sd : Scheduler.D} {p : Nat} {ok acq : Bool} {sc : MbarScope}
    (he : X.get (g, k) = some e)
    (hσ : V5.Frame.stateAt (code L) X g k = some (some (.inr (.sched sd))))
    (hk : e.kind = .wait (Bar.loc L (g / L.block) ⟨.clc, 0, false⟩) p ok acq sc) :
    sd.site = .ackWait := by
  obtain ⟨t, ins, o, hat, hinv, hc, hfire⟩ :=
    V5.Frame.fired_site (fun _ => sound hpre) hX he hσ (.inl rfl)
  rcases Scheduler.wait_site (g := g) (d := sd) hpre hinv.1 hat hc hfire hk with
    ⟨h, -, -⟩ | ⟨-, hm, -⟩
  · exact h
  · exfalso
    simp only [Scheduler.respBar, Bar.loc, Bar.off] at hm
    have := congrArg Loc.addr hm
    simp only at this
    omega

/-- The scheduler at its acknowledgement wait: each of its earlier successful response polls was
followed by a read of a response that claims a CTA. -/
theorem sched_claims_of (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) {sd : Scheduler.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.sched sd))))
    (hs : sd.site = .ackWait) :
    ∀ j pc p acq sc, j + 1 < (X.tr g).length →
      (X.tr g)[j]? = some ⟨pc, .wait (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) p true acq sc⟩ →
      ∃ pcr, ∃ src : Acc, ∃ bs rr, (X.tr g)[j + 1]? = some ⟨pcr, .rd src bs⟩ ∧
        src.SameFootprint ⟨⟨.shared, g / L.block, L.sharedBase + 144⟩, 16, false, false, .cta, 0,
            false⟩ ∧
        responseOf bs = some rr ∧ Loader.claims rr := by
  have hσ' : (code L g).toMachine.after (some (code L g).init) (X.tr g) =
      some (some (.inr (.sched sd))) := by
    unfold V5.Frame.stateAt at hσ
    rw [List.take_length] at hσ
    exact hσ
  have hinv := Scheduler.run_end hpre hX hg hσ'
  have hlive : Scheduler.D.Live sd := by
    simp [Scheduler.D.Live, hs]
  intro j pc p acq sc hj hw
  obtain ⟨pcr, src, bs, rr, h1, h2, h3, h4, h5⟩ :=
    hinv.stop.2.2 j pc p acq sc hj hw hlive
  exact ⟨pcr, src, bs, rr, h1, ⟨h2, h3⟩, h4, h5⟩

/-- The loader's counts at its trace's end, by its site. -/
theorem loader_count_ok_of (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X) {g : Nat}
    (hg : g < L.threads) {l : Loader.D}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.loader l)))) :
    (∀ b, l.site = .wait b → okPolls (clcResp L g) (X.tr g) = loaderCount L g (X.tr g) / 128) ∧
    (∀ b j, l.site = .load b j →
      okPolls (clcResp L g) (X.tr g) = (loaderCount L g (X.tr g) - 1) / 128) ∧
    (∀ b, l.site = .arrive b →
      okPolls (clcResp L g) (X.tr g) = (loaderCount L g (X.tr g) - 1) / 128) ∧
    (l.site = .clcWait → okPolls (clcResp L g) (X.tr g) + 1 = loaderCount L g (X.tr g) / 128) ∧
    ((l.site = .clcLoad ∨ l.site = .clcStatus ∨ l.site = .clcFirst ∨ l.site = .clcFence ∨
        l.site = .ack) → okPolls (clcResp L g) (X.tr g) = loaderCount L g (X.tr g) / 128) ∧
    (∀ i, l.site = .drain i → okPolls (clcResp L g) (X.tr g) = loaderCount L g (X.tr g) / 128) := by
  have htr := V5.Frame.trace (fun _ => sound hpre) hX hg
  have hσ' : (code L g).toMachine.after (some (code L g).init) ((X.tr g).take (X.tr g).length) =
      some (some (.inr (.loader l))) := by
    unfold V5.Frame.stateAt at hσ
    exact hσ
  have c := LoaderTasks.run hpre hg htr (X.tr g).length (.inr (.loader l)) hσ'
  rw [List.take_length] at c
  have h := c.resp
  unfold LoaderTasks.CountOK at h
  refine ⟨fun b hb => ?_, fun b j hb => ?_, fun b hb => ?_, fun hb => ?_, fun hb => ?_,
    fun i hi => ?_⟩
  · simp only [hb, loaderCount_eq] at h ⊢
    exact h
  · simp only [hb, loaderCount_eq] at h ⊢
    exact h
  · simp only [hb, loaderCount_eq] at h ⊢
    exact h
  · simp only [hb, loaderCount_eq] at h ⊢
    exact h
  · rcases hb with hb | hb | hb | hb | hb <;> simp only [hb, loaderCount_eq] at h ⊢ <;> exact h
  · simp only [hi, loaderCount_eq] at h ⊢
    exact h
end
end PTX.Kernels.Fp16Gemm8192.Proof

/-! ## SchedElectedExit -/
namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain
noncomputable section
variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}
/-- **An elected warp-10 thread in its scheduler's exit stage has polled its response barrier.** -/
theorem sched_elected_exit_thm (hpre : Pre P L mem0) (hX : Consistent L kernel Prod mem0 X)
    {g : Nat} {sd : Scheduler.D} (hg : g < L.threads)
    (hel : ∃ j pc mask inst, X.Elect (g, j) pc mask inst (laneOf L g))
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some (.inr (.sched sd))))
    (hx : Scheduler.exitOff sd ≠ none) :
    0 < okPolls (Bar.loc L (g / L.block) ⟨.clc, 0, true⟩) (X.tr g) := by
  have hsite : sd.site = .exitArrive ∨ sd.site = .exitWait ∨ sd.site = .exit := by
    obtain ⟨site, ap, cp, r, x⟩ := sd
    cases site <;> simp_all [Scheduler.exitOff]
  have hq := (Scheduler.run_of hpre hX hg hσ).exitQ
  rw [List.take_length] at hq
  rcases hq.1 hsite with ⟨i, e, hi, q, r, hk, -⟩ | ⟨i, e, hi, x, y, leader, hk, hne⟩
  · have he : X.get (g, i) = some e := hi
    rcases (V5.Frame.trace (fun _ => sound hpre) hX hg).fired he with ⟨σ, -, hσi, -⟩ | ⟨-,
      pc', f, hf⟩
    · cases σ with
      | none => exact absurd hσi (tracked hpre hX g i hg)
      | some d =>
        obtain ⟨r', rfl⟩ := query_role hpre hX hg he hσi hk
        obtain ⟨j, pc, p, acq, sc, -, -, -, -, -, hw, -⟩ := clc_query hpre hX hg he hσi hk
        exact List.countP_pos_iff.mpr ⟨_, List.mem_of_getElem? hw,
          by simp [okPoll, sourceWaitSuccess]⟩
    · rw [hf] at hk
      cases hk
  · obtain ⟨j, pc, mask, inst, hj⟩ := hel
    obtain ⟨pce, ke⟩ := e
    simp only at hk
    subst hk
    have hij := elect_once_thm hpre hX hg (show X.Elect (g, i) pce x y leader from hi) hj
    subst hij
    have := (Option.some.inj ((show X.get (g, i) = _ from hi).symm.trans hj))
    simp only [Event.mk.injEq, Kind.elect.injEq] at this
    exact absurd this.2.2.2 hne
end
end PTX.Kernels.Fp16Gemm8192.Proof
