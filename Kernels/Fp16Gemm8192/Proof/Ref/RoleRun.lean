-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Ref.Machine
public import Kernels.Fp16Gemm8192.Proof.Contracts
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderArrivals
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderIssues
import Kernels.Fp16Gemm8192.Proof.Ref.MmaCommits
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueOps
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
import Kernels.Fp16Gemm8192.Proof.Ref.PrologueV5
public import Lemmas.V5.NotEvent

public section

/-! # Invariants along a thread's run, by role

A thread runs the prologue and then one role. The prologue polls, arrives on, commits to and
copies to no object (`Quiet`), and a role's step leads to a state of the same role
(`next_of_loader`, `next_of_mma`, `next_of_sched`, `next_of_cons`). So a run invariant of one role
is
stated as `Quiet` in the prologue, the role's relation in its states and `True` in the other
roles, and proved with `Code.run_inv`. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- No poll, arrival, commit, copy or cancellation request on any object among the events. -/
@[expose]
def Quiet (es : List Event) : Prop :=
  ∀ m, okPolls m es = 0 ∧ arrivals m es = 0 ∧ es.countP (commitsTo m) = 0 ∧
    es.countP (issuesTo m) = 0 ∧ es.countP (clcIssuesTo m) = 0

theorem quiet_nil : Quiet [] := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Quiet.snoc {es : List Event} {e : Event} (h : Quiet es)
    (he : ∀ m, okPoll m e = false ∧ arrivesOn m e = false ∧ commitsTo m e = false ∧
      issuesTo m e = false ∧ clcIssuesTo m e = false) : Quiet (es ++ [e]) := by
  intro m
  obtain ⟨h1, h2, h3, h4, h5⟩ := h m
  obtain ⟨e1, e2, e3, e4, e5⟩ := he m
  rw [okPolls_snoc, arrivals_snoc]
  simp only [List.countP_append, List.countP_singleton]
  simp [h1, h2, h3, h4, h5, e1, e2, e3, e4, e5]

variable {L : Launch} {g : Nat}

/-- Whether an instruction can use an mbarrier object. -/
@[expose]
def objectOp (op : Op) : Bool :=
  isMbarObjectClass (opEventClass op) && opEventClass op != .fenceMbarInit

theorem notObject_of_op {A : List Assumption} {L : Launch} {g pc : Nat} {t : TState} {op : Op}
    {e : Event} {o : Option TState} (hop : objectOp op = false)
    (hf : Fires pc (eventTmpl A L g t op) e o) : ¬ ObjectKind e.kind := by
  have hc := fires_eventClass hf
  intro hk
  cases he : e.kind <;> rw [he] at hk hc <;> (try exact hk)
  case' tc tk => cases tk <;> (try exact hk)
  all_goals cases hcls : opEventClass op <;>
    simp [objectOp, hcls, isMbarObjectClass, EventInClass] at hop hc

theorem fires_none_notObject {pc : Nat} {m : Tmpl} {e : Event} (hf : Fires pc m e none) :
    ¬ ObjectKind e.kind := by
  rcases fires_none_ends hf with ⟨f, h⟩ | h <;> rw [h] <;> exact id

theorem quiet_of_kind {e : Event} (h : ¬ ObjectKind e.kind) (m : Loc) :
    okPoll m e = false ∧ arrivesOn m e = false ∧ commitsTo m e = false ∧
      issuesTo m e = false ∧ clcIssuesTo m e = false := by
  obtain ⟨pc, k⟩ := e
  cases k <;> simp_all [ObjectKind, okPoll, sourceWaitSuccess, arrivesOn, sourceArrive,
    commitsTo, issuesTo, clcIssuesTo]
  rename_i tk
  cases tk <;> simp_all

private theorem prologue_quiet_all : ∀ s : Prologue.Site,
    (kernel.code[Ref.refPcs.proPc s]?).all
      (fun ins => !objectOp ins.op || opEventClass ins.op == .mbInit) = true := by
  decide +kernel

/-- The prologue's events touch no object count. -/
theorem Prologue.fires_quiet {p : Prologue.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hc : kernel.code[p.site.pc]? = some ins)
    (hf : Fires p.site.pc (eventTmpl Prod L g t ins.op) e o) (m : Loc) :
    okPoll m e = false ∧ arrivesOn m e = false ∧ commitsTo m e = false ∧
      issuesTo m e = false ∧ clcIssuesTo m e = false := by
  have hall := prologue_quiet_all p.site
  change kernel.code[Ref.refPcs.proPc p.site]? = some ins at hc
  simp only [hc, Option.all_some, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hall
  rcases hall with hn | hi
  · exact quiet_of_kind (notObject_of_op hn hf) m
  · have hclass := fires_eventClass hf
    rw [hi] at hclass
    cases hk : e.kind <;> simp [hk, EventInClass] at hclass <;>
      simp [okPoll, sourceWaitSuccess, arrivesOn, sourceArrive, commitsTo,
        issuesTo, clcIssuesTo, hk]

theorem next_of_loader {l : Loader.D} {e : Event} {d' : ThreadD}
    (hn : (code L g).next (.inr (.loader l)) e = some (some d')) :
    ∃ l', Loader.next L g l e = some (some l') ∧ d' = .inr (.loader l') := by
  change (Loader.next L g l e).map
    (Option.map (Sum.inr ∘ Prologue.Role.loader : Loader.D → ThreadD)) = _ at hn
  cases h : Loader.next L g l e with
  | none => rw [h] at hn; cases hn
  | some r => rw [h] at hn; cases r <;> simp at hn; exact ⟨_, rfl, hn.symm⟩

theorem next_of_mma {m : Mma.D} {e : Event} {d' : ThreadD}
    (hn : (code L g).next (.inr (.mma m)) e = some (some d')) :
    ∃ m', Mma.next L g m e = some (some m') ∧ d' = .inr (.mma m') := by
  change (Mma.next L g m e).map
    (Option.map (Sum.inr ∘ Prologue.Role.mma : Mma.D → ThreadD)) = _ at hn
  cases h : Mma.next L g m e with
  | none => rw [h] at hn; cases hn
  | some r => rw [h] at hn; cases r <;> simp at hn; exact ⟨_, rfl, hn.symm⟩

theorem next_of_sched {s : Scheduler.D} {e : Event} {d' : ThreadD}
    (hn : (code L g).next (.inr (.sched s)) e = some (some d')) :
    ∃ s', Scheduler.next L g s e = some (some s') ∧ d' = .inr (.sched s') := by
  change (Scheduler.next L g s e).map
    (Option.map (Sum.inr ∘ Prologue.Role.sched : Scheduler.D → ThreadD)) = _ at hn
  cases h : Scheduler.next L g s e with
  | none => rw [h] at hn; cases hn
  | some r => rw [h] at hn; cases r <;> simp at hn; exact ⟨_, rfl, hn.symm⟩

theorem next_of_cons {c : Consumer.D} {e : Event} {d' : ThreadD}
    (hn : (code L g).next (.inr (.cons c)) e = some (some d')) :
    ∃ c', Consumer.next L g c e = some (some c') ∧ d' = .inr (.cons c') := by
  change (Consumer.next L g c e).map
    (Option.map (Sum.inr ∘ Prologue.Role.cons : Consumer.D → ThreadD)) = _ at hn
  cases h : Consumer.next L g c e with
  | none => rw [h] at hn; cases hn
  | some r => rw [h] at hn; cases r <;> simp at hn; exact ⟨_, rfl, hn.symm⟩

end
end PTX.Kernels.Fp16Gemm8192.Proof
