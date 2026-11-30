-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Rings
public import Kernels.Fp16Gemm8192.Proof.Support.AssumptionFacts
public import Kernels.Fp16Gemm8192.Proof.Protocol.InputRing.Objects
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Ref.CodeInst
public import Kernels.Fp16Gemm8192.Proof.Ref.LoaderV5
public import Lemmas.Order.CausalThreadCount
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderDiscipline
import Kernels.Fp16Gemm8192.Proof.Ref.LoaderEvents
import Lemmas.V5.NotEvent

public section

/-! # The loader's arrivals on the full barriers

The loader arrives on slot `s`'s full barrier of its cluster's leader CTA once for each block
of a trip that uses slot `s`, after it polled slot `s`'s empty barrier for that block. Along
its run, the arrivals on each full barrier, plus one for the batch the loader is on
(`Loader.pending`), never exceed its successful polls of the matching empty barrier
(`LoaderTasks.Counts`). So every arrival is preceded by a successful poll that no earlier
arrival has consumed (`InputRing.arrival_budget`, in `LoaderTasks`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The leader CTA's acknowledgement barrier is not a full barrier. -/
theorem ackLoc_ne_fullOf (L : Launch) (g : Nat) (s : Fin 4) :
    (⟨.shared, 2 * ((g / L.block) / 2), L.sharedBase + 128⟩ : Loc) ≠ Loader.fullOf L g s := by
  intro h
  have h' := congrArg Loc.addr h
  simp only [Loader.fullOf, InputRing.fullLoc] at h'
  have := s.isLt
  omega

/-- Whether an instruction is an mbarrier arrival. -/
@[expose]
def arriveOp (op : Op) : Bool :=
  decide (opEventClass op = .arrive)

theorem notArrive_of_arriveOp {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState} (hop : arriveOp op = false)
    (hf : Fires pc (eventTmpl A L g t op) e o) :
    ∀ l tx c rel sc, e.kind ≠ .arrive l tx c rel sc := by
  intro l tx c rel sc hk
  have hc := fires_eventClass hf
  rw [hk] at hc
  cases hcls : opEventClass op <;> simp [arriveOp, hcls, EventInClass] at hc hop

theorem arrivesOn_of_arriveOp {A : List Assumption} {L : Launch} {g pc : Nat}
    {t : TState} {op : Op} {e : Event} {o : Option TState} {m : Loc}
    (hop : arriveOp op = false) (hf : Fires pc (eventTmpl A L g t op) e o) :
    arrivesOn m e = false :=
  arrivesOn_of_notArriveClass (by simpa [arriveOp] using hop) hf

theorem fires_none_notArrive {pc : Nat} {m : Tmpl} {e : Event} (hf : Fires pc m e none) :
    ∀ l tx c rel sc, e.kind ≠ .arrive l tx c rel sc := by
  intro l tx c rel sc hk
  rcases fires_none_ends hf with ⟨f, h⟩ | h <;> rw [hk] at h <;> cases h

namespace Loader

private theorem loader_notArrive_all : ∀ s : Site,
    s.arrives = false →
      (kernel.code[Ref.refPcs.loaderPc s]?).all (fun ins => !arriveOp ins.op) = true := by
  decide +kernel

/-- A loader site that is not an arrival runs an instruction that is not an mbarrier arrival. -/
theorem code_arriveOp (s : Site) (hs : s.arrives = false) {ins : Instr}
    (hc : kernel.code[s.pc]? = some ins) : arriveOp ins.op = false := by
  have h := loader_notArrive_all s hs
  change kernel.code[Ref.refPcs.loaderPc s]? = some ins at hc
  simpa [hc] using h

/-- The events of a loader site that is not an arrival fire no arrival. -/
theorem notArrive_fires {L : Launch} {g : Nat} {t : TState} (s : Site) (hs : s.arrives = false)
    {ins : Instr} {e : Event} {o : Option TState} (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Prod L g t ins.op) e o) :
    ∀ (l : Loc) (tx c : Nat) (rel : Bool) (sc : MbarScope), e.kind ≠ .arrive l tx c rel sc :=
  notArrive_of_arriveOp (code_arriveOp s hs hc) hf

/-- The acknowledgement arrives on the leader CTA's acknowledgement barrier. -/
theorem ack_event {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} {d : D} {t : TState}
    {o : Option TState} {e : Event} {ins : Instr} (hpre : Pre P L mem0) (hg : g < L.threads)
    (hs : d.site = .ack) (h : AtD L g d t) (hc : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Prod L g t ins.op) e o) :
    ∃ (tx c : Nat) (rel : Bool) (sc : MbarScope),
      e = ⟨d.site.pc, .arrive ⟨.shared, 2 * ((g / L.block) / 2), L.sharedBase + 128⟩
        tx c rel sc⟩ := by
  obtain ⟨sc, he, -⟩ := ack_event_step hpre hg hs h hc hf
  exact ⟨0, 1, true, sc, he⟩

/-- At a loader's arrival on slot `s`'s full barrier, the loader's batch is on slot `s`. -/
theorem arrive_pending {P : Params} {L : Launch} {mem0 : Mem0} {g : Nat} (hpre : Pre P L mem0)
    (hg : g < L.threads) {l : D} {e : Event} {t : TState} {ins : Instr} {o : Option TState}
    (hat : AtD L g l t) (hc : kernel.code[l.site.pc]? = some ins)
    (hfire : Fires l.site.pc (eventTmpl Prod L g t ins.op) e o) {s : Fin 4} {tx c : Nat}
    {rel : Bool} {sc : MbarScope} (hk : e.kind = .arrive (Loader.fullOf L g s) tx c rel sc) :
    pending l s = true := by
  obtain ⟨site, m, n, q, cp, r, x⟩ := l
  cases site with
  | wait b => exact absurd hk (notArrive_fires (.wait b) rfl hc hfire _ _ _ _ _)
  | load b j => exact absurd hk (notArrive_fires (.load b j) rfl hc hfire _ _ _ _ _)
  | arrive b =>
    cases o with
    | none => exact absurd hk (fires_none_notArrive hfire _ _ _ _ _)
    | some u =>
      obtain ⟨rel', sc', rfl⟩ := arrive_event hpre hg b rfl hat hc hfire
      have h1 : PTX.Kind.arrive (InputRing.fullLoc L ((g / L.block) / 2) (InputRing.slotOf b))
          98304 1 rel' sc' = PTX.Kind.arrive (Loader.fullOf L g s) tx c rel sc := hk
      simp only [pending, decide_eq_true_eq]
      exact fullLoc_eq_iff.mp (PTX.Kind.arrive.inj h1).1
  | clcWait => exact absurd hk (notArrive_fires .clcWait rfl hc hfire _ _ _ _ _)
  | clcLoad => exact absurd hk (notArrive_fires .clcLoad rfl hc hfire _ _ _ _ _)
  | clcStatus => exact absurd hk (notArrive_fires .clcStatus rfl hc hfire _ _ _ _ _)
  | clcFirst => exact absurd hk (notArrive_fires .clcFirst rfl hc hfire _ _ _ _ _)
  | clcFence => exact absurd hk (notArrive_fires .clcFence rfl hc hfire _ _ _ _ _)
  | ack =>
    cases o with
    | none => exact absurd hk (fires_none_notArrive hfire _ _ _ _ _)
    | some u =>
      obtain ⟨tx', c', rel', sc', rfl⟩ := ack_event hpre hg rfl hat hc hfire
      have h1 : PTX.Kind.arrive (⟨.shared, 2 * ((g / L.block) / 2), L.sharedBase + 128⟩ : Loc)
          tx' c' rel' sc' = PTX.Kind.arrive (Loader.fullOf L g s) tx c rel sc := hk
      exact absurd (PTX.Kind.arrive.inj h1).1 (ackLoc_ne_fullOf L g s)
  | drain i => exact absurd hk (notArrive_fires (.drain i) rfl hc hfire _ _ _ _ _)
  | exitArrive => exact absurd hk (notArrive_fires .exitArrive rfl hc hfire _ _ _ _ _)
  | exitWait => exact absurd hk (notArrive_fires .exitWait rfl hc hfire _ _ _ _ _)
  | exit => exact absurd hk (notArrive_fires .exit rfl hc hfire _ _ _ _ _)

end Loader

namespace Prologue

private theorem prologue_notArrive_all : ∀ s : Site,
    (kernel.code[Ref.refPcs.proPc s]?).all (fun ins => !arriveOp ins.op) = true := by
  decide +kernel

/-- No prologue instruction is an mbarrier arrival. -/
theorem code_arriveOp (s : Site) {ins : Instr} (hc : kernel.code[s.pc]? = some ins) :
    arriveOp ins.op = false := by
  have h := prologue_notArrive_all s
  change kernel.code[Ref.refPcs.proPc s]? = some ins at hc
  simpa [hc] using h

end Prologue

end
end PTX.Kernels.Fp16Gemm8192.Proof
